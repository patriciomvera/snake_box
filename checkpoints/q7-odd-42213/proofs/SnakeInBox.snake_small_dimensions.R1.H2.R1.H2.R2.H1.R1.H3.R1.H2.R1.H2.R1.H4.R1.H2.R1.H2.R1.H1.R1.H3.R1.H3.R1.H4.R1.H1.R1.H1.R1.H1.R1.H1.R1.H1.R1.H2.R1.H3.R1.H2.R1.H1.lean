import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 1646665) (lf 136904835899561)) (node (node (lf 9731907719) (lf 1335403) (lf 9731907719) (lf 9731907719)) (lf 15906218125) (lf 16040845519) (lf 1974385)) (node (node (lf 12147990677) (lf 16107724912) (lf 12147990677) (lf 12147990677)) (lf 103366241058964) (lf 999917328870719638) (lf 139105067180221)) (node (lf 52229017165847) (lf 1144019321196298414) (lf 1843297) (lf 3244321))) (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542538801160) (lf 1044949476249731208) (lf 1007723)) (node (node (lf 24740957888517) (lf 125355600674856) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 10256632915856606773254) (lf 123159664394326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1531963) (lf 14698569883) (lf 69826371108926)) (node (lf 1843361) (lf 140750106263712) (lf 106993846205060452603936802) (lf 3178813))) (node (node (node (lf 11074183301) (lf 14362001438) (lf 11074183301) (lf 11074183301)) (lf 1044931881915941000) (lf 6241787981) (lf 139104396091565)) (node (node (lf 927837190414786694) (lf 12080472116) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702673) (lf 8265082710607389065360) (lf 1859795)) (node (node (lf 10738647188) (lf 139653010145376) (lf 10738647188) (lf 10738647188)) (lf 1423171021246398492) (lf 16980353229) (lf 17249067233)) (node (lf 55528088969221) (lf 125907840344261) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 14765670596) (lf 140754200477928)) (node (node (lf 33537319477269) (lf 16643981419) (lf 33537319477269) (lf 33537319477269)) (lf 1564735) (lf 69825364451359) (lf 3252619)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 9076870068535266164902) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 136349106503696) (lf 548871) (lf 548871)) (lf 127005338427527) (lf 43985364631560) (lf 132506789159081)) (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (lf 4228259887) (lf 1712209) (lf 62129722499121)) (node (node (lf 1482901) (lf 17046683715) (lf 1482901) (lf 1482901)) (lf 34088551858198) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (lf 3468267126628559306774) (lf 12819243169) (lf 53332622934096) (lf 3211559))) (node (node (node (lf 4630585349) (lf 131951865233436) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 1695949) (lf 2056427)) (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 132506252353743) (lf 1007667)) (node (node (lf 12282159239) (lf 15772336214) (lf 12282159239) (lf 12282159239)) (lf 8254906427) (lf 53332555816989) (lf 9445881521099733975230)) (node (lf 319523) (lf 680003) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 1105927) (lf 876574) (lf 1105927) (lf 1105927)) (lf 876603) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 97316510998665) (lf 16912908340) (lf 97316510998665) (lf 97316510998665)) (lf 11879686289) (lf 6107619411) (lf 17114800375)) (node (node (lf 32437673631771) (lf 131956697071716) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021045) (lf 9298167940976811278492) (lf 141304224686305)) (node (lf 99517413531813) (lf 125907571875973) (lf 60480052543558) (lf 3277149))) (node (node (node (lf 13356032135) (lf 13422362659) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 7449731143) (lf 132507192058063)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 14765555860) (lf 17181909224)) (node (node (lf 51131384569877) (lf 17046683755) (lf 51131384569877) (lf 51131384569877)) (lf 34638307647519) (lf 123710025195735) (lf 3350935)) (node (lf 30239321546759) (lf 127007486189767) (lf 128108608659657) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 128106595147913) (lf 8855486620552901755048)) (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (lf 7449468967) (lf 53331750412305) (lf 62129655382064)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 105015642841255) (lf 6376087635) (lf 1153060608667254972)) (node (lf 53328528777233) (lf 17248526513) (lf 53332622835744) (lf 3162411))) (node (node (node (lf 2508919334607006007301) (lf 286750) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128104984289445) (lf 1695939) (lf 62129722466349)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695688745) (lf 132505178579145) (lf 67076786634802)) (node (node (lf 118209782145159) (lf 139652339056726) (lf 118209782145159) (lf 118209782145159)) (lf 12685107355) (lf 139103322218715) (lf 141304359002361)) (node (lf 1368227) (lf 1728707) (lf 59380406452260) (lf 3227973))) (node (node (node (lf 2617434119) (lf 2064414) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 14027432077) (lf 69826572574823)) (node (node (lf 7674638256168252850316) (lf 109963377180726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16174686353) (lf 1794259) (lf 17114783975)) (node (node (lf 119857237680274) (lf 15435915366) (lf 119857237680274) (lf 119857237680274)) (lf 16980091061) (lf 53332690034719) (lf 17249018097)) (node (lf 125906229469349) (lf 8412634141899923931268) (lf 131407277777063) (lf 3342691))) (node (node (node (lf 40133315338247) (lf 15033172003) (lf 40133315338247) (lf 40133315338247)) (lf 11879686309) (lf 4058707078566841466894) (lf 132507191861423)) (node (node (lf 29139004465157) (lf 15033983072) (lf 29139004465157) (lf 29139004465157)) (lf 32988906012708) (lf 52232641372183) (lf 8255135803)) (node (node (lf 88521223397525) (lf 139654083887216) (lf 88521223397525) (lf 88521223397525)) (lf 11732412989545260630046) (lf 140202833862863) (lf 3178773)) (node (lf 56628540137479) (lf 127007083520135) (lf 132506789404841) (lf 98965710602256)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 1044949476249747652) (lf 1925227)) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 62127843418129) (lf 9445818464107210014928)) (node (node (lf 30238650327047) (lf 131954818023496) (lf 30238650327047) (lf 30238650327047)) (lf 1107989974220161174) (lf 14832853147) (lf 69826438225983)) (node (lf 15100813469) (lf 140750240579760) (lf 1153045214564843680) (lf 3309867))) (node (node (node (lf 13221568645) (lf 12214255646) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957412) (lf 1925339) (lf 139104396091621)) (node (node (lf 113811198713999) (lf 117659824472116) (lf 113811198713999) (lf 113811198713999)) (lf 11215841098488869093392) (lf 132505178579089) (lf 2023603)) (node (node (lf 10805764233) (lf 15772418144) (lf 10805764233) (lf 10805764233)) (lf 9224227824150620029082) (lf 16980386013) (lf 141304358969569)) (node (lf 29140078370853) (lf 55530236715013) (lf 130307497435301) (lf 3342663))) (node (node (node (lf 10134560903) (lf 12080021539) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 15906611405) (lf 69826572574767)) (node (node (lf 1543675923) (lf 126456051843126) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 14698569875) (lf 16577781943)) (node (node (lf 1286173) (lf 16913317990) (lf 1286173) (lf 1286173)) (lf 139100905971885) (lf 69825498701903) (lf 3162371)) (node (lf 125906229436549) (lf 56630687899719) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 15435874339) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 14027448463) (lf 9372026984762366017710)) (node (node (lf 1220755) (lf 15436636262) (lf 1220755) (lf 1220755)) (lf 103366241173668) (lf 51682885550102) (lf 17114816731)) (node (lf 8117288054694580748428) (lf 17114325175) (lf 1144037465621479638) (lf 3326231)) (node (lf 100617059377319) (lf 127008023044231) (lf 136905372803301) (lf 109960827043856))))) (node (node (node (node (node (lf 155653) (lf 9664552976) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 44535120453641) (lf 128108474212521)) (node (node (lf 110510650499207) (lf 1925283) (lf 110510650499207) (lf 110510650499207)) (lf 8707709976289488437388) (lf 14966972559) (lf 62129856946257)) (node (node (lf 1286293) (lf 16644595832) (lf 1286293) (lf 1286293)) (lf 1499191) (lf 1108007568553951382) (lf 141304224653533)) (node (lf 52231030448159) (lf 12819341489) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 26391030841352) (lf 630851) (lf 1941739)) (node (node (lf 9887797121270329483268) (lf 126455112319016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745419407) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 10256777031044682629126) (lf 125358687682646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4228358203) (lf 16846119067) (lf 572024230268092478)) (node (lf 15100813457) (lf 1597507) (lf 15504023779) (lf 3244349))) (node (node (node (lf 13221666949) (lf 15033171998) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 7315529805) (lf 132507057627309)) (node (node (lf 113261375783055) (lf 15772057652) (lf 113261375783055) (lf 113261375783055)) (lf 16174686383) (lf 8855378520966094717072) (lf 1859763)) (node (node (lf 10067542152) (lf 126459138850916) (lf 10067542152) (lf 10067542152)) (lf 12685107381) (lf 14832738461) (lf 141304224751857)) (node (lf 55528894341157) (lf 112713432342661) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 13355835527) (lf 1597475) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 5436465223) (lf 110621361578709332567638062)) (node (node (lf 12013707411) (lf 16912924726) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 14765670548) (lf 140754200477928)) (node (node (lf 51129505521685) (lf 16644923512) (lf 51129505521685) (lf 51129505521685)) (lf 34638576148511) (lf 69825364418639) (lf 3260675)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 9076870067985174806694) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 16912613392) (lf 286739) (lf 286739)) (lf 127005875298439) (lf 43985364615176) (lf 136904835670185)) (node (node (lf 9731907717) (lf 2064419) (lf 9731907717) (lf 9731907717)) (lf 7449485359) (lf 53331750412361) (lf 62129789829200)) (node (node (lf 10537312389) (lf 17047249022) (lf 10537312389) (lf 10537312389)) (lf 30239925518358) (lf 1794139) (lf 1153060609606910140)) (node (lf 1318945) (lf 17248542897) (lf 436900847076114464) (lf 3227943))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 128104447402149) (lf 1679555) (lf 1941613)) (node (node (lf 112710479126669) (lf 136350717116456) (lf 112710479126669) (lf 112710479126669)) (lf 16040452239) (lf 123709085573265) (lf 811091)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (lf 4501284810151336230938) (lf 53332555702301) (lf 9445881521099197104318)) (node (lf 417827) (lf 811075) (lf 59380406698052) (lf 3326271))) (node (node (node (lf 1543577607) (lf 1925150) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 6493974569610265067656) (lf 139650057355316) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16174686381) (lf 5839151123) (lf 16712130791)) (node (node (lf 10404369013426501148690) (lf 136354743648356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021021) (lf 1826911) (lf 17249050865)) (node (lf 95119098552453) (lf 15369609413) (lf 60480052543526) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 13423108168) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 5302181903) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 1761367) (lf 2056315)) (node (node (lf 2213753419977885646860) (lf 17047576702) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 69823216672815) (lf 140202833862875) (lf 3178761)) (node (lf 56628540153895) (lf 113812943986823) (lf 128108608659625) (lf 9663922192)))) (node (node (node (node (lf 1335429) (lf 92369446043676) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 110512261111941) (lf 98967321215016) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 53331750395977) (lf 132507192107241)) (node (node (lf 30238650327059) (lf 126457259802696) (lf 30238650327059) (lf 30238650327059)) (lf 105015642742935) (lf 4501428942933745877018) (lf 2089087)) (node (lf 1297054836638056464) (lf 17248526497) (lf 53332488618016) (lf 3195179))) (node (node (node (lf 9463472261) (lf 1335326) (lf 9463472261) (lf 9463472261)) (lf 128104447385737) (lf 1794255) (lf 13429734148749317144652)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055115281) (lf 114912724066449) (lf 2056439)) (node (node (lf 963870385950048390) (lf 125359358771296) (lf 963870385950048390) (lf 963870385950048390)) (lf 12819325083) (lf 16980353243) (lf 141304359002353)) (node (lf 1466531) (lf 1859779) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 4764917767) (lf 17046683678) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 14832738501) (lf 62129856897103)) (node (node (lf 7674638256168252850312) (lf 117659958689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855234388183685070992) (lf 1728659) (lf 17114783959)) (node (node (lf 119859250954395) (lf 15772467302) (lf 119859250954395) (lf 119859250954395)) (lf 12684992669) (lf 53332690001999) (lf 17249018081)) (node (lf 125905424130181) (lf 1630279) (lf 135805324288167) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 15033720928) (lf 40134925950983) (lf 40134925950983)) (lf 11879686285) (lf 14027448519) (lf 140203773452495)) (node (node (lf 1243008891726479364) (lf 15301640259) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 32988906012692) (lf 51682885648454) (lf 17114833147)) (node (node (lf 121508719763613) (lf 16913465464) (lf 121508719763613) (lf 121508719763613)) (lf 12819325111) (lf 140202699612375) (lf 3227925)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 136904835915977) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 26940786663433) (lf 936859236700815496) (lf 893035)) (node (node (lf 13490266249) (lf 109962437656616) (lf 13490266249) (lf 13490266249)) (lf 12819243183) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 47830836371463) (lf 136352864600136) (lf 47830836371463) (lf 47830836371463)) (lf 1107986125593821334) (lf 14967070931) (lf 69827176546398)) (node (lf 10805813393) (lf 140750240579744) (lf 1153045214430625952) (lf 3326251))) (node (node (node (lf 10000375941) (lf 548894) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 132507057823949)) (node (node (lf 113811198697607) (lf 123157382692916) (lf 113811198697607) (lf 113811198697607)) (lf 11216124826914795126800) (lf 132506252353737) (lf 2056419)) (node (node (lf 10805747849) (lf 131956428636256) (lf 10805747849) (lf 10805747849)) (lf 1548349) (lf 15101304989) (lf 17249067257)) (node (lf 55528357437477) (lf 11953832472922519257092) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 14832738445) (lf 69826438291535)) (node (node (lf 3422724115) (lf 12214689846) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 14832787605) (lf 16577650871)) (node (node (lf 18143888236565) (lf 139653412798566) (lf 18143888236565) (lf 18143888236565)) (lf 139100905971869) (lf 53332689936415) (lf 3187075)) (node (lf 6641602578041397330052) (lf 47833655336967) (lf 9076870068535266394278) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 15436374118) (lf 40134926016521) (lf 40134926016521)) (lf 15906218149) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 10537312403) (lf 1925187) (lf 10537312403) (lf 10537312403)) (lf 103366241173652) (lf 423386199232135190) (lf 17114816699)) (node (lf 8117414157133615939732) (lf 17114325167) (lf 1144037465621479630) (lf 3277083)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 132506789388489) (lf 117657408552976))))) (node (node (node (node (node (lf 286725) (lf 15771762704) (lf 286725) (lf 286725)) (lf 100617059360903) (lf 43985364631620) (lf 136905372803273)) (node (node (lf 11342520455) (lf 16107044899) (lf 11342520455) (lf 11342520455)) (lf 1433647) (lf 16040714383) (lf 62129856946225)) (node (node (lf 12147925125) (lf 2064451) (lf 12147925125) (lf 12147925125)) (lf 34638307581975) (lf 1108003719927611542) (lf 141304224522429)) (node (lf 34636696870935) (lf 12819341473) (lf 53332689952801) (lf 3227941))) (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 876635) (lf 1958123)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 132505178595529) (lf 1007715)) (node (node (lf 12282159251) (lf 126458199326806) (lf 12282159251) (lf 12282159251)) (lf 4094124083) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 1335331) (lf 565315) (lf 8634112179769926238370) (lf 3277117))) (node (node (node (lf 13221798021) (lf 15301640222) (lf 13221798021) (lf 13221798021)) (lf 368675) (lf 6241755205) (lf 139104127590605)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 11879686313) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 10738647176) (lf 15301697636) (lf 10738647176) (lf 10738647176)) (lf 12685107357) (lf 16980353181) (lf 141304224751841)) (node (lf 55528894275589) (lf 15369576645) (lf 1892455) (lf 3342667))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 7449747535) (lf 110621361574202983892762670)) (node (node (lf 10403111059) (lf 139650191573046) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14094467220) (lf 17181909238)) (node (node (lf 51129505521677) (lf 2064491) (lf 51129505521677) (lf 51129505521677)) (lf 69823216705591) (lf 69825364418591) (lf 3293443)) (node (lf 30239724216359) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 139647641436176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 128106595147973) (lf 9150666052579048063176)) (node (node (lf 110510650499205) (lf 2064547) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 62127843434569) (lf 62129789829168)) (node (node (lf 12147990677) (lf 117661166649416) (lf 12147990677) (lf 12147990677)) (lf 34088551759894) (lf 6241869907) (lf 1153060609606779068)) (node (lf 53328528793629) (lf 17248542881) (lf 53332622934048) (lf 3309863))) (node (node (node (lf 4630683653) (lf 16912711708) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 1794253) (lf 62129722662989)) (node (node (lf 95118293049477) (lf 16912810024) (lf 95118293049477) (lf 95118293049477)) (lf 8781505959783715618958) (lf 132505178595473) (lf 811059)) (node (node (lf 14429905047) (lf 136353804124246) (lf 14429905047) (lf 14429905047)) (lf 12819341499) (lf 1567303803656044572) (lf 9445881518900173848766)) (node (lf 811043) (lf 1614019) (lf 59380406698020) (lf 3350935))) (node (node (node (lf 2617319431) (lf 16107044894) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 12214362166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879653521) (lf 12470404365078690807826) (lf 16712130775)) (node (node (lf 120407060603027) (lf 16913301604) (lf 120407060603027) (lf 120407060603027)) (lf 12685058221) (lf 53332690034775) (lf 17249050849)) (node (lf 125905692598437) (lf 13758931077) (lf 56631426072614) (lf 3195235))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 7449862223) (lf 140203907735759)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 52232641470487) (lf 8523833435)) (node (node (lf 3394471143134332141588) (lf 136355548954736) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 69823216672799) (lf 123710025162959) (lf 3326217)) (node (lf 56627600613383) (lf 127008023060679) (lf 136905372803303) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 114912455598217) (lf 9150666052579047833768)) (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 62127843418185) (lf 132507192107185)) (node (node (lf 47830836371475) (lf 13422649416) (lf 47830836371475) (lf 47830836371475)) (lf 855784546461073558) (lf 14967087323) (lf 69827243663455)) (node (lf 10805813393) (lf 17248428193) (lf 1153045214564942032) (lf 3244331))) (node (node (node (lf 10000343173) (lf 11274616862) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 1925327) (lf 13429734148749316948012)) (node (node (lf 96216999387271) (lf 13087703092) (lf 96216999387271) (lf 96216999387271)) (lf 62125695672361) (lf 132506252353741) (lf 2023651)) (node (node (lf 10805764245) (lf 126458870415456) (lf 10805764245) (lf 10805764245)) (lf 12550824091) (lf 14832853149) (lf 141304359002337)) (node (lf 1859747) (lf 1613893) (lf 130307766132901) (lf 3211591))) (node (node (node (lf 4765048839) (lf 11274616867) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 15906480325) (lf 62129856897071)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 14698602707) (lf 17114783927)) (node (node (lf 981886983818403986) (lf 131956831289446) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091053) (lf 69825498701911) (lf 17248952545)) (node (lf 125906229502117) (lf 47834058006599) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 22541129293829) (lf 15301640227) (lf 22541129293829) (lf 22541129293829)) (lf 15906250925) (lf 14966989007) (lf 140203773452463)) (node (node (lf 10537312403) (lf 15302418532) (lf 10537312403) (lf 10537312403)) (lf 29140413874196) (lf 51682885648406) (lf 16980599003)) (node (node (lf 121506572181645) (lf 139654620758136) (lf 121506572181645) (lf 121506572181645)) (lf 17114325179) (lf 140202699579599) (lf 3211543)) (node (lf 88859811084653856798556166) (lf 118211393151111) (lf 136904835915945) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 1044945627757707400) (lf 909419)) (node (node (lf 7379454313395251101828) (lf 117659019165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 47832447049751) (lf 16913072200) (lf 47832447049751) (lf 47832447049751)) (lf 1107989974220062870) (lf 16846151899) (lf 69827176546366)) (node (lf 15100813469) (lf 1153025970829394080) (lf 1859683) (lf 3178801))) (node (node (node (lf 11074117765) (lf 1597470) (lf 11074117765) (lf 11074117765)) (lf 1044928033423917192) (lf 1679437) (lf 132507057823917)) (node (node (lf 95667176464518) (lf 125356405981236) (lf 95667176464518) (lf 95667176464518)) (lf 11879702697) (lf 132505178546321) (lf 2056403)) (node (node (lf 87970997764232) (lf 136354475212896) (lf 87970997764232) (lf 87970997764232)) (lf 33539064504349) (lf 139103322218701) (lf 141304358904033)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 15906480269) (lf 69826438291503)) (node (node (lf 5570207763) (lf 15772074038) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 14161584277) (lf 2039929)) (node (node (lf 33537319477275) (lf 16107044971) (lf 33537319477275) (lf 33537319477275)) (lf 139100905906333) (lf 69825498701855) (lf 3195139)) (node (lf 8412490009117514285188) (lf 56629748359175) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 876579) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992653) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 12147925139) (lf 1925315) (lf 12147925139) (lf 12147925139)) (lf 99517749035156) (lf 122609976533143) (lf 9372081034554964132026)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 1144037465621446862) (lf 3178785)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 132506789388457) (lf 123154966773776))))) (node (node (node (node (node (lf 548869) (lf 131951059927056) (lf 548869) (lf 548869)) (lf 127005875364007) (lf 40136872591368) (lf 136905372803241)) (node (node (lf 13490004103) (lf 16107462768) (lf 13490004103) (lf 13490004103)) (lf 3288719399) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 1220741) (lf 2064579) (lf 1220741) (lf 1220741)) (lf 34088551858214) (lf 1108007568553853078) (lf 139104127525053)) (node (lf 52231030431767) (lf 17248542909) (lf 53332555735073) (lf 3309861))) (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 12175328519692063703106) (lf 1925347)) (node (node (lf 95117487743109) (lf 15771959336) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 114912858284177) (lf 1007699)) (node (node (lf 14429642899) (lf 14362173526) (lf 14429642899) (lf 14429642899)) (lf 4228341811) (lf 1810525) (lf 9445881521099734106302)) (node (lf 303139) (lf 581699) (lf 1876069) (lf 3162431))) (node (node (node (lf 7231862348606289805445) (lf 15435874334) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483363) (lf 7315497029) (lf 139104127590573)) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 1728595) (lf 1126035161941164210)) (node (node (lf 10738630792) (lf 15772450916) (lf 10738630792) (lf 10738630792)) (lf 16980091067) (lf 139103053652125) (lf 17249050873)) (node (lf 88255274378863047984037892) (lf 13490495621) (lf 56631493189671) (lf 3277139))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 6375989319) (lf 140203907735783)) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 120960373522580) (lf 16712122600)) (node (node (lf 51131384602653) (lf 2064619) (lf 51131384602653) (lf 51131384602653)) (lf 69823216705567) (lf 69825364353055) (lf 3326211)) (node (lf 56628003282983) (lf 118211393167559) (lf 136904835916005) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 10469228572) (lf 1106053) (lf 1106053)) (lf 8486322024707362447522) (lf 110514274869385) (lf 9150666052579048063144)) (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 3154436111) (lf 62128917192783) (lf 62129789599792)) (node (node (lf 12147925125) (lf 123158724870216) (lf 12147925125) (lf 12147925125)) (lf 279253416822489110) (lf 8255152219) (lf 1139548160517701820)) (node (lf 53328528793617) (lf 12685025441) (lf 436900847076114464) (lf 3326247))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 1925325) (lf 62129722662957)) (node (node (lf 918820095555379332) (lf 139649252048936) (lf 918820095555379332) (lf 918820095555379332)) (lf 1450033) (lf 123709085556937) (lf 679987)) (node (node (lf 118209782145171) (lf 16913186902) (lf 118209782145171) (lf 118209782145171)) (lf 12685107379) (lf 15101305051) (lf 9408965512754617893054)) (node (lf 1351843) (lf 1630403) (lf 55531914428452) (lf 3178821))) (node (node (node (lf 4764803079) (lf 16643981342) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 15906513101) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 13087719478) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16174686377) (lf 1761491) (lf 16712130743)) (node (node (lf 102265051635858) (lf 139653278580836) (lf 102265051635858) (lf 102265051635858)) (lf 12685058205) (lf 69825498701915) (lf 141303956250849)) (node (lf 99517145063557) (lf 15369543813) (lf 60480052314150) (lf 3309923))) (node (node (node (lf 22541129293831) (lf 14362632278) (lf 22541129293831) (lf 22541129293831)) (lf 3984766962290204639244) (lf 7449731087) (lf 140203907735727)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 47834326425623) (lf 8523833403)) (node (node (lf 3394471143134332141580) (lf 16913399920) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 69823216607263) (lf 140202833862871) (lf 3178765)) (node (lf 56628540203047) (lf 118210990497927) (lf 132506789404873) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 13490069641) (lf 11274838056) (lf 13490069641) (lf 13490069641)) (lf 4058562945784431820814) (lf 62128917192781) (lf 132507057856689)) (node (node (lf 47832446984211) (lf 15772221512) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161190) (lf 16846135515) (lf 69827243532351)) (node (lf 1319069) (lf 104466222547104) (lf 1153045214564941984) (lf 3260715))) (node (node (node (lf 11074084997) (lf 12080021534) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 1794243) (lf 13429720636300764741676)) (node (node (lf 113809185431687) (lf 109963242962996) (lf 113809185431687) (lf 113809185431687)) (lf 62125695639569) (lf 123709085556881) (lf 2023635)) (node (node (lf 10134659209) (lf 15033262176) (lf 10134659209) (lf 10134659209)) (lf 16845856923) (lf 15101305037) (lf 17249067261)) (node (lf 1351717) (lf 55530505183301) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (lf 1532079) (lf 13758931085) (lf 69826572574799)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14430134419) (lf 16577781975)) (node (node (lf 119859250946194) (lf 136354877866086) (lf 119859250946194) (lf 119859250946194)) (lf 16980091037) (lf 53332690001951) (lf 9482770506747171700960)) (node (lf 125905692565637) (lf 56630151028807) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 40133315338245) (lf 15302156388) (lf 40133315338245) (lf 40133315338245)) (lf 12684992677) (lf 16040730831) (lf 140203773255855)) (node (node (lf 12147925139) (lf 15435874371) (lf 12147925139) (lf 12147925139)) (lf 32988905898004) (lf 47834259308566) (lf 16980598971)) (node (node (lf 6936696433977169445004) (lf 17047715966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819292335) (lf 1008928926708973774) (lf 3277079)) (node (lf 88859811120685952352403462) (lf 127007486173319) (lf 128108608430249) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 26391030841380) (lf 1044949476249747592) (lf 876643)) (node (node (lf 24740957921293) (lf 123156577386536) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 62127843385361) (lf 9445818464107209818288)) (node (node (lf 47832446984199) (lf 139651399532616) (lf 47832446984199) (lf 47832446984199)) (lf 9076653868811560468630) (lf 14967070875) (lf 69827176415294)) (node (lf 1319057) (lf 140750240481440) (lf 6913040483) (lf 3326257))) (node (node (node (lf 13221601413) (lf 13422362654) (lf 13221601413) (lf 13221601413)) (lf 1044931881915957384) (lf 5436448837) (lf 139104396091597)) (node (node (lf 113259362508934) (lf 126455917625396) (lf 113259362508934) (lf 113259362508934)) (lf 132503030849705) (lf 8855446076609906966728) (lf 2056371)) (node (node (lf 87970997764232) (lf 16913268832) (lf 87970997764232) (lf 87970997764232)) (lf 33538661785629) (lf 139103322218653) (lf 17249067249)) (node (lf 55528894308389) (lf 13758963909) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 1053944579064430754) (lf 8707854109071898083468) (lf 69826438094895)) (node (node (lf 10134659219) (lf 131953610063926) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 14832672917) (lf 141303956300009)) (node (node (lf 33537051025429) (lf 16108052592) (lf 33537051025429) (lf 33537051025429)) (lf 9298010295745849426076) (lf 69825364451415) (lf 3227907)) (node (lf 8412526037914533249156) (lf 56630687948871) (lf 9076843046387410583718) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 1925155) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15906349229) (lf 13893165199) (lf 9372022478413690945710)) (node (node (lf 10537312389) (lf 16107044931) (lf 10537312389) (lf 10537312389)) (lf 846776247694688404) (lf 1108007568553951430) (lf 141304224768189)) (node (lf 34636831121431) (lf 140200551833775) (lf 1144036915530088654) (lf 3211553)) (node (lf 100616656707719) (lf 8486466157489704943750) (lf 136904835899593) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca4bcc3d909e5 0xc724bdc3df0aa6 0xc6218ac3150d72 0xdec12f431d85c2) (w 0x1a9c38f497d86ea 0x26063a0859a92ff 0x13fa4c1c34f05f5 0x101a4c2c6d30aea)) (q (w 0x1ab4185498787b2 0xf6427c49898b9a 0xdac0f283069317 0x1e0c3ca81c70496) (w 0x1d643af875b0ec2 0x1b0c2ed498d801a 0x2dc067498f8d72 0x1c9205bc43b0166))) (q (q (w 0xf424c8c6b70d7a 0x138427186390086 0x264e26886f50e12 0x5c44cac0e1029d) (w 0x5f4198815682e3 0x1aa4184417982f2 0x1abc27a49978e3e 0x266e35e84e29333)) (q (w 0xb5c184499d8e12 0x1c224d0c11d133f 0x1b4c28149a38de6 0x140435b8506934b) (w 0x141e2b683e70a03 0x43c4d3c3c709c9 0x26ae39b89a29353 0x231446486391179)))) (q (q (q (w 0x1d1c3a9893e935b 0x26c63598708935f 0x1c324d9c59f0b91 0x138a4dac6f30e6e) (w 0x1d1c4bb49b78212 0x1f9c3de49b98e76 0x26f60d088429377 0x165a4dfc3511369)) (q (w 0x1cc437049c18e82 0x27161f7806a9387 0x26e44b9873712e9 0x271e30586e89373) (w 0x14124e4c6030b75 0x1a9c38d49cb87da 0x13824e7c4f3139b 0x1bcc38549d1877e))) (q (q (w 0x27560cb880e93a7 0x1ba24ebc7750241 0x42440a49d98c0a 0x277635c82fa93b7) (w 0xc1a4efc2c504bd 0x13a2147c293051e 0xb3c1d04293877e 0x278e25d859a93c3)) (q (w 0x24c24f2c2d705e9 0x224a4f3c6c90d9a 0x42445b49e98212 0x27b636786e693d7) (w 0x18e438849ef8c16 0x27ce35f870a93e3 0x232a4fac1091191 0x42446249f78212))))) (q (q (q (q (w 0x1e643e587c293f3 0x1b924fdc24b084e 0x1b3c37249fd8d9a 0x3f417282fa93ff) (w 0x280e07e80209403 0x11ae235846f139d 0xe62237c60b0dcd 0xfbc0104a05859e)) (q (w 0x28261a8870c940f 0x1e6e12587690f35 0xc62505c4cf09c5 0x7fc18a4a0d8daa) (w 0x28461748318941f 0x1c32509c6ad0b5d 0x1bdc12f4a1586b6 0x276e08189da942f))) (q (q (w 0x107a50cc54509c5 0x1de250dc41d0896 0x9c412f47798ed2 0x22244818020943b) (w 0x151c31f87109207 0x150c07d84e88a8f 0xd6c17d4a1f877e 0x288e0fc83149443)) (q (w 0x22ea1bec37d04bd 0xebc5034a258342 0x289e0d08920940f 0x8f2514c1a110e5) (w 0x1c42515c1af0362 0x1bb438f4a2d8c56 0x1adc362831a945f 0x28ce37a85249463)))) (q (q (q (w 0x1b923ccc7990495 0x19443904a358d92 0xcb41508380946f 0x17dc101823e9473) (w 0x28f623e867e9477 0x53626c814d0a49 0x28fe16281c90481 0x8fa520c97f09e9)) (q (w 0x4cc12f8065057a 0x28fc51580e705c6 0x65c0808146947f 0x20cc41e80209487) (w 0x21040958127107b 0x217c36d831a948b 0x2882523c1b10366 0x4940104a2185c2))) (q (q (w 0xb3c11f4a498252 0x29244724a4b8c12 0xd5c1d04a499216 0xfa44864a4d832e) (w 0xb5c1794a4f87e6 0x280e0878a0294a3 0xa4a529c5170d8d 0x25c09f42938a86)) (q (w 0x295e0c8858e94ab 0x139252cc0970289 0x133c2814a5b879e 0x297e0df82f094bb) (w 0x51a530c0ed0285 0xf142df4a6381fe 0x299e07682f694cb 0x13ca534c361060d)))))) (q (q (q (q (q (w 0x126c2c84a6b8aaa 0x109c4dd87d894db 0x1622537c6611377 0xb5c1834a718a4e) (w 0x29d6379872494e7 0x343ca87e30ebd 0x16fc13d864a94ef 0xd6412f4a798b76)) (q (w 0x29f60df821e94f7 0x101253dc34914f5 0xb5c1784a7f8936 0x2a0e3f187be9503) (w 0x16ea542c2e105f9 0xd7412f4a878c8a 0x6fc2d7434b8696 0x1d9e3b4876686bb))) (q (q (w 0x1c6a3b4c2e70d8d 0x1bac38f4a898d06 0xb9c12f4a8b86c2 0x2a3e37a86c6951b) (w 0x10ea548c3730735 0x1a8434d84730c86 0x9d434c4a93875e 0x1bec12f4a958d42)) (q (w 0x2a6624d8408952f 0x164254dc2d70615 0x12242c94a9d8942 0x1d843af800c953f) (w 0xa8414c83988ebf 0x1a84227864c8ec3 0x2a3418c4aa18d36 0xbe2551c1b1040e)))) (q (q (q (w 0x7f412f4aa585c2 0x29de53b824a954f 0xc1a3cac7950495 0x1efc2134aa98d5a) (w 0x2aae1a1825e8f7f 0x1fe2556c27705f5 0x5f2557c49b0942 0x191c2de4ab1814a)) (q (w 0x2ad6354871e9567 0x1d663ad87590019 0x2a5a3adc11109f1 0x152c2c64a978c52) (w 0x2ae61738338956f 0x163255dc6f30e4d 0x149c2714abd82d2 0x2b061e785be957f))) (q (q (w 0x882561c36d1099 0xa8c0624ac5837e 0x2b26088830a958f 0x13a2565c5550b11) (w 0x3b42734acd879e 0x22742aa88ae959f 0x134c17486c695a3 0x2b562ab883695a7)) (q (w 0x17562ea86cb0dcd 0x12fa56bc18b0b21 0x2b6606980cb08a2 0x88a56dc4d31431) (w 0x102256ec07b056e 0x6342c64adf80da 0xcdc19a86c695c3 0x30615180c0866b))))) (q (q (q (q (w 0x13e2151c09b028d 0x2b8e2ab8337823a 0x2aaa572c49b1099 0x196438d4aab869a) (w 0x2ba636586e095cf 0x1392575c3b509d1 0x1ab42d64aed899e 0x1a6a578c2f515df)) (q (w 0x13e2579c6a1089e 0x172257ac3d90aca 0xbe257bc4f70d56 0x1acc35c870b0b6a) (w 0xbe257cc6e90dca 0x9d438586bf04e2 0x2bf6328871a95f7 0x177a57fc7530dc9))) (q (q (w 0x2c0636585e70b46 0x13fa581c67504bd 0x15a427f4b058ada 0x135c2824b0789aa) (w 0x2c2e36d812f1613 0x1ca2586c4cf0a09 0x2c3e36d83790ade 0x2aaa588c3cb09c1)) (q (w 0x27fa589c35112ce 0xd4c12f4b158ea6 0xed42e04345868a 0x2c662cf85ca962f) (w 0x94417181dd05f1 0x19c034831a9637 0x2c7e23e867c963b 0x2c8632d865d13f5)))) (q (q (q (w 0x280a591c6ab0b99 0x168c2ed4a03875e 0x2c9e2f986e6964b 0xc64594c2a10421) (w 0x173a595c6c51462 0x2cbe3288b2d83d6 0x2ca2598c51902a9 0x141418d8319163a)) (q (w 0x194458c4b29825a 0x2cd632885ca9667 0x4140a3803705f9 0xe841bb8344966f) (w 0xd145484b39873e 0x2ce416582c304be 0x2cee35285c89523 0x166a59ec10905f9))) (q (q (w 0x2d0629e8b3f895e 0x291a5a1c62b0e15 0x2ca65948a47825a 0x2d16254856d0b31) (w 0x6c414c81290421 0x298a5a3c3170632 0xf4c2f14a638122 0xc6a5a5c64f1693)) (q (w 0x5025a6c1e30222 0x13925a7c145006a 0x41c0a38b518072 0x2d5629384e896a7) (w 0x2d5e36585e70dcd 0xbea5acc5ed0dd1 0x4041804b5b8212 0x2d7e24f840a96bb))))))) (q (q (q (q (q (q (w 0xa641cf4b6180f6 0x2d9635f82fa96c7 0xdcc1bb82cb04bd 0xc5a5b3c39b0742) (w 0x2c8c27b4b69840e 0x2db61b9825e96d7 0xc5a5b7c5390e21 0x16ba5b8c6d506f2)) (q (w 0x1d045874b73876a 0x2dd60d08140961f 0xa8418980650419 0x2dde31c870a8627) (w 0x2de649583d91231 0x177a50ec29b1439 0xb8c50e4b7b80ba 0x2df61d082fb0602))) (q (q (w 0xe5a5bfc10909c9 0x1aec3934b818702 0x102a5c1c6d10bc6 0x1b5c2f14b85876a) (w 0x2e2614f839e970f 0x1c9a5c5c4cf16fd 0x113c2cd4b8d853e 0x1d9e3b3800c971f)) (q (w 0x14025c8c6d10bb5 0xaa434f4b938ad2 0x102a5cac2c3073e 0x2d8c18b4b9780f6) (w 0x82c18d4b9986ee 0x25c415b880c9737 0x2e7e1ec84f6973b 0x2e8646f811d1099)))) (q (q (q (w 0xdf25d1c3d90b9d 0x76417e437d86fe 0x2e9e3278726974b 0x1a3a5d4c2a5062d) (w 0x1b645b44bab8ca2 0x2eb61f8841e96d3 0x2692556caad05f9 0x3c0994baf8ade)) (q (w 0xd8418a4bb18022 0x19443464bb383c6 0x2ede14c8314976b 0xf645dcc59f0b99) (w 0x18ac375870e9777 0xde436a831c977b 0x2f0654b8726977f 0xbf427283c503b9))) (q (q (w 0x202c15b896e9787 0x246415b87f8978b 0x252415b87fe978f 0xf6432885ce9793) (w 0x2f361818a469797 0x2f3e0d781b31679 0x97a5e8c53909c5 0xd7a5e9c355068e)) (q (w 0x2aea5eac24d04ae 0x1c9a5ebcbd3053e 0x168c2ec4bd98d7e 0xddc5db839e97b7) (w 0x2f7632785e2976f 0x1c225a9c6b716a5 0x19bc54b4bdf8b66 0x1ec25f0c72d0e52))))) (q (q (q (q (w 0x238a541c4271506 0x17025f1c851023a 0x1c2a5f2c7090d76 0xbec5be86bf0c46) (w 0x1cb25bec3510736 0x2362395c72b0d66 0x4ca396c847023a 0x7725f3c2e105ca)) (q (w 0x2b1a5f4c03d04f2 0x1840604ac780c2 0x3060d8831280c3 0x83a189c1af17d1) (w 0x6cc175420f8362 0x1bf631486fc85d7 0xffa33fc6250cfd 0x189433d43ff875e))) (q (q (w 0x19e631286788cf7 0x16921fec3af07f9 0xebc1fd45a58766 0xf461d683d087f7) (w 0x84a106c1b10419 0x6c410842138362 0x19f6312867c8423 0x192a324c6230c91)) (q (w 0x188c326464b8c46 0x7760d781dc8c9b 0x77a0edc1af03b5 0x6bc0f041df835e) (w 0x28f63128a3c83c3 0x28725f4c6cd0dcd 0x189458f4a1d835e 0x260e0808982963f)))) (q (q (q (w 0x18da319c61b0c65 0x186c31a46378c36 0x7ce0d481f28c6b 0x7d20fbc1a903ed) (w 0xea426641f58352 0xef61d283bc899b 0xf921f1c3a707c5 0x187433143e5874e)) (q (w 0xeee1d283ba8cc7 0x1982332c61d0cc9 0x187c2d046618c3a 0x71e0d381c68b43) (w 0x292251dc0891475 0xd6457d4a499122 0x2a8e36c8aa295f7 0x2c6a549c2531525))) (q (q (w 0x1adc5954b1b84b6 0x264e21b89929657 0x2f5a235c56308d5 0x18745904bd78722) (w 0x2ca61818b289643 0x263205bc01b016d 0x1d94006498d834e 0x1d763ae800c8ecb)) (q (w 0x92a006c7630019 0x1e4c12547638f22 0x92e3cb824a8f23 0x109a3c9c7bb084d) (w 0x1f0421347978f7a 0x1ef63e184268f77 0x1332213c7c5084d 0x1f442d044cd8f8e)))))) (q (q (q (q (q (w 0x1f0e3e685a08f83 0x1e9a2d0c7cf0b41 0x1f943b147a78fca 0x1e4e3f287928ec7) (w 0x1e423aec7e70eb9 0x1f9c3cb47918fce 0x1f0e3f387c28f2f 0x1e123b9c7e30ee5)) (q (w 0x1f8c3c547858fc6 0x1ec63f187b08f17 0x323dbc7e30f6d 0x1f74125400d8fba) (w 0x1eee3ee87ba8497 0x1ef23b2c7cb0ec9 0x1eb43d547bd8f96 0x1e3e3d6878e8f57))) (q (q (w 0x1e7a3b6c7ad0ed9 0x23f4010479f8f5a 0x10c621880208f5b 0x821d8c3b10041) (w 0x218c01043ad875a 0xe8e1d180208f8b 0x821d7c3af0041 0x10ac01043b38766)) (q (w 0x10de21b80208857 0x823e3c8990041 0x23a401047cb91ea 0x1f3e48380208f9b) (w 0x823e8c90b0041 0x23b401047dd9202 0x1f9646780208fc7 0x823f3c8f90041)))) (q (q (q (w 0x22d4010486391e2 0x1fde3fb80209133 0x10ea010c8190041 0x219c21d401f803e) (w 0x5600a843a9033 0x206200dc01b0875 0x220c3d6443b9106 0x16960da85a48f5b)) (q (w 0xe8a3e2c1a50f89 0x6d41d943a390ca 0x1f060d687c08767 0x1f0a2d0c1ad0b41) (w 0x215c3e347c3835a 0x1f2e43b87ca8f8f 0x1f3a3e6c86b0f99 0x22443e847cf911a))) (q (q (w 0x1f7644387dc8fa3 0x1f923f1c86f0fc5 0x21ec3f347e590be 0x206643988628fcf) (w 0x1fda431c85b1131 0x204401047ed8fda 0x1fde55183148043 0x2f5a433c42d1325)) (q (w 0x1b6c59448998706 0x2de00780b6916b 0x2bc2467c2e1147d 0x6fc2d848e9837e) (w 0x6fc50982f091db 0xb6c16c8a7691e3 0xbdc17981bd11eb 0x17ec1e2842091f3))))) (q (q (q (q (w 0xdc0ee48fd8976 0x240a480c2fd155a 0x258c00a801b003e 0x12ec1e48420920f) (w 0x4941d6490b8bf6 0x49448149938252 0x2bbc1784a3f8252 0x2bc636c85de9547)) (q (w 0x15c400d4b298402 0x9fc3864bd78ad6 0x1af45f6c64917d7 0x267427184e908aa) (w 0x9c40f04bef8a72 0xdb44d04bf1847a 0x74417282fc97e7 0x2fde1be8a0c97eb))) (q (q (w 0x2fe607c81070f8d 0x2fee45b83d9117d 0x13e426583db0ebd 0x194445f4bfd89ea) (w 0xebc20e4bff918a 0x300609281291326 0x1c22601c1cf05f9 0x12a42ca4bed97da)) (q (w 0x134c1d64c058ae2 0x302627489b7180f 0x302e270845517d9 0x303609481250f8d) (w 0x303e094812510c5 0x2264608c37b073d 0xb245b6489997a6 0x2db61d0839b0582)))) (q (q (q (w 0xb04609c377073d 0x139a60acb6d17a6 0x22641cd4c17876a 0x30663548a5e9133) (w 0x306e14d82a70195 0xb8c60ec04105f1 0xa6c12f8b1b9636 0x2df41d0839b15f6)) (q (w 0x308624d840a983f 0x1922611c1b70b5d 0x309e22c8c2584f6 0x1ae4385870d05f2) (w 0x9d450b4c298d66 0x29da50bc7110e1a 0x1ca2615c1e703da 0xd4460f4c2d8de6))) (q (q (w 0x10413d81dc983f 0x1c3435f82f905f6 0x2c6c17d4c2f8e22 0xb0412f4b1b85c6) (w 0xd841cb4c318592 0x19440f585ca9867 0x153c5174c358b3e 0x123c24b8426986f)) (q (w 0x30ee35f870e9873 0x141261ec62d0d15 0x7ac58c4c3f8d7a 0x186c30e868c9883) (w 0x6a40d3821e9887 0x258c6188808988b 0x217c6184c479112 0x178a624c7f311ba)))))))) (q (q (q (q (q (q (q (w 0x1f5431b4c4b87da 0xb7c18446378f7a 0x313e2a7858c989b 0x274a628c6d31859) (w 0x23cc48485ab0c56 0x214a629c3a50756 0x192262ac83906f2 0x31663858c5788b2)) (q (w 0x89262dc573120d 0x1bdc3864c5d80da 0x313e2948c4e98bf 0x16c222bc4570165) (w 0x1141e84c61876a 0x31960f585cc98c7 0x319e1b6855d0e41 0x265a634c3eb0835))) (q (q (w 0x13fc282854b0222 0x31b61f3898498d7 0x1c3422c8533120d 0x2742637c6f313a6) (w 0x19442e44c718a82 0x2ef438d4c738b3e 0x1aa41834bbd8d16 0x31de0f4830a98eb)) (q (w 0x25ac00a801b0fa1 0x31ee39b8c2c98f3 0x1eae3d586ef06e1 0x21d21b3c3670e3d) (w 0x31f60d381ad0b5a 0x1d5a63fc1310fa1 0x32061d0839706f2 0x138a641c3790e5d)))) (q (q (q (w 0xd841ce4c8581da 0x3226369872e990f 0x322e32a81e70b95 0x3236144828b0e39) (w 0x18d2647c73713a5 0x324630d87930fa6 0x31d46464c9384ce 0x1e7263ac289050e)) (q (w 0x16c215dc2bb0ec6 0xfb427f4c8d805a 0x99c31a4c958dae 0xeec3b387b2992f) (w 0xbea3d9c3a5005a 0x1ccc53a4c9985c2 0x32763a58c509937 0xc1a64fc61f0b59))) (q (q (w 0x69c1104ca18512 0x14c2e64ca38352 0x329e2cf85ac994b 0x119c236c46d0b91) (w 0x32661a88c9888cf 0xeea652c0511949 0x199c3504ca9887e 0x32b62cf85aa9957)) (q (w 0x1efa646c1c11919 0xd444e94caf8916 0x2a961a88aa49963 0x32ce471874b11bd) (w 0x32d6482874b11fd 0x32de17f86bf0e19 0x1f5a649c4491925 0x325e30d8c970f36))))) (q (q (q (q (w 0x32e6310861d0e35 0x25c265dc6ef0e3d 0x25da65ec7370e96 0x32f665e896f0e7e) (w 0x176265fc6670e55 0x133c2734cc187da 0x331631587089987 0x15642c884650e35)) (q (w 0x327e30d8c9e998f 0xeb2664c48b0811 0x12742054ccb808a 0x333e32081dc999b) (w 0x1f2a668c02b0441 0x334e00a801f0036 0xc7266ac4cf1395 0x22345894cd78db6))) (q (q (w 0xd8438f4cd986a2 0x332e0d78cca99b7 0x16c266ec54b0a01 0xf4c66e45b1836e) (w 0xb443f94cdd8222 0x1f6c3304cdf91be 0x2034168897099c3 0x3396377871c99c7)) (q (w 0x15220a5c14b02dd 0x274a0b7c4e508a6 0x33a61ac8ce78c82 0x33ae3f485451015) (w 0x1982676c01f075d 0x81c2ed4cef8fc2 0x6c3f14cf18cd6 0x33ce494801f002a)))) (q (q (q (w 0x164267ac3770731 0x2ab45e14cf78916 0x2f0e4d482e501fa 0x1b6c1f781310a09) (w 0x33ee1da840699f3 0x2f8639f897d17c1 0xb2c161897d1781 0x1af42704bc18e7e)) (q (w 0x33fe2cf85ae99fb 0x2bca680c541120d 0x199c5e085ef0cce 0x133c64a4d038e7e) (w 0x3416327871a992b 0x1c8a683c3d30a01 0x12c44834d098c9e 0x114c1e84d0b894a))) (q (q (w 0x3f4686c4e309ca 0x1bdc3854d0f8022 0x21442ae89769a23 0x3456320870a9a27) (w 0x163268bc25f14f6 0x149c2c64d198aba 0x347600d8cca9a37 0x1394229801507a1)) (q (w 0x153c3de4d1f89c6 0x153c3df4d218ab2 0x293c2f04d238ab2 0x7c63c4a4f8cd2) (w 0x152c2c84c7992d6 0x11f43974d258936 0xb2c161825e9a4f 0x34ae24e85909a53)))))) (q (q (q (q (q (w 0x34b6314872512d5 0x34be0d981af05f1 0x25f2696c6251a59 0x348c38d4ce999d2) (w 0x34c61fc85049a47 0x33b61f383ef19d9 0x257c00f801b0fb9 0x34d621f85aa9a67)) (q (w 0x108269bc4cf1351 0xfb42804d398786 0x6cc547843a9a77 0x832547c3b3075e) (w 0x34f62ef85d9054a 0x34fe20f8a1b0989 0x16926a0c475083d 0xe420c45a58c4e))) (q (q (w 0x3f42724d43883e 0x351e25086909a8b 0x87a60ecc1d05f5 0xaa433d4d4983d6) (w 0x2c6410b868c9a97 0x135c1d84d4d8b5a 0x2ae055817c9a9f 0x268a6a8c66f0e4d)) (q (w 0xbe26a9c63f0a82 0x1ae43858c1d199e 0x19446a64d558d66 0xf5c2364d4d8b3e) (w 0x355e22a83d088db 0x35661d383a50809 0x16426adc3d70809 0x1541f1446788ce)))) (q (q (q (w 0x35760f8830a87c7 0x357e23284630b91 0xeac2d5446788ce 0x10144734d61874a) (w 0x16426b1c3a7074a 0x15cc27f4d658ab6 0x17642ea85da9acf 0xff26b4c6c90bab)) (q (w 0x3940ab4d6b88fa 0x35be2ab858c9adb 0x7726b8c5571069 0x1d443744d73878a) (w 0x139a302c6051aeb 0xcc0594d778b72 0xc526bcc0d101a6 0x3526bdc1e30222))) (q (q (w 0x51a6bec0970166 0x128c2cc4d7f820e 0x360e3a286e49b03 0x50239cc7391469) (w 0x5d40594d8581f2 0x34c139803b08b6 0x11ec1ff4175819a 0x116e26f841a84e7)) (q (w 0x361e0488105028d 0x360a6c4c7490e11 0x14e42744d838d9e 0x363631c87089b17) (w 0x22661bc86d51131 0xd1c5e98d291825 0x16cc5f64d8f96ce 0x2e6e36c8b9a9b23))))) (q (q (q (q (w 0xe46c9c6c516fd 0x199c5e04d95966e 0x1741fe4bc18da2 0x2dee02d8b7a9b2f) (w 0x1c8251ac73b1469 0x16c0a14bdd97ba 0x4b42814d998636 0xe6434a8c8e9b37)) (q (w 0x1a5655d866f17a6 0x22626cec2050629 0x175c10848998e6e 0x2aea2ebc069054a) (w 0x1d2c6c74d9f8e6e 0x368e04581469b43 0x14126d2c7470dc9 0xec26d3c12d1462))) (q (q (w 0x11ec1fe4da9810e 0x36b628285031b57 0x36be32983d70b91 0x7726aacd551851) (w 0x51a6d8c0450b6e 0x35ca6d9c14100b2 0x2ab40ee4d73878e 0x191c3874db585fa)) (q (w 0x196437789fa9b6f 0x13cc390871f08d2 0x2c8e59189789b73 0xd84088831503c6) (w 0x2040584dbb9316 0x36f62ab85908163 0x1b8a6dfc5a30b79 0xaa45d44dc18bf2)))) (q (q (q (w 0x43c07e87c69753 0x37063a18dc09b87 0x1a7a6e2cce90d29 0x2f645b84dc78912) (w 0x8425ecc2070cea 0x15144da4dc980ca 0xabc3464dcb86ae 0x168c2ea4dcd8c9e)) (q (w 0x1c6a2eac6cb0bce 0x1a5c1cc4dcf8cae 0x374e1358c909ba3 0x11c26eac2750731) (w 0x11ae32b83d508d6 0x1382238c3d90811 0x2ab46d84dd7899e 0x376e2ae88349bb3))) (q (q (w 0x8426eec3c509c1 0x1a8a6efc3150532 0x68c60a4de18976 0x378e0988b0c982b) (w 0xc1a6f2c4bb0b31 0x24126f3c1a90356 0x10c2714de98e9a 0xb946654deb89c2)) (q (w 0x139c6f6c30105f6 0x37c62b284fa9bdf 0x1ac26f9c0e10745 0x37d61d583a905ae) (w 0x20ea6fbc36d1075 0x37ca6fcc4f7023a 0x63c54e4df3820e 0x14646f984e29bf7))))))) (q (q (q (q (q (q (w 0x12ec2ca45218a42 0x42c1e384e89bfb 0xe941d38a7e9bff 0x18e42d588f29c03) (w 0x380e1d583a50c56 0x37e61d483a71bf1 0xfa42ec4e0591d6 0x382636886731c0f)) (q (w 0x1c92705c1d10601 0x29aa706c6d10cce 0x2332707c3a9074e 0x1b5c6604e119bf2) (w 0xea41d38df09983 0xe9c27b4e13823a 0x1b42034e158752 0x38661d283a71c2f))) (q (q (w 0x1caa70dc2270bb5 0x387e3368e1d8ae2 0x388600f80150745 0x385c09e4e238952) (w 0x356424e87f5033e 0x24226acc3a5074e 0x16342a5855d134a 0x385c6b788ea9c2f)) (q (w 0x5040c581a111de 0x6fc67f4e178a4e 0x3a470b883a9c4b 0x65c0a840e981ca) (w 0x14ec66688ee9c2f 0x2443fa88e702a2 0x385c0a3806d0116 0x37cc1d280e90746)))) (q (q (q (w 0xe9c20340e98a42 0x1b5c2824521874a 0xeac1d2835c999b 0x389e13d81da86bb) (w 0x2932714c3570e21 0x282c4754e2b859e 0x50a6f9cdf31bf2 0x19cc2f14e2d8136)) (q (w 0x272e36b89ca9c5f 0x38c61d583a718c9 0x2332719c3570e19 0x3882074c0e91be6) (w 0x165c274844b08ea 0x37ce47d81a10b36 0x139a711c4b51c45 0xf142724e35879e))) (q (q (w 0x38e62a2870e9c6f 0x191c37983550e15 0xea437586b09c77 0x1bdc0ab4e3d8756) (w 0x390635b84e49c7f 0x390e281847b0a09 0x3916282847b0af5 0x1392723c0950279)) (q (w 0x138a724c4e308a6 0x19ac34e416f82de 0x23dc71888969c97 0x393e1f989849c9b) (w 0x1ba2711c8fb1c45 0x38c447b4e518ea6 0x39562f38ae89ca7 0x13fa72bc53709d1))))) (q (q (q (q (w 0x19c2814e59899e 0x11543244e5b89fe 0x397e1fa85009cbb 0x398600b853f02a1) (w 0x1412731c4750035 0x38444754e6580ca 0xea41d384f29ccf 0x12242a585949cd3)) (q (w 0x39b624484049cd7 0x352e3928d4b0e51 0xf142dd4e6f8d92 0x39ce042823e9ce3) (w 0x13a4362870505f5 0x133c6384e7596fe 0x1bdc29181549cef 0x28660818a1882ab))) (q (q (w 0x147c0a84e79899e 0x147e00b83ef0a02 0x39e428f8e0111cd 0x385a73dc12b196a) (w 0x4244db81410a32 0x39ec4824e7d899e 0x286428f4e7b91d6 0x39ea28fc4cf0256)) (q (w 0x2cc273dc0e91c22 0x380c38587090662 0x147c4738e0111fe 0x37d437589051cf2) (w 0x4ac00b8e7d1166 0x2cc635e870c8a3f 0x39ec466851f01d1 0x39ee0c5858c8a3f)))) (q (q (q (w 0x147c7024e7d8a4e 0x5c71f451f919a 0xcc40a74e058a46 0x38fe1f8841c829f) (w 0x1cd44848e131075 0x1d340a7870c9c27 0x165c22a8e62829f 0x1c32731c7090b36)) (q (w 0x1d3429f83571c0a 0x5c0aa814e8a7f 0x53c28c8e60829f 0x1af472d414f8a7e) (w 0x53c07441558d66 0x1c42074c51f11de 0x6842cb414f971e 0x3854475451f8e9a))) (q (q (w 0x2e3e088812b0a7f 0x1a8a074c0e91209 0x1d542cd4e05859e 0x388e00d8e229c2b) (w 0x424730c3c509d1 0x17942fe8e4c9cff 0x38560d08e149d03 0x3dc17284d701d5)) (q (w 0x12ec70a4e83824e 0x358c2448e149d0b 0x6c7104e159d0a 0x8e4150839e9c43) (w 0x344631c8d109d0b 0x113425488fb1c45 0x23ac5a28e209c47 0x388c2cc854b09e6)))))) (q (q (q (q (q (w 0x6843aa852f0a6e 0x38541d488fb074e 0x388647d8e209c2b 0x3932711c12b1cbd) (w 0x31a272fc5e90c06 0x14dc1e28e210946 0x3a1e0438e7f0a5e 0x11c2e082810c95)) (q (w 0x1b0426983b103b2 0xf14084853916fe 0x3a1c4328e7f0a6e 0x134c71b464b9c2a) (w 0x2441d180f71d13 0x2fba325ce870c96 0x133c47589051c26 0x384c5e889049c27))) (q (q (w 0x385432588cd0212 0x384e3a68a088c97 0x51a70ac06d027d 0x192c47381a11c32) (w 0x386616683a08c97 0x1caa325c1090c95 0x37ca743c47508ee 0x2f4426881a11cc6)) (q (w 0xcec17980ed09d2 0xb5c47d89050e1a 0x22cc6f48df50dd6 0x2412325c8cd0c96) (w 0x1c22325c64b0a72 0x112c22784e10d7a 0x37ce048841a9bd3 0x394a6fac1a10b31)))) (q (q (q (w 0x135472d4e538bda 0x3a2e07c83a29cc7 0x1722746c5f50dcd 0x242432883ab074e) (w 0x3a3e36588f70d92 0x2aca6f4c44d1bd1 0x38044774e9184e2 0x17cc7264e938c96)) (q (w 0x233474988e70c16 0x3a4c74786e29d27 0x3a3e29385928dc7 0x1b8e48287470dc5) (w 0x3a2a749c4d71395 0x394c44b4e8b820e 0x23343a886e90c0e 0x1a82371c6e311fe))) (q (q (w 0x11dc34d4e53894a 0x1dcc3d14e958d46 0x3a5e0768a508ee7 0x23dc36b8df718d5) (w 0x23341d38c7311ef 0x239c636890907ce 0x31ae32588ef1c02 0x10c40438e5f0839)) (q (w 0xf1471b810701f2 0x239c1f38c6b11e6 0x23bc46688651c02 0x1062635c4cf0c96) (w 0xf9c25285fb078a 0x3a040db85c29bef 0x139445980ed13ca 0x397e26788cd1716))))) (q (q (q (q (w 0xb0c74cc6710d35 0x38f465a8b7717a6 0x18e447d886505ae 0x356274dc8cd11fe) (w 0x22cc7418431171e 0x23bc07488651d36 0x3a044664b8f8c96 0x1a6665a86989ab3)) (q (w 0xf3c26f8d59171d 0x18e46fb88e71cbe 0x14cc7108c6b11fe 0x380c34c4b8f8a82) (w 0x1a6647f847d08e6 0x1db403e8e3111ed 0x9ac24e86350fae 0x16ac29085af1ac6))) (q (q (w 0xe9400480070802 0x192c47784230756 0x23de4c28909119a 0x22cc6a18e830745) (w 0x21c04d889706ba 0x23dc47384a5083e 0x3a647f80e90d32 0xe8e30485ef1c99)) (q (w 0x1f434cc2150c25 0x23dc290849d07e6 0x1db41d188e71ac6 0x16bc13586350fae) (w 0x2e3c47980e90b56 0x1c2678c6b11fe 0x108c1d583a50012 0x2334371864b11de)))) (q (q (q (w 0x1e2a085331c42 0x399a004c3e9083d 0x11d420d4007800e 0x1f60958501010e) (w 0x2412074c10714b5 0xff427f4007800e 0x152421985150747 0x3a1c34f43a59c92)) (q (w 0x14862678c6c8847 0x282a371c62b1ac1 0x23ac19d8a5101da 0x1c3c46680071c22) (w 0x241416b8e3d000e 0x282a371c6e3119a 0x1b8c459876d8212 0x3844475800711e6))) (q (q (w 0x23ac003876c8dc7 0x32d438447d79c22 0x1f5c45982d71c7a 0x23fc31c8007119a) (w 0x375a3ebc9050dc6 0x380447388cd878a 0x1b8c32588ef0fae 0x1e0038e1111d6)) (q (w 0x50a325c4d50a05 0x4b452e46e3820e 0x1b042dd47d78db6 0x23fe174831a91ef) (w 0x1b042df8e270b75 0x2e3e25d842094b7 0x20ea635c1a10289 0x3e4744483b8aca))))))))) (q (q (q (q (q (q (q (q (w 0x35660438144996b 0x4a46cc4d618252 0x37de0f185cc9b33 0x14fe088812d0a7d) (w 0x1c22700c74913e1 0x380e37986390e66 0x2c7a708c7310dc9 0xde418a4e278e76)) (q (w 0x38f629c84e09c63 0x393629c87351345 0x50a72fc2010635 0x31aa733c0390086) (w 0x369a635c007025a 0x369e36d805b00ba 0x1b92740c42d0af5 0x67c04e4e838ea2))) (q (q (w 0x50c0a08da7081e 0x12746b1440f9cce 0x1fd60cf88ef0fea 0x38826b1c1091931) (w 0x138c724847b0a66 0x1b6c26785030a0a 0x13ca710c905000e 0x20ee1d483a71076)) (q (w 0x51463587f511cd 0x38847458da707de 0x23ac36d84cf0a0a 0x274a3fac0071076) (w 0x2f4c12f883b9baa 0xc6418a82e7054a 0x1b541bc8d9f0e6e 0x23ec43287f51212)))) (q (q (q (w 0x1c29f8905000e 0x1fd604d81448a7f 0x76a473c78b03ed 0x23420d427984f2) (w 0x31ae4cc830a811b 0x140428183f91a9d 0xa7c33e4d4f8dae 0x74417182f89bab)) (q (w 0x277e15e89de9c43 0xffa744c6d9062d 0x1064210847d00ba 0x3a6e36885d89d17) (w 0x176c2ee86d707f5 0x335636b8cd49d3b 0x27ea3b4c6d90ed1 0x76a74fc36506d6))) (q (q (w 0x16ec13b8ea1808a 0x1aec752c5bd1d47 0xa440f94ea78e12 0x2ca2754c5c90b9a) (w 0x1e941a04eab8b46 0x3ab614a83230496 0x3abe1ab874b0e21 0x3ac625184af0035)) (q (w 0x97a759c9990611 0x1c34384827f065a 0x257c00a8d329d6b 0xc5402f80be9a67) (w 0x23d4179406180c2 0x1b4c26a8d6691eb 0x1adc07c84e49acf 0x12740c785909d6f))))) (q (q (q (q (w 0x3aae2f58eaa9d73 0x71a4e8c53713a1 0x1d943c2811f18ee 0x19ea3c2c7990f2a) (w 0xf9275dc2ab090a 0xf4c27c4ebd88c6 0x3b063158c7c9d7f 0x2cd25d2c1051749)) (q (w 0x141259ac1ad0352 0x43c6014ec3825a 0x300e1708b3c821f 0x222a5b9cb7309cd) (w 0x159427a4ec59932 0x2c961038b249d8f 0x1b641038377062d 0x3b160848ec49d93))) (q (q (w 0x21e24e6c9cd09e9 0x6a41e983ed1772 0x3b366d381449d97 0x1c22767c10916f9) (w 0x1b1417e4ed18a72 0x14f4324870a9da7 0x6c00f87c49dab 0x328c42a4ed7802a)) (q (w 0x3b6e0ea8ab29db3 0x2aea76ec4cf1c6d 0xe6276fc6670da2 0xd8462282af06a2) (w 0x3116762885d1bce 0x2174770c36d1061 0x18ac6584ee39d8a 0x223c0d681a70b5a)))) (q (q (q (w 0x3b1442e8de71dc6 0xe6471089de9963 0x2154658887506a2 0x6946f38361188a) (w 0x3116762885d10fe 0x1c3a3bcc7791871 0x1f12658c62b0676 0x1cdc6224ee389ae)) (q (w 0x21747708de6988b 0x31144478ec51bcf 0x3b160c88a9c988b 0x1caa772c7bb0999) (w 0x3ba63278ee78a96 0xe7a39dc73b13f9 0x31144454eeb8342 0x3bb6240801a988b))) (q (q (w 0xa8a777c1110a11 0x3bce0d08ef18212 0x2a825e1c4d31785 0x388277ac73f0cce) (w 0x3f45fa4e218686 0x14362868ee481fb 0xfea4ddc9bb0cc5 0x5025fac5db08fa)) (q (w 0x1b40a34ef78222 0x3bee1e284e69df3 0x394a5facbf51651 0x155c4184e538cda) (w 0x3bf60e582409063 0x277c3e2825f011e 0xba417381ff03f2 0x21fc0d28a0d062a)))))) (q (q (q (q (q (w 0xb9c18b4eff86f2 0x28b619d8a2c9e03 0x3c0e22e82810c91 0x21640d381ab05e9) (w 0x3b45754f05988a 0x3c260cf839e9e0f 0x2f42785c66f17a5 0x3ca598c5391662)) (q (w 0x2c00283410ee6 0x1632002c247048a 0x140b481611062 0x69c0d582f105ea) (w 0x166a122cc4510b2 0x68428f824788ea 0x1f1471e84550036 0x41c07c86bd0dea))) (q (q (w 0xcec5988b6f0e1a 0x1dce178853910fe 0x69c0d5824510e2 0x91662288591116) (w 0x20c6122874d1115 0x223c598c5550b19 0x1439b816902c2 0x11042964b6f9116)) (q (w 0x3c145b782f09e1b 0x6ac122883110e2 0x9166228859034e 0x331c23186a714d5) (w 0x2c9636c8b249063 0x367a5b7c4890b21 0x2732663c6d506f2 0x44436184f91696)))) (q (q (q (w 0x155436c8315062e 0x4e447f87c49697 0x80411f8e73011e 0x23fe16785f10db2) (w 0x3692787c2750c91 0x103c2824f118d9a 0x3c4e0cf83a0881f 0x107276bc87f1dad)) (q (w 0x3a4a1e4c3c90122 0x13547764e93824e 0x2dec4e585011436 0xf2474987c50256) (w 0x1b5c2d183ed0bb2 0x1f16122886d10fe 0x6c6b38b35111d 0x140420f8a1b08ea))) (q (q (w 0x21fc09583ef010e 0x1f1443c824510da 0xf2477185049ddb 0x6b40d485cd07a6) (w 0x2cd444786d31dda 0x91443687c510f2 0x4b4185885c8793 0x6a41e487c58222)) (q (w 0xf26122886d0356 0x3b66036809b1db1 0x29d42ba8ed71436 0x2c64765864f1ace) (w 0x1b4c1e488750352 0x9144368b35111e 0x6ac0d487c48793 0x21d6122886d0f8b))))) (q (q (q (q (w 0x140426a84751dad 0x107c50d88751396 0x91443683ed1db2 0x1dca1e4c3c910f2) (w 0x6ac6228859034e 0x195c222850c8ee7 0x1c6c2c484050d62 0x1414447854b07a6)) (q (w 0x1af437586f30a06 0x6b400581ab0d66 0x914436887d10c2 0xf4c56f400b8936) (w 0x152c0c58501027e 0x1c3429385890b26 0x1dcc438849b0016 0xbd417880ed0676))) (q (q (w 0x21b40d381ab10ea 0x2e6228859048a 0xf2644283c910d2 0x1a6c35184770cfd) (w 0xdcc12f86410a1b 0x1dce43f81a506ee 0xe6418a81f917a5 0x6941678eff0ee6)) (q (w 0x1b4530477390fe 0x1dcc42a8ca305ea 0x311442c81a70356 0x103c27247738792) (w 0x21b436d80ed099e 0x1dcc47f82f5048a 0x21fc0d281ab1b1e 0xf246228859034e)))) (q (q (q (w 0x3b5c31f8c8e881f 0x19bc336857317a6 0x21fc0d28abb18a2 0x223c369824510da) (w 0x91443683611dc2 0x6a4207885d14e6 0x6961e48c4510b2 0x6921e4c4cf134d)) (q (w 0x1af45a141a590ea 0x21a42f489cb18fa 0x6ac178833b0016 0x2164122886d034e) (w 0x1f1444281a5188a 0x3b5a005c24510da 0x1c9422c85730aea 0xcec327870d13a6))) (q (q (w 0x6ac0d482f10b96 0x311442c81ad034e 0x1bcc122886d0da6 0x2c43c8b35111e) (w 0x14f40a7400b910a 0x2ddc760870a829f 0xbc4281833b0d7a 0x21b40d381ab10ea)) (q (w 0x2c6228859048a 0x21d468385cc834b 0x6a40d286d710f2 0x696122886d035a) (w 0x16320d4c4cf17a1 0x152c002816902c2 0x222c17882f5034a 0x6ac6228859034e))))))) (q (q (q (q (q (q (w 0x69e1ab8546800b 0x12d40d5c1a10b35 0x15b42b48ed70a7a 0x2c0d2800510e2) (w 0x16122886d1116 0x3b5c005c12d1c85 0x1b6c2718e490a66 0x696122886d099e)) (q (w 0x6b60a2838d0629 0x222c0d280ed1e09 0x1cdc00241a59bce 0x1644581a5111e) (w 0x1f020d2c3ab0b41 0xeac3e142458756 0x103e39b8e3a8757 0x38422a3c7331dbd))) (q (q (w 0x1d2c0d345a18d92 0x173639e8c04834f 0x378a3b9c6cb164d 0x14cc43347c18db6) (w 0x1f1600e8bc28f87 0x18da42ac1091811 0x1b4468146378c36 0x217639f8ce890b3)) (q (w 0x2f62430c2bd1d09 0x1d3460a48678db2 0x11ae2b1846a90d3 0x1a52436c73f1b89) (w 0x10cc2be46958e6e 0x1ad42f045798af2 0x134c687457d8bba 0x178621788588bbb)))) (q (q (q (w 0x11aa1bfc37f10cd 0x37c584446b891a 0x21660df89e4891b 0x2852433c01f1a39) (w 0x21c62a2810d1336 0x1c4443acf0302f9 0x3646528a7690f3 0xbd417882890646)) (q (w 0xb5c539830b043e 0xbc243ec00503d6 0xb5c43e821f04ca 0x9417a487d83d6) (w 0xc0c00382d710fa 0x167c0f5887d8442 0x310430e887f837e 0x1e543178662910b))) (q (q (w 0x222e00287db0c3a 0xbd2122c2450d61 0x7ac185488f838a 0x266e22a871091ff) (w 0x2cf250ac1eb1775 0x1adc35c8b7f1bb2 0x31aa53bc1090dca 0x19643cc4adf83d6)) (q (w 0xb6c16c871b0eca 0x18bc2d482f50d52 0xc941834b09800a 0x2aa42e543258646) (w 0xf42144c28b0512 0x3924554c0450b6e 0xec2593c10916fe 0x1b1401b8901010a))))) (q (q (q (q (w 0xf642e44b35835e 0x24d4620889e9687 0x167c5a14bc391aa 0x10142638c1697b3) (w 0x251c6694c0589e6 0x19041ac87109813 0x4ac09387d0982b 0xedc31685aa988b)) (q (w 0x280c2714c518d56 0x45c16f830a98fb 0x4160828da285bf 0x328e09380f70281) (w 0x51a669c1091b69 0x7f41d24ce98342 0x10e45d882371556 0x37ac0a1816f071e))) (q (q (w 0x23c0078013028e 0xd3c1a882e10d72 0x26a408481cf0602 0x164a087c10f0d8a) (w 0x64453643a58322 0xeb42a484e69557 0x262a681c42b086e 0x6345364d078aae)) (q (w 0x15742ab89309a1f 0x21042aa88529a3b 0x363e4c58d1d9a3a 0x6bc0848b351a05) (w 0x368e68e858c966b 0x36d6404849d0b15 0x29026e2c5271b45 0x4742b28dd986da)))) (q (q (q (w 0x379e0fd82369bc7 0x24fa708c0fd0bb9 0xb9417d8e3b86a2 0x33fc49a4e858212) (w 0x2c9c4ef83b51476 0xb8c46781b709ca 0xbec18089330d8a 0x4ac43989391c16)) (q (w 0x206408480850286 0x233e71d810f1d0a 0x2cd251dc18b0b1d 0xd44087823f1ce6) (w 0x51a59ac1d1069e 0x1772117c38f045e 0x74411f8b350136 0x34fa117c109045e))) (q (q (w 0x379c12f4b3587fe 0x340c21c808513be 0x6cc36282e502de 0xd341a88343069e) (w 0x43c084830105fa 0x340e1d88d029bcf 0xa940fe8aa11669 0x5bc21c843304be)) (q (w 0x340c26985dd024e 0x43c1a883430726 0x89c0e481d1035e 0x51c0cf8a430456) (w 0x379c114814300ca 0x2e2c5f343438212 0x1941a182fb1bda 0x379c08482290286)))))) (q (q (q (q (q (w 0x21446b7892e8687 0x62c4db8527119e 0x2140a1812b1b66 0xb9436284e5075a) (w 0x379c0d7810f05f6 0x323c6d14b358212 0x50c324812b166a 0x36cc0428a4b0316)) (q (w 0x26dc1d683d10a4e 0x1b141728e4909ca 0x233c087810905f6 0x379c0e481d1035e) (w 0x128442641c98686 0x16342c985570fd6 0x1ca468e4b35925e 0x35be35e86b70a96))) (q (q (w 0x131c6b784f5125d 0x2cd429389b71adf 0x292c6b78b269b47 0xd44467812b1b46) (w 0xe4c1c2819f0316 0x8cc0a18111028e 0x379c1a181c9045e 0x292c59a4b278212)) (q (w 0x340c29385dd024e 0x62c0cf8b2710aa 0x8bc11981470286 0xd0c0e48351069e) (w 0x233c6f381af03a2 0x203a087c109021e 0x1fa20e4c7eb0322 0x7260e4818d031e)))) (q (q (q (w 0x1b442f186251605 0x128424e8918845f 0x5400f87ec8687 0x165a467c8050036) (w 0xa443474247848e 0x1a9c6e74b03850e 0x2cd61008b70964f 0x1a2c34782670c6d)) (q (w 0x133628884cc9a07 0xc2418380510245 0x19403485009adf 0x16402e85009b47) (w 0x111c31789fa9bcf 0x38ee00285af0b5a 0x39ce36b83ed160d 0x3a161b6811d0619))) (q (q (w 0x1c6a046c3c70119 0xf92760c6ed0abe 0x158c4fd47b98f72 0x52765c0050abe) (w 0x1c2276bc4b70956 0x163276ccbed0c8e 0x2c8276fc5910882 0x1447c4b21800a)) (q (w 0x30ae0028c2a91f3 0x323acc0050eb1 0x143ae400d800a 0x1d9e00287668ebb) (w 0x1d923afc0050ebd 0x143cc4765800a 0x1e6e002879a8f33 0x1d8a3cac0050f29))))) (q (q (q (q (w 0x143c84763800a 0x92e002824a8f23 0x27ea5fec00517f9 0x1415d49fb800a) (w 0x1ece00287b28577 0x36e264bc005192d 0x147564db9800a 0x3a7e0028e9e9d5b)) (q (w 0x1e1247ac00511e9 0x14542bb4005800a 0x3b861e3841c8f0b 0x7d2771cab505e5) (w 0x1f22776c7650f1a 0x3bfe78687c98f76 0x3912781c5150af5 0x46c27a4f058a66))) (q (q (w 0x8042f585da9e1b 0x6fc44e4f158b46 0x25411b4f179246 0x3c6e0f182369e33) (w 0x3c7648e849d1015 0x1a7613d82710d39 0x1e1a3b5c7590ed5 0x7ca3c3c1c70eca)) (q (w 0x1a3a0f9c7950f16 0x1b2c4ad4f1f8936 0x6c40c4f218d92 0x3c8e49c801f002a) (w 0x172a792c767084d 0x140a793c30b0d5a 0x135e26b86db025e 0xbd24cdc4531335)))) (q (q (q (w 0x3c2c6cf4f29837e 0x8fc01b82389e17 0x3cb635f87089e57 0x3cbe140827f02f9) (w 0x2712553c1b1154d 0x3cc60958da31bce 0x1b1435b812d0631 0xbcc01587869e67)) (q (w 0x29c065478785e2 0xe7279ac08b1862 0x13ca79bc27f04ea 0x275a79cc56307aa) (w 0xfe42ef49d78eba 0x1efa79dc6d70406 0x2a3279ec5530a9a 0x2a3618a8bf703f2))) (q (q (w 0x34b279fc37d0e5d 0x34b600a8c790da6 0x13a272fc6d91cbd 0x106a7a0c3c7020e) (w 0x3d0e1e384e9006a 0x178a7a2c1bf0449 0x18a43854f478402 0x1b6478a4f498c46)) (q (w 0x188c2f48e709e2b 0x26844254e718c4e 0x3d3602e83fa9e97 0xe0c7a7cf4912cd) (w 0x3b44f24f518716 0x44410c813d1ea7 0x1b416b830914e6 0xbec6f68d929eab)))))))) (q (q (q (q (q (q (q (w 0x386a7abc1091b66 0x386e31386250462 0x36c42ed80690bb1 0xb942728ccb1c36) (w 0xc0417d86b90d8a 0x386e313862504a6 0x1ede3df87b707c9 0xc6a60ec6b91839)) (q (w 0x7ac1834f59825a 0x267c46e4f5b85ae 0x36160928d849ebb 0x3d7e0a280df028d) (w 0x3d8609281290f59 0x102a7b1c5bd128d 0x15744254f65962e 0x3da60f582229ecf))) (q (q (w 0x89258bc1b7162d 0x6dc48b8f6b80f6 0xabc2dd85c10bf6 0xb4446786270c46) (w 0x3db62178439086a 0x33cc3e08b0b0f59 0x7ac1e983d911ba 0x10d42178223080e)) (q (w 0xf3c48b807b0872 0xabc7b683b5078a 0x10d416888cf114e 0x1eb27b6c42f0872) (w 0x3dbe7af81450256 0x1b747b8c3c50c29 0xbac3634f738b8a 0x42408384dd1ec2)))) (q (q (q (w 0x1b7c0a38f5f028a 0x16f42e08f7312c6 0x87c11181b700da 0x189c311825d0c52) (w 0x41c7b046df914e 0x237418a806d028e 0x258e0f188a703d6 0x18547b9c74712cd)) (q (w 0x16f42e083c50b8a 0x1b7c4b18225036e 0x3d443138623055e 0xe5445389471eda) (w 0x16f47b885c08dbf 0x23724b1c6270c46 0x1c9c36a8d499a92 0x348a7b8c6250c52))) (q (q (w 0x3bc35484970ebe 0xbdc178868f03da 0x14e40118f23043e 0xcec41388c303b6) (w 0x3d241ab83510e12 0x10d4217862904a6 0x23ec31186190872 0x259c32881b7114e)) (q (w 0x258c0db8f7112d6 0x257c2e28f51055e 0x1b7c45389471eda 0x3dc60f58a9a9a47) (w 0x23727bac5ff0dd1 0x245c1ec8b2f13fe 0x229c4fe89291eea 0x3db44af8d230dbe))))) (q (q (q (q (w 0x1b243934b2f928e 0x1b7c6918b2f12d6 0x1b7e7a886250c52 0x6dc0df8b3d1185) (w 0x1eb2597c2af043e 0x7ac5974d2381f2 0x1c9c35c86d511ba 0x18a43128f51114e)) (q (w 0x1cdc4b34b2f8dbe 0x3dba597cb2f1edb 0xc327bbc147020e 0x212c46e81eb06da) (w 0x842186c111025a 0x3da446e83151b4e 0x229c2e2825900da 0xe541c78f4e9ef3))) (q (q (w 0x3d441578f79028a 0x229c597896b061a 0x10bc21a843919e6 0x3d3e0f58a7c861b) (w 0x3de618b8dc90631 0xc5a53bca770dd1 0x3726170831d1b92 0x25ac0f58e851095)) (q (w 0x229c46e830d165e 0x3dee4d48cd29d0b 0x77460e838f166d 0x372417082531806) (w 0x17147a882591d0a 0x1eca601c6df0b4e 0x13d41ec82f50996 0x212c2b284f91332)))) (q (q (q (w 0x78c0f683150222 0x38946538447043e 0x2cbc4b58f51055e 0x229c36f81bf061a) (w 0x33a2186cc031186 0x30760488b2f820e 0x230c0df830d1a91 0x229c36f82af1806)) (q (w 0x245c5558f22861b 0x10bc07682a30a72 0x24e2151c439086a 0xa8c52846df8a72) (w 0xcec1c78357104e 0x1b542a5870b11ba 0x1cdc6cf89a30e56 0x10d416688cf0c46))) (q (q (w 0xb3c4af842f0872 0x18a43128f51061a 0x336439b8f488547 0x212a555c25912ce) (w 0xa8c4614c03823a 0x1a3a151c9671556 0x1d347918d498942 0x1a3c25086de9b93)) (q (w 0x188c31482af0e12 0x10e421a82cd119e 0x257c4b38651085e 0xa8c4b5830d059e) (w 0xb3446782af1b92 0x19442178439086a 0xb3c4af82a312d6 0x43a151c967061a)))))) (q (q (q (q (q (w 0x378c425430d9de6 0x372636887268dbf 0x1ee2742c6df11b9 0xf4c3ad47b98ece) (w 0x1b642f1875b863e 0x1b4436f896a9de7 0x16ea36fc6d911ba 0x3d127bec6270c46)) (q (w 0x245c6048f7f80f6 0x10d421785ef0bca 0x6fc7b14f818872 0x3e0e1128f63836e) (w 0x233c31182af00f6 0x189c16788a705a2 0x3e1621784350872 0x3e0e31386231f05))) (q (q (w 0x3a862de8ea10b75 0x3e1e313862304a6 0x330449486df0bb5 0x189c7c289170dbf) (w 0x3e1615189530c4a 0x3d8e0f18f63043d 0x229c31182af1f0a 0x254a7c2c627059e)) (q (w 0x16f2738c2a31ce2 0x10141e9857d044e 0xed47388917093e 0x189c31186251efa) (w 0xb3446782a312a6 0x89e2178439086a 0xc2c36b8c031251 0x3b45764e7185ae)))) (q (q (q (w 0x1c403b83b51612 0x25ac20484050e32 0x17646cf83d307f6 0x237416b83071ce2) (w 0x18640f182010406 0xa8c4a98f5111f6 0x259c34786250c4e 0x233c48b849f0d22)) (q (w 0x89c60482af059a 0x10bc21c8f8512be 0x78411e4077886a 0x15f474e805d001e) (w 0x10d4312825300ee 0x89c15189530c4e 0x1de7c2895f05da 0x89e31286270dbd))) (q (q (w 0x237416b8c030615 0x24a411381e30402 0xa8c4a980771982 0x3d8a03bc6250c4e) (w 0x89e31388a70c46 0x302442c80ed1df1 0x176c36c8f8711ba 0xb4c0cf8f83044e)) (q (w 0xabc7c28077114e 0x10bc12c862504a6 0x254c3138439086a 0x233a03bc2ed0546) (w 0x10bc15782d11f02 0xa8c4a98439086a 0x1b40888144844f 0x1b7e16b82230616))))) (q (q (q (q (w 0x3d54584c36d1095 0x229c11382d3033e 0x300e12c825300ee 0x2c260888b090611) (w 0x1332660c2d7028a 0xc2438f86b109da 0x26340d283650dde 0x1eb2266c765001a)) (q (w 0x35c66080810116 0x6fc0dc81bd099a 0x1b7c0f48c03044a 0xa8c47d8619055e) (w 0x89c169819f05ae 0x9641298077114e 0x1b446cf8966899b 0x3d4431284cd12d6))) (q (q (w 0x25aa266c2a312a6 0x13e42a585650e5e 0x4b41e989291096 0x1b6418a85e30222) (w 0x189431484cd11ba 0xa8c4a98f510c4e 0x300e07f813c899b 0x33063d68f611421)) (q (w 0x6fc4a383cf0b81 0x189c311821f036e 0x330415781e3114e 0x254c26685d30416) (w 0x174e7a880770546 0x89c169819f0dbd 0x13340f185d311ba 0x96412982af114e)))) (q (q (q (w 0x16a417a422780ee 0xf4c09e840501da 0x39c418585e30222 0x133616b86270c4a) (w 0x1c6475681690b11 0x4443a683091e46 0x3b419d813d0736 0x174e16b89e505e2)) (q (w 0x157c36fc11709e9 0x1d743cb89290996 0x7d42f187890dae 0x102c202807107a6) (w 0x13342e981c50b52 0x10bc31286590cae 0x189c30c8439086a 0x18b424f895311f6))) (q (q (w 0x367a266c9670c5e 0x3a3c38845a98da2 0x6841ca838f1e46 0x85431184cd0316) (w 0x25ac3478235045a 0x127c34889670b52 0xb3446785f7122e 0x3024167895f055e)) (q (w 0x10e403b82270bd6 0xa8c4a98435085e 0xfea11ac6251ea2 0xc542f1812d0252) (w 0x8b411a88dd0db2 0x189403b82270bee 0x254c7a88627086a 0x336470d40778546))))))) (q (q (q (q (q (q (w 0x96403b88c30212 0x2bfa03bc2a312a6 0x67c0a242278d96 0x8d6032820c845b) (w 0xa8e09380f90285 0xeba266c12d0289 0xc1a021c04301c2 0x133c71e45d3956a)) (q (w 0x14e42678dea919f 0x189436c8f469c37 0x41c6914e718c4e 0x9a413685ac9a47) (w 0x3ab64bf89789d3b 0x30aa77cc097083d 0x2c8a7a3c2d905b6 0x1dac03f4b2387b2))) (q (q (w 0xf8408f8b6a80ff 0x2dae08e898a8ed7 0x174a7a8c12d0629 0x1a43e04f5583d6) (w 0x39927b1c211041e 0x1a41fe4e6580d2 0x3e060df8ca69efb 0x1b927b9cf730dd1)) (q (w 0x6dc17b4f838d96 0x3e261ec8c729f0b 0x271c303891712be 0x297c4534f8b9ee6) (w 0x2f2a7c5c2d71f16 0x229c4af891703d6 0x3dcc30085f90bfe 0x2f2c7c589469797)))) (q (q (q (w 0x1b344b588dd1252 0x254c6d286c90d9e 0xd4419d88c31f06 0x3dba5e5c7471e92) (w 0x328c08287ad0102 0x149c3b64105833e 0xd3e1a788269947 0x2d0a7b7c2170b95)) (q (w 0x259a7b9c9790d56 0x126c5654bcb9796 0x3e2e08185489f07 0x25aa7c6c1030281) (w 0x15dc7374f679ece 0x18bc31689fa9cdf 0x3e4604081449f1f 0x2d525d1c1eb1745))) (q (q (w 0x1040ed4b55876a 0x308e61182409f27 0x13d27cac361186d 0x196c38d4f978222) (w 0x1d8c3e94f998ab2 0x7b41f08bb89f37 0x18a43a68ed09773 0x85c6534ed18c46)) (q (w 0x7a43af42179632 0xd5c3874f9d8f2a 0x3e8632c87949f3f 0x3e8e34782670d15) (w 0x1e227d2c4490d15 0x3ea60fa8fa78f22 0x189431486d51905 0x3eae36b8a5c9907))))) (q (q (q (q (w 0x24e649c8ed112cd 0x2012768c3611e95 0x259a7a5c591093a 0x25ac7428fad9ac6) (w 0x3ebe35285ca9d0b 0x38ea7d8c65115fa 0x17a44af8947037e 0x3ece47d86190bde)) (q (w 0xe7c3ab87051e81 0x24e42c08077072e 0x2a744024fb59796 0x3ede49c818b033e) (w 0x2a742448d791009 0x209c563818d0b22 0x1d5c7b08357062a 0x3edc1cb839f1f6a))) (q (q (w 0x10d421782530d02 0x2f2c49c858100ee 0x1d2c4b34f619096 0x3ede03b839f1f6b) (w 0x12247dccfb50d3d 0x257c7db818b0b22 0x1dc31186251ec2 0xd5c4134f619272)) (q (w 0x1a045368757031a 0x3ede49c85811796 0xe7c7db8fb512bd 0x3ae4402819f072e) (w 0x155403b8f61122e 0x24e44258bf311ba 0x3d8674288c312d6 0x254c36c8fb30bb1)))) (q (q (q (w 0x189c3128a370cb2 0x7242c84fb38e42 0x293424484bd1f6b 0x3ecc4af874b0d3e) (w 0x24e403b86230c4a 0x149c7cf8d789f67 0x94c3408f83097e 0x188c21a842f0c52)) (q (w 0x245c49c858100ee 0x6342c84f9f833e 0x1a7c5268489104e 0x2b1c7cf895f0e96) (w 0x20144a986d90bc6 0x3ecc48b8eb912f2 0x1a9437783d308d2 0x30dc38f896714d6))) (q (q (w 0x3d841b0897f0e42 0x229c4258bf311ba 0x189c31184350c4a 0x24e44b5855500ee) (w 0x1a6a413ce851186 0x257c48b86090e96 0x39c44a98a3712f2 0x25fc4b38a6b07a6)) (q (w 0x209c7b083610702 0x188c12e82590c4a 0x24e44b5855500ee 0x2b1e304869a904f) (w 0x10e421a85771905 0x209c49c84eb0b02 0xc1475f822e9907 0x974441825303c6)))))) (q (q (q (q (q (w 0xc240f589530c4e 0x155c08e8c6b1332 0x320c46e884b1272 0x43c4534883904e) (w 0x24e42c088c31106 0x1d643b880f29107 0x18942bb872a81e7 0x24e42c08439086a)) (q (w 0x209c2758ed11eda 0x1dc64418c8311ba 0x172a3b5c1f10ed5 0x3852413c28d052a) (w 0x1034282488381da 0x62c0cf8f4a9907 0x16f464189170282 0x6dc0df89470b82))) (q (q (w 0x188c17982f101da 0x1dc449489390c4e 0x335c18c88c305aa 0x24a409686db1e66) (w 0xe5a641c8a70ee2 0x1dc0c58191069e 0x328c2c6434f9272 0x20121a7c939069e)) (q (w 0x1dc4494834f020a 0x20140c7884a820b 0xd3e0c5893914aa 0x17041e9806d19f5) (w 0x188c2678505027e 0xd3c48b818b0c4e 0x328e3b8892901da 0x1a0415d88831ed1)))) (q (q (q (w 0x254c30a836506d6 0x1b4c36b8f8712d6 0x2f2c45386191946 0x24a4076834f0316) (w 0x1ec7b248838ee2 0xd3c48b8883093a 0x229c49c86270c46 0x18947dc434f81da)) (q (w 0x220e24480770c46 0x245c402819f14a9 0x220c4af849b0942 0x41449c834f0b22) (w 0x178a1a7c0ed06c2 0x1b4c397895309fa 0x2c24185896b03d6 0x18943148111046a))) (q (q (w 0x2374453862704b2 0x6e41a789469107 0x220c17881b7037e 0x41446182d714a2) (w 0x24a41b08c8311ba 0x43a1a7c8a70ee2 0xd3c49c8a558b02 0x298653082f29613)) (q (w 0x7fc16a8cc1011e 0x4b436d83150632 0xd3c3b8892906c2 0x502651cb091186) (w 0x391a67dc0ed0316 0x127470ac805033e 0x33ec2c88e2d122e 0x8da67dc0ed1272))))) (q (q (q (q (w 0xc2c3d681e3011e 0x1dc088812b024e 0x294417881b719f6 0x24a465188dd05ae) (w 0x2c24461834f0ee2 0x9645558380869f 0x4167d6810504ba 0x179448b8a9912bd)) (q (w 0x176c4a383d307da 0x6fc10c86d70bc6 0x3d6c17881e312a6 0x189c31282d714e6) (w 0x8663b889291272 0x5041c2838d1e91 0x259c55a82f301da 0x2374641837912d6))) (q (q (w 0x230c453834f0432 0x86446e4aab820a 0x24a44538aab025a 0x414461834f0ee2) (w 0x212c75c8e148433 0x7fc0838cc09557 0x2972584c6db062a 0x10d458483790af6)) (q (w 0x1b6c49c85810872 0x38b455589169613 0x2012555c9391612 0x1dd404a8d6f1d72) (w 0x38b43ae8237122e 0x14406c81b70056 0xc2417880ed03c6 0x237416b8a5114e6)))) (q (q (q (w 0x24e403b88fb1556 0x230c1a787711252 0x3d7203bc219020a 0x24a403b8111025a) (w 0x414461834f0ee2 0x254c36b8c4a80ef 0x189c31281e303d6 0xc541bc857a8433)) (q (w 0x160421c84350fae 0x17ec4b1434f9272 0x21640ed894714ca 0x189c12980ed020e) (w 0x94e45388c31796 0x251c0df859f10f9 0x237410c82531c6e 0x272c4a98f63069e))) (q (q (w 0x24a4267861904b2 0x41446188a70ee2 0x149c24d85888433 0x1d2c387895f04a7) (w 0x24e431186291e92 0x8641a7c91712ce 0x220a10cc0770676 0x2374088830906c2)) (q (w 0x4b446e82d7025a 0x230c3b889290432 0x1b4c2bd4105820a 0x30c1f78f310a0a) (w 0x38b43fa8d23033e 0x160421c843504b2 0x3e3210cc4cf1272 0x8641a74259832e)))))))))) (q (q (q (q (q (q (w 0x1dc19d87711252 0xf1c48b4219820a 0x1d2c4af84e514da 0x3ddc0c589671e92) (w 0x1eb404784cf1a46 0x41410c812b024e 0x24a449c80770676 0x18a464440778ee2)) (q (w 0x152c3b889290c4a 0x26947b3410580ee 0x1dc44948939099e 0x29ca10cc0770a96) (w 0x5dc2a4434f83c6 0x3ddc01c803309d2 0xe1c39b838d1a46 0x15744b58d2d020a))) (q (q (w 0x49c6b6884b0f5a 0x1dc2a582190256 0x10bc12e87711252 0x24e42c08439086a) (w 0x13c02a822280ef 0x47c3b3410587ca 0x97639a8c2c8433 0x256a1f2cebd09e5)) (q (w 0xc765df831d0db2 0x884112828703ed 0x10be02a8220850f 0x10d638786eb0e35) (w 0xe7221cc68b12b9 0x92c3d24619855e 0x189613286238682 0x189e2f784bb0831)))) (q (q (q (w 0x2882314c0870f9d 0x1d341d041018202 0x79c4fd473586a2 0x239c3ca477187be) (w 0x1e961bc83188eeb 0x1eb67d88bb3146d 0xe6a402c20b0bbd 0xc62425c70d1516)) (q (w 0x21f635986eb19b6 0xdcc1bb81b104bd 0x220e03b83190636 0x1c4465b862b0b61) (w 0x229e0128cd08b63 0x230e012802b0449 0x1886310861f0d61 0x6843a68d2f16f9))) (q (q (w 0x237664c835111aa 0xd9a473c1a10e69 0x19ac2f143678dde 0xbdc136863491f7) (w 0x252248bc1bf11d2 0x1dc46b88771b42 0xb5c0dc898c9253 0xc8c38f4939837e)) (q (w 0x99410f49478dde 0x1e9636a87a492a7 0x205a0d2c1a50d61 0xde455d495f86ae) (w 0xac43ca49638daa 0xd5c4174967856a 0x263638385c092d7 0x250445d89bf127d))))) (q (q (q (q (w 0x232470188c49443 0x2392555c8cb117a 0xc02584c8cb1932 0x2c244bb4bb399b2) (w 0xcec7c28be49613 0x10ba5dfc63913e2 0x12c110404f809e 0x12e02784f700a2)) (q (w 0xf62e0803d04f1 0x13e36a837918f5 0xc5a13cc74d1281 0x9e2217c1b30362) (w 0x1b411142798e6e 0x6e419f82f689ef 0x2f9616d87669797 0xc240f587170489))) (q (q (w 0x199c6e442458616 0x1b541bc87288e2f 0xf6c03984069897 0x22ec3a488c480e7) (w 0x1c5432881a49907 0x1c5609487ce834b 0x16ea651c6bb0b75 0x45c6264cb78bca)) (q (w 0xbc0148220989b 0x2df2014c2df0ece 0x9e444889410342 0x334632381da9983) (w 0x32da660ccc11195 0x1dc4be4cb78b46 0x97e03b825e92fb 0x1fda05bc077016d)))) (q (q (q (w 0x1dc55047f780ee 0xd2e03b834a9543 0xd1253cc07714f1 0x1dc59c434580ee) (w 0x287603b8a1c9673 0x2d9a1bec07706f9 0x1dc5e94b6780ee 0x29ee03b8a7a97a7)) (q (w 0x525fbc07717ed 0x1dc60f401580ee 0x2db603b8b6c983f 0x30c250bc077142d) (w 0x1dc00d4c3180ee 0x7e03b801e8037 0x345a5ebc07717ad 0x1dc68f4cfb80ee))) (q (q (w 0x2f8603b8be09a2f 0x1a52436c07710d9 0x1dc694469580ee 0x217603b885c9a3f) (w 0x36825e0c0771781 0x1dc44c4d2380ee 0x2a4603b8a909133 0x21a2676c07719d9)) (q (w 0x1dc75a486980ee 0x277e03b89de9a53 0x3b5a696c0771d61 0x1dc4334d6f80ee) (w 0x368603b8ef490cf 0x3cd270ac0771e7d 0x1dc5534e4780ee 0x39c603b8f0a954f)))))) (q (q (q (w 0x275a03bc0771519 0x1a42546c53f01b2 0x3a1634586650562 0x3ac60cb81a1103d) (w 0x1f9275ac01510c5 0x237445d4ebd96e2 0x34bc60f48dd927e 0x7c3f24c1f86a2)) (q (w 0x7c3e74ebf802a 0x7c00d87e69da3 0x6c75a4ed7802a 0xb144be4eb5803e) (w 0x102277ac39b0742 0x2184589407180e2 0x6c475e4f0b83a2 0x740d980130032))) (q (q (w 0x3cc61a389de9d7b 0x1f1a79ac85d1409 0xe7a79fc015003e 0xd541a3897d13be) (w 0x3cd277ac7371dea 0x3cd61a88d2f0e6e 0x20f27a4c1a11de9 0x3bd400e80130032)) (w 0x7aec9d51e97 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,8560329696078257004680),(5,1108003719927685303),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,1012661248817965633038679588870),(30,71335072983970160288530573),(33,7342691439533838475398),(37,391858250309730311),(39,140204712902839),(48,927845989125062799),(56,360328107061813255),(57,391853304319385607),(59,77076031587433920668647574),(62,7933032307332180639879),(63,21763099804354644795244548),(70,936859236700397701),(85,66498484090639526938181777),(88,7527046278734169563268),(91,4422080338314117699579800034803847),(96,105014636109975),(116,15369650309),(121,2435096330065307287556),(126,125906229469331),(128,139100503318685),(130,98531217785703672605704233),(135,15033868457),(165,46857153055949163572167315174467977228),(166,9224371956933029240979),(167,9445872500153832145056),(170,138003609215111),(183,9298167939327006572692),(184,102265387180181),(186,66800826099900788803485832),(188,66498963579883003948712076),(210,1000293939306824141793743487026),(211,139104395829405),(212,139103322169492),(213,140752589652176),(214,1157525720689459336),(227,10773348923201055662084),(228,85771571437601),(237,810742502202318980),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(249,262460819745340580137078677510),(250,10847144907794660253702),(251,10847144912193109417990),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981531652230),(267,4058770141607484596265),(268,123615875086332472095555588),(275,16711999713),(278,10067517576),(279,631419243840446821342454792354),(282,819750800968704151),(290,8275537585286510760625446454632470),(291,1153045214430617760),(293,1806001728584532012),(297,995357646566178889),(300,1286294),(302,9408979023552627589310),(303,102266259734690),(313,1035950524204638342),(316,141304223744096),(323,88859811120683203371794438),(324,463901001477644326),(327,30239925592079),(329,112713432014996),(337,14429610120),(349,33853833920188962826453008),(367,47832447107091),(373,837769598330101906),(390,13490364585),(393,125355601207437),(394,104465886920854),(398,7010587006257308090470),(402,33539064520742),(410,1108009767241474203),(411,423386198426705951),(417,1080973868241920017),(418,103915527094429),(421,1139514621251829917),(423,91813382119477),(430,55529833930793),(435,69825297080351),(446,1148522920622260386),(447,1153061707843035311),(465,609136020754357694537387278470),(466,436899746758762513),(469,216060880781411),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,1459208065542299652),(478,1459221259950268420),(484,118210990080133),(488,1026932878649892996),(497,12027664488512367419431),(498,807167736690847856388574085126),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(519,140204712960173),(529,633902378027517763353822347440),(531,15053020595190753755202),(533,923326993851793540),(535,135252682399907),(536,932334193106534532),(538,76473265944723366846775390),(539,986377388634980484),(540,1080924390957080656),(541,119860593524899),(555,887303695062114436),(557,8154397739816322244744),(563,463924644199129120),(565,572019280922140745),(566,463924644064911433),(567,136905708085417),(568,463918595744276488),(582,1108003719121903763),(614,118209782218888),(619,122060220588179),(635,75319768064038),(640,122060220711062),(643,1013428127551529110),(646,633902075796053850299794063534),(655,139103322226908),(656,140202162643145),(671,67),(675,1148557009375518910),(700,139653010940118),(702,1071984270166769830),(720,17114833145),(722,15436906723),(724,1148557009174192318),(728,633901772789619494721535385668),(742,1148550411231920335),(745,572008833883758630),(746,136905171460325),(747,131404995559591),(750,125357748822163),(752,9408924972109419585698),(770,16712081609),(780,1153025970829262897),(784,7181320242),(785,3910984495092619116572),(786,3910984495092820459548),(787,8892371098750475092164),(788,1135017616814973060),(793,1639371844329701452),(794,1639371844329504812),(795,32946918338680239438708780),(804,1080994217999302828),(805,1108007568822427798),(806,1135037413527748780),(816,13503521126143398363182),(817,13503584177088541343790),(818,13503584176538181550126),(828,1144046262788341934),(829,1080995317645164718),(830,1144046262788145326),(831,1144045712428351662),(842,9408979023553701068962),(844,9150634525732254580777),(846,8892402627796626940069),(879,423386199232012307),(881,10067443845),(894,1144052860663316666),(906,1135007721545941124),(907,9445881521099398504638),(917,1153061708313116862),(918,1035927976699158551),(922,1139534412931006624),(924,17114800353),(925,17114800343),(940,1751936540138848260),(941,609126650398519927660924878935),(942,1769950938648330244),(943,1787965337157812228),(944,140750106255527),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(948,9224412492627606724791),(949,56630687752199),(950,14765711541),(952,144296839210555928168030771995941166981159),(953,16711999689),(954,262474118076966323544475885574),(956,84326745359715936150102082),(962,1008928926910300366),(963,2028404386586195586886435954900998),(965,3252519),(967,3350823),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,1842030525603495980),(975,3350833),(978,140200014921878),(979,3187007),(981,123617351082567947746918430),(982,6752183940748373975134),(984,3252549),(985,2804229396311583113222),(987,2150187984958800258232302042628102),(988,252563344724350999821138575364),(989,14794766178158820032578),(990,14942340130748496445506),(991,14610298737421724516418),(992,118210789040263),(993,1153060609002791112),(994,110513066672275),(995,756685010740740136),(996,12876304794493026664514),(997,1026900988382969956),(998,900800198816596040),(999,138548264091780),(1000,1143994578694602878),(1003,14899929271),(1006,1080944183911415920),(1009,963850593599782998),(1010,819735405523927094),(1011,1035908187637710950),(1014,657604719426961424),(1018,110512261300374),(1019,1040435979809554582),(1026,74357498236005667501957255),(1036,1008886589873487968),(1043,56631426015279),(1048,4685909891720273322016),(1053,9445881522745243041965),(1054,80273342496798),(1061,77380587498732847067291742),(1066,990891434696556676),(1068,454893802491289620),(1070,9408979020801566482594),(1072,9445777897071450554528),(1073,810728206269186100),(1075,981897982156251301),(1076,1139534413065109649),(1078,9408979023553700995234),(1080,140754468380829),(1082,594282856124500891624589729940),(1084,5192923328738667914020240177209492),(1086,9261089781600605954142),(1087,3911173669917072728105),(1089,1107986125593870486),(1090,463926290647785513),(1093,980486596373007170792585642030),(1095,454892702778163205),(1100,1148557005482639520),(1107,22542538678277),(1114,8486470663287281696936),(1121,26391030702085),(1126,125908847091913),(1127,139103322169540),(1134,1008887686834339892),(1139,139103321890992),(1140,486444288650321940),(1142,486444289657053225),(1144,454900949786730537),(1146,2150098844208105591415719610859524),(1147,1062977070777917636),(1148,2150098844208105591415721020260358),(1149,74357830277398994273820838),(1150,1085493419378811016),(1151,463901001544704022),(1152,8412530547011919970441),(1153,1116972980930379896),(1155,1117012568181407864),(1157,8892362091551219843205),(1163,110016382110509113201205268),(1172,9335079409980520824886),(1180,172881056005563541084963187352185109266436),(1187,69825297096763),(1193,274744319032999972),(1199,1139514621787815964),(1201,1153061709319880887),(1203,14610330271413866733609),(1205,1144053406257627164),(1212,463922444504809545),(1213,463924093772251215),(1214,140200551743650),(1215,69825297276990),(1216,1148541614803255456),(1217,12148162717),(1218,1148536116574019782),(1219,463918595274473480),(1220,463909248217432086),(1221,463922444504735766),(1222,76473007717346079250292900),(1223,1071984270166614182),(1224,1153061708313116883),(1225,887309742778802308),(1226,102265051635861),(1227,572008833883758614),(1228,51682885394454),(1229,1153060606586691772),(1230,1153060608667254932),(1231,34088551882774),(1232,391847256133115935),(1233,1153061709319864540),(1234,1148539965200285846),(1235,115462211010693),(1236,115462211281029),(1237,140204713017564),(1238,1067452075250319412),(1239,17249017952),(1240,1153060609405583580),(1241,60480052568134),(1242,140204712886460),(1243,14765670581),(1244,17248010360),(1245,2555860942180513008015369606545454),(1246,10805313566),(1247,140204712886453),(1248,1148541614937571488),(1249,1148557009912512744),(1250,64987179143083960426365063),(1251,140754200109225),(1252,8707894651363880632489),(1253,1040449725517078678),(1254,572017632124526614),(1255,572017632124526662),(1256,123709152665801),(1257,1153061709319864508),(1258,10804772892),(1259,19949268407121976427069444),(1260,140754200436937),(1261,9999646748),(1262,135802303979668),(1263,102266461036706),(1264,1153054008375845024),(1265,9445818456959310438560),(1266,30240126828564),(1267,136905774579798),(1268,92368976379944),(1269,109961162588212),(1270,16712007863),(1271,136902688039081),(1272,9445872508951536042172),(1273,1153060608666992819),(1274,16912654388),(1275,139647976980532),(1276,131951395471412),(1277,262470492037476332793191841836),(1278,17181909207),(1279,17181909175),(1280,12617949331),(1281,896315842521899142),(1282,1153054008510218409),(1283,7933005284632488460420),(1284,1153060609606779061),(1285,14765711508),(1286,1148522370866495638),(1287,855784545856962695),(1288,1107989974219931795),(1289,55529901023268),(1290,3800484190580187258921),(1291,77380587498732848208527522),(1292,16980263069),(1293,1044947826982305928),(1294,105015844151461),(1295,112713432014995),(1296,1008927271266549812),(1297,855784546259771542),(1298,98966851813428),(1299,117658549485654),(1300,10940063840),(1301,127554691555464),(1302,1153060607592603709),(1303,69825297342526),(1304,116010759012502),(1305,9335052421375286984858),(1306,2089209),(1307,572019281996005438),(1308,1144019321397624999),(1309,725132872629583952),(1310,1144045712428294318),(1311,1116993323036344440),(1312,572008835561537558),(1313,12147990664),(1314,83021986971678),(1315,118209782243382),(1316,1143997327339405366),(1317,1085478022457639048),(1318,140754468339869),(1319,609139345669368572183893950536),(1320,32989040254996),(1321,9076816019291618558130),(1322,12148088929),(1323,3579091739247529664529),(1324,110511657238673),(1325,70126147096801536703266948),(1326,135254830145686),(1327,454896551270432809),(1328,675614714923229234),(1329,110511657296005),(1330,1044961022799585444),(1331,81917643235364),(1332,105007051849766),(1333,572010484829143110),(1334,508960090515644448),(1335,2271904730338006202848682145497134),(1336,121502545199184),(1337,34088551882790),(1338,9445881522749001547998),(1339,140754199945384),(1340,76171182117838041390874820),(1341,1139514621721690274),(1342,454892702644117542),(1343,508960089106333764),(1344,32989040255012),(1345,11990861078954968186946),(1346,100617461989524),(1347,9335097462319832735940),(1348,4686022496006487916625),(1349,138001528119390),(1350,1992383480595245744132),(1351,5132058759699407531524040141357188),(1352,9445818433865673605277),(1353,633898146676441616215547707565),(1354,9445818464106941382829),(1355,1148555905367113890),(1356,508960089106333704),(1357,30240126844950),(1358,508960090515308561),(1359,114905475416096),(1360,633901471333153050184327233708),(1361,486444289120182308),(1362,139100503318692),(1363,1040433780048076967),(1364,1049450876786745509),(1365,8117378109641878962228),(1366,99517749108884),(1367,900799097895395409),(1368,66497856775238581375606917),(1369,9335097462319832473764),(1370,69825297104947),(1371,122602056810528),(1372,9224227824150620070042),(1373,9445881522749001547966),(1374,3579091722201878208533),(1375,14094073949),(1376,1044961022799282309),(1377,1080933737073991735),(1378,454892702174330888),(1379,77380144857966262361653417),(1380,83016819294246),(1381,572010485164728400),(1382,125908846542981),(1383,120960373522453),(1384,9371909852130196578344),(1385,1126035161940942995),(1386,810701265616691252),(1387,88517196365904),(1388,4868332964281059952614886513688712),(1389,139098758217875),(1390,508946892819054609),(1391,3800452665381587591190),(1392,436900847075713053),(1393,436896997308817439),(1394,1080917242319282206),(1395,572024230469419055),(1396,140754200363239),(1397,14765162565),(1398,14430011540),(1399,59380406312996),(1400,8560329705973257527462),(1401,9445818464106941358256),(1402,4685936913317500280854),(1403,495452589698629654),(1404,9445872513349582291125),(1405,1153060604975915181),(1406,572024230469492830),(1407,16712122593),(1408,1121523316177813670),(1409,62127776063527),(1410,9076811512392852299974),(1411,1108009218089869510),(1412,1143995677668720692),(1413,118210789040275),(1414,135254360244374),(1415,1148555359034204343),(1416,125908847050957),(1417,103915996954786),(1418,16711950519),(1419,1062975421307985957),(1420,60480052568102),(1421,1026924081684324520),(1422,1107994922022486151),(1423,1144046262788087982),(1424,314470321470415540720478142508),(1425,463922444504735782),(1426,8781695141208258961583),(1427,572019281391935567),(1428,8560329705973257527465),(1429,69521019978091384634785926),(1430,495452588557656105),(1431,15100608645),(1432,572010485164728352),(1433,572019281996062758),(1434,1148544910854865065),(1435,99517749002373),(1436,9445557221238995419293),(1437,67627347927110),(1438,12148162724),(1439,9445746396615486808224),(1440,9445872500153832251552),(1441,495452590436966473),(1442,9445818456958974943392),(1443,74357424264358147099336872),(1444,9076870067985174544455),(1445,69822476669742844266422359),(1446,1107986125592780823),(1447,10738647173),(1448,115458654150789),(1449,16577200261),(1450,9932873797),(1451,16711999717),(1452,140754200436967),(1453,12617949362),(1454,103366241058973),(1455,508946894630821896),(1456,508946894631018513),(1457,1153025969956905120),(1458,138001327235220),(1459,9445818436615861977248),(1460,1040435979809603759),(1461,3800452665382795665439),(1462,9445579743085422968977),(1463,114905475432480),(1464,140200014921894),(1465,8117513229724589768740),(1466,15100723348),(1467,9445872513900143747260),(1468,8855401035659521876039),(1469,9076843046387410083975),(1470,9445872475961690423444),(1471,14094467253),(1472,76773726359070265446875296),(1473,77380661366797577248817318),(1474,108307264643080),(1475,8781690634858913120422),(1476,1153052908998484128),(1477,14430011573),(1478,77380661420849018577494191),(1479,8892375602350102446216),(1480,9408911461862038323366),(1481,1013430327111630998),(1482,9445818463005818871968),(1483,360328106927792145),(1484,9445840951864884322464),(1485,1040432131183132807),(1486,9372026932528314458153),(1487,463918595878494230),(1488,1080963973643952151),(1489,4058747614811375722537),(1490,125906229543045),(1491,9445881521099733713007),(1492,1108016912255041711),(1493,572019281995890736),(1494,8560329696077853819015),(1495,1148541614467727510),(1496,117659959222405),(1497,99517480599700),(1498,572019282331623472),(1499,1153022121666150550),(1500,463926292795170823),(1501,463926292795432998),(1502,626464157735029014700822872144),(1503,633901773564567414845756317716),(1504,1148550411634221218),(1505,69521499588933697965695072),(1506,1135039057156775977),(1507,8855337954475728314409),(1508,8855464055267173736489),(1509,238715522013962260),(1510,14429905059),(1511,1482915),(1512,139103322128532),(1513,139100905914530),(1514,1135011022027219100),(1515,1148541615004549255),(1516,495452590638293065),(1517,9076870068535266418886),(1518,609136323133309965396133789758),(1519,77380587633865579531305157),(1520,9408947495606255190178),(1521,138550679625751),(1522,15089733919010300411908),(1523,963869838073323654),(1524,16712007895),(1525,9445872513899875238061),(1526,77380587633869427754893516),(1527,9445872508401713160340),(1528,574473093641759578005508784260),(1529,572004985123282975),(1530,40878466961410820634091620507504132230),(1531,9408663734191759048854),(1532,92368977051688),(1533,8486403092793753395252),(1534,119989355976491107170304004),(1535,8855473082259450224692),(1536,70125113953013925757911172),(1537,720662262109503621),(1538,66496380738436621734060102),(1539,950367834143244420),(1540,1026940575633997924),(1541,633901773896658357116427010258),(1542,824251100920053800),(1543,824257697989820468),(1544,1153061704151982240),(1545,1153022121733382304),(1546,9445872508950931742893),(1547,120960373129285),(1548,553998283530739753),(1549,7047444454062500708488),(1550,15101141125),(1551,9445872501801488810144),(1552,508960089106317320),(1553,70124191552745548490227780),(1554,1080994217999302821),(1555,1080994217999442085),(1556,77380587620358628872519861),(1557,2150190453584585897409895756611588),(1558,9445881522749001416894),(1559,77380587534779238151790760),(1560,102266460979345),(1561,103365905481791),(1562,4685981958111746252841),(1563,69825498669118),(1564,123314603042287727034376258),(1565,1139540462862303411),(1566,508967237811044429),(1567,1130538760830238870),(1568,495452590638030889),(1569,7584178224),(1570,1144032512986611838),(1571,1116994974048518160),(1572,837769598127751184),(1573,1153061709118423223),(1574,47832917008403),(1575,572010485097168925),(1576,508962288800735305),(1577,9445872501801958228035),(1578,105011816611870),(1579,1080994217999442092),(1580,633901773896658352168154661036),(1581,77078171589914098054824056),(1582,75319768064036),(1583,1153060607593251003),(1584,108309143920676),(1585,1026932878649893029),(1586,463924642386993193),(1587,572017632325591071),(1588,7674777890300112208007),(1589,423386197419933718),(1590,1148536116574019785),(1591,77380661434360918045065336),(1592,139102315454665),(1593,572019281996062790),(1594,69822679752751),(1595,247725470047715335),(1596,1144034165945630846),(1597,1148557009710989502),(1598,8117513257767505510534),(1599,76774722469722402436710526),(1600,623996742056093830621481533600),(1601,9482765963555997745204),(1602,14765670421),(1603,1153024870512328767),(1604,9408965508355497582782),(1605,508963389318750249),(1606,486444287844851717),(1607,140204713017532),(1608,33853944744784538091667500),(1609,33853944758301934177763377),(1610,127008492937417),(1611,33853944681723146380099628),(1612,139100503318676),(1613,9408979023553701462238),(1614,9408979020803647135934),(1615,7181475876),(1616,247725470584791078),(1617,1130533264413204676),(1618,56631425687559),(1619,59380540940324),(1620,1459210814321369092),(1621,77380661380308928101482672),(1622,59380540940356),(1623,980480551227314684194674253890),(1624,1139548159443050557),(1625,141299458900022),(1626,15369576595),(1627,1085497268072390852),(1628,8523702366),(1629,69825297104955),(1630,17248010352),(1631,9445881516150925017278),(1632,9372085481522493915188),(1633,120960709066900),(1634,1153060609606778989),(1635,140204713033911),(1636,436892599463755784),(1637,108312969494662),(1638,1040449725517054102),(1639,76473450488747290592059524),(1640,76473302878739515617616004),(1641,1026920232789540996),(1642,127008023060630),(1643,968378385771700374),(1644,12685058222),(1645,105011884277854),(1646,118203875909655),(1647,819752446477123600),(1648,14610325770565971460142),(1649,1144011620587798544),(1650,69826370846779),(1651,9445881522748665594029),(1652,15100706952),(1653,121505698775056),(1654,65894390187793823386845316),(1655,15053047628335000698926),(1656,74357830281905344559374511),(1657,981902380337037398),(1658,1153024870982221999),(1659,436900846203641888),(1660,968389382095954055),(1661,633901773896662832675353378978),(1662,16846127300),(1663,56631627382820),(1664,9335169515515287289976),(1665,279807698028289527123580387394),(1666,131400163344478),(1667,3800466176181677580310),(1668,1076430138117963838),(1669,9150670547930928717944),(1670,1026936177184374916),(1671,4169401061504159309853),(1672,9445872508951535780027),(1673,139654888955999),(1674,9445872513900143411373),(1675,8412697197792869286036),(1676,572010485164277791),(1677,121502545199136),(1678,139652338819167),(1679,132503634845858),(1680,122408425186410819356295234),(1681,1139543209158131872),(1682,1004364845820747808),(1683,77078245480477032680317118),(1684,77380587633858430155210914),(1685,436900845800652817),(1686,1013429776953188487),(1687,12617949347),(1688,9076838533990616055943),(1689,1080983771162443888),(1690,486444291670548557),(1691,118210990350469),(1692,8560226111637156855941),(1693,1040453574143320214),(1694,609136625549358428175966994566),(1695,594281344819589377503037358216),(1696,8560293666731079549064),(1697,1044949476249747589),(1698,115461875736723),(1699,508966138030718993),(1700,508967237542346769),(1701,633902378359595187678180262094),(1702,4685981960860659916841),(1703,8523395679379461947524),(1704,77380661420849022000152751),(1705,1153061709319905485),(1706,77380587620352029118341288),(1707,1067478469435760772),(1708,110511657238663),(1709,463914747386470468),(1710,463901001544548359),(1711,56631426162767),(1712,110513200824455),(1713,16980041909),(1714,436893149621911583),(1715,140202431144134),(1716,9408961004756541432034),(1717,1076486768202145926),(1718,119859250946199),(1719,1013429776952729733),(1720,756658070088245288),(1721,905331838540906661),(1722,16712081640),(1723,8744788136213368578196),(1724,515044718053547161499015979150),(1725,104465885880343),(1726,4219246337850592347589356209447044),(1727,10738532485),(1728,9445746397715132653728),(1729,139104932864183),(1730,12282232979),(1731,110513066606725),(1732,9335178533710866424028),(1733,139103322013844),(1734,9445872513900143747292),(1735,76774685215916594054111254),(1736,5192923331761425261500518847054021),(1737,13154820275),(1738,99516540854405),(1739,1035941177416278153),(1740,1107986125593673863),(1741,1108007568553951415),(1742,855784546259615879),(1743,1148557009711120574),(1744,631425591254555267487008948396),(1745,122060220457095),(1746,16980582646),(1747,118209782030471),(1748,7785431311700773118084),(1749,1035950523265114246),(1750,74357424376962982666748038),(1751,508963389319012425),(1752,1049447026616762533),(1753,10738630791),(1754,614061785242710221537623482400),(1755,9335178527112722612397),(1756,172882219891445379294602827415091591757868),(1757,55312156700034667538595903),(1758,436896997979717663),(1759,1062977070912282788),(1760,1139547611433148645),(1761,815243901531111464),(1762,1144035815749066784),(1763,9445818464107209556049),(1764,9445881521099197178046),(1765,17114833053),(1766,131403518713964),(1767,572024230469419087),(1768,9445818463557252530364),(1769,33853944744784538091667493),(1770,1144046262788145329),(1771,14765711556),(1772,4685896380919645986838),(1773,756674562896945192),(1774,125908847050953),(1775,69520245214845237038596230),(1776,77380144848956865694474416),(1777,69824827285535),(1778,9445818456959444656288),(1779,122060220211335),(1780,140754468610253),(1781,14765670533),(1782,887312492832915590),(1783,8117513251720191443078),(1784,4685864852974481956886),(1785,936859236700815493),(1786,140752589668560),(1787,91816133935174),(1788,5839020087),(1789,508960090515300369),(1790,9445818456959444811977),(1791,120959769223301),(1792,9335137994716412084412),(1793,1148557009375502556),(1794,9445818463007429755049),(1795,74357719601440902302261449),(1796,9408884439714182586569),(1797,1031427680908943508),(1798,9445881521099398504670),(1799,69825498636355),(1800,109963310866579),(1801,1139548159779504309),(1802,631424986976139917556459077794),(1803,119857573224594),(1804,1153024870042566801),(1805,139103322169477),(1806,9445881514501254799550),(1807,9445881516150522241214),(1808,125906632220841),(1809,122060220784775),(1810,463926291520200745),(1811,9482747982151360766126),(1812,1153060608667254941),(1813,1153060609002381469),(1814,110512261218452),(1815,77078097838972647616594086),(1816,140200014823574),(1817,1153060609606779037),(1818,1031445275040972933),(1819,125908175888532),(1820,1139548160517439645),(1821,18777495625973433720823837405930176548),(1822,139103322128580),(1823,8560329692229227577479),(1824,16577495188),(1825,1108003719927685270),(1826,628947897160025246942979834006),(1827,56221433915200870424887429),(1828,14094540948),(1829,72846488539946319787458735),(1830,140204713017569),(1831,1148544913002610895),(1832,16712007905),(1833,77380661380308926490812592),(1834,140754200355045),(1835,123708817047700),(1836,135254830145734),(1837,1108007568553951367),(1838,1080994217999245484),(1839,1040432131183288470),(1840,125908846977172),(1841,1108007568822427783),(1842,1108003719927357575),(1843,13221675141),(1844,6308945987),(1845,1153045214429700177),(1846,114903864623172),(1847,42540468498611523239314187048550318286),(1848,77078356160951919157158050),(1849,1040455223679312073),(1850,1157564205609951380),(1851,139102650998985),(1852,16980304029),(1853,88517196365916),(1854,121506840191070),(1855,125908846977205),(1856,1144037465621381325),(1857,16712122609),(1858,906210194089666827543739220009),(1859,1153061706366836926),(1860,1040435979809603750),(1861,72241878047169870420320452),(1862,136905708331177),(1863,121502545084448),(1864,9335097462319832506541),(1865,127008023060627),(1866,9445818463007429746864),(1867,81917643251765),(1868,77380144848956864486310063),(1869,9408911461862038323398),(1870,55531914371117),(1871,2576128490155799620174094440783916),(1872,71335183677961894102401192),(1873,584377824689863841435209760933),(1874,71335183677961894706446504),(1875,5192923327529889708908191457640616),(1876,88859848212345678522023942),(1877,1040457421293019305),(1878,4685936917166730846270),(1879,1139543212715376797),(1880,10805313564),(1881,423386197889835030),(1882,981897982156111924),(1883,16577495187),(1884,436900845800644625),(1885,131957436235919),(1886,17114095670),(1887,8043708269823003770934),(1888,69826371084375),(1889,1108003719927611575),(1890,508960090515283985),(1891,572004986935042070),(1892,127005875388591),(1893,2576128491667288936085707345477676),(1894,968374535937245319),(1895,1153060604975792288),(1896,9298140911131769749636),(1897,116010624778388),(1898,5192923331761425220963724221186220),(1899,1035947774888738918),(1900,77380587633869427217891501),(1901,9335097462319832539309),(1902,125908511432852),(1903,53332622811168),(1904,1044945627757215877),(1905,4685896367176086364180),(1906,262470492332655769768214151186),(1907,1153061708312854623),(1908,1153061705090981983),(1909,140752589406384),(1910,252559716987521837668862312452),(1911,9076798001593970114583),(1912,110513066680480),(1913,4827785482278566801817606686490711),(1914,1148557004543115424),(1915,10738630679),(1916,1044949476249747601),(1917,1031445275041407124),(1918,8560081978854747472005),(1919,262471399174585426130516852764),(1920,1107989974488637606),(1921,1144037465621504206),(1922,5152358511344605742170644275675286),(1923,14764515349),(1924,140750240481425),(1925,633895426261112414846177263776),(1926,423386199231815687),(1927,1080994217999302833),(1928,16980582615),(1929,140750106263697),(1930,1071983720276615337),(1931,8412679160296561352741),(1932,792726454291169425),(1933,792726454156722215),(1934,1135017066924613713),(1935,508967237542551600),(1936,136905774579814),(1937,1008926177124515936),(1938,262470492037476332790507159556),(1939,495452587550883862),(1940,454892702778335252),(1941,1044931881915957381),(1942,1153060608667254963),(1943,8744747577974843482260),(1944,1139514621453213858),(1945,118211661512887),(1946,1148557009375109289),(1947,1153051809486839968),(1948,572004986935435337),(1949,8560329705974398263431),(1950,119687567288493311217205314),(1951,8043708269822064246824),(1952,14765596805),(1953,990906280721301637),(1954,454892702644117512),(1955,2150190453584401461496005454520324),(1956,1148557008301269154),(1957,1148557004543098910),(1958,963883583378350217),(1959,3800484172986658979881),(1960,118210252169382),(1961,81917307691044),(1962,4685936917165052977193),(1963,12617949344),(1964,1108003718115508390),(1965,463904850171043881),(1966,1148557004542033948),(1967,10738622600),(1973,328789163828871185),(1975,4058747620857078947877),(1976,463901001746030614),(1977,495452590168531017),(1978,140754200338633),(1980,74357424264358147099312296),(1981,8412661164046370095272),(1982,1035941177416278183),(1983,3726571094802407170065),(1984,486445391383273513),(1985,4685981954812607651913),(1988,4685981958111746515017),(1989,9298167940976811278485),(1990,10738704534),(1991,2292182188181463838263381710028846),(1992,87970997739655),(1993,810742502202318997),(1994,105011884073051),(1995,83019436843090),(1996,572024229798355023),(1997,1643872141999194156),(1998,17613609726801645310645872814238875652),(2000,119688342123810798424244268),(2001,62129789599789),(2002,508967237274173517),(2003,1328620168083259436),(2004,262474118076930293647676858374),(2005,127008492937366),(2007,67627347927078),(2008,572019281996005414),(2010,702640713217327184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285c71086f71da9 0x278415e8afb13be 0x277a39ac3510e6a 0x2bee1d0839b06e6) (w 0xd1c5e989df1825 0x32947544afb95f6 0x5400d8ed09827 0x1a2c327872a9d53)) (q (w 0x283e0948a0e9da3 0x3b5615f82c704bd 0x225244ccebd1131 0x256a7b0c8ad009e) (w 0x12042bb4f639d56 0x1da7b2cc2d1576 0x6c010407786fa 0x1a827b3c015003e))) (q (q (w 0x238a7b4c4bb0c12 0x6c79f47158e2a 0x3afe00d8ebe9e7f 0x1a3a7b6c37304bd) (w 0x1b0c5944f778caa 0x1cd27c2ce5f1653 0x3a2c7b447358e9a 0x205a745c2cf0c12)) (q (w 0x28227b4c82d1932 0x3db25b2c35116ca 0x34bc39a4f6d86ee 0x7ec04282369a5f) (w 0x1c727c3c9df03f7 0x1d545484f9f8cb2 0x3ece75588469f5b 0x328a7c2c5f11f09)))) (q (q (q (w 0x328e6c685fd0c72 0x8e23d5c28d0f55 0x38aa7dbcf2b03c2 0x247448c881b0e96) (w 0x3ee6252867e9c57 0x18827ddcd1f0739 0x2c7c2ed462185ae 0x3efe2ab884e9f7b)) (q (w 0x3f06012802d1841 0xf0e25783c30835 0x34627e1c18d109d 0x3d3411f4fc5831a) (w 0x17d62fa8ae89f8f 0x176a559c1cd1565 0xafc1204ae98cd6 0x19c434f4fc98c12))) (q (q (w 0x3f363a48d8c9f97 0x3f3e31c85fd0b79 0x1cd25aec35b16b9 0xf4c27d47358342) (w 0x3f4e73d81469fa3 0x1f3a7eac19b072d 0x16527ebc08f010a 0x10a4216844f0afe)) (q (w 0x1ba27eccbed0e12 0x3a327edc6070e86 0x98c3464e8d8d96 0x19540f785ca9fbb) (w 0x3f7e3528e3a8cab 0x20527f0c64f1a05 0x12844044fe386ae 0x3f9e5d88e669fcb))))) (q (q (q (q (w 0x3ad27f4c3eb0035 0x3f1a29ec5310a7a 0xb9c4c7847d1daa 0x3b561008e5f1f0a) (w 0xffa7c2c3d309e5 0x3f1e20e842108e6 0xfea7f5c64f0af9 0xf6c7924fed8ce6)) (q (w 0x3fc635a85be9fdf 0x3c027f9c65713f5 0x16227fac9df0716 0x12d42cd43e587ca) (w 0x3fe625886a29fef 0x5147af81290f95 0x49409487cc9ff7 0x65c1a283a09ffb))) (q (q (w 0x6bc0d882389fff 0x400e30086e8a003 0x40161f083df1e49 0x24f27f5c3d31fd5) (w 0x401e4dc874d0aaa 0x4026427811d11c1 0x29341ab82bd142d 0x40360278974a017)) (q (w 0xc8c807c2690c45 0x19047b68398a023 0x12742045013859e 0x175658f85d4a02b) (w 0x405e0d78fcf110d 0x285a49cc1bd1271 0x18ac476429b8536 0x4443d650198e22)))) (q (q (q (w 0x12745cb501b89ea 0x407e0df85aca03b 0x1ca4810c40f12f9 0x25f433a8726a047) (w 0xd5c411881117a6 0x30b2812c6f306aa 0x409e37987270902 0x40a65358ec12009)) (q (w 0x285a815c11d09e9 0xb0416486f718b2 0x3e9a62cc39d1862 0x259a7d3c1f50386) (w 0x40b614382250f16 0x3552817c6511099 0x3de2818c74706a2 0x23e2819c3170ec2))) (q (q (w 0x145475a50359796 0xbdc51688e8a06f 0x40e62ff86e0945b 0x15f281dc2a50cf5) (w 0x19044be503d8cd2 0x41061aa81e0a07f 0x274a821c27703b5 0x1a82822c547207e)) (q (w 0x3a447b650478cd2 0x2c92748c39b0742 0xd545e98f6d1712 0x300a5c4c5a31d22) (w 0x195c7ef4c038122 0xd9c390871f0cb2 0x16ec66885be9d23 0x3f7e08e884e99a3)))))) (q (q (q (q (q (w 0x199c2a3903f0d35 0x129435150499782 0x1bd468f83c110ce 0x3b52825c5bd0b76) (w 0x80411f809b0272 0xb9c7444ed5a002 0x28ac4ef823ea09b 0x344435d904aa09f)) (q (w 0x16a2825c63916ee 0x14547b245a98cea 0x1b4481089b5185a 0x21ac04d8a2a985b) (w 0x277c55382389457 0x168c71081d11566 0x3db409287f69c43 0x26c553904ea0a3))) (q (q (w 0x2c9614f8b24a0a7 0x41227decfbd0bbd 0x25f42d450558bde 0x412a2d4cbd306aa) (w 0x1a9457e504b8bf6 0x243c8258932a0af 0x6c3e650599276 0x3eda82dc01f002a)) (q (w 0x417646b8fb783f2 0x347a82fc2852069 0xfa481e50619a22 0xf061e08a86a07b) (w 0x1a8a543c4a5208d 0x19a463c50478c7e 0x190412f50638cce 0x1bdc678871120cb)))) (q (q (q (w 0x246a833c70d0d76 0x381a2f6c5ed0bde 0x3a945bb4e078cd2 0x1d0c31c86b30d6a) (w 0x78c7f54ea58bf2 0x1bdc678825ea0d3 0x17946df506b8d76 0x41b633d8aba9b7f)) (q (w 0x5127f9c6591fe5 0x1aec750506f981a 0x24e417850718e12 0x41d60298a8ca0e7) (w 0x41b283bc44f17d9 0x47446a506da04e 0x41de83b8708a0f3 0x2ac283dc1950279))) (q (q (w 0xfc22b4ab181fe 0x40f62f7903c88af 0x33c280bc1b5202d 0x17bc7034cf18db2) (w 0x325e1338c969c0f 0x1fa70ac6d51c29 0x14fc4eb407f8a7e 0x1ee61d387b893af)) (q (w 0x22627d6c19d1f59 0x1cdc81248998606 0x412639f9048a04b 0x414a828c01d20a1) (w 0x15746fd50538bee 0x391e0098e469bf7 0x3e3a3dbc3a70f6d 0xe9c8024f8f8c36))))) (q (q (q (q (w 0x404e3a59012a00b 0xa22710c5eb1c41 0x1afc43e428983de 0x4176126905c90fb) (w 0x38ea1d3c3a70ee1 0x1b142714771993e 0xd6c086854505f6 0x9fc4ec8648821b)) (q (w 0x16cc6f583d10e1a 0x1adc27084550dd2 0x1b9435985390e12 0xd44697435b8e8a) (w 0x34be0cf8e468e8b 0x2c8a71dc2bd20b9 0x11cc2ec4e4783c6 0x41f613d870aa0bb))) (q (q (w 0x41fe24a80791e49 0x1c3438886f720c9 0x1a821a5c34b20cb 0x2392840c4a50ce2) (w 0x3d6a841c91f13de 0x14c47ec508586c2 0x168447250878dea 0x1c2c78783a0a113)) (q (w 0x1de03380769e1f 0x1ee632b86510f71 0x101e202907f080d 0x192222dc45b028d) (w 0x126c414507f858a 0xd261a48b1aa117 0x168c2f386731ad1 0x42363a18b589ad3)))) (q (q (q (w 0x270a847c2610f29 0x41a439049c38d92 0x41a62aa8a6b0ba6 0x424635a86c30631) (w 0x3a8e2d18ea31b7d 0x1c82849c3f1075d 0x1b0c327831f06c2 0xf4c08885df0afa)) (q (w 0x155436c8a6b09ea 0x29ec62f825ea12b 0x22443338b9094f7 0xeca5c8c1b1036a) (w 0x317e00d801f002a 0x246284bc6bb0e19 0x6fc51650998136 0x7de02681f6945b))) (q (q (w 0x1c2284dc6f517d9 0x150479f509d8dea 0x3ec56d509f8a66 0x2b6e1bc902681f7) (w 0x26d2714c5451c51 0x10427450a18b52 0xe741608a16a147 0x1bcc5f589a2a14b)) (q (w 0x20cc850885297d7 0x257c82f8bd2a14f 0x1514408505f8676 0x6cc0d8831aa153) (w 0x42b64188590a157 0x16241f284c91871 0x42be16a831e87cb 0x155427c87b91399))))))) (q (q (q (q (q (q (w 0x3db410390ae8f73 0xcec1aa8bd305e6 0x1a0c21a50af8db2 0xa543b150b18c56) (w 0xd0455a84350f42 0xbd4315862f128e 0x10d60df88e905ee 0x2502859c04b13ad)) (q (w 0xa1a85ac7490e66 0xeec2d750b7837a 0x17a453250b98d5a 0xf2c2e050bb8b46) (w 0x98c34850bd8c8a 0x1c82f50bf84d6 0xe8282fc8db10be 0x78214dc39b0536))) (q (q (w 0x430611c8f2b04f6 0x241a680c5331a01 0x430e35e86f518e2 0x2fd610086d917e9) (w 0x17d2862c4950d15 0x15047b345f58e8e 0x74c56050c78a66 0x263c3ad50c98b46)) (q (w 0x1c6c1b0864f0afa 0x155484a86a712fe 0x1154270475b8db2 0x13243768512a12b) (w 0x18b486250cb8abe 0x1e62862cec1084e 0x284a866c33d067e 0x284e0e2888f0772)))) (q (q (q (w 0x1d9c47a86592189 0xbcc17b82db0386 0x132462887bea18b 0x155423584f517fa) (w 0x31c435e8d8898a3 0x1b0c74450cf8c7e 0xf4c32783610bc6 0x13d427c89cd12fe)) (q (w 0x2d2427950d18db2 0x2d26390897f0c9e 0x378c41b50d38aca 0x19645818296a1ab) (w 0x1d8c1b5828f18ea 0x29b40b383410f42 0x15544a3849b1f06 0x15544bf90688f43))) (q (q (w 0xc2c02a84f89607 0x3e946814c75823e 0x1bac6828ef29f4b 0x1bac66d86bb0d7e) (w 0xf4c32789ce99b7 0x2a8a4e7ceab1e2a 0x4448684aa3837e 0xeb2779c2071a0b)) (q (w 0xf2c21d801b003e 0xed44784f15879e 0x435e100875aa0d3 0xedc7f750d98be2) (w 0x33827f7c40b0812 0x13e44e68bfd08d2 0x13d414a897e88d3 0x12234c469139a))))) (q (q (q (q (w 0x33860df80058372 0x338286dcde31085 0x3386181800705ae 0x15da86ec3611341) (w 0x3ad286fc429085a 0x22da870c5330a82 0x127c03850e394da 0x157c26484f480e3)) (q (w 0x11a483a84f2a1cb 0x41d629f855f0992 0x3e82079c53f01e5 0x1254348868f0c62) (w 0x2ff224ac7bf12ce 0xbc2318c75f0236 0x17dc86b49678056 0x1b7e26586de9f43))) (q (q (w 0x3b7c2c88c4f195d 0x435e0b08a5e995f 0x439e1b581e514e5 0x47c3af90d7195d) (w 0x3c416b855508d2 0x14ac4fd50e981de 0x1216242806aa1d7 0x1d345db8bd30535)) (q (w 0x42ac5e9884aa1db 0x147c3a6854b176e 0xa6a877c7d10342 0x12142f150afa15e) (w 0x1d34857448587ee 0x15fc0d88436a15f 0x1d342b2824721a2 0x4a4524883d0a3e)))) (q (q (q (w 0xc0c2758111026a 0x68429c90aea1e3 0x3b436c90ef0032 0x43c429c80f9020e) (w 0x42be29c80f9020e 0x43ba878c6d91b31 0x14e436c90f11cce 0x362c5e884d30d8a)) (q (w 0x43c62a5851ea1df 0x43bc08890f389ea 0x14e48578bd1098e 0xd848698842a15f) (w 0x1b6418d83150d86 0x3e40838818a1a7 0x88c15b87fca1df 0x5040a1819f00da))) (q (q (w 0x804105889f21de 0x434e49d90d303c6 0x13d42648bfd0929 0x43d44d3890ea1eb) (w 0x8042638b27113e 0xd9c01190d109ea 0x43bc42188190aca 0x434c0888129024a)) (q (w 0x42bc49b89411276 0x289487650af8a7e 0x42bc45d853910b6 0x20dc2638ec6a1a7) (w 0x434c0888c0f1bd6 0x42bc46588bb0a72 0x42be4d088e49d8f 0x212a869c0b50195)))))) (q (q (q (q (q (w 0x1d3428f833b0a96 0x1f943e88a510342 0x43de3a6829aa1db 0x43ee52890f98676) (w 0x43ec44a905f21ed 0x12400c8145010a 0x14e476390ed0342 0x417e08380f901da)) (q (w 0x1d345f782471e29 0x2f442688d8b0a72 0x22c26c5d05f0342 0x3b1c6c588cb21aa) (w 0x266487c82f29b17 0x4d4099801921e2 0x14e427580ed01f2 0x131c879505f8222))) (q (q (w 0x14e4763905f17a2 0xe7a82fcd8b0222 0x4dc2618c1b0582 0x28646ee8bd30166) (w 0x2ec43868ed917a2 0x3ad437a84d1210e 0x1d342cd82471bd2 0x362c82f885b144a)) (q (w 0x362e76384eb0a72 0x1b7c122828d0f35 0x132c08b82df189a 0x9a416b88591272) (w 0x31da08bc9e514a2 0xb5c08b8245823e 0x13b43b281a4822f 0x251c1848c4d03d2)))) (q (q (q (w 0x45c1b2832519ca 0xb5c4f28859037a 0x23545f98842834b 0x362c45d8941064b) (w 0x3b451644ed9d8e 0x31de19d88f0989b 0x10ec1d883ad1c79 0x6c6c5c015003e)) (q (w 0x91c3e184b51d8f 0x1d2429c89e30b36 0x13b482fc1a10e93 0x2bbe5778a5ea1ab) (w 0x1c24499862b1545 0x3b460b50ed9b1a 0x43e651688f121e7 0x41d479c804b1e49))) (q (q (w 0x1abc16d802d076e 0x6fc52f88f105ee 0x407c4994f258a7e 0x33ba79cc62b0c72) (w 0x3041cc4cef8f36 0x336c43e85f10d2e 0x1b6438690670e22 0x17c41678ed4a03f)) (q (w 0x419e7b687f69dab 0x41d643e870b0c82 0x29044e6836f19dd 0x3c8c23090750222) (w 0xcfc80f85330a82 0x24dc34085c50676 0x33be2b2836710e6 0xd545e98ef30fed))))) (q (q (q (q (w 0x11a482c4ef3870a 0x266440c8a5f0046 0x41d40888129024a 0x3b5444f8cef1de6) (w 0x348c75889bd0aca 0x14fc2e284eb0e96 0x1d92011c8730d02 0xc92234c0ef01e2)) (q (w 0x43544a080238046 0x28943a44cef89da 0x28962768cef1176 0x210a677c3d11c79) (w 0x11a48664eb1823a 0x40c2a2887888d3 0x41d616b8a5e90f3 0x435636a83790d29))) (q (q (w 0xe7c1d082a117a5 0x42068408d00a1f7 0x420431c8ea72095 0x412c1a38d1f17a6) (w 0x138a753c5fb1112 0x240c595908181f2 0x367287eca3f1112 0x220a6cecbd3070a)) (q (w 0x1c3432086b30d7e 0x28fc87e8d9d0e22 0x43f64448d231e82 0x2f4c383838f1f95) (w 0x1a8c3208f6ca1ff 0x84418a51018732 0xce470b8017024a 0x347c1c486f705ce)))) (q (q (q (w 0x1082881cd230586 0x40841e286031d0e 0x441e04f826ea20b 0x3e02884c6d515b5) (w 0x9340ee510b8c56 0x1afc3628cfb1352 0x412c18082fb0692 0x3dea67dc10f06a2)) (q (w 0x38da7bdc6b70d72 0x18e41e285fb11ee 0x7760ee82fe91ef 0x401417fc0f1111d) (w 0x40162998bec911f 0x13c1bc90df1eca 0x1312886c6f30daa 0xf1488284211bd2))) (q (q (w 0xd844d0884ea20b 0x31bc56d902711c2 0x2b6e44486d10b52 0x443e17b82db0f65) (w 0x444646f8ba115bd 0x444e29984d109c1 0x21342ab8ba109f1 0x288c6f58992a22b)) (q (w 0x41b429984d12226 0x445436a83791eca 0x1604275895507b2 0x3e43ee506d910e) (w 0x41162d49044a22b 0x3ea288bc4750d3d 0x26d288ccc7506d2 0x7ec05f511b8a66)))))))) (q (q (q (q (q (q (q (w 0xab40db872b0906 0xcec5e982f10cde 0x26840f183610732 0xb3c08e82d718d6) (w 0xe6288ecef5033e 0x27ea81fcc8f207e 0x132445288a11a6a 0x7bc2c583df0b8e)) (q (w 0x31ac27c84f503d6 0x2ddc64785270c56 0xcec19f833d136a 0xf7e18180070de6) (w 0x226c0e188f71141 0x1d941ec88a50f32 0x13e40f581ef06c6 0x1c63589a10ed6))) (q (q (w 0x3bc078811d0606 0xf7c52882f101da 0x155c0c6811d223a 0x2b1c1e843df85ae) (w 0x138c7e78fe70e0e 0xbc407681b709ca 0xcec16b830314a2 0x39c433786b50d6e)) (q (w 0x3bd481f8bd3070a 0x21122e3cd53059e 0x2b1e19d8b77110a 0x19bc773cee71645) (w 0x2ddc47b8bd3107e 0x297c528884501da 0x7ac7ad8361158e 0x13ac1ef85c7106a)))) (q (q (q (w 0x250a1efc2d70de6 0xcec2348b771e52 0x3c400245c792a2 0x171c52f8a5105e2) (w 0x91436f81e506c6 0x44744518c6b1342 0x254439688470aae 0x1c16b86f307be)) (q (w 0x2b7c40940058606 0x203c2ab811d223a 0x166e580051046 0x8e4304898b10d5) (w 0x21ec0d881af059e 0xf7c56f885687bf 0x21ec4198557023a 0xcec74b4005800a))) (q (q (w 0x3d94738911a87bf 0x1cb66e3858a8b8f 0x32b247bc5270e0e 0x235c563c62b076a) (w 0x23dc70189a309c2 0x1c1c21185769b8f 0x3f22211c72b0a66 0x138c6ab81e10276)) (q (w 0x380c4d184e11bd6 0x39c433786b70846 0x40fc1c2835517a6 0x371a7e4c2cf1dea) (w 0x347c3378e710d6e 0xd541a38bd312fa 0x323c88588d69b8f 0x3f2444a8dc716ee))))) (q (q (q (q (w 0x20e440b8557031a 0x16042758ebd21aa 0x371e6e586f305da 0x21ec36a83790b8d) (w 0x16042758dc711b2 0x11ec1fd4005800a 0x6d45c885e30bde 0x41142e3c0190362)) (q (w 0x1b4433386f31c1a 0x142758dc78e26 0x3f3e33888f69d7b 0x446e2aa910b9a02) (w 0x138a88ec09b1495 0x1bd42688525132a 0x8dc02284e8932b 0x4e409a8a3f2236))) (q (q (w 0x2f4c57d81f91446 0xd1c68f83551eda 0xd5c415818d1112 0x442c5e9511b909e) (w 0x442e44483471a3e 0x246c1ec807b2029 0x67c404910b21fa 0x63488d88ab1a46)) (q (w 0x155444483571056 0x1a7a80ac84f12ae 0x12242c550fd9a12 0x1bac1b090fd2217) (w 0x1c2c0c583990a4e 0xb3c8098afb0e22 0x121a88dc5551112 0x19c405d83eb1a16)))) (q (q (q (w 0x37ac48383ad1aae 0x27c435e86f509c2 0x3abc07d834b0e1a 0x2ee4448545034e) (w 0xb0c8818533142d 0xd2e68590fc834f 0xd2c685c98b1235 0x2c8c48d434b8aaa)) (q (w 0x2bc14181df1d4e 0xc6c0f18211001e 0x1afc375834b0222 0x1c2c29985410d66) (w 0xddc7b686410e22 0x67c0d3839906c2 0x405488d80bb1a46 0xbb42c084eb0af2))) (q (q (w 0x255c4ba85551112 0x18423f85e2834f 0x3a24156819f0d86 0x1b647b682071a46) (w 0x25d44278bf311c2 0x19ac1a38d1f06aa 0x3a8a030c88917a6 0x3fba1a5c6390bca)) (q (w 0x162c1dc83d50a52 0x1ec24e901d0812 0x3a9e293858a9d47 0x149c68086690e59) (w 0xe647b686410e22 0x6345f988e11112 0x385c19c472d8aaa 0x285c37b82e70a66)))))) (q (q (q (q (q (w 0xb0c68f838920a2 0x2384691872d0596 0x213c05d882b17e6 0x22242c084eb0af2) (w 0x31e2030c06112ea 0x2ee29985411f9e 0x13a42698fe70761 0x6dc0fd80bb09c6)) (q (w 0xb5c17982f101da 0x13ac68e88910606 0x1b1418b472d8676 0x332c2728a178d6e) (w 0x49409c8135046e 0x3db40fc8a0f1446 0x63439688e515f6 0xd5c1aa8bd3105e))) (q (q (w 0x1cb616788531122 0x12748808609123d 0x162c16788910912 0x239480987110a4e) (w 0xe840cf880d1342 0x22440c68a0506c2 0xb3c42984eb1a3a 0x3abe2a2900a9447)) (q (w 0x22443968a23105e 0x2b7e08e8ade8e5b 0x13d417984c71909 0x2cac6424fef9332) (w 0x44408d8d9d206a 0x63469180bb1fde 0x2f4c4178d1f050a 0x224419d8357068e)))) (q (q (q (w 0x2b7c472890912d2 0x214c4ad872d115e 0x430205dc4eb1a3a 0x17c4553869b0c72) (w 0x2b7c1ec889a8237 0x20fa396c11d09f2 0x35ea553c7eb093a 0x444459184f906f2)) (q (w 0x24645bc88a90aae 0x2de6275884d12aa 0x1022642d0f311d9 0x1aac5b94d7b80f6) (w 0x2ecc42d4b73898e 0x7727f7c1af04aa 0x216c64786411e6a 0x13820eec1b30026))) (q (q (w 0x1adc55589a3158e 0x25f43378e710846 0x216c45f8d1f04be 0x371c1a88355068e) (w 0x2b7c7e488928847 0x2aae2758581106e 0x2aac563cf351aa9 0x1bcc5bb897d1eca)) (q (w 0x323c32089b50a66 0x2aae27585810846 0x77479a8adf1b85 0x2aac00c885b1066) (w 0x13ac2c0842316ee 0x35547b241dd8de6 0x22fc43d8f3510ba 0x1bcc5bb8dc703ba))))) (q (q (q (q (w 0x160421189b50a66 0x193c62041dd89d6 0x3cd442e88350e56 0x20dc4198847108a) (w 0x371c0ee854b0aae 0x13ac2c0842316ee 0x2b1c45841dd8de6 0x2aae3798b770daa)) (q (w 0x3d941bc885f12f9 0x14cc32081dd1556 0x13ac21189b5191e 0x1acc47d41dd8b02) (w 0x282460a909714f6 0x43c457442386a2 0x67c1ce48fb95be 0x247c7518ce3101a))) (q (q (w 0x14cc2a08c79207a 0xf4c184842306c2 0x13e44cc86df03c6 0x24244b4889118d6) (w 0x232c438882f06a2 0x3b6c335825e8847 0x17948308d110d36 0x108c4a786390b46)) (q (w 0x23ec4ad8a55115e 0xd444488581023a 0x232c438882f031a 0x149c6da891a8847) (w 0x2df45b28cfb033e 0x155c44485810212 0x213c438882b031a 0x934128838091f7)))) (q (q (q (w 0xd544be8e7094ab 0x2aae25087fe94f7 0x1b1c27380e305d5 0x37ac6ab84e0958f) (w 0x2fcc41a4b658e12 0x2fcc4234b7d915e 0x2fcc4224c159e42 0x37443854c41929e)) (q (w 0x2df483a8c4099c7 0x2f4c0c68fce9883 0x3afc42f895f1a3e 0xcec1a38c411072) (w 0x13ac68e86b319c6 0x30547ad8b7c9883 0x2f4c15488f6982b 0x1acc5b2885f0706))) (q (q (w 0x27fc40b818d13b2 0x23de6d286b71432 0x23dc385862b194d 0x235c46c8895037e) (w 0x31041b08c151072 0x27fc84684eb1a3a 0x2d942a087c30dd2 0x27646d286b30d6e)) (q (w 0x1d7a47bcda51d4a 0xd943ca82bb00ea 0xb7c12290e704ce 0x3d3c7c08a730442) (w 0xc0c00382d703d6 0xcec3854b65837e 0x3cac820870a982b 0x38ca620d0c10472))))))) (q (q (q (q (q (q (w 0x1bd478a4ce38a8a 0x40c2651cd8d1946 0x33ee1a886e515f2 0xc0435f8c250e15) (w 0x24cc7c08934984b 0x2e526dac8bb113e 0x97c8108e8721fe 0x14cc1a388731e46)) (q (w 0x103c7018c8f1c9a 0x43b26e1c6391aa6 0x23b26e8d0f90d7a 0x1af431584e7076a) (w 0x374419d870d0e22 0x11a26e8ca2d01da 0xb5c87389e5048a 0x21cc69183249c67))) (q (q (w 0x39c65f988d4864b 0x624178815f1e51 0x1afc18d81111332 0x3db4320870b0d66) (w 0x78c157839906c2 0x6fc03d8ac5044a 0x167436c8e0682bf 0x227c3158f391b6a)) (q (w 0xd8468441899176 0x381c68f90330d3e 0x1aec35f86eb0dee 0x12940c4870b0d66) (w 0x1594439815f121e 0x26f4738819f0ffa 0x227c49983250316 0xf646bd415f9176)))) (q (q (q (w 0x1294256890f0ffa 0x3c8c338869f0912 0x220a0c4c5330a82 0x1cb427c88d50222) (w 0x210c48783d90aca 0x3cb483886b30bf6 0x24d41aa86391b1a 0x347c49a81890696)) (q (w 0x21cc1a3834b17a6 0x24d20c4c639113e 0x12242f2807b08e2 0x67c34f869b0ffa) (w 0x210c2b287230c9e 0x1bac1cc83a106c2 0x62482c8b7720c2 0x169c3408873113e))) (q (q (w 0x3b45df41898c72 0x120434f432589ce 0x17047c984e688e3 0x2f4c68f8fca8e47) (w 0x15ac706472d868e 0x2efe1599106958b 0x14cc7918d55204d 0x21cc1a889bf10ba)) (q (w 0x4746ec4d099aa6 0x42486d88dc9aab 0x1afc5ad48dd85da 0x16c26bdc35116ee) (w 0x282435e8351182e 0x21cc2758fc88b63 0x46c65689349bb3 0x18fc1da8f230ce2))))) (q (q (q (q (w 0x267427489950c56 0x93480582cf1266 0x3764275857904ae 0x2f4c832411b90e6) (w 0x41c0f081fa932b 0x934167811b21de 0x235208dc873132a 0x3a8e4218e719bc6)) (q (w 0x43fa08dc10f0235 0x3db450282ad08f2 0x9341678afb03f2 0x37644a08e710ce2) (w 0x210c2a085331e46 0x2d345dd4dd990e6 0x2d362b283d909f2 0xb3c30484a52201))) (q (q (w 0x39c45a6890e9ce3 0x1c2c49a86b30d7e 0x378c46a90131daa 0x40fc4a0884309d6) (w 0x2f4c16783a110e6 0x3c8c49988731bb2 0x3c8a5a6c5410a66 0x328c6ecc5330a82)) (q (w 0xb3c74c8bd29ce3 0x6cc1a882f89d33 0x37ac67742f9835e 0x18ac6da4cef8a72) (w 0x21cc85089a3137e 0x1adc6cf4ed59282 0x26cc076864f09ce 0x3edc46a82d705e6)))) (q (q (q (w 0x24cc487860d07b2 0x25f48508935137e 0x26d45e982bd0676 0x1adc6384edb90e6) (w 0x25f476a8edb1eca 0x268c5f5842d08aa 0x21cc2758bed1442 0x2eca76ac9410de6)) (q (w 0x41fc1cc4bb38212 0x305c2034edb991e 0x2cb416f80ed0ca6 0xb5c0f5824514a2) (w 0x193c7b9440787b2 0x235402789630a96 0x24d449b88ef080e 0x26d419d88732142))) (q (q (w 0x194e1e29112880f 0x13442858407121e 0x28844d186451e46 0x101e44f89411bb2) (w 0x7ac16b8eb10615 0x22ec1a88b5a9443 0x1b4449a86b91442 0x442446a889f204e)) (q (w 0x21cc810893b080e 0x43bc27144079282 0x444c2dc81fb1443 0x2f4c79182bd09a2) (w 0x37644d189b50c8a 0x305e203894110e6 0x19dc39584830559 0x2bda758cbd3071e)))))) (q (q (q (q (q (w 0xf6419b8ee99dd2 0xce40a88cb5121e 0x78c758839913be 0x210c77a811d0616) (w 0x1ae42198dcb0de6 0x408481386d1126a 0x442446a82d710e6 0x6844c049df9282)) (q (w 0x14e437990771303 0x22a455189489e43 0x7c1d88e3c9e57 0x2f5c78a843b002a) (w 0x191429c851f0ad6 0xeb42704bd79c9a 0x37a421d801b1c9b 0x421c35e810701f2))) (q (q (w 0x6847ec8bef0b36 0x2048694f358a72 0x30c47b9c4371e73 0xd1c5e984c301f2) (w 0x37746f584e308ae 0x444c3868ce31db2 0x221c69986f509a2 0x14e40d0859b1bd2)) (q (w 0x3ede0d082469f27 0x378c4264fc98a72 0x26045eb90769f97 0x367a7e7c6f30a72) (w 0x1ecc35b8bd90c9e 0x1dac07680ef09ce 0x3f662cf85ab14a2 0x139a805c4a30b29)))) (q (q (q (w 0x3edc79a50158d6e 0x12bc2ca50318a72 0xb0479c83aca07b 0x37ac5e9845701f2) (w 0x1c3476c8ce309c6 0x241c37a84d12226 0x3edc2cd8de90986 0x3b6644485390342)) (q (w 0x13da79cc8690985 0x1af467744f7855e 0x40fe33f869e99df 0x14e483b8de919dd) (w 0x1bd45ef911299df 0x410621d83b097bf 0x329c1db8e9d1921 0x167c0df8e2514be))) (q (q (w 0x41660d08d229d3b 0x227a832c2c317a5 0x41fe2758dc7000a 0x13ac6e380051269) (w 0xa44236888aa10f 0x1d7c5ec8bbb12f2 0x36c16c802d0f66 0xcec52f82f70d5e)) (q (w 0x16b4223862b191e 0x167c0df8bb91c4a 0x24ca445c71306ba 0x41fc843888b000a) (w 0x22ea843c4eb1b8e 0x421c0ee8d099a12 0x198a843c7130d02 0x25e43ec81e708da))))) (q (q (q (q (w 0x1ecc3ae8bbb17b2 0xbdc35780db005a 0x18ac4e9833b14be 0x38941ae8ca7088e) (w 0x167c38981bf1772 0x25e4182897e81b7 0x2b441aecb231316 0x227c275889b115e)) (q (w 0x378c423446d910a 0x378c41a466392b6 0x20ba84bc8af211b 0x13d42348b730a8a) (w 0x378c4d0811d06d2 0x434e0768c9f1bf2 0x3cc714862b1919 0x214c41f90e9101e))) (q (q (w 0x216452f8c9f21a6 0x1b7c63a9097037e 0x37e416b84eb1a3a 0x124c2458426a12f) (w 0x56c0b190cb0b12 0xac3b3875f195e 0x1b7c6fc8a5105e2 0x230a865c2d718ea)) (q (w 0x1b7c312c0f30c4a 0x15548738e33128e 0x38ce16b82451bf2 0x24d284bc681212d) (w 0x11b484b90db944a 0x67c691446d85da 0x20d475c87ef212f 0x347444d8857112a)))) (q (q (q (w 0x67c40650e989d6 0x214c75c8d2321db 0x13ac68e891f11ca 0x132432d8e9ca1e7) (w 0x2f664bc8bd90d5e 0x1ebc51688c30775 0x119c3c985271926 0x206c0c68c4f0b1a)) (q (w 0x167c5ec883f1c52 0x111c3158c9f1cd2 0x324e71281bf194e 0x43a4649889121e5) (w 0x324e34084eb1a3a 0x28b407780f10c61 0x6342c68caf0a4e 0xe745458ce2a1fb))) (q (q (w 0x1fcc0cf895f102e 0x65c3f44a8b99be 0x43f45458d23212e 0x164266fc6811d72) (w 0x425c0c58aa7954e 0x347466f88391a46 0x347473490f309d6 0x337e0df8c9f09d6)) (q (w 0x3bcc2c68527203d 0x244c4688d230316 0x13ac68e90f319be 0x43f4671881099bf) (w 0x20cc435887b19b6 0x337c0d8889110be 0x39a487481bf193e 0x324e64984eb1a3a))))))))) (q (q (q (q (q (q (q (q (w 0x157c2138be51d39 0x2ee45ec84470772 0x118449a8db51c4a 0x37446ec8941144a) (w 0x23bc49b889f121e 0x421c340846d1926 0x378c422446d85da 0x211475c87fe8abf)) (q (w 0x15542af88d7212e 0x24cc43b8911129e 0x214a236d08708da 0x1a042758d1d0846) (w 0x108c6b188e48847 0x39f460f4be59196 0x16c608485b11927 0x1e40184cdf906e))) (q (q (w 0x1efc3af81c10772 0x58c29483d507b6 0x1624602852b02ca 0x15546f18cde8063) (w 0x11b48438be502cb 0x3ae484b87f08383 0x338e458885b106e 0x70467185550b61)) (q (w 0x421c2368be50aaa 0x7042d888b68383 0x421c2368be50aaa 0x421c46e89408383) (w 0x7060e0846d1176 0x124c671c52b0b25 0x3a762b288429cfb 0x157c80fcd6311ad)))) (q (q (q (w 0x11b40e0894f117a 0x140ee41c1a10e 0x1a04457846da0aa 0x134c6d4508790ae) (w 0x1f1a874c4e3027e 0x3bcc6ce8b2b2102 0x348c7a08399181a 0x215c4ca83770586)) (q (w 0x15542c68527112a 0x348a595d087211a 0x22545958c0d8316 0x2cae8438857211a) (w 0x16343d985272031 0x434c4294ef39dbe 0x406642c81bf1d7a 0x34743798e0d108d))) (q (q (w 0x91480c854b0aae 0x13ac16b887f14be 0x2bba80cc1bf193e 0x1c344d1833b0c56) (w 0x31da577c6f3037e 0x12c06c8ef30f66 0x28b40768b7309ea 0x6fc76f858d0a4e)) (q (w 0x22444728c0d0f67 0x2362606c4011d7a 0x1bcc06d8e0d009e 0x30342a58d1d0d02) (w 0x2f9206dc4eb2032 0x2cac34080db03ba 0x77634081dc81b7 0x297a06dc0db0381))))) (q (q (q (q (w 0x32e416b88591c66 0x43a25f2c1bf0aaa 0x3bdc27a4c0d9e82 0x6fc51680ed16e6) (w 0x63441c4c778316 0x1a046918a8b1de7 0x4c0594a8b8316 0x25c54580d5049e)) (q (w 0x72424480c705a2 0x149c2a285410b12 0x15543d9818b18ee 0x5943d9cbe50802) (w 0x6ec5df41659656 0x1c2462789fb0c56 0x21f440a84910676 0xddc0cb87f10732))) (q (q (w 0x348c84b82850586 0x22c46078367132a 0x16c47a08cdf10b6 0x149c2c88edf1972) (w 0x2efe2aa8e0f0b1a 0x63c2d8885b1515 0x1ecc2aa8bbf19be 0x70406d81651656)) (q (w 0x1a04236894e81b7 0x18cc137416590ee 0x6e4159809f0fa6 0xcec62789fb0f26) (w 0xe6441083670922 0x425c0cb88450ffe 0x21dc4a286811252 0x235c2c88edf11e6)))) (q (q (q (w 0xb0c2af88d706ee 0x16342938995050a 0x24a2159c55510ee 0x1a04159818b0abe) (w 0x2112159c1651142 0x22f480f85551aaa 0x70406d81650566 0x596445893481b7)) (q (w 0x21cc0e090551a12 0x57a159c933113e 0x207c252862b0e5a 0x8c2a28dd91b6a) (w 0x21cc0e082ed1ba2 0xacc4a08933113e 0x237445d402381b6 0xacc4a0802302bf))) (q (q (w 0x17bc543402381b6 0x22bc83f81dc81b7 0x1cb41ec8e6c8383 0xf1478a889b0567) (w 0xd2c39188a3076a 0x1af437a835506a2 0x18e46c689f10d76 0x63441a446d90ae)) (q (w 0x149c2d8c58d0abf 0x7042aa846d0c67 0x8c31c8e291026 0x3c54159891e8383) (w 0x1c8c4ad83b5078a 0x1bd41aa83510696 0x27c444886bb0d7a 0xace31c8e031b1a)))))) (q (q (q (q (q (w 0x152c3798e0d0009 0x155c41b84eb1a3a 0x11b615985270b1a 0x18e44e9834b0009) (w 0x1f4e0c688528f67 0x15143d988dd905e 0x232a159c46d0566 0x772159c2b303ba)) (q (w 0x75412f446d85da 0x34448308aa519ea 0x2244211835111ca 0xace15982ed08da) (w 0x91436f836520e5 0x10bc42f446d85ae 0x12b47da442f8e5a 0x11b4714842f0912))) (q (q (w 0x32e470783251e2a 0x1bd435e86b30c72 0x1c7c1b089f10676 0xacc2aa8d8d0dd6) (w 0x22dc5fd8e6c864b 0x347c2fd83b50d3e 0xd2c42d90710e46 0x27c431c835106aa)) (q (w 0x363437b86bd0d76 0x1bac38d864f064a 0xc9615985551b1a 0xbc41228cbb1271) (w 0x32e416b86df08da 0x62c5ca8bd2885f 0x12b60c6883288db 0x151423687b39022)))) (q (q (q (w 0x20440c887ec88db 0x418400e80130032 0x1c6c327869f05a2 0x18e42368b770dd6) (w 0x35e2236c5450aaa 0x11b2479c0d104fa 0x149c2c685890912 0x7041598555064a)) (q (w 0x2dbc34f41c18046 0x6246e189408567 0x8e0e080231af6 0x164465485291505) (w 0x3d842a58a6d0b1a 0x3f6423385ab038a 0x204c451859f194e 0x224c1ab897d2142))) (q (q (w 0x215c45288a9115e 0x18ac19d88971142 0x9fc3248455087a 0x70607690148313) (w 0x235c4be8a511b3e 0x33a0e2caef12c6 0x126c5e48911012e 0x3aec14f868b0d1a)) (q (w 0x7145e990a10c9e 0x3cac5518877129e 0x1174227862b0676 0x33e13f864908aa) (w 0x367c0e2c6b709c1 0xa7e465885b12fa 0xa7c32782170d19 0x216c46590a1117e))))) (q (q (q (q (w 0x62406788c5117a 0x9fc32484550c56 0x85e2af88128313 0x63441b429f86ae) (w 0x11761ab8815064b 0x33e0c4829f019e 0x378c44a8f6d1e11 0x30c40c4c83510ae)) (q (w 0x22a454e83470fde 0x3fea233c55510ae 0x1ffc7a08097033e 0x29b454e88d71222) (w 0xcec7958aa3085e 0x87a236ce0f0aaa 0x329c0fbc22503ee 0xd9c3cd81bb056a))) (q (q (w 0x1e3441b8cb91aaa 0xa1462787bd084e 0x216c1ab8bd3102a 0x119c23688c5117a) (w 0x10f431585911062 0x32e4707827f0c92 0x2112067c0cf0aaa 0x2a8c1ab8821031a)) (q (w 0x33c14f845d0676 0x43e446540cf8c56 0xfea0ddc94f115e 0x185c2ed85d90412) (w 0x2f4c451846798e2 0x215c4548f3f15fa 0x1a0c4a4479b89d6 0x164419d846d21f2)))) (q (q (q (w 0x31c445b446d8aaa 0x11b44628eb514da 0x155438d864f0f36 0x1bac37a833b0376) (w 0x1c2435986bb0d7a 0x24a636e80cf1346 0x235c43b8b9917a5 0x2a0e19d842f21f2)) (q (w 0x216c5ff846717a5 0x24a40c58a831d6a 0x383c38d864f0f36 0x1bac37a81bb0aaa) (w 0x3cb435986bb0d7a 0x13ac06789a30e12 0x8c1a8833b0dba 0x2e40cf8d78819f))) (q (q (w 0x1fbc24484679862 0x215c2148a9d0b22 0x129c30b85d88f37 0x30c405c8d7908e6) (w 0x62c0c887ef1253 0x2f4c45188130f36 0x22a457e8e2906aa 0x1e6e2aa842910ae)) (q (w 0xd545e984670fe1 0x216c24484a11c52 0x1e6c2368591118a 0x6ec2aa871b0c9e) (w 0x1bcc380833b0d7a 0x1acc35d86eb0dee 0x119e36e842917da 0x20540c889290fe1))))))) (q (q (q (q (q (q (w 0x2ffc714835517a6 0x119c0c58a8310b6 0x383c38d864f0f36 0xcec36e81bb0aaa) (w 0x1afc35e86bb0d66 0x1c0437986f70dd6 0x33c1a8842917da 0x152c2d840cf8046)) (q (w 0x6ee1bd86770e56 0x119e61880b91af1 0x62c0c884890fde 0x6ec568858d0b12) (w 0x204c1a3835517a6 0x149c2758857213e 0x3b5a0ddc5410a8a 0x3ad463c888b0b52))) (q (q (w 0x1caa236cc090876 0xd545e9897d0cee 0x216c83a885e8b63 0xcec88485b110ee) (w 0xb6414287708f37 0x6fc52f8bd30d5a 0x224448488cb12e2 0xcec236879b129e)) (q (w 0x152c2aa85530a9a 0x21dc83a885a9117 0x35e40638c311892 0x44243cd84830392) (w 0xd541a3818b0676 0x266407890b28f37 0xbdc35782d705b6 0x20bc0df8a5f031a)))) (q (q (q (w 0x11b43cd894f1196 0x1aa4544446d8676 0x34cc75a8a5f1546 0x5fc4eb479b9812) (w 0xb6c4cc802d0096 0x297c17b86af156a 0x242621788f1037e 0xd541a3846717a5)) (q (w 0x12843f8885b08cf 0x2aaa494c489118a 0x242443b894908ce 0x11b4707879b1252) (w 0x16342c4818b0912 0x6ec1a8833b1116 0x149c2a285330a82 0x1632067c023019e))) (q (q (w 0x204c293855f1ae2 0x4292236cdcb136a 0x21e4409479b833e 0x1fbc54e818b0322) (w 0xd8445488570f36 0x22bc38686eb0e3e 0x21e6275846d15a2 0x149c2a282170b19)) (q (w 0x13ac2368ad110f2 0x21e66428a2c842f 0x1afc43c8b5b1195 0x1c344a7862b0d7a) (w 0x3c3a445c9b50e22 0x163446e818b0de6 0x32a4077908a9253 0x109c02587b10ece))))) (q (q (q (q (w 0x323421f86ab1e7a 0x23a44768c9f0b5a 0x28b62a68553037e 0x18ac2ab8845106e) (w 0x314c2758d1d13a6 0x21640b08aa29507 0x31544228837101e 0x274c31586491e6e)) (q (w 0x435c42c4a878316 0x203462c8c5505ae 0x224441788cb0322 0x164c0c58a87129e) (w 0x149c49485571506 0x85c44585410a8a 0x16340c58c1e9253 0x9ec1268bb29507))) (q (q (w 0x24a42a089d30c92 0x13ac68e82171116 0x85c44589291926 0x163451685929117) (w 0x24a655188e902c2 0x252454e879b0ffd 0x1fc2516c55510ee 0x231442d8a9d0f36)) (q (w 0x1c443158a2d10f2 0x155438f83610d7a 0x1382516c70d0dd6 0x62c79b86491336) (w 0x155438f8361145a 0x1c3437586bd0e22 0x2a1e7e588de945b 0x1c3435f8b5b1459)))) (q (q (q (w 0x8c067888b042e 0x2a260c5839a945b 0x6fc21f8db91189 0x2a2e4bf85ad0b56) (w 0x2a2c4a484971b71 0x1c2c315864904c2 0x30dc4bf86eb0d4a 0x155465c8e0f0e3e)) (q (w 0x2a2c1b08a889517 0x2a0c2aa858d0b12 0x85c51685270a82 0x8c067888b0aaa) (w 0x85e7c2841a819f 0x222e6388097098e 0x225435b8acf14a1 0x139a516c9631576))) (q (q (w 0xae4268826314ce 0x193c33b868d1e7e 0x30e41e2879f145a 0x29b429484a11136) (w 0x229444b858d0b22 0x18ac14288572042 0x1e1a33bc9a30c8a 0x193c17880ef1fba)) (q (w 0x1cac16b8a510ed6 0x18ac33b854b1ec2 0x224c45181bb1346 0xd4481085a91026) (w 0x22a44578bd306ae 0xcec2d3889710ae 0x34cc3298b788377 0x19de4d186452212)))))) (q (q (q (q (q (w 0x1dae0f58ba10615 0x1e1e4aa88df05ae 0x13c88487850ced 0xd442d488c50f0e) (w 0x8c275888712e2 0x3c43b34677819e 0x1b7c16b8a51048a 0x7160e28aba8f0f)) (q (w 0x217c468897d078a 0x258c0038c390f0e 0xcec3468c430c9e 0x18ac5f58a6d0b22) (w 0x1a362c685291346 0x188448a84c71df5 0x29443c380ed1872 0x3d046be46219bf2))) (q (q (w 0x1e1e3f988d1033e 0x67c7b28653178d 0x1e1c1bc86d51132 0xabc4d1864517d6) (w 0x1a34310815909d6 0x12842448a6d0676 0x1a362c685290b22 0x71475d819f11e5)) (q (w 0xf1481085a91862 0x22dc42d87f1068e 0x122453681590d1a 0x268c32285910942) (w 0x9140de80f2838b 0x1b7c16b8a5105e2 0x1e7e1ab88248d1b 0x1a32479cdcb1ecd)))) (q (q (q (w 0x44244af8fe30676 0x1e7c77f850b11e6 0x123c76f858d038a 0x268c3228e690b22) (w 0x35843e841c586a2 0x239465a8f41033e 0x20bc46585290c42 0x247c406835706a2)) (q (w 0x164453684a1038a 0x40820e2c33b0b1a 0x1a2c327872b1066 0x28c124814a8d1b) (w 0x1d9c3b7877b1872 0x3bc0dc8759001a 0x2944178824501e2 0x28e250849705ae))) (q (q (w 0xcec34685831072 0x312c00385570a9a 0x3c9a0a5c54b0de6 0x1cac3278b2d09e2) (w 0x52c56a424983d6 0x34744d1862b06a2 0xb7c079414b89d6 0xb7e16b824503d6)) (q (w 0xd5c81286d11045 0x294445382de89e3 0xd447f142df83d6 0x13c416f895e8b07) (w 0x160c19d86f31896 0x7142a5814b12d6 0x7164fb8b088297 0x33c0dd814b0ced))))) (q (q (q (q (w 0xb7c278414b8046 0xcec6fc80a305bf 0x16342ab854d0b26 0x217c2d88ebe8147) (w 0x16c475a44f1809e 0x13c4051835110b6 0x163468e858d0a96 0x149c299854109d6)) (q (w 0x8c0dd86770296 0x52e14f80a3819e 0x1bc47ad88270f31 0x132428983e50d4a) (w 0x162424d8621084a 0x6e4528815b02c6 0x1d743da87670eca 0xbc40de8df90dbe))) (q (q (w 0xb7a0adc2d7048a 0x421439541bb8676 0x1a44327828b0cca 0x154c2c287df0d16) (w 0x3bc0ad87650a96 0x6f41228a511bf2 0xcec16f82d705e2 0x13ca0adc9a30c56)) (q (w 0x1abc4cc88f900a6 0xbcc5e5861d0516 0x161c0b1868b0d22 0x31243c3428b9cd2) (w 0x1624244849b1132 0x2fac0c581910516 0x257a14fc9a30c56 0x62c19d829f1132)))) (q (q (q (w 0x3b4214fc34706ae 0x152c2ab858518aa 0x56c4d1862b053e 0x20da0adc9a30c8a) (w 0xa7e2c1818d06a2 0xd5c46e415b82b6 0x119c3f5415b82b6 0x263216fc7851066)) (q (w 0x5478a801f0766 0xf962a085330036 0x6d443583c50b81 0x122424d82df0b62) (w 0xf9438385410a8a 0x152c41985b0884b 0x6dc1f284250b12 0x6ec1788191031a))) (q (q (w 0x62c19d84eb05ae 0x122416f41bb8a4e 0x634278854b0b12 0x149c0c584eb0322) (w 0xb7e2a085330a8a 0xb7c863910912bd 0xa7c2a280cf0376 0x33c0ad854511ba)) (q (w 0x28e0a586770146 0x21320a5c46d115d 0x6ee414815b831a 0xf1414fc0970835) (w 0x1e143f5883f08f6 0x12240c6819109d6 0x126c293854b0b12 0xb7e293854b0b12)))))))) (q (q (q (q (q (q (w 0x40841ce8dcd0e55 0x18ac0c682df1066 0x62c379870d13a6 0x161456f880e85bf) (w 0xabc36886911046 0x408440b839d204e 0xb7c86390a92212 0x1c342a289d30c56)) (q (w 0x255216fc18b0de6 0x30b446f855715be 0x221c6999109109a 0x1914011814b09d6) (w 0x1c3429980cf13a6 0x211a1cec0a30de6 0x20cc61690210492 0x312c2a584eb1072))) (q (q (w 0x149c2c6854b0aae 0x28c0a586f30e1a 0xb7c1ce4249819e 0x92406780a30296) (w 0xb7e67e870c8493 0x163448f8527078a 0x20321cec55714da 0xf964b88b9d1a8e)) (q (w 0xe764b8839d10a5 0x42941b08f6d215d 0x18ac323885307ca 0x2372212c8910e22) (w 0x10960c584250a8a 0x1094465887111b9 0x28c0a58249073a 0x622051c0cf0046)))) (q (q (q (w 0x155454e87ef0582 0x157c1aa885717a6 0x52e45483571026 0x3bc3578f0d0ebd) (w 0x6e45e582f101e2 0x313c14287bf13f6 0xcec443882917a6 0x155476f8e0f06ae)) (q (w 0x3bc026807e8313 0x2f2c112821f01e2 0x313c4fd81b9056a 0x20c476f8cb91c1e) (w 0x2a7453683670b22 0x119c7b3407f8aaa 0x142c1e2888b033e 0x1fc3f48eff1036))) (q (q (w 0x383c1ab8bd3050a 0x122476f858d1972 0x2a7453685911062 0xdbc51b42498aaa) (w 0x21ac85d807f10f6 0x29b412481af1022 0x32e41ab83670312 0x6262aa85911062)) (q (w 0x3d040cf8d611079 0x20e441f87eb196a 0x2bf419483708493 0x10bc1244329946e) (w 0x29b42c685271c1e 0xe7619d8555153a 0x28dc7d887ab15f9 0xe744264425884e))))) (q (q (q (q (w 0xddc78441898312 0x20dc1608d551162 0x216c5e98a9d0fe2 0x52c2aa8189118a) (w 0xb04784418986a2 0x119e1038b4a873b 0xe72236c3570375 0x7244af84f19eda)) (q (w 0x2f4c1aa8357031a 0x72427888388b0b 0x18dc3548dce8b0f 0xa2c2948bcb05e6) (w 0x383c2aa852b02c6 0xd541ab85868517 0x10bc3d9858517a6 0xd5c19d85551c1e))) (q (q (w 0x16c63758cc48b0f 0xd440a5858708b9 0x8c06780a30312 0x626353901a8297) (w 0x131c7cb445d95fa 0x2bf435389788b0f 0x19de6c98b5a8c43 0x1e6c4038ddd0685)) (q (w 0x1af4375871f06c2 0x16342c885270e1a 0x28c0a58555110e 0x38ca346c023019e) (w 0x383c21781a505de 0x1fe20d2c5551972 0x1af46ee886b0f36 0x1bac38f83610e1a)))) (q (q (q (w 0x163454e85270e1a 0x1554067868d14da 0x237a177c14b0146 0x38ca346c8c51ac6) (w 0x1b7c4a381171272 0x155421782d718ea 0x2db42a281c8822f 0x213214dc18b0536)) (q (w 0x155414d88df1aaa 0x355441a442f910e 0x155442b829b112a 0x1c7c1578c868de3) (w 0x1c3431586eb0d22 0x126c7c185270e22 0x3bcc40b47598aaa 0xf1416f85450edf))) (q (q (w 0x12b4854477b91a2 0x1d643bd829b1096 0x62c2aa86f1034a 0x35547678836895b) (w 0x15540c5829b0ef6 0x6cc5ad885a8de3 0x62c25687590de2 0x1bc60f58fb0895b)) (q (w 0x33c01184ad085d 0x28e177814b0146 0x1f1c20d83eb1e7d 0x3d0404b888b2226) (w 0x149c24483c5196a 0x29b42c685911136 0x52e0f18fb0819f 0x22ea125c24b0f51)))))) (q (q (q (q (q (w 0x21cc1a885a902ca 0x4242734165913e 0x28c0b2893285df 0x8c0518941080e) (w 0x2bf45b4893482cb 0x18bc46a8ecb1eda 0xb5435482d705b2 0x23c452f8aa3088e)) (q (w 0xa14439893711de 0x2bf42d88bb4885f 0x18541e28722895b 0x1c2483886bb0d7a) (w 0x1b742e28bb50c56 0x28dc1b0839c8b63 0xadc3fe88430aca 0x289449a85b1073b))) (q (q (w 0x22ec21789330e26 0xd544398bd306a2 0x8c49d833b02ca 0x1d9a2d8c0a3113e) (w 0x87c07780f103da 0x109c31b81b91796 0x2ed4760868f0886 0x24d41ce87238ca2)) (q (w 0x16c46ec8461144a 0x2f4c40f88bb085e 0x23bc1ab835506a2 0x24ec44f8873126e) (w 0x1c4c19d80230146 0x4374813416582ca 0x442436888d51086 0x24cc0df8ca7126a)))) (q (q (q (w 0x8c44f84070c56 0x1bcc3868dd913a6 0xe7605181651282 0x93413d8bb31175) (w 0x274c22c80230c92 0x28c0b286f30e1a 0x2504011839d080e 0x2d6c45d439d8146)) (q (w 0x18ac35e86bf10f2 0x59444f87110e1a 0x436a203c0a31266 0xb6416d802d1856) (w 0x297c47882f70c5e 0xbb449b88ef1546 0x1dc2217c1bf14fa 0x19442cf81e71d82))) (q (q (w 0x29f4217833d21b6 0xbb4230871311de 0x3c4c3fe442f837e 0x10bc2d8c2af056e) (w 0x4246128b5a885f 0x376421788bb0ef7 0x227c49984070a82 0xe740b280231276)) (q (w 0x3a7457e44078146 0x1c343758a25126a 0x59401180a31276 0x2892217c39d0e26) (w 0x1e161ce87130146 0x1e1449a85b10e45 0xbb42178dd908c2 0x24ec44f893711de))))) (w 0xe740b280230146 0xe74203815f0b4e 0x1658146 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,633902378470253128615815995445),(3,1491011),(4,8560329696078257004680),(5,1108003719927685303),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,9445872508951200071767),(20,1012661248817965633038679588870),(24,164637064501175201275611740103093278292608595857219602),(30,71335072983970160288530573),(33,7342691439533838475398),(37,391858250309730311),(39,140204712902839),(48,42540448223629257628799075657720717365),(56,508946894765039623),(57,391853304319385607),(59,77076363628827247440576647),(62,7933032307332180639879),(63,21103786585557415834608294574533369885),(70,936859236700397701),(81,77380587516736247843004503),(85,66498484090639526938181777),(88,7527046278734169563268),(91,4422080338314117699579800034803847),(93,42540448223627141602597232549240168501),(96,105014636109975),(103,42041480454488881643359846380698140704),(109,9445818460256972906672),(116,15369650309),(121,126112335646474244),(125,16979828883),(126,125906229469331),(128,139100503318685),(130,98531217785703672605704233),(134,16980025501),(135,15033868457),(139,314468810091766577252316651561),(141,5192923329040899386955888769892439),(165,752170964343382110),(166,9224371956933029240979),(167,9445872500153832145056),(170,138003609215111),(173,1080925489729904669),(175,1008876141962518580),(178,77380587516736247842922525),(183,9298167939327006572692),(184,102265387180181),(186,66800826099900788803485832),(188,66498963579883003948712076),(196,55313042274368890455441495),(210,38387564173822130957754409),(211,348491351847970878495085418039322276978741),(212,139103322169492),(213,140752589652176),(214,1157525720689459336),(221,1080949679992872993),(224,135804451586069),(226,139646432886836),(227,10773348923201055662084),(228,85771571437601),(237,810742502202318980),(238,633902378470253071441211351092),(239,1026919682362613892),(240,1026919682631049348),(249,262460819745340580137078677510),(250,10847144907794660253702),(251,88859811120687052333850660),(253,792729753027379335),(262,819750800968704134),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981531652230),(267,62871559093858648388722770),(268,123615875086332472095555588),(275,16711999713),(278,10067517576),(279,631419243840446821342454792354),(282,819750800968704151),(290,391843407506776071),(291,1153045214430617760),(292,8449599617263038873616),(293,1436706559140151340),(297,995357646566178889),(300,1286294),(302,9408979023552627589310),(303,102266259734690),(313,1035950524204638342),(316,141304223744096),(323,88859811120683203371794438),(324,56628540219439),(325,172882219769758350219622782772191495987229),(327,30239925592079),(329,112713432014996),(333,77380587354614910346338337),(335,936859236700815505),(337,14429610120),(345,633898146676459607517467230240),(349,33853833920188962826453008),(367,1153060607593316540),(373,837769598330101906),(375,120960373522613),(380,16980025507),(383,454892702778236933),(390,13490364585),(393,125355601207437),(394,104465886920854),(398,7010587006257308090470),(402,810701262730567709),(404,787368252549702702412788514846),(410,1108009767241474203),(411,423386198426705951),(417,1080973868241920017),(418,103915527094429),(420,1139536062601142440),(421,76473450461726243993059496),(423,91813382119477),(429,16980582625),(430,4685936917166730846263),(435,69825297080351),(446,1148522920622260386),(447,1153061707843035311),(465,609136020754357694537387278470),(466,436899746758762513),(467,17614360255194815450199064448174727207),(469,216060880781411),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,1459208065542299652),(478,1459221259950268420),(480,9335097462319832735945),(481,8301958181607116439685),(484,118210990080133),(488,1026932878649892996),(495,103913848496181),(497,12027664488512367419431),(498,76775644631271956001071145),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(519,140204712960173),(529,5192925808548234590485853589921844),(530,172882219891467663424346446324712698462238),(531,15053020595190753755202),(533,923326993851793540),(535,633901772937337561950874181719),(536,932334193106534532),(538,2821343747336448300023792045909265098477895700),(539,986377388634980484),(540,1080924390957080656),(541,119860593524899),(555,108313439338637),(557,8154397739816322334856),(558,6752080350259691896919),(563,69822476669747792068747351),(564,262463237855265752723526688774),(565,572019280922140745),(566,9335133469118967848993),(567,136905708085417),(568,77380144848951916751347888),(578,609136323133350497794323972231),(582,1108003719121903763),(586,65799361937179488204363274760380432425),(598,633901772789344737757850484784),(614,118209782218888),(619,122060220588179),(630,76776124679021165869269079),(632,9445557220689910710417),(635,97315973308454),(640,122060220711062),(643,1013428127551529110),(646,633902075796053850299794063534),(655,139103322226908),(656,140202162643145),(670,9335065932723052249140),(671,67),(675,1148557009375518910),(687,756658066396815389),(700,139653010940118),(702,1071984270166769830),(705,139100904914972),(706,633901771645804222375434395679),(707,116008610938967),(720,17114833145),(722,15436906723),(724,1148557008704086178),(739,609139345890729509867723448446),(742,1148550411231920335),(745,572008833883758630),(746,76775977105068579482034350),(747,131404995559591),(750,125357748822163),(752,9408924972109419585698),(758,1085495618804056136),(762,139104932913321),(770,16712081609),(780,1153025970829262897),(784,4685981958111276752969),(785,3910984495092619116572),(786,2150086464202991550861829935874054),(787,8892371098750475092164),(788,1135017616814973060),(792,982952804159415149939734495236),(793,8154217538649642565661),(794,1639371844329504812),(795,32946918338680239438708780),(804,1080994217999302828),(805,1108007568822427798),(806,1135037413527748780),(809,139103590637769),(810,508963389318815791),(816,13503521126143398363182),(817,1144040756035117111),(818,13503584176538181550126),(827,13154877621),(828,1144046262788341934),(829,1080995317645164718),(830,1144046262788145326),(831,1144045712428351662),(838,1139542654636703796),(842,9408979023553701068962),(844,9150634525732254580777),(846,8892402627796626940069),(879,51682885427219),(881,10067443845),(888,4685981958111276490793),(894,1144052860663316666),(906,1134990129024237622),(907,9445881521099398504638),(913,1416251145350903113626619865306855609209266205),(917,1153061708313116862),(918,633901773564598933446817456290),(922,1139534412930949282),(924,17114800353),(925,17114800343),(930,1139534412930949280),(932,139104395993248),(940,5192923313020123082960035147079753),(941,70126220757660545743331415),(942,1769950938648330244),(943,1787965337157812228),(944,140750106255527),(945,1751958533056086060),(946,1823994134176776196),(947,1842008532686258180),(948,9224412492627606724791),(949,594266229114309588684034687017),(950,14765711541),(951,819740900598399009),(952,2292162378722577750530310229311524),(953,16711999689),(954,262474118076966323544475885574),(956,84326745359715936150102082),(957,77380587588826832800546997),(965,3252519),(967,3350823),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(976,21103786607843360110794381294502821932),(978,140200014921878),(979,3187007),(982,6752183940748373975134),(984,3252549),(985,89620667441185),(987,262474119257666047147497807878),(988,2576145823432301823178280070594564),(989,14794766178158820032578),(990,14942340130748496445506),(991,14610298737421724516418),(992,118210789040263),(993,1153060609002791112),(994,110513066672275),(995,756685010740740136),(996,12876304794493026664514),(997,1026900988382969956),(998,900800198816596040),(999,138548264091780),(1000,1143994578694602878),(1001,1143983581094486045),(1003,14899929271),(1006,1080944183911415920),(1009,963850593599782998),(1010,819735405523927094),(1011,1035908187637710950),(1014,657604719426961424),(1018,110512261300374),(1019,1040435979809554582),(1026,74357498236005667501957255),(1036,1008886589873487968),(1048,4685909891720273322016),(1053,9445881522745243041965),(1054,80273342496798),(1066,990891434696556676),(1068,454893802491289620),(1070,9408979020801566482594),(1072,9445777897071450554528),(1073,810728206269186100),(1075,981897982156251301),(1076,1139534413065109649),(1078,9408979023553700995234),(1080,140754468380829),(1082,594282856124500891624589729940),(1086,1130504121851306078),(1087,3911173669917072728105),(1089,1107986125593870486),(1090,463926290647785513),(1093,626460531585092781323930288215),(1095,144296839433669864773165352837227412168722),(1100,140204712583328),(1107,22542538678277),(1114,8486470663287281696936),(1121,26391030702085),(1126,125908847091913),(1127,139103322169540),(1134,1144000075715584033),(1139,139103321890992),(1140,486444288650321940),(1142,486444289657053225),(1144,454900949786730537),(1146,2150098844208105591415719610859524),(1147,42540448223629559860024322122297565237),(1149,633901773822875853627641831511),(1150,1085493419378811016),(1151,463901001544704022),(1152,8412530547011919970441),(1153,1116972980930379896),(1155,1117012568181407864),(1156,2576116111964664582340005916385313),(1157,8892362091551219843205),(1163,110016382110509113201205268),(1172,326696994380769061186523018387780777877533),(1180,21103644531929143198848045331077283846),(1187,69825297096763),(1193,274744319032999972),(1203,270245118055981061),(1212,463922444504809545),(1213,463924093772251215),(1214,140200551743650),(1215,69825297276990),(1216,140202833838288),(1217,12148162717),(1218,1148536116574019782),(1219,463918595274473480),(1220,463909248217432086),(1221,463922444504735766),(1223,1071984270166614182),(1224,1153061708313116883),(1225,887309742778802308),(1226,9445872508950931685538),(1227,572008833883758614),(1228,51682885394454),(1229,1153060606586691772),(1230,1153060608667254932),(1231,34088551882774),(1232,391847256133115935),(1233,1153061709319864540),(1234,1148539965200285846),(1235,115462211010693),(1236,115462211281029),(1237,140204713017564),(1238,1067452075250319412),(1239,17249017952),(1240,1153060609405583580),(1241,60480052568134),(1242,140204712886460),(1243,14765670581),(1244,17248010360),(1245,2555860942180513008015369606545454),(1246,10805313566),(1247,140204712886453),(1248,1148541614937571488),(1249,140204713124072),(1250,64987179143083960426365063),(1251,140754200109225),(1252,8707894651363880632489),(1253,1040449725517078678),(1254,572017632124526614),(1255,69823915515782242878865495),(1256,123709152665801),(1257,1153061709319864508),(1258,10804772892),(1259,1992383480595044417540),(1260,140754200436937),(1261,9999646748),(1262,135802303979668),(1263,42540427881791277281854893849584525365),(1264,1153054008375845024),(1265,9445818456959310438560),(1266,30240126828564),(1267,136905774579798),(1268,92368976379944),(1269,109961162588212),(1270,16712007863),(1271,136902688039081),(1272,9445872508951536042172),(1273,1153060608666992819),(1274,16912654388),(1275,139647976980532),(1276,131951395471412),(1277,262470492037476332793191841836),(1278,17181909207),(1279,17181909175),(1280,12617949331),(1281,896315842521899142),(1282,1153054008510218409),(1283,7933005284632488460420),(1284,1153060609606779061),(1285,14765711508),(1286,1148522370866495638),(1287,104465886945415),(1288,1107989974219931795),(1289,454903698095767557),(1290,3800484190580187258921),(1291,116011228913830),(1292,16980263069),(1293,1044947826982305928),(1294,105015844151461),(1295,112713432014995),(1296,1008927276904005728),(1297,348491351847953531314017553326820743880733),(1298,9372085527155850346583),(1299,117658549485654),(1300,10940063840),(1301,127554691555400),(1303,69825297342526),(1304,116010759012502),(1305,9335052421375286984858),(1306,2089209),(1307,572019281996005438),(1308,1144019321397624999),(1309,725132872629583952),(1310,1144045712428294318),(1311,1116993323036344440),(1312,572008835561537558),(1313,12147990664),(1314,83021986971678),(1315,118209782243382),(1316,1143997327339405366),(1317,1085478022457639048),(1318,140754468339869),(1319,609139345669368572183893950536),(1320,32989040254996),(1321,9076816019291618558130),(1322,139650796011693),(1323,3579091739247529664529),(1324,110511657238673),(1325,70126147096801536703266948),(1326,135254830145686),(1327,454896551270432809),(1328,675614714923229234),(1329,110511657296005),(1330,1044961022799585444),(1332,105007051849766),(1333,572010484829143110),(1334,508960090515644448),(1335,2271904730338006202848682145497134),(1336,121502545199184),(1337,34088551882790),(1338,9445881522749001547998),(1339,140754199945384),(1340,76171182117838041390874820),(1341,9408979023553701060770),(1342,454892702644117542),(1343,508960089106333764),(1344,32989040255012),(1346,100617461989524),(1347,1080963974650789975),(1350,1992383480595245744132),(1351,5132058759699407531524040141357188),(1352,9445818433865673605277),(1353,633898146676441616215547707565),(1354,9445818464106941382829),(1355,1148555905367113890),(1356,508960089106333704),(1357,30240126844950),(1358,508960090515308561),(1359,114905475416096),(1360,633901471333153050184327233708),(1363,7379346201162784440350),(1364,1049450876786745509),(1366,99517749108884),(1367,900799097895395409),(1368,8117414157133615865989),(1369,9335097462319832473769),(1370,69825297104947),(1371,122602056810528),(1372,9224227824150620070042),(1374,3579091722201878208533),(1375,14094073949),(1376,1044961022799282309),(1377,1080933737073991735),(1378,77380661420846272550281435),(1379,5071211535724672334564730135298228),(1380,83016819294246),(1381,572010485164728400),(1382,125908846542981),(1384,9371909852130196578344),(1385,1126035161940942995),(1387,88517196365904),(1388,4868332964281059952614886513688712),(1389,633902378470284654364506906677),(1390,508946892819054609),(1392,436900847075713053),(1393,436896997308817439),(1394,1080917242319282206),(1395,572024230469419055),(1396,74357830281905344559308966),(1397,14765162565),(1398,14430011540),(1400,8560329705973257527462),(1401,9445818464106941358256),(1402,4685936913317500280854),(1403,495452589698629654),(1404,9445872513349582291125),(1405,9445872477061671829664),(1406,572024230469492830),(1407,16712122593),(1408,1121523316177813670),(1409,70126220505421030774784055),(1410,9076811512392852299974),(1411,1108009218089869510),(1413,118210789040275),(1414,135254360244374),(1415,1148555359034204343),(1416,125908847050957),(1417,103915996954786),(1418,16711950519),(1419,1062975421307985957),(1420,60480052568102),(1421,1026924081684324520),(1422,1107994922022486151),(1423,1144046262788087982),(1424,314470321470415540720478142508),(1425,463922444504735782),(1426,8560329707621518287023),(1427,572019281391935567),(1428,8560329690579088072873),(1430,495452588557656105),(1431,15100608645),(1432,572010485164728352),(1433,572019281996062758),(1434,1148544910854865065),(1435,99517749002373),(1436,9445557221238995419293),(1437,67627347927110),(1438,12148162724),(1439,9445746396615486808224),(1440,9445872500153832251552),(1441,495452590436966473),(1442,9445818456958974943392),(1443,74357424264358147099336872),(1444,609136323133165828765366542398),(1445,69822476669742844266422359),(1446,42540427911503047777947150454799204439),(1447,10738647173),(1448,115458654150789),(1449,16577200261),(1450,9932873797),(1451,16711999717),(1452,140754200436967),(1453,12617949362),(1454,139100368961693),(1455,508946894630821896),(1456,508946894631018513),(1457,1153025969956905120),(1458,2576143350272896773001130426146857),(1459,9445818436615861977248),(1461,3800452665382795665439),(1462,9445579743085422968977),(1464,140200014921894),(1465,990873288660639780),(1466,15100723348),(1467,9445872513900143747260),(1469,9076843046387410083975),(1470,9371702642014297694248),(1471,14094467253),(1472,76773726359070265446875296),(1473,77380661366797577248817318),(1474,108307264643080),(1475,8781690634858913120422),(1476,633901773232535033665169932448),(1477,14430011573),(1478,77380661420849018577494191),(1479,8892375602350102446216),(1480,1085495069048594558),(1481,1013430327111630998),(1483,360328106927792145),(1485,1040432131183132807),(1486,9372026932528314458153),(1487,463918595878494230),(1489,4058747614811375722537),(1490,125906229543045),(1491,9445881521099733713007),(1492,1108016912255041711),(1493,572019281995890736),(1494,8560329696077853819015),(1495,1148541614467727510),(1496,117659959222405),(1498,572019282331623472),(1499,1153022121666150550),(1500,463926292795170823),(1501,463926292795432998),(1502,626464157735029014700822872144),(1504,1148550411634221218),(1505,69521499588933697965695072),(1506,1135039057156775977),(1509,238715522013962260),(1510,14429905059),(1511,1482915),(1512,139103322128532),(1513,139100905914530),(1514,1135011022027219100),(1515,1148557008570163406),(1516,21103766318007325407548764351556395049),(1517,9076870068535266418886),(1518,609136323133309965396133789758),(1519,9445872504553489531099),(1520,9408947495606255190178),(1521,138550679625751),(1523,963869838073323654),(1524,16712007895),(1525,1153061709319733421),(1526,77380587633869427754893516),(1527,9445872508401713160340),(1528,574473093641759578005508784260),(1529,572004985123282975),(1530,574474002033391393988452622470),(1531,9408663734191759048854),(1532,92368977051688),(1534,119989355976491107170304004),(1535,8855473082259450224692),(1536,70125113953013925757911172),(1537,905311496569012357),(1538,66496380738436621734060102),(1539,950367834143244420),(1540,1026940575633997924),(1541,633901773896658357116427010258),(1542,8117472705028484677780),(1544,1153061704151982240),(1545,88859848212345678522023959),(1546,1153060609606910013),(1547,5192923328738704825532679428243543),(1548,553998283530739753),(1549,7047444454062500708488),(1550,15101141125),(1552,508960089106317320),(1553,70124191552745548490227780),(1555,1080994217999442085),(1556,77380587620358628872519861),(1559,77380587534779238151790760),(1560,102266460979345),(1561,103365905481791),(1562,4685981958111746252841),(1563,69825498669118),(1564,123314603042287727034376258),(1565,1139540462862303411),(1566,508967237811044429),(1567,1130538760830238870),(1568,5192923331761130073033802836680870),(1569,7584178224),(1570,1144032512986611838),(1571,1116994974048518160),(1573,1153061709118423223),(1574,77380587498711402630520873),(1575,572010485097168925),(1576,21103786607844569405611934390459482116),(1579,1080994217999442092),(1581,77078171589914098054824056),(1582,75319768064036),(1583,124809201172684),(1584,108309143920676),(1585,1026932878649893029),(1586,463924642386993193),(1587,572017632325591071),(1588,7674777890300112208007),(1589,423386197419933718),(1590,1148536116574019785),(1591,77380661434360918045065336),(1592,139102315454665),(1593,572019281996062790),(1594,423386197420032007),(1596,1144034165945630846),(1597,1148557009710989502),(1598,8117513257767505510534),(1599,76774722469722402436710526),(1600,623996742056093830621481533600),(1601,9482765963555997745204),(1604,9408965508355497582782),(1605,508963389318750249),(1607,140204713017532),(1608,33853944744784538091667500),(1610,127008492937417),(1611,4132561606655657517102),(1612,139100503318676),(1613,9408979023553701462238),(1614,9408979020803647135934),(1615,7181475876),(1616,247725470584791078),(1617,77380587593330983257620649),(1618,56631425687559),(1619,59380540940324),(1620,1459210814321369092),(1621,77380661380308928101482672),(1622,59380540940356),(1623,8032148671856153285989410246230045),(1624,1139548159443050557),(1625,141299458900022),(1626,15369576595),(1627,1085497268072390852),(1628,8523702366),(1630,17248010352),(1631,9445881516150925017278),(1632,9372085481522493915188),(1633,120960709066900),(1635,140204713033911),(1636,436892599463755784),(1637,108312969494662),(1638,1040449725517054102),(1639,76473450488747290592059524),(1640,626467786025566774630070681732),(1641,1026920232789540996),(1642,127008023060630),(1643,968378385771700374),(1644,12685058222),(1645,75868618400830034323161175),(1646,118203875909655),(1648,17614035657403322253988199937570127876),(1649,436893149487693853),(1650,69826370846779),(1651,9445881522748665594029),(1652,15100706952),(1653,121505698775056),(1654,65894390187793823386845316),(1655,77380587588826834210005192),(1656,8892375605650314944687),(1657,981902380337037398),(1658,1153024870982221999),(1659,436900846203641888),(1660,968389382095954055),(1661,1153060609539350696),(1663,56631627382820),(1664,1139547059999326328),(1665,279807698028289527123580387394),(1666,69822218338756372330168407),(1667,3800466176181677580310),(1669,74960780054225079094665238),(1670,1026936177184374916),(1671,4169401061504159309853),(1673,139654888955999),(1674,9445872513900143411373),(1675,8412697197792869286036),(1676,572010485164277791),(1677,121502545199136),(1678,139652338819167),(1679,132503634845858),(1680,122408425186410819356295234),(1681,1139543209158131872),(1682,1004364845820747808),(1683,77078245480477032680317118),(1684,77380587633858430155210914),(1685,436900845800652817),(1686,1013429776953188487),(1687,837764648178663557),(1688,9076838533990616055943),(1689,1080983771162443888),(1690,486444291670548557),(1691,118210990350469),(1692,8560226111637156855941),(1693,1040453574143320214),(1694,609136625549358428175966994566),(1695,594281344819589377503037358216),(1696,8560293666731079549064),(1697,1044949476249747589),(1698,115461875736723),(1700,508967237542346769),(1701,633902378359595187678180262094),(1702,4685981960860659916841),(1703,8523395679379461947524),(1704,77380661420849022000152751),(1705,1153061709319905485),(1706,572008835561480223),(1707,1067478469435760772),(1708,110511657238663),(1709,463914747386470468),(1710,463901001544548359),(1711,56631426162767),(1712,110513200824455),(1713,16980041909),(1714,436893149621911583),(1715,140202431144134),(1716,1148554809681158351),(1717,1076486768202145926),(1718,119859250946199),(1719,1013429776952729733),(1721,905331838540906661),(1722,16712081640),(1723,8744788136213368578196),(1727,10738532485),(1728,9445746397715132653728),(1729,139104932864183),(1730,12282232979),(1731,110513066606725),(1732,9335178533710866424028),(1733,9335065931073785004166),(1734,9445872513900143747292),(1735,76774685215916594054111254),(1736,5192923331761425261500518847054021),(1738,99516540854405),(1739,1035941177416278153),(1740,1107986125593673863),(1741,1108007568553951415),(1742,76471531784132960567083143),(1743,1148557009711120574),(1744,631425591254555267487008948396),(1745,122060220457095),(1746,16980582646),(1747,118209782030471),(1748,7785431311700773118084),(1749,1035950523265114246),(1750,74357424376962982666748038),(1751,508963389319012425),(1752,1049447026616762533),(1753,10738630791),(1755,9335178527112722612397),(1756,172882219891445379294602827415091591757868),(1757,55312156700034667538595903),(1758,436896997979717663),(1759,1085497268072390820),(1760,1139547611433148645),(1762,1144035815749066784),(1763,9445881522748665946326),(1764,9445881521099197178046),(1765,17114833053),(1769,33853944744784538091667493),(1770,1144046262788145329),(1771,14765711556),(1772,1139533865859792992),(1773,756674562896945192),(1774,125908847050953),(1775,69520245214845237038596230),(1776,77380144848956865694474416),(1777,69824827285535),(1778,9445818456959444656288),(1779,122060220211335),(1780,140754468610253),(1781,14765670533),(1782,887312492832915590),(1783,8117513251720191443078),(1784,4685864852974481956886),(1785,936859236700815493),(1786,140752589668560),(1787,91816133935174),(1789,572019281592836113),(1790,9445818456959444811977),(1791,120959769223301),(1792,9335137994716412084412),(1794,9445818463007429755049),(1795,9076883578784056991945),(1796,9408884439714182586569),(1797,1031427680908943508),(1798,9445881521099398504670),(1800,109963310866579),(1801,1139548159779504309),(1802,77078245444448234050519202),(1803,119857573224594),(1804,1153024870042566801),(1805,139103322169477),(1806,9445881514501254799550),(1807,9445881516150522241214),(1808,9335092958717185171618),(1809,122060220784775),(1810,463926291520200745),(1811,9482747982151360766126),(1813,900812841723428892),(1814,110512261218452),(1815,77078097838972647616594086),(1816,140200014823574),(1818,1031445275040972933),(1819,125908175888532),(1820,1139548160517439645),(1821,70126110063690255224832054),(1822,139103322128580),(1823,8560329692229227577479),(1824,16577495188),(1825,1108003719927685270),(1826,628947897160025246942979834006),(1827,752157768928649289),(1828,14094540948),(1829,72846488539946319787458735),(1830,8117513237424191357060),(1831,1148544913002610895),(1832,16712007905),(1833,77380661380308926490812592),(1834,140754200355045),(1835,123708817047700),(1836,135254830145734),(1837,1108007568553951367),(1838,1080994217999245484),(1839,1040432131183288470),(1840,125908846977172),(1841,1108007568822427783),(1842,1108003719927357575),(1843,13221675141),(1844,6308945987),(1845,1153045214429700177),(1847,42540468498611523239314187048550318286),(1848,633901773564567417045451612256),(1849,1040455223679312073),(1850,1157564205609951380),(1851,139102650998985),(1852,16980304029),(1853,88517196365916),(1854,436891499951816733),(1855,125908846977205),(1856,1144037465621381325),(1857,16712122609),(1858,906210194089666827543739220009),(1859,1153061706366836926),(1860,1040435979809603750),(1861,5192893615155299808382027507990697),(1862,16711999657),(1863,121502545084448),(1864,21103786607844569294944976898525265951),(1865,127008023060627),(1866,9445818463007429746864),(1867,81917643251765),(1868,5192923329041194570882719658877090),(1869,9408911461862038323398),(1870,1008876141962584151),(1871,2576128490155799620174094440783916),(1872,71335183677961894102401192),(1873,1008906380612730967),(1874,76473745681695617137934504),(1875,995348850271715360),(1876,138553096519884),(1877,1040457421293019305),(1878,4685936917166730846270),(1879,1153060604170485917),(1880,5192928284427059070930350127726753),(1881,423386197889835030),(1882,981897982156111924),(1883,16577495187),(1884,436900845800644625),(1886,77380661434357062438674485),(1888,69826371084375),(1889,1108003719927611575),(1890,508960090515283985),(1891,1139534415414280396),(1892,127005875388591),(1894,968374535937245319),(1897,116010624778388),(1898,42540427928837835252988803566816460887),(1899,1035947774888738918),(1900,77380587624862228298662008),(1901,5192928284428276727184248746246313),(1902,125908511432852),(1903,53332622811168),(1904,1044945627757215877),(1905,4685896367176086364180),(1906,262470492332655769768214151186),(1907,633902377916621053003873984550),(1908,633902376145341804362129260566),(1909,140752589406384),(1910,252559716987521837668862312452),(1911,9076798001593970114583),(1912,110513066680480),(1914,1148557004543115424),(1915,10738630679),(1916,1044949476249747601),(1918,8560081978854747472005),(1919,262471399174585426130516852764),(1920,1107989974488637606),(1921,1144037465621504206),(1922,5152358511344605742170644275675286),(1923,14764515349),(1924,140750240481425),(1925,633895426261112414846177263776),(1927,633901773896658352167013810336),(1928,16980582615),(1930,125908712800453),(1931,8412679160296561352741),(1932,792726454291169425),(1933,792726454156722215),(1934,1135017066924613713),(1935,508967237542551600),(1936,9445881522748598812897),(1937,1008926177124515936),(1938,1416249784221415149939042254214300699915001886),(1940,454892702778335252),(1942,1153060608667254963),(1943,8744747577974843482260),(1944,1139514621453213858),(1945,118211661512887),(1946,633902076238793720267974295758),(1948,5132043908952518619989994672414882),(1949,8560329705974398263431),(1951,981897982156013608),(1952,14765596805),(1953,990906280721301637),(1954,454892702644117512),(1955,2150190453584401461496005454520324),(1956,1148557008301269154),(1957,1148557004543098910),(1958,963883583378350217),(1959,3800484172986658979881),(1960,118210252169382),(1961,81917307691044),(1962,4685936917165052977193),(1963,12617949344),(1964,1108003718115508390),(1965,463904850171043881),(1966,1148557004542033948),(1967,10738622600),(1969,76775239046128054444212326),(1970,633902378470275643323539177662),(1971,981897982155915292),(1972,815237304393580572),(1973,328789163828871185),(1974,105015642783906),(1975,4058747620857078947877),(1976,463901001746030614),(1977,4442283510990026350577335271522436),(1978,140754200338633),(1979,508963388110798895),(1980,74357424264358147099312296),(1981,1112514465776443560),(1982,1035941177416278183),(1983,3726571094802407170065),(1984,486445391383273513),(1985,4685981954812607651913),(1987,6862977018274482765959),(1988,4685981958111746515017),(1989,9298167940976811278485),(1990,10738704534),(1991,279807395833728110513388732462),(1992,87970997739655),(1993,77380587588827383965794416),(1994,105011884073051),(1996,572024229798355023),(1997,1643872141999194156),(1998,17613609726801645310645872814238875652),(1999,572024230469156911),(2000,69822882498114115143999575),(2001,62129789599789),(2002,279807698028303043420154871874),(2003,17614340000011127101951973209923690502),(2004,262474118076930293647676858374),(2005,127008492937366),(2006,1085491217536663709),(2007,67627347927078),(2008,572019281996005414),(2009,8449500599101850173470),(2011,140752589652175),(2012,76775681952659249403863214),(2013,77380144641767090962055328),(2014,628947897750361596845895303334),(2015,1116958684795887703),(2016,508960089105932293),(2017,1116958684795379741),(2018,572010485164269597),(2019,70126184003803232857030790),(2020,140754468741327),(2021,1080933737074188343),(2022,9335178533710396661980),(2023,9445881522748598788302),(2024,896268008732377110),(2025,666607518151852124),(2026,855787295105851537),(2027,138549807693961),(2029,139104932995241),(2031,1116958684124471319),(2032,591769494622570067370040721474),(2034,9150233644884560715857),(2035,117660966109317),(2036,981896882443313287),(2037,1044962118283944007),(2038,77077839584549018143350918),(2039,10939957300),(2040,1112516666678870180),(2041,2576145827664243249198766473297964),(2042,77682560532580239504883874),(2043,9445818456959310471328),(2044,77380144848956864352297136),(2045,8412539544313422446692),(2046,900820540922560584),(2047,1153018273308360861),(2048,127555161366691),(2049,140754200338601),(2050,77380587633869427754885324),(2051,9482766000939929952343),(2052,1116992771199787031),(2053,9445746397716005118153),(2054,9335169516062693638264),(2055,3910984495092619059228),(2056,3910993503941141241884),(2057,76473450488725301366169762),(2059,1139536611148849264),(2061,55313042229327396019560530),(2062,436889300593090577),(2064,1148557008569884834),(2065,633902378470293669817414828194),(2067,9445881522749001294014),(2068,172881721430969244987477809657993226240004),(2069,423386199232012319),(2070,2292174759330715724226834555011078),(2071,1080933737007210526),(2072,77380624540868374056149206),(2073,633899657538379061644565561512),(2074,2150098844208105591414070947512326),(2075,8228243265655498244148),(2076,1153058410315161801),(2077,1080995317645164711),(2078,9445746397716005101769),(2079,5192925804921273132636621099106478),(2080,65894242622850078675615876),(2081,851279296895164548),(2082,9445881522748665946274),(2083,77380587593332631719747760),(2084,9408979020804318355618),(2085,77380587593330981982404770),(2086,1040435980078080166),(2087,1044937379474096264),(2088,127005875339411),(2089,1040442027324833961),(2091,572019281996046430),(2092,1139543211976876194),(2093,981897982156275784),(2094,74357719601440902302277839),(2095,16980517089),(2096,77380587593330981109899426),(2097,8892407130847169839230),(2098,1139543209560907938),(2099,1040432130780577942),(2100,887264655956156457),(2101,5132071149981424160061995609325730),(2102,42540468506036443022722673150068973641),(2103,6752265023685152243752),(2106,454896551404675113),(2107,77380587633869427754893521),(2108,8264961052936457412631),(2109,707147614802550920),(2110,9445872513896586518693),(2112,14765670547),(2113,9372067478668856328246),(2116,1139547607137239094),(2118,756674562225528872),(2119,1783520567308533806),(2120,124807321936022),(2121,8523301094991194112132),(2122,130306893562061),(2123,1139543209158131857),(2124,1080956828496298056),(2125,77380587588826833874542796),(2126,1153060608667255003),(2127,1139532215585407016),(2128,1148557008704340130),(2129,120959433744517),(2131,1139537714082725918),(2133,135252212474006),(2134,4685909895568966672416),(2136,626464157735029014700755763281),(2138,1157564208629399648),(2139,727939572700690847966047551493),(2140,97926717973401010002231300),(2141,127008962584740),(2142,1139536614974398628),(2143,62127776047141),(2144,71637415128336662732808358),(2145,9335183041156771029112),(2146,11601929382714265736136714428289439852273080516612),(2147,1139532215585308700),(2148,1044962122512277637),(2149,21103644608692307147599857193922764829),(2150,14905446626656480772125),(2151,9335137992517053161673),(2152,69822218338743175975985174),(2154,1148557009375125666),(2156,72846303851795110653861975),(2158,860235361274994719),(2159,123160269340877),(2160,1139532215585505332),(2161,60452932317558084689362976),(2162,69825095983126),(2163,571987392802971689),(2165,17614238568165740544017971682778382365),(2166,139648782286864),(2167,123155302629472),(2168,139103322210399),(2170,1416251145350720539751025711291582032141008900),(2171,9335065932172088328352),(2173,9445872473213246914720),(2178,2854842515467882838825542959119262838047244424),(2180,1153061709319626935),(2181,941305654743367712),(2182,633902378470248623925200863415),(2183,188188649182051792399852929030),(2185,16980336836),(2186,1080945833178857584),(2187,77380144857966263838302384),(2188,1182078346348020445500741730946190732085747743),(2190,132504641413286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207c2a28871085d 0x2732051c0a302ca 0x1944639901b09de 0xe1c2338bd282cb) (w 0x25c7a0906e870f 0x126c3f7889b033e 0x157c2c8439d8942 0x2b445be8895073a)) (q (w 0x1cdc568863309d6 0x28c3a588a909d6 0x18ac630439d8b02 0x1b140db870f09ce) (w 0x27a45ad83010d7e 0x3d5a203c89306a2 0x101c293858d0316 0x22841ce889306a2))) (q (q (w 0x28c275873715a2 0x1af450c439d8b02 0x65c203c8751c72 0x10be1ab85450206) (w 0x28c3a5839d1026 0x125c671439d8b02 0x3c43188f2488cf 0x245c8658bd901de)) (q (w 0x20c43de87d50f7e 0x313c2aa8edf0b22 0x2ff408a86308b63 0x18ce0788ca88c63) (w 0xc23c2c91711e2 0x1f24296403194e2 0x16043a580a28a5b 0x14fc2d887848f0f)))) (q (q (q (w 0x23146b18a868b63 0x245c0b485b08f0b 0x1efc3ea87b10f0a 0x252465e88310f7a) (w 0x16c6294853f12ba 0x6fc478863305ed 0x27dc6d988548c67 0x5123cdc8911196)) (q (w 0x18cc0b488591492 0x25c0cf87b10f36 0x247c40687bf1e82 0x1e6e293853f12d2) (w 0x244c6f78b7b01a9 0x1b0c3628c310626 0xd2418089dd186a 0x67c1a888d116b6))) (q (q (w 0x21ac3fc88b71932 0x3032189c61713d6 0x22c21a4c4e30b0e 0x218c41b8d551ac2) (w 0x3d0442d834901f2 0x1e7e1a88f568b0f 0x1b144db45878b0e 0x67c1c987f116b6)) (q (w 0xc4e36e83130b0e 0xcec0b490b111d1 0x1efc3d883130c66 0x149c29f879b1972) (w 0x1f2a319c7370912 0x69407c88d71ac2 0x3d040cf85870692 0x21dc4a789110ffe))))) (q (q (q (q (w 0x29b424784a10c66 0x160405187370b62 0x14a42938edf073a 0x161e3c385910b1a) (w 0x161c0c687871099 0x59c0b182f68b63 0x297c88788f08c67 0x144c3bc479b837e)) (q (w 0x1abc16d89990242 0x57479488590d52 0x894026879b02c2 0x125c24d868914fa) (w 0x327c31985891252 0x6340ac853f037e 0x27dc36f803082bb 0x58629f8969038a))) (q (q (w 0x236436180811a79 0x2d6c4ee813d0fe6 0x44441b83511ac6 0xc36f83d318a2) (w 0x62c29f8031180a 0x1624293818d0322 0x20da018cf891972 0x58401881c58212)) (q (w 0x63436e84010c2e 0xc62c080a30e6e 0x7147f78349107d 0x5740c6818b0062) (w 0x149c1ce85870b62 0x232a018c7870b12 0x3d5c41b41618f3e 0x1cdc0b083130e0a)))) (q (q (q (w 0x57401884890936 0x1e1c1ce85810146 0x161c0c681910316 0x161c0c688450b62) (w 0x57639b8d1c8063 0x20409e416189d6 0x28c0b080308627 0x3c1c47640318b02)) (q (w 0x164429390b1086a 0x40b2289c8250b1a 0x206c06c80f300f2 0x2dcc1a484f50096) (w 0x2044412843501da 0xfa422d4435837e 0x128440d87e9012e 0x431c2c48f830912))) (q (q (w 0x24244a384350a4e 0x208c1c385130316 0x14fc0d2881702ca 0x10d64088737105e) (w 0x3da46f189d51ead 0x10d42c1881513b6 0x1cdc2178829105e 0x1e1c1ce85810146)) (q (w 0x10bc410439d8062 0x1cdc217882e886b 0x10d41ce85550a27 0x1e1c2c080a30062) (w 0x39a436f82188063 0x8644cc8c748433 0x86636f8e690ece 0xe7624b852b0b11)))))) (q (q (q (q (q (w 0xca22c3ccb912d1 0xca67d88a37051a 0xc454e80cf0fdd 0x22a4275873715a2) (w 0x33e2c080a30e96 0x43343af89672069 0x79c02886af0996 0x16c659189791316)) (q (w 0x25fc38d82950cc1 0x18c442646618d4e 0x100c14381bd0d13 0x16c433084f307b6) (w 0x257465e853f022e 0x85a201ccbd0f0a 0x13843ee84c7010e 0x24641e28f41196a))) (q (q (w 0x1ef43c487d90806 0x257485687970f7e 0x14a4293853f197a 0x85e2c884890b1a) (w 0x444c3e88fe90835 0x3d0465a80971116 0x100e48f880d078a 0x2ed4461826d02d5)) (q (w 0x40a43cc82b50142 0x1a9c3778115030a 0x2bf419489cd03ce 0x19443788fb1146e) (w 0x123c3dd87a90f7a 0x2862c685290b22 0x1fc618832106e1 0x25fc5738361072e)))) (q (q (q (w 0x14c3db407f8d4e 0x1fa08ac4f309ea 0x67c0d288d1070e 0x21ac3fc88b71226) (w 0x1fe2c884a114da 0xd4408483131bdd 0x37743fc807f033e 0x1a1c08284f90222)) (q (w 0x45435384c70e36 0x1e5c3d487b50142 0x1cdc2c384030f76 0x85c53684a1091e) (w 0x164429385290912 0xef203fc53f0b1a 0x126c54c840500f2 0x199412186368143))) (q (q (w 0x1f6405083d91d0a 0x18743c987970f5e 0x1fa082c49b1a06 0x1cdc4b4407f82c2) (w 0x41629f810482d7 0x128410bc7370805 0x12242938cbd14da 0x3f2c3fb8cb28487)) (q (w 0x66c081817d0152 0x201c4aa83571052 0x126c24e89791052 0x44461b83610a4e) (w 0x42b477f84c909ea 0x16442c682431972 0xc4067878700fe 0x9b673485810146))))) (q (q (q (q (w 0xc4e08181971819 0x44441488871232 0x6943fb88d08643 0x5f4054810d116e) (w 0x244c1ab8103032e 0x208a201c81b0ff2 0x13a42d8c5e90206 0x2bf420183c50832)) (q (w 0x44413683210942 0x13cc27a836107a6 0x3bfc26486ed186e 0x12241218cb9215a) (w 0x39a42c685910a4e 0xc4067878700fe 0x28c0b085810146 0x58476f407f8b02))) (q (q (w 0x58608184e8819f 0x160405180cf00fd 0x20d2067c55f00ff 0x132461b84f502fe) (w 0x1cdc45784eb15a2 0x25fa121c5810146 0x9b61ab88af1866 0xc8627a81110279)) (q (w 0x3084157806d04da 0x14b422484450d22 0x33c40981030486 0x22a47c1846b0936) (w 0x1cdc3a588af15a2 0x160405184eb114a 0x33e29f807f0316 0x201a0adc74b02b5)))) (q (q (q (w 0xe5c80e813d0192 0xd841da83cf1326 0x221c263897f09ce 0x191c32280b08487) (w 0x2b4c38780330fba 0x168c36c887d027a 0x25e427a89550222 0x231408b8cb30486)) (q (w 0xd5c081810d02fa 0x32f40ad88290a8a 0x161c3a5853f0316 0xbcc4fb40338e6e) (w 0xf542798c050d5e 0x14a40b38163020a 0x126c2c48527073a 0x1e45fe87da8163))) (q (q (w 0xed42248c211d0a 0x132427784e7020a 0x30141ec83d5098e 0x45e24d85890a4e) (w 0x64c35883ab0efd 0x2392121c11d05ae 0x31c054824320ce 0x4444ad882f1122)) (q (w 0x18ac58b8224818f 0x20341f2807b172e 0x8645464243973a 0x87403c82f50c62) (w 0x1a4461087e10fb6 0x41431584451d0a 0x1aa4375850f0e1e 0x45c27a8243018e))))))) (q (q (q (q (q (q (w 0xf6c1ec895b0b46 0x5f460288cb07aa 0x20bc1ab8103021a 0x14fc0c585a70162) (w 0x2c624d85890a4e 0x89414382b51d3d 0x1d9c03c8c21005e 0x109c31084cb12fe)) (q (w 0x36e2063c7bd0f1a 0xa41128305056a 0x86403c8c21005e 0x11ac06384f5084e) (w 0x4160b3828a8053 0x1b408281c50279 0x48400183bd1842 0x31c27a81110052))) (q (q (w 0x1ebc3bb80a107b6 0x63429487930f76 0x161c29f818b073a 0x11ac24d85890e6e) (w 0xd9c3c081928007 0x1e427790f50ebe 0x1cc6108b61080a 0x1324265852d088a)) (q (w 0x88a014c49b0a7e 0x1d743c88079056a 0x1dfc56e819280e7 0x1b7c182836500e6) (w 0x1ac2039c17f0a7e 0xeac3d38371064e 0x5fc0c9877f0efa 0x170c2d186148143)))) (q (q (q (w 0xed431581b70b82 0x1ec5cb8691044a 0x174a063c401056e 0x18c424a410580e6) (w 0x276c09e411786ce 0x1dfc3c8894705ee 0x41408b8193151a 0x87410d806d00f2)) (q (w 0x1a446108659056a 0x14b422484450d16 0x13cc1ed853f0316 0x11ac01484f50222) (w 0x1cdc2c3849b0b12 0xa5403980a0820b 0x4143768c371d82 0x13cc27a83db018e))) (q (q (w 0x11ac31080030052 0xcc24d85890162 0xc42d386dd0b0e 0x1d2c39b80cf00fe) (w 0x1cdc68e85810146 0xe2c080a309d6 0xd22014c74b1151 0x1ce2a280338206)) (q (w 0x2464443815b1052 0x32f42aa818b0e96 0xc03f85810146 0x12cc2538f3e8143) (w 0x157c03988128163 0x215c44d873715a2 0x62c2c080a309d6 0x33e39b885280e7))))) (q (q (q (q (w 0x1bc457e818911a1 0x45e0c6883e820b 0x3b441b90cd05e5 0x13945bf87bd052a) (w 0x1324593897f0e36 0x14fc35786a7098e 0x10920adc3c5073a 0x1944378897b1d82)) (q (w 0x296c2f488468313 0x6347a08ddd1cfe 0xa7c3f54193878a 0x64c29385890912) (w 0x56c27983d30312 0xe740678117078a 0x1cc050853f0b0e 0x28c39b80310006))) (q (q (w 0x1fc0c681910b02 0x160405184eb02ba 0xf142a28160819f 0x419a08bc91f105e) (w 0x21ac55880a91ffa 0x20fa0adc10302fa 0x23440ad87f91bf6 0x43448988b7034a)) (q (w 0x206c082854506ae 0x1fa40888a58820b 0x13a4263810309ea 0x2bf20adc3c51bba) (w 0xf4c4118a6b0d4e 0x129c210841b0bd2 0x151467590c7012e 0x296a0adc3c502b6)))) (q (q (q (w 0x377473f84e90b62 0x1a3c29386511e82 0x56c25082b70b12 0x2840c58105078a) (w 0x33c08b807f00e6 0xc2c080a30e6e 0x33c08b85550062 0xc42c080a30e6e)) (q (w 0x304c27c40038006 0xc64bc83d90d56 0x1ce2a685290b19 0x236203fc4c71c69) (w 0x26ea050c8bf1ac6 0x1aac2648b430c3a 0x33e591897903de 0x4163a5800512b5))) (q (q (w 0x56e350866b1329 0xb3c3a585f11722 0x57408288be82bb 0x12242458527019e) (w 0xc2c8858d1dbe 0x3b40a040cf8d02 0x62c1d0833b14a2 0x20dc00182cf0e96)) (q (w 0xd847598111023a 0x14fc067818b073e 0xb3c3a58581021e 0x149c0ad40cf8006) (w 0x1d2c2c8858d0912 0x4140c5839e820b 0x17c4581900106c2 0x33c6aa835d108e)))))) (q (q (q (q (q (w 0x33e00182cf0e96 0x288a002c74b0009 0x2934002882f0176 0x16001874b059e) (w 0x2ee3a581dd0845 0x2e4441787d30209 0x2ec00285f11b8e 0x1d2c1678a4d09d6)) (q (w 0xa9435040bb8006 0x265441f8609223a 0x21aa0adc2cf0e96 0xbc20aec1b1223a) (w 0x6dc0c589e5157a 0x182488e824121f6 0x20fc40782d70136 0x2ec6aa815d106e))) (q (q (w 0x1d2c1678a4d019e 0x33e0018581021e 0x626001906d12e1 0x221c4b885272141) (w 0x23720c9ca6d0b1a 0x6963d9818b1dea 0x62653681930311 0x115452881c11ec9)) (q (w 0x26d45f6833b085a 0x1bcc5f5897d1346 0x223c19b419389d6 0x20bc4ad88530a52) (w 0x1b7c0c9894f0b0e 0x6942c685271dbe 0xc2c080cf085e 0xb3411b41c185ae)))) (q (q (q (w 0x21ac250809b0fda 0x640d781b1110e 0x1eda0e2c01d0026 0x161c41784630a52) (w 0x429c0c985c5066e 0x3b7c16b8c750382 0x6240e2858d0a4e 0x33c21781a50b22)) (q (w 0x1fc20e0c0030b02 0x231477a84a1033e 0x6240e281c11196 0x33c21781a50b22) (w 0x7060018581021e 0x7760b3816314a1 0x86e536849b0b12 0x16442c685291871))) (q (q (w 0xbfc10c87d3043b 0x144c4a788cb05ae 0x70439b8cbd02d6 0x160408780cf0a7e) (w 0xbfc42241c18006 0xb5c29f821d0432 0x51408887b88433 0x20fc422809905fe)) (q (w 0x86c10c818b0392 0x32e436f82d718ea 0x35544078303150e 0xc067842f0382) (w 0xc2c0810f106e 0x284a0e0c1c11aaa 0x2e44082421981e2 0x29340d280050be2))))) (q (q (q (q (w 0x416001874b059e 0x87641c90d9108d 0x90e46b90d91285 0x90c10c86310439) (w 0x854657878b0062 0x1fa210eccb90a7e 0x8744088817212e 0x1d2c1678a4d093a)) (q (w 0x3c485c421d8b22 0x90e0e182f705e2 0x9b648886091c75 0x27ec3d890cd0485) (w 0x90e62787bf0f7a 0x205c143c1f92239 0xd9c13682431c56 0x5744ca815b050a))) (q (q (w 0x3b7c2448527043a 0x14fc85685910b1a 0x1d2c1678a4d0d02 0x634079415b9972) (w 0x364015805313ae 0x290417982f109e6 0xcec1b08ab512fe 0x56c0c583a1073e)) (q (w 0x7042c0810f020a 0x41600182cf0e96 0x149c45b82871329 0x72441b858d1d72) (w 0x22c442d90970fe2 0x1d2c1678a4d020a 0x7040018581021e 0x6245368cbc820b)))) (q (q (q (w 0x237c886897082b7 0x1fcc0cf8ef48313 0x4434876421d91ca 0x624250821d15f6) (w 0x292411641898b02 0x128404d8f41101a 0x62439b8cbd123e 0x1634293815b038a)) (q (w 0x69400184eb0b22 0x2bea0c4c42f0006 0x221c46f8807033e 0x1c8210eca6d093a) (w 0x2554121865d06de 0x24644268fa106ce 0x3b7c65c894911be 0xe7c1538bd2845b))) (q (q (w 0x2540cf80d30742 0x5944004243859a 0x1fcc3fc87ff1f42 0x8b4414426d953a) (w 0x714121826d045b 0x42b42c88489043a 0x11b414d41c58a7e 0x20e210ec88711be)) (q (w 0xa2e0c5858515f6 0x217c43d8d051cbd 0x188414581b30362 0x72214dc18b0eb2) (w 0xa2e0c5828b1c32 0x414c0b2818d108d 0x21dc42f881110d6 0xa6c145824f04b6)))))))) (q (q (q (q (q (q (q (w 0x10bc00181c5043a 0x7160e081050312 0x32ba10ec1072229 0x252441482190d12) (w 0xa6e65c853f14da 0x1f92116c53f0459 0x3d047af814500be 0x3d047fd42a591a2)) (q (w 0x1a0c2d543279222 0x1aac17f871b0776 0x1ebc08a86af0d4e 0x164465c8c4f0f26) (w 0x3e8441141159dbe 0x59408a881b0693 0x67c06982a5064e 0x8b413682cd012a))) (q (q (w 0x163424485270536 0x45629f90ad0b22 0xbcc02986af09e5 0x59c0b18c51218a) (w 0x32e446b88170432 0x14c090421988d6 0xb6c4cc877709e6 0x14a417987bb0d5e)) (q (w 0xe740c6816702c6 0x3c640e440538a7e 0x3fd43878f6d04f6 0x1b641c38b4b19b6) (w 0x14c40888230402 0x188423585270432 0x48665c853f1f06 0x21147d08165108d)))) (q (q (q (w 0xd2210cc18d107e 0x86421a881b02ca 0x4540dd81210ede 0x6242178003038a) (w 0x438a08ac1c1020a 0x59405083251f42 0x1a3445e88b1102a 0x4142178189022a)) (q (w 0xc2c0810f0382 0x1e2c7cc87be8143 0x25e401886a70992 0xcc40741059972) (w 0xc82019c83f1066 0x14b408181950992 0x4564ae853f1052 0x48627489930285))) (q (q (w 0x1fe440d809520f5 0x6267e080f282cb 0x2ee6aa80bb02b5 0x18e40adc74b1c09) (w 0x164424481c18bfa 0xc536884d038b 0x213205dc0a10176 0x43c41b818d0436)) (q (w 0x2ec0c680030b02 0x32f475740bb819e 0x162210cd0171052 0x199410c849b1f4a) (w 0xf540fa878f0fc2 0x15414684c907b2 0x13d44cc84f90612 0x8546aa811d18d6))))) (q (q (q (q (w 0x214a02ac5a70a7e 0x29444f282690f42 0x3d742c3884d0312 0x2ec06780550dbe) (w 0xb5c63a80030142 0x160c70588368313 0x33c02a818913b6 0x15600180a10176)) (q (w 0x71405dc74b0515 0x2840018681202e 0x25c2067c15900aa 0x3aac5fa8ab300ee) (w 0x25542d185eb139e 0x2574213878f0062 0x122c29488df202e 0x16442c68edf14da))) (q (q (w 0x100429f821509d6 0x340c30e80528063 0xbcc35784f307aa 0x59c0b1839d0a7e) (w 0x14e24d85890a52 0x160403bc10f106d 0x6340dd80530006 0xc0ac80cf0062)) (q (w 0xc602a80a10b4e 0x1d2c1678a4d0175 0x1540e28681202e 0x3012029c0030142) (w 0x2ee1ec81050926 0x127440380950229 0x163476f8a6d0916 0x2ec4aa40cf8b22)))) (q (q (q (w 0x8642a28103139e 0xc10a88df1052 0xc402a80a10a7e 0x273c41140bb80a6) (w 0x205c44c882f0c42 0x4567b188e4820b 0x4f410180e50265 0x236404a85eb0afa)) (q (w 0x21ec7b640e58fe6 0x200416680a9072e 0x62c0c780e51d56 0x3947d9883881cb) (w 0x5ec08a8bbd0c9e 0xf646e5835702fa 0x4140818c0507a6 0x2ec24d85890a4e))) (q (q (w 0x33c0c580a109d6 0xc02a803100a6 0x85c12187f88063 0x131c6ee886b0686) (w 0x7046aa811d09ea 0x180c21040538912 0x426448c83c500ab 0x149c029883e8177)) (q (w 0xc405085910b1a 0x26c02a40538006 0x12240298055878a 0x14e00180a10b22) (w 0x20fa067c1dd106d 0x3962c4848900aa 0x14c0c6810f019e 0xc405080030b02)))))) (q (q (q (q (q (w 0x33e0e0800280a7 0x3bfc264902b107d 0x245406780bb091e 0x163476f848900aa) (w 0x2ee29f80030b22 0x355408b8dcb0349 0x206c2448054819f 0x41629385450b12)) (q (w 0x12cc88984a71ecd 0x206c3f483c500aa 0x33c0828032822b 0xc02980bb0316) (w 0x13d2029c0310142 0x4f40888ffd00fe 0x8dc0e68f6c80ff 0x3e43e681ff141e))) (q (q (w 0x67c166807f020e 0x7041a187f9012a 0x2344244805510d6 0x1634244852700aa) (w 0xc405080030b22 0x149c072407f80a6 0x2ee0c681910492 0x23443fc80a51ff9)) (q (w 0xd5c730816502fa 0xcc0c781150206 0x1fc0c580bb020a 0xc050803100a6) (w 0x6c478c87ec8063 0x740098019035e 0x3a3c6514033859e 0x56c34d848908ee)))) (q (q (q (w 0x18e42fe874b059e 0x1fe853800480a7 0x347441987370325 0x2862ab858109d6) (w 0xc42ab855500fe 0x17c483186a080ff 0x213400182cf000a 0x164c244849b197a)) (q (w 0x1fc29385330a82 0x1dc01885570aaa 0xc42ab80030b02 0x186c30e8438800b) (w 0x14029800280ff 0x39f47f0872a80a7 0x1cdc7ae90210936 0x169c29f8833109a))) (q (q (w 0x155c2a685530a96 0xc02984eb1a3a 0x20e2002c0050062 0x13ac68e8053809e) (w 0x1401885570a96 0x155c2a58052800b 0x13ac68e40538062 0x155c7a580028177)) (q (w 0x1601880050316 0x2ea067c0ef14a1 0x4412002c031000a 0x164c29380a10c06) (w 0x3af43f5884d0942 0x26c0c5819f0e6e 0x160441f88331e96 0x1401885570006))))) (q (q (q (q (w 0x28636083c0800b 0xc2c0800500ed 0x13ac68e80310aae 0x283a001c0530062) (w 0xc68e400586c2 0x2992001c4eb0062 0x35544ad40318c06 0x1072029c8d9108e)) (q (w 0x26c65a83c52126 0x134c8404077a192 0x113c22585ba8177 0x42ec0d7807681cb) (w 0x6c0508c7080ef 0x444c20e847307fe 0x2861e2809b00aa 0x11dc65185410981))) (q (q (w 0x1d2c0ad90970d36 0x1a0480b8639059e 0x6c1d985ba820b 0x11dc00f8f15002a) (w 0x56c34d87c31bd2 0x45631c82cf0e96 0x413208bc0150761 0x8a0add04f06e6)) (q (w 0x22da011c74b20be 0x22c445f88bd142a 0x14e486741659126 0x64e74e86208313) (w 0xc48780a304f2 0x8c00189351276 0x6ee7909030834b 0x7060d2802309d6)))) (q (q (q (w 0x25e41da84c71c79 0x165c244854b080a 0xf6429c81a10b36 0x85e7e48bd6838b) (w 0x1a2c82d862b2139 0x3edc2cd84891bd2 0x247c48c86510342 0x86610b8539038a)) (q (w 0x79c37782b50495 0x3ec457e84ad0652 0x90e8788620845b 0x37a4261886900a5) (w 0x3edc2cb859b0a96 0x14e43d85390342 0x8c0e08219042e 0x6960d2874d034a))) (q (q (w 0x14e470986bd136d 0x8660848bee8383 0x296a124c0ed1e51 0x313445f424b820e) (w 0x250c29c821917de 0x3cfc3298f348433 0x6847db8b411f9e 0x28da136c5390e9a)) (q (w 0x13ac136428b86c2 0x694001889f0046 0x3394191879a84db 0x18b46b183a71176) (w 0x2f0c58c8ec10c5e 0x9e43288d4d18e6 0x2ee449d89370802 0x8c00181a50146))))))) (q (q (q (q (q (q (w 0xa6e001893304da 0x1a3c2b190571abd 0x2da152c6510e46 0x1914323868b0912) (w 0x40d419d870f0c56 0xabc15b82b10ffa 0x24dc4778651054a 0x9e4024881f0b4e)) (q (w 0x22ec07686bd010e 0x39846ee81611032 0x32d40018f411cfe 0x34a05bc3c52226) (w 0x67c253841b08fe 0xabc15b87fd012e 0x9e433b88bb054a 0x207c001893711de))) (q (q (w 0x2dc2a28dd90e0a 0x69414d85a7078a 0x8c49d80a304da 0x1d340dd40b78006) (w 0x2dc14dc4eb0377 0x39ac34742a58046 0x1062190c651095a 0x3e4a193c42100ba)) (q (w 0x31e2194c74d1f92 0x3dbc19043499f6e 0x194417b82f30d5a 0x614220816c86bb) (w 0x13d411686ef074e 0x3ec457e8a3709e6 0x152c0c585870de2 0x1a2c24485950b36)))) (q (q (q (w 0xc8415a86511d82 0x85c1a4835d0b06 0x1c2419d862b0c8a 0x1af41e2911305be) (w 0x39840768ddd098e 0xa943a683290a72 0x694011826d016e 0x228c3a68218816f)) (q (w 0xc05b89350046 0x19147db8ed68047 0xf14889874d0e12 0x14e40118ddd0d7a) (w 0x69400180b7126a 0x1d2c5a6811a8047 0x274a05bc003021e 0x3104162838f0c92))) (q (q (w 0x3b543798ef50a82 0x3e240f182791282 0x1b74306890f1776 0x24ec49988730046) (w 0x283c877411b8006 0x235451b812106c2 0x3b544218bf30aca 0x43c45d88730dba)) (q (w 0x5b600180b71276 0x51c46a8bf31379 0x28da0c2c8730242 0x2fcc2b288d5000a) (w 0x9e40c290ef1086 0x24ec08788bb02da 0x26c7a08003016e 0x78c7588eda800b))))) (q (q (q (q (w 0xb5c184830b06c2 0x5b6439910911aa 0xa340f981c30ee1 0x3b0451b836707c2) (w 0x15945f98c731632 0x5b20c2c59f0ca2 0x250477a910920f2 0x21cc49b8215030a)) (q (w 0x210c230893b1266 0x37642a0810f1176 0x614421416d8006 0x3764230816d04f2) (w 0x2dc49d811b000a 0x24dc499810f1176 0x14fc01182150006 0x1a2a08dd05f000b))) (q (q (w 0xa6c002416d8932 0xbe442d40058236 0x129425880148237 0x380474c8ca2830b) (w 0x405c31c85fd0a72 0x3a6464741a58d02 0x17f40d289411ce2 0x1a0480b90b50c72)) (q (w 0x7cc4ef8c1683e7 0x3f3a10cc00304f2 0x3cc41cf422d9f92 0x8b40d0889121ee) (w 0x9e40f982190a72 0x40844a042198006 0x16e4384426d90e6 0x1bd45ef911310c2)))) (q (q (q (w 0x147c87b857f17a6 0x8b444881a11f6e 0x9e410c826d0a72 0x7ce00181f309d6) (w 0x1210cc6030141 0x173a136c02303e6 0x412152caf7060a 0x64c49d41058bfa)) (q (w 0x3a8c001890f020a 0x8c00184eb0432 0x692082c26d000a 0x194415241938e96) (w 0x86441f83d9150e 0x8c002819309d6 0x414136836d0606 0x7163a681c4834b))) (q (q (w 0x246441f856508b9 0x13ac10c81c511a2 0x69401180050326 0x24620d2c10504da) (w 0x2d0c41f41c5838a 0x28dc38e85650d4a 0x13ac10c81c50ca2 0x69401180050326)) (q (w 0x22ea082c26d020a 0xc0118105021e 0x8b44fb8cc0834b 0x7160c9800304f2) (w 0x8b644387351189 0x90c45b886b0e69 0x14e408281c5045a 0x1410c81a50326)))))) (q (q (q (q (q (w 0x14a002c4eb0046 0x6ec7a4874d0432 0x24d401184eb20be 0x8e002887b0006) (w 0x1d2c01182ed09d9 0xc0af80030146 0xc05182790e6e 0x3d9486e88d480a7)) (q (w 0x1b442998843221a 0x13ac4a082791daa 0x22ec05b80230dba 0x28e0018053021e) (w 0x13b2082c3731571 0x2dc08780a30e26 0x28e02980030046 0x2de275905f0375))) (q (q (w 0x78c63540a38146 0x36606c80f282bf 0x1afc3628d770e1d 0x64e1a88b5b0602) (w 0x22ec512871303e5 0x21cc05180231c42 0x85a029c0530006 0x8c0018a250e6e)) (q (w 0x4240c940038146 0x28c02980030a72 0x255c7c088c68007 0x23dc44940239296) (w 0x14e001889f1156 0x22aa051c6e91235 0x28544ab40238046 0x1ba4001894b1156)))) (q (q (q (w 0x18820c9c0030146 0x246c4ab896d200e 0x6963a3874b1372 0x8a0c9c0030326) (w 0x297a011c62b0006 0x69a0ddcf2908d2 0x69e001888921aa 0x25d44d191091a01)) (q (w 0x3efc0d3896d0c42 0x255c46388e10046 0x28c0c986e9127a 0x23da011c003034a) (w 0x184430987430b42 0x285449940a38046 0x168402980a3126a 0x8c30986110e86))) (q (q (w 0x226c5b2891e80a7 0x14c4898911122a 0x184c30885a10d02 0x1d0c4ff81650046) (w 0x14e01186130c22 0x22c4844871311ed 0x14c3a189ff11aa 0x8e01186130c22)) (q (w 0x1e72029c5550c41 0x2dc01140a38ec6 0x2de00188fa8047 0x33ec0018023127a) (w 0x150461741658046 0x16420c9c3510ef6 0x5940c941a79f7e 0x1c1427141658046))))) (q (q (q (q (w 0x42437386b713ba 0xc0d28164838b 0x5940e0802282cb 0x231c56d80608047) (w 0x355442740618006 0x2dc030802282cb 0x3e0c319859080c3 0x6fc05bc5550936)) (q (w 0x252c0c98003118e 0x22ac217882b12da 0x64c46341a58006 0x1840d2897515b6) (w 0xc48d893d0046 0x64e00189b880c3 0xc6b1816511c1 0xc49e81930aaa))) (q (q (w 0x10bc05b882a8327 0x231c0df896d127a 0x64c4dc80031296 0x184001891b1156) (w 0x3a42030c0610e96 0x392463140b7945e 0xbec3628b7f0327 0x2cf20d2c1090602)) (q (w 0x26dc27486c51b62 0x4240d283590e0a 0x1b2c6d241c1838a 0xd6c011c02300c2) (w 0x417c14d802280c3 0xd9438f40238046 0x4b44e541f38dde 0x1764549825e842f)))) (q (q (q (w 0x1aec37c86fb19e2 0x1cfc3338bc11b92 0x2ca459a421986f2 0xadc77c8802845b) (w 0x310c1f6822d114a 0x25a44ae807f0912 0x2592116c8db124e 0x126c49b856f009e)) (q (w 0x2304096831c8487 0x22944a285ad037e 0x245411685f70bd2 0x186c4ae807f0486) (w 0x25a44a883790c3e 0xe62116c8db124e 0x1cfc5e0837f1626 0x25444408379045a))) (q (q (w 0x327a121c8db12d2 0x1794136c945037e 0x1b6c440822d0432 0x236c493896912a2) (w 0xa6e2b78a5c84f3 0xa964ae849b00fd 0x220411685f10431 0x236c49389690db6)) (q (w 0x8b613c88a512a2 0x8b611682431181 0x40ea121c0910dc5 0x367c88483150d2a) (w 0x25a4440816b06f2 0x9e6152891482d7 0x1b6c2e2812d02d5 0x249c116896511b6))))))))) (q (q (q (q (q (q (q (q (w 0x161c2a587d682d7 0x2f6a116c8db0e26 0x8b40b542a58cd2 0x350c1d6416b924e) (w 0xad62ad858e845b 0xcaa16fc1e51f39 0x92c27041498292 0x4b418f424b89d2)) (q (w 0x253447e891c85f3 0x1a41064305927e 0x2d8a106c5db0bb2 0x1f0c261431d8542) (w 0x41da190c42d0866 0x1bd419084bb1bba 0x5c2190c4d10a62 0x13445e885250662))) (q (q (w 0x1bd438685310dea 0x3ce2194c5310b2e 0xcae216843320b2 0xd260d981b50d8d) (w 0xd7632083550e21 0x1d34194c5690651 0xdfe2b58c4a86e3 0x2e221c3c00310dd)) (q (w 0x3e3c49289230bd2 0x1a4432c86570ca2 0x122419583670d1e 0x165c2cd854b1082) (w 0x24c447585310a16 0x24ac15b86f506fe 0x1d3457d889d1a46 0xdc443788690ff6)))) (q (q (q (w 0x13c45e9432b8342 0x27fc2cd88890642 0x1d3438683550342 0x3b62190c6f50a62) (w 0xc821b8c74d20be 0x13fa190c32b0006 0x15b4805432b87ce 0xe9e23e869e873b)) (q (w 0x3602195c56d0655 0x33b431343ab8ada 0x546998ed7075a 0x21ba1dec01b003e) (w 0x1b6c76143e1979a 0x14e41238d8a87cb 0xc843a68d611682 0x4b42bf44038342))) (q (q (w 0x130c0a78bd3176e 0x1d342cb82470b36 0x100c0d088990642 0xf82190c86920b2) (w 0xdc419083e18006 0xc8629c84031b06 0x1b5c27f86c10bc5 0x11cc00d83fc86e3)) (q (w 0x101615b868e8807 0x7c21d83ad119d 0x108e25b8d6f0036 0x108c3a48de90985) (w 0x6ac2cb82470ad2 0x6ae0d0874d0a72 0xeac1948b411d8d 0x6ae3a681a10356))))) (q (q (q (q (w 0x15ea1d5c6b3187d 0x108e28085050a36 0x123452e851519d9 0x19cc1f98e9a884b) (w 0x10be24180c2884f 0x976369856f04b9 0x10d63f88097116d 0x392221cc53709c1)) (q (w 0xec427f44418d8a 0x127c0634463875e 0x11b624b8c3c818f 0xe7c23fc2e71a3d) (w 0xd141cd448d9ef2 0x1d444ff419d833a 0x6c40da85de892f 0x126643786d707da))) (q (q (w 0x127e2ba85731d69 0x3a4c20c8e650459 0x22e2116c3ed0dae 0x136c7e944ad8006) (w 0xb3c80044b38a4e 0x221c32887e68993 0x74127815d20a6 0x100412d80190026)) (q (w 0x6d40d88b8682bb 0x132e267834884b7 0x291c3f244ed8de6 0x13be00c8013003a) (w 0x9540d885d51601 0x13ce7ad87c689e3 0xf642e7864f1dcd 0x144e31c8dbe8a1f)))) (q (q (q (w 0x96a28dcb3d10b5 0x36ac282425b87da 0x133c36d812d0fae 0x14c66af8d5a8a3f) (w 0x10ea2a6c6d309d9 0x18e42e0455389aa 0x34aa2afc1b5035e 0x182c51545638322)) (q (w 0x7427945838802 0x22441b680190026 0x1d1c44644f3946a 0x21bc08e8af48b0b) (w 0x160c3e6858513fa 0x7451a889109e6 0x13ce41980190026 0x1643780051119))) (q (q (w 0x13b444645838b8a 0x16162c184ed8da6 0x86c75c80330fb9 0x7444681ab10e6) (w 0x37d2019c0190026 0x140443983fd08e6 0x1004019854b0aba 0x319c514421b8032)) (q (w 0x86c435815d0fea 0x215c08882590042 0x22441b68f5b0612 0xb5c2e285830b0a) (w 0x57600c801d0026 0x26c3fa8395046d 0x3d6c18488570222 0x86e16b81b1035e)))))) (q (q (q (q (q (w 0x86c1b684ed0fa1 0x6400e801310d6 0x21cc0d5888c8437 0x84019855d0b07) (w 0xc2442b811104b2 0x13b4448836d1eb6 0x7400982d70436 0x1714002815d0032)) (q (w 0x4c27989031066 0x164a002c019003a 0x2cfa019c5890306 0x3694446415d8a6e) (w 0x6400987e50d9e 0xc4464183803a 0x13ce5e6886f0437 0x4c00e80190fca))) (q (q (w 0x240a0c1c1831206 0x140c1421b8436 0x1600c8013003a 0x146a0c1cbcf10b5) (w 0x160d781b3000a 0x146e3a0856f0b31 0x178c1f98553151d 0x6c400c8013003a)) (q (w 0x155c4194553836a 0x6cc36d82f88b0b 0x14c44842f98362 0x747448b710fce) (w 0x6c400c80130366 0x21ea0d9c2f910de 0x13bc437862121a2 0x222436790ab0222)))) (q (q (q (w 0x224441e855d09e6 0x743f281b306f2 0x6ce0d880190026 0x13c45808d6907f5) (w 0x17d403081b10032 0x223427580031112 0x1004340800510f6 0x40c0ee802080c3)) (q (w 0x149c3b684e310c6 0x6cc24d8a6d0b12 0x4c03087e3099e 0xae2030c019003a) (w 0x161443740a38146 0x154c58f84fe8573 0x152c12a86810dae 0x22340da81af217a))) (q (q (w 0x22442aa87e3099e 0x6400e801300c2 0x13be00287e685f3 0x64009801d05f2) (w 0xae62a682b885f3 0x3e3c278c36519c9 0x167c32886550d16 0x6cc24d88650fce)) (q (w 0x1f2c44885590a9e 0x18444682b905f2 0x13ce00c8013003a 0x1a2c1b2836b1f1d) (w 0x1340fa43658e3a 0x85408d878d14e6 0xf4c30b8d210812 0x154c2f185db087a))))) (q (q (q (q (w 0xd9432786590e32 0x21940da81b10dba 0x153c0d9849b1102 0x171417c87cb0ab2) (w 0x13cc36b83490dd6 0x22442aa87e3099e 0x18434084010572 0x223400c801d0026)) (q (w 0x1346d28888809b 0x15543f184f30dae 0x7444682b91122 0x13603080190026) (w 0x177c2ed8e270dd1 0x1443d85f30d96 0x18612a81b50362 0x13bc12d84811929))) (q (q (w 0xc3f1804d10d6 0x46e00c801d0026 0xcec66c8a5110c5 0x192436d870f0fca) (w 0x282c46684cb01da 0x46c21d85330dea 0x95412786811cee 0xc3f1804d10d6)) (q (w 0x6400e80131206 0x172c1f185c88237 0x21ec0d790ba8367 0x46c44641f5800a) (w 0x1a04026886b00c2 0x1863408060809b 0x21bc4488f890fcd 0x1b944fe86c90d96)))) (q (q (q (w 0x1d4c00c8013003a 0x1843e6804d10e6 0x1f2c00e80190026 0x18600c8013003a) (w 0x13ba08dc53b09d1 0x13443987531caa 0x7400c801300c2 0x93e1b68f5a80c3)) (q (w 0x165a12ac56d1cb1 0x86a12dc5690a5e 0x6400e801300c2 0x14dc297843a80c3) (w 0xae61b683088437 0x1342c142f985ae 0x7400980610fc6 0xdb43f2404d8032))) (q (q (w 0x186275812d148a 0x1b6c3f2836d1079 0x1341d883af0a0a 0x28741d0406180c2) (w 0x44428043498736 0x1f9438e86a90612 0x28dc2a583af0db6 0x1b5c3f3804d0ca2)) (q (w 0x233c3e7406180c2 0xeb421b84630af6 0x13403087130862 0x416c14f87ec80c3) (w 0x10dc244849b0942 0x10ac21883af075a 0x40c7b3429f809a 0x1644293818d09d2))))))) (q (q (q (q (q (q (w 0x20f42a583ad0b12 0x1f442b78f23053e 0x10dc215843100c2 0xebc27f829f809a) (w 0x1f44369804d0762 0xadc348406180c2 0xf8e3678da486cb 0x102679482d70fca)) (q (w 0x102460485ff19a1 0xecc27280ed0f9e 0x85417683b1075a 0x13421b842b0862) (w 0x240c00187ce8813 0x184679840908c7 0x13421b842b0862 0x10ac218843720b6))) (q (q (w 0xec47264409809a 0x26426244cb809a 0x3e2a277c419083a 0x13bc30589030006) (w 0x33cc1d783ad0d02 0x10c421b905b00c2 0x10243e3804d0856 0x38f43e744098996)) (q (w 0xeb427284090997 0x2dfa204c04d0762 0x13be02683b1075a 0x2cca204c40910c6) (w 0x38f479144f383c6 0x14c2d087d08a9b 0x33cc3e78e8d0fce 0x10dc215843100c2)))) (q (q (q (w 0x1f3c2a68409009a 0x10ac21883ad086e 0x132a2a6c04d0762 0x132e02683b1075a) (w 0x15542c4852709c1 0x33cc1d883ad0fa2 0x132c791849b00c2 0x13421b842b0862)) (q (w 0x179c737454f8812 0x8c379873119a2 0x1534265854f0f9e 0xeb41d9868109de) (w 0x10ac218806119e6 0x1024200804d086e 0x176410086168813 0x102423144cb8bc6))) (q (q (w 0x10c4215806119e6 0x396a030c04d086e 0x15a472d44098ada 0x13be0d089c08857) (w 0x1f8a2a6c10709c9 0x1f8a2a7c1250252 0x1f8a2a9c08b0102 0x13922acc085011e)) (q (w 0xc042c1ce491552 0x11546c886e08b0b 0x13a44ce86b70d7a 0x1bfc17d45b189c6) (w 0x4446c745cf8d7e 0x8cc4ad891f0286 0x7144a08e8d0c16 0x24c4001897506b6))))) (q (q (q (q (w 0x7122eac7050eda 0x2dfa2ecc9c70c16 0x16c435b854107a2 0x17640d285d50dca) (w 0x6967ed81d1039e 0x311402f8579090d 0x14cc00d86790286 0x1dcc209840d082e)) (q (w 0x7043878ded0882 0x9341ac827b155a 0x39d46d880450b6e 0x29dc2e78743038a) (w 0x27dc4bb835b034a 0xfcc15241a59196 0x9c413d850c8383 0x6944ba41c5849a))) (q (q (w 0x1142db81de834b 0xa9602290a2839f 0x32a1acc3c514b5 0x1a6a065c0d508f2) (w 0x9ec13881c520c6 0x1106160834484e3 0x76c2da82770e15 0x73c272810703be)) (q (w 0x1d1c35986b70dd2 0x47442941cf9b4a 0xbb40e789768a1b 0xd661ac8e36839f) (w 0x25d22bcc44d0989 0x9dc0f041cf839e 0x8c437283a116a6 0x39443a981a10c02)))) (q (q (q (w 0x2dac47245b185da 0x16d64f3891f1a3a 0x4b42dbcd071261 0x420c11581ad0222) (w 0x256c18189ff13da 0x133c2db45cf9d1a 0x2e022dbc91f0b06 0x784126825104ee)) (q (w 0x8c42db8107026a 0x3a344ad860b0c02 0x16de08888530b9e 0x19c48f84331a7d) (w 0x40c3e88d0702a2 0xe5419c81471ebe 0x413c16683910716 0x4444298941047e))) (q (q (w 0x341c65a891e8673 0x1f44109824d03c2 0x279c5d8833900ca 0x1b9c5f486b30d72) (w 0x256c08885b70dd2 0x250442985cf1d1a 0x25d44dc86e880cb 0xe044dc83988673)) (q (w 0x784126825104ee 0x41c19c86010462 0xbb42e780650286 0x73c42985b11282) (w 0x181c6ba406592ea 0x73c4ba80650463 0x1b9c5f485b480cb 0x194119809b13da)))))) (q (q (q (q (q (w 0x2504746895b10a6 0x1964ba81cf0b62 0x13920e7c1b713c9 0xce602282338082) (w 0x2794472438b899e 0x19603281a48723 0x69644182e704bd 0x1afc138822b0635)) (q (w 0x265438585410a66 0x25dc7b683772026 0xb3c448833b0732 0x3c5421c8c788457) (w 0x9c6267856d0ad2 0x27943e88cf911c9 0x133c0db89f7196a 0x10e676e804101da))) (q (q (w 0x37c212854112ed 0x239436d8cf90fa2 0x3b4267889113ca 0x16c62fe8114884b) (w 0xe1428a870d12ed 0x6b40a2857b0d7e 0xfd402e8b1d062a 0x1f5c3e08e6504e2)) (q (w 0x1f441c884cf0db6 0x10407c8c4513ee 0x2dd2138c1b701da 0x133c2728045188a) (w 0x102c48f439184e2 0x247c406849d00da 0xed40a0819f0286 0x133c2728045188a)))) (q (q (q (w 0xe444a0843904e2 0x145423d8f1484e3 0x1b5c2678d4f0a0a 0x11f424085008723) (w 0x16d60978c7e8873 0x522dbc3391889 0x16da2e7c5430a6a 0xfcc58245b7899e)) (q (w 0x33fc4ad45d58dae 0x34341da89cb0bb3 0x77c17689f71716 0x16dc4a784cf036e) (w 0x8ca1c5c38b04e2 0x32542ec4233899e 0x17622dbc94f0a2a 0x15f22f3c94f036e))) (q (q (w 0x11d4240841f0452 0x219c2f38c950bee 0xefc27185b719da 0x133c0db88910326) (w 0x1f420c9c045076a 0x1b5c28283f901f2 0x17640c98045099e 0xe2c1da894f036e)) (q (w 0x64e0228c4504e2 0x1394270842513ed 0x64c26781b70466 0x20bc3e985928453) (w 0x250429385450936 0x133c4bb88cf09c2 0x14dc7fb423392e2 0x1b6c2da822a84e3))))) (q (q (q (q (w 0x27dc17b89e511ca 0x10407681b70e96 0x133c4bb84e50716 0x64c114891f0466) (w 0x8a61b0899e8327 0x55a115c5a315e1 0x35120abc17d0a32 0xc4bb423389a6)) (q (w 0x1940c989310717 0x1d3c2fc86e880cb 0x10962b4864a8327 0x46a2a6c3c70a99) (w 0x1ce449f411b8206 0xd6c4bb45b58b42 0x88a2dac5b51282 0x2eec4a68193178a))) (q (q (w 0x1b94365895903d6 0x204456891d135e 0x3e43e78fd7010e 0x5140a08b4f00da) (w 0x64e2c0835b0342 0x64c08882f910a1 0x16d44d789fd125e 0x16de1ad89f50b02)) (q (w 0x51c2718039180d 0x66429d811b1b66 0x214417c88c88333 0x44420b858305fa) (w 0x16dc0c984e519d2 0x24bc47186b70d72 0x27f44ff8e510dca 0x16041ad85b5135e)))) (q (q (q (w 0x16d639e8caa8327 0x218a2dbc6431ff1 0x176601a80f9010e 0x179e21484330a91) (w 0x17d667683e70029 0xf2c72b4601a226 0x184e29b8eb48c1b 0x1856095812710c5)) (q (w 0x232230bcc73117d 0x408481345a18b42 0x18ce78888c88c3f 0x22e446285550de1) (w 0x27fc31989d91162 0x224c2d088cb0e8e 0x22fc464835b1176 0x22c21adc8b70ee6))) (q (q (w 0x22dc1ad89ef1aaa 0x232c31988b90aca 0x22fa1adc8370b42 0x3704462805316ae) (w 0x23241ad85a11196 0x231402988be8c6f 0x14c7ed88c48c8f 0x232c1ad8e8d117e)) (q (w 0x191a329c8c90b42 0x8c31b8e551d4a 0x168446587470ca6 0xd6e464835b0802) (w 0x411a2d0c55d106d 0x18cc45c44b98972 0x2ffc390435b86b6 0x12a425a8eb48c67)))))))) (q (q (q (q (q (w 0xd6c0c988ba8c6f 0x166c2b4863686b7 0x2d1430946378b2e 0x68431b852f0c6e) (w 0xe7475a46138eaa 0xc8445846378a72 0xf4c1f686168c8f 0x194e0cf80d48c2f)) (q (w 0x3ffa330c47f0731 0x2d62332c1971822 0xd6c46346798ea2 0x2ce42208b6c8d0f) (w 0x1b1c29186fc8883 0x2f4c8304335866a 0x18ec81b45238586 0x3fc42e18e5b1c86))) (q (q (w 0x3e430a81db10c6 0x133c272824b020e 0x140c28e86c68b87 0x1b1a06fc0df01c6) (w 0x139428b839101ce 0x1b5c26780df09c6 0x1b5c0e040df8b46 0x3c5431d8cb681c7)) (q (w 0xe467a086148383 0xbaa344c01101bd 0x1f04363867d04ae 0xfe428e849f0bc6) (w 0x1b5c2678e651cb6 0x3a4431468d885a 0x133c42d86890d1a 0x1854282468d8b46)))) (q (q (q (w 0x1a5636b886307f2 0x11642e0804101f2 0x3ad478a8e4909c2 0x1a362d184cf0d1a) (w 0x1a3472180e90c29 0x29b2074c6d7099e 0x3c54272468d8aba 0x37e26780f901be)) (q (w 0x216c79d90c910c6 0x3a42f280e30b46 0x37c69884368d4f 0x216c1e78f150c2a) (w 0x170a06fc6d7099e 0x37c2f28cb70c7a 0x3a42f280e30d4e 0x3a630988ba81bf))) (q (q (w 0x170e34085a71359 0x1f0a309c49f1349 0xf14353c8c90e96 0x398c1fe46fd9e2a) (w 0x100c28046ff9ace 0x16f4750869d08ea 0x170c72184390d6a 0x133c37e84330c2a)) (q (w 0xf141e583cf01be 0xf2c08a88c88797 0x151440a4115878a 0xc60e980308797) (w 0x12242c9818d0795 0x20dc29c88bb0a4e 0x100e36d8d9a8797 0x383221cc6d71cb1))))) (q (q (q (q (w 0x15742c745c38e7e 0x1bf60c785928d3b 0x2322382c9911309 0x11cc38243cb8796) (w 0x32b445f471988ee 0x106c30a89cb076a 0x133c3f88435011a 0x128452b408d8802)) (q (w 0x16841e5808d086b 0x1c8e51b88c4811b 0x22f445f859f1845 0x18cc7aa8893059e) (w 0x1054209883706da 0x138446588b1076a 0x22fc2a586d30db6 0xe444e585010a0a))) (q (q (w 0xe4626783cb119a 0xe4420f86090e45 0x374a1c8c8bf0136 0xed42d585af0d06) (w 0x3b7c232852709c2 0x20540c685910b1a 0x22f44598e79099e 0x3e6a209c8c9095a)) (q (w 0x105664886350cbe 0x10fc2c488cf1175 0xd6c46384ad088a 0x22ea222c3b51192) (w 0x12b41dd88cf0936 0xed4464835b118e 0x27ec3d782630d22 0x16ac01784450f26)))) (q (q (q (w 0x2dc32c86571f1e 0x1c840f988c11166 0xdb438f86ed0d4a 0x233c20988ba84c7) (w 0x1c7c37686a50e42 0xd6c46384ad06da 0x3d5444943bb9192 0x18ce30488bf08cb)) (q (w 0xeee2d383b50775 0x16ac2d7826b0829 0x7cc46088b30776 0x1c7c37686a50e42) (w 0x36221ddc26306da 0x11242c488bb0a72 0x11142d5862b0886 0x232413188c50776))) (q (w 0xdb438f86a50dd6 0xf2c396853c84c7 0x1c7c3758fcd16ee 0x232431c885b06da) (w 0x35721ddc8c90c8e 0x127c7064415994a 0x111630a89ca8887 0x11263a58bd32095)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979533911),(2,1335399),(3,1491011),(4,8560329696078257004680),(5,1108003719927685303),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(17,1139536063473451095),(20,1157564203730337832),(24,1031448572972048517),(25,436899746759041055),(30,71335072983970160288530573),(33,7342691439533838475398),(37,391858250309730311),(38,1335409),(39,140204712902839),(41,4685981958111478079561),(42,125908041670825),(48,80273342496881),(50,17047003262),(56,508946894765039623),(57,436899197472735261),(59,1044962122512539817),(62,7933032307332180639879),(63,16107003984),(70,20189388969361863648154512717434041158162952126493),(80,76473118415829319271653545),(81,32038674262801896899411984),(85,66498484090639526938181777),(88,8043721778971679006760),(91,2576145826152901525248643592126495),(93,1802387),(96,105014636109975),(99,614090803484090946724127121425),(101,7637744768020833730696),(103,270246217769000979),(108,126113435359428612),(109,9445818460256972906672),(111,1040457422433845300),(113,8892375605650516533455),(114,1044961022799651021),(116,1085485719776657460),(121,126112335646474244),(125,16979828883),(126,125906229469331),(128,139100503318685),(130,1126003273486491802),(134,16980025501),(135,15033868457),(138,72846340952474134397747252),(139,65894242622850079749456006),(141,15101100189),(144,8117391640234386587780),(164,36874525164759746403885085),(165,752170964343382110),(166,9224371956933029240979),(167,9445872500153832145056),(170,138003609215111),(171,465521675725580317569332691084),(173,8560329682331811233928),(174,1153045213423935648),(175,752152820656300054),(176,14765555869),(178,9150157083689620267063),(181,7181353014),(182,508967238280781841),(183,9298167939327006572692),(184,102265387180181),(186,66800826099900788803485832),(188,66498963579883003948712076),(193,1335348),(194,1085487370991116421),(196,1139543211977056457),(201,2040033),(204,123705931047060),(206,9445746380120731697309),(210,9076622338665963864214),(211,9150125545847375134752),(212,139103322169492),(213,16980386007),(214,1157525720689459336),(217,98531513046213137300832328),(221,2150185501824244315472405742198790),(224,8892371100950639263949),(226,77380624486820780614983845),(227,10773348923201055662084),(228,85771571437601),(231,90713400713236),(237,810742502202318980),(238,418865005472260125),(239,1026919682362613892),(240,1026919682631049348),(249,69825297080375),(250,15369576611),(251,88859811120687052333850660),(253,792729753027379335),(262,609138438975003871658447847592),(263,1035927981531660455),(264,1035923583082487942),(265,1035927981531652230),(267,1040449725517078711),(268,77078097884011944035672226),(269,123709890871459),(270,131951395651696),(275,16711999713),(276,105007051874326),(277,8560329707622524969126),(278,574474001627545014367587459234),(279,631419243840446821342454792354),(280,16712081577),(281,13154820243),(282,819750800968704151),(289,13490110597),(290,391843407506776071),(291,1153045214430617760),(292,671091873372586025),(293,8560320695475333660840),(295,4685936895723972141087),(297,995357646566178889),(298,1108009217821368518),(300,1286294),(301,1153045214363574432),(302,1148557008301646014),(303,102266259734690),(305,54406347810568278190227487),(310,125351506649129),(312,1153054010859167904),(313,1035950524204638342),(316,131954817982561),(323,1085478023397236905),(324,56628540219439),(325,860257355400274014),(327,30239925592079),(329,112713432014996),(333,1148553160010948758),(335,8228216211067687174257),(337,14429610120),(338,14765301893),(345,633898146676459607517467230240),(346,3579082725451138072607),(348,571987392601514006),(349,33853833920188962826453008),(367,2150098843603716459575852614696964),(373,837769598330101906),(375,120960373522613),(380,571987392802840598),(383,454892702778236933),(386,9298244455433312665672),(390,13490364585),(393,990902429813022870),(394,104465886920854),(398,140749233774752),(400,16980385975),(402,810701262730567709),(403,1044949476249731207),(404,1153060607929049303),(405,9076811512392852299977),(410,76776087812551869449257115),(411,423386198426705951),(412,14094213253),(417,1080973868241920017),(418,103915527094429),(420,1153024871183458464),(421,76473450461726243993059496),(423,91813382119477),(428,70126147051756743531069572),(429,16711581748),(430,1153060609002799277),(434,508966136889810961),(435,69825297080351),(440,8781690632659889864870),(446,1148522920622260386),(447,9445881521098324664503),(451,139102583545977),(453,139646433435735),(456,38219666094592860717508440993443594292),(462,9445746396616157946057),(465,609136020754357694537387278470),(466,436899746758762513),(467,77380144848943670346965168),(469,138003139313814),(470,887298196832829572),(471,896305396087570564),(472,950348591616016516),(473,124804368744580),(477,5192893614853068200311445480964127),(478,4564081967666118052877509807964262),(480,9335097462319832735945),(481,8301958181607116439685),(484,118210990080133),(485,121510062096436),(488,1026932878649892996),(495,103913848496181),(496,139100503171193),(497,16980582583),(498,118211594469559),(509,963883583378350214),(510,1035941177416278150),(511,1035945575865442438),(513,122060220809399),(514,508967236401438737),(515,626470203840285489743847989396),(516,9076811512392852299911),(519,140204712960173),(521,37886649013213800492989883502421245983),(522,463924641380319239),(529,76775866352537745550262422),(530,1108009218089869462),(531,9408884439714182652111),(533,9076811514592211124359),(535,122607224619151),(536,932334193106534532),(538,4169401061505434361873),(539,986377388634980484),(540,127008492937414),(541,119860593524899),(544,9445557213542279782545),(545,5192928283521619269478271419842612),(546,69823399128562964693549108),(548,9335137994714801094818),(555,108313439338637),(557,8154397739816322334856),(558,6752080350259691896919),(561,1116972980930379863),(562,445709193713097630554075357236),(563,508960089374457885),(564,262463237855265752723526688774),(565,572019280922140745),(566,508967237811183693),(567,136905708085417),(568,77380144848951916751347888),(575,1085468127524167842),(578,609136323133350497794323972231),(582,42540285934636425424614253041936515232),(586,65799361937179488204363274760380432425),(587,16712081591),(588,1044962120633180246),(591,9408843898519966613556),(598,1139528365549494324),(601,995411525253210206),(604,77380587593332631518183569),(612,132506721788067),(613,41211057936378048837614619307072340151),(614,118209782218888),(619,122060220588179),(630,17114521763),(631,140202833854684),(632,69826370822199),(633,752170964343382117),(635,97315973308454),(640,122060220711062),(643,1013428127551529110),(646,1143983580423577623),(647,77380661150554418940813350),(649,1139543212379906212),(653,1148541614467711136),(655,1035946125218472070),(656,140202162643145),(657,9445872508951535689890),(662,32039965719552235623956508),(664,463924642991120452),(670,9335065932723052249140),(671,67),(675,1148557009375518910),(678,14094508165),(679,963870935705747542),(681,963850594338021462),(684,963863238788849750),(687,1139543212245418147),(689,436900845800628241),(700,8855446083207178076304),(702,1071984270166769830),(705,1049454175321366676),(706,8597128604234179584148),(707,17046528094),(720,810717758425391156),(722,15436906723),(724,1148557008704086178),(728,1139543212245450921),(730,77077913376038260135559344),(731,77380144830927622167199917),(737,1148555360108077278),(739,609139345890729509867723448446),(742,1148550411231920335),(743,121509860581509),(745,572008833883758630),(746,1040455223410835663),(747,131404995559591),(748,905322491148312628),(750,125357748822163),(752,9408924972109419585698),(755,1135030266232430748),(758,1085495618804056136),(762,8043748802220925706402),(768,76472491109421828665802914),(770,16712081609),(774,125909182554260),(777,77076954046252389009375284),(778,968372886065676340),(779,532374972757764012418553126964),(780,1153025970829262897),(783,77380661434359820077097122),(784,4685981958111276752969),(785,3910984495092619116572),(786,2150086464202991550861829935874054),(787,8892371098750475092164),(788,1135017616814973060),(792,119989355976491107170377732),(793,40047719743971414745546404339443490868),(795,5192923324204827133074707288850484),(804,1080994217999302828),(805,1108007568822427798),(806,1135037413527748780),(809,936845489248239752),(810,508963389318815791),(816,77380144641767090760868002),(817,1144040756035117111),(818,1153061704151875741),(827,13154877621),(828,16712081639),(829,1080995317645164718),(830,1144046262788145326),(831,1144045712428351662),(835,12080578612),(836,8523427206779433664659),(838,4685981954811332132895),(842,69823399128551417539756084),(844,9150634525732254580777),(846,4685909894468984897567),(851,1085487920142778420),(879,51682885427219),(881,10067443845),(888,4685981958111276490793),(894,436899746758778897),(895,631423777459952433327421112520),(898,77380661366792630587482310),(906,1134990129024237622),(907,9445881521099398504638),(908,9445881505704490705103),(917,1153061708313116862),(918,633901773564598933446817456290),(924,17114800353),(925,17114800343),(930,1139534412930949280),(932,139104395993248),(941,70126220757660545743331415),(943,1787965337157812228),(944,140750106255527),(945,1751958533056086060),(946,1823994134176776196),(948,9224412492627606724791),(949,594266229114309588684034687017),(950,14765711541),(953,16711999689),(954,262474118076966323544475885574),(965,3252519),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,30528181174660752589791238),(978,140200014921878),(982,6752183940748373975134),(990,14942340130748496445506),(991,14610298737421724516418),(993,1153060609002791112),(994,110513066672275),(995,756685010740740136),(997,1026900988382969956),(998,900800198816596040),(999,138548264091780),(1003,14899929271),(1006,1080944183911415920),(1009,963850593599782998),(1010,819735405523927094),(1014,657604719426961424),(1019,1040435979809554582),(1026,74357498236005667501957255),(1036,1008886589873487968),(1053,9445881522745243041965),(1066,990891434696556676),(1068,454893802491289620),(1070,9408979020801566482594),(1078,9408979023553700995234),(1086,1130504121851306078),(1087,3911173669917072728105),(1090,463926290647785513),(1095,144296839433669864773165352837227412168722),(1100,140204712583328),(1107,22542538678277),(1114,8486470663287281696936),(1126,125908847091913),(1127,139103322169540),(1134,1144000075715584033),(1139,139103321890992),(1140,486444288650321940),(1142,486444289657053225),(1144,454900949786730537),(1146,2150098844208105591415719610859524),(1151,463901001544704022),(1152,8412530547011919970441),(1153,1116972980930379896),(1155,1117012568181407864),(1157,8892362091551219843205),(1180,21103644531929143198848045331077283846),(1187,69825297096763),(1193,274744319032999972),(1213,463924093772251215),(1214,140200551743650),(1215,69825297276990),(1216,140202833838288),(1217,12148162717),(1218,1148536116574019782),(1219,463918595274473480),(1220,463909248217432086),(1221,463922444504735766),(1223,1071984270166614182),(1225,887309742778802308),(1226,9445872508950931685538),(1227,572008833883758614),(1229,1153060606586691772),(1231,34088551882774),(1232,391847256133115935),(1233,1153061709319864540),(1234,1148539965200285846),(1235,115462211010693),(1236,115462211281029),(1237,140204713017564),(1240,1153060609405583580),(1241,60480052568134),(1242,140204712886460),(1243,14765670581),(1244,17248010360),(1246,10805313566),(1247,140204712886453),(1249,140204713124072),(1250,64987179143083960426365063),(1251,140754200109225),(1252,8707894651363880632489),(1253,1040449725517078678),(1256,123709152665801),(1258,10804772892),(1261,9999646748),(1262,135802303979668),(1264,1153054008375845024),(1265,9445818456959310438560),(1266,30240126828564),(1267,136905774579798),(1268,92368976379944),(1271,136902688039081),(1272,9445872508951536042172),(1273,1153060608666992819),(1276,131951395471412),(1277,262470492037476332793191841836),(1278,17181909207),(1279,17181909175),(1280,12617949331),(1281,896315842521899142),(1282,1153054008510218409),(1283,7933005284632488460420),(1284,1153060609606779061),(1285,14765711508),(1286,1148522370866495638),(1288,1107989974219931795),(1291,116011228913830),(1292,16980263069),(1293,1044947826982305928),(1294,105015844151461),(1295,112713432014995),(1296,1008927276904005728),(1299,117658549485654),(1304,116010759012502),(1305,9335052421375286984858),(1306,2089209),(1307,572019281996005438),(1308,1144019321397624999),(1309,725132872629583952),(1310,1144045712428294318),(1311,1116993323036344440),(1312,572008835561537558),(1313,12147990664),(1314,83021986971678),(1317,1085478022457639048),(1318,140754468339869),(1319,609139345669368572183893950536),(1320,32989040254996),(1321,9076816019291618558130),(1322,139650796011693),(1324,110511657238673),(1325,70126147096801536703266948),(1326,135254830145686),(1327,454896551270432809),(1328,675614714923229234),(1329,110511657296005),(1332,105007051849766),(1334,508960090515644448),(1335,2271904730338006202848682145497134),(1337,34088551882790),(1338,9445881522749001547998),(1339,140754199945384),(1340,76171182117838041390874820),(1341,9408979023553701060770),(1342,454892702644117542),(1343,508960089106333764),(1344,32989040255012),(1346,100617461989524),(1352,9445818433865673605277),(1354,9445818464106941382829),(1355,1148555905367113890),(1357,30240126844950),(1359,114905475416096),(1360,633901471333153050184327233708),(1363,7379346201162784440350),(1367,900799097895395409),(1368,8117414157133615865989),(1370,69825297104947),(1371,122602056810528),(1375,14094073949),(1376,1044961022799282309),(1377,1080933737073991735),(1378,77380661420846272550281435),(1379,5071211535724672334564730135298228),(1380,83016819294246),(1381,572010485164728400),(1382,125908846542981),(1387,88517196365904),(1388,4868332964281059952614886513688712),(1392,436900847075713053),(1393,436896997308817439),(1394,1080917242319282206),(1396,74357830281905344559308966),(1397,14765162565),(1398,14430011540),(1401,9445818464106941358256),(1403,495452589698629654),(1404,9445872513349582291125),(1406,572024230469492830),(1407,16712122593),(1411,1108009218089869510),(1413,118210789040275),(1414,135254360244374),(1415,1148555359034204343),(1416,125908847050957),(1417,103915996954786),(1418,16711950519),(1420,60480052568102),(1421,1026924081684324520),(1424,314470321470415540720478142508),(1425,463922444504735782),(1426,8560329707621518287023),(1430,495452588557656105),(1431,15100608645),(1432,572010485164728352),(1435,99517749002373),(1437,67627347927110),(1440,9445872500153832251552),(1442,9445818456958974943392),(1443,74357424264358147099336872),(1444,609136323133165828765366542398),(1447,10738647173),(1448,115458654150789),(1450,9932873797),(1451,16711999717),(1453,12617949362),(1454,139100368961693),(1455,508946894630821896),(1459,9445818436615861977248),(1464,140200014921894),(1466,15100723348),(1467,9445872513900143747260),(1469,9076843046387410083975),(1471,14094467253),(1473,77380661366797577248817318),(1474,108307264643080),(1477,14430011573),(1478,77380661420849018577494191),(1479,8892375602350102446216),(1481,1013430327111630998),(1485,1040432131183132807),(1487,463918595878494230),(1489,4058747614811375722537),(1490,125906229543045),(1491,9445881521099733713007),(1492,1108016912255041711),(1493,572019281995890736),(1494,8560329696077853819015),(1495,1148541614467727510),(1496,117659959222405),(1504,1148550411634221218),(1506,1135039057156775977),(1509,238715522013962260),(1510,14429905059),(1511,1482915),(1512,139103322128532),(1513,139100905914530),(1514,1135011022027219100),(1518,609136323133309965396133789758),(1519,9445872504553489531099),(1520,9408947495606255190178),(1521,138550679625751),(1523,963869838073323654),(1524,16712007895),(1525,1153061709319733421),(1526,77380587633869427754893516),(1528,574473093641759578005508784260),(1529,572004985123282975),(1531,9408663734191759048854),(1532,92368977051688),(1536,70125113953013925757911172),(1537,905311496569012357),(1541,633901773896658357116427010258),(1546,1153060609606910013),(1548,553998283530739753),(1549,7047444454062500708488),(1550,15101141125),(1552,508960089106317320),(1555,1080994217999442085),(1556,77380587620358628872519861),(1559,77380587534779238151790760),(1560,102266460979345),(1562,4685981958111746252841),(1563,69825498669118),(1565,1139540462862303411),(1570,1144032512986611838),(1571,1116994974048518160),(1575,572010485097168925),(1579,1080994217999442092),(1581,77078171589914098054824056),(1582,75319768064036),(1583,124809201172684),(1586,463924642386993193),(1587,572017632325591071),(1588,7674777890300112208007),(1589,423386197419933718),(1590,1148536116574019785),(1591,77380661434360918045065336),(1592,139102315454665),(1597,1148557009710989502),(1598,8117513257767505510534),(1600,623996742056093830621481533600),(1601,9482765963555997745204),(1604,9408965508355497582782),(1605,508963389318750249),(1607,140204713017532),(1608,33853944744784538091667500),(1610,127008492937417),(1611,4132561606655657517102),(1612,139100503318676),(1613,9408979023553701462238),(1614,9408979020803647135934),(1615,7181475876),(1616,247725470584791078),(1619,59380540940324),(1621,77380661380308928101482672),(1622,59380540940356),(1623,8032148671856153285989410246230045),(1624,1139548159443050557),(1625,141299458900022),(1626,15369576595),(1630,17248010352),(1631,9445881516150925017278),(1633,120960709066900),(1635,140204713033911),(1636,436892599463755784),(1637,108312969494662),(1638,1040449725517054102),(1639,76473450488747290592059524),(1640,626467786025566774630070681732),(1641,1026920232789540996),(1642,127008023060630),(1643,968378385771700374),(1644,12685058222),(1646,118203875909655),(1648,17614035657403322253988199937570127876),(1650,69826370846779),(1651,9445881522748665594029),(1652,15100706952),(1655,77380587588826834210005192),(1656,8892375605650314944687),(1657,981902380337037398),(1658,1153024870982221999),(1659,436900846203641888),(1660,968389382095954055),(1664,1139547059999326328),(1669,74960780054225079094665238),(1670,1026936177184374916),(1671,4169401061504159309853),(1673,139654888955999),(1674,9445872513900143411373),(1675,8412697197792869286036),(1676,572010485164277791),(1677,121502545199136),(1678,139652338819167),(1679,132503634845858),(1680,122408425186410819356295234),(1681,1139543209158131872),(1682,1004364845820747808),(1683,77078245480477032680317118),(1684,77380587633858430155210914),(1686,1013429776953188487),(1687,837764648178663557),(1689,1080983771162443888),(1690,486444291670548557),(1691,118210990350469),(1692,8560226111637156855941),(1693,1040453574143320214),(1696,8560293666731079549064),(1697,1044949476249747589),(1700,508967237542346769),(1701,633902378359595187678180262094),(1703,8523395679379461947524),(1704,77380661420849022000152751),(1705,1153061709319905485),(1707,1067478469435760772),(1708,110511657238663),(1712,110513200824455),(1713,16980041909),(1714,436893149621911583),(1715,140202431144134),(1717,1076486768202145926),(1718,119859250946199),(1721,905331838540906661),(1727,10738532485),(1730,12282232979),(1731,110513066606725),(1732,9335178533710866424028),(1734,9445872513900143747292),(1738,99516540854405),(1739,1035941177416278153),(1740,1107986125593673863),(1742,76471531784132960567083143),(1744,631425591254555267487008948396),(1745,122060220457095),(1746,16980582646),(1747,118209782030471),(1748,7785431311700773118084),(1750,74357424376962982666748038),(1751,508963389319012425),(1753,10738630791),(1755,9335178527112722612397),(1757,55312156700034667538595903),(1758,436896997979717663),(1759,1085497268072390820),(1762,1144035815749066784),(1764,9445881521099197178046),(1765,17114833053),(1770,1144046262788145329),(1771,14765711556),(1772,1139533865859792992),(1773,756674562896945192),(1774,125908847050953),(1775,69520245214845237038596230),(1776,77380144848956865694474416),(1777,69824827285535),(1778,9445818456959444656288),(1779,122060220211335),(1780,140754468610253),(1781,14765670533),(1782,887312492832915590),(1784,4685864852974481956886),(1785,936859236700815493),(1786,140752589668560),(1787,91816133935174),(1789,572019281592836113),(1790,9445818456959444811977),(1791,120959769223301),(1795,9076883578784056991945),(1796,9408884439714182586569),(1798,9445881521099398504670),(1800,109963310866579),(1802,77078245444448234050519202),(1803,119857573224594),(1805,139103322169477),(1806,9445881514501254799550),(1807,9445881516150522241214),(1809,122060220784775),(1810,463926291520200745),(1814,110512261218452),(1815,77078097838972647616594086),(1816,140200014823574),(1819,125908175888532),(1823,8560329692229227577479),(1824,16577495188),(1825,1108003719927685270),(1826,628947897160025246942979834006),(1827,752157768928649289),(1828,14094540948),(1829,72846488539946319787458735),(1831,1148544913002610895),(1833,77380661380308926490812592),(1836,135254830145734),(1837,1108007568553951367),(1838,1080994217999245484),(1840,125908846977172),(1842,1108003719927357575),(1843,13221675141),(1844,6308945987),(1849,1040455223679312073),(1851,139102650998985),(1852,16980304029),(1853,88517196365916),(1854,436891499951816733),(1855,125908846977205),(1856,1144037465621381325),(1857,16712122609),(1859,1153061706366836926),(1860,1040435979809603750),(1861,5192893615155299808382027507990697),(1862,16711999657),(1865,127008023060627),(1866,9445818463007429746864),(1867,81917643251765),(1872,71335183677961894102401192),(1875,995348850271715360),(1876,138553096519884),(1878,4685936917166730846270),(1881,423386197889835030),(1882,981897982156111924),(1883,16577495187),(1884,436900845800644625),(1888,69826371084375),(1890,508960090515283985),(1892,127005875388591),(1894,968374535937245319),(1897,116010624778388),(1902,125908511432852),(1903,53332622811168),(1904,1044945627757215877),(1905,4685896367176086364180),(1906,262470492332655769768214151186),(1908,633902376145341804362129260566),(1909,140752589406384),(1910,252559716987521837668862312452),(1911,9076798001593970114583),(1912,110513066680480),(1914,1148557004543115424),(1915,10738630679),(1918,8560081978854747472005),(1920,1107989974488637606),(1921,1144037465621504206),(1922,5152358511344605742170644275675286),(1924,140750240481425),(1925,633895426261112414846177263776),(1927,633901773896658352167013810336),(1928,16980582615),(1930,125908712800453),(1931,8412679160296561352741),(1933,792726454156722215),(1934,1135017066924613713),(1935,508967237542551600),(1937,1008926177124515936),(1940,454892702778335252),(1942,1153060608667254963),(1943,8744747577974843482260),(1945,118211661512887),(1951,981897982156013608),(1952,14765596805),(1953,990906280721301637),(1954,454892702644117512),(1955,2150190453584401461496005454520324),(1958,963883583378350217),(1959,3800484172986658979881),(1960,118210252169382),(1961,81917307691044),(1962,4685936917165052977193),(1963,12617949344),(1964,1108003718115508390),(1965,463904850171043881),(1967,10738622600),(1973,328789163828871185),(1974,105015642783906),(1976,463901001746030614),(1977,4442283510990026350577335271522436),(1978,140754200338633),(1979,508963388110798895),(1980,74357424264358147099312296),(1981,1112514465776443560),(1982,1035941177416278183),(1983,3726571094802407170065),(1984,486445391383273513),(1985,4685981954812607651913),(1987,6862977018274482765959),(1990,10738704534),(1991,279807395833728110513388732462),(1992,87970997739655),(1994,105011884073051),(1996,572024229798355023),(1999,572024230469156911),(2001,62129789599789),(2003,17614340000011127101951973209923690502),(2004,262474118076930293647676858374),(2005,127008492937366),(2006,1085491217536663709),(2007,67627347927078),(2008,572019281996005414),(2011,140752589652175),(2012,76775681952659249403863214),(2013,77380144641767090962055328),(2014,628947897750361596845895303334),(2015,1116958684795887703),(2017,1116958684795379741),(2018,572010485164269597),(2019,70126184003803232857030790),(2020,140754468741327),(2024,896268008732377110),(2026,855787295105851537),(2027,138549807693961),(2029,139104932995241),(2031,1116958684124471319),(2034,9150233644884560715857),(2035,117660966109317),(2037,1044962118283944007),(2038,77077839584549018143350918),(2041,2576145827664243249198766473297964),(2046,900820540922560584),(2049,140754200338601),(2050,77380587633869427754885324),(2052,1116992771199787031),(2054,9335169516062693638264),(2055,3910984495092619059228),(2056,3910993503941141241884),(2062,436889300593090577),(2064,1148557008569884834),(2065,633902378470293669817414828194),(2067,9445881522749001294014),(2071,1080933737007210526),(2073,633899657538379061644565561512),(2074,2150098844208105591414070947512326),(2076,1153058410315161801),(2077,1080995317645164711),(2078,9445746397716005101769),(2079,5192925804921273132636621099106478),(2080,65894242622850078675615876),(2081,851279296895164548),(2082,9445881522748665946274),(2084,9408979020804318355618),(2085,77380587593330981982404770),(2088,127005875339411),(2094,74357719601440902302277839),(2095,16980517089),(2098,1139543209560907938),(2099,1040432130780577942),(2100,887264655956156457),(2101,5132071149981424160061995609325730),(2106,454896551404675113),(2107,77380587633869427754893521),(2110,9445872513896586518693),(2118,756674562225528872),(2119,1783520567308533806),(2120,124807321936022),(2122,130306893562061),(2123,1139543209158131857),(2125,77380587588826833874542796),(2127,1139532215585407016),(2128,1148557008704340130),(2133,135252212474006),(2139,727939572700690847966047551493),(2143,62127776047141),(2144,71637415128336662732808358),(2145,9335183041156771029112),(2150,14905446626656480772125),(2152,69822218338743175975985174),(2159,123160269340877),(2160,1139532215585505332),(2162,69825095983126),(2163,571987392802971689),(2165,17614238568165740544017971682778382365),(2173,9445872473213246914720),(2180,1153061709319626935),(2181,941305654743367712),(2182,633902378470248623925200863415),(2185,16980336836),(2187,77380144857966263838302384),(2188,1182078346348020445500741730946190732085747743),(2190,132504641413286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507515 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b445d8c830651 0x148a31ac35b118e 0xf2c46645238e96 0xf2e1ad88c7095a) (w 0x408a30fc6d30c3d 0x106a323c7370da6 0xf9c76e83c50bb2 0xf2c1ad88c7095a)) (q (w 0x176639b861e8797 0x233232bce77093d 0xd6c46384ad21c2 0xf4c2e443cb8796) (w 0x197e043841a8b93 0x12b42678e770c25 0x36a2341c35b118e 0x133c25647238122))) (q (q (w 0x12b2398c35b118e 0x1cd61ad88c71cee 0xd6c46381ab0959 0x2fb4293808c8e87) (w 0x1c7c32c8f8f0dd6 0x22cc0f98c67186e 0x22ec34083cb117a 0x12b473c88150e86)) (q (w 0x20dc1b6835b118e 0x17d43a188bb0b42 0x31b4465846110b6 0x231c39884ad1d6a) (w 0x149c7a1408d86b6 0x13fc03084750b1a 0x1b6c67c8b0b0b42 0x1d0c45d808d1162)))) (q (q (q (w 0x31b4465885b0bea 0x231c39884ad1d6a 0x39e440a408d86b6 0x12b40468837031a) (w 0x1d0c45d835b118e 0x23437a9004811b 0x12b473b86810796 0x22c2046c35b118e)) (q (w 0x12b430b826307ca 0x231c39883cb117a 0x1cdc465855d06b6 0x20dc3a188bb011a) (w 0x185e2148e80811b 0x1652398c6d31935 0x22ec64184bb0a7a 0x28ca29ec08d118a))) (q (q (w 0x39dc27085f50086 0x12b41f7885b099e 0x12b4505835b118e 0x1634293835b118e) (w 0xd6c20988c68e87 0x142c45e88bf0b3e 0xf4c2c0857b1366 0x22f41f688bf07ce)) (q (w 0x12b42a588370796 0x1d3e389835b118e 0x1d3c31a87350be9 0x231c256808d10b6) (w 0x1a0c465474f86b6 0x231c25684fd0e9e 0x15743a1468386b6 0x26cc32787311196))))) (q (q (q (q (w 0x23446283cb117a 0x63c1f688bf07a6 0x12b41f386830a7a 0x1fc441b835b118e) (w 0x18fc20686008a7b 0x1d2c168869f0d42 0x193c29e84bd10b6 0x22f44d9808d118a)) (q (w 0xfb445f83d30796 0x10361ad88c7095a 0x320c31a87350c6d 0x231c25688bb011a) (w 0x4384694453d86b6 0x1cc464e82a910b6 0x231439986f3095a 0xd6c46388cb011a))) (q (q (w 0x231c25688cb0cae 0xe44449460186b6 0x18d645f83919eaa 0x22c436d812d0845) (w 0x103445e84ad04c6 0xf2c29e87130b02 0x20dc1ad88c70c02 0x98e29e86010b42)) (q (w 0x1cc21e5c5a10a79 0xf2c46544238cda 0x23446282630846 0xf2e1ad88c7095a) (w 0x185436b86331a85 0x10341b6850109fe 0x98c21188cb094a 0x231c256808d118a)))) (q (q (q (w 0xf2e41b83cb06b6 0xf2c45886db09fd 0x10341ad88c7095a 0x12b436d800a8797) (w 0x2e131835b118e 0xdb42a5840d0c69 0x15d4465800b1162 0x12b413183cb106e)) (q (w 0x293a005c35b118e 0x2c36b85ef045a 0x100425684eb10b6 0x98c252835b118e) (w 0x1cc2005c08d118a 0x2a046c66d0aea 0xd6c46384ad099e 0x38e2f280e28017))) (q (q (w 0x9ac6488325189d 0x167c65685310b5e 0xf4434a843d117e 0x37ac07c89db076a) (w 0x133c87084e309c2 0x22f400588b71166 0xd6c4638681095a 0x8b40d588ba845b)) (q (w 0x8b61ad88c7095a 0x232c131c7331aa5 0x127c37f426b845a 0x2c1358eb50886) (w 0xd6c46384ad0da6 0x8b446587330de6 0x9ae13e80b2845b 0x8fa13ec00b1191)))))) (q (q (q (q (q (w 0x374772432597e2 0x1b4c5f040dd8a22 0xf2c53d8ce68797 0x3332206c74b0da6) (w 0x4bc18d442387f2 0x265221ec6db05d2 0xdb41c844438e96 0x1b4c2a588cb106e)) (q (w 0x4ac45f85050a02 0x33e41f788b1088a 0xe4645b84cf001e 0x1bf2222c10716a1) (w 0x3464465449f893a 0x150440a8613031a 0x149c26788c91cf2 0x14c60cb81468a23))) (q (q (w 0x1574465453d820e 0x126c462858d011a 0x149c870818d0b26 0x386c40a8deb1176) (w 0x185426788c91cf2 0x9f445b45a1906e 0x29b41c8427d8b42 0x276c07c829f031a)) (q (w 0x2ebc45d8837020e 0x9f426789a50a96 0x9f426786131c92 0x231411688c8853f) (w 0x9f43698e43053e 0x2b8214fc5a7099e 0x139427089db0a4e 0x20dc14f88bd1e2a)))) (q (q (q (w 0x2ebc45d86d31c86 0x133c4d285730a96 0x17f4232429f84fa 0x138406f8115117e) (w 0x9f426785110826 0x1c7c37686a50e42 0xa7c46588b106da 0xeec6ab8d8881bf)) (q (w 0x320c70d8539119e 0x1bac00580df1176 0xdb4340871f1192 0x37e458829f1196) (w 0x4562a08b110459 0x20dc06f855d01d1 0x3ad206fc29f1196 0x133c00581150d4e))) (q (q (w 0x133c36d8e431192 0x343a06fc0df04fa 0x22ec41b80e98aba 0x231414f88cb0356) (w 0x205400588b701be 0x138a005c8c91cf2 0x2c34340df9e06 0x138402185248017)) (q (w 0x4561a283968087 0x32fa116c6f91a95 0xaa453a427d8e7e 0xa7e37987291a52) (w 0xa7a1c8c48b1ac9 0xaa433e43bb8e66 0x1cbc35f83168827 0x10446cb43178daa))))) (q (q (q (q (w 0x117a208ce430a0a 0x11ec693403d807a 0x136452943fb87f6 0x134289888688bf) (w 0x1f72232c88d035e 0xfe4402448b80c2 0x13444344d98db2 0x16862a0870e8a23)) (q (w 0x16ea2d7c1291735 0xfdc71746019e2a 0x10c21fbc20b0db2 0x3cfa309c0f9020e) (w 0x287230ac52f0a6e 0x17bc20e463385ce 0x18d61d783ad0916 0x76417d82e500c1))) (q (q (w 0x150c27146378602 0x268427687e28caf 0x741b08bcf10b6 0x217c41980190026) (w 0x16f2276c37912fa 0x6d40d786390bf6 0xa6a026c04d110e 0x157c28841b58da6)) (q (w 0x157e39b91088537 0x14422dec5391bb1 0x4b42a744c98992 0x19f61288d2e8a9f) (w 0x40f2341c1951561 0x180c03b46878a6e 0x146e0d0851a80ef 0x10aa1bfc6f906fd)))) (q (q (q (w 0x15d438c442b89aa 0x1a5639b904489ab 0x1442353c74b2095 0x6c487d45c78b8e) (w 0x1bf62998bde8363 0x3b3210cc6d50431 0x15d438247198252 0x1cc6359906a8e0b)) (q (w 0x3672396c74b0e59 0x1dc05047338032 0x28621d83bc80ef 0x132a1dece690c61) (w 0x327c05b44cb8db2 0x31e10a80c6816f 0x354066829d0189 0x1d540d08de4819b))) (q (q (w 0x1cf437c8ac4853b 0xa7428a89e28c63 0xdf478047358342 0x1d3e5e085b48e87) (w 0x1aec54b82990bb5 0x5424542998da2 0xec41f287e48eb3 0xdb442343e5875e)) (q (w 0x87e650821e8ebb 0x1d9e369856f1cb5 0x51a3b7c6db11b1 0x36f23b8c0970212) (w 0x22b23bcc4a1031e 0x11342cc477b8006 0xed4712477d8b2e 0x13442978ddc8eff))))))) (q (q (q (q (q (q (w 0x1e161b688508f03 0x1e1e04d8e111fad 0x9023c4c0931df9 0x2f543b0478d83a6) (w 0x18a604886288f1f 0x1c523c8ca630e29 0x1e1c6744793824a 0x19ac4b74787821e)) (q (w 0x2f8c4c58a6d12b2 0x15c18a891d055a 0x21442ab805b010e 0x1f3c65a809c80af) (w 0x33641c7838500ae 0x24fc48082fb174a 0x67c0c5814316ea 0x3c742c540578282))) (q (q (w 0x26dc3e78527010e 0x15c36282e5088a 0x62c0cf88510aae 0x2dd449f81410286) (w 0x162e6f1885080af 0x16241da852705dd 0x1e1c02b42ef8816 0x1b1468d89b680af)) (q (w 0x21442ab818b16b6 0x25da205c1a1127e 0x1c547bd87291bc6 0x26a471b85150a2e) (w 0x1e1c3e289b702de 0x35cc25984e88a2f 0xe1428b86c505fa 0x4e42058393069a)))) (q (q (q (w 0x1e1c02b88510aae 0x26da205c1a1127e 0x3c7427a84c71d4e 0x24fc42885570816) (w 0x4440c581a1033e 0x392c4b7440b80ae 0x6341778a6d0912 0x2e406842ef8582)) (q (w 0x2e62978f150956 0x155c177898712b1 0x115c2dc80b9127e 0x8cc1608583076a) (w 0x1f3c04e885509a6 0x2f9c48082fd166e 0x15c41684eb111a 0x33646d9891d0f0e))) (q (q (w 0x51c0368f57069a 0x238a05cc8510816 0x36cc3e740d18f26 0x102c05c87c51b0e) (w 0x11a44f240b98f0e 0x2043e742ef9502 0x1cfc655440b8116 0x4ac09387ce8957)) (q (w 0x145e5f18eb28967 0x42444681990171 0x1e1e49f876d125e 0x365425980b9125d) (w 0x14ec0848141028e 0x24fc0d0893f0f0e 0x2f9c4c180b88a77 0x51c6ca84b3125e))))) (q (q (q (q (w 0x1e1e08481411b66 0x50c71687c50c51 0x14546f346298212 0x133c01c816f013a) (w 0x15c497876d1716 0x14ec2c0819f032e 0x18a408481430f0e 0x38447eb814280af)) (q (w 0x3c742c847938212 0x18a43c980568f3b 0xf1c78e859280af 0x1db45c584b30a4e) (w 0x67c52180b9125e 0x4e40c5853b0212 0x3b4a02bc78700ae 0xde0848445006e))) (q (q (w 0xf642aa8dbb1d59 0x14ee0958d588173 0x20ea314c36d132d 0x8040ad478786aa) (w 0x1e4e081814682b7 0x12b23cfc19f14b1 0x23241ad88c70016 0xd6e21f86908017)) (q (w 0x13a21eac3d51991 0x2ea47bc443f879a 0x1e860498d38895b 0x31923d3c03515d9) (w 0x131c22247a98d5a 0x19ec54b872e8f57 0x97c54b87688cf7 0x1ebe17487a48ed3)))) (q (q (q (w 0x3eea201cf330805 0x24c3c647b18e96 0x1ece2ae8eb88f1b 0x8e4120805b0425) (w 0xb1c2fe81cd0f6f 0x8b6219822c8f73 0x1a2c34782670145 0x99e0c6869c8147)) (q (w 0x306c06984510165 0x347a059c24d0582 0x1d14069c5231636 0x11460d0835111ce) (w 0x34e167835101a5 0x24841d08d1d1cf5 0x34c1cc885d08a2 0x1a76437874b06a2))) (q (q (w 0x1a723a2c9f1185d 0xd443a587450a4e 0x11464378451021e 0x278434ec1a1021d) (w 0xb3c7858aa08e8b 0x17742ac434d869a 0x17f4084810f19d2 0xc74154911d069a)) (q (w 0x1d14589869d073e 0xaa6167845110de 0xaa61548755021d 0x1074227847319e5) (w 0xf1402a86031392 0x87e0f2821e863b 0x8321a6c72d0e15 0x1b4433385a30bca)))))) (q (q (q (q (q (w 0xe7c23f8b46841b 0x1a76589800a88ff 0x13c28a854119e5 0x17bc3a7472d8abe) (w 0x12ec74547458976 0x1eee1a8800a8e9f 0x102621584090035 0x1f0636886f90e51)) (q (w 0x24323e4c58b1371 0x316a3e8c91b0006 0x3e424547d38aea 0x1f562678bd11c36) (w 0x108a3ecc537087d 0x125c48c47db8256 0xe641b08a72892f 0x3d3c15790750676))) (q (q (w 0x1f7e44d87dd83d6 0x244c3ef8a770015 0x17e448886070cf2 0x125c46887510dd2) (w 0x1f744aa44979232 0x271c2f989491152 0x17ce30286e91eea 0x18142f9874712dd)) (q (w 0x125c30288df092e 0x1d1c57c8c288be7 0x2c4b78da506a2 0x17ce24b86050be6) (w 0x181e20d85e707fd 0x18142f983e312dd 0x15cc1164497892e 0x1f763bf84e48be7)))) (q (q (q (w 0x1f7e3518fb90d35 0x19740f78289052d 0x281a147c36b051e 0x53637c8573029a) (w 0x122a14bce2d1151 0xdae74983ed0cbe 0x49c10e83c90915 0x389414b43c98256)) (q (w 0x3b745768949076a 0xa5e1e48cd512aa 0x25246568cb114a1 0x25541da83c509be) (w 0x11d4699465f81da 0xeac32f91130836 0x87404383ef0a02 0x39dc1e48cd5052e))) (q (q (w 0x192a10ec0031256 0x25ba14bc6d30ae6 0x246424b896d043a 0xf260d5896e843b) (w 0x197e495800312dd 0xc343e28db30915 0x2c0d08d8713f2 0x10623e2c919043a)) (q (w 0x197c4b647e187d6 0x37b457647e7892e 0x2c18689188fe3 0x27e476e430d843a) (w 0x26fc61383008feb 0x25bc1a8c351191e 0x25523fcc00b13f2 0xc240f5811119aa))))) (q (q (q (q (w 0xdb42ae8ab5060e 0x22a43fa87f912e2 0x24ec3f3884d061a 0x87648c821d0f8a) (w 0x22d467c82e90915 0x4b42678cd50486 0x25bc001892b061b 0x237c48c849712da)) (q (w 0x33e424547c5843a 0x4b426782a30486 0x1f144b6809b0cbe 0x87446f8919092e) (w 0x1a402d841a843b 0x4c4097848a80d3 0x1e843c4864c8cbf 0xb3c3048de10f1a))) (q (q (w 0x1e2625d87550642 0x335c18a878f0349 0x3de23c6cf6d0db6 0xcbe5ea835f065e) (w 0x1f62330c6612065 0x13f400a83c3006a 0x3eb43c6856d0ad2 0xf0e19087550026)) (q (w 0xcba22cc4590c99 0x1a7c2f784ad05c2 0x1d54190838f1bc2 0xfb46a142e18976) (w 0x28f412a464d8bde 0x15b424342558cfe 0x14bc2ca448787ce 0x190c24380150ad2)))) (q (q (q (w 0xddc05e82550d3e 0x68c1c48f6d06f2 0x1b6c0078b670cc2 0x12ec32680130eaa) (w 0x95434f40bd8f12 0x3db41bb838304fe 0x68e36d84bb0eaa 0xe0e161838f0919)) (q (w 0x1a7c170824d04a9 0x1d541cf86db0976 0x11641e18dfc84ab 0xb86190875504fe) (w 0x1d540d1838304a9 0x12b212acfad0db6 0x15bc587872b0d7e 0x2a121c1c6db06f2))) (q (q (w 0xcbc0ec890b006a 0x198412a827f05c2 0x4c7d686db0642 0x1e2425d864d0706) (w 0x68c05e42558eaa 0x4c3aa838304aa 0x2f625d864d0f12 0x16da0d1c4cf13a1)) (q (w 0x17841ff42558596 0x1a1c29b8f430afe 0x12ec3aa8429085a 0xb8605e800f0026) (w 0xffc01a85ef171d 0x542978f4309d2 0xcbe1e3800f0976 0x377a1c1c3e90c4d)))))))) (q (q (q (q (q (q (q (w 0x9cc14e438f8712 0xf1c1978383001e 0xb8425d83c71be6 0x11fa05ec21d017a) (w 0x1d141d6874f0342 0x387c21d801b003e 0x1d5436a837906fe 0x9cc2bf829c84e7)) (q (w 0x16c02c831484e7 0x3584309814080b3 0xc0c0d0888d01a2 0x1d5439a82730642) (w 0x17d202dc0bd043a 0x1b6c0978b0b084a 0x10ac283801a81a3 0xf92098c6db0262))) (q (q (w 0x4c6098830301a2 0x10ec10d85691bf9 0x1b6c09884cf0656 0x2f410e875500b6) (w 0x2f62f7849880b7 0xddc68f8643207d 0x4c621483731eda 0x1d5402d81a102b9)) (q (w 0xc8448e805b843a 0xd4c0ab81768437 0x9ce691891c82af 0x133c09684450285) (w 0xa7648e81070fa2 0x1f5a170c7d11239 0x1b6c267812d1e0a 0xddc48e87d10886)))) (q (q (q (w 0x3452197c86b06f2 0x69448e874b0e66 0x1afc17487cd040a 0xa747fe8319062a) (w 0x1b6c170429d90d6 0x125c139832f053a 0x9ce10d886b043a 0x4c202bc0570015)) (q (w 0xde425885b70bde 0x2c6b180568263 0xb8619c81de853b 0xee1e3803b09c9) (w 0xa0c01d819f015d 0x347c7b6813105c2 0x112469186bd06e6 0x1c442a2870b06ee))) (q (q (w 0xee3a58f6d0c82 0x2be2bd84a508e1 0x9cc14e82ed0075 0x26c0ad403b843a) (w 0x190401d86090fbe 0x1d2c1398f6d1a3e 0x2f4c1bb8373043a 0x10c201dc37707c2)) (q (w 0xc4924035806a 0x56e00189208263 0x385c00b8125071d 0x1acc08284430a32) (w 0x348c1cc86611a3e 0x8743a5803b140a 0x300428c8f4085c3 0x1fdc08281510272))))) (q (q (q (q (w 0xe641658d1f20a2 0x17bc3a58d23032e 0x1a8c54f8f22820b 0x190412a85270316) (w 0x110c7038d1f0f62 0x1aec37b86f50e62 0xb842f786d9020a 0x9cc3a5803b0436)) (q (w 0x12f405f4105843a 0xab4350831f00be 0x19ac10380db0d86 0x17e2f786d919e2) (w 0x1d2c08282c30731 0x17a05fc03b043a 0x329a02fc2c30e96 0x4c400189231e2e))) (q (q (w 0x10dc0488a60820b 0x1b1c16a82e90bea 0x169419d863f0e02 0x54636d812d0a0a) (w 0x2bc18c85151e59 0x4b43998151015f 0x41436d84031e66 0x17c161874b1a46)) (q (w 0x4b4057405f97a6 0x1b6c161874b0806 0x546159815a815f 0x1c6a12ac0031245) (w 0xc498889d1832 0x34740a8864f04aa 0x348c057818b02b6 0x9cc10d805f0c56)))) (q (q (q (w 0xb0c19d803b0e96 0xa7410e80bf17a6 0x1ad436184ac80bf 0x18e41a58ea10d36) (w 0xbb4139805f0bf6 0xd5401d874b053a 0x87405f8bd30586 0x9cc05f8bd3050e)) (q (w 0x24fa01dc3e1043a 0x15ac3e0405f8326 0x19cc1f98704815f 0x51c2938a3a817f) (w 0xf9422281071bd6 0x126c288812b024e 0x1dcc46888df11aa 0x3e41f24151899e))) (q (q (w 0x2bb2139c4cf1a1a 0x108c1398e67020e 0x9ce267877316ae 0x20e42ae8a3511c9) (w 0x2354288827302a2 0x234c01188e282a3 0x1dcc7468b5702a2 0x8a0a8c6cb15fe)) (q (w 0x2d5c746896f0ee6 0x14440968272850f 0xa1c495827382a2 0xa761bc8786850f) (w 0xab63658da51239 0x36cc092808b00c1 0x654159c141028e 0x369449742c38206)))))) (q (q (q (q (q (w 0x634161882c85ab 0x155c75c85911016 0x2144365849b05aa 0xab436582d50046) (w 0x2d5c746815104e6 0x17a0a8c773050e 0x1dcc13989210046 0x5441138b571d1a)) (q (w 0xfcc2be41518cf2 0x3b442c42278cd2 0x542e7843e84e7 0x47c1ed84f8850f) (w 0xab6095848a823f 0xb0e3658da500bd 0x166a170c6731c39 0x353a18fc53919de))) (q (q (w 0x6342c742ad855a 0x3e43ed83ac865f 0x133c5058dd71bd6 0x87c12281ba8673) (w 0x6fc16b8303000e 0x9163f8800a8377 0xab615681271a9d 0x19e428885270671)) (q (w 0x51c22284b28673 0x133c0cb82590206 0xd2c197882c8697 0xce439d8d1310a2) (w 0x19e448e896f0936 0xb0e1618f110ee6 0x369449787c90dc9 0xb0c0a886cb0dba)))) (q (q (q (w 0xb0e5bd8bac82a3 0x20d2084c1090015 0x34b408b432f98ce 0x410208bc4af0946) (w 0x6c3ac4339802a 0xd0c403434b803e 0xce600d83388687 0xd4e29985410695)) (q (w 0x2fe28880bf2142 0x37ac29280e10759 0x12bc1a540e189c2 0xd6e1ad88ec86ff) (w 0x17fc27286b70dcd 0xf1c7e34383878a 0xf0e2a28dfe871f 0x8b21f0c5691e7d))) (q (q (w 0x10c27143e98da6 0x1c32021c6f50a66 0x1b247414403a13e 0x378c4ff88948847) (w 0x1d444fe889d106a 0x426a211c423115e 0x27f444e4425885a 0x20d43a988af1bc6)) (q (w 0x10ae39c8b15112a 0x109221dcf570015 0x1944197443f8a66 0x3cfc63688af065f) (w 0x18442678e77087e 0x108c45481511146 0xf8c44a842b113e 0x22b43a386cd0dc2))))) (q (q (q (q (w 0xd4c78a8dd68893 0x54442b85f30c3e 0x1b3445687470846 0xcbc45144498892) (w 0x22bc1f1889502a2 0x227c45688a90892 0x22ba197c4230856 0x1bf444d89c300a6)) (q (w 0x228c8898425078a 0x1b92212c8a902a2 0x14c44d8c710d6e 0x109479f8a35115e) (w 0x22a40a888a306a6 0x1d1c215889f0846 0x1096456832f113a 0x40e45f686eb15f9))) (q (q (w 0x228c029889b0aaa 0x112645688a902a2 0x1acc35b8ddd17d9 0x14c44d88ad0892) (w 0x112645481511146 0x67c238c4350fdd 0x155426f8417028e 0x204c37480531136)) (q (w 0x10a422485270a8a 0x227421188a9084a 0x227c0a888a3065e 0x11fe45687470856) (w 0xfac20d80b108e1 0x15542198bf9010e 0x2c47208da48163 0x149c2a2881308fe)))) (q (q (q (w 0x22a4029889b0892 0x1d1c215889f0846 0xcbc44e81511146 0x2c62128429115a) (w 0x2c60588a35115d 0x15d44c2847d14e9 0x3c5472e432f8da6 0x2fac2708a7b0ae6)) (q (w 0x427c20189a3053e 0x227436984cf065e 0x215c39b86f30006 0x3d0214fc0b11156) (w 0xa7c4564403889a 0x40c1494423915e 0xcc0c0899e8527 0x3d02019c5890b26))) (q (q (w 0x1af427241818b9e 0x108c846889c884b 0x1a04200805b112a 0x6260c488ac80b7) (w 0x18540c483e11bf9 0x22b20c4c05b0eaa 0x1d540c4839d0a72 0xf7c005405b80b6)) (q (w 0x282444a870d1416 0x1bac014803b113a 0x1c4c38f88ad0ef6 0x2c445586810802) (w 0xec45641898846 0x149c0c4836d112a 0x100438980b11156 0x16c44f855d0d02))))))) (q (q (q (q (q (q (w 0x25c0a341898846 0x63c40987ef0206 0x6242c6818b031a 0x108c02d889f0aba) (w 0x4ac3e3405b906a 0xe6a0c4ccd51d26 0x22521efc39f20ca 0xca479f43e18e32)) (q (w 0x39dc29c874d073a 0x2c4455877b113a 0x2fe45054329915a 0x2c4455877b113a) (w 0x19647d389e8873b 0x319c2e980b7146e 0x12467c889506da 0x20d42ae8367073a))) (q (q (w 0x227c26788a5112e 0x23344508a0b0652 0x16c454877b113a 0xe7605888ab0846) (w 0x21c711860f1a81 0x227402d83e70312 0x10ae05888ab0ef6 0xdb40c48a371145)) (q (w 0x139441a83c70aba 0x22a41868bf9112a 0x2274267842300b6 0x227c05888ab0ef6) (w 0xf9c03e405b8652 0x3c21583c500fb 0x22b41ce909f00b6 0x2c4455877b113a)))) (q (q (q (w 0x2fe40ee83e080b7 0x7766ed84228313 0x1db427181890015 0x77453685890a4e) (w 0x133c02d889b0936 0x62c6ed8a6c8313 0x108c73c88130312 0x92a0c4c05b1136)) (q (w 0x15cc37f41dd878a 0xb94005424b8866 0xca6001896485cb 0x13521aec74b06b9) (w 0x33521cec51b0e82 0xbb417543e18256 0x10ae4c1800a85d7 0x2a17ec2fd0015))) (q (q (w 0xc0400542fb85f6 0x3de07b800a8603 0x2a1afc2ed06bd 0x74400542e385c6) (w 0x7560ea800a83a3 0x76a0ecc1d90015 0xbb40ef41db85da 0x78617681e083bf)) (q (w 0x2a224cb7f0015 0x2f9c00544719716 0x121e64c800a88ff 0x2a246c5dd0015) (w 0x26fc00544999352 0x12be436800a895b 0x296a2bece7f0015 0x34dc005457f85da))))) (q (q (q (q (w 0x16de3b6800a8b2b 0x2a07ec0fd0015 0x43c00545cf98fa 0x1776708800a821f) (w 0x2a2f7ccd30015 0x3bc400545f39406 0x406080800a8c23 0x2a30ac9dd0015)) (q (w 0x434005461f96ba 0x189e1768cd0821b 0x2b1a31fcb5b0015 0xbb4860464d85da) (w 0x19de33b800a8cf3 0x410a2c2c5850015 0x8cc005467f85da 0x1a1e500800a8467))) (q (q (w 0xf2192c2ed0649 0x18dc005403d85da 0x1ad63b8800a8c6f 0x2a01bc0370015) (w 0xaa4005445188a2 0x34e069800a8553 0x2a1acc2ed06b1 0xbb40ee400b86a2)) (q (w 0x167c32881b283bb 0xe7c27b813c8367 0xd8c1b4879885db 0x343b287770246) (w 0x48e190892e801b 0xc8629a85430695 0xd2a091c1231241 0x53e3a6814f048e)))) (q (q (q (w 0x54a123c4a306fd 0x39cc1f443518a32 0x15bc2cc8de5048e 0xfb46f9836a86ff) (w 0xdc4060872e86d7 0x140470486730bee 0x1b5c27f86c10d7a 0x28dc4ab40c187da)) (q (w 0x41c33f85c086e3 0xe7e27084e90d82 0x182251c1071599 0x33e4200821b1bd6) (w 0x68c0684061899e 0xd2a030c061003a 0x37f2050c0a10d02 0x86e2b480d18eaa))) (q (q (w 0x1d744ad874107d1 0x173c088821b133e 0x133c2048b070c96 0x39cc46c856910f6) (w 0x159c7c7421b80c2 0xb7455a8f9f0b56 0x255418486a90d5a 0x444068836d1286)) (q (w 0x3841f788470a02 0x1384271895b076a 0x21ec10d86b30da6 0x142c739856911b2) (w 0x18400388cd099e 0x3460d5895880c3 0x282070c4cf0baa 0x133c4e880e100c2)))))) (q (q (q (q (q (w 0x1e5c3da81b280c3 0x1584656861b0c5a 0x2e4c00d40a18ace 0xeb409583ef0a0e) (w 0x3d0407c800509c2 0x138c0d18061099e 0x28451b4061899e 0x286428896f06da)) (q (w 0x14bc00f81270a0d 0xd2070c0610a6e 0x38dc01ac41b1bce 0xd20d1c4cf078a) (w 0x2844a6403589be 0x100427588e312ee 0x14440d180070a42 0x256426784e5076a))) (q (q (w 0x175419586db006a 0xd2c12385f50ada 0x14bc29c84cf0a22 0x28607080610a6e) (w 0x1754030853912b1 0x269c21841a3899e 0x141f384cf006a 0x1842b681a31c46)) (q (w 0x3aa405084bb01c2 0x18429c852f0a6e 0x1863d48306806b 0x286392838d0e5d) (w 0x1b4c37c85730e49 0x68e001885081c3 0x1820d9c0911dc1 0x9440ab406183d6)))) (q (q (q (w 0x86e39b829c82af 0xa760f481190615 0x15bc28d844d09dd 0x21c095813e85bb) (w 0xb647a387748657 0x1bc53e8f2913ca 0x1d60df822500ea 0x2143fd901d1139)) (q (w 0x1d2c1ef40818102 0x436086892e85b3 0x3f4087855919d1 0x1eec49740fd8212) (w 0xb040cf8396871b 0xf7e39b892e8583 0xf9e15b8f6b1219 0x24ac1f4c451125d))) (q (q (w 0x42418081b707ce 0xb0408680b287cf 0x1fec0cf8553016a 0x1f8c12f8e3707ce) (w 0x7640ea86c505c6 0x21bc18082fb0d0e 0xe3407e889d0212 0x17a47b88924816b)) (q (w 0x234c088889d06b2 0x1c8c6cc8143063a 0x1adc36286c109a2 0x21bc65a8e370fc6) (w 0x152c63d892e81fb 0x24c41848eb906c2 0x234c16b890d0f66 0x2045aa8592821b))))) (q (q (q (q (w 0x366408681110286 0x21040c586b70d8a 0x36cc0cf87fb093a 0x62c2c94081921a) (w 0x20427185271b66 0x289c0cf87fb093a 0x20648680b51b66 0x138c4908539125d)) (q (w 0x3f404087e309a6 0x15443de410d816a 0x7662c9858d0926 0x29443df80f10ebd) (w 0x24942a890cd03e2 0x1b4473e858d03b2 0x7c813818d08c2 0x372c2998737103a))) (q (q (w 0x2a6c1b08369125e 0x243447589270612 0x138c2938e4901ae 0x1fea06bc2d709a6) (w 0x62c0cf8593093a 0x35c1b6893081e3 0x3c40a081110612 0x243426984e30a4e)) (q (w 0x3c40a08a4505ae 0x134c2718527121a 0x153c078814081af 0x149c08680d711a6) (w 0x2043f184d309c6 0x20605a80fd121a 0x1fea06bc0f11219 0x35c0a38553093e)))) (q (q (q (w 0x128c29380111082 0x2ec40a040d7921a 0x17ec0c2842081fb 0x3de42e881b2821b) (w 0xde45b88ba90bae 0x163c2a58d1d0142 0x1fec086892b0942 0x51c0c5819f1762)) (q (w 0x35c12180910062 0x1adc21284a30a4e 0x139426886c10d8a 0x48c07e4031879e) (w 0xc60408031144e 0x24b2040c1111ee1 0x12fc06640a18326 0x2940bc8433085a))) (q (q (w 0x654008800f01fe 0x29616a892c8023 0x34740a88a371249 0xdb405089210d92) (w 0x279c36788d31082 0x24aa052c92d014a 0x29649680a51fb6 0x24ba066cbb1169d)) (q (w 0x3d6c22840a5814a 0x29444e8151124a 0x249451b892b125a 0x15741b6892d02a2) (w 0x234a050c0a11242 0x28649680a107c6 0x28449689e71b49 0xe82050c841125e))))))))) (q (q (q (q (q (q (q (q (w 0xdd41808a1d07be 0x35e77b899e814b 0x3c5a052c0a506c2 0x3bd449740fd881e) (w 0x3f417a40ff90de 0x42416b80ff125e 0x29605280ed09da 0xcec34e8e9701ad)) (q (w 0x21bc1b0837b014a 0xa4414a8a72814b 0x3f607f893081af 0x3b454d811105d9) (w 0x16a44928a5103d6 0x24bc39b839b0676 0x227449880a510de 0xf7c1cd40fd81fa))) (q (q (w 0x24c407e838d014a 0x3f62a3892e814b 0x29ec49740ff86f2 0x43649586d510de) (w 0x4340bcca050cc1 0x1cfc1bc86d501fe 0x3207fc86f1256 0x294417888a70372)) (q (w 0x1c4c052410d85ae 0x3c5c17741b391a6 0xdec183820d03ca 0x2274475892706c2) (w 0xa7407e88d305ae 0xfa4469889d05ae 0x6cc0cb881d1082 0x6e40de800c81fb)))) (q (q (q (w 0xa741b4811305de 0xfa416b8f5b1536 0x249c07e892503d6 0x65c40e884111d6) (w 0x3f6469889d0366 0x21bc2f89049125d 0x836089800c83b3 0x78c0e18a731536)) (q (w 0x1a6c31586790b5a 0xd74276872a852b 0x164449785270a96 0x1824486849d01e2) (w 0x167c17f8415052a 0x1cfc47589271246 0xb3c0cf87fb1082 0x76449282a905ae))) (q (q (w 0x62c5138197103a 0x1a6c31c892e852b 0xb3c39f82950bfa 0x281419d8a80852b) (w 0x1ee43db84ed036e 0xaa4167873f0bfa 0x268a160c1d911a6 0x1edc49785270d26)) (q (w 0xbbc48681b701e2 0x10540f181ef223a 0xb04491859f1632 0x249414a864f0cde) (w 0xaa416782d703b2 0x289c0cb881d01fa 0x249c07f88d30366 0x3f6495873f11d6))))) (q (q (q (q (w 0x50a07fc1031c6d 0xa0402341b39762 0x6ca023c1d70b82 0x37c442741b39c2a) (w 0x65c2f3800312ea 0x90c0a38c1d0222 0x131c35e81b30062 0xf4c21085ff099e)) (q (w 0x11c730847b08fa 0x106c1f58613075e 0x1b0465a81f50e46 0x4240a14031878a) (w 0x133c01883ff00ce 0xf1420d84210bd2 0x75e65a81f50e46 0xffc03384db0285))) (q (q (w 0x106c21085e9099e 0xc40fa8723078a 0x47454d41d9996a 0x2f8c54d41ef83d6) (w 0x24bc456895903d6 0x1b1435b831b11c6 0x76401e8645099e 0xffc034806703ae)) (q (w 0x106c2f480310672 0x1b041e280550842 0x7d439184cf09a2 0x11342a44031996a) (w 0x6342ab858e807b 0x3dc44704069909e 0x766239801483af 0x202c49f877910a1)))) (q (q (q (w 0x14c2140c92f12de 0x45c01e84db0e46 0xc465a84d103ea 0x1ab464588f4852b) (w 0xbdc17981b9037a 0xac61588f768553 0xb062c9818d10a1 0xb0416ac52921d5)) (q (w 0x25ec15482b1067a 0x2564416893f1796 0x2594497896f115a 0x3b42fd85e90092) (w 0x39840ee81610762 0x14fc1e282951e82 0x45c24484cf098e 0x32d426881f50062))) (q (q (w 0x113c239833882c3 0xf1430189c9083a 0x7d439184d10d82 0x7620eec031196a) (w 0x1b0420e857f0782 0x113c1cf85a083b3 0x134435e833906a6 0xac61cf870e852b)) (q (w 0x1a3c39b865100c9 0x227449587fb056e 0x2382160c0030262 0x28fc176c84f049e) (w 0x25d2183c1431372 0xc1c0238bab0366 0x25b44ab8809056e 0x170426782c11156)))))) (q (q (q (q (q (w 0x1af415884db0d82 0x6ce15b8baa808f 0x22ac4b689571012 0x24ac0d987fa8563) (w 0xac40018131113a 0x17040238a7500ca 0x11e26786c10d6e 0x227449583650ff5)) (q (w 0xd9440442c18006 0x18ac16088ab12da 0x11dc2538475008e 0x17fc2fd85e9052a) (w 0x133c1e2816103b2 0x7d401884890e46 0x11e0ee8cb509a2 0xac44ba89b914e9))) (q (q (w 0x766215803c82c3 0x7620b0c48902c2 0x17a40b080b50006 0x129c2398475083a) (w 0xe0c19c84a508ee 0x11c2be8109089a 0x1c8c018811703ba 0x1adc36284d1099e)) (q (w 0xc665a83c503ea 0x1a3c64786511261 0x18ac15482b70676 0xb0444e892b0ff6) (w 0x13142f380030262 0x11e244844d00fe 0x202c41684a10749 0xfac1a9893f12de)))) (q (q (q (w 0x12429380470836 0x34b4634834a808f 0x37741e287810a6e 0x153465a848b010e) (w 0x129c634407f8062 0x5862ab8850822f 0x5d20ecc18b0b1a 0x1622031c41b00c6)) (q (w 0x764031848902c2 0x45c1a9892f127e 0x149c076853f008e 0x17a471f4047810e) (w 0xd4c28a803c82c3 0xfbc03e85010836 0x11c03ec0870256 0x19c3cf84c4808f))) (q (q (w 0x10742f3844d02eb 0x11c301807700aa 0x21c0b08e370892 0x32d4245807f00fa) (w 0xc407f8ddd0a9a 0x1a44154047878a 0x11cc0ba4055927a 0x153465a848b00fe)) (q (w 0x1a60188ddd089a 0x17fc244852700a9 0x2840438069083a 0x122c03f807d008e) (w 0x3fc6ee854d196a 0x18a034c3c50062 0x1542508809033e 0x10842ff893d12da))))) (q (q (q (q (w 0x1f402380a100d2 0x32d4245808700fe 0x38dc2a680ff078a 0x11e0188ddd0a4e) (w 0x108420c8087075d 0xc140e4859280ab 0x169c043801b0a66 0x122429380ff0802)) (q (w 0x129425e8ddd089a 0x32d42a685fb00aa 0xf14018804703ea 0x152404d862680c7) (w 0xebc21b83b3083a 0x15422684bb00c6 0x37742a680470bf6 0x32d4018844901fe))) (q (q (w 0x1f82018c3c503ea 0xc9a023c01b094a 0xce2023c0470962 0x1b1a02ac4d309a2) (w 0x3f4498406385ca 0x1de39f8d5080d3 0x25d403ecde3109d 0x20e041811680ff)) (q (w 0x227207fc1ab1159 0xd9a07fc0ff0ef6 0x39e444e41178aba 0x396a0b0c8ad0ef6) (w 0x355a0bac12b1c8a 0x5d435989b11b1a 0x138c2708deb17f2 0xa43e1829f099e)))) (q (q (q (w 0x3fc44f81891152 0xa6456877b113a 0xa42938fc51069 0x227c0b088130846) (w 0x22aa014c05b01fe 0x1a42014c0290162 0x1444cf405b8c32 0x10fc1a5405194e6)) (q (w 0x14e40188fb70e92 0x2c63a681a11682 0x3fe075834702a5 0x24b20a9ca550731) (w 0x262c496407f80fe 0x1d347e441619236 0x1c3437a814e82eb 0x14e482f81a10e9a))) (q (q (w 0x2f4407c8f72829f 0x9ac1a580551862 0x166c2518de90986 0xd1c1ab8bd3063e) (w 0x14440d08539029e 0x2c43a6817520be 0x53e23b905c8163 0x5d65bb8ccf0e15)) (q (w 0x26820c4c6450695 0x25c01141d986c6 0x315c3864097812a 0x1e8c1a041dd8e16) (w 0x176c7f685de83eb 0xa5614e884084d7 0x3d6c18580ef021a 0x234c16b8a5103d6))))))) (q (q (q (q (q (q (w 0xcec47589270e5a 0x16a40988357103a 0x58c2c4410d90de 0x193c395854b0b22) (w 0x3984486849b0d16 0x331a0b1c81d01da 0x234c0f685cb0c9e 0xbcc52890350d5a)) (q (w 0xa1419d88eb124e 0x4c41ab881d17a6 0x4120f6c86f0b52 0x7b44d1862b02c6) (w 0xd5c2d4897d021a 0x1cdc10a886f06aa 0x41607e80b11242 0x243424d80f100b5))) (q (q (w 0x1cdc43790210062 0x18ac058892101fa 0x16e4da8527191e 0x3c5c10f829505dd) (w 0x854475892700b6 0x234c16b8dcb103a 0x4144da83530abe 0x24ba02dc0fd0d02)) (q (w 0x2d434081090016 0x1fea082c93101fa 0x67c40e8d1d1d8a 0x2432086c713032e) (w 0x1fec08680e90d6a 0x114449588411bf6 0x2da086c105125e 0x187c46981b706da)))) (q (q (q (w 0x2104086881d0202 0x2d449181050a7e 0x347449784511256 0x1772080c1050e26) (w 0x11fc09985ef0c22 0x33a40a08db3006e 0x248451381230212 0x152201bc0b50202)) (q (w 0x2c3428a86150f76 0x9640d0805d1bce 0x4240958db30286 0x2d62db847108a6) (w 0x106a005c4af0015 0x9040144101830a 0x4363dd82fa820b 0x1b4c1e587c10459))) (q (q (w 0x58e36182fa8267 0x12142f182ab0185 0x74401440c380d6 0x16002887a830b) (w 0x74631a80bd0915 0x206a0f6caaf0685 0x432116c83f1f8a 0x91207bc0f705ca)) (q (w 0x15c3dd8109016a 0x4ac4814037806e 0x35ac39740b5824e 0xa560cf8f908483) (w 0x7ea104c2090bc5 0x1afc17d41fb857a 0x97c5c68398853f 0x2c02b42a992fa))))) (q (q (q (q (w 0x1cdc02b400b83aa 0x6bc14f86150552 0x2c31f82e30602 0x2e18081af0c2a) (w 0x97a154c003006d 0x18dc32783d30412 0x255c63384f903aa 0x185420080530046)) (q (w 0x4742aa81af02c6 0x8d45ee82b083ab 0x20241f581430942 0x67c6808087049a) (w 0x10ec2718ccb1ae6 0xdb40ea891b0cee 0x24f442788e10aaa 0x58c30a810f1b4a))) (q (q (w 0x43417186c501ee 0xc0400580650552 0x3de02b8037090e 0xaa407b8da512d9) (w 0x1b9a07bc61500ae 0x18fc36286150b0a 0x50423f82fa821f 0x58e01b84eb1b66)) (q (w 0x24f207bc0f70342 0x1c3429380031662 0xa7c02b874b00ca 0x58c0c580f70602) (w 0xde08780370016 0x1d8488e849902e9 0xe6436282e30702 0x1d2c0698487021a)))) (q (q (q (w 0x6bc14f803700ae 0x2e07b800b0602 0x1d541a482e30c7d 0xc0407b800b0342) (w 0x2c3dd80568017 0xde04280288017 0xa2005c1090015 0x31202bc2d711fe)) (q (w 0xb2433e80d508f2 0x216045819f049a 0x133c22284b30821 0x147c73281ac8117) (w 0x238a062c4cf025a 0x25bc32880c518ce 0x25644bb89fd0ea2 0x22c02f88510e76))) (q (q (w 0x5443668f1117d2 0xc3412788e28117 0x2144045846f0052 0x1cec4fe89770ea2) (w 0x2c3668f1112b2 0x93c428408b82a2 0x34e0058029018b 0x1adc2a684f30649)) (q (w 0x34c237860b0136 0x2474018894d0016 0x2843a8896f00a6 0x17c0a889590dba) (w 0x3de0458a3512ee 0x1e7c4058bc51a91 0x181a086c96f0ca2 0x51c2688197007a)))))) (q (q (q (q (q (w 0x3d042a683c70122 0x4940948715020e 0x238c4f78029021a 0x25bc029891d01ee) (w 0x64c0a889590ea2 0x22c0508a3512ee 0x34a07bc05f0dba 0x25dc0a88959138e)) (q (w 0x3dc4ff88e3146a 0x8c45f1805681a7 0x34c48e805312de 0x25dc07b89ff11c6) (w 0x2c4ac805f146a 0x1b7404580a102a2 0x5443b5895480bf 0x2c16b86dd0142))) (q (q (w 0xdb4029883e81a7 0x243a07bc00b1eb6 0x34c32880f71746 0x1b7405080230bf2) (w 0x1d1c4ff86e90052 0x34e045819300be 0x2c069850d00ad 0x22c0508da50d92)) (q (w 0x544331805f0dba 0x1b2436e808b0142 0x1c2202bc05f1b4a 0x3f9c1e840d39816) (w 0x1924162815281ef 0x7847c3410d8e0e 0x1c2c1aa834717a6 0x13940838613021a)))) (q (q (q (w 0x34c1a9854101ee 0x140058fdb2006 0x1d1c4ff808b02a2 0x369436486b70d66) (w 0x14c46c40f780be 0x234447288df11aa 0x3dc01180570bf2 0x1b7404580a102a2)) (q (w 0x1d1c37489ff0326 0x8e02f8da50d92 0x106c3f984890365 0x1f9404383eb0106) (w 0x236436488e51d6e 0x1dfc005405782a2 0x54446c805711ae 0x100424b854d13fe))) (q (q (w 0x31c41a589c70052 0x8c3028031087e 0x17c3a38da50d6e 0x106c0e4910a80af) (w 0x21c1f580831a3a 0x28643648eb70916 0x10fc638834b0a9a 0x181401880d30a4e)) (q (w 0x22c6d286b30d6e 0x20e02f87470046 0x137c20b8ac90285 0xc406986e90106) (w 0x369435986b70c0a 0x15c0f5800b05ae 0x1d1c01189c70052 0x30d4499408380be))))) (q (q (q (q (w 0x1b240c980831282 0x100424b80311b4a 0x1d1c01189c70052 0x208a041c05700be) (w 0x20c4a889430376 0xc44e3802900ae 0x369435b8a190046 0x22c05081510016)) (q (w 0x8e02f87470dba 0x234202bc3cf15d9 0x28202fc8d70062 0x20e2a585550fae) (w 0x25da045c1030331 0x29b47b6897106ba 0x152c48f83151e06 0x1f5c67c8e651c86))) (q (q (w 0x1447289410db6 0x98c47140a18256 0x23544688a6d11be 0x6c2a58e31140e) (w 0x26947328b0d1c86 0xf9409586d3052e 0x1f0c46f40f7800a 0x234407488e31966)) (q (w 0x43646a8839102e 0x25ba087c63d0d3d 0x2144416891d01d2 0x34a451e810f127e) (w 0xc547b683770712 0x964002810d035a 0x13841e881450342 0x15ec78184c10a3a)))) (q (q (q (w 0x2c347218617140e 0x3dc0508e5b1cca 0x5140c581a1052a 0xa8c00283e50256) (w 0x43e75c88d0821b 0x1aa403a8afd192d 0x23a47948bcb088e 0x7840fd80291c4a)) (q (w 0x2c29f824d050a 0x14cc26f804680eb 0x874023c4430c12 0x27140f1820f1f62) (w 0xd9c4718075085e 0x50c07684eb02d6 0x17c12c881711b2 0x281c28080310802))) (q (q (w 0xa543f9855d021e 0x5140d088d51072 0xa8c00283e50256 0x9340f081fa80bf) (w 0x1b6c02f410f8016 0x68407b80a1021a 0xf9409581450316 0xf9202fc2a3000a)) (q (w 0x17a050c7e5179a 0x17e15180a10fb6 0x6fc01482cf046d 0x29b44f2896f036e) (w 0x1fa207bc91d129a 0x62c07b410d9d72 0xe4c38740f78016 0x8f401441638e12)))))))) (q (q (q (q (q (q (w 0x110c0f6859082d7 0x14940b882570f3a 0x62c00c84550036 0x5c60c5879d02c6) (w 0x61c596902f10a5 0xa40f580611312 0x16cc2dc8639047a 0x5c468981631aae)) (q (w 0x8f47ad802880c3 0x58c6ab85b30b72 0x26f44a0836d127e 0x18600581a100c2) (w 0x24d448987b312b5 0xf4c03088471002 0x5546d18e230a02 0x50c14a87db134a))) (q (q (w 0x17c09581450342 0x3ae4489406189c2 0x163a0b1c8471002 0xa429585b103da) (w 0x319c7ad8c371642 0x7cc005853f06da 0xb5c14781f30c46 0x3ae448f41718016)) (q (w 0x9a45538171101a 0x2c52889e50b0e 0x185c3ce83d102c6 0x3da0b1c54b0fb6) (w 0x6c78a84551356 0x17c0b182970aea 0x5140d0818b052a 0x1384095814301da)))) (q (q (q (w 0x58a07bc0610a96 0x17c07b8e650da6 0x5140d0818b052a 0x1384095814301da) (w 0x68449f40f780c2 0x268a0b1c12b028a 0x1cdc79185bd212a 0x1aa0b8c2970aea)) (q (w 0x15ec1fa8483069e 0x28dc49d874b0f86 0x58c0b8894106da 0x6843ed8935137a) (w 0x152c005812b028a 0x58c68d80f682c7 0x4ac0a2818b0a96 0x344c3ce40f780be))) (q (q (w 0x1504299801a82c7 0x5c40b1893e82e3 0x3dc4d28e2300c2 0x5140d0818b052a) (w 0x43c21740618256 0x78c49c806b0052 0xdb431485d30226 0x152c024800b0a7e)) (q (w 0x27140a5821c80d7 0x1d4014842f008e 0x211c3f58845110a 0xcf44f2858700d6) (w 0x1004076829514a2 0x14042a5800b0062 0xa8c5038b0d0da6 0x11e09581430032))))) (q (q (q (q (w 0x29cc54d82ff0419 0x271452881e3067e 0x13ac29f810f085e 0x3b414a804905ae) (w 0x281c28080310286 0x2c09580190546 0x1d442c802880eb 0x11c4b48853129e)) (q (w 0x1b4c005803101da 0x641518a07161a 0xa2023c12b0286 0x78c41480759496) (w 0xdb42e98a371eaa 0x3de417882313aa 0x25944bb806b13c9 0x11c528833d10a2))) (q (q (w 0x3b414a825901ee 0x14042a5800b0062 0xa8c5038b0d0da6 0x4ac0a281430032) (w 0x11e02f87db00c2 0xa416b824915d9 0xeb41d7841d0c12 0x1f2c24581d1000a)) (q (w 0x2c01882a3008e 0x3a4c0e8406189d6 0x1aec2e1406b89d6 0x31aa07bc575084e) (w 0xc8c672410f823a 0x39dc02185f48297 0x1c32021c3ef099e 0x3620b1cd012186)))) (q (q (q (w 0x264c08d40d98056 0x8609281290042 0x234a0bac0031039 0x15d41a541938006) (w 0x9cc27241998ae6 0xec400187e307ca 0x6b601487cb075a 0xa20d7c0b10f9d)) (q (w 0xcec3dd85f111e2 0x1d2c168899b0972 0x17c426441b3876a 0x6cc3e741d1800a) (w 0x744014901d0fda 0x1405e87cd07a2 0x20641d683b50916 0x118a05ec7cb035e))) (q (q (w 0x1205ec0bd0046 0x1605e83ad08ca 0x2bb205ec1d10915 0xe1c5e687e51ea6) (w 0x60c01181bf1206 0xa4002829b0f96 0x29ca05ec7cf017a 0xe841b0813b1e36)) (q (w 0x6dc179833b140a 0x2f40d682cf13ca 0x240c3e7848b0e96 0x3b400582d70046) (w 0x18e40e785c08307 0xf9457680ed0306 0x8c48180030fc6 0x141d9848b0016)))))) (q (q (q (q (q (w 0xa2002c7cf017a 0x12ec12341838c12 0x7600e80bc835b 0xa1a026c04d0d4d) (w 0x10a40e040bd8216 0x6be369824a8217 0x1da060c5750181 0x66c220407786f6)) (q (w 0x70637986468367 0xab20d2d0ab0349 0x3c04241cf8a22 0x5460a884ca810b) (w 0x29ba06ec3a901b9 0xa9c05941d18c3a 0x756368826a8167 0xd32099c97d0265))) (q (q (w 0x6f467041f38e96 0x826316835a83f7 0xa2006c53f0019 0xb1c014420d858a) (w 0x72e0e58028841f 0xa2118c2bd0051 0xb3c0144235859a 0x91e2fe8028847b)) (q (w 0xa2124c5eb0051 0x17dc014424b8be2 0x9ae15f802884d3 0xa204ac0950051) (w 0x26c01440998132 0x23e04780288137 0xa2044c0890051 0x7f401441f983f2)))) (q (q (q (w 0x80e101802883fb 0xa2100c2010051 0x74c01441cd839a 0x24e049802883a7) (w 0xa20ffc1ff0051 0x8dc01442398472 0x8fe11f8028846f 0x842014c23b0051)) (q (w 0x8540ed4211842a 0x77e10a81de83b7 0x183a11dc21505a5 0x85404e4273842a) (w 0x31e34080c6813b 0x16ec2df827b03b5 0xa1611e823e842b 0x1072143c2010bbd))) (q (q (w 0x4ec08242958136 0x65c7b68114852f 0xa6e1bc8178822b 0xa1a14fc32d06bd) (w 0x1a5c2e042878db2 0x8f4165821503b6 0xabc7a2823c83b7 0x1e6c357804a842b)) (q (w 0x10f400242a985e2 0x18f46df42ab811e 0x3a240e58f6c855b 0x1b6c7ac42b182d6) (w 0x83c135825e857b 0x9ae24782b4841f 0x2dc215ac00f071d 0x5400242bf8402))))) (q (q (q (w 0x24ba00fc01f0036 0x162c4bb42c18e9a 0x238c3a0874d0582 0x23c59742c18e9a) (w 0x5140948004858b 0x16400242c79ebe 0xe40104059858e 0x46c0818259028e)) (q (w 0x1b0c5a440218342 0x44418a831b06c2 0x46e36c820121a2 0x361416380370009) (w 0x210c4de82cd858a 0x1c4c08d85651a3a 0x1e485b42cf89d6 0x63c583bd0002))) (q (q (w 0x4448338659211d 0x424a8ec121ca 0x1c4c2b283670b0e 0x68c18186810a22) (w 0x1e6235853f059e 0x2fcc0c9c19311c5 0x1e627580790346 0x1e4167c0031239)) (w 0x4c6098895880f3 0xb3a03cc07909d6 0x15940d142cf8c42 0x3cc079059e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8052369180830694199088212418568223),(1,16979533911),(2,9798992004),(3,1491011),(4,8560329696078257004680),(5,52),(6,2150148362716445149295238034014212),(8,594278926820349149864434663557),(10,119860593524869),(13,119860593524871),(14,10939842692),(15,14631420108),(16,1013410532345225244),(17,249),(20,8560081975006121230376),(24,1876169),(25,3579082725449527631903),(26,15101255881),(27,9195020328),(29,9372085500763611988040),(30,9298167940976811319452),(33,9335052418625299865762),(35,968389377733484676),(37,391858250309730311),(38,1139543212245459132),(39,140204712902839),(40,34088551882759),(41,4685981958111478079561),(42,14161658060),(43,125908510998661),(44,855784545252950148),(45,77078356016770753403199529),(47,968389377733460022),(48,7933045818126901477431),(49,9224480046622016954420),(50,17047003262),(52,117656200806486),(53,8523364146483743998084),(56,508946894765039623),(57,436899197472735261),(58,1085478022256066600),(59,1148555360443703471),(60,7379269653164534194229),(62,1116962534630023223),(63,1144050659156230199),(64,680100172273197097),(65,824228558851022943),(66,95117487734917),(68,110510113611816),(69,15100821661),(70,1148557009375387855),(71,9195003944),(73,110510113595432),(74,9731907624),(75,1139536059782209623),(76,110510650499112),(77,13490004008),(78,7379346223155702169641),(80,968354193227153462),(81,279807698249605407915045617680),(82,963858289643929655),(85,66498484090639526938181777),(87,9445881510652964200638),(88,2072801),(89,57732664967686053453430916),(90,1117010915222388856),(91,314470925859556380640910016543),(92,6752080344761731047497),(93,1802387),(94,119860593139845),(95,9445881522748598837463),(96,1148544913002586313),(97,4990044759108075236537775745466503),(98,9297731026930830319657),(99,9150616447001911697425),(101,7637744768020833730696),(102,117659959296133),(103,270246217769000979),(104,126458938450022),(105,77380587633869427754893522),(107,61026586763311),(108,166648580919173126),(109,9445818460256972906672),(110,32040039488516880866050069),(111,9371954918370624258196),(112,1153061708313092311),(113,1085494519158989007),(114,1044961022799651021),(116,4685981954811332124701),(120,7895931596420183408713),(121,126112335646474244),(123,9408924972660920344783),(125,16979828883),(126,140202094755926),(127,5131989435056580243812910122565779),(128,72845824317529935047622789),(130,1044931881580167208),(132,1220660),(133,1085494519159013581),(134,47153420064164611965050908),(135,423386197419933727),(138,6752301060181168767133),(139,69825498406943),(141,8523219990610918957096),(143,423386198628032519),(144,8117391640234386587780),(145,117660025880662),(152,126458199482470),(153,77380661294733387281825954),(164,36874525164759746403885085),(165,69826370838587),(166,5172559208745083154613084496306308),(167,9076843046387410673871),(168,594283158466672309414565298359),(169,9445876983410950799533),(170,138003609215111),(171,6383294111765480226956),(173,1139533865389334624),(174,1153045213423935648),(175,752152820656300054),(176,74961296923356459604623382),(177,77380587624843534990278776),(178,9150157083689620267063),(181,1044926384022028328),(182,508967238280781841),(183,9298167939327006572692),(184,139103053660295),(186,1139528363938881564),(188,633899657944387576351117729954),(192,113263187828869),(193,132506789158952),(194,125905154768936),(196,9335133495515099644110),(201,117659958976566),(204,1148549861341847756),(206,9445746380120731697309),(209,8120885278),(210,1107986125325435030),(211,9150125545847375134752),(212,139103322169492),(213,16980386007),(214,123709689569481),(215,1148544363515273416),(216,1153060604640288928),(217,1153022120793710737),(218,140202833797270),(221,32040260853933970167242781),(224,9408979014206577369250),(226,77380624486820780614983845),(227,10773348923201055662084),(228,85771571437601),(229,95118829854760),(230,125905692565544),(231,1080990919061856388),(232,277332120254960645426268094510),(233,125905155432488),(234,631419546256495281921452195974),(235,74960115971438422798966806),(236,391845606865674271),(237,72846230258488446555291701),(238,77380587633869427754631340),(239,1026911433608568873),(240,1026915284114505781),(246,1080973871396167761),(247,3800421122591875735583),(249,76473782548159416604680354),(250,1783458991436038172),(251,88859811120687052333850660),(252,100617059360808),(253,2150150837085366486082543937691666),(254,127005338427432),(255,100616522227752),(256,127005875298344),(257,127004801294376),(260,4169419066555477917737),(262,11879686184),(263,1085469776657268776),(264,1035923583015108649),(265,1035927981531652230),(266,1085464823753777160),(267,1040449725517078711),(268,9408924972660920082594),(269,140204712583341),(270,16107044936),(271,247725470450524196),(275,8892375605649576943782),(276,105007051874326),(277,8560329707622524969126),(278,7379400260851189121096),(279,631419243840446821342454792354),(280,11879702568),(281,13154541620),(282,11879456808),(283,792724804889280552),(284,1044931881714614312),(285,8855234388183684874281),(286,16174686248),(287,1044931881714384936),(288,5172633493308243056726681073467526),(289,13490110597),(290,968377283910877236),(291,132506789388328),(292,128108608659496),(293,132506789404712),(295,4685936895723972141087),(297,995357646566178889),(298,1139536064412590180),(300,1286294),(301,1153045214363574432),(302,1148557008301646014),(303,102266259734690),(305,140204713058509),(307,4685909894468984889373),(308,128108608430120),(309,4169401060405050343455),(310,125351506649129),(312,1153054010859167904),(313,9150666052579048063017),(316,131954817982561),(318,1148550411634589886),(320,1135039062526836880),(322,1085495064686297128),(323,8560329705973257527336),(324,56628540219439),(325,860257355400274014),(327,572013781216280623),(329,13758963869),(330,1044945627757707304),(331,8560081973906408382504),(332,631425288912419899384035377314),(333,633902378211998711589989965986),(334,247725470047789063),(335,9298019304593834606645),(337,14429610120),(338,14765301893),(340,250090184876452825080101412900),(341,7932924201695576113192),(342,1085494519158644900),(344,4706091011660261419988898750177320),(345,824246702672322673),(346,8560325195776761331845),(348,571987392601514006),(349,33853833920188962826453008),(350,118209782366374),(351,1148544910854864936),(352,141302345416886),(353,74357498236005668173193351),(354,15100583976),(355,100616052473988),(358,123707340357672),(362,2150175606465101724096830399414301),(364,1139543209627893920),(366,140202833797325),(367,2150098843603716459575852614696964),(368,9445881510652964102334),(370,12013690932),(373,837769598262722613),(374,74960116002972969394937897),(375,262463237633904823839481896966),(380,571987392802840598),(382,97867541938228),(383,454892702778236933),(393,990902429813022870),(394,104465886920854),(395,9408911456361728368806),(400,131956228079773),(404,8121049175),(405,968384431541878919),(407,9445881522746920943823),(410,76776087812551869449257115),(411,423386198426705951),(418,103915527094429),(421,131956026753228),(423,91813382119477),(424,121508518396059),(425,139104328851662),(430,139104395952301),(437,8855477605105967636676),(440,74961886890404046183317566),(446,1148522920622260386),(447,9445881507353758081184),(453,139646433435735),(456,436892599463444511),(462,140202833797327),(465,609136020754357694537387278470),(467,77380144848943670346965168),(469,138003139313814),(472,950348591616016516),(477,77078356160951921304895650),(481,139101711081605),(484,131956496588912),(485,9408924967162288111778),(490,436896997912944648),(496,127008023060615),(507,9408879933364500881543),(509,631424986976031819071848169606),(510,1035941177416278150),(511,1035945575865442438),(513,114912724066437),(514,508967236401438737),(515,626470203840285489743847989396),(517,138548264181897),(518,9408979020803647135906),(521,1144046262788145343),(522,463924641380319239),(531,9408884439714182652111),(538,4169401061505434361873),(540,127008492937414),(542,118209782268051),(545,1139543211641258146),(546,14093983877),(555,108313439338637),(556,1135037413527888044),(557,8154397739816322334856),(558,6752080350259691896919),(559,9076816019291618295955),(563,508960089374457885),(564,262463237855265752723526688774),(566,508967237811183693),(568,14430011444),(581,131951194325124),(582,125357748543540),(591,436899746289016849),(597,9408924972660920287408),(598,140204712886324),(601,138552894742660),(614,118209782218888),(618,1153061706769506511),(619,122060220588179),(620,8560329705974398378119),(630,17114325164),(632,69826370822199),(640,122060220711062),(647,77380661150554418940813350),(648,1966243),(649,1139543212379906212),(651,9297978719964680929335),(653,140202833797328),(655,1035946125218472070),(656,140202162643145),(657,1139543212245262498),(662,32039965719552235623956508),(669,118210990178439),(670,10537205893),(671,67),(678,14094508165),(679,100615448461398),(687,140204712779959),(689,436900845800628241),(700,8855446083207178076304),(705,1049454175321366676),(707,17046528094),(709,138546988638263),(714,118210989957172),(720,1139548160517578940),(722,15436906723),(724,1148557008704086178),(727,127005875388551),(730,77077913376038260135559344),(731,14765711412),(734,139103053660256),(739,74357719596932903822712958),(740,109408789782626),(742,1148550411231920335),(743,8117513257766230212660),(745,572008833883758630),(748,9408979014206107541666),(752,9408924972109419585698),(755,1135030266232430748),(758,1085495618804056136),(761,896305396288897076),(762,8043748802220925706402),(768,8707908163813708087502),(774,125909182554260),(777,113810326331526),(779,139653010940109),(785,3910984495092619116572),(786,2150086464202991550861829935874054),(788,572008833413799958),(792,1148550411634614491),(793,860288146155643045),(806,5071211535724672334564730135298101),(809,936845489248239752),(810,508963389318815791),(811,115462479519892),(815,1080982120351064196),(818,1153061704151875741),(829,42374132432687432042625728914939805858),(833,990895282651799685),(836,8523427206779433664659),(838,4685981954811332132895),(842,1148557009375518882),(844,9150634525732254580777),(879,51682885427219),(881,10067443845),(888,4685981958111276490793),(906,1134990129024237622),(907,9445881521099398504638),(908,118209782218887),(917,1153061708313116862),(921,9334903782242725838983),(929,77078097640790622163222690),(941,70126220757660545743331415),(943,1787965337157812228),(945,1751958533056086060),(947,1148541614467727495),(948,631419243840500862888850063522),(951,1112515566226948150),(958,1153045214564819104),(962,138546988441655),(965,3252519),(968,76169742947501531422933046),(969,10738704520),(970,1783483730447679532),(972,1819512527466643500),(975,13490110609),(978,140200014921878),(979,118210654445701),(981,9195003987),(982,6752183940748373975134),(983,140200014692499),(990,14942340130748496445506),(991,14610298737421724516418),(992,9445881510652762874046),(993,1153060609002791112),(1001,9408956492909435781240),(1002,1139542662221324422),(1003,14899929271),(1004,123708816654469),(1005,127008023134343),(1006,7748299100334489772073),(1009,963850593599782998),(1068,454893802491289620),(1086,1130504121851306078),(1087,3911173669917072728105),(1090,463926290647785513),(1095,144296839433669864773165352837227412168722),(1100,140204712583328),(1107,22542538678277),(1134,1144000075715584033),(1140,486444288650321940),(1144,454900949786730537),(1153,1116972980930379896),(1155,1117012568181407864),(1180,21103644531929143198848045331077283846),(1187,69825297096763),(1193,274744319032999972),(1215,69825297276990),(1216,140202833838288),(1220,463909248217432086),(1221,463922444504735766),(1223,1071984270166614182),(1225,887309742778802308),(1231,34088551882774),(1232,391847256133115935),(1233,1153061709319864540),(1234,1148539965200285846),(1240,1153060609405583580),(1242,140204712886460),(1244,17248010360),(1253,1040449725517078678),(1258,10804772892),(1266,30240126828564),(1273,1153060608666992819),(1277,262470492037476332793191841836),(1283,7933005284632488460420),(1286,1148522370866495638),(1288,1107989974219931795),(1291,116011228913830),(1292,16980263069),(1293,1044947826982305928),(1295,112713432014995),(1296,1008927276904005728),(1299,117658549485654),(1304,116010759012502),(1307,572019281996005438),(1308,1144019321397624999),(1311,1116993323036344440),(1312,572008835561537558),(1318,140754468339869),(1320,32989040254996),(1326,135254830145686),(1327,454896551270432809),(1329,110511657296005),(1332,105007051849766),(1334,508960090515644448),(1337,34088551882790),(1338,9445881522749001547998),(1340,76171182117838041390874820),(1341,9408979023553701060770),(1342,454892702644117542),(1343,508960089106333764),(1344,32989040255012),(1352,9445818433865673605277),(1354,9445818464106941382829),(1357,30240126844950),(1371,122602056810528),(1375,14094073949),(1376,1044961022799282309),(1377,1080933737073991735),(1381,572010485164728400),(1387,88517196365904),(1388,4868332964281059952614886513688712),(1393,436896997308817439),(1394,1080917242319282206),(1396,74357830281905344559308966),(1397,14765162565),(1398,14430011540),(1401,9445818464106941358256),(1403,495452589698629654),(1406,572024230469492830),(1413,118210789040275),(1420,60480052568102),(1425,463922444504735782),(1426,8560329707621518287023),(1430,495452588557656105),(1437,67627347927110),(1442,9445818456958974943392),(1447,10738647173),(1450,9932873797),(1455,508946894630821896),(1459,9445818436615861977248),(1467,9445872513900143747260),(1473,77380661366797577248817318),(1474,108307264643080),(1487,463918595878494230),(1491,9445881521099733713007),(1496,117659959222405),(1504,1148550411634221218),(1506,1135039057156775977),(1509,238715522013962260),(1513,139100905914530),(1518,609136323133309965396133789758),(1520,9408947495606255190178),(1521,138550679625751),(1526,77380587633869427754893516),(1529,572004985123282975),(1531,9408663734191759048854),(1536,70125113953013925757911172),(1537,905311496569012357),(1546,1153060609606910013),(1552,508960089106317320),(1560,102266460979345),(1563,69825498669118),(1565,1139540462862303411),(1570,1144032512986611838),(1571,1116994974048518160),(1575,572010485097168925),(1582,75319768064036),(1583,124809201172684),(1586,463924642386993193),(1587,572017632325591071),(1588,7674777890300112208007),(1591,77380661434360918045065336),(1597,1148557009710989502),(1600,623996742056093830621481533600),(1604,9408965508355497582782),(1607,140204713017532),(1608,33853944744784538091667500),(1610,127008492937417),(1619,59380540940324),(1623,8032148671856153285989410246230045),(1625,141299458900022),(1630,17248010352),(1633,120960709066900),(1635,140204713033911),(1637,108312969494662),(1646,118203875909655),(1652,15100706952),(1656,8892375605650314944687),(1658,1153024870982221999),(1659,436900846203641888),(1660,968389382095954055),(1664,1139547059999326328),(1669,74960780054225079094665238),(1670,1026936177184374916),(1675,8412697197792869286036),(1677,121502545199136),(1678,139652338819167),(1679,132503634845858),(1680,122408425186410819356295234),(1681,1139543209158131872),(1682,1004364845820747808),(1690,486444291670548557),(1693,1040453574143320214),(1712,110513200824455),(1715,140202431144134),(1717,1076486768202145926),(1718,119859250946199),(1727,10738532485),(1730,12282232979),(1734,9445872513900143747292),(1744,631425591254555267487008948396),(1747,118209782030471),(1750,74357424376962982666748038),(1751,508963389319012425),(1755,9335178527112722612397),(1762,1144035815749066784),(1764,9445881521099197178046),(1765,17114833053),(1770,1144046262788145329),(1777,69824827285535),(1781,14765670533),(1786,140752589668560),(1787,91816133935174),(1795,9076883578784056991945),(1798,9445881521099398504670),(1809,122060220784775),(1810,463926291520200745),(1816,140200014823574),(1825,1108003719927685270),(1827,752157768928649289),(1828,14094540948),(1831,1148544913002610895),(1833,77380661380308926490812592),(1836,135254830145734),(1837,1108007568553951367),(1842,1108003719927357575),(1851,139102650998985),(1852,16980304029),(1854,436891499951816733),(1859,1153061706366836926),(1865,127008023060627),(1866,9445818463007429746864),(1875,995348850271715360),(1876,138553096519884),(1884,436900845800644625),(1892,127005875388591),(1903,53332622811168),(1905,4685896367176086364180),(1908,633902376145341804362129260566),(1909,140752589406384),(1910,252559716987521837668862312452),(1911,9076798001593970114583),(1921,1144037465621504206),(1924,140750240481425),(1927,633901773896658352167013810336),(1930,125908712800453),(1934,1135017066924613713),(1935,508967237542551600),(1940,454892702778335252),(1943,8744747577974843482260),(1945,118211661512887),(1952,14765596805),(1958,963883583378350217),(1960,118210252169382),(1965,463904850171043881),(1967,10738622600),(1974,105015642783906),(1976,463901001746030614),(1982,1035941177416278183),(1983,3726571094802407170065),(1984,486445391383273513),(1985,4685981954812607651913),(1990,10738704534),(1991,279807395833728110513388732462),(1994,105011884073051),(1996,572024229798355023),(2001,62129789599789),(2003,17614340000011127101951973209923690502),(2004,262474118076930293647676858374),(2005,127008492937366),(2007,67627347927078),(2014,628947897750361596845895303334),(2015,1116958684795887703),(2017,1116958684795379741),(2018,572010485164269597),(2024,896268008732377110),(2026,855787295105851537),(2031,1116958684124471319),(2034,9150233644884560715857),(2037,1044962118283944007),(2041,2576145827664243249198766473297964),(2052,1116992771199787031),(2054,9335169516062693638264),(2055,3910984495092619059228),(2056,3910993503941141241884),(2062,436889300593090577),(2074,2150098844208105591414070947512326),(2077,1080995317645164711),(2099,1040432130780577942),(2100,887264655956156457),(2106,454896551404675113),(2107,77380587633869427754893521),(2110,9445872513896586518693),(2120,124807321936022),(2122,130306893562061),(2123,1139543209158131857),(2128,1148557008704340130),(2143,62127776047141),(2159,123160269340877),(2163,571987392802971689),(2182,633902378470248623925200863415),(2187,77380144857966263838302384),(2188,1182078346348020445500741730946190732085747743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2507515 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e20e3c02b038d 0x72c11b42cf83a6 0xb8e04786e285a7 0x152c35285c90a01) (w 0x267c51b871d0222 0x11a17dc65106da 0x3e40024301806e 0x4b417c88d4860b)) (q (w 0x14d40a642f98222 0x53629081811ace 0x2fa0adc15b127d 0x16f451040bf8e6e) (w 0xc1e2678e4f0fb6 0x78c35f8ba71631 0xde436a8e310f4a 0x1ab45348c888617))) (q (q (w 0x7ac5968c650c9e 0x4a40ff8e30861b 0x8c0ad893c8253 0x84e732821282b7) (w 0x9242d181d31581 0xc1e183893e83a7 0x11a18ec03d0835 0x11e267800f1b4e)) (q (w 0x26c218fc2f91085 0x133c72d8e2302e2 0x15ec240911682e3 0x5c631c852302e2) (w 0xc0600784cf0601 0x78412f82e70561 0x8fc0b5820d0462 0x782158c2690402)))) (q (q (q (w 0xc8e11f816b041a 0x4b410b82011461 0x8fc173820e842f 0x35fc1634325857a) (w 0xc9e23d8f7c858f 0x1e9a196c4cf1b59 0x80415540398072 0xb940c282fc8673)) (q (w 0xa841084185891a 0xba4097843d0632 0xc6c319823e825f 0x7e412f42a1862a) (w 0x2fdc1be82e7062a 0xbf6275815a85cf 0xc66100824b047d 0xb4a042c0a70109))) (q (q (w 0x1da4002820d011e 0x80436186c505d2 0x2792053c2bf0252 0xfea016c02f005a) (w 0x1b0c11785db04d2 0x93412b86750d7e 0x29c15f81290402 0x8da017c3790da2)) (q (w 0x4943d740a78b06 0xafe36a8742845f 0xb4e10082490455 0x224150c2a102d5) (w 0x11cc1d3434183fe 0x7fc100851e8687 0x3db432089f30636 0x4b436d823d0732))))) (q (q (q (q (w 0xd3611e8a4c8693 0x29f4110806f0575 0xcf417780ef05be 0x6fc794821f067e) (w 0x1be16b82ff20ea 0x340de88a713c9 0x6f678a8cc2801b 0x4e00980190039)) (q (w 0xf2c11e81cb0051 0xa1200cc0930306 0x76044818303fe 0x238a014c27703c1) (w 0x24e1b083790a2e 0x2e0c4718be302bd 0x1be42bb847b07ee 0x24c6e4827d0d76))) (q (q (w 0x24e33380fd0aae 0x13820afc4cf1cc9 0x190c34f844d0896 0x13b4706857518be) (w 0x57c2f18b830d76 0x24c26783f901c2 0x4c5e086d10cce 0x391c718409390a2)) (q (w 0x155c19b88e30e2a 0x1a7a0afc0fd07b2 0x193c081803d03b6 0x18ec72484e10b3a) (w 0x3c541e98c65165a 0x390c28288e30036 0x2c0958047035e 0x24740af86d3099e)))) (q (q (q (w 0x3c00b894d0062 0x238a007c09312b2 0x2594005804710fe 0x17840708ea8802f) (w 0xc2a00dc0130cce 0x2c43f88e3025a 0x14844a6801b12b2 0x6e4b2891d0062)) (q (w 0x147c47180810659 0x1b4c4ac84010016 0x372435f87a48103 0x57e096866706f2) (w 0x42c416806f1299 0x12cc7278015017a 0x133c4b289050016 0x20b40768656802b))) (q (q (w 0x42c4a6806f1e52 0x2c16b8e431d52 0x542678965120a 0x199c070815f11c6) (w 0x56369801b0102 0x1b4c28283d318c9 0x44454d401b8b3e 0x133c0f5801b0103)) (q (w 0x1c9c33382108037 0x4b43d286bf00ee 0x1de36983791ea2 0x2f633684d50d41) (w 0x54a0afc4b31349 0x23c0f0415386aa 0x76e0f1823f0472 0x23c0d882971a19)))))) (q (q (q (q (q (w 0x41411c84cf0136 0x92c11e80650a26 0x2c2c19384d68443 0xdc04782ab000a) (w 0x7e45e98348852f 0x3db41c2907c8557 0xc6c7a882370d7e 0x1b6c20082970556)) (q (w 0x8f401d8d23025a 0x26c2a68060852f 0x20417142ab899e 0xa8c11b800503c6) (w 0x12745c28aec8103 0x254002880d01f2 0x247c040806d011e 0x239403283010556))) (q (q (w 0x2c11e8221052e 0x92c0fe8ae88443 0xa5e0db823883fb 0xd4c2b981891345) (w 0x19320c4c5d90382 0x268c3868455068e 0x70637984ad17da 0x1b4c2b787670745)) (q (w 0x16d454a82988577 0x21409942998cce 0xb740e7834b0986 0x15bc288839d0a36) (w 0xb1411780588267 0xe8216fc3790342 0x2bc1a543278342 0x6bc00f40af85c2)))) (q (q (q (w 0x7a16ec2dd073a 0x8f42558af30952 0xcde33386310496 0x14dc25a90950d3d) (w 0x1bec00f85c71a3e 0x1c5c170856f0d7a 0x199c318871304fa 0x314471427d8da2)) (q (w 0x7a062c97712b2 0x14bc00f42e184e2 0x37d413885970952 0x68416642718342) (w 0x2d1412d82e0859b 0x8e451c8eea84b7 0x92c11e8327059a 0x7360e682ac8473))) (q (q (w 0x16642cb852f0359 0x15c42b5801e835b 0x120aec15d035a 0x41201bc037011e) (w 0xda0d6c27504f6 0x35ac27f42ad85d2 0x1ca439586bd02aa 0x7c44c441558da6)) (q (w 0x2792170c3dd0232 0xb46108027004a 0x8c4276819c804b 0x9e3a08665041a) (w 0x298c7af853b0009 0x3f52016c09b032e 0x264082419d846a 0x33c3af4099846a))))) (q (q (q (q (w 0x33e4fd87bf067a 0x32c141844f097d 0xd2a06ac0a901aa 0x26c6b380c11436) (w 0x7a060c3ed04d2 0x1aec14c8427096a 0x18c439e856f1c1a 0x38407b801e8507)) (q (w 0x4ca07bc6670e7e 0x3063a083370182 0x199c1258af301ed 0xba07bc23d0e7e) (w 0xa661bc82011ea2 0xda408f86df1dd9 0x47e4d08557021e 0xa82038c3db00e1))) (q (q (w 0x8ac0ea805d00ce 0x80436885a30492 0x331c81d8e3080bb 0x1af41e9830c83ab) (w 0x44436985030a02 0x654055422b9ee2 0xc360cf88988157 0x1d040d0837f0265)) (q (w 0xb5c10f82ee8267 0x7ac089800c843f 0xb5c14e8f5b1ee2 0xd1e5a78058801b) (w 0x238a1a4c3791e11 0x6fc154435986f2 0x1dc7998cf88553 0x90203bc73f06f2)))) (q (q (q (w 0x133c3698e591cb6 0x294419d85a08483 0x392427080ed08aa 0x444114435b8a82) (w 0x664281824106bf 0x1bcc26786d306b6 0x5541af85028483 0x13fa0aac4cf0da6)) (q (w 0x1b4c73b81990086 0x106a021c511099e 0xf4503848b0112 0x165427082330642) (w 0xd2c1df8511099e 0x14141518a06807b 0x133c096809b0486 0x666299801e8113))) (q (q (w 0x140b98039028d 0x6142298549048a 0x16dc08481af1cb6 0xe626786d308e2) (w 0x1b4c72c830107f9 0x238c39b832e82e7 0x179c5754185899e 0x184c047853d14fe)) (q (w 0x3964180815f07a6 0x90449f896f123a 0x133c3698173030a 0x57e3eb82dd0026) (w 0x83411884ed0cf5 0x57c00541738026 0x66e0cd8ad882bf 0x1b1c28480e705d5))))))) (q (q (q (q (q (q (w 0x29d42d2837508fa 0x1bcc2ec873718f6 0x39e00984cf0da6 0x20441681b705dd) (w 0x1c4b2809b005a 0x267c54d81f1051a 0x10c4ac88e30222 0x14840b984cf1cb6)) (q (w 0x1f5c369815f14ba 0x1be42d28062800f 0x165401e8031140e 0x148402184ff000e) (w 0x133c369815f006a 0xd4c6f540078026 0xb626781cf1c9e 0xd841ca87c10695))) (q (q (w 0x13a44cf8081079a 0x238c2c98527054a 0x1f6c05f8c9503da 0x133c28181111c9e) (w 0x51c0cf818b0da6 0x1c0e78107011e 0x1a01ec007060e 0x2c3eb803d0182)) (q (w 0x281c50f85f4800f 0x4c2908181029a 0x1cfc0aa88e2807b 0x18e0098007081a) (w 0x84c00c8127140d 0x9340318a5d09fe 0x1c26786d317c2 0x3dc00340198026)))) (q (q (q (w 0x5ba00cc01900c7 0xf42e782e508be 0x13fc2d28a070be6 0x1b4c01885951cb6) (w 0xe4009840d099e 0x4c00c8007081a 0xc9a00cc7d700c6 0xd0c123845904fe)) (q (w 0x1c9437d820f017a 0x133c15d866d0b9a 0x1b4c72c8035081a 0xa0a01cc0130e7a) (w 0x6401c80130496 0x3dc44ac4007800e 0x140c08880e7030a 0x396c72c83fd000e))) (q (q (w 0x142a684cf0da6 0x1b4c2818e5b024e 0x2d540194019899e 0x25bc428849b14fe) (w 0xf4c016891d11c6 0x73c08386d31cb2 0xb449f8019192a 0x2f200cc7d70032)) (q (w 0x345a016c3fd0d32 0xb43338e4f01c2 0x15c39f8be10596 0x396c0938005020e) (w 0x1b4c36e8e590a06 0x4c00c8007099e 0x238c11589588033 0xce2a68004805b))))) (q (q (q (q (w 0x6452e8e5b024e 0x6600584cf0da6 0x1d9c471840d0fa9 0x9f201cc013099e) (w 0x97401681330e82 0x1c01c899f06c2 0x2c00c81b50222 0x62406940078fae)) (q (w 0xb608180aa8033 0x98c2a087370031 0x6600984cf0de6 0x51c01cc1070009) (w 0x2540cf803d8546 0x21441808eb91016 0x15bc2a58019127e 0x1c2ba8573003e))) (q (q (w 0x6242d281c080c7 0x98c2a08737017e 0x20600984cf0da6 0x62c0e480950079) (w 0x197c5088004807b 0x133c0848e488157 0x7b41868080817b 0x152c536859112de)) (q (w 0x1c2ba8573003e 0x41a44a640818802 0xb40de84e90676 0x20b4190802d8206) (w 0x214475c818d1016 0x15cc00f854b0032 0x18c00380810aea 0x15d42b9801f017a)))) (q (q (q (w 0xb400f4081800e 0x3c00b8958805b 0x15bc65e80150126 0x7c13188510d02) (w 0x1c4c00385750ae6 0x24fa007c0630102 0x15d42b9801f0032 0x3e003856f001e)) (q (w 0x5673c82931239 0x90c7a084fd0639 0x22404d88e300c2 0x5400c891d077e) (w 0x7c2b784cf0da6 0x3c00385750ae6 0x100c00240158026 0x133c3ed8e9306d6))) (q (q (w 0x90c0554061877e 0x21fc4718359025a 0x1b4c0308959002e 0xc44a68965002a) (w 0x7c00c800f123a 0x5e00385750ae6 0x1dc4ac801b11c5 0xc44a680170bc2)) (q (w 0x6400a800f123a 0x1c2ba8573003e 0x15cc00f80bd0026 0x178a003c0070aea) (w 0x28c436185090902 0x1b5c0968201057a 0x10f401b401587e6 0x5e1258201064a)))))) (q (q (q (q (q (w 0x294200cc74b0699 0x88200dc9e5201e 0x2f4a030c0130e96 0x52c311406383f2) (w 0x196c1eb8b3a80ef 0x404417a40819f32 0x4c00b409385e6 0x19c4072801e802f)) (q (w 0x2ae351869b0d76 0x1b4c1dd82630fa5 0x1f6c00240bd8026 0x241a05fc4cf01f2) (w 0x2382060c0e30216 0x216447240e190b2 0x18e405540e5929e 0x40ec39340ab9b1a))) (q (q (w 0x39e50683150d7e 0x2aa07bc23119e9 0x8f46c682470dea 0x2ae009874b0886) (w 0xfcc0028dd5059d 0xa1c26c843d0bb6 0x92436d85a30402 0x37ac18083048213)) (q (w 0x149c085c4cf09c6 0x25d44dc81888267 0x3ca44a5884f049e 0x255c02388e105ae) (w 0x3b407c80bf000a 0x149c26784e31bd6 0x52e099801312e6 0x138478a80b51c85)))) (q (q (q (w 0x26c435e86f51bd6 0x1d2c29386391b1a 0x1402380e0829b 0x138c6f580ed01f2) (w 0x5344a58527099e 0x3864b9814b0266 0xc12099c127006d 0x25ca0a5c301058a)) (q (w 0x1d5412d414d8356 0x38601180e082ab 0x91c31c8e951a01 0x2ae3a5823d0156) (w 0x4c18a80630731 0x23468080bc80c7 0x2f6009825e811b 0x2d9a0afc0130689))) (q (q (w 0x4c5e941738026 0x6160098c008303 0xec20d7c0131861 0x4c4c941b58026) (w 0x7060098bc0837b 0x3db20f8c0131521 0x4c691420f8026 0x88600986948427)) (q (w 0x4282115c0130b51 0x4c53d42318026 0x90600984428467 0x419a122c013212d) (w 0x4c090424d8026 0x96e00983128243 0x6ca10cc0130431 0x4c34441b38026))))) (q (q (q (q (w 0x97e009861284bb 0xb620f9c01303e5 0x4c04542638026 0x5e600981788117) (w 0x9a017c013005d 0x4c14d40278026 0x626009818884ff 0x452010c0130041)) (q (w 0x4c15841158026 0x5c600981708507 0xafa143c01305cd 0x4c14c428d8026) (w 0x4e00980888533 0x126c0708267109d 0x2264b6893d1236 0x2fe68b8deb017d))) (q (q (w 0x624069832f06a5 0x25d44dc86f3099e 0xda044c82b0112 0x2244b940e181f2) (w 0x15e08380568113 0x133c18082a30065 0x41e04480338136 0x19443cf84051011)) (q (w 0x272c4ab879f1fca 0x10c2a68975016a 0x213a021c96d099e 0x10c08340b5849e) (w 0x10e4b9893d0112 0x10a009c6db0025 0x78c1874043829a 0xb8c0228111046e)))) (q (q (q (w 0x97c6868aed088a 0x2ac4278d0106da 0x10c11e83010216 0x238405a84cf05ae) (w 0x2ca022c97312ae 0x4f411b81810082 0x2540d882630742 0x252a020c23d033e)) (q (w 0x2344b94089a0ea 0x1144ba80b38086 0x133c68080be808b 0x44415c884e816b) (w 0x3044ba80b51c86 0x10c267808d0f86 0x10c3a586d705ae 0x116470804512e6))) (q (q (w 0xd72046c0470a3d 0x390c4b980b59a02 0x93402186db099e 0x10e022812d011a) (w 0x10a022c1a102a9 0xbb44ba40338066 0x240a046c03312ae 0x4b40238243025e)) (q (w 0xcc021808d0db6 0x153448140338166 0xcc74983e1099e 0x4cc0a340338086) (w 0x65c021c1031f1a 0xcc73c8972811b 0x464089875e8067 0xce01180328167)))))))) (q (q (q (q (q (q (q (w 0x1fa05fc0711f51 0x1f4496407f8066 0x9242ed407d8066 0x18a060c5a30402) (w 0x3b22031c23d0e96 0x57c3358207131e 0xcc0d3892c820f 0x4032085c91b0936)) (q (w 0x25b2041c54b0106 0x3f0c415410b8216 0x28fc12641199b96 0x2a44ab8de311c2) (w 0x1a0c4ba817d00a6 0x40c6e583570a8a 0x6340c7882b1012 0x246c085818b109e))) (q (q (w 0x25b40198973125a 0x4ce1b683708217 0x24b40a6cfbf1481 0x13ea0aac84f06da) (w 0x25fc39081e31fd6 0x24b47df8269061e 0x42c427836d05ae 0x3efc4b681330066)) (q (w 0x4ce019884f125a 0x8ac64781ad03b9 0x31ea0afc6f304d2 0x2fb41c286b721be) (w 0x62637989b501a6 0x6220d3c62f04dd 0x67c40484a11d4e 0x25b401989730b02)))) (q (q (q (w 0x41dc26e841a8363 0xdec0c040d381a6 0x150422d8f0f1d0e 0x240c03380d31a02) (w 0x5147af8147019a 0x6c44b986f30062 0x4cc4ba89b90232 0x24b47df80310606)) (q (w 0xcc4b9810b0136 0xf1c0de879e819b 0x12841e9841b1012 0x26c2c884f90912) (w 0xb1c0c58fbf11c2 0x334069c09b11c2 0xcc085896d125a 0x2260188088819b))) (q (q (w 0x101208cc0cd0216 0xb1c0cf88090942 0x1f72099c9570ca2 0x21c24580f909a6) (w 0x252c4ab81330122 0x30a099c96d0062 0x16bc1f8820b0d86 0x48451f80f91206)) (q (w 0x3a9c061c6d91e82 0x62c0cf88090942 0x138a090c083058e 0x134c075825106a2) (w 0x96412680f905d2 0x2440438a3f0916 0x25cc4b681330242 0x25d44dc910c8243))))) (q (q (q (q (w 0x33408c88e10242 0x25cc2c0810b0062 0x29c11f40cd8066 0x7e409c8135142e) (w 0xe64470818100c6 0x5341b0836d04c6 0x18e427823d0e96 0x54c0f08bb105c5)) (q (w 0xad40e281e0814f 0x60c08280a70632 0x24b438980630136 0xcc055823d0e96) (w 0xad405a81e080c7 0x26c0c18e53020a 0x25d4110895702c2 0x8f40558fbf00c6))) (q (q (w 0x18e3a58033125a 0x213c055ceb91011 0x1f447080b5848a 0xcc49685551236) (w 0x13447e8810080fb 0x4062a683c7098e 0x58c26f84a518d1 0x3e400287330e1a)) (q (w 0x40451f814310fa 0x406019892d0426 0x95c1b982110629 0x134c07584e306a2) (w 0x4ec09c890305d2 0x65c0808091010e 0x129400441018426 0x10042f680c31a02)))) (q (q (q (w 0x9441a8835c8013 0x93417484d301d6 0x21c09d81391206 0x65c08080090122) (w 0x2244708213048a 0xcc496855500fa 0x1b54119827e80fb 0x8844ab81d70113)) (q (w 0x1d2c031807d12ea 0x1e4a03ec973019a 0x6b434d40cd832e 0x1cfc11e86671b42) (w 0x24b42ab8d0a8233 0xb441a441358066 0x238410d82868277 0x25cc088884f023a))) (q (q (w 0x5367ef892c828f 0x46c47041618066 0x25b4029895702c2 0x51c4ba8fbf1236) (w 0x2aa0c0c033125a 0x1d2c00c884f0082 0x4444b98fbf0302 0xcc496891b00fa)) (q (w 0x25b414589568157 0x7fc00e8283062a 0x3e408e890311c2 0xc41218143109e) (w 0x24b40a38fbf12ea 0x51e04d81110066 0x1f2055c07d0156 0x36da0a6c033029a)))))) (q (q (q (q (q (w 0x6061aa808310fa 0x25c41581df01a9 0x311c0c5818d010a 0x160475c85911012) (w 0x246c4b6849b125a 0x213c1aa82510066 0x255c12680830302 0xcc496897500a6)) (q (w 0x94c088891b12da 0x20e041891b12da 0x86c2af824d03a9 0x25cc0a688e10106) (w 0x20e055807d0222 0x25d42aa80b512e5 0xcc49680859236 0x1f4041816111c2))) (q (q (w 0x152c5918956812f 0x1afc0f187290e2e 0x1e9471886d506f2 0x58447080970e7e) (w 0xcc496891b0106 0x240a041c07d0222 0x30c04380978176 0x47447081331d4e)) (q (w 0x20240e4884f0942 0x444121879f04b2 0xcc49689750aaa 0x20c055807d12da) (w 0xc5410280968157 0x37141ae8241041e 0x724427811d11c2 0x25cc121879f04b2)))) (q (q (q (w 0x25e019892d0222 0x20e041807d0156 0x86c2af824d01cd 0x47447086d506f2) (w 0x24b44b989b9109e 0x1f401987130222 0x22480440ab8106 0x1cfc49689730442)) (q (w 0xcc03e80830156 0x15540b3859080fb 0x10cc0cd40838936 0xccc05e8d6d054e) (w 0x8d40ce80a9027a 0x592044c197012a 0x25d4019892d0aaa 0x14c08d89568157))) (q (q (w 0x25d42aa891b12da 0x346c12040b5925a 0x1d2c10980f70316 0x238405a855512e6) (w 0x25d403e833b0156 0x2b5a055c033125a 0x126c019892d0aaa 0x30ec2d740b59236)) (q (w 0x3cbc05680a9013a 0x2ee0be824d027a 0xe5c3628ec90475 0x2b401f820f09ce) (w 0x5f405d8a3f0d06 0x2d4041882b0206 0x2ac03e833b0a4e 0x14c4ab807f11c2))))) (q (q (q (q (w 0x25cc48d897512da 0x25b47c18033125a 0x246c4ba8033125a 0x2a4107839680a7) (w 0x14a054c2d10107 0x24b403f88e1010a 0x47409a40538066 0x42c110884f12ae)) (q (w 0x26e4637855f11c2 0xcec019892d12e6 0x14e029871300fa 0x89411181e503f5) (w 0x21636f807b056e 0x82434785291fe5 0x2ae15b84a1086a 0x51c01980d31259))) (q (q (w 0xcc0aa40ad80a6 0x25d40568053028e 0x48402940ad92da 0x2382056c0ad12ea) (w 0x24b44ba80ad17e6 0xc3a056c033109e 0x8dc1cc81e306c2 0x77413a827b0136)) (q (w 0x238464780310de6 0x25cc39b81630abe 0x238416b811d0376 0x1cdc41581630abe) (w 0xc44a580ad1b96 0x1f419d896112e6 0x213c019892d00a6 0x14c0a38062815b)))) (q (q (q (w 0x4242031c973015a 0x2470383890272 0x25c08086d901b6 0x1fc4708213048a) (w 0xcec0b189750aaa 0x14c496806300fa 0x25cc01980ad0e96 0x18ac7c089568013)) (q (w 0x18c0048c8f0442 0xcec4b9804d1296 0x26056805300fa 0x80418d82ad0541) (w 0xe2019c6d90496 0x50c1a0803981f2 0x14e3a0815c809b 0x2449e80b112e5))) (q (q (w 0x18e10684ec8013 0x260203ec125006d 0x14a03fc537096e 0xde402c40978342) (w 0x11a417a4059845e 0x8c00440ad85e2 0x8e018894c8013 0xa2478f40b5923a)) (q (w 0x1b6406040bb81ae 0xb5c0498f5a817b 0x3060ba882c8127 0x30e1ec8ee91315) (w 0x24ba069c6d70edd 0x2c44b240d58162 0x36e0d480d481af 0x39e469800711c9))))))) (q (q (q (q (q (q (w 0x3de4ad80071249 0x24ba07cc0171261 0x24c2080c977000e 0x1c429405b80b6) (w 0x86407c410b9082 0x1c4a040f98496 0x36c42141219242 0x33dc3de40db90a2)) (q (w 0x49673e8c4f1a42 0x7f430085330481 0x92c07185a30c72 0x11d477740e38dae) (w 0xfcc0f186a11536 0x4ce36b82270cd2 0x294209ac5410331 0x5b209cca81038e))) (q (q (w 0x1ac20a3c9fb1f1e 0x51c376871b01ba 0x51e06a892081bb 0x5363168d350d15) (w 0x51c00380b11281 0x1c49140b18202 0xec4694155929e 0xd601a884282bb)) (q (w 0x586495800712e1 0x249a01dc03b11ad 0xc0a341638652 0x79c7d7871a82cb) (w 0x1c48f41678cba 0x1c40e416d921a 0x2cc3ca4175905e 0x1d8c3c181388167)))) (q (q (q (w 0x268203bc4f100ee 0x43e2ab810f2232 0x1bc47b88cdd1659 0x3bac14f83268273) (w 0x22e11e87550116 0xb1419380290471 0x3f4014c23d0eaa 0x3f60ad89251256)) (q (w 0x13320c0c1ab11c5 0xf220ccc7190672 0x29ca022c0fd008a 0x54c421836d03b6) (w 0x235411e893f0e96 0x24d449d80170496 0x3f400380450242 0x6840cc40178012))) (q (q (w 0x4440a58140808b 0x684428836d133e 0x51c02281810356 0x502022c14701a2) (w 0x6840a582c5188a 0x51c003804501a3 0x72c00240458012 0x8340a8823707f2)) (q (w 0x9343618413006e 0x5415e8f51087a 0x1c100812d042e 0xbe417140158012) (w 0xe415588431a1a 0x5446a84cf0602 0x11409089350d02 0x5e0048017028e))))) (q (q (q (q (w 0x24fa045c1cd0115 0x56c49a893b01c6 0x15ea07ec045002e 0x73c0028e4304ba) (w 0x1b5c0e984cf0602 0x1c18f80fd0d02 0x1140ad8121126a 0xbf200bc009002e)) (q (w 0xa417e4045859a 0xc4b780170e26 0xc8a07ec009002e 0xb1467480390406) (w 0x2403c809b04d2 0x3f607e801705fa 0x13ac0c98045002d 0xcda022c0170012))) (q (q (w 0x22014c0290e7a 0x25c17e414b8716 0x18c1cd4097802e 0x18e3a081a1064e) (w 0xda477680710ffd 0x4744d080ef1536 0x14fc48888451042 0x7641b480be80e3)) (q (w 0x214448e899f1536 0x1c40e181111016 0xac6748141012a 0x2944540896501da) (w 0x68401380630676 0xa40a5809712de 0xbf407e8003008a 0x8fa013c009002e)))) (q (q (q (w 0x3ef423e8f4d164a 0x1b6410080bd05a6 0x22a014c5a30492 0xbf401380090006) (w 0x1e44b74045802e 0xc40048003008a 0xa2022c017004e 0x3840a2402980ba)) (q (w 0x19c2ef405d8282 0x1b4403240638406 0x4dc101806302d6 0x53c6fa40638072) (w 0x2032033c6d10ae2 0x19c48f897116be 0x134c271852f003e 0x1b401b8095076a))) (q (q (w 0x18c3068ce914f2 0xa40d0805d0582 0xc01880450116 0x2400b82fd09d6) (w 0x4c401385a30492 0x9e004801709d6 0xf8414a83c700d5 0xa6134809b07da)) (q (w 0x11609683390285 0x18e17880d905e5 0x1540da814f0585 0x3ec1e186b70d82) (w 0x24bc06082931432 0x149c07840558012 0x19e49880a50462 0x67c11a803f0195)))))) (q (q (q (q (q (w 0x390c4068c45012a 0x138c2938135093e 0x3c36b803915da 0x42c03384cf0602) (w 0x40400485c5004e 0x292007c00902da 0x57a01fc1970086 0x1a434081010e6e)) (q (w 0xc4014809b1262 0x2142007c009001e 0xbcc0158067823e 0x9c16b853f05e2) (w 0x19a015c91d0b8a 0x19e013853f004a 0x7041cc8be30451 0xcec033896f197a))) (q (q (w 0x25dc2e283030056 0x240078003123a 0x67c2ab810c8057 0x43a033c9d5032e) (w 0x412035c02705ae 0x19611e811900ca 0xcfc19e806b10a1 0xa02035c0090652)) (q (w 0x1ac17881b70132 0x9a403280cd105a 0xc01580310136 0x2416b800f09d6) (w 0x3e2e280270b02 0xc4bb802f11c5 0xae007800909d6 0x3e449881090029)))) (q (q (q (w 0x3c01580e70532 0xc2c5800f8012 0x46c47140158012 0x9c0018555002a) (w 0x56004800f0b8a 0x640cb8043125d 0x1f0c01c8d168057 0x133c18080e30266)) (q (w 0xac41680c10e96 0x2400a824b047a 0x3ae404487fa8057 0x5f40bd88410aba) (w 0x2434497854506ae 0x3c2e280270b02 0x10c0cb8103002a 0x1a34407402f832e))) (q (q (w 0x206c4148301007a 0x9c015802f0182 0xae004800f0b8a 0xac014826900a9) (w 0xa440e8402b802a 0x30dc2958391005f 0x319c7e2818d14e6 0x14fc486884106da)) (q (w 0x345a021c681004e 0x1d2c07187c30266 0xe4267823d0496 0x5401580430602) (w 0x29ca02ac5c5001e 0x39f41b68c67005e 0x15448e88510722 0xf4340853f189e))))) (q (q (q (q (w 0x10c0ac80270602 0x171400780150056 0x3c0748840805f 0x542e280270056) (w 0xbc00a890d1256 0x3f1457285928087 0x8b202ac4e30a4e 0x1560ac8055157e)) (q (w 0x133c1808039007a 0x1714013802f0086 0xae0158159001e 0x8f43a580a70209) (w 0x174c32c8fa6805f 0x319c08b80b700a2 0x8744208d1d06da 0x248c493892f005e))) (q (q (w 0xc4014809b04d2 0x14fc181802b0802 0x3c38985c5004e 0x23c2a7402b802a) (w 0x541258033050a 0x2240bd402f8402 0x15141ab87fb02fa 0x3040c5818f0206)) (q (w 0xbc49580e914da 0x243449788411a3a 0x1714013858111a6 0xac004800f0e26) (w 0x332c082402f802a 0x49c125823d006e 0x4d40748e4311be 0x39e427284e3102e)))) (q (q (q (w 0x11447188d11072 0x133c18080d30072 0x3c2e28027005e 0xa0c469400f8056) (w 0x3c01880290136 0x2564007c0150056 0xf645718850802b 0x240018015123a)) (q (w 0x267c1b080c28053 0x4441608977123a 0x9c0ad81a100ba 0x2418180030052) (w 0x33c85f82ee804f 0x2ec233855b05c2 0x126c01288410aa2 0x20740c58a2714da))) (q (q (w 0x5b401f8069014a 0x14fc013892701ee 0x52012c009001e 0x52a00ac0090006) (w 0x940ad81a100a6 0x1cc76f888e804f 0x155c571818d0dbe 0x58c0118851105a)) (q (w 0xc0668015004e 0x9404d82d70012 0xd841a78236802b 0x193c348872b055e) (w 0x1544067846d0c5a 0x149c2c7826b0a96 0x128449787370312 0xbbc3fd81b70386))))))))) (q (q (q (q (q (q (q (w 0x289c0d0819f05fe 0x1a0432a88410316 0xfc03480a5103a 0x3dc0aa859f082a) (w 0x26c00a8931124e 0x14fc16b80250062 0x17200ac009001e 0x50a011c2c700fa)) (q (w 0x61402640258072 0x2442013c09b056a 0x9dc2878105048e 0x38c40d2830b03c6) (w 0x5e41178037047a 0x1b5439f800f06f2 0x193c6fb83168053 0x2e7c57b854b0d56))) (q (q (w 0xa02015c3d91316 0x4f40fc819f0052 0xe401b81111c62 0x4a41ac822f0056) (w 0x64c4bb891d059a 0xc00a800f0262 0x60c14040298012 0x8c36a819f004e)) (q (w 0xa40c98977059a 0x5400780090006 0x4f4008854e804f 0x460818545032a) (w 0x2264027818b1a49 0x24c4004816d125e 0x1a400a88d30246 0x15e420d4029804e)))) (q (q (q (w 0x157c2f3402b87fe 0x3d04011819f0056 0x1a0401480cd078e 0x8bc03487e3006e) (w 0x24c4469812905be 0x560078015004e 0x540c98bf310a1 0x92013c0090006)) (q (w 0x60c00e82b5030a 0x25bc05c891d0136 0xb340ad855508ba 0x3c00180270262) (w 0x37200ec0150012 0x6c2cf814d1b5e 0xb5c147853f00ee 0x492012c65109e2))) (q (q (w 0x1e6405180250322 0x194424d84f11f46 0x9616b828f0a7e 0x18a43fd81110081) (w 0x644208d1d1d72 0x51c012892b0e96 0x249c00a8713121a 0x74497800f124a)) (q (w 0x18a40e180b28033 0x347417782ff022e 0x51c066881d1082 0x248c2cf828f082a) (w 0xb5c00c80310136 0x249c00a87130a7e 0x6600e800f124a 0x4449580e91039))))) (q (q (q (q (w 0x3ae43fd8245012a 0x3540a388411a3a 0x24bc00a8713121a 0x2400c8193003a) (w 0x153c7538f40804b 0x34743fd84a10f5a 0x62c0a3815d033e 0x64c01284010046)) (q (w 0x74492892f0032 0x3c00480150e26 0x8740f18074802b 0x10041b682fb14e6) (w 0x5200cc09b002a 0x1c0c0f9401d8556 0x3c5424481ed16ee 0x14642c7833102de))) (q (q (w 0x2bb4075852706a2 0x62c35c84e31a1a 0x9641968005012a 0x1bac171814300ba) (w 0x1574184871f0222 0x160416b800f06da 0x541808039099e 0x1fac04a86528047)) (q (w 0x54c244849d08ae 0x149c11e874b0b26 0x2bb4407803d00aa 0x214441f8e7909c6) (w 0x133c18080390046 0x2400a8007003a 0x9604680148047 0x164c24d806102c1)))) (q (q (q (w 0x1c27584e30a4e 0xc0401c8009099e 0xfc01e8101002a 0x13ac00e816d0602) (w 0x760118009002a 0x13ac00b80190069 0x6ac4164019802a 0x91c14b4023903e)) (q (w 0x24ec68682ef047a 0x17401c81a1126e 0x14fc267830105c6 0x1440f18111002a) (w 0xdb417d8a730612 0x13ac00b82d7051e 0x5401280230032 0xc0401c80da802f))) (q (q (w 0x5e00b801509d6 0x7400b80d10241 0x2400a800709d6 0x138c2ae8d1a802f) (w 0x39e401c803d1072 0x5c47284cf0602 0x238c0048015000e 0x49c0504019802e)) (q (w 0x68418082c500ba 0x5400b801911aa 0x4e00a8013002f 0x3c00983010a3d) (w 0x3c0a007c017002a 0xf1c7a0841b08ea 0x37a009c3ed192a 0xcf40a440158072)))))) (q (q (q (q (q (w 0x87c08989390dde 0xb5c1b6829d0612 0x4ba00bc00f0a7e 0x3c04880051d26) (w 0x3a4c00240198db6 0x93c421401d8122 0x24090893511aa 0x40c1954025801e)) (q (w 0x5c4104027832e 0x1524712803b108a 0x138c5768515076a 0x1c30b8401001e) (w 0x24a014c4cf0012 0x3052015c00f002e 0x40d431580c51966 0x235c40b81bf194e))) (q (q (w 0x24003800f0a7e 0x22140158844805f 0x12401480ed005e 0x59c01885870756) (w 0x14042a58007001e 0x9c00483ef0256 0x221407340298d02 0x3c275802902aa)) (q (w 0x208a014c0310012 0x256c46c8017004e 0x152c2c38029108e 0x1c1f7812b0a02) (w 0x1bc446b40278012 0x208a014c00f1c4a 0x211c46c802b802e 0x138c07680e50052)))) (q (q (q (w 0xed42678f0304b6 0x9cc20f841d08ea 0x161c0188027043a 0x21c1f785010a96) (w 0x1c20086dd0256 0x2112013c009001e 0x3c7ad888506da 0xed401c8aec8053)) (q (w 0xc401488d71c4a 0x4e4007402f801e 0x254c54040338ca2 0x39c00681eb0372) (w 0x13ac01789690216 0xbe004800f000e 0x188c09f826518b9 0x24e40028a8101ea))) (q (q (w 0x44408981971806 0x439c314882300a2 0x157408b801706da 0x211c4ad88d912a2) (w 0x14fc0128027005e 0x24007800709d6 0x740098004804f 0x1c0138e9307c2)) (q (w 0x1c06240138012 0x4c0d58009001e 0x152c3608bdc803b 0x78c0888d3b1396) (w 0xfb436b8a73133e 0x4c00e81ab0f0a 0x160405880130302 0x4e00484eb0026))))) (q (q (q (q (w 0x11c121801900bd 0x4c0968303099e 0x1ae407f8b768027 0xe419680050d66) (w 0xa4088817100ae 0x24003800f1ee2 0x1f0c2678a190356 0xaa00cc0130e96)) (q (w 0x286400c884712a2 0x3c00380c5099e 0x6e417740198012 0x42c14e800d06d2) (w 0x4047ad8e7902ea 0x14fc00c896912b6 0x24007800709d6 0xcc561400d85ae))) (q (q (w 0x211a00cc00f1eb6 0x9e473c80190056 0x13ac06281ab004a 0x2400780070026) (w 0x29b40584019801a 0x247c275818702fe 0x3d6c0098009000e 0x25c47b8810b001e)) (q (w 0x13ac006801912b6 0x36004800f000e 0xb5427180ed1795 0x39e440b8fc50a4e) (w 0x2394007853f099e 0x59c46d8009000e 0x94040855d022e 0x3c275818111c6)))) (q (q (q (w 0x2344004800711ca 0x3441c88d90026 0x390c06f8faa801b 0x133c3ed80390dae) (w 0x39e4037880e8033 0x15c4248851108a 0x49c4cf800506da 0x76007853f0222)) (q (w 0x3400480070031 0x6fc10f880e8033 0x9e442888451cf2 0x1a041b681e900ae) (w 0x744cf8a9b000a 0x14fc00c8111024e 0x133c3ed800f0026 0x2ada00ec581001a))) (q (q (w 0x4d41f9843911ba 0x40473c84e30a4e 0x2400384eb003a 0x3426787db0072) (w 0x2740168022803b 0x21443ec8537002e 0x6ac06b801f027e 0x3eac00c85690342)) (q (w 0x1b5c00780131c86 0x3426787db0072 0x7427580090162 0x267c0d587848027) (w 0x2c40098111063e 0x4e00e800909d6 0x267c089862500c5 0xdb414e81170036))))))) (q (q (q (q (q (q (w 0x3c87382d7002e 0x149c7e28838802f 0x1f6c40b803909c6 0x238c46a84cf1cf2) (w 0x1c472800d0302 0x52006c0130012 0x133c3eb80471c86 0x34003812d0db6)) (q (w 0x1c6401c40078012 0x4b400381a10282 0x68c4204007801a 0x5a006c0070012) (w 0x4e004800702c6 0x2a044f280ad0c49 0x155c1b486df03f6 0x3c29f89a103b2))) (q (q (w 0xb5c004800702c6 0x5402d892e802b 0x3c003829d0026 0x64c00682d70012) (w 0x32009c0070012 0x56003814717e6 0x1df4405854b0109 0x9f4057896f00fe)) (q (w 0x7640f783610262 0x64c0b1800f1342 0x14c48e8741000e 0xe2c00680090342) (w 0x56c0a38165002a 0x2400381930026 0xee402580f28027 0x23c417b86af05b6)))) (q (q (q (w 0x5600781bf14be 0x3468e8eb90ff5 0x24389815d048a 0x56c49780130606) (w 0x1c03480071256 0x1e2c34281f6802f 0x1aa43ca8afd0e36 0xc0c7948bcb11d2)) (q (w 0x6600781bf0026 0x69a00dc19f0565 0x2ac15b809f02d2 0x3b400d87fb086a) (w 0x157405b836f0032 0x249c009853f022e 0x34003800f037e 0x5f406480828033))) (q (q (w 0x1fec0ca83570022 0x1b74018890d018e 0x2400786810026 0x1c49785450206) (w 0x65c1ab84068023 0x24bc08185450022 0x32008c681000e 0x1c018890d01d2)) (q (w 0x7400c8254803b 0x24bc0048011103a 0x5c02d800702b6 0x1c4978009001e) (w 0xcd2008c00701aa 0x5dc188815709a6 0xb440548397022a 0x41c6788eb91016))))) (q (q (q (q (w 0x17942d1875b001a 0x155405c81310db2 0x19c0f88cbd0e7e 0x4c00380b512de) (w 0x40c00480110006 0x5e003815b0b4e 0x1b7405a80c71015 0x240088003001e)) (q (w 0x6c00940198b4e 0x5e00b80190206 0x65c0a08d850f21 0x4c0818303123a) (w 0x6e00480110006 0x2b2c2968f95072d 0xedc1ea82150676 0x407403d8015197a))) (q (q (w 0x253478e806703e2 0x4c29f896f1016 0x1004007801104da 0x2400880030036) (w 0x413081f4803b 0x251c1cb800d041e 0x542aa80b90676 0x25bc4a68cbd05a2)) (q (w 0x44001800f0606 0x6cc00d81950012 0xa3200ec013003a 0x740ad401f83c6) (w 0x253200ec017000e 0x3c5e2880b1efe 0x29f2012c6810047 0xabc0d782c9003e)))) (q (q (q (w 0x543ab833b1902 0x4c36e894d0366 0x6540048011001e 0x74340801b004a) (w 0x240088003002e 0x35840488004802b 0x302002cd85058e 0x560048007002a)) (q (w 0x5600a80210025 0x5400480070181 0x5a464888e8802b 0x14a424882a9067e) (w 0x155c2c685911dbe 0x62c0cf800d1016 0x14fc05a891d000a 0x54001800f0026))) (q (q (w 0xa0200bc0090022 0x4c48e8005033e 0x1a0400480110006 0x5e003815b002e) (w 0x4400dc5570019 0x32ba00ec00702b6 0xc0c29f818d0002 0x34008800f0026)) (q (w 0x32f409d40018172 0x202c000896f12ee 0x54001801d0ac6 0x4c00b801102b6) (w 0x6004800702c6 0x32007c0190045 0x56c00a8a6d031a 0x6c00b8001000e)))))) (q (q (q (w 0x6003815b0022 0x4c48e81a10009 0x400480110006 0x3b41b08ee2800b) (w 0x1e0098141068e 0x44438a87ab09e9 0x1c02c8976801b 0x240088003169e)) (q (w 0x400981a11b0a 0x5cc2a5833b001a 0x68413882c71b0a 0x4c181896f0eaa) (w 0x4400480010006 0x3614205800e800f 0xc00981a1058e 0x4400480050002))) (w 0x580070d02 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h12 h28 h44 h52 h58 h59 h62 h64 h76 h79 h92 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1818,Z2688⟩,⟨⟨(R u76 Z172 76),Z4007,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1112 85),(R u101 Z1998 101),Z2859⟩,⟨⟨(R u76 Z497 76),Z4096,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1340 u92 92) u122 122),(R Z2218 u108 108),Z3193⟩,⟨Z731,(R Z1605 u79 79),Z2435,Z3471⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1870 u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z264,Z4026,Z264,Z264⟩,(R u85 Z1166 85),Z2031,Z2910⟩,⟨⟨(R Z533 u12 12),Z4124,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1447,(R u101 Z2320 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u96 (R u76 Z822 76) 96),(R u96 (R Z1658 u92 92) 96),Z2511,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3971 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u92 92),(R u37 Z1907 37),Z2794⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1216 96),Z2059,(R u121 Z2942 121)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z4140,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R (R Z1524 u32 32) u62 62),(R u106 Z2372 106),(R u96 Z3300 96)⟩,⟨Z899,Z1750,(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z1958,Z2829⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z683,Z4156,Z683,Z683⟩,Z1553,Z2398,Z3322⟩,⟨Z934,Z1785,Z2645,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3915,(R u1 Z11 1),(R u1 Z11 1)⟩,Z981,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2692⟩,⟨⟨Z177,Z4012,Z177,Z177⟩,(R u21 Z1131 21),Z2011,Z2875⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z4101,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2222,(R Z3205 u122 122)⟩,⟨(R Z747 u143 143),(R u96 Z1640 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3957,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,(R u85 Z1170 85),Z2045,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z546 76),Z4128,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1462 21),Z2333,Z3260⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2560,Z3610⟩⟩,⟨⟨⟨Z88,(R Z3975 u79 79),Z88,Z88⟩,(R u21 Z1057 21),(R u37 Z1913 37),Z2802⟩,⟨⟨Z391,(R Z4048 u62 62),Z391,Z391⟩,(R u96 Z1222 96),(R u57 Z2076 57),(R u121 Z3026 121)⟩,⟨⟨Z621,Z4144,Z621,Z621⟩,Z1533,Z2379,Z3304⟩,⟨Z920,Z1754,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2838⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z690,Z4160,Z690,Z690⟩,Z1570,Z2409,Z3328⟩,⟨Z944,Z1797,Z2676,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3942,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,Z1854,Z2696⟩,⟨⟨(R u76 Z182 76),Z4016,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1142 21),Z2020,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,Z1378,(R u37 Z2287 37),(R Z3210 u122 122)⟩,⟨Z792,(R u96 Z1647 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3517⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3961 u79 79),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1028,(R u101 Z1894 101),Z2769⟩,⟨⟨(R Z296 u69 69),Z4034,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1189,Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,(R u85 Z1481 85),Z2358,Z3291⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3979 u62 62) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2811⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u96 Z1228 96),(R u121 (R u106 Z2096 106) 121),(R u121 Z3036 121)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4148,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R u96 Z1539 96),Z2386,(R u96 Z3308 96)⟩,⟨Z924,Z1761,Z2627,Z3774⟩⟩,⟨⟨⟨Z148,Z3999,Z148,Z148⟩,(R u85 Z1103 85),(R Z1983 u167 167),Z2842⟩,⟨⟨Z476,Z4086,Z476,Z476⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,(R u57 Z3124 57)⟩,⟨⟨Z698,Z4164,Z698,Z698⟩,(R Z1574 u32 32),Z2416,Z3412⟩,⟨Z956,Z1801,Z2680,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R Z1865 u108 108),Z2700⟩,⟨⟨Z186,Z4021,Z186,Z186⟩,(R u85 Z1156 85),Z2027,Z2906⟩,⟨⟨Z529,Z4110,Z529,Z529⟩,(R Z1390 u92 92),(R u101 Z2311 101),Z3231⟩,⟨(R u76 Z816 76),(R u96 (R Z1654 u92 92) 96),(R Z2486 u108 108),Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3965 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1037 u92 92),(R u101 Z1901 101),Z2790⟩,⟨⟨Z336,Z4040,Z336,Z336⟩,(R Z1203 u32 32),Z2053,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z596 76),Z4136,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1496,(R u106 Z2367 106),Z3296⟩,⟨Z894,Z1728,Z2586,Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),Z2815⟩,⟨⟨(R u1 Z408 1),Z4058,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z671,(R Z4152 u62 62),Z671,Z671⟩,Z1544,Z2390,Z3317⟩,⟨Z929,Z1773,Z2641,Z3820⟩⟩,⟨⟨⟨Z157,Z4003,Z157,Z157⟩,(R u85 Z1108 85),(R u101 Z1988 101),Z2854⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4090,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z719,(R u96 Z1586 96),(R Z2431 u79 79),Z3430⟩,⟨Z967,Z1811,Z2684,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3912,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1825,Z2689⟩,⟨⟨Z174,Z4008,Z174,Z174⟩,Z1128,(R u101 Z1999 101),Z2862⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4098,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,Z1341,(R Z2219 u108 108),Z3198⟩,⟨Z734,(R u96 Z1634 96),Z2437,Z3488⟩⟩,⟨⟨⟨Z35,Z3954,Z35,Z35⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z270 u5 5),Z4027,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1167 85),Z2042,Z2911⟩,⟨⟨(R Z534 u12 12),Z4125,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u21 Z1449 21),(R u101 Z2322 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u96 Z823 96),Z1659,(R u121 Z2516 121),Z3601⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3972 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1908 37),Z2795⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4045,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u96 Z1217 96),Z2060,(R u121 Z2943 121)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4141,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u96 Z1527 96),(R u106 Z2373 106),Z3301⟩,⟨Z901,Z1751,(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),(R u37 Z1959 37),Z2830⟩,⟨⟨(R u65 Z440 65),(R Z4063 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z684,Z4157,Z684,Z684⟩,Z1565,Z2399,Z3323⟩,⟨Z936,Z1787,Z2646,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3916 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2693⟩,⟨⟨(R u76 Z178 76),(R Z4013 u62 62),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1133 21),Z2016,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z503 106),Z4102,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,(R Z3206 u122 122)⟩,⟨Z777,(R u96 Z1641 96),(R (R Z2457 u44 44) u176 176),Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u101 Z1890 101),Z2753⟩,⟨⟨Z288,Z4031,Z288,Z288⟩,(R u85 Z1171 85),Z2046,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z547 76),Z4129,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1470 u157 157),Z2344,Z3261⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3612⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3976 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2803⟩,⟨⟨Z400,Z4049,Z400,Z400⟩,(R u96 Z1223 96),(R u57 Z2080 57),(R u121 Z3027 121)⟩,⟨⟨(R Z644 u5 5),Z4145,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1536,Z2382,(R u96 Z3305 96)⟩,⟨Z921,(R u106 Z1755 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2839⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,Z1282,Z2170,Z3105⟩,⟨⟨(R Z692 u142 142),Z4161,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1571,Z2411,Z3351⟩,⟨Z945,Z1798,Z2677,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3943,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,Z1856,Z2697⟩,⟨⟨Z183,Z4017,Z183,Z183⟩,(R u21 Z1143 21),Z2022,Z2886⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1384,(R Z2299 u173 173),Z3211⟩,⟨(R (R Z798 u12 12) u32 32),(R u96 Z1648 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3962 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1031,(R u101 Z1895 101),(R Z2774 u62 62)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1194,Z2050,(R u121 Z2935 121)⟩,⟨⟨(R Z564 u79 79),Z4133,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1487 85),(R u106 Z2361 106),Z3292⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),Z2579,Z3641⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1936 101),Z2812⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,Z1231,(R u121 (R u106 Z2100 106) 121),(R u121 Z3037 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4149,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u96 Z1540 96),Z2387,(R u96 Z3309 96)⟩,⟨Z925,Z1765,Z2629,Z3810⟩⟩,⟨⟨⟨Z151,Z4000,Z151,Z151⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z2849⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4087,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z713,(R Z4165 u62 62),Z713,Z713⟩,(R u96 Z1580 96),Z2420,Z3415⟩,⟨Z957,Z1808,Z2681,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,(R Z1866 u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z187 76),Z4022,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1157 85),Z2028,Z2907⟩,⟨⟨Z530,Z4111,Z530,Z530⟩,(R Z1391 u92 92),(R u101 Z2313 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u96 Z817 96),(R u96 (R Z1655 u92 92) 96),(R Z2487 u108 108),Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3967 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,(R u101 (R Z1904 u69 69) 101),Z2791⟩,⟨⟨Z345,Z4041,Z345,Z345⟩,(R Z1206 u32 32),Z2054,(R u121 Z2939 121)⟩,⟨⟨(R u76 Z602 76),Z4137,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1500,(R u106 Z2368 106),(R u96 Z3297 96)⟩,⟨Z896,(R Z1734 u42 42),(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u101 Z1940 101),Z2823⟩,⟨⟨(R u1 Z414 1),Z4059,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R u106 Z2150 106),(R u121 Z3041 121)⟩,⟨⟨Z672,Z4153,Z672,Z672⟩,Z1545,Z2391,Z3318⟩,⟨Z930,Z1774,Z2642,Z3821⟩⟩,⟨⟨⟨Z160,Z4004,Z160,Z160⟩,(R u85 Z1109 85),(R u101 Z1995 101),Z2855⟩,⟨⟨(R u106 Z492 106),Z4092,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2196 u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z720,(R u96 Z1588 96),(R Z2432 u79 79),Z3446⟩,⟨Z968,Z1813,Z2685,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3913,(R u1 Z6 1),(R u1 Z6 1)⟩,Z979,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2690⟩,⟨⟨(R u76 Z175 76),Z4009,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1129,(R u101 Z2000 101),Z2863⟩,⟨⟨(R u76 Z499 76),(R Z4099 u62 62),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1358,(R Z2220 u108 108),Z3200⟩,⟨Z736,(R u96 Z1635 96),Z2444,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,(R u85 Z1168 85),Z2043,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z541 76),Z4126,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u21 Z1452 21),Z2325,Z3258⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),Z2537,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3973 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1045 21),(R u37 Z1910 37),Z2796⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u96 Z1219 96),Z2061,(R u121 Z2944 121)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z4142,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u96 Z1529 96),(R u106 Z2374 106),Z3302⟩,⟨Z903,(R u106 Z1752 106),Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2832⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z686,(R Z4158 u62 62),Z686,Z686⟩,Z1566,Z2401,Z3325⟩,⟨Z941,Z1788,Z2674,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3917,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,Z1847,Z2694⟩,⟨⟨Z180,(R Z4014 u62 62),Z180,Z180⟩,(R u21 Z1140 21),Z2017,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z504 106),Z4104,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R Z3207 u122 122)⟩,⟨Z781,(R u96 Z1642 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3959 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1022,(R u101 Z1891 101),Z2765⟩,⟨⟨Z290,(R Z4032 u62 62),Z290,Z290⟩,Z1180,Z2047,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z548 76),Z4130,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u85 Z1475 85),(R (R Z2354 u42 42) u62 62),Z3262⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3977 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1933 101),Z2804⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,(R u96 Z1225 96),(R Z2086 u42 42),(R u121 Z3028 121)⟩,⟨⟨Z651,(R Z4146 u62 62),Z651,Z651⟩,(R u96 Z1537 96),Z2383,(R u96 Z3306 96)⟩,⟨Z922,(R u106 Z1756 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2840⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,Z1288,Z2183,(R u57 Z3117 57)⟩,⟨⟨(R Z694 u142 142),Z4162,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1572,Z2413,Z3359⟩,⟨Z946,Z1799,Z2678,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1857,Z2698⟩,⟨⟨(R u76 Z184 76),Z4018,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),Z2023,Z2889⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,(R Z1388 u92 92),(R u101 Z2304 101),Z3225⟩,⟨(R u76 Z814 76),(R u96 Z1652 96),(R Z2482 u108 108),Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3963 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,(R u101 Z1896 101),(R Z2777 u62 62)⟩,⟨⟨Z332,Z4037,Z332,Z332⟩,Z1195,Z2051,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z592 76),Z4134,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u85 Z1490 85),(R u106 Z2362 106),Z3293⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,Z2580,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3981,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u101 Z1937 101),Z2813⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,Z1235,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨(R Z669 u69 69),Z4150,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1541 96),Z2388,(R u96 Z3310 96)⟩,⟨Z927,Z1770,Z2630,Z3816⟩⟩,⟨⟨⟨Z153,Z4001,Z153,Z153⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z2850⟩,⟨⟨(R u76 Z486 76),Z4088,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨Z715,Z4166,Z715,Z715⟩,(R u96 Z1583 96),Z2425,Z3424⟩,⟨Z959,Z1809,Z2682,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,(R Z1868 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z190,Z4024,Z190,Z190⟩,(R u85 Z1158 85),Z2029,Z2908⟩,⟨⟨Z531,(R Z4112 u62 62),Z531,Z531⟩,(R Z1392 u92 92),(R u101 Z2316 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u96 Z819 96),(R u96 Z1656 96),Z2488,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3968 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1039 u92 92),Z1905,Z2792⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4042,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u96 Z1213 96),Z2056,(R u121 Z2940 121)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4138,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1506,Z2369,Z3298⟩,⟨Z897,(R Z1737 u42 42),(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3985,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z2824⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1248 57),(R u106 Z2152 106),Z3052⟩,⟨⟨Z674,Z4154,Z674,Z674⟩,Z1546,Z2392,Z3319⟩,⟨Z932,Z1775,Z2643,Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4005,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1110 85),(R u101 Z1996 101),Z2856⟩,⟨⟨(R u106 Z495 106),Z4094,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1338 u92 92) u122 122),Z2214,Z3155⟩,⟨Z723,Z1592,(R Z2433 u79 79),Z3469⟩,⟨Z969,Z1814,Z2686,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3914,(R u1 Z7 1),(R u1 Z7 1)⟩,Z980,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2691⟩,⟨⟨(R u76 Z176 76),Z4010,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u21 Z1130 21),Z2009,Z2869⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z4100 u62 62),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3204⟩,⟨Z743,(R u96 Z1636 96),Z2450,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z285,Z4029,Z285,Z285⟩,(R u85 Z1169 85),Z2044,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z542 76),Z4127,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1458 21),Z2329,Z3259⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2541,Z3606⟩⟩,⟨⟨⟨Z87,(R Z3974 u79 79),Z87,Z87⟩,(R u21 Z1053 21),(R u37 Z1911 37),Z2797⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,Z1221,Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z4143,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R u96 Z1530 96),Z2375,(R u96 Z3303 96)⟩,⟨Z906,(R u106 Z1753 106),Z2610,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2837⟩,⟨⟨(R u65 Z446 65),Z4079,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R (R u106 Z2168 106) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z687,(R Z4159 u62 62),Z687,Z687⟩,Z1569,Z2402,Z3327⟩,⟨Z943,Z1796,Z2675,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3940 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z984,Z1848,Z2695⟩,⟨⟨(R u76 Z181 76),Z4015,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1141 21),Z2019,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u106 Z505 106),Z4105,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2284 37),(R Z3209 u122 122)⟩,⟨Z786,(R u96 Z1646 96),(R (R Z2459 u64 64) u176 176),Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u101 Z1892 101),Z2766⟩,⟨⟨(R Z295 u69 69),Z4033,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1182,Z2048,(R u57 Z2928 57)⟩,⟨⟨Z554,(R Z4131 u62 62),Z554,Z554⟩,(R u85 Z1478 85),(R u106 Z2356 106),Z3263⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3978 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u101 Z1934 101),Z2806⟩,⟨⟨Z402,Z4052,Z402,Z402⟩,(R u96 Z1226 96),(R u121 (R u106 Z2093 106) 121),(R u121 Z3029 121)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4147,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R u96 Z1538 96),Z2385,Z3307⟩,⟨Z923,(R u106 Z1758 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨Z147,Z3998,Z147,Z147⟩,(R Z1102 u150 150),(R u37 Z1974 37),Z2841⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,Z1305,Z2185,(R u57 Z3118 57)⟩,⟨⟨(R Z695 u142 142),(R Z4163 u62 62),(R Z695 u142 142),(R Z695 u142 142)⟩,Z1573,Z2414,Z3372⟩,⟨Z954,Z1800,Z2679,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,Z1860,Z2699⟩,⟨⟨(R u76 Z185 76),Z4020,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1154 u151 151),Z2025,Z2898⟩,⟨⟨Z528,Z4109,Z528,Z528⟩,(R Z1389 u92 92),(R u101 Z2310 101),Z3227⟩,⟨(R u96 (R u76 Z815 76) 96),(R u96 (R Z1653 u92 92) 96),(R Z2484 u108 108),Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3964 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1036 u92 92),(R u101 Z1898 101),(R Z2778 u62 62)⟩,⟨⟨Z333,Z4038,Z333,Z333⟩,Z1201,Z2052,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z593 76),Z4135,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u85 Z1493 85),(R u106 Z2366 106),(R u96 Z3294 96)⟩,⟨Z883,Z1724,Z2583,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z2814⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,(R u57 Z1239 57),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4151,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u96 Z1542 96),Z2389,Z3311⟩,⟨Z928,Z1771,Z2639,Z3817⟩⟩,⟨⟨⟨Z154,Z4002,Z154,Z154⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z2852⟩,⟨⟨(R u76 Z488 76),Z4089,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨Z718,(R Z4167 u62 62),Z718,Z718⟩,(R u96 Z1584 96),(R Z2430 u79 79),Z3427⟩,⟨Z962,Z1810,Z2683,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1869 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z261,Z4025,Z261,Z261⟩,(R u85 Z1159 85),Z2030,Z2909⟩,⟨⟨Z532,Z4113,Z532,Z532⟩,Z1393,(R u101 Z2317 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u96 (R u76 Z820 76) 96),(R u96 (R Z1657 u92 92) 96),(R u57 Z2490 57),Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3969 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1040 u92 92),(R u37 Z1906 37),Z2793⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4043,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1215,Z2058,(R u121 Z2941 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4139 u62 62),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1517,Z2371,(R u96 Z3299 96)⟩,⟨Z898,(R u106 Z1749 106),(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3986,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1957,Z2826⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R u106 Z2161 106),Z3083⟩,⟨⟨Z677,Z4155,Z677,Z677⟩,Z1551,Z2394,Z3321⟩,⟨Z933,Z1782,Z2644,Z3824⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4006,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1111 85),(R u101 Z1997 101),Z2858⟩,⟨⟨(R u76 Z496 76),Z4095,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1339 u122 122),(R Z2217 u108 108),Z3188⟩,⟨Z730,Z1597,(R Z2434 u79 79),Z3470⟩,⟨Z970,Z1817,Z2687,Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
