import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2676202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2031779) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 118210990497927) (lf 2072701)) (node (node (lf 92919001325703) (lf 15033262176) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 53331750412361) (lf 3391773)) (node (lf 10537345173) (lf 101167217803412) (lf 15101304989) (lf 3293515)) (node (lf 121508719730843) (lf 139100905971869) (lf 196819158614054) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 1368103) (lf 1044949476249747592) (lf 210014908956734)) (node (lf 7379454317793297612932) (lf 91277957943850287122137102) (lf 15101206729) (lf 3260715)) (node (lf 10256777027746147745798) (lf 136902151184553) (lf 12913153249393756520526) (lf 3375457)) (node (lf 855771900466610318) (lf 1581121) (lf 1007723) (lf 92369177608216))) (node (node (node (lf 7231862348606289805445) (lf 12885778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732491784) (lf 5436448837) (lf 3195139)) (node (lf 82209907429036952849072136) (lf 97318524493969) (lf 1540282755446358038) (lf 3408183)) (node (lf 1261025489527668744) (lf 35738222026805) (lf 1585320401457250336) (lf 3457383)) (node (lf 53330676293649) (lf 9445602264933327044768) (lf 909359) (lf 98966515908636))) (node (node (node (lf 22541129293831) (lf 16912449603) (lf 22541129293831) (lf 22541129293831)) (lf 1532077) (lf 5436465223) (lf 3227913)) (node (lf 15944596496403) (lf 3959857203) (lf 53332555816989) (lf 3260741)) (node (lf 12550643867) (lf 95509714830349899919622172) (lf 1603336999258325028) (lf 3391869)) (node (lf 123705863938193) (lf 13490495621) (lf 1007667) (lf 12885426211)))) (node (node (node (node (lf 1106053) (lf 105564391079976) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 963883583311200390) (lf 14020088513050138345532)) (node (node (lf 92918464454789) (lf 15772450916) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 12396576851988690042896) (lf 3244321)) (node (lf 10537312389) (lf 4228177943) (lf 16980353229) (lf 3359063)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 15638241449) (lf 9664225296))) (node (node (node (lf 4630683653) (lf 123157382692916) (lf 4630683653) (lf 4630683653)) (lf 335911) (lf 12175328519692063703106) (lf 141304224751841)) (node (lf 918828891648401540) (lf 12819226791) (lf 6107619411) (lf 3178801)) (node (lf 14429659287) (lf 1116998273120764072) (lf 15101321431) (lf 3490145)) (node (lf 999903581619536014) (lf 1441187619047604256) (lf 68726792429645) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 13422362691) (lf 4764803079) (lf 4764803079)) (lf 128104447385737) (lf 6241755205) (lf 3293443)) (node (lf 7674638247921714299016) (lf 11879702673) (lf 122060220711062) (lf 3522871)) (node (lf 88520954929289) (lf 68723570860085) (lf 1153045214564942032) (lf 3309933)) (node (lf 12953329821) (lf 581699) (lf 15906709681) (lf 109961632350236))) (node (node (node (lf 22541129293829) (lf 125357748158536) (lf 22541129293829) (lf 22541129293829)) (lf 1925295) (lf 7449862223) (lf 3277077)) (node (lf 29139004497941) (lf 1482805) (lf 68725987057693) (lf 3293511)) (node (lf 981886983818403986) (lf 139101174472891) (lf 130307766132901) (lf 3506557)) (node (lf 123708011454617) (lf 15369543813) (lf 1666398938913718322) (lf 1597603)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 12101424440460528091144) (lf 140754468831452)) (node (node (lf 110512261111941) (lf 2031851) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 15101206735) (lf 3408169)) (node (lf 1237015) (lf 170428463366166) (lf 1826911) (lf 3490135)) (node (lf 8117414155484147122316) (lf 4362592303) (lf 16712016073) (lf 123154966773776))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 1925325) (lf 141304224555201)) (node (lf 1216014783430647814) (lf 8781505959783715618958) (lf 14832672917) (lf 3326257)) (node (lf 1253401) (lf 4228358203) (lf 1008928926708973774) (lf 3391845)) (node (lf 35736342732825) (lf 106115557171377) (lf 16980484325) (lf 125354526933016))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 14832771277) (lf 3416479)) (node (lf 1204243) (lf 12953460909) (lf 6376087635) (lf 3375425)) (node (lf 720660063086346376) (lf 68723839311925) (lf 1153045214564843680) (lf 3391859)) (node (lf 15100813465) (lf 1630403) (lf 1153052362330144976) (lf 10469859356))) (node (node (node (lf 22541666230281) (lf 138551887888456) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 14027448463) (lf 3375385)) (node (lf 10182836931262867980292) (lf 1387141674136125460) (lf 15101305051) (lf 3424585)) (node (lf 51129505521685) (lf 106115557138605) (lf 129757943210148) (lf 3408255)) (node (lf 417827) (lf 5302198343) (lf 16712016057) (lf 14362632278)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 125906229436549) (lf 114912455614601) (lf 1153060608667254972)) (node (lf 110512261243017) (lf 3154436111) (lf 14027432137) (lf 3522857)) (node (lf 47830433718279) (lf 101716973658265) (lf 6510338135) (lf 3277149)) (node (lf 12819062935) (lf 516143) (lf 1117020815994978472) (lf 138548129792016))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 1794243) (lf 17248821441)) (node (lf 11745222791) (lf 35737416572945) (lf 14765555860) (lf 3473717)) (node (lf 10330320810210796666888) (lf 12685107355) (lf 53332689952801) (lf 3539301)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 16980484269) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 876611) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 13758931085) (lf 3514795)) (node (lf 10403094675) (lf 11879653521) (lf 14967070875) (lf 3506497)) (node (lf 828750302635262088) (lf 33538661785629) (lf 55531981545509) (lf 3449251)) (node (lf 88521223381137) (lf 11953832472922519257092) (lf 1153052362061512880) (lf 11274616867))) (node (node (node (lf 79791760605864921497911300) (lf 15772336214) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 16040845519) (lf 3490073)) (node (lf 99516339626131) (lf 103916265447573) (lf 14832853149) (lf 3162443)) (node (lf 88521223397525) (lf 139101174472877) (lf 7449894951) (lf 3539327)) (node (lf 1351717) (lf 5839052807) (lf 8389615675) (lf 15302156388))))) (node (node (node (node (node (lf 286725) (lf 16912449571) (lf 286725) (lf 286725)) (lf 55528088969221) (lf 118211393151111) (lf 1711436586065690716)) (node (node (lf 110511187370119) (lf 15772418144) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 53331750395977) (lf 3440925)) (node (lf 99516071190661) (lf 103366241058964) (lf 139103322218701) (lf 3342667)) (node (lf 103914654638229) (lf 139100905906333) (lf 196819963920422) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 3154452519) (lf 1044949476249731208) (lf 210014103650366)) (node (lf 86321394720901) (lf 11879702695) (lf 14027399313) (lf 3309867)) (node (lf 10268893331) (lf 136902151184537) (lf 123710025195735) (lf 3408225)) (node (lf 999887088542466190) (lf 35738356260913) (lf 1941739) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 92919941079177) (lf 6241787981) (lf 3227907)) (node (lf 97317584773257) (lf 11879702697) (lf 1540278906820018198) (lf 3424567)) (node (lf 88520954929301) (lf 35738222026781) (lf 1585320401323032608) (lf 3506535)) (node (lf 10625612834976674545680) (lf 9445602263833815416992) (lf 7449731119) (lf 105563585773596))) (node (node (node (lf 22541666164743) (lf 16913031292) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 7449747535) (lf 3293455)) (node (lf 29138736029715) (lf 3557187603) (lf 68725718605853) (lf 3293509)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 13134568224772871192612) (lf 3416479)) (node (lf 123708011454621) (lf 125907571875973) (lf 811091) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 11274838056) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 1646665) (lf 1711436585126035516)) (node (node (lf 110510650499205) (lf 16644866148) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 123709085573321) (lf 3178789)) (node (lf 12147990677) (lf 170428463464486) (lf 14832738461) (lf 3408215)) (node (lf 8117288054694580748428) (lf 1564735) (lf 136904835899593) (lf 13087408144))) (node (node (node (lf 4630814725) (lf 125356405981236) (lf 4630814725) (lf 4630814725)) (lf 2751782919) (lf 1695949) (lf 141304224751809)) (node (lf 918828892453732493) (lf 11745419407) (lf 5839151123) (lf 3211569)) (node (lf 118207768879239) (lf 1116994424494424216) (lf 15101321423) (lf 3514795)) (node (lf 999903581216882830) (lf 1441187618913386528) (lf 68726792429613) (lf 109961363914776))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 101716705222793) (lf 7315497029) (lf 3318163)) (node (lf 7674638256168252850316) (lf 106114751766697) (lf 1794139) (lf 3391803)) (node (lf 101715631349909) (lf 68723570860061) (lf 1013431976714698912) (lf 3285391)) (node (lf 15100813469) (lf 680003) (lf 17248919761) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 13422649416) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 14027448519) (lf 3211543)) (node (lf 29138736029701) (lf 33538661720085) (lf 68725718491165) (lf 3342663)) (node (lf 1286173) (lf 103916399665309) (lf 128108474179749) (lf 3539325)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 2040023) (lf 13422362659)))) (node (node (node (node (lf 1335431) (lf 123156577386536) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 1477220814650114056) (lf 140754468831420)) (node (node (lf 92919001391241) (lf 16912449643) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 123709085573265) (lf 3424553)) (node (lf 1677910035) (lf 106115288703145) (lf 53332690034775) (lf 3539287)) (node (lf 8117414157133615890572) (lf 532543) (lf 16712016041) (lf 125353990062096))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 95668720124038) (lf 1695939) (lf 17249018081)) (node (lf 9731956871) (lf 1450033) (lf 1802436) (lf 3375413)) (node (lf 18143619768341) (lf 4094124083) (lf 1843297) (lf 3424613)) (node (lf 53328528777241) (lf 106115557171361) (lf 15906676941) (lf 10201423896))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 15906513101) (lf 3449251)) (node (lf 1543675923) (lf 11879686289) (lf 104576584825608357357961242) (lf 3408193)) (node (lf 828750302635278484) (lf 35738221912093) (lf 1153045214430625952) (lf 3506547)) (node (lf 12953329809) (lf 1613893) (lf 1153052362330144944) (lf 15771861020))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 14966972615) (lf 3408153)) (node (lf 86321931657363) (lf 1387137825643986964) (lf 139103322218715) (lf 3457353)) (node (lf 51131384569877) (lf 106115557138589) (lf 127558718357668) (lf 3441023)) (node (lf 811043) (lf 5839069255) (lf 140754200363192) (lf 15033172003)))) (node (node (node (node (lf 873787397950718084) (lf 16644374568) (lf 873787397950718084) (lf 873787397950718084)) (lf 6641602578041397330052) (lf 1044949476249747652) (lf 7449862207)) (node (lf 6198790635083801870468) (lf 7449468967) (lf 15101206733) (lf 3162411)) (node (lf 5838675991) (lf 136901614280873) (lf 6510338127) (lf 3342685)) (node (lf 12819062927) (lf 12953575611) (lf 1925227) (lf 85772107743256))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 1333091880732508196) (lf 1925339) (lf 1157563659344150720)) (node (lf 13892706439) (lf 11215841098488869093392) (lf 14765555860) (lf 3506485)) (node (lf 1261025489527685140) (lf 12819325083) (lf 1585320401457348688) (lf 3359079)) (node (lf 35736342700049) (lf 9445602264933595545776) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 1925187) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 15906611405) (lf 3547567)) (node (lf 10403111059) (lf 12953460881) (lf 122060556427418) (lf 3522881)) (node (lf 1269787) (lf 68723570810925) (lf 59930162274341) (lf 3187075)) (node (lf 106113677893785) (lf 11953940561512599404548) (lf 1153051262549885104) (lf 11275624488))) (node (node (node (lf 84122371432583) (lf 16644751446) (lf 84122371432583) (lf 84122371432583)) (lf 7315234853) (lf 14966972559) (lf 3522841)) (node (lf 10537312403) (lf 101716973625493) (lf 139103053766813) (lf 3195211)) (node (lf 121506840682651) (lf 139101174472861) (lf 7449665575) (lf 83572547584016)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 1007707) (lf 1335403))))) (node (node (node (node (node (lf 286739) (lf 16912769148) (lf 286739) (lf 286739)) (lf 55528894341157) (lf 927851487757353094) (lf 1711436586065690684)) (node (node (lf 110512261111943) (lf 16644833376) (lf 110512261111943) (lf 110512261111943)) (lf 11611185293) (lf 53331750395921) (lf 3490077)) (node (lf 10268876933) (lf 846777897163456660) (lf 123709890863261) (lf 3178833)) (node (lf 121508719763613) (lf 7084401006900703232156) (lf 16712016101) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 3154452519) (lf 647245) (lf 1720442135247568958)) (node (lf 95118293082253) (lf 12819243183) (lf 15101206673) (lf 3326251)) (node (lf 118207768879251) (lf 136901614182553) (lf 15101321435) (lf 3440993)) (node (lf 999903581619568790) (lf 1441187619047702576) (lf 1958123) (lf 105563317338136))) (node (node (node (lf 1543577607) (lf 16644571200) (lf 1543577607) (lf 1543577607)) (lf 97318121808009) (lf 7315529805) (lf 3252619)) (node (lf 6493974569610265067656) (lf 106114751783057) (lf 1540282755446259734) (lf 3473719)) (node (lf 84122774184073) (lf 68723839311931) (lf 123710025212113) (lf 3539303)) (node (lf 10805813401) (lf 1597507) (lf 16040714415) (lf 10469531676))) (node (node (node (lf 40133852209159) (lf 117661166649416) (lf 40133852209159) (lf 40133852209159)) (lf 1433763) (lf 6375989319) (lf 3522833)) (node (lf 29139004465171) (lf 483379) (lf 68725987057741) (lf 3342661)) (node (lf 12550627475) (lf 106115557187765) (lf 1603340847750348836) (lf 3441021)) (node (lf 106113677861009) (lf 15369609413) (lf 811059) (lf 548899)))) (node (node (node (node (lf 1335429) (lf 13087604776) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 40136939708425) (lf 141304224522429)) (node (node (lf 92919001325701) (lf 138553766936676) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 14027448521) (lf 3309861)) (node (lf 12147925125) (lf 170428463464470) (lf 16980353181) (lf 3424599)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 136904835899561) (lf 109960827043856))) (node (node (node (lf 78582687194285503361908741) (lf 12080472116) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385063) (lf 1679555) (lf 17249050849)) (node (lf 918828892453707908) (lf 12819226767) (lf 6107586579) (lf 3244337)) (node (lf 14429642899) (lf 1116998273120665752) (lf 14967070935) (lf 3539297)) (node (lf 1318945) (lf 106115691421881) (lf 13429720636300764741676) (lf 117657945423896))) (node (node (node (lf 4764917767) (lf 14362001475) (lf 4764917767) (lf 4764917767)) (lf 128104984289417) (lf 7315628109) (lf 3326211)) (node (lf 7674638256168252850312) (lf 11879686313) (lf 6376104027) (lf 3277117)) (node (lf 101715094446217) (lf 35738221977645) (lf 1153045214564941984) (lf 3482023)) (node (lf 10805780625) (lf 811075) (lf 17248919729) (lf 123155772080156))) (node (node (node (lf 40133852209157) (lf 15772221512) (lf 40133852209157) (lf 40133852209157)) (lf 1925307) (lf 14966989007) (lf 3277079)) (node (lf 29139004465157) (lf 11363464594523139899412) (lf 12839366271999406604316) (lf 3375433)) (node (lf 33537319477275) (lf 139100906021045) (lf 130307497435301) (lf 3359103)) (node (lf 303139) (lf 1630279) (lf 17249018089) (lf 13423108168)))) (node (node (node (node (lf 1597575) (lf 125355600674856) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 1477224663142154248) (lf 140754468700348)) (node (node (lf 110511187435657) (lf 16913358972) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 14027448465) (lf 3457321)) (node (lf 47830433718291) (lf 106115288703129) (lf 6510338139) (lf 3391835)) (node (lf 14966595739) (lf 4362592303) (lf 15638012073) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 1794255) (lf 17249018049)) (node (lf 11745239183) (lf 35737416622121) (lf 1802388) (lf 3391797)) (node (lf 13745439023113) (lf 4228341787) (lf 53332690051153) (lf 3457381)) (node (lf 35736342732817) (lf 106115557105825) (lf 15906676909) (lf 15771828248))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 8560118005452542083208) (lf 14832738501) (lf 3457285)) (node (lf 1812127763) (lf 106114751733905) (lf 14967087323) (lf 3440961)) (node (lf 828746454143238280) (lf 68723839311917) (lf 827491) (lf 3539315)) (node (lf 15100813457) (lf 55530505183301) (lf 1071986469257216176) (lf 16644276252))) (node (node (node (lf 40134926016521) (lf 125358687682646) (lf 40134926016521) (lf 40134926016521)) (lf 3288702989) (lf 16040714439) (lf 3424537)) (node (lf 99516071190675) (lf 11363464594523139899412) (lf 123709890977949) (lf 3490121)) (node (lf 85837127663781805736280084) (lf 139101174472885) (lf 129757741613220) (lf 3473791)) (node (lf 1351843) (lf 47833655336967) (lf 1024123) (lf 15033720928)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (lf 8412490009117514285188) (lf 936859236700815496) (lf 210014909087838)) (node (lf 7379382255801213173892) (lf 4228243471) (lf 123709085556881) (lf 3195179)) (node (lf 5838659603) (lf 136901614280857) (lf 6376087639) (lf 3211615)) (node (lf 14966546575) (lf 12953575599) (lf 893035) (lf 10200834072))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 1333088032240467976) (lf 1053962173398220994) (lf 3162371)) (node (lf 13892968591) (lf 11215908654132681342992) (lf 1761367) (lf 3522869)) (node (lf 1261021641035644936) (lf 104466222637210) (lf 12986944728738600452128) (lf 3408231)) (node (lf 53328528744465) (lf 9445602264933595545760) (lf 1957999) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 2031683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 15906480269) (lf 3383707)) (node (lf 84672462880915) (lf 7084346957107568115856) (lf 1810525) (lf 3547567)) (node (lf 1270064574820999186) (lf 68723570810909) (lf 1603340847750594628) (lf 3219847)) (node (lf 123705863938201) (lf 13758963909) (lf 1007715) (lf 12080021539))) (node (node (node (lf 92918464454791) (lf 138552827412566) (lf 92918464454791) (lf 92918464454791)) (lf 7315365933) (lf 8781650092566125265038) (lf 3195163)) (node (lf 12147925139) (lf 103366442524836) (lf 15101305037) (lf 3244363)) (node (lf 103914386186381) (lf 103915996946589) (lf 196819964149830) (lf 85771570872336)) (node (lf 55528357437477) (lf 118211393167559) (lf 1007675) (lf 1925283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98967321215016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 963880284776317062) (lf 1711436586065559612)) (node (node (lf 84122371432581) (lf 138553498501216) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 53331750363153) (lf 3522845)) (node (lf 12147957909) (lf 3422871575) (lf 139103322218653) (lf 3342675)) (node (lf 121508719730829) (lf 9298023808194401632412) (lf 15638241481) (lf 105562780467216))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 2751782919) (lf 745549) (lf 17249050873)) (node (lf 112710479126669) (lf 16040468655) (lf 8265082710607389065360) (lf 3457327)) (node (lf 10268893319) (lf 864792845361676440) (lf 123710025162959) (lf 3473761)) (node (lf 999903581619568782) (lf 1441187619047702560) (lf 1941613) (lf 10201096216))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 101716168319113) (lf 5436448781) (lf 3260675)) (node (lf 7674566190327676371080) (lf 12953460911) (lf 12617996332616565440534) (lf 3506487)) (node (lf 101715094462613) (lf 33539064504349) (lf 141302345474209) (lf 3178861)) (node (lf 10805813393) (lf 565315) (lf 131407344681134) (lf 13087506460))) (node (node (node (lf 40134925950983) (lf 123158724870216) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 7449731143) (lf 3178773)) (node (lf 15944596496389) (lf 417811) (lf 53332555702301) (lf 3227975)) (node (lf 14698111123) (lf 106115557187741) (lf 130307766132933) (lf 3473789)) (node (lf 123705863905425) (lf 13758931077) (lf 679987) (lf 1335363)))) (node (node (node (node (lf 1597573) (lf 109962437656616) (lf 1597573) (lf 1597573)) (lf 99517413531813) (lf 1477224663142154308) (lf 139104127525053)) (node (node (lf 110511187370117) (lf 2031723) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 114912858284177) (lf 3375401)) (node (lf 6641530511650192507012) (lf 170427658059798) (lf 9298167940976811278492) (lf 3473751)) (node (lf 8117414157133615939724) (lf 4362592315) (lf 128108474212521) (lf 117657408552976))) (node (node (node (lf 9463472261) (lf 15772057652) (lf 9463472261) (lf 9463472261)) (lf 319495) (lf 1794253) (lf 17249050817)) (node (lf 1171471) (lf 16040583343) (lf 12470404365078690807826) (lf 3309873)) (node (lf 14429642887) (lf 1531963) (lf 14967038159) (lf 3375461)) (node (lf 18143888220177) (lf 106115691389105) (lf 13429788191944845393964) (lf 123155503644696))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 14027432133) (lf 3350935)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 6241869907) (lf 3350935)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 9445746397716005126304) (lf 3359091)) (node (lf 12953329817) (lf 1614019) (lf 17248690353) (lf 125354795368476))) (node (node (node (lf 40134925950981) (lf 16644636744) (lf 40134925950981) (lf 40134925950981)) (lf 1053944579064430754) (lf 16040730831) (lf 3293463)) (node (lf 10182728842672787832836) (lf 1387141674136125476) (lf 12839492372788972978204) (lf 3408201)) (node (lf 33537319477269) (lf 139100906021021) (lf 129757943210180) (lf 3383707)) (node (lf 319523) (lf 47834058006599) (lf 17249018041) (lf 14362001443)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 1477224663142137864) (lf 139104060407996)) (node (node (lf 110512261177481) (lf 16913465468) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 123709085556937) (lf 3506473)) (node (lf 1677910023) (lf 136902151184565) (lf 53332690001999) (lf 3178845)) (node (lf 10805764239) (lf 516155) (lf 136904835670185) (lf 16644177936))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 1925327) (lf 141303956119745)) (node (lf 13892722831) (lf 35737416605737) (lf 1605780) (lf 3424565)) (node (lf 10330320810210796666888) (lf 94905178124558541550665754) (lf 53332690051105) (lf 3506533)) (node (lf 53328528777233) (lf 141300197695665) (lf 16980484301) (lf 16644243480))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 15906480325) (lf 3482023)) (node (lf 10134659219) (lf 12953460905) (lf 14832853147) (lf 3473729)) (node (lf 828750302635278472) (lf 68723839311901) (lf 1876069) (lf 3252619)) (node (lf 15101075617) (lf 55530236715013) (lf 1153052362329948336) (lf 138548935098396))) (node (node (node (lf 40134926082057) (lf 14362173526) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 13893165199) (lf 3473689)) (node (lf 10268876947) (lf 1387141674136010772) (lf 16980353243) (lf 3539273)) (node (lf 85837127663781805736230924) (lf 106115557073053) (lf 1062977070777794724) (lf 3506559)) (node (lf 1368227) (lf 5839118407) (lf 8389615707) (lf 15301640227)))) (node (node (node (node (lf 872488965) (lf 105565196386356) (lf 872488965) (lf 872488965)) (lf 8412526040113556504708) (lf 1044945627757707400) (lf 210014909087806)) (node (lf 7379454313395251101828) (lf 7449600047) (lf 14027432081) (lf 3244331)) (node (lf 5838659591) (lf 106115288604825) (lf 6376054863) (lf 3318163)) (node (lf 14966513807) (lf 105565935583406) (lf 909419) (lf 10939990040))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 1333091880732508168) (lf 1679437) (lf 3187075)) (node (lf 927837190414786694) (lf 106114751783081) (lf 1540282755446358086) (lf 3359031)) (node (lf 1261025489527685128) (lf 1548349) (lf 1585320401457348640) (lf 3424615)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 909391) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 2031811) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 1695823) (lf 3178761)) (node (lf 1220629) (lf 434227) (lf 68725987057755) (lf 3227973)) (node (lf 10537361555) (lf 68723570745373) (lf 1603340847750594596) (lf 3375485)) (node (lf 106113677893777) (lf 15369576645) (lf 1007699) (lf 12080930868))) (node (node (node (lf 110510650499207) (lf 125359358771296) (lf 110510650499207) (lf 110510650499207)) (lf 11879686309) (lf 1712209) (lf 3326235)) (node (lf 86321931657349) (lf 103366442524820) (lf 16980386013) (lf 3260747)) (node (lf 121506572230797) (lf 139100905971885) (lf 196819964149798) (lf 9663963152)) (node (lf 29139809902597) (lf 113812943986823) (lf 8255135803) (lf 2031651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12fa44cc3f3097d 0x1f5244dc3f70a2e 0xcfc1a786170a1a 0x19d43ac8724913b) (w 0x1882450c53f113f 0x177c31048a38bea 0x1cc63b18730914b 0x19c432e87090989)) (q (w 0x2a2454c13f114f 0x1dbc38440a988b2 0x16042f2830e9157 0x195c32c87410d8e) (w 0x8a4262870f0e22 0x1dbc35f465787e6 0xc34457c671115b 0x1d82458c2df0276))) (q (q (w 0x22d639188b38ec6 0x22e629f88b78c06 0x1a45dc5a909ca 0xc2a45ec06300d6) (w 0x82c12d83990446 0x18fc322868b0d3e 0x22fe003863d0c86 0x12d42d8803d07d5)) (q (w 0x19c2460c6110966 0x231626088c39156 0x1b1c31085e10619 0x1c4432986590ee6) (w 0xae440d48c78e1a 0x232603d80810f2e 0x232e29585250879 0xc32466c5e70981)))) (q (q (q (w 0x1dbc3b648cf85be 0x6a469c75f11a3 0x132246ac123024e 0x12da46bc52707fa) (w 0x236e08688d987c2 0xd3c46ec0e905e1 0xc9440448df8bce 0x75c42348e1908a)) (q (w 0x9ba472c88711c7 0x55a1cdc39b073a 0x15542be48e7839e 0x23ae18f88e691d3) (w 0x12d2340c7630d01 0x75c42248ed820e 0x1d6434148ef910a 0x1d8c36946838d6e))) (q (q (w 0x23ce19188e091e3 0xc842f948f58be6 0x1bee3ae86fa91ef 0x2384479831f1035) (w 0x23ce3b7872091c3 0x23ee2a088f98eda 0x1d3e32e874f0bd1 0x23f618c831d1035)) (q (w 0x20f235bc7590d6d 0x55c0e8881311d6 0x1d043a6870e91d7 0x240645686b291ff) (w 0x15ba481c5970be5 0x23cc38449058b1e 0x1ca2479c4bf0e13 0x241e36c87298e56))))) (q (q (q (q (w 0x23c435a49098a82 0x1e9419087b69217 0x1872486c8e10f42 0xf74259490f8bbe) (w 0x201c19288309223 0x100426448fd91fa 0x24561c986209227 0x152248bc31b1205)) (q (w 0x1dbc368491989fe 0x247625084209237 0x1b4233ec75d0cf9 0x16442f9491f915a) (w 0x248e08387c09243 0x9ba335c66b0241 0xa6418549258596 0xf7425d4299853a))) (q (q (w 0x24a616b83c2924f 0x154a495c6bf0615 0xb7c176492d8942 0x24be083880685db) (w 0x19ba498c1071061 0x247c1d4464b8c96 0x1a1632c86848cdf 0x1c02499c1071065)) (q (w 0x96c21486a30e3e 0x24de2f58864926b 0x6a49cc0fd05fd 0x100400d493b81fa) (w 0x24fe1ba8614927b 0x1a9612d864f0d49 0x15824a0c8a5097d 0xe0430a49438bca)))) (q (q (q (w 0x248e0808922928b 0x10824a3c50d0969 0x1ad24a4c41f089e 0x217c00d494b8ec6) (w 0x1cac35d485f9002 0x142c07d84ba929b 0x246c3b6494f87ba 0x24f61e8893c9237)) (q (w 0x254643981e91075 0x9524a9c2d704b1 0x18624aac1f503ee 0x7740a849578b4e) (w 0x256e140826e92b3 0x1cea4aec5290991 0x2586397895f8ede 0x16024b1c5fb0c41))) (q (q (w 0x140c2a4496192c2 0x1a8e351825a92cb 0x17424b3c4d70a99 0x115421e496988ae) (w 0x15442a9847309aa 0x25b645284c092d7 0x4a43f8884f11a9 0x25be274817691ab)) (q (w 0x25c62ca82d704ad 0xc3a4b9c91f074d 0x1d924bac65d0d7e 0x181c17886b78d6e) (w 0x25de07484e906ba 0x181a4bcc7590ec9 0x43449d497b8d6e 0x25f627486069277)))))) (q (q (q (q (q (w 0x5424bfc50b124d 0x22b43af4981812a 0x17d41c986070616 0x26161c9830a9307) (w 0xc2a4c3c6d1074d 0x1d824c4c39312e6 0x262e1d388f191e2 0x263635a87630d21)) (q (w 0x1b524c7c0ff02b1 0x14c24c8c6930eb2 0x684239899389b2 0xf7c2b949958352) (w 0x181c32d876a932f 0x1dcc38889409333 0x1b0c36386530cb2 0x194e1c985190616))) (q (q (w 0x1dcc32cc7590e19 0x179c48a84bf0e1b 0x194e28c86530bc2 0x1c94378c7590de1) (w 0x266e2a084151283 0x1b0e3b987590d85 0x1dea4cec6210616 0x1d5c321499f80ea)) (q (w 0x9ba4d0c0070d3e 0x1d6434949a386fe 0xdb61b689a28d27 0x181a4d1c8b70a75) (w 0x181a4d2c6510ec2 0x26a62a189a7916a 0x12fa4d5c2df05dd 0x13ec26d49ad8a32)))) (q (q (q (w 0xe4c1d449af82c6 0x26ce16f830a9363 0xdbe1b7838304dd 0x18821c1c2010ac1) (w 0xcec1cf49b591f2 0x19321cfc1a90346 0x173412c464d8c9e 0x193e18d82150ae2)) (q (w 0x1c424dbc7290a75 0x26e636387118e56 0x26ca4ddc2010475 0xe4c4ce49bd8726) (w 0x27062fa8606937f 0x22d630188b50a85 0xe9a4e1c75f0c0d 0x271e29f89c5920e))) (q (q (w 0xefa479c8f30a7d 0x262c30349c9867e 0x272e48583a69317 0x269c29f49cd85e2) (w 0x176414085d0939f 0x2746384853e8503 0xa062e882810b75 0xc3a4e9c8f10c09)) (q (w 0xb7c26289b99372 0x1cac37a49d58236 0x19ee32d867a93af 0xb7c4c449d98282) (w 0xf041bb839a93b7 0x1a4eec1c90786 0x24aa4efc6450c86 0x22840a0492b8cba))))) (q (q (q (q (w 0x176422985ba93c3 0x11fc2ec44538ba6 0x2796038813e93c7 0x1a624f3c0770825) (w 0x196c36446998cb6 0x10424f4c30b0d93 0x63a4f5c5431282 0x196c35e49ed82c2)) (q (w 0x1af64d0825a8cb7 0x27aa4d0c9410a85 0x1a7c12d49eb890e 0x27be2f2830a8d3f) (w 0x9ba37ec6fd0851 0xdac13749f186ca 0x58c26d437d86fa 0x1ad43b1867293e7))) (q (q (w 0x27de34c823c93eb 0xbfa4fcc7310d21 0x19bc4c249fb8506 0x1d34379466f8726) (w 0x24524fec6770de7 0x1db44c289ff8bc2 0x1c8432ec65d0d7e 0xea235fc1bf0a82)) (q (w 0x1cc3c1476d8daa 0x227c2a14a0180ee 0x22f2502c1411407 0x1f0a503c6450c86) (w 0x1882504c1bf0366 0x22bc09f4a0b8bc2 0x18fc31e8006915f 0x18fe3a686948c7b)))) (q (q (q (w 0x6cc29f46958cee 0x283e4dc84c2941b 0xe9a508c11b05be 0x45c09f4a1386ae) (w 0x190c45e8007142b 0x1d6433a46438c8a 0x19d628c88f28c8b 0x22f60a089f505e5)) (q (w 0xc3a50bc06d0281 0x137425a4a1985be 0x15ca50ec0df1437 0x179c2614a1f87d2) (w 0x26664cc86da9443 0x288e2fa83931315 0x8f2512c0eb0281 0x25cc4d94a278402))) (q (q (w 0x28a60af818c92e7 0x181a515c0a50195 0x1d84516c2f10bc2 0x25ca328c6510d6a) (w 0x253417846b586a2 0x1c242a047618cf2 0x27f409f494d898a 0x28be16980ca92e7)) (q (w 0x289a518c3e90975 0x14644084a3380ee 0x28de0af80dc946b 0x28b24ecc9d90e59) (w 0x1a3a516c7690d76 0x189c2ec476f8ede 0x28ee0b1818c9473 0x105251ec3250be5))))))) (q (q (q (q (q (q (w 0x272c1774a3f80be 0x10a437d871c9397 0xc9404c81588df7 0x27c61b889f08e3b) (w 0xc42520c90105e1 0x152a521c3a9123e 0x11ac2a54a458a52 0x29260e2871c948f)) (q (w 0x1892525c6950281 0x15f2312c57d0bba 0x27c2526c4c30bc6 0x293e1e083bd058a) (w 0xbf2528c4ff0965 0x15a62f986130ad2 0x332529c0df0271 0x1d643b94a55816a))) (q (q (w 0x2966052819294af 0x18144bcc9790e65 0x1dc038878c94b7 0xd9c1bb826e94bb) (w 0x98410e82fc94bf 0x298e31b85f294c3 0x29962df85c11269 0x24ea533c5e30b01)) (q (w 0x1440ab493b87a2 0x564019830094d3 0x179c2634a6b8206 0x29be083830094db) (w 0x140c538c4970aa5 0x1cce3ac873294e7 0x184a53ac59110d9 0x295c39f4a778b4e)))) (q (q (q (w 0x208c41788ca94af 0xf0c168839a9197 0x1d343a04a79877a 0x29ee24885508e83) (w 0x154253ec5290aa1 0x154a53fc4910a4e 0x1dbc39d4a818a0a 0x1dbe047898e8e77)) (q (w 0x1cd2541c38b1145 0xc40a947358e9a 0xd425b4a8582ae 0x2a260828159150f) (w 0xbfa545c0350975 0xa8c1e04a8d820e 0xdc44f8839b151f 0xf0c167839a9523))) (q (q (w 0x2d41584a93877a 0x27c4548839b058a 0x130a548ca9306e2 0xfb42c04a9594ce) (w 0x2a6627f8614952f 0x186219ec1610679 0x16c43094a9b89fe 0x1cac37a8414953b)) (q (w 0x2a7e08384b68deb 0x1a550c7710c3d 0x148c264464d8c9a 0x2a9603a84169547) (w 0xe1a553c0b30199 0x246c3114aa984ce 0x2ab62aa857e9557 0x1b6a4fdc9fb0601))))) (q (q (q (q (w 0x15542c046db8dba 0x2dc23e4aaf87e6 0x12dc1ef821c9563 0xe6c1e04ab38602) (w 0x295c3114ab583ae 0x1cfe3ac873e956f 0x12d23acc1f514dd 0x14442a64ab989fe)) (q (w 0xde41b4826e9577 0x9741338388957b 0x2b062fa861e957f 0x2b0e43883570f91) (w 0xf0a562c4ff11d9 0xbfa563c37105a2 0xa1410e4ac986ea 0xe40544037806e))) (q (q (w 0xde0fa80368153 0x10222e3c5a50b8d 0xf44202440987a2 0xfae1e783ea880b) (w 0x101a119c1f70465 0x168c2dd440787a2 0x8760fa821c8b77 0x87a10dc1f50435)) (q (w 0x18cc490421f83ea 0x16be2ce85ae9597 0x12ba2d6c59d0b59 0xf1c1ed44af8796) (w 0xfee1e483fa87b7 0xf62104c1ed0411 0x7b410543d9878e 0x8360f6820c8417)))) (q (q (q (w 0x29824b5c3cf12d5 0x74c5494a6184d6 0x230621c88c09527 0x2a42532c59f14c9) (w 0x7b445f4a9183a6 0x19263248006917f 0x1a320c641000d 0x195401640078c8e)) (q (w 0x191e34d825a805b 0x96a32ac69d04b5 0x1a9c150425b8d42 0xcde36583368543) (w 0x10a234dc6f90851 0x1c04214469d8dfe 0x10a638184288d43 0x134a257c707095d))) (q (q (w 0x1d442f444d38e2a 0x1b2e3aa85e88d4f 0xcda2f4c7530bd1 0x1d8c26943378ec6) (w 0x1a9e3b186a689a7 0xa82016c74d0059 0x1cac33c42a18e9a 0x1a1e36e86868cf3)) (q (w 0x191a332c6dd0cc9 0x1d6c34d46478eb6 0x19063ae86408d37 0x198232ac75d0ca9) (w 0x1d5c36f46618eae 0x1b7e3ab86e68dbb 0x1a370c74b0dc1 0x1d2c12d40078e96)))))) (q (q (q (q (q (w 0x1a763a5869c84b7 0x1b8a331c71f0cc5 0x1c7c37446e38e3e 0x192638f86488dcf) (w 0x19fa350c71f0d41 0x1b3c358467f8d9e 0x10ce219801a8d63 0x6a1e7c3cf0035)) (q (w 0xf4400d43c5878a 0x10b6216801a87a3 0x6a21cc4390035 0x215c00d46cf901a) (w 0x1be6425801a8dd3 0x6a37fc8370035 0x213c00d470190c6 0x1c1e3d4801a8e07))) (q (q (w 0x6a38ac8530035 0x1e2c00d471f9046 0x6e3e3801a8e57 0x10f200cc0190879) (w 0x3c21e474b8fd2 0x5600a843c801f 0xf1221ec7fd0e95 0x1f6c36743c58fce)) (q (w 0x1ba63fc86e88d9f 0x1bfa37cc7ed0df1 0x201438046ff8fc6 0x1c0e3f887028e03) (w 0x1c52383c79f0e0d 0x1f7c38f47158fea 0x1cae3c0872a8e3f 0x230200dc7bd0035)))) (q (q (q (w 0x1634327474b885e 0x161c1ef84228c9f 0xcc10e474d8942 0x217a3a8c30113f6) (w 0x224400780150032 0x1de4364830c8ea7 0x1d5e10a83008eab 0x10823adc3d3096d)) (q (w 0xc023aec4a10b2a 0xd5c3e047638426 0x12442a4478186a2 0x1ea628686188f17) (w 0xeaa3e3c50d0c29 0xec17e47e9867e 0x105a406ca610ffb 0x8ac35e48239342))) (q (q (w 0x203417f4837844a 0xb3c162826e901b 0x90402f80ce9097 0xde11a81f9006e) (w 0xee2427c11313bd 0x14544b148538716 0x218e06a815c90af 0x2ab2460c0e70281)) (q (w 0xc2411f49638452 0xb9435e49a1827e 0x298611e830b0406 0x2b360f781ed0475) (w 0x372567c52d135d 0x2b4e0af8ad1825a 0x212c3cb40f981f2 0x268256ac8011122))))) (q (q (q (q (w 0x212a4d0c6990cf6 0x193256bc3b7101a 0x18c3264ad9822e 0x23e429f4adb80d6) (w 0xb94089830c95bb 0x89c11186a50c9a 0x90411f820303fa 0x2b86173830c95bf)) (q (w 0x2b6c56f4ae38226 0x145429f4adb95c6 0xc1c2ac86a695bf 0xc1e09f8241047e) (w 0xc0a2acc5e70619 0x1b32572c0df03f2 0x9021b1c36304b6 0x1914572c14115ca))) (q (q (w 0x1c3344ae78d26 0x9c078811715d3 0x50409f824115c6 0x1a6433d86c91342) (w 0x2b7e2708ade95d7 0x1434576c10b0969 0x44c070813a95df 0x2684503869e95e3)) (q (w 0xea41c68391140f 0x2b3436d83ab06a6 0x2bce33d8af10d32 0xf1257ac2290b01) (w 0x10a257bc0fd021a 0xe5c5034af995b6 0x2bee57787d4940f 0x185422d84f70ea5)))) (q (q (q (w 0x14244884afd8c26 0x14bc296875295ff 0x2c0e07086489603 0x3c00a80190dfd) (w 0x2c1e2f0830a960b 0x33a584c227061d 0x2a9a585c0a30116 0x2940624b0d80fe)) (q (w 0x213e08b884e961f 0x217c489c12f1225 0x12d41f080fd1623 0x39c56c4b138966) (w 0x2b660a08af1027e 0x16742d086051125 0x2c5e06f84b4962b 0x12e422c803907d5))) (q (q (w 0x180a22cc10b0326 0x14bc26445a18b42 0x4bc20080151633 0x2c762fc86069637) (w 0x2c7e5858b0d10bd 0x1f52590c4f90ea5 0x2c8e26e84e915da 0x2c96096812f10bd)) (q (w 0x2c9e14982950c3d 0x502594c5bd0bad 0x1d1c2d74b2b81be 0x2c9a596c59d0d36) (w 0x2c1e1498291160e 0xaf4597c6470d51 0x159601485649663 0x1226244869b0e09)))))))) (q (q (q (q (q (q (q (w 0x1c161ec864d0dc9 0x2cce1e483c713cd 0xc4259ac5e50b01 0x8f259bc2930522) (w 0xa4c1854b398406 0x16862ce85a09677 0x2cf60f781ed0479 0x2c7259fc2730c15)) (q (w 0x2ba40784b41868a 0x136026858095d3 0x2d0e14a82911559 0x2d1623284690af9) (w 0x1ab2026c04b0099 0x15542ae46ad93be 0x15961018564968f 0x184a5a4c4810df9))) (q (q (w 0x3842774b4b86ea 0x1bf434e89df0e32 0xe3c2fe8620969b 0x2d462aa804c969f) (w 0x18725a9c0770829 0x2d5628d854108c6 0x2ba25abc38f074d 0xfc1e74b5981a6)) (q (w 0x2d76243841696b7 0x28525afc5b90439 0x9c11e4a1580c6 0x6400a86e896c3) (w 0x9dc59f4b63801e 0x80c0358240967f 0x2d9e086870096cb 0x2d52553c1d3154d)))) (q (q (q (w 0x42c25c4b698bba 0x2d6e0fa8b5a96d7 0x2b9633d869915c9 0x1882582c8431609) (w 0x17f430f4b6d8a36 0x12dc22a850e96df 0x2dce2dc861296e3 0x12540d1817f0195)) (q (w 0x4bc05980150a5e 0x2dc24a80ca96eb 0x1be4051800f16ef 0xc0a5bcc86d16ea) (w 0xb6c5bc84a3006e 0x3e428584f90216 0x236c58d872a96f3 0x3e45bc87950f1a))) (q (q (w 0x107258dc4f90a16 0x12c400d840100fe 0x236c01b830301fa 0x1f243be8ad70946) (w 0x8d458d87d30f7a 0x2b5e00c83d0806f 0x2c6e35087490b59 0x1a8a5abc34516ad)) (q (w 0x1c0a5bcc2b5056e 0x21e400c800f002a 0x15044a0841696f7 0x1b4446886209283) (w 0x2dfe0e38b1e96fb 0x23c45ab4b8181f2 0x264411f4b839682 0x2ce44ef4b858752))))) (q (q (q (q (w 0x2e12184c3090d3e 0xb259cc2230722 0x111c101806b0aca 0x28542a189df0882) (w 0x19ec399872915c6 0x1d943b387690d92 0x24d42d486030ed6 0xb615a82b70d3e)) (q (w 0x2b6c2b2c5a90851 0x22b445986930c06 0xea436886d30daa 0x17d428d8515005a) (w 0x2452016cb830726 0x2c8c016c02d15ba 0x217444787ff0bea 0x1f52399c8451116))) (q (q (w 0x27ec559476586ae 0x2c443b3c8db01fa 0x236c4008511065a 0x2c4636d83a69567) (w 0x1fa636d87e915c9 0xe3c1ca83530d45 0xe9a572c3a90756 0x2e0e1a18b7d96fa)) (q (w 0x1c5c1c785fd09de 0x2bea5c3c69b126a 0x2cac25c4b8989c2 0x250439683d30cf6) (w 0x12c5a64b2b8a82 0x4fc0a08b65047e 0x2b9436a86450d26 0x1a6c350871709de)))) (q (q (q (w 0x2d3c49a4ae580ee 0x191436a83a6969b 0x24d45a7cad90686 0xadc57d84e70852) (w 0x217444787ff056a 0x2b925b2c077108a 0x1fa437b84170892 0x223c3ff853516ca)) (q (w 0x1dc445889710ba 0x145428d88450726 0x1bf4571864295cb 0xf5c1ea86c90cf6) (w 0x1dc2a188230e5a 0x24d45a78afa8c87 0x1dc3ff82b5056e 0x2bee42e888f0852))) (q (q (w 0x1b54456869315b5 0x10a457d83a90da2 0x145457286430906 0x217444787ff0a36) (w 0x21141c9888b112e 0xadc15a8b8695cb 0x217444787ff1712 0x1a4c57c4afb912e)) (q (w 0x1b4436a8857115a 0x2bec3f483a90ef2 0x137459584430902 0x222c42e888f0ffe) (w 0x2b94422839300ee 0x2de407386488d27 0xadc48a85fd06c6 0x2b8c50a8141056a)))))) (q (q (q (q (q (w 0x19ec3f488d1074e 0x1cb439086db0d92 0xe4c57286930a7e 0x1ffc174886f00ee) (w 0x1ccc422885d111e 0x1a4e55583a886c7 0x1fa611a81311565 0x2aae26e8b011625)) (q (w 0x24542f082291309 0x1cb439086c911a2 0x1fa457f8aab0a7e 0x21ec399889706c6) (w 0x2adc4b14363908a 0x2c9458084c88e67 0x23444ff830c8fd3 0x1cec11f49ff915a))) (q (q (w 0x19dc37984169557 0x77c28584589567 0x17743044ab786e6 0x9dc13882730abe) (w 0x1162572c8b30e62 0x13a43ea83730392 0x2b943524af989ba 0x1c8c1cb83990852)) (q (w 0x208c2a1864307aa 0x2cdc15e4afb80ee 0x19cc3388ae5115a 0x27e411e4b4f827e) (w 0x27e62aa82290ac2 0x45c4ef820307ae 0x10a43588b4f0226 0x2bec24384830dfa)))) (q (q (q (w 0x268439646b180ee 0x268603b85430c86 0x16ac1cb83990d49 0x22b431f860315b6) (w 0x19cc33886771166 0x13e45ba4adb8bea 0x2adc22c801d10be 0x1f545ac837301f2)) (q (w 0x28540a0813f15b2 0x10a416d81d315b6 0x268424384830f2e 0x146c28a8af90d62) (w 0x224444787ff05d2 0xd8c1d0887b10ba 0x1ac643780771116 0x116424381df0f2d))) (q (q (w 0x13a43ea8b2b06e6 0xc2256cc86f09ba 0x44c2d5829f072e 0x4fc301861d1146) (w 0x1a6445988d1142a 0x1cb439187210cf6 0x17d43588ad90a7e 0xd8c42e888f0ffe)) (q (w 0xc2643780771116 0x1ac631784dd0c29 0x1c8430d895f12c5 0x145428d85430c86) (w 0x2b6639d823c8c87 0x217444787ff0c85 0xc2444b83750d62 0x2be6445836310de))))) (q (q (q (q (w 0xe6a57dc5090ea5 0x74c5a7c3bf16e6 0x2be4243879716cb 0x21bc44888010566) (w 0xc2444b862f06ea 0x1ffc4d04af986c6 0x21bc445885d111e 0x2d924d0c5150a36)) (q (w 0x2d96243879705b6 0x20043588af91342 0x18bc1ba886f1122 0x26861b18309112e) (w 0x7e457cc2290479 0x1a640a080df0606 0x1dc29e872d0cf6 0x18bc4d086b116ca))) (q (q (w 0x21bc184889706ea 0xc261b188911002 0x14f64b185a71651 0x1592358c8af0621) (w 0x22cc57886030c9a 0x159639687230cf6 0x200444b862f169d 0x22be0e982db1122)) (q (w 0x110430189790ab9 0x1224222855512f3 0x223c3ff85650a86 0x18c035840b10ba) (w 0x22bc59185f500e2 0x3343ea80b513e2 0xb6c25181d31702 0x200402f80710f2e)))) (q (q (q (w 0x25e2244c88b1122 0x2b642c045658b52 0x45c32683fb0406 0x22be11485550226) (w 0x2cdc18883970d45 0x19c456d88ad15ca 0x1b7c457813f0ce6 0x8a437e84290d42)) (q (w 0x16a42b288b492f3 0x17d4591855512f2 0x102c42e888f0ffe 0xc4430d89628acb) (w 0x4fc33888ad12be 0x1b7c45748b58452 0x298236fc6fd0852 0x258c58382710c36))) (q (q (w 0x257c4688ae7047a 0x1c8439286c90d32 0x44c11485430e5a 0xefa392c8b5022e) (w 0x1e5c457c2db03a6 0x22d436f8725090a 0x137430985b90736 0x225c1ba862f0c2a)) (q (w 0x223c3ff88010aca 0x146c205885d1122 0x146c28a84890a2a 0xc241b1887b1116) (w 0x258c23385808913 0x281a2b2c2290aaa 0x2c4c598803715e2 0x16ac1cb839903a6))))))) (q (q (q (q (q (q (w 0x22cc46886030c42 0x1c8c390867b0d32 0x273c29f833f0e5a 0x18bc44b85f51646) (w 0x222c42e888f0ffe 0xde3cb840b0742 0x22cc4af853d0c05 0x2c8c29f87230e42)) (q (w 0x2d7c181453d8bea 0xff420e84b10c26 0x2bfc30a84f70ea6 0xdc29e889706ea) (w 0x17c445823511b6 0x1c43cb84a305b6 0x17642de861c806f 0x21ec24480368dbf))) (q (q (w 0x32201bc30906c6 0x13220cbc0cf032e 0x4fc2c0811107da 0x1cb4390867b12be) (w 0x14fc59188968e4b 0x2c8c29f48b58c5e 0x1d4c1fe87e892f3 0xdd457f861509ee)) (q (w 0x1c9445a8979112e 0x21ec46d85550452 0xc241b1888b006e 0x1b9c35140378912) (w 0x16ac2e083fb072e 0x258c2b285810c42 0x22cc4af88d10c06 0x1c8c39085f51646)))) (q (q (q (w 0x1ffc31788b5112e 0x8a42aa840b111e 0x225c57f8b008dcf 0xb6c43d86e70a7a) (w 0x122401b888b0946 0x1c43cb836300c6 0x12643a943638612 0x27644bc453d891a)) (q (w 0x2bfc25b889701be 0xdc1b18b0107ba 0xde43d83090912 0xdcc22c8ab71641) (w 0x10cc05180ca8613 0x13e45ba80b7092a 0x200422c8309156e 0xb6c07c83731122))) (q (q (w 0xd8e4af8a968613 0xb6c18484a3163d 0x1f54422879701f2 0x6b40d981bf037a) (w 0xfaa01bc87b006e 0xc2625a84b708aa 0x31a244c00b01fa 0x2dc24a850f038e)) (q (w 0x2b7445146e7886a 0x22d62f580368e4b 0x1d124bcc5f5139d 0x276618589a18d92) (w 0x262e27483571315 0x1a824e9c9d3074d 0x2ce2503c51b0a2a 0x145437e4a97856a))))) (q (q (q (q (w 0x2de41834ab78a36 0x179c172867b0d32 0x215c4ce87790ee2 0x1afc24086fd0bf6) (w 0xf544278649156e 0x1ac408b811307ae 0xadc53043078726 0x1bdc57586c90d32)) (q (w 0x120c321841709ce 0x1ac408b8113152e 0x27e256cc3070726 0x2b6455b884f0406) (w 0x2b6618383930d62 0x1cc42b081fd14c1 0x1dc42f286c90d32 0x2986310899d0ef2))) (q (q (w 0x262433782731269 0x29842f085fd0bf6 0x2b6435f84810906 0x1ac40898117060e) (w 0xc1e1148a970726 0x19be2fe82e51339 0x188a495c92b0d1d 0x241c29f4a618ef2)) (q (w 0x8a45558580920f 0x1a5409f4a978aaa 0x2aae26e853e8d2b 0x27c256cc2f90c29) (w 0x2a4c5488a4f055e 0x12142a14a4f83a6 0x2a46274853e890b 0x2b6e16882c704dd)))) (q (q (q (w 0x150256ec1f505f9 0x268a572c141113e 0x6a4d1c5f50c86 0x1e32573c10b021a) (w 0x2bae3f6886d149e 0xf0c53c82db0f29 0x17d40164af195ba 0xff42008ad6805b)) (q (w 0x1b44456830c95af 0x2b9e07e8ae69627 0x1db24ffc39313fd 0x128c210476d8c8a) (w 0x106a03fc07f163f 0xea2590c421006a 0x27fe1c989ff0da2 0x2e12591c0fd096d))) (q (q (w 0x1ff417f4b298452 0x2ce608883108ffb 0x18725a7c33f14ed 0x187247cc53f11f2) (w 0x29c0c94b658bea 0xb2405a80ca96e7 0x42c1be82fe9703 0x21343f7830686fb)) (q (w 0x6fc43a807710ee 0x22d441d886505d2 0x2e1e05980c4860f 0x42c25a84dd0059) (w 0x17d41c9898b0f96 0x6fc43b884d0fde 0x22d443a887d1076 0x185417c84b4805b)))))) (q (q (q (q (q (w 0x12c41814b898be6 0x183c23a821d0836 0x2e242ed8a390b72 0x2e2e246862711b6) (w 0x17c2c083ed0841 0xacc5798b850e8a 0x12342aa82291716 0x14345bd87cb0726)) (q (w 0x8d45c4850909ee 0x189c43a8877109a 0x22d441d81bf006e 0xc1c2c8802d060e) (w 0x27dc396402d806e 0x208c29f89a30ab6 0xc5c2f943078c86 0x190e01b802d0ab7))) (q (q (w 0xdcc4d1c10b05fd 0x1e3a4fbc4e90f96 0x21e41838487149e 0x21dc42687ef0fe2) (w 0x1dc4fb82290c6a 0xc1e18b859110ca 0x6f43e5837315e1 0x190a4fbc1ad0366)) (q (w 0x18d44fb8875060e 0xdc45a802d062e 0x1ff45af82fc860f 0x21f4321c3750c26) (w 0x22d411a8635060e 0xb601b802d062e 0x157201bc07316b9 0xfaa183c3d50b52)))) (q (q (q (w 0x2d142a048b588ae 0x2bc659782ba93ef 0x2bce1c8822d0615 0x1924427822f061d) (w 0x15f2597c6a30d3e 0x118e4fb846308c2 0x27de03e80890dfd 0x2d16066802f0195)) (q (w 0x16445aec6350be5 0x2e2e243854096bf 0xbc0564b8d837a 0x562017c0cb019a) (w 0x2e3e04780ad820a 0x2e46295848b0aa1 0x6940d182ad017d 0xab63538770817f))) (q (q (w 0x10225c9c0f702a5 0x40c0ac4b9588e6 0x49c3674b97811e 0x18b43084b998246) (w 0x2e762d886109737 0x10125cfc5a90c11 0x16cc2ed4ba180a6 0x266e1f9899a9747)) (q (w 0x13025d2c5df0981 0x1dc2384c53f0e12 0xd7445185f5134a 0x21c0ac49a589d2) (w 0x2ea605a81a0974f 0x7345d5c12702ad 0x15ac10e4bad80f6 0x13c0ac4baf807e))))) (q (q (q (q (w 0x177c3844bb182a6 0x8725dac9cf1767 0x299c44c4bb793f6 0x3fc043814e94cf) (w 0x2eee1f984c49773 0x15f24dac9b50a7d 0x16025dec4c511fe 0x27ec5d74bbf91fe)) (q (w 0x2f061ef84b2975f 0x2936455895f1499 0x176a5e1c6ed0829 0x295c30f4bc58942) (w 0x2f1e2aa855e94af 0x144c5e4c4a90e11 0x2cfc1d54bcb89be 0x15425e6c355167f))) (q (q (w 0x7c41854bcf8942 0x46c2614bd183de 0x4fc039878897a7 0x24a6189892897ab) (w 0x12d25ebc6370a99 0x263a5ecc4b3007a 0x6cc2a1498f811a 0x2f76074813a97b7)) (q (w 0x131a5efc1bf0275 0x3641e24be1918e 0x135c5ec84b517c7 0x14641c988c697cb) (w 0x164c57a880a97cf 0x1d045f4c3cd0792 0x2f8e0828be297d7 0x15225f6c1030789)))) (q (q (q (w 0xf8425d4bef8942 0x1d3c4c34bf18212 0x152c0d685f50726 0xd4416f83cd0796) (w 0xd443a789c297e7 0x1d3e1e683cb05be 0xf124e1c527148d 0x1244523c019001e)) (q (w 0x2fde1ab89c097eb 0x2fe62a884710351 0x18625fdc2870435 0x73c0a94bfd86f6) (w 0x30060e7815897ff 0x1f12601c09902a9 0xf2457a4c0582be 0xdec30a4c07879a))) (q (q (w 0x2fd624d8bf49813 0x12da5f6c0d917d9 0x143430b4c0b87be 0x36408483c4981b) (w 0x26b428c88c6981f 0x30461e583c90236 0x3044609c5eb1099 0x13fc5ec4c158726)) (q (w 0x251a60cc3c5182f 0xc940aa4c1b820a 0xc341c181111016 0x1b4436988ad0e62) (w 0x208416f834f074e 0xd45ad88550606 0x4141e683c707d2 0xce41c984b7078a))))))))) (q (q (q (q (q (q (q (q (w 0x306c3e281690372 0x214460a87a7020a 0x21745f283c51832 0x1cc4f54c15906a) (w 0x1ff24f5c3c70792 0x18ac30a47fd862e 0x306e286837b1833 0xeea60ec85d182a)) (q (w 0x1ce260fc32105ae 0x158c1798c218cb6 0x158e1e683c70402 0x2152611c031096d) (w 0x307c4058a9d0ac6 0x158e31586130b4e 0x230e5e988c30275 0x158a60fc84d0236))) (q (q (w 0xef22b1c2df01d2 0x1e9c1918c25839e 0xcec3fe88210ac6 0x30743e281690672) (w 0x2f941e28c150c56 0xa944ad456390ba 0x216c3f383bd0786 0x1ff619181cf054b)) (q (w 0x1f1407485eb183d 0xa9441081ad02f6 0x1e9c1e583c905fe 0x6cc46142a58ffa) (w 0x2142461c3cb0792 0x3a4461895b89fe 0x14343e24c158236 0xc5c4108c13182a)))) (q (q (q (w 0x5943fe87a7054a 0x36431586150c26 0x1ff60e68980854b 0x19d24c0c31d05fd) (w 0x301233ac3cb0792 0x19d626e86750372 0x1a0e178868302e9 0x36425a867512b5)) (q (w 0x19d641a85eb109a 0x2ae442842a5854a 0x19d41918bfe92b7 0xe9a06dc0db01b2) (w 0x6c419f86db0726 0xf243e28bd30e26 0x17ac426815f0796 0x256c08d88c28ceb))) (q (q (w 0x1f144108c1301d2 0x19d441a837b06ea 0x36415280db0f4e 0x1a0a06dc85d0ac6) (w 0xa9616f835d01d2 0x12d222ac455096d 0x115425a456396e2 0x208457b856288ab)) (q (w 0x2184274815b054a 0x19d63e288510366 0x19d43d38be30ac5 0xe0c61082ee8ceb) (w 0x208416f83510402 0xc9418e88351016 0xd442a81590646 0x12d425b817b07d2))))) (q (q (q (q (w 0x36c43083cd078e 0x1a0e1e28c0f10ba 0x230e35c87350ac1 0x3c01a817f0dcd) (w 0x27ac3c4885b08aa 0x1e9c0df84b509ba 0x12dc1f088490d06 0x2f9406d8675181e)) (q (w 0x2842373c851078a 0xbfc12a88210442 0x2fac599880b0642 0xf245e9870f0de6) (w 0x12d40c08c130796 0xf8401a8b5b1092 0x303c3738835096e 0x19d434187a7078a))) (q (q (w 0x57c5f2885d01b6 0xf1606d8be50cea 0x19d635382df1041 0x54a341cb13074d) (w 0xea2373c32303b6 0x216c5fa495b8572 0x2bde2fa891493d7 0x1d3c26e89eb17e5)) (q (w 0x17d418e882116e3 0x2dc62fa8b7097eb 0x2bda602c32314c5 0x1444607c5f5055a) (w 0x305616f83cd0796 0x2fd618e882117ea 0xe1c0ee81810a99 0x18cc4c089fb0672)))) (q (q (q (w 0xe845b8882117da 0x36c43083c517ea 0x17ca19ccbe510ba 0x1dcc39f863317d2) (w 0xf145fa85f5122a 0x2f9442e80db10c2 0xfaa19cc3390a22 0x2f8c27e84b71512)) (q (w 0x27ac56585850aa6 0x30140f486370646 0x21745f28339106a 0x275c4f34339878a) (w 0x24564058c070e86 0xf242c885931092 0xc5c33a4981878e 0x1d043ba8af7106a))) (q (q (w 0x17d41e683cb0e7a 0x208460a88348ceb 0x301c405831b0642 0x26042f985110cea) (w 0x164c48a46758c66 0xf2456588490be6 0x288a48ac633078e 0x208418b883506ae)) (q (w 0x5ec26e87c5054a 0x56c2a88549035a 0x19d448a817b8c66 0xf1419c87a713d6) (w 0x217406d886117ca 0xf2408d84c681b7 0x14a442642a58796 0x1c441e2c2a50673)))))) (q (q (q (q (q (w 0xf341e582df0bd2 0x153a33ac5110bea 0xb7c2f4491583c6 0x17a62fa83cd0796) (w 0x12d24c0c4fd0975 0x7542a849e78a02 0x2a5c15c8789094a 0x132242ac8550792)) (q (w 0x2082097c12f0806 0x16c42b84403862e 0x2f8e0e5854c96e3 0x17cc30a82f91571) (w 0x14ac2a44be589fe 0x16c42db83ea97d3 0x11b424d801497db 0x2fd62a6855309b2))) (q (q (w 0x30760e881270351 0x2f5260fc073027d 0x103a5eac1ad03aa 0x2f542a88c2788fe) (w 0x1c4c387867b0de6 0xf1c1e583c917a6 0x30743d3811b0a56 0x5a429580bb0676)) (q (w 0x135c27e8501002a 0x2144319801110b6 0x2f546138552983b 0x1c4c387867b0de6) (w 0xf2c1e4811b17a6 0x7445fa4bd5878e 0x307442d8bd50f4e 0x2f5642688510c66)))) (q (q (q (w 0x46c0bd851117c1 0x1284565831d0f4e 0x5ee1c983cb0792 0x1d3c26e84a117e5) (w 0x17d40bd8821182a 0x154433a87a682f7 0x19d62c884a1180a 0x19d441083171595)) (q (w 0x5ee0bd883503ae 0x19d63a286c91309 0x108a5f0c59117c9 0x20c0e8842112d6) (w 0x25ac0ca891897e7 0xc9c042875d0846 0x36c42d84a117e6 0x21842f98be10742))) (q (q (w 0x2f54424863302f6 0x36c2f5884d10a2 0x136426b8bd69233 0x75c5c88a73002a) (w 0x20d42c8891897c3 0x216c0bd886117c2 0x21445ea88490c66 0x36e06d85eb109a)) (q (w 0xe4c2f484031069 0xf245e98c110e22 0x8a4508417b8796 0xc8441087a71016) (w 0xf2c1e483170646 0x1b143a08c068807 0x20844058229137a 0x30443d3831d064a))))) (q (q (q (q (w 0x17cc20188350726 0xf2c1e48bd28807 0x21342c884028bd3 0x26b248cc0db0bd6) (w 0xf2460387430e22 0xf244d64a118796 0xb642ec4bd58796 0x11fc24385bd0f12)) (q (w 0xf1c1e4840f0afa 0x1bcc3a08beb079a 0x202c5ea83c78e1e 0x213448c88491422) (w 0x2bda3c4c0db0bd6 0x18d441a89198a32 0x189c43089ad0e1a 0xbc2386c3cb0792))) (q (q (w 0x1c343c44a1185be 0x36e2f5884d01b6 0x1e26040831f04ad 0xee25eac101128d) (w 0xd741784be18736 0x2fce0d883a697d7 0x259a5fac5291225 0x36c42e44d989b2)) (q (w 0x259e00a89ea81b7 0xf245e981d10f4d 0x5452349eb8796 0x94415483c0948f) (w 0x124442d89669823 0x291a60ac45112cf 0x14ac2a84a4790b6 0x305660a8a47183b)))) (q (q (q (w 0x24fa613c52b0a95 0x1494523493f8c62 0x1b02614c52b148f 0x17d43a74c2b8d4e) (w 0x30b622784b28e9f 0x154a617c1e90aa1 0x30c627e863303a2 0x6b409d80df08a9)) (q (w 0x1c4c33d84fd0aa6 0x30c43d382a50236 0xf12152c5110672 0x20d457b87730cb2) (w 0xa94314863710c2 0xa9661887a70a22 0x152219cc63310b9 0x2174152833909fa))) (q (q (w 0xce61c9830c854b 0x30c608d83c585be 0x161442a80771091 0x72c3e248558b22) (w 0x2f944308a2306ae 0x202c3d3883510aa 0x6b418d831d062e 0x21560eb83268f8b)) (q (w 0x137427f874f10c1 0x2154190874f906a 0x1d3a42ac82110ba 0x208442e88550646) (w 0x15242a884dd0f8a 0x1d3e42e82a51852 0x15442a985251829 0x1c442f5884d13d6))))))) (q (q (q (q (q (q (w 0x164c4058c070e86 0xa9442e874f0be6 0x1d3e27884da854b 0xa9642e86330549) (w 0x259a3e2c46d148d 0x1f1415280db0e9e 0x36e152849b054a 0x17ca152c4511859)) (q (w 0xd44177474f8646 0x21563648a608f8b 0x303a4b3c8fb0c45 0x21441e683cb0a32) (w 0x17ac42682df01b6 0x1d4604c8750879b 0xc7408381551816 0x17a426387a70222))) (q (q (w 0x146457b87730cb2 0xf2c1e483cd1042 0x17ac42680db10a2 0x36c2018850879b) (w 0x189c2f5884d0b22 0xf361e6840390c2 0x36c428817b0be5 0x18d42f5884d0b22)) (q (w 0x5ee20183cd106a 0x18d40bd874f0f4d 0x5ee2c883cd106a 0x17ac42685191131) (w 0x202c60387430e22 0x18d419185f30b26 0x212406d88510796 0x194c42643cd82f6)))) (q (q (q (w 0x36c42883c90bd6 0x202c11483cd106a 0x40425a44038b26 0x17ac386884c90c3) (w 0x194a4f5c0db10a2 0x21441e48a478452 0x202c1e6883501b6 0x100c4f585f3064a)) (q (w 0xf1c2f443cd9826 0x21440bd88490e1a 0x36e1e687a701b6 0x127c1e3c0a7019d) (w 0x36c599880a8807 0x1e9c2f4870f0de6 0x304c0bd8849079a 0x176c23785d281b7))) (q (q (w 0x21643f28af082f7 0x36e06d885c879b 0x161c2f4c3df0835 0xe9a386c3fd091a) (w 0x4140aa47a78372 0x15cc5fd856e8fcb 0x27ae250842290b3 0x552530c0f71815)) (q (w 0xe92578c035007a 0x3d41804b338566 0x1d440aa4bfb842a 0x301e1a883a68ea3) (w 0x2432045c08b0839 0x23341874c0f8236 0x1414053818a9827 0x260c29b899c982b))))) (q (q (q (q (w 0x30a61c985f51312 0x1022492c2bf1249 0x106c211847500a6 0x11342668428985b) (w 0xe5c1cc89349867 0x30de01f821a986b 0x30e62b8856f0506 0x307a61dc6271739)) (q (w 0x185a61ec1bd0236 0x643834c3f86de 0x31063da800f002a 0x5a2621c0fd01b9) (w 0x125c00a41698676 0x2334186433b8916 0x311645588ad0236 0x1814013864d1865))) (q (q (w 0x30ce177860705e2 0x12da623c1690345 0xd744be4c4981ee 0xd6c303497d8bea) (w 0x244627e89109897 0x31361c9851912d9 0x313e34788ad1309 0x17c1f68b1f0efd)) (q (w 0x2b3411e85810572 0x2614362863f0e82 0x7b40f881ef0b22 0x1f6418b87e103e6) (w 0xfcc329477f8636 0x7c43e24b1f83de 0x17ac3f747c583da 0xe4c4ce851918a3)))) (q (q (q (w 0x17d43f081f103de 0x314c313880298a7 0x18cc3f94c538c6a 0x1b441d24c5398a6) (w 0x26fe28c89be98ab 0xfcc55788ff0989 0x13a41ab89ce98af 0x7bc1f9858098b3)) (q (w 0x31764af8c5b83e6 0x157a3b1c10d0ec5 0x79c0664c5f8b4e 0x243c2604c61894a) (w 0x318e2b087f6921f 0x2b22632c0710281 0x16443f54ac9820e 0xc3a634cc5b18cf))) (q (q (w 0x164c2f94c6b8236 0x17ca637c31b18db 0x313c11e477f8efe 0x7bc3bf87eb00ee) (w 0xc743ce81ed03e2 0x1f642f983170fc2 0x1d04634477f98de 0x46c1878c4f8d8a)) (q (w 0x31be3bf81f103de 0x1faa638c1cf0785 0x313c3bf4c7398b6 0x7c40f789848eff) (w 0x1f841ba8c24989f 0x1dfc5e8838b189e 0x3144637879d063a 0x189c3ff477f8ffe)))))) (q (q (q (q (q (w 0x1dc633477f8efe 0x31be361861e98cf 0x7a41e04c758726 0xe2c03b82b30f3a) (w 0x1a645e88b3d159a 0x316c3ec87450d92 0x2b2c3f58a630b26 0x298e2f587ef0c6e)) (q (w 0x298e5318c4f0fc1 0x31a463bc6330be5 0x1fbc53186c50e82 0x24743f54a638bd6) (w 0x2cf462d83ed00be 0xc6c3ec81f30b02 0xc3c36287410c7e 0x1fbc18e879d0236))) (q (q (w 0x7c40f78a630bd6 0x24746338b3c923b 0x46c18786c50c7e 0xc6c18e87d90f3a) (w 0x1fbc0f881ef14c6 0x1d0462d491d8bd6 0xc5c4734a638d8a 0xc3c08d879d0222)) (q (w 0x17ac3f781f103de 0x8f462e868e98b7 0x7bc5318c5b00be 0x1fac2f587ef03da) (w 0x2c7c3f04c5b8b22 0x1fcc2c887eb18b6 0x2c7e2f587ef123a 0x2c7e58f85930fb1)))) (q (q (q (w 0x316e0f881ef18d5 0x31762fa85190c39 0x7c40f785f5137d 0x24743f985eb0fde) (w 0x2d7a3bfc77f1006 0xc5c5ae47ef862e 0x1dfc3f047f3963e 0x150a3bfc7ff0fe6)) (q (w 0x73c5f047f3890e 0x26fe0d78140923b 0x40417a835d0f75 0x1f740f681f101be) (w 0x16a41ec42f58efe 0x7b400185610abe 0x3bc33486e103e6 0xc0f8835d05e6))) (q (q (w 0x1dfc3ee81ed000a 0xbbc4a581310e62 0x7c43f58c0b0fee 0xbd43bf87dd03da) (w 0x298c18740039296 0x7c40f786e70222 0x1ffa002c7e10ffe 0x143dd46e18646)) (q (w 0xc3e282ef06ba 0x1f744a581ed05ea 0x318a001c1f10efe 0x7b425b8c0b07a6) (w 0x1b143a08c7303e6 0x7c40f7811b061e 0xc3ce82f301be 0x1dfc3ee81ed03e2))))) (q (q (q (q (w 0x316a001c7311296 0x1f82002c0030d82 0x1dfc3ee82f5937a 0x1b840f780030d82) (w 0xbd2002c0050f3a 0x7bc63485f30c6a 0x1cf4360877f0fba 0xe3ff80050006)) (q (w 0x1eea002c33f12ad 0x1b8630a82f58a1a 0xbbc179833f01d2 0x1dfc3ee81ed03e2) (w 0x1b044a580031006 0x18ac191879d18b6 0x18ac2f980031006 0x1b82373c0031006))) (q (q (w 0x252c177833f069e 0x7c40f789850d82 0x200c3bf87dd03da 0x314c37387e10006) (w 0xcfc17a86188dc3 0xbcc17785a701d2 0x37c3ad42f58abe 0x196c39882f30ac2)) (q (w 0x1fdc55787450e7a 0x7bc2cb858d0fd6 0x1f740f981ed03e2 0x1f82373c6e10efe) (w 0xe8c06f8151039e 0xbcc177811100be 0x2f441878b3d159a 0x7bc36486990cb6)))) (q (q (q (w 0x1dfc3ee81ed03e2 0xf020f7c6e70fb2 0x313c3f08323039e 0x2f44566838b0566) (w 0x1acc35c88ad0c7e 0xf4c25b80df05e6 0x7c40f787390ac2 0x1f6431381f303da)) (q (w 0x1f7400188030dce 0x1cc417a41ef8efe 0x1e7462d86c11296 0x7cc0f681f103de) (w 0x200c313877f0fba 0x16143fb40038006 0x3092001c6e10006 0x2640a841ed863e))) (q (q (w 0x7c6236855283df 0x26b20f9c5fb0d4d 0xbd65aa84610bbe 0xe62880030ffd) (w 0x174c2ed846f0b8d 0xacc19f83c288c3 0xe00187fe8dc3 0x2fea0f0c1e11829)) (q (w 0xc7453746e78632 0x1d2e27b874a8eb7 0x2f923b3c0170ecd 0x6e44c5477f8c52) (w 0x1eee15f8c108f3b 0x1e5a3e2c1c716e9 0x217a04bc81b012e 0xe0a3ecc81b010a)))))))) (q (q (q (q (q (q (q (w 0x39c58143838aaa 0x14344a247dd8006 0x29744cf87aa8fc3 0x34c02686bc8fd7) (w 0xbcc17782930662 0x196c4d9830f0476 0x8a416f86c90d32 0x9cc17746bd8006)) (q (w 0x1a6432d86bd0476 0x8ea35ec22905be 0x8a45a1829f1256 0x34c32447f792c6) (w 0x15841878029009a 0x252c39888ad05e6 0x36c16f86910d1e 0xc11482010aaa))) (q (q (w 0x1af401082f2809b 0x34e06d82df0cb6 0x94206844b07b1 0x34c39c85610abe) (w 0x1a8c371804d047a 0x1fdc2aa82290b02 0x258c2cf820105be 0x12b436546bd8006)) (q (w 0x1b741ec44ad8bfe 0x1c122ffc44b0dfa 0x9dc35e85ff095a 0x15842af840d0896) (w 0x159406d80d30e72 0x12411d89630b3e 0x15541148581047a 0x81c17940d38006)))) (q (q (q (w 0x8ac031823c881b 0x16e416985da8457 0x12b6114830e8897 0x20ea2b2c6270fc1) (w 0x11fc20a45ff8bd6 0x1d0c28889d70a92 0x8a408d8aaf0cae 0x1b2e27f807707e6)) (q (w 0x282428c811b1151 0x20fc2b286cb107a 0x189c2c285ff07e6 0x20242c8883900ee) (w 0x29ba2ffc7a50b26 0xc740838a9f175e 0x17fe2c985ff0d97 0x20f4371c5190cad))) (q (q (w 0x17ac41d811b0efe 0x22ac60947058bfe 0x183c18147ff915a 0x112c2e88c0b043a) (w 0x37c210878708ea 0x4fc09d805f00e2 0x123411487ff0ce2 0x142427b8b0511b6)) (q (w 0x202438288391712 0x20f428c85651412 0x17ac41d811b0efe 0x112e31385ff0f4a) (w 0x88410a8aaf107d 0x278a2b2c25704b2 0x15545de84150b7a 0x27dc07e8757107e))))) (q (q (q (q (w 0x1e1c16c856500be 0x19ec3798741187a 0xfcc26287130e1e 0x112c18d89211072) (w 0x20f441d85190236 0x189c2ff877f0bd6 0xc742f9444b8f4a 0x112e31385ff0896)) (q (w 0x1ab22b2c8c305e5 0xf3600182bb079a 0xcce19883330615 0xfaa2ffc9ef0afd) (w 0x15f201fc03f0ad6 0x15f62aa856b87e6 0x2d8a356c11b0279 0x45426047059112))) (q (q (w 0x130e1f984c28eff 0x200e55789a1061d 0x230e08e82e7061d 0x2e9a106c2710419) (w 0x2edc537492b8206 0x7a40ac4945820e 0x41c0468c0092af 0x143c25c498b862a)) (q (w 0x41c2168439079e 0x48c38a499f83ea 0x92460049ad824e 0x262c3c4899e8493) (w 0x5623c4c37306ea 0x12221dac3b5048a 0x85412b87890132 0xed60838315076a)))) (q (q (q (w 0x30023c4c31514dd 0x1e2418a81070486 0x262e18a8a8c8487 0x90c4c582490769) (w 0x90e18a81070f12 0x92616f83511851 0x14ea0f8c1f10a99 0xe921dac4cf09a2)) (q (w 0x133e1c982df1626 0xc34185804b0241 0x13c02984c889a3 0x22e1f0808a933f) (w 0xc28e851f1269 0x1504221853e93c7 0x27be0018a648887 0x18f241bc003106d))) (q (q (w 0xc003463d8006 0x19060018640800f 0x277a326c0030c99 0xc32449df8006) (w 0x1a8e00186a28c93 0x1a7a352c0030d49 0xc323469f8006 0x195600186548c8f)) (q (w 0x2d3212dc00304b5 0xc49a49f78006 0x29760018b78926b 0x2ba2531c0031661) (w 0xc5ac4a658006 0x213e001884e94df 0x30d2566c003165d 0xc6194ae98006)))))) (q (q (q (q (q (w 0x2c0e2f588108007 0x1c62589c4430851 0x192435147198d3a 0x21d41008810963f) (w 0x21c42438798965f 0x2cf62e385d49663 0x1752588cb110ef1 0x197a5a1c28704fe)) (q (w 0x1a325a6c0790c7a 0x1c52105c20b0c92 0x220c00c800f002a 0x2d66326842896ab) (w 0xe9c1d5838d14b9 0x2a460dc8a9096c7 0x15fa5bac1df077d 0x2de64af830f0bca))) (q (q (w 0x17041cc8c6f1365 0x6540c94b89845a 0x80417941918322 0x95c0198250832b) (w 0x1a6c38b84ec8067 0xbc4013820a89db 0x99c1c2420b85de 0x144c37e438584ba)) (q (w 0x41425d47178a2e 0x46c1864ba787c2 0x168c3094baf85be 0x2f461148802976f) (w 0x2f860ab80d702b1 0x2d625f2c2291365 0x2dea5fdc11d023e 0x156c61b4c018bd6)))) (q (q (q (w 0x18d42c2856f0ae2 0x222444885a304c6 0x9f41a486a28ab7 0xbbc2af804d0fee) (w 0x1a3c4a5873112be 0x2254100823b0d22 0x2edc417822905be 0xacc1db83b1062e)) (q (w 0x20642ad85550b36 0xe5c13e86bc809b 0x252c16f8be505de 0x157c347895f115a) (w 0x155410086910e62 0x10dc21d8c008763 0x1a4644883b78862 0x18d4365c6cb0be5))) (q (q (w 0xfcc03b8a968fef 0x17cc3fb8c4114ea 0x1a4421d84370862 0x156c15988190c6a) (w 0x1a4646d89448877 0x255a21dc43b1121 0xec411d47f7820a 0x20bc4a2c2010452)) (q (w 0x20642ad82b30876 0x10ec02688908877 0x10ee27f8882809b 0x902026c2d70099) (w 0x46c3ff455b931a 0x300608d84c4931b 0x1f4e44a8c0d0fa5 0x2f4a606c1f90ae1))))) (q (q (q (q (w 0xfaa608c30f0bce 0x30dc2b74c15806a 0x168c1318c258ae2 0x30ce25586a69853) (w 0x13020adc15b0349 0x15c5344c35823a 0x30de280854a94d3 0x36601e80d907a1)) (q (w 0x14640df811b13fd 0x14645f384c493ff 0x2344505830a987b 0xd441a787d2989f) (w 0x8223e9c33f0b46 0xa7c49a4209804e 0xd041a686a498a3 0x2344452889898a7))) (q (q (w 0x242c1d24c5b9156 0x133c08d83b69217 0x210c159882f0fa6 0x18cc4414c63809a) (w 0x17ac43c89ff18cf 0xacc631831b0be6 0x318e02688911086 0xbfc3068185070d)) (q (w 0x41c476824502b2 0x13413682630eb6 0xa136c3250be6 0x166c2fa8af70a3e) (w 0x2252001c2df10b6 0x252c45980030c4e 0x1b4c08e811f11a2 0x1f4c1d284cf0da2)))) (q (q (q (w 0x21e41c9826d105e 0x13442182b30bd6 0x318c3da83250be6 0x25421040039122) (w 0xfb41f987b510da 0x220c43c865313fe 0x17cc31985cf0bd6 0x9b602688430566)) (q (w 0x129444185190d7d 0x17bc43c85d108fe 0xc743da859b8bd6 0x22244a2882f04da) (w 0xb7415985a30b4a 0x210c114826904c6 0x166a329c819009a 0xc743da85a30b4a))) (q (q (w 0x8a43298c2904da 0x98c16e88191086 0xe0018269009a 0x1baa136c5191335) (w 0x24d21fdc3fb0c9a 0x19aa2cdc34506aa 0xc44846538c82 0x19ae1f98a668007)) (q (w 0x1afe1fc811f1529 0x1ed2375cb350615 0x2a5c4178077063a 0x222440c82b3128a) (w 0xc53a83f30b0a 0x79c59c81568fa7 0x1dc3a287b50d92 0xe4c54b8aaf00be))))))) (q (q (q (q (q (q (w 0x210c15987d30452 0x161444482dd1032 0x1341318a7507e6 0x220a0f3c00304d2) (w 0x29d41f981e7148e 0x13442188190006 0x22440018593076e 0x22ac4af866a8007)) (q (w 0x79e17583aa809b 0x168c2d280030ba5 0x98a134c63504c7 0x1d5431142dd8c4e) (w 0x46c1c98be7119a 0x13744db43b78a32 0x41c57b84b50eee 0x175423f88951086))) (q (q (w 0x1694001826905ba 0x17ac43c85190b46 0xbbc0fc82508cd7 0x884114865b1032) (w 0x2bdc16f82490ef2 0x21e428c83510006 0x225413488430bd6 0x19ae335882f05ba)) (q (w 0x20bc3e9c2290491 0x19ac192831d1032 0xb7444a82691086 0x2672335c26318ce) (w 0x2f9c61e88cd0af6 0x46c1c983b70a32 0x17ac43c8c67076f 0x9a442182630bea)))) (q (q (q (w 0x19ac3da82dd112a 0x9a626f89ee84c7 0x98a16ec1f905ed 0x13453a466b8b26) (w 0x80411482ef0d66 0x98c28c866b1032 0x98a21dc43b05be 0x10ec444485b8b0a)) (q (w 0x20bc2f5887910b6 0x2edc3088375067e 0xf0221dc5a30c56 0x1bb40d688d11506) (w 0x11fc5a9807704da 0x164c2eb83f31032 0xc2d185a514ea 0x55a136c51904c6))) (q (q (w 0x4440f286ed147e 0x8a432b87b5009a 0x206423f84a704da 0x164c2eb859107e6) (w 0x10dc21885a514ea 0x10ec44a80030b46 0x146429982630bda 0x1d0a0f2c5eb10f2)) (q (w 0x1e542c080750dea 0x206423f84a50452 0x29d42c985d707e6 0x98c00185a30b4a) (w 0x21e40f288830aaa 0x79613185ed0bd6 0x98c0f285851111 0x22642f1856a83cb))))) (q (q (q (q (w 0x31743b986590e7e 0x281c4ce426d8a32 0xd241dc86a30716 0x146429d4431867e) (w 0x12dc080850e886f 0x19ac40c443b8966 0x7945238842894f 0x29d443c83f3094e)) (q (w 0xae454b456b84c6 0x220c252879500ea 0x210c43c83f30ad6 0x222453a84a703ca) (w 0x16942eb82630b0a 0xe2f580030b46 0xa0f2c10102a5 0xeaa001c2630bda))) (q (q (w 0x23343aa44a7920e 0x46c57b856b918e 0x240417745a38726 0xbba2d2c2df17ca) (w 0x17c400145ed8402 0xe4c594400384c6 0xeac4c8824084c7 0x1bd602a84048cd7)) (q (w 0x2b323aac06d109d 0x213c34f479581c6 0x206619f82f08f6b 0x215a417c5191801) (w 0xb8417748438716 0x21b6172830a90b7 0x187628d85bf0c39 0x12fa43cc5011489)))) (q (q (q (w 0x220e1f984a90a3a 0x150a3a3c6470e8d 0x222624184170892 0x1b403286410d55) (w 0x1dc20b46418576 0x241e25589de912b 0x198603c86610d3d 0x28324cdc1bf180d)) (q (w 0xf5420749b789d2 0x1240238c1093ff 0xe3c35140478236 0xc4484049872a) (w 0x22460848a308007 0x132506c5dd0afd 0x13942424a3f8452 0x291608f89de890b))) (q (q (w 0x3be31e866701dd 0x15fa333c22f0d7d 0xbba2bfc297053e 0x196c1d289b3046e) (w 0x19b211bc6db0d92 0x1ff2003c4d1000e 0x76c0f244d18202 0x19b60e0895a83cb)) (q (w 0xe9235fc0550345 0x47c326416f82de 0x29d62d5860494cf 0x83611e820d047d) (w 0x2a0e100834f05ed 0x96e1b0825b0d99 0x1c021b0c35514e9 0x845b046cd8106)))))) (q (q (q (q (q (w 0xb7c0fd88be94eb 0x2cc02e48bf8402 0x216e1a4885a80bb 0xbda058c29d0161) (w 0x160a14ec1fb06b2 0x11d42e845838452 0x2a5e08e8ae0952b 0x5ce0b98171074d)) (q (w 0x25aa137c00304dd 0xc1cd496b8006 0x277600189dc8737 0xdba229c00308a5) (w 0xc4f8436f8006 0x297e0018a5e93e3 0x29e2140c0030501 0xc5494a798006))) (q (q (w 0x2ad60018ab49527 0xdb255ec0031579 0xc007436d8006 0x212e001884a801f) (w 0x6200ac0030029 0xc3e240198006 0xdf6001837c8f8b 0x2b6a527c003149d)) (q (w 0xc56b4adb8006 0x2496001892495af 0x30fa19dc0030675 0xc48e4ae18006) (w 0x247613e8ae88007 0x1eba594c1230e01 0x1c7a59ac1cf03ae 0x3d437f4b39801e)))) (q (q (q (w 0x2d8600c870096a7 0x125c245833b001e 0x7240eb87cc8677 0x6400a8b38976f) (w 0x8442da85769673 0x1eec4f842118b12 0x6436747bb842a 0x24941e04c01801e)) (q (w 0x2ec62381a8980f 0x28c02040bb824e 0x30a61a8860a9823 0x2d86007801516c1) (w 0xbbc10582710749 0xd041a686a2987f 0x318e1ab87be988f 0x1582633c1bb0ef9))) (q (q (w 0x7443e64c698aaa 0x7343be4c6b838a 0x16545e24c6f838a 0x31e605a80c498e7) (w 0x31ee16182cd04dd 0x9ba63ec59504a6 0x64c0c680a502c2 0x5400d4c7f86de)) (q (w 0x134a640c00f0032 0x16542ec44d38bee 0x81417745f78942 0x546004c83869a) (w 0x165461685f69803 0xb2c1cd4c8585ae 0x7b60f683c30597 0xde41b489251569))))) (q (q (q (q (w 0x95c2c4821e924b 0x9ec177424f849e 0x321e24685c684f7 0x278a47fc8ff0985) (w 0x49c42f4c8985ca 0x1fca646c1231917 0x2efc5e947f38382 0x2f4e08d813a977f)) (q (w 0x175a647c52b0ea5 0x14442f4c918b8a 0x32563168b9c9927 0x1c0264bc59318ed) (w 0x17ca64cc08d0102 0x32762c98c9b8c4e 0x17f417282ad16dd 0x2dbe091871e855b))) (q (q (w 0x1afa64fc5ab13c5 0x1db409f46bf80b2 0x2ace559813e8edb 0x1c443a087770c49) (w 0x147c2df84bf0e1e 0x140c59c462587ee 0x49c5944ca189e6 0x108c23584089653)) (q (w 0xfdc5de4ca3883e 0x295c5564bbd8a3e 0x2ab6151823294af 0x16b20ccc1990319) (w 0x12443a945ad8e8e 0x270446989188e8f 0x329624d855291a7 0x62a653c325192d)))) (q (q (q (w 0xc944814ca982c6 0x7d40fb82509957 0xfe41fb8b58995b 0x32c60118412995f) (w 0x1dc2659c0b70199 0x81c58f41f383e6 0x13cc2818752996b 0xe341c88b1e8a07)) (q (w 0xda41cd8c06996f 0x7b60e781ed06f2 0x96a4e4c38b1391 0x1bfa12dc33104f2) (w 0x4ea13cc123024e 0xdbc30a4c078ce2 0xf0c16583bc9973 0x34a165c1d7124a))) (q (q (w 0x7fc45f492592be 0x26e64dc84c0917f 0x2492552c4871549 0x157c39c872f0d32) (w 0x249616f85550402 0x55c0a9808316a5 0x279213ccb9704f2 0x6f463249e5837a)) (q (w 0x18ac18b864296a7 0x2e446508bd68c87 0x75c3158a731196 0x319645f82f294e7) (w 0x32d2650c9f50279 0x112c40f4cb5840a 0x2e605c826e9977 0x15ca65ec08310bd)))))))))) (q (q (q (q (w 0x255265fc3e30432 0x1be24aac7ed0132 0x330600c800f002a 0x2fe2661c9f505ed) (w 0xb2452a4bf98a56 0x32f60478cbc94ab 0x282a662c5c50ba1 0xe4c4c483a71236)) (q (w 0x16c461c8a9c9417 0x1f3261cc5850c4e 0x13ec30b4cc78362 0x33261f98a4689f7) (w 0x332e10082df01a5 0x4fa666c28f1269 0x1dc572406380c6 0x7ec1774ccf837e))) (q (q (w 0x334e033823e99a3 0xb7c1c9890b05e1 0x335603d885e9217 0x2f3a43cc1cb10f1) (w 0xc7c0f64cd78c66 0x336618d875683db 0x32ba05dc0110175 0xc4c3dd4caf8792)) (q (w 0xab61cb82ac8f77 0x268a069c20101a5 0x24841f549a38702 0x115c2f9856717b2) (w 0x18a427f86110966 0x2ee21a80ba8acf 0x1ab2165c6310595 0x6b455d46ad80ee)))) (q (q (q (w 0x149427985489577 0x2e460e88b9099b7 0x33760dd80730281 0x34a480c90117c9) (w 0x323a66fc95f0c7e 0x26842c04c8f8a4a 0x33860d8813a8b03 0xbca4bac9750ce1)) (q (w 0xfe42634ce383fe 0x6e40df879a898f 0x2efc2f28a0e99cb 0x6ec3b64bbf8236) (w 0x5bc1d4476d80e2 0x313e4568c4e82df 0x153a673c08702a1 0x323c2a74ce98926))) (q (q (w 0x1d04375454f8396 0x1bae389870f0d92 0x22ac3228047027d 0x11e36886d5115a) (w 0xe4c2e0885515e5 0x122e2458c2690ab 0x2dba613c36d0c29 0x80445e4b6f824e)) (q (w 0x231409d48bd80ee 0x4ea462c4ab022a 0x2bfc64748a7914e 0x13dc2848c0099d7) (w 0x33be07d894699db 0x678c89f0275 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,58337607600936672474448025),(2,1153060607592603709),(3,6287759922768338561930628631150596),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,8412530502476195242009),(23,515044718053547161499015979150),(25,8560118009301034123397),(27,12101501001654058819601),(31,1049450876786745509),(35,11843201526082977316871),(36,1819512527936544812),(38,1860038328989589542),(46,7305658333200229924999),(49,10330361346455935041543),(63,1044945627757289607),(69,936859236700397701),(75,1117003217700716560),(84,108313439240333),(86,828750302635163781),(88,1216014784571498502),(92,837764099563708551),(93,8191286701821307068551),(95,67102983767830900373586054),(105,108209781782893649969094660),(108,7342691439533838475398),(109,67),(119,19948309149407446254534660),(124,118209647976595),(151,122060220784775),(173,999903581619535899),(180,981889732597473426),(183,11806208975237974040597),(185,11806335077677747380245),(189,1153051262549876912),(200,8228238752157111845004),(202,11363649242107862130708),(203,7674638251220450508936),(204,66497967581805463070761108),(240,8301958157414907936913),(242,869295893689606294),(243,96716463884617087231197205),(246,9445872482559229968537),(247,7416352313939464470676),(248,1153045214430617760),(249,1724932539460239410),(260,10773132750418941878293),(261,51177306242105847302383458256748167174),(262,732948758531360015135107252228),(264,125907236135081),(269,810742502202318980),(270,1026915284316102788),(271,1026919682631049348),(277,1333088032106160135),(281,11678310534),(283,130868618329269356206637097),(289,1008912431551160473),(292,563003284097769510),(295,455616342612931225477283119236),(301,307041168638461097597651427356),(305,292760366809874440),(308,309518561091926601535249137708),(310,563010433071112265),(311,102266259734690),(316,60755606814121268473962560),(317,11363685274753373192237),(320,77380550686333686760734924),(332,170427658133519),(334,11363433064927097757716),(336,128452426897000134244352014),(338,1712333),(342,60479716868155),(357,9335065917328412975266),(366,1387199398966370324),(374,1387141674136010772),(378,945892588104166460805685567520),(387,13134644785966536564809),(388,125357748551812),(409,170428396429350),(411,126035017979635242799349786),(412,170428664791062),(413,9298172442926567202940),(414,104466222637213),(432,14020088513049668362285),(433,227062506602534),(438,1139514621721690274),(439,1139514621251829917),(446,828761848916754589),(449,1603336997244936233),(450,864795044384989340),(461,106115691282594),(463,8191219155523746316430),(472,163284255154217),(474,1585320401255948368),(475,549492486692151321),(482,170428664815638),(483,62871706577752443885592712),(486,1176501089039917271056484411686916),(487,887298196832829572),(488,896305396087570564),(492,1459208065542299652),(493,1459221259950268420),(501,1026932878649892996),(509,212949263467218831024366600196),(513,7563957791726800871560),(514,113263121064070),(515,117661167575174),(516,117661570228358),(518,11363649242107861958661),(532,15053020595190753755202),(534,923326993851793540),(536,9692973127868564347060493724656994452755583494132507901001766),(537,932334193106534532),(539,1585320401323090000),(540,986377388634980484),(541,9298167939326604247193),(542,119860593524899),(545,1585320401457225760),(549,1139547607808778304),(553,77380550686333686760472748),(554,1679508),(556,68916889186249586876088477),(560,1153051262549622958),(561,13209454077727453339680),(578,12987070831176427241489),(580,125357748822163),(581,1013430876330598560),(595,29319919527907518755242016),(598,170427658084374),(599,1837518131762454546),(609,1540278906820042774),(611,12617996332616565047303),(615,292766964685078550),(616,905309847033135249),(617,126035128804232467466305562),(620,1153045214363123867),(630,262472305979671133941301526556),(637,1139540462795194525),(641,1139547060267884750),(670,136354073288905),(679,77380403053827703516528797),(684,170429872848918),(685,1391638675888308232),(689,1135030266030686356),(690,30528992813381748808515604),(691,139104932864184),(692,77380587629359778128920757),(693,1724930340168384534),(702,1612349146516873289),(703,196819158556719),(704,170980635361318),(705,196819963920425),(717,2535563670948496279326200072478766),(720,208915598762076),(721,563001636306821145),(722,279256165802909732),(726,32947139744644019507281964),(727,1639378441399271468),(733,1135037413527748780),(739,16040706222),(756,1044961021591625926),(758,11363649245956354228265),(763,9445804946159153053865),(767,1612459098283425830),(782,210014908981327),(786,47834259382334),(798,1751936540138848260),(799,3481897),(800,12130544221903226470881691335905116169),(801,9335174022961527431336),(802,3449113),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,9482747976100154253448),(808,15385147558008749203476),(809,25994340200031293565616132),(810,1769972931565568044),(811,423386198627917846),(812,3449175),(813,3547445),(814,227055459901478),(816,17613731421256547063769279142847102980),(817,3318031),(818,3547409),(819,196835533316103),(821,19647258394221893753503752),(822,11806353092076256960529),(823,51681207738406),(826,197366699671590),(828,3514649),(829,3547417),(830,3219739),(831,3350811),(832,3416349),(833,2398355985747843219478),(834,3514653),(835,3547421),(840,8412620622303874842777),(841,4058707070319363227680),(842,1337586683192983560),(844,3547433),(845,14352044320389790793794),(846,14794766178158820032578),(847,1783483730447679532),(848,14942340130748496445506),(849,1819512527466643500),(850,1842030525603495980),(851,1878068121400131634),(854,10330568534579856220180),(856,2287567419519688425480),(858,4611978786491584528416),(859,3121461),(862,13208323652227797712937),(863,999908529421893767),(865,3137847),(868,3547447),(869,9445854463213723517081),(870,76169742915970285777748092),(871,756685010740740136),(877,3547457),(878,3252549),(879,115461861551112300046270558),(880,9445602261633180606513),(881,436896997510029334),(883,1031423831812808851),(884,1026900988382969956),(885,188570942292006),(888,3449161),(889,3481929),(890,113263121064079),(892,900800198816596040),(893,12950091770787864870978),(894,14610298737421724516418),(895,864771401797632064),(896,1134987379439861884),(897,963850593599782998),(898,1026940575633997924),(899,684627416702812184),(900,29319919527919614859411478),(902,125908511482057),(904,3514711),(906,1008886589873487968),(907,119687567288493311217205314),(908,12876304794493026664514),(910,9187383865151929393300),(911,810728206269186100),(914,4612122919274463871008),(916,3514721),(917,657604719426961424),(920,3416421),(921,495451490656698409),(922,3481957),(925,2941225),(927,3449191),(928,3481959),(931,1117016417277452492),(933,140754468692168),(934,125909182521480),(935,1153058409375342745),(936,68916188137913341705371796),(937,136354073264332),(938,14647043593583743655945),(939,1031425481885687956),(940,101167217795225),(941,136901345706137),(942,1013420430365892744),(944,1265544484197122068),(945,101167217844357),(946,1116978477883990077),(947,905324692319305875),(950,19647332181198187853430801),(951,7416419867934143488133),(959,12617996332616565071891),(960,810733703222796349),(964,106115020128409),(965,1153045214564942031),(970,421967748591690495735579832242329492824068),(974,4612235510912603635741),(979,11806353092076257116189),(980,1153060608666992797),(986,262463237744553761984097738756),(989,5192871331931180512407868379775136),(994,547235391754325861582085693575),(995,140754468438173),(1001,563003284097769513),(1004,9150490364358582894632),(1006,14942159953224739758086),(1008,140754468380829),(1010,828746454143139973),(1012,1117010918779699332),(1013,900803498021822473),(1015,136902688121013),(1017,12986944727637813633041),(1019,8301904129062719258757),(1022,905307647808536721),(1023,1860038328989302806),(1025,3726634156192440827926),(1030,8412562077158187901096),(1036,1387212592636117012),(1041,29319845686892426971840520),(1047,1540284404713701401),(1051,262463237744544753136515039236),(1057,210019539492955),(1061,869296994543485073),(1063,1787965337627713540),(1065,7121289990348714803263),(1066,51681408991279),(1067,210013231210558),(1068,8560320682280120287364),(1069,1387177408666705956),(1071,136349240836228),(1072,14765236377),(1073,1270064574820999191),(1078,170428463538214),(1084,123709488234653),(1089,188022595969097),(1092,106397573627091220791820296),(1096,125908846616709),(1098,12101424440460393652249),(1100,1540282755446358089),(1101,1540284404713799759),(1102,9335169523751355654197),(1103,2892057),(1104,1265564827914043424),(1105,210015110283326),(1106,210013029818430),(1107,28412966809682178847457300),(1108,28412966809682178847457288),(1109,3383639),(1110,3383607),(1111,1153027620231151761),(1112,2287634973514098982932),(1113,3416445),(1114,1067478469435760772),(1115,1589839396126687324),(1116,37783433354953239219109920),(1117,37783433323428041827393568),(1118,250085952787434856848778534932),(1119,6287809440369762416709180925820934),(1120,10330320812410021150725),(1121,170430141087763),(1122,3468379716618840866835),(1123,188572552904726),(1124,9150274186628532019249),(1125,1013432525396541492),(1126,1540282755446104086),(1127,170428463489046),(1128,3383679),(1129,4612122918174616723516),(1130,84122774044758),(1131,1013428127551529110),(1132,13490094213),(1133,13490364549),(1134,11363464594523139842073),(1135,11363568183911840456729),(1136,101715093749800),(1137,1135030811961032768),(1138,1134995625105686592),(1139,869295893421146248),(1140,196819964174406),(1141,55616233081574214498517032),(1142,14765432985),(1143,136350247157824),(1144,3121473),(1145,29319919527919614859722784),(1146,9445854489600122683432),(1147,1153058409375342761),(1148,4501501003276764282912),(1149,1724931989905735712),(1150,101715093651496),(1151,1616840100485341206),(1152,169878707675177),(1153,1153058407294894249),(1154,1062975419631304873),(1155,14647106653327127003140),(1156,1445708813008764960),(1157,292766964685078548),(1158,101709120864280),(1159,14094852763866106617878),(1160,15101173961),(1161,122060220735623),(1162,77379554490089513994952861),(1163,1153058407294869673),(1164,1720443783642538049),(1165,3137857),(1166,269902968419197943425664540733),(1167,2629943),(1168,140754200109240),(1169,84122639171612),(1170,486444288650321924),(1171,120960038019220),(1172,9445602263833614033056),(1173,6789217058628868120709),(1174,1153045214430568608),(1175,756688860037414952),(1176,136349710721076),(1177,1134991228737126452),(1178,262470492037476332793191841836),(1179,136902620135496),(1180,103366442524819),(1181,896315842521899142),(1182,7933005284632488460420),(1183,1139534415548391605),(1184,29319919473868721810046984),(1185,1603336997244919844),(1186,55528894365737),(1187,16979828884),(1188,1044947826982305928),(1189,3416373),(1190,29319919505397767626555414),(1191,112713432014995),(1192,7895931627206777421888),(1193,8560158546095726952584),(1194,8560118005452340666440),(1195,8301904129062719357064),(1196,8301741982433502462088),(1197,11806208975237504303121),(1198,123709488152726),(1199,3383655),(1200,196269402800166),(1201,196819964174377),(1202,9445872500154973159629),(1203,4058720597062372016160),(1204,9445804950007913750725),(1205,9445746390018014355616),(1206,14094852755069543628822),(1207,703187724824897537175839735820),(1208,7416460413525734768776),(1209,1481701871268839432),(1210,154484739457046),(1211,37783433305389451108917273),(1212,4612122919274463854624),(1213,1391681012522254396),(1214,1711436584387518493),(1215,112713432014996),(1216,123708817047700),(1217,4612100385331260833830),(1218,170428664791078),(1219,1855518784765788192),(1220,292766964483670048),(1221,106115490029721),(1222,1860038328989302809),(1223,6789163015433608175749),(1224,2629929),(1225,1008928926440472731),(1226,67707742001203571661652110),(1227,127558718398628),(1228,1445724208050700348),(1229,96718677692073663508422681),(1230,549490835746865190),(1231,122060220211335),(1232,2941239),(1233,139100570427549),(1234,4612122919272450531357),(1235,1589839396126556220),(1236,37783433305410893599178784),(1237,169328817643556),(1238,1008890439305035872),(1239,139103120875677),(1240,175926222913568),(1241,170428463489062),(1242,4501442454832206561312),(1243,12987070831177568067609),(1244,3468379744108309430294),(1245,10920927384338698674214),(1246,170428664815654),(1247,10330307299411780313096),(1248,208915598639164),(1249,8302025743298712887456),(1250,1589806406750928928),(1251,29319919527907518889558048),(1252,9445602257235134111805),(1253,19647332235247982129479712),(1254,19647332235247982129446932),(1255,37783433305411993916112928),(1256,1544788004811014176),(1257,37783433354935644885319712),(1258,3468379737511440990233),(1259,3514697),(1260,197366498344998),(1261,292766964684996640),(1262,9445602261634255175837),(1263,1787965337157812228),(1264,29319919527889374464344072),(1265,262472003526792244406432153644),(1266,10330613552982870114321),(1267,15100780692),(1268,238048428572710),(1269,1044958822098567304),(1270,8117414171977224265868),(1271,4095582550115855319084),(1272,869298644079460514),(1273,122060556427421),(1274,2531609),(1275,63472786966907651102848931733105393708),(1276,454900948511522824),(1277,101167217877140),(1278,2695449),(1279,12101519019901463371846),(1280,756683907134595081),(1281,1265564827779727392),(1282,29319845686869884097691656),(1283,14942340134597927993410),(1284,864776896871931929),(1285,423374103127572512),(1286,196820836663334),(1287,3210102802481169088534),(1288,169328817643540),(1289,11806479192865823260701),(1290,1261030437799796743),(1291,10330505461644010881029),(1292,170427859386390),(1293,1212509),(1294,761877),(1295,127558718095493),(1296,1540278906014556182),(1297,563000535318757408),(1298,10330415389651463372805),(1299,10920927384338228887560),(1300,8117414157133615890579),(1301,62870636653085369849487502),(1302,15790975927630359339028),(1303,7674624745369370738828),(1304,125908846542981),(1305,89464237222577360865640473),(1306,963862685744357416),(1307,86321730322579),(1308,9335174028461703037104),(1309,8117553784115428565140),(1310,1153058409375146137),(1311,1860038328989589545),(1312,1400652473018236948),(1313,2398355979149968146454),(1314,14647106643978392584196),(1315,436896997308899369),(1316,9187383865151728066708),(1317,1337586683192967176),(1318,1860047125082587158),(1319,9445602261634590720145),(1320,16980385988),(1321,10330847735215691055112),(1322,936844940499099784),(1323,549499634457231398),(1324,66497856833787026402869393),(1325,1607853794636169276),(1326,14905446628855839596585),(1327,869298643609600157),(1328,125907571515539),(1329,32038895664264827462058000),(1330,19949194611137382822494212),(1331,15089828501747421822980),(1332,828754151395762311),(1333,828761847977156741),(1334,12617996332615759978518),(1335,19949194611138482535448580),(1336,9445746396615486808224),(1337,76473745582594432687308852),(1338,1333088032240345093),(1339,140754468438125),(1340,9445602263833815302304),(1341,1153045214564835488),(1342,1153045214095081632),(1343,1153045214095073440),(1344,9445746390018416705693),(1345,93091014645392451370721300),(1346,828750302635278469),(1347,9933234309),(1348,101165808427141),(1349,120956212289669),(1350,103366442524825),(1351,77378373754333815083688096),(1352,12987070831177568362525),(1353,9445602263833815302289),(1354,9445795942808659026119),(1355,170430141284371),(1356,140754468741308),(1357,1153060608667295932),(1358,140754468774076),(1359,13154820249),(1360,228706606759998),(1361,1013430327111630998),(1362,12101501001654058950673),(1363,7674714826158011121799),(1364,9298023808193663434908),(1365,1585388571379613728),(1366,11879637126),(1367,1612344197774909478),(1368,8781650092566125265041),(1369,24181209923189713613799432),(1370,77379554359465331444252834),(1371,14610298741271156064322),(1372,16980385940),(1373,1153045214429700129),(1374,1139516821281816738),(1375,1135011022027219100),(1376,210015110414398),(1377,9298059818841827450941),(1378,139103321890969),(1379,9445602261634590810272),(1380,1139516820946329753),(1381,136904298799288),(1382,51509734935509093607023667548965191684),(1383,139102919516317),(1384,118207835963539),(1385,118208037290131),(1386,1116998822943662096),(1387,65894390187793823386845316),(1388,9445872497403710840981),(1389,106115355779234),(1390,103366442524835),(1391,1585320401255530525),(1392,9335115471767049879709),(1393,170428463259667),(1394,29319919473846178935898120),(1395,99515802632220),(1396,32039854985043497655459884),(1397,77378632022261646301397008),(1398,14765432989),(1399,16980025501),(1400,887310291930628229),(1401,170428664791087),(1402,196819158614057),(1403,210015110283329),(1404,162730472669192),(1405,1139547059999424718),(1406,1153060609472446652),(1407,16980222153),(1408,136354408882380),(1409,136900472651816),(1410,981897982156210240),(1411,210027525054511),(1412,1396143375027191815),(1413,62871559003799854209179781),(1414,7674750854956036792455),(1415,53199119357155448965939336),(1416,1724914395572043808),(1417,8276094660117651752209828521984032),(1418,208924121587772),(1419,1802261),(1420,118211393142934),(1421,269902968788186869195566759980),(1422,1711436584052031547),(1423,262463237744553761983627837444),(1424,1044949476249747589),(1425,13154820243),(1426,136353871487108),(1427,210014908588079),(1428,1134991228871409788),(1429,544722937205041189675008729096),(1430,37480722203628425615786028),(1431,8412679160296561352741),(1432,9298059812248247607377),(1433,1441249191900201020),(1434,106113677393944),(1435,170427591024662),(1436,981897982156111924),(1437,1396143375564267558),(1438,8707908152267493474478),(1439,940931148534558564588571697184),(1440,1711436584052072507),(1441,1071984268623061157),(1442,7674638256168252850309),(1443,195720318328900),(1444,980480551227314684194674253890),(1445,1153060608667033781),(1446,178283314408939000453610389508),(1447,140754467790909),(1448,196819359555591),(1449,10330613552982870097937),(1450,1008926177124515936),(1451,1441220604597854240),(1452,262470492037476332790507159556),(1453,108312969494662),(1454,136904768495800),(1455,136902688121016),(1456,1135026966690889852),(1457,122113314174702019414401056),(1458,210015110414430),(1459,9297974246605583335548),(1460,14094897793815267631136),(1461,120959433875613),(1462,1720442134375030846),(1463,810732055700734004),(1464,139103792046244),(1465,66498484090639526938181777),(1466,77378373754336014173970577),(1467,932341890627543180),(1468,1860157077788606486),(1469,981902380337037398),(1470,4501428928088392564768),(1471,74961075566961964667256977),(1472,936844940499099788),(1473,36875705778900111823470621),(1474,19647332181198188725927944),(1475,6493974569610130817159),(1476,8187715631),(1477,12986944728737324990481),(1478,12986944728737324933137),(1479,905324690909896837),(1480,1153045213558153369),(1481,828750302635278483),(1482,122609909424262),(1483,7416419879479216906373),(1484,756688860172288040),(1485,139104060448988),(1486,140754468774108),(1487,114852565098902885036040252),(1488,113263121064073),(1489,9445777926760882086064),(1490,1540298698834763798),(1491,120959769190533),(1492,7010550965915685666961),(1493,828750302635163783),(1494,101165338599559),(1495,1396163717401845785),(1496,828750302635262087),(1497,37178048044889095121666070),(1498,309514329740872988338164072470),(1499,106113677393948),(1500,55616491367525793297211525),(1501,1540282755446284310),(1502,495449840919633942),(1503,391858252255903769),(1504,15369732297),(1505,1855527031841275912),(1506,9445795942809799827632),(1507,195720318328868),(1508,29319919527921814218211350),(1509,4612122917624860639254),(1510,114859759342597481028755488),(1511,1153045214564786336),(1512,3726634156192440852502),(1513,1261055726567235604),(1514,16979828889),(1515,9187491980684071280800),(1516,1802373),(1517,12986944727638283100185),(1518,10330415389651731947542),(1519,10330613566177009647636),(1520,828750302635253896),(1521,1153045214564941981),(1522,170428463489065),(1523,1544788004341030934),(1524,1153045214430625999),(1525,11363757328498918924308),(1526,1139541011276013700),(1527,1153045214564942025),(1528,120959769223301),(1529,11806208975238779346969),(1530,123709488177287),(1531,1711436584052072477),(1532,9445746389467654258838),(1533,262470492369526738817313333252),(1534,9445872506202152771741),(1535,869295893421146260),(1536,981897982156013608),(1537,7416419872881677353108),(1538,1121523865665151129),(1539,1855500640340590612),(1540,1153060607593291933),(1541,15369576596),(1542,129757943210021),(1543,833213764114645015),(1544,59243416400319521383055493),(1545,12618969113984703447062),(1546,1026932878649893001),(1547,16980385925),(1548,1139547609687924924),(1549,139104932602013),(1550,1153045213625311392),(1551,10330505461644010897425),(1552,2924853),(1553,13154459781),(1554,8707908163810620702888),(1555,9445872497403442348194),(1556,14020088505352482988085),(1557,1400686560898859058),(1558,8818588620008420090052),(1559,9445746397715199697049),(1560,1396163717603172377),(1561,15385134050510213890067),(1562,1540282755446358035),(1563,1013431975908999325),(1564,1139547610291798184),(1565,139104932896988),(1566,436896997308899350),(1567,3568538476257635046128936893837132156448686086),(1568,981897982155882520),(1569,99516138307731),(1570,1860038328989499417),(1571,14905446628856040955950),(1572,13154590867),(1573,14020088513049064284205),(1574,14094852756718811095062),(1575,227055459876902),(1576,2251609936497372893390938420232236),(1577,15089914069593136472110),(1578,1855518784765788208),(1579,3726665689087957319702),(1580,37783433305411992103944221),(1581,1860038328989589566),(1582,1720443784515035223),(1583,1603411766250586148),(1584,8301827550826086908040),(1585,6198808639032118452264),(1586,422001312409900257559334009408367641116678),(1587,5756032705080064180249),(1588,195719848296484),(1589,88520954478620),(1590,140754199969961),(1591,88520953921552),(1592,9445602263833815416985),(1593,9445795938959898312873),(1594,170982246301761),(1595,136904768757944),(1596,6494042131851214160008),(1597,102266461036706),(1598,60755385385630143480086664),(1599,626464157218677832465591206033),(1600,981897982155915292),(1601,11363649248705133297709),(1602,633893310087611346423683489961),(1603,131405666918574),(1604,262472003526792244405962391596),(1605,1116976830362042500),(1606,136349710737540),(1607,136354543165644),(1608,9445795929614452129967),(1609,1116984526607818884),(1610,139103590686940),(1611,136904298660009),(1612,9297920205609078169724),(1613,139104932921528),(1614,139104932528297),(1615,20771398479259925756917312190813782062),(1616,1391626030229389320),(1617,8560253131035562279046),(1618,1153045214430601376),(1619,136904298537113),(1620,8117553768722064375948),(1621,1153058407294771353),(1622,1044936280432255139),(1623,32039855025575894636969988),(1624,12101392913613734584325),(1625,7674777876553801015432),(1626,2150185501824428796423941451300870),(1627,262463238002884740209226858500),(1628,9445872497402972487837),(1629,1139547607807819828),(1630,1117003218775326857),(1631,1044961021121699973),(1632,981897982156275784),(1633,1265544484197007380),(1634,9445795942808659026095),(1635,8264843959344669401113),(1636,436896997510225961),(1637,13209201877794634932228),(1638,433311053604868139712348897324),(1639,240188780329932567419241570324),(1640,11363464594523139973161),(1641,10920801280799883444231),(1642,9150274191577006022788),(1643,1121520017173192864),(1644,1121522213444722836),(1645,1153060607929049296),(1646,10330505479785952739345),(1647,128463605799551936680501252),(1648,10330469431197724491796),(1649,11363433067675876753413),(1650,702645111263600673),(1651,5903647236803349586053),(1652,77379554490089513927573649),(1653,1139547060267901129),(1654,1139532215585407016),(1655,16979828883),(1656,1589788262325731348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676202,get4 s2676202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af25fec50d17f9 0x1ef2679c1a9016a 0xbd42a04cf58a1a 0x33de3e3879a85eb) (w 0x64a233c46718a1 0x6a2628c0a30212 0x11b40664cf9816e 0x2bea67dc0b70352)) (q (w 0x14246404afb89ee 0x1a8a640c50d09ee 0x1a8a67ec34306a6 0x250a67fc34706b2) (w 0xb84178494387ae 0x28a607d8a289a03 0xd3417b82710755 0x1b243bc86209a07))) (q (q (w 0x341e1bd87c69a0b 0x33de19f834f19ed 0x1f0a684c50d1971 0x3a43ea4d0b8396) (w 0x5400c83ce9a1b 0x343e1f483e5087a 0xf261e483cb097d 0x1cb21e5cd0f0975)) (q (w 0x46403144bf8cca 0x313608d8c4c80c7 0x25b20f3c1e70481 0xf145f38d118d86) (w 0xe6a689c5190726 0x34560ef83af1456 0x79a68bc1bb183d 0x31a0f3c6db0d32)))) (q (q (q (w 0x31e1f58039006a 0x3ba68cc4a90981 0x346e01080ef81b6 0x31fa61ac4ab1869) (w 0x2b7c5a44c7f838e 0x26ca5a4c4430a82 0x24d268ec3990446 0x2af430a4d1f89ce)) (q (w 0x3dc08287149a43 0x3dc0828c8a9a47 0x2c2608f8b089917 0x6421e83cf14a1) (w 0x1d2c24d8015001e 0x13fc496855303e2 0x34960e8843d8c5a 0x33fc07280ed0c91))) (q (q (w 0x34a616f85ec9a4f 0xf041e182a91579 0x34b64af86bc9a57 0x34be191831d103d) (w 0x4ea698c4f70965 0x46c16f822912ea 0x65407680d29a67 0x1b144a5863f0e82)) (q (w 0x284269ac2df0d82 0x25c269bc13b13ea 0x4ea4b8c31f0132 0x6cc07487618ec2) (w 0xbc269cc2df0236 0x19c44a588ab119a 0x34ca466c13b0ce6 0x27fa699c0e90366))))) (q (q (q (q (w 0x264c0d449ff8906 0x264e05a8cfb0342 0x21ba67dc11b13c9 0x10a269dc79700e6) (w 0xc545644d3d8952 0x1efc69c87a09593 0x2f6445a84b29a7f 0x25143fc4d418c22)) (q (w 0x350e1598adb0fb6 0x1f6c3fc8d3517c9 0xf041c5839b0f7a 0x350e1bc83691a86) (w 0x172630985c90785 0x30e45ea81cf1a86 0x6526a1c3230be6 0x1ce434c865b14ea))) (q (q (w 0xb7c1008925178e 0xa5c56649258452 0x22b43ff8c45081a 0x4ec33986711296) (w 0xd641a3811b118a 0x1e8469f80e90366 0x28d440b87bf102a 0xa5e06d82df097a)) (q (w 0x1a7c531806913bd 0x2c2468e8277072e 0x24944d9823d1186 0x8a41d889451a6a) (w 0x2f1e10080db05be 0xe843d9879b0f62 0x8f403580d29a7f 0x1b141d882010e82)))) (q (q (q (w 0x8a4699830f0f9e 0xa5c69f811b05be 0x34e61c8d431a0e 0xb7c4928b4f0bd9) (w 0x2abc39d8a26852f 0x330e66181408e77 0x301a69fc34f01d2 0xc9464e4c078ffe)) (q (w 0x320c1c687949a8b 0x19ec32d8baf17be 0x22a4389806d0d92 0x46c0df82df098a) (w 0x25cc20a479587e6 0xc3c2f1858092e7 0xc743654581941e 0x2efc2f385808bc7))) (q (q (w 0xc5c2b486428d97 0x112e225856986ea 0x2f641d9892d1169 0x13fc5cd861514a2) (w 0x22d60f4843c8c87 0x3242507cc2105ed 0x2efe1b48abd15b6 0x15825efc229155d)) (q (w 0x34da610c20307ae 0x14245aa4c918236 0x46c3654d4789ee 0x1b2a6a4c2290d97) (w 0x43a6a5c22907e6 0x352c4374d4d81ae 0x125e24b85489a9f 0xc32520ca41175d)))))) (q (q (q (q (q (w 0x80469f4d5195d2 0xc844814d3f8362 0x355627f8d409aa7 0x355e40789251049) (w 0x2fa2466c5111199 0x13fc56c4be98922 0x356627f8b9c95b3 0x356e3a2865b052d)) (q (w 0x130a60ec4911839 0xb6412b4d5d8bce 0x35861638abc9abf 0xba14bc901052d) (w 0x2d8a480c25d0592 0x139c2a14d6399fa 0xad41d44d658906 0x358e6b18d678722))) (q (q (w 0x1f026b4c123079d 0x35ae3d18d070366 0xbe0658289005d 0xdd43ef8bbf1671) (w 0x2efe164826e8513 0x3ba6b6c1b317a5 0x2542114d6f986a 0x2b7656e87de9ae3)) (q (w 0x53a38cc71909dd 0x30d45334d7380f6 0x1ac46043c98792 0x1ae0358a249183) (w 0xbd646888ab05e9 0xeaa480c0b51201 0x1be2533c353056e 0x6b41e04d75810e)))) (q (q (q (w 0x35e601380ee9aef 0xf6a522c11d1489 0x35ee20a840f004a 0x19325eec11b17b9) (w 0x32ca6bec0eb01c6 0x163c4cb448f891e 0x1f243178bfc9aff 0x2f7c4124d819072)) (q (w 0x20226c1c8071056 0x1f7467e4d8583ae 0x108c029841a9b0f 0x362e0eb892c9b13) (w 0x2cb22acc5590985 0x103e5a3840f088a 0x3a596c10d0e0d 0x13126c6c48d0932))) (q (q (w 0x1dfa6c7c11907f2 0x13fc64a477f8956 0x293430d84c49b23 0x13fc49f461b9156) (w 0x1f7450b8648927f 0x9ac1338c26942f 0x222c49288309b27 0x201c6a188089b2b)) (q (w 0x1d3c41c4d439036 0x18bc4224d9790de 0x249440f4d998c4e 0x350c6ca874f107e) (w 0xa4c6934d959b32 0x2f944dd81950bda 0x1b2434c865b00ce 0x2ff43a2873b0faa))))) (q (q (q (q (w 0x21145ef822905be 0x366e445881b1062 0x207c6adcd5b17bd 0x366c3a788f5107e) (w 0x16742d380db1b2e 0x17b26cacd991b2a 0x271a693c1951a4e 0x1efc0dc8393069e)) (q (w 0x272a6cbc813146a 0x201a6cdc34f0372 0x21a26cec8291992 0x332443f4d579aae) (w 0x367425e8d971ab6 0xa5e1c982969b2f 0x3676434880f104a 0x35045ea84dd1b2e))) (q (q (w 0x206a6cfcd951b2f 0x3686442886f1992 0x36826d1ccc91051 0x36546cf8da18c4e) (w 0x34c6ad883e9b2b 0x36542cc86271a86 0x367c6ad887e9b3f 0x36542cc86271a86)) (q (w 0x2f1c2d38d809a87 0x21a4435880f1aae 0x11fc1444bc79a86 0x73c53c853b0c1e) (w 0x1ca46a084dd0a12 0x34bc6c187430a32 0x2f1c41487df103e 0x36542cc86270e96)))) (q (q (q (w 0x12a40f988568513 0x16643138d9683e7 0x2022144c2891b2a 0x3664409881b01a6) (w 0x352c6ad87b081a7 0x34cc5fe87c88b33 0x20e46ab87ab0b4e 0xa24069859910ce)) (q (w 0x352c40340d39b32 0x2f1e3d18599904a 0x1e52069c28901a6 0x20543d08a3510aa) (w 0xb7c06d84bd102e 0x2ff608d8d128f2b 0x1eba3caccc90f29 0x36743ca88131a96))) (q (q (w 0x34c6d0828901a6 0x104a069c289178e 0x18b46aa42898dda 0x2f1e3148d408f2b) (w 0x1e82699c79501a5 0x21126a1c81b0bc6 0x22143db8ac9148e 0x2b266998d4307e6)) (q (w 0x178c2258a470f5d 0x34cc1f98d431592 0xfcc6a4881a9593 0x46c61e4d439592) (w 0x352422583f31026 0xfcc6998ac91a86 0x2214523881a8897 0x112c6cc83f30c4e))))))) (q (q (q (q (q (q (w 0xedc5f38ba48897 0x24d21dbc5190236 0xedc41c4ac9871e 0x34cc2f187ab0ad2) (w 0x189c225886710de 0x1eda225c44b10de 0x112c40d8ac51a9e 0x2b6455c4ba59a66)) (q (w 0x112c6998ba50ace 0x1882225c44b0c5a 0x103a310c5fd072e 0x188c31289ef07aa) (w 0x1bb41f98621114a 0x2fea312cc5b0e5e 0x16fc20783d507ae 0x18943b9873f0afa))) (q (q (w 0x1acc376872f1906 0xe4c68981f318b6 0x15541f982df0a32 0x103e31c891483e7) (w 0x273a312c1e317ad 0x6cc452c4e906ba 0x1bf427180ee922b 0x221a56cc0db13be)) (q (w 0x14dc4e04ba58c66 0x196c468876b15ee 0x1d344384bd78d66 0x15025f3c887111a) (w 0x213c1874bfb8382 0xb7c07180eb106e 0xe641168a56987b 0x34ce1b28ada94af)))) (q (q (q (w 0x2ad65638a79156a 0x1d2a547c2a9151d 0x13ce27985490942 0x350e2dc83790c31) (w 0x1dc51382910481 0x5420242418402 0x148c2794d4f88d6 0x4fc010813a9aaf)) (q (w 0x8bc1fc86ca9ab7 0xadc1aa866a9b03 0xd144f1466b837e 0x356c3264d8386aa) (w 0x1b54456864515c6 0x2544124d958da2 0x48c3954d978f0a 0x35d26cec095011e))) (q (q (w 0x2ec46ce878d0246 0xe6a6bac15902a6 0x13f42594d9d86f2 0x33426cfccc11a1e) (w 0x14040b44cd186b6 0x287a0b4c54d09b2 0x137c21442198432 0xd5c49182fe89b3)) (q (w 0x2cf250fc2e9067e 0x29026d0c42b089e 0x237c2614a4185be 0x19cc338894b1156) (w 0x254a261c0e919c2 0x161442c48df8b26 0x17b45eb89ca90b3 0xe4c16f820106a2))))) (q (q (q (q (w 0x2f5e2c98cac92a7 0x1692656c2d71959 0x7d43ad45a58726 0x2f944d08bde9b4b) (w 0x316c1a88c549b4f 0x1fd4159851903e6 0x1f6c1928ca717ae 0x1fec3f383931b4e)) (q (w 0x1b3c4a9880483e7 0x2b2c4aa86270fea 0x4c00680171242 0x1af24a9c7ed0b22) (w 0x1b1415b83410e82 0x8045f289450b4a 0x7cc4a983250d9e 0xe4c009800d002e))) (q (q (w 0x1c7c2f587f10dfe 0x5c00680131b4a 0x8bc61f41f39002 0x196c4de8a9717ca) (w 0x18143b586db0d92 0xd441c985f505be 0x15c42d385b1100a 0x7d40f987f90b0a)) (q (w 0x17ac3f886ff0fce 0x4c4008da50e3e 0x7ce3cf8017001a 0x1482276c44d09d9) (w 0x7d42b845218df6 0x1bee22a83ea8b4b 0x15d60fa85b10ae9 0x24d238fc5bf0a41)))) (q (q (q (w 0x7bc194446588ca 0x11dc0d141ef82a6 0x265a05fc4c9017e 0x2e2a3fcc1f50b0e) (w 0x17ac42f4953836e 0x4c00b800d12ab 0x3400b8a978e06 0x2fac00d4b8b8026)) (q (w 0x3400b80df0202 0x1adc4be4bd78026 0x22fc11e4beb97ae 0x1f9e3fd87e70452) (w 0x18843f38d450fb5 0x234431f8667186a 0x1ae445688ab12be 0xcfc2e446678d66))) (q (q (w 0x18ac3a7866705e2 0xb7c28c8beb100a 0x5c00981e50036 0x17c0a980df001a) (w 0x1e7c0f9832302ae 0x22b45f286ce8b93 0xf0c359838b049a 0x20141c48bd7077a)) (q (w 0x1fd42b38637180a 0x7940a981570b92 0x5c12f88010646 0xba41358013001a) (w 0x7cc3cf81cf05be 0x1b3c5e886f883cb 0x16142c985910dd2 0xb7c009800d002e)))))) (q (q (q (q (q (w 0x4c006801710be 0x7965c581e50222 0x79440086350e9d 0x10120f2c1f30f3e) (w 0x13f4538424d88d6 0x10161918b5e8713 0x17263ef83150eb1 0x199e3ef837515b9)) (q (w 0x7d40f287890fbd 0xf020f2c1f30f3e 0x2b9c181475985b6 0x281c02447898fbe) (w 0x4ec3aa81408fbf 0x1f9e2f587028eab 0x1ae23fac9550e05 0x1fee16f86b319be))) (q (q (w 0xcfc1a883570f11 0x29c631b8d528f13 0x12ea56ec0e3163d 0x352c3f34ae78a02) (w 0x11442a646cf8d9e 0xd5c0e587bc963f 0x1e223dec1ad0756 0x15323c4c1f50026)) (q (w 0x14045764b8b89e2 0x2576094895c97a3 0x2f5e16f83510d05 0x2ea5f5c5010965) (w 0x12da602c52b03a2 0x40c3814c35820a 0x234381410381ea 0xfc25b4c3f8102)))) (q (q (q (w 0x1bec54f403f88aa 0x120c27285428df7 0x337e02f842098ab 0x97413f828708c1) (w 0x28661148a189b4b 0x77c06784710189 0x26ac4fa813e9b53 0xd444e54dab8236)) (q (w 0x8a41f985809b5b 0x145c240894c8b03 0x8bc4ba813e9b5f 0xa0c1cd497580ca) (w 0x74c54982d50782 0x11d423c84c89b63 0x2be603b8af89b67 0x1a5603b8695144d))) (q (q (w 0xbda652c4fd1949 0x358a6dac0e906ba 0x11041ed4db78fba 0xd5c0da83aa87b7) (w 0x18cc2c285f28883 0x36ee2968d0e9b73 0x12d261ac3e11869 0x8a44b04dbd89f2)) (q (w 0x1fea4b0c5550706 0xb7c2f6896107ae 0x2b9e0808ae692c3 0x26544c982a300b9) (w 0x3f425a405d8166 0x6c407489cc8547 0x11a430f499585be 0x12c4688ad915ee))))) (q (q (q (q (w 0x13ac368802701ca 0xe9c6d689cd0d06 0x17d416f89891446 0x2b661ab8393132a) (w 0x8a439d8db91119 0x3264041881d10e2 0x17c07b89330e02 0x7440ab8153150a)) (q (w 0x21f40938a858ace 0x41407b87010bd6 0x369c43e4c998ace 0x17ac438888d103a) (w 0x2e944908db9192e 0x21f26dfc5670a66 0xe4c6df4dc18bd6 0x370e0e881589b7f))) (q (q (w 0xfac38e8547122d 0x115425a8a9f0ec6 0x36fc499883319b2 0x2e942f1471d8ace) (w 0x1c742998dbf1066 0x2ec46b4471d8ace 0x2a2464c8a85096e 0x211c2f581e910fa)) (q (w 0x1c762b388050e3a 0x24ce21584350a1d 0x17a20b6c16d0c0d 0x14644bc458b8b16) (w 0x25e65d988f88bd3 0x2a1656b83fd001d 0x137427489230969 0x26061f2898095af)))) (q (q (q (w 0x153424884f11671 0x74465288cb0aa2 0x163451e4bb38c66 0x11ae23584c89933) (w 0x209a66cc0ff02a1 0x12ac6154d698bd6 0x1082255c2e71186 0xea402f86d106c6)) (q (w 0x123451c82b304c6 0xcfc30a84f71672 0x1f042de81b91416 0x146457f8bd50e66) (w 0x34bc2aa86270b22 0x2ecc19280d31052 0x23f411488330aae 0x12d2069cd2f0726))) (q (q (w 0x1ffc06f87211556 0x14643e081b3180e 0x8a43218d071052 0xe4c40f8321100e) (w 0x1cda1b1c11b0c4e 0x34c41546438e52 0x20cc2f58c39104e 0x32bc41740d3864e)) (q (w 0x231c3e080e109c2 0x301c6ad853f0886 0x35ac61c83631a0e 0x14644c686710e42) (w 0x8a44168a731052 0x20cc40388250c56 0x1e8c2f588270236 0x2482069c0d30646)))))))) (q (q (q (q (q (q (q (w 0x20cc06983638c4e 0x232c5f740d3904a 0x20cc31484ff15fe 0xedc40f4733904a) (w 0x3514461c3210f46 0x20cc2f58827193a 0x34e399882901a6 0x1cce11a88fd1185)) (q (w 0x112a461cc9d1065 0x102c4618a399872 0x20ca461c83301a6 0x1ccc069840b1472) (w 0x171a399cd691186 0x2408748c396ee 0x1b2439f85fe9473 0x124424d8b388bff))) (q (q (w 0x102c2ab8d5494e7 0x20a4419862901a6 0x18a46ac40d38e66 0x1ccc41488331557) (w 0x2092069c0d31056 0x16442cc47339a96 0x209c5d987a30b26 0x18dc47b45998bd6)) (q (w 0x75c66b45998b32 0x352c41289111196 0x17ac4138599100e 0xf022cccbb30f46) (w 0x269c29d48cb83a6 0x1b2432c8c1291ef 0x16f462e87790ee6 0x1e1416d84a30bb2)))) (q (q (q (w 0x2634338859113ca 0xc8440380d30452 0xc8c3d1811b0a32 0x1ccc41886351062) (w 0xc8c3d18321100e 0x17fc3b947339062 0x35a22ffc61f0ef2 0x35a2399c8310e66)) (q (w 0x34c5af882504da 0x34f24d3c7331062 0xc1c1e4c8990792 0x1d0c39787111842) (w 0x14645ef804d18ae 0x20ac2aa85eb104e 0x2d7c2f988250b0a 0x8a44d385bf0c6a))) (q (q (w 0x20c4069882d1042 0x18d4636404d8e66 0x20c4399804d100e 0x1cce19f85e8809b) (w 0x69a2b5c56b1145 0xb1c52f41a782c6 0x27740e4880794f2 0x146408d856a9057)) (q (w 0x1342cc8828934f 0x2af454e404d9062 0x5840c442c7858e 0x16660b589228313) (w 0x277a609ccf10a85 0x29ca032c06d00ca 0x187a539c82909e2 0x17ac4184c2b8726))))) (q (q (q (q (w 0x31b648c80d298bb 0x35a4678c72111a2 0x13e43e04d2f8a86 0x137423f8d2f0372) (w 0x13440f883114e6 0x34bc24a8b389a5f 0x33c440f4b3988a2 0x150c4188a73009a)) (q (w 0x207c26e847f0382 0x1e12539ca73009a 0x20c46b48a731672 0x226e44d893494e7) (w 0xb1a36ec6dd1af5 0x2d401742c78c5e 0x1ff2017c2c503a6 0xb6c5ba4b398252))) (q (q (w 0x146c240853a96eb 0x1544539854c99e3 0x34863178d2094e7 0x16fc44c89070df9) (w 0x41454349078a32 0x2a2e0828a8a950f 0x2b424acc10112b1 0xa6c351416582ca)) (q (w 0x34be31c8ca495a3 0x27ca290c4cd0a41 0x4451c49f389f2 0x34f642786fc9473) (w 0x36625980d909b5 0x307a654c4f91951 0x2adc5a44c1f837a 0xf9e1f384b89693)))) (q (q (q (w 0x27b26aac0b30195 0xb16162884b14be 0x22924f6c3930cd9 0xc943dc48a58bea) (w 0x4a44734d59903a 0xbd628c82f49ab7 0x35ae3d680e90f95 0x241a62cc1b918b1)) (q (w 0x13141eb84a916a2 0x1cfc18385611132 0x1dc43b987310cb2 0x9b41f985550a32) (w 0x241c1eb8cb08ac3 0x1314183804b0952 0x158455788990afa 0x1dc4398851907e6))) (q (q (w 0x1dcc39f86f10cb2 0xc946af45618aaa 0x941ec46f18126 0xffc49d8c0a87b3) (w 0xe4c18848998b16 0x22b42f5887d0236 0x8a415c823f0d1e 0x23943dc879900e2)) (q (w 0x245c40e85e303aa 0x2a0a483c5470a66 0x80407480710ab6 0x2e443dc455b8572) (w 0xe4c520455b8ab6 0x17ac6ac887d01d2 0x24ee1a7881d1206 0x24ec2ad81d50f31)))))) (q (q (q (q (q (w 0x151c483883311c6 0x13c45b085010fae 0x3f4181454789fa 0x85c1bf83028ab7) (w 0xdfe687856e842f 0x238e07b81050865 0x241e27884fd1801 0x110249dc0fd1659)) (q (w 0x126421144418572 0x111449a4a8387ba 0xeac1d3860b0526 0x26fa596cbcd1682) (w 0x10bc29849bf81d2 0x18c4ef442f8856 0x49c6b945319182 0x2d4662a89349683))) (q (q (w 0xd541d282770c09 0x228c14f8b649723 0x13c427e8752853f 0xe9447889c0979b) (w 0x351a1d2c39306ae 0x41c49d48f189fe 0x125e27e84969277 0x237a658c6291531)) (q (w 0x164c37848df8642 0x351e3178a9c8de3 0x341a0fbc1f71a55 0x7d46d84d2b8c5e) (w 0x2ef62df8bbc83eb 0x2e726afc5ef1a81 0x18e455a4d738c5e 0x35ee22b8da0956b)))) (q (q (q (w 0x36ba37dc1070df5 0x77c16243ef87de 0x1db615c876c858b 0x25d2603c11b180d) (w 0x16845964975822e 0x18e40f48bce8b43 0x25a64b48280965b 0x2aa26d0c49108f9)) (q (w 0xe0c43f4aa984ba 0x8ee59d823a9b5f 0x63a46ec35d11b9 0xe741cd8a5f014a) (w 0x940108564831f 0xec44d5823d0ff6 0x8042aa82df0452 0x32643b186fa8043))) (q (q (w 0x18cc2f18825063a 0x18b454d4b3b904a 0xe4c5888c2a9537 0x3ec25a4b118362) (w 0x256e0da895a9933 0x29f62948b1f14f9 0xf6e20a83db0825 0x2e2a58fc4f116c1)) (q (w 0x126c5b04b8b8a4a 0x2c04f4db183e2 0x238c0d1815102d2 0x11c42498bf9180a) (w 0x36c42a2845116c2 0x20140e88b8b0676 0x21f20b4c71d064a 0x34420d1cc310a52))))) (q (q (q (q (w 0x11c636387110a22 0x11e42dd825d0b8d 0x162c125828118e6 0x164c48884a10eba) (w 0x46c1c984708927 0x68e3dc88330346 0x2f8a238cc971039 0x151626187d70a02)) (q (w 0x22345f382471afd 0x21c466b8bef0a8e 0x211c19281a30a8a 0x46c18d88330642) (w 0x11c46ac85eb10fa 0x68e40e8533174a 0x154a238c3931b4e 0x2b9c0a385ef02d2))) (q (q (w 0x11c444683e51302 0x1c7427e831d1066 0x744292852b16c2 0xcfc59980ca828f) (w 0x7842828191033a 0x1e643eb849d014e 0x6b40dd81b116c2 0x4fc292852b01be)) (q (w 0x311436886710d5a 0x51c3dc811b00ee 0x32e0d185110726 0x68c0a3cd4b0f71) (w 0x13f42488b6082d3 0x7445c585510a9a 0x279a065c0cb0bde 0x32c0b441918202)))) (q (q (q (w 0x32c38e81468197 0x13f45b040cb8346 0xc8c0658846828f 0x21f419d88710e3a) (w 0x5a60e88b8b0bd6 0x1544292852b028d 0x51e0e881690aa6 0x1c720b4c08f19b1)) (q (w 0x37020a3c1470bde 0x16f414040cb8196 0x2f020cec55712c6 0x6744468899163e) (w 0x244418886c50e82 0x164425083930452 0x14cc402811b174a 0x21c456583270f72))) (q (q (w 0x8d40a383a10196 0x3702065cdc10346 0x68c0a387b91a96 0x6540758cca833b) (w 0x1d0431f86c11296 0xcee18781e18d8a 0xb7c06983171569 0x211c402830f11ca)) (q (w 0x68c11485330196 0x674565887088e3 0xf7c0188858893b 0x22344388be71816) (w 0xc5c41982df03c2 0x8d42998471093a 0x211c0a387b90346 0x3702065c19d0196))))))) (q (q (q (q (q (q (w 0x51c3dc80cb0236 0x58c27a84da8197 0x58e2788bc0828f 0xbd20cec57b121d) (w 0x68e338867b0e5a 0x11c631a832314f1 0x2e1224ec08f0d99 0x2ca43a844db8572)) (q (w 0x1d5c3ad82130df6 0x2ca218cc8970632 0x225a27ac15314d6 0x13c44764505863a) (w 0x41c0e884f48a8b 0x13d22a3c505110e 0x127227ac505020e 0x41c0aa8c030ece))) (q (q (w 0x30433180b0893b 0x1b6c332866d1ac6 0x25342a083f50e5a 0x146403a83ef0572) (w 0x1f5c44988711662 0x151c46c8799108e 0x2ca408881cd035a 0x4a443e8319103a)) (q (w 0x13d40e781c5020e 0x127466488708163 0x73c42380b10a8e 0x13d40838319103a) (w 0x17ac44b40b18a0a 0x2c6058887d0633 0x2daa1f7c1cd1681 0x1dc4f043f58a1a)))) (q (q (q (w 0xa2c22e85ba893b 0xa7e28c829e8517 0x1a0a22ec5190b45 0x11a27ac34505ca) (w 0x288418640478236 0xc32282c8ad1156 0x13ac214430d94da 0xe9c51180471b2a)) (q (w 0x72c0d687c10f02 0x144428f851d14e6 0x20b408d83930b46 0x13440f80d31042) (w 0x11e3198bb30f46 0x2a022a3c2d3177d 0x11d414045ef8396 0x11e0238d688cc7))) (q (q (w 0x19963bc86db13d9 0x3174413845d01a5 0x13440f80471052 0x1b6439482f48cdb) (w 0x44418642f58da2 0x764210815107da 0x248c4f687850946 0x1b6c36486590f82)) (q (w 0xe4c3bc87730f3a 0x16442fa85191232 0x13440f80471052 0x19b43d18c5d104e) (w 0x23fc57a430d81a6 0x1ab62c085e50bce 0x365c332c6651231 0x13440f80471052))))) (q (q (q (q (w 0x1e8c47e8c5d104e 0x209418680d30cda 0xc3633687a311fa 0x13440f80471b45) (w 0x1e8c47e8c5d104e 0x2dba186c30d0cda 0x7140ac8153150e 0x1e8c491830d0f82)) (q (w 0x1464548430d8cda 0x34c63687770e52 0x11c414804d103e 0x11e1868c5d104e) (w 0x23ca026c3930f4d 0x362a069c5130952 0x294517430d8c72 0x1061f080408cdb))) (q (q (w 0x1502366c4e917b5 0x3fc673471d8902 0xd5c2d0854281ff 0x111430145a189d2) (w 0x2c32222c4e50a76 0x16823abc2db0946 0x14411945a18372 0x1e160e58c368ecf)) (q (w 0x1bd2023c0471061 0x34cc1e0447788ee 0x2b6a37ac635077a 0xb5c1ba82c7101a) (w 0x18bc1ba8c710f47 0x90a3e0c7f1062a 0x207e494880d83d2 0xdc416b87bb08a5)))) (q (q (q (w 0x255c2448c3e8f77 0x1eec2c481070486 0xf0454782af12e2 0x1fc440f89f1101a) (w 0x1eee16b87c1062a 0x1eee3dd86390485 0x88c36486990475 0x20364f880468477)) (q (w 0x321240fc93f008d 0xdd402348218942 0x15761eb855c86eb 0x2992412c0fd16cd) (w 0xe5c19b482794ea 0x2592414c5fd05ca 0x24c194482d8c5a 0x31e2418c15102a6))) (q (q (w 0x28ea419ca5f058a 0x2ea452f489989f2 0x297a0bec1c702fa 0x13f41f348e5873a) (w 0x5260a48a6a87cf 0x2772425c84b1195 0x34d43e44807900e 0xf0c1c581db1366)) (q (w 0xacc010833f0776 0x232e4078229128a 0x232c2f1c5e3008d 0x17cc2c288690b26) (w 0x10c2465c3230c6a 0x2e2415982770b52 0x251411489250042 0x2eaa218c5f505be)))))) (q (q (q (q (q (w 0x101446548ff8106 0x2b1c1cd86f49197 0x1fb237ac3170c6a 0x1bd618b86f516be) (w 0x11a491c57b105d 0x1c453146f58dea 0x24fe31a8d529253 0x1b7a19dc2290675)) (q (w 0x14643c982db0946 0x2164018841e8dbf 0x25362c883df1816 0x177c4a681e10dbd) (w 0x279441784c107da 0x1b2433c87110ef2 0x18d42c882e90d8e 0x130608d82df0a32))) (q (q (w 0x302c4cb803b10b1 0x12b236fc59107be 0x12b608d82df0982 0x1c4c3bc819d0989) (w 0x253607188368983 0x255e37a893f0959 0xefc3df833d15b5 0x26ac179833f01d2)) (q (w 0x1e219ec2df0fb6 0x38c462813d037a 0x81c3238acd0cbe 0x19ec32d833d040a) (w 0xe2c1cc83970982 0x205c28c8baf061e 0xcf203cc11b05be 0x18841c58399196a)))) (q (q (q (w 0x1c443bc877f12da 0x1b0436386c91296 0x46c40b851900f2 0xfe411789d480f3) (w 0x14644ab881500f2 0x24fc31a86df01b6 0x8203cc6f505d2 0x7844d982b31392)) (q (w 0x204416f8229128a 0xba436f807910ea 0x1e637a893f0c6a 0x9dc68e83331251) (w 0x784010823d0b3a 0x80449289450762 0x321a199c22905be 0xebc2e985db055e))) (q (q (w 0xb7c0f08be4855f 0x1e62f58078867b 0xe6c1ce85b508c1 0x19c467d4461875e) (w 0x130628c811b0ffe 0x18d4457878d126e 0x111458d465f901e 0xfdc254860519a2)) (q (w 0x26e43af86b30e42 0x146408d87ff13aa 0x21ac42485eb10ca 0xfde11485f505be) (w 0xcfc53c84610cbd 0xccc434858507ee 0x1fb431a83a10452 0xfde03c880f0dea))))) (q (q (q (q (w 0xe2c2f589a710c9 0x23744fa89be8cbf 0xb5c32f83c09093 0x1e431a83f70642) (w 0x219469c87c887ef 0xf0c2f5833f06f6 0x197e31a832105ae 0x174c2ed846f1981)) (q (w 0xb1c2d884f70a12 0x18d422585851ae6 0x213c55b47ed8fda 0x24a63f6893690d7) (w 0x1e41fb88710cbe 0xabc1df40798dea 0x842d382b3067e 0x1e8431a8925128a))) (q (q (w 0xabe2c88b5f127e 0xfde66886b71895 0xba432fc6df0f61 0x1e43d5893f0dea) (w 0xabc3d549579196 0x1bd4465807912ae 0xba4157865e80f3 0xabe3d787ab14e2)) (q (w 0x25ac5ca805313d5 0xc8464b465f8942 0x3004199870492af 0x106c2c5896908f2) (w 0x13542c884ff0cbe 0xe8466b84a10aa6 0x154c27e893f0c6a 0x154e2f586350942)))) (q (q (q (w 0xc3c0f086df10fd 0x204c16f82e90452 0x7862f588730236 0x1e4157893f0aa6) (w 0x367a2a9c8cb0dea 0x140431281f10a4a 0x21a44a588dd0f92 0x8a418783330d82)) (q (w 0x18d408d87ed10e2 0x219c4ab880f05be 0x232c03c82af0aa6 0x154c49b83a10dea) (w 0x144154823280f3 0xcfc46f82510776 0xb7c17982f103f2 0x164c16b83210c6a))) (q (q (w 0x2f7449b42af81d2 0x6b415786bb0cf2 0xabc0e487c8855f 0x1e343f58848855f) (w 0xb7c0e481d30f92 0x232c03c82af101e 0x1e415789288aa7 0x21d2157c55310e2)) (q (w 0x17ac492887f095a 0x1efc4508bdc8aa7 0x154c4098b03146a 0x341c2d384dd09fe) (w 0x24841d986130c2a 0x30e42f58635035a 0xba436f455385d2 0x7243df458b855e))))))))) (q (q (q (q (q (q (q (q (w 0xccc3df4625895a 0xccc446465f8f9e 0xe8419946f5903a 0x1f3c4a588dc8e0b) (w 0x78418781e30d82 0x21d408d84ad0452 0x12b62f582df0e0a 0x197c31281e303c1)) (q (w 0x12b42f588110742 0x36146b681e083c7 0x3a446e86bb0cf2 0x12b440882df03c6) (w 0x154c2c585eb0dea 0x354c15780790742 0x1eaa0f0c635055e 0x7243cd41e396be))) (q (q (w 0x1b7c3d8802106ba 0x1eac49f87a105d2 0xabe465807903c2 0x351c3d88a771249) (w 0x1e8431a82af0f72 0x1eac49f81e30766 0x78646581e100f2 0x26d20f1c31703c5)) (q (w 0xabe28c87090bbe 0x219a1d9c7ef008d 0x8a457581d70982 0x78c2f98593101e) (w 0x11c1d983170c6a 0x1e6465807903c2 0xc5c03c8921126d 0x1e631a81e1008e)))) (q (q (q (w 0x51a0f0c2df0675 0x2c1c15041478a4a 0xe6414c85c1045a 0xa660138d6e83c7) (w 0x41c150c4fd124d 0xece09688d68677 0x6821ffc3ff0835 0x30ca23dc1a508f6)) (q (w 0x116c2dd42e385c6 0x12b605887b888b7 0x1c62260c0310865 0x139413445258886) (w 0x359c6238b6284d3 0xbc4071820a8aa7 0x162e06588868417 0x14c2312c9d10989))) (q (q (w 0x141c30c465f8efe 0x2a940f386f68a0f 0x11a0f3c0750382 0x6dc452402d805a) (w 0x266c48d88a28dbf 0xb7c10085648deb 0x1c1619a89348acb 0x3382384c5131a31)) (q (w 0xd44508477f8236 0x22cc36c8b3e8f1b 0xd561aa86730cf2 0xa6227ac38d09e9) (w 0xf1417782f1023e 0x1dcc364865b0cb2 0x1fb648c89a50ef2 0x273401380e50ca5))))) (q (q (q (q (w 0x74c0d446539b36 0x8de16f82368fdf 0x349a424c14b1571 0x1b2432d823b1612) (w 0x21a610082df01b6 0x11a450c1291631 0x8046d6491b9886 0x41c023492785be)) (q (w 0x24a628687ca820f 0x207249bc393055d 0x1f2a49fc80918c6 0x24da4abc83b06ae) (w 0x2dda49bc11b037e 0x42c02349658a8e 0x144c2708bc892d7 0x17d41c9879c92db))) (q (q (w 0x21f43e5883b12e3 0x27461a789949373 0x1b451289f50819 0x89c34a49dd81d6) (w 0x31d41e24227822e 0x13945cf46958bea 0x279603c883893c3 0x201e0e48635100d)) (q (w 0x89c071866b196d 0x1dc45e8201124e 0xb7c0df89dd01b6 0xed61da8934844f) (w 0x274c6d685a71819 0x1adc50848bd86a2 0x328446e46b78c0a 0xd7435b492781d2)))) (q (q (q (w 0x9ec30249e781d2 0x30f434f427b86b6 0xb7c06d8cd11422 0x27d618d804693e3) (w 0x2b644e0817105e1 0x11a0b8c35705be 0x14ac2e34a2197a2 0x2e543ae824b0bee)) (q (w 0x24b40c18a39070a 0x17ac27f84b50c2a 0x18cc48b8acb194e 0x9742dd8bc4870b) (w 0x92c4f542a7854e 0x92e25085d912d2 0x1d3412582a70b8d 0x2e542398911010a))) (q (q (w 0x2b2c1c285eb0926 0x92e03c86330b26 0x162c27f8d911abd 0xf14364877915ee) (w 0x219418d811b008e 0x144429985eb192e 0x92c41c8ca70f56 0x2c5c520424b80f2)) (q (w 0x17ac3e488650a02 0xc6c023835113a2 0xa9e19088390726 0x152415284911981) (w 0x162c31484ff09e6 0x325c1258533054e 0xa9465387aa854b 0xa9e65387a4854b)))))) (q (q (q (q (q (w 0x14040658ad90f35 0x6b42a4804709fe 0x18cc66b84a1122e 0x92c1538ca70f66) (w 0xc02153c2a514e2 0x326218dc31b01fa 0xe4c5eb43858a02 0x124e1a88a2288e7)) (q (w 0x13ce51181b118cd 0x16ee16f83931399 0x17de0d687811445 0x17c2d38a950eb9) (w 0x19e43b581370c12 0x3a446e86bb0cb6 0x303c58282df06ba 0x11c2fb883b0f86))) (q (q (w 0x6b426e850109e2 0x12845f78917092e 0x17d43198cd7192e 0x17ac1538a71046a) (w 0x4de12582a50b2e 0x162c31484ff17dd 0xa941258533026e 0x92e1f08ca2826f)) (q (w 0x12d2152c50d17e1 0x2d12153c4f701b2 0xdcc02344978a8e 0x151e18b804686e7) (w 0x16146128da50ae1 0x13a40db89a88bef 0xd9c3c187bf090e 0x1e43ed8adb05b6)))) (q (q (q (w 0x18921b3c33f0bea 0x28d41f9811b0366 0x1d3c2f58b030f42 0x18a603c86350b0a) (w 0x6dc48687590f05 0x1d761d081ad0366 0x34c2d5834b13dd 0x1d7445c89cf1176)) (q (w 0x9b42b088a30716 0x202c4088a3507e6 0x13a42fa8635102e 0x18a440a40d380f2) (w 0x204c27485eb01a6 0x112c58140d38f7e 0x1e42ab881d0816 0x174c2378cec8ac3))) (q (q (w 0x2e742d882c70bb6 0x20742b088150b0a 0x82a163c6350fb6 0x9ec457822f067e) (w 0x11c3c182df13aa 0x196c4598317183e 0x1c2c40384610cf6 0x1e84417811b0e26)) (q (w 0x2c0c3a7851907e6 0x1f6c40588150b0a 0x204c2fa80790c6a 0x9b2105c2c701a6) (w 0x18042298b030b7a 0x18d41b383770be2 0x204c105855700f2 0x2c0a1b3c2c701a6))))) (q (q (q (q (w 0xed2237c38b134e 0x22cc353872d04f6 0x19ec1ea83f11296 0x2acc19789730ce6) (w 0x2b6c24381bd183e 0x2dd41df87831402 0x205c405811108de 0x82c2aa86350fb6)) (q (w 0x17d45c482df00f2 0x243418b80470392 0xb1c06988130742 0x12fc5c6420b86ce) (w 0x6f405785110182 0x28040d081a5090e 0xb6c1d781610f06 0x7243ed82b315b6))) (q (q (w 0x2bc23783be815f 0x24340e483670416 0x204c03c86350742 0x1f6c40382c701a6) (w 0x3002057c2c701a6 0x36145c58d2f183a 0x2be05786350742 0x1022060cd0f0965)) (q (w 0x1b244d940d38d7e 0xb1e54680468417 0x146408d81b312f1 0x24bc6b687a0862f) (w 0x4a45ff432f81be 0x77c16d83c686cf 0xed61fe88a0875f 0xf1e1e08d610779)))) (q (q (q (w 0x9321f8c12d0991 0x29451580c500a6 0xd444b540c588ee 0x11be4048601127e) (w 0x2d3225fc49b1059 0x50406a8045003e 0x1a1c4b781750276 0x19146b640458cf6)) (q (w 0x26da06ac8110daa 0xd5449a872d0a2e 0xe34197896d0cf6 0xe9c1d582930236) (w 0x1efc67284e901aa 0x11bc497810b0f42 0x202440b880b01be 0x3560238811015e))) (q (q (w 0x45438b801f13bd 0x5044db896f0232 0x19cc39186850276 0x13a40748651145a) (w 0xb84149889a803f 0x137c4cd83ab0bce 0x22ac36c82f11a06 0x19c433c894b0ca2)) (q (w 0x4560df83510ce6 0x144c28b82750e09 0x2a444b781750526 0x1c8c34283a70756) (w 0x13a43288a2d0da6 0x111c0bb411986a2 0x28b439186850a86 0x13a40dc81190ca2))))))) (q (q (q (q (q (q (w 0x24bc23781010f7e 0x202440e88171016 0x46658180df015e 0x359424280450ed5) (w 0x109c36987230b42 0x6fc274801f0ca2 0x6ac0bc81a8803f 0x150c22380d4808b)) (q (w 0x202c274801f02ee 0x204440481bf102e 0x1a0405780df08de 0x7e33d872d0ce6) (w 0x19cc08a84e50ca1 0x109400f87be822b 0x45402380d50216 0x204440488171016))) (q (q (w 0x2f4c05780df08de 0x20240df80df1022 0x4643d085eb015e 0x734673401f903a) (w 0x137400f84b481ab 0x42c1a888d28217 0x202440e85eb1022 0x24ac5cc4115815e)) (q (w 0x45402388fd02a6 0x7043c181ad003e 0x2bc40481bf0f42 0x1c844688af6803f) (w 0x28d405788090a7e 0x7c085881d0bd6 0x6e42f089cc803f 0xf9a085c34f0f3a)))) (q (q (q (w 0x18bc6a14115820a 0x5de18a80468233 0x5e60d880e91a05 0xb3c515819b031d) (w 0x262c023418f8736 0x83e10780468337 0x11a13ac31d008d 0xc04023429385fa)) (q (w 0xb8617f8046859f 0x11a17ec365008d 0xc0c02342ff86e2 0xc0e18280468603) (w 0x11a087c2e9021d 0x3f402340f581ea 0xbe617c804681fb 0x11a086c10d008d))) (q (q (w 0xc4c02342fb85f6 0x84e1098046860b 0x11a189c36b008d 0xba41954215842a) (w 0xc761748326862b 0x86a193c2e90651 0xba410f421b85d2 0xca61c08046843f)) (q (w 0x11a195c8ed008d 0x2a7c023432f8c9e 0xd964fd804686ab 0x2afa1b5c36d008d) (w 0x2bbc023436d85d2 0x3e607c804686e3 0x11a1c0c459008d 0x236c02343e78912))))) (q (q (q (q (w 0xdf61be8046884b 0x11a213ca4f008d 0x2bb40234447972e 0x11be562804688b3) (w 0x11a242c763008d 0x1b9c02344898ea2 0x145e3ad80468a27 0x11a121c243008d)) (q (w 0x1f8402345619256 0x93e174824e8b43 0x11a13cc279008d 0xba461c45f19346) (w 0x193e65f80468c53 0x11a2b4c569008d 0x1a440234685984e 0x1a9e6c980468d23))) (q (q (w 0x11a35fca1f008d 0x2ad402342198432 0x1c1617488588dcf 0x7ba38bc2e91a99) (w 0x1bec02341ef85d2 0xa8e15180468df7 0x11a391cb23008d 0x85c02347519272)) (q (w 0x1d6e49d8046842f 0x11a3aec2e91471 0x2c402345458a8a 0xfd61fa80468163) (w 0x11a256c4ad008d 0x40c02347638f82 0x1e063dd80468207 0x11a3ddc2e91061)))) (q (q (q (w 0x524023455b8ab6 0x1f0641280468293 0x11a3d1c7a3008d 0xcec02347db9696) (w 0x11e18d80468677 0x33a174c2e90bed 0x20c08140cf893e 0xbda081c15302ae)) (q (w 0x90449a431b83f6 0x1cc4df42419636 0x237441587ca8bef 0x16142bb47e190fa) (w 0x183c16f819510ea 0x209619f82f703f2 0x8fc01b833514c5 0x18fc37981751366))) (q (q (w 0x19c433b8681115a 0x219403b81410ce6 0x6cc41283d307be 0x2af414784ff10e6) (w 0x8a43f88877067e 0x21d43e5829d09ba 0xb7c0988d6b032a 0xc8440885470742)) (q (w 0xc3c68e87b4853b 0x351c43a433585be 0x20442a382df032a 0x35ac14e86818642) (w 0x35aa14ec5470262 0x18ac2a381311a0e 0x306c14e8c188f6b 0x252c40c86c11296)))))) (q (q (q (q (q (w 0x151c16f87b50d82 0x1ed61cb88be853b 0x35ac17b833f0d01 0xe5c45f81311836) (w 0x213443b81131366 0xb7c14e830f022e 0xc8440882290a8e 0x18fc57c80788d03)) (q (w 0x22fc34088258d72 0xc3c1cb8113022e 0x213443b829d1366 0x2044114854705be) (w 0x2094408429d8642 0x44c08b87b50642 0x1acc45689b3061e 0x151c16f884d10ee))) (q (q (w 0x1a0619088110452 0xe5c17980eb1599 0xb7c4d98d1d0f6a 0x1ed608b81130452) (w 0x18261788a1d0c11 0x15c41df85a7067e 0x2be411f81f90566 0x1b0436288b30c7e)) (q (w 0x161423085f50f6a 0x8a442687f110ee 0x1e403b863519a2 0x1f2c0e483211022) (w 0xa7443e868111ba 0x1a3a230c54705be 0x2cbc519885b1a5a 0xb7c668822910ea)))) (q (q (q (w 0xbac09e47b59022 0x15c42fa85a70c12 0x7e436088b30b0a 0x1dc362863f15f2) (w 0xb7c18786c70cf2 0x1a043da84610452 0x1e42a3829d10fa 0x338a14ec3211022)) (q (w 0x35ac17842eb81d6 0xcd21bdc33f06f6 0x7fc0fd89b3072e 0x18d431487e083ff) (w 0xb7c14e87f1165e 0x18a443a4461846a 0x341c6b582f28c13 0x118431582df0262))) (q (q (w 0x18fc11589de8d03 0xcd45c486c50d3e 0x8a442688770bea 0x216c17582f301c6) (w 0x1184340887d19a2 0x7fc57c422b85be 0x1acc35c88ad0c7e 0x8ae114822b066b)) (q (w 0x1e3a230c84d10ee 0xf043e581d30bee 0xe2c31a82d7100e 0x204414e87f11366) (w 0x1aec33c886508c2 0x1e3a340c6b3115a 0x8842fb825103ea 0xb5c35d86810cf2))))) (q (q (q (q (w 0x20442c9829d0c6a 0x2a720fac86508c2 0x3694661821f067e 0x944019805f03f2) (w 0xdec1dd403384ae 0x19c445689b30716 0x7dc0e9878f0bee 0x21cc0d980330442)) (q (w 0x7d446e887d0596 0x18d416b82df0fe2 0x11844088593053a 0x4c46b587cb10ca) (w 0x1e431a840b1056 0x25da019c29d0fe2 0x6b42dd41f58bea 0xb2e189830083ef))) (q (q (w 0x2bd21bdc02f1019 0x334c324468192be 0x16fc15647b5906e 0x137c2148acd095e) (w 0x181430389e10b56 0x7d2156c5550bea 0x11443a944af85be 0x191432f47e189aa)) (q (w 0x197e36886d51156 0x197c3d38a670091 0x14640dc86a10dfa 0x2312412c4e709c2) (w 0x1a7c03189df0fba 0x359c460838f0092 0xbd40d187a714ce 0x18e28c81b9104a)))) (q (q (q (w 0x1cb456f844313ed 0x19c433d81a311a2 0x2312412cd6714ce 0x2094298482b81c2) (w 0x20ac42e888f0cbe 0x177e2ef8c588cbf 0x132400b80d90031 0x2f6438b810f11ae)) (q (w 0x2a8c00a40d99222 0x362412c40111ae 0x35c46b80190a46 0x4648880110546) (w 0x35e5fa842512a9 0x4406b8bd9021d 0xf3c09588248023 0x2e9c07b81e50966))) (q (q (w 0x21e206bc9110262 0x12d406b80110942 0x13c41d980188023 0x130206bc01109fa) (w 0x366258841d133e 0xff406c88d90865 0x35c0088bf51002 0x2f3429385eb0942)) (q (w 0x1482008c0110bd6 0xae413140d789d6 0xece271871e81b3 0x257c18585e515e9) (w 0xcfc26e8a228617 0x305c5f68a5087fb 0x2c3a20ec0111536 0x986130879715aa)))))))) (q (q (q (q (q (q (q (w 0x1306041812b02a1 0x138e16f834f0d05 0x31f227ec40b00f1 0x9741338b9d043e) (w 0x262411086271972 0x2145ea87ad037e 0x33bc28682a50e06 0xb7c09b88730fe2)) (q (w 0x13f620584fd1076 0x22cc32682ad10f9 0x44c07584fd115a 0x1b44369822f045a) (w 0x1a0c4e687cb1022 0x265419e83a71312 0xb7c4268877037e 0x29243e542ad8726))) (q (q (w 0x8bc32980df165e 0x262434189cd1396 0x1eb41c982df109a 0x35c41f088d489fb) (w 0x1e3c08084a30ffa 0x13f40dc81c10f96 0x164443a82ad0f5a 0x13f60808c0a855b)) (q (w 0x12dc01d82870435 0x21f2290c5730ade 0x194e1a8834f1252 0x1c7e14e83230f59) (w 0x108a3fec7d31021 0x12da412c5871b1a 0x367453c482d87d2 0xb3a418c62f078e)))) (q (q (q (w 0x1c7c056483784ea 0x2b6299883b12a2 0x216619281051b85 0xd443e5850710f9) (w 0x34a4283c33f069e 0x18cc49287fb0b4e 0x2b400e8dc304ea 0x21d2056c8591022)) (q (w 0x2b608280ad105a 0xd605680351845 0x1cd411e80250705 0x34a435c87fb0c7e) (w 0x8a449285a70a0e 0x21d44088b2f0c66 0xc22012c87b194e 0x2b613a81070d22))) (q (q (w 0x21ec0128035194e 0xd43c080ac804b 0x843708944806b 0x21d401a8ca71022) (w 0x20ec31b871f12a2 0x9643d8533004a 0x21ec012871f1b71 0x178433a8a0c806b)) (q (w 0x2aea056c3930bfe 0x260c4c4899d09ba 0x21f41a883930bea 0x36e413a82df0c52) (w 0x141e41d88110452 0x18de11483930bfd 0x9401a86330a0d 0x30fc197402590f6))))) (q (q (q (q (w 0x329c01240358a26 0x1bc43c7402590f6 0x92445e82210382 0xe4c012887305be) (w 0xd443d85930bea 0x2354244403590f6 0xc9408384850df6 0x92643d883b006a)) (q (w 0x714080898f0611 0x9241a889b9055a 0xc940128873006a 0xd6300883b10f6) (w 0x92643d85931479 0x922197c03f106d 0x351443e4035806a 0x23d201ac87b006a))) (q (q (w 0xe8411a86350b26 0xd643d80350493 0x34d443a85b105d1 0xd4408876317ca) (w 0x1f2c174c87b0c56 0x313c368450783b6 0x21cc283883b13da 0xd44088229004a)) (q (w 0x144e31385e28a0f 0x13a44ab81ad1445 0x73c41d81c50f96 0x98a33ac02510e6) (w 0x73c41d82b9035a 0x20440e6878f00ea 0x7e41494691806a 0xb9c1fd8af48dc3)))) (q (q (q (w 0x261403080690bca 0x146c456895f170a 0xe4c4f685070da2 0x94439884d0452) (w 0x7343c782b9035a 0x73c41d80351022 0x18633a887d0d22 0x6541c180291995)) (q (w 0x1d04304819585be 0x1b144a587310c7e 0x21ec11489bd0d82 0x1af2173c0351022) (w 0x22b44af89b3071a 0x249469485ab0d66 0x1ff443e43fb8452 0xd4012887305ce))) (q (q (w 0x359c5338ac885cf 0x21f2283c1b90f4e 0x21ec17380350a26 0x9456b88728a27) (w 0x27c4b28b7a8c13 0xc4c28581870292 0x12d40a981591762 0xd43f882c71b7a)) (q (w 0x166443d827500c2 0x288a0a4c40b05ce 0x1f2c4ab81878372 0xe8401288730292) (w 0x52617385130c12 0x2194081844711a9 0xb9c13a80610292 0xd42f1410390f6)))))) (q (q (q (q (q (w 0x20ec43d863510f6 0x21d2163c1030293 0x18d43a785850862 0x94439884d10ee) (w 0xb1c03080351022 0x21ec081883b0e3e 0xba41c583c6806b 0x18ac38f80610fe2)) (q (w 0x40c41d803510fa 0x1fc4403403590f6 0x21ec081883b0e3e 0x21ea01ac0350f96) (w 0x21ea030c81108c2 0x1b9a030c06100f2 0x8a44ed410383ae 0xba6329883a858f))) (q (q (w 0xc4e1ae84e90ca1 0xf421e3c4e11a3d 0x10c6211841b0106 0x217c20f80990e09) (w 0xd5453087f907a2 0x111e2c38c3507be 0x32ac19285cf049d 0x52c06942118422)) (q (w 0xd54108852081a7 0x1fe45308c350862 0x161c041841f00b6 0xe2c085414b87be) (w 0x34c47381ab108a 0x225c3ea888501be 0x100402c80550296 0x107c26a84d709ee)))) (q (q (q (w 0xd542238083002a 0x2f042288c0b09fa 0x161c218848d0942 0x1fe41ef8a61186a) (w 0x143c2d8837e80b3 0x6cc1ae8daa81a7 0x225c44287d510f6 0x7e412389030f6e)) (q (w 0x16448289970b96 0xf7c250805f0b0e 0xc404d87170992 0x34c26a84f71816) (w 0x114425084a3091a 0x1641ef841f0836 0x34c4069410b8b0e 0x1c342c383df15fe))) (q (q (w 0x6ae31c88208297 0x7ac60580310135 0xf7c5ca81ab0aa2 0x18e43a684a100b2) (w 0x154406185d88357 0xc60188c0a8187 0x1f52108c2450435 0x1edc44b8885095e)) (q (w 0x52c00880590bd6 0x169c614414b8022 0x91432d85d50ed6 0x2d0c422821b1b6a) (w 0xc449984750356 0xf7c65184090832 0x52c08584dd0b0e 0x7e43ea80590f6e))))) (q (q (q (q (w 0x8442ea41ab912e 0xec23a8ca31686 0x302c2d88afb0a7a 0x161c1ef81ab1a62) (w 0xf7c2b9814b0216 0x4dc290403b8b0e 0x6ae2c383df0816 0x24cc2d886270ba1)) (q (w 0x102420c84750356 0x42c0a5803b1946 0x302a01dc58707be 0x12cc02c803b0eba) (w 0x12341ff403b87be 0x248442f410b802a 0x128c2e5809b048e 0x107c20d89970ade))) (q (q (w 0x1fe460580fb07a2 0x142c27c810b00b2 0xf7c2c3803b1782 0x52c01888248297) (w 0xf7c01d8bc109f2 0xc44b58c0a8063 0x12cc25080d28077 0xf4421684330836)) (q (w 0xc439185870ff2 0x3622069c03b07be 0x34c085c10b0932 0x161c018864f07be) (w 0x1edc5018b5281a7 0x22143cb881b0366 0x172c49087d50f6e 0x265c2b7821505f6)))) (q (q (q (w 0x13746c4847f0946 0x10e460584b301be 0xec32780d302c6 0xf7c3fc80310e46) (w 0x20ba018c58700b2 0x146408d898d033a 0xdaa01dc8d11156 0x1752069c60d198a)) (q (w 0x7d444b414b8b8a 0x22ac28c890e82c7 0x121c5fd419d91a2 0x192431086a28357) (w 0x84642988ce83eb 0x206a122c50b16e5 0x27f466e42478bd6 0x12d41e980df0822))) (q (q (w 0x1e0c50083f30966 0x75423f880f0f42 0x15342a48bef03a2 0x91c40880af1012) (w 0x1e82127c81b0c66 0x15440e881d509e6 0x137448385010922 0x2bc4048633049e)) (q (w 0xd4451042fb9036 0x2bc40482fb127e 0x93a17dc6011036 0x206c17d80cb09fe) (w 0x91c1db8810849f 0xbee40d80af1012 0x2344076820503e9 0x215436885bb1b36))))))) (q (q (q (q (w 0x20543d3811d023e 0x18a41a784e305be 0x1e841c986270bc6 0x205c0dc8a3505f6) (w 0x204405788091016 0x93c409801f048e 0x2f5418e41f59036 0x16845ce844b1242)) (q (w 0x1efa1bfc50d0c4e 0x204c00f81f517aa 0x1e820fac81b049e 0x2bc40481f5076e) (w 0x93c40982471022 0xbe455c41f59036 0x13fc18e824f8c2a 0x2bc17d88130ace))) (q (q (w 0xbee3d0881b0c4e 0x33b423684790ba1 0x7d42c285b1173a 0x1a7a1e8c81b0c4e) (w 0x8144688a450c42 0x138c4e686d1004e 0xd3c0dc87a71b36 0x212421e402785be)) (q (w 0xb7c42a80271026 0xdfc17d87bf0bc6 0x205422589210726 0x202c40b862707a2) (w 0x91c40880af1012 0x9e0fa85111036 0x284417781710531 0x8bc32d88b30cb2)))) (q (q (q (w 0x26743bc87710ee6 0x205c1c985f51146 0x7d428882471022 0x206c057880906a2) (w 0x178c16f8027103a 0x202214cc81b0262 0x7d428880af0b46 0x1e8412388111036)) (q (w 0x18cc013881d0532 0x206c013801f1026 0x2c9c1488a0c803f 0x2be27f830c804f) (w 0x18c427f81d703e1 0x7d62958ce883e3 0x91e4378bbb10f5 0x159a14cc31f003d))) (q (q (w 0x325422542fb8642 0xcc3d6430d89fe 0xc34012c87b004a 0x186c3594033815e) (w 0x343419f8a4105e2 0x23bc1cd8d2b077e 0xbec437880107e6 0x18c41d085330236)) (q (w 0xcc16b82df015e 0x9601284ff0232 0x943db890d0acd 0x22d401982350742) (w 0x4b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,58337607600936672474448025),(2,1153060607592603709),(3,6287759922768338561930628631150596),(7,119860593524869),(8,15101255881),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1376296),(16,55529364168745),(18,1139534415145738293),(19,1720571877619277871),(22,8412152194057900466201),(23,62871669760841434258440337),(24,1876169),(26,14362550358),(27,12101501001654058819601),(29,227055661408281),(31,128106527760532),(32,7416329789343385321605),(34,8191210138977971642510),(35,1121489226954858548),(36,1819512527936544812),(38,1441205211435073565),(44,15369576601),(46,4543789646985221830500938738106503),(48,7896075750640519127065),(49,17614238568164833406926900441416704025),(50,14647043593583743614985),(53,10330415394599735599109),(60,16711688264),(63,1044945627757289607),(69,936859236700397701),(75,1117003217700716560),(84,108313439240333),(86,7382507558),(88,138548733771828),(92,837764099563708551),(93,8191286701821307068551),(95,67103315809224227145515142),(96,125908847116494),(97,633897239760684453361387446409),(98,60453633577601448048566417),(99,564563529583925776382690467982),(101,138555177050236),(103,7563957791725995524232),(105,5132034007548267252140013348208692),(106,689133216293068933),(107,2535563672762512274618839613325341),(108,292756517915074568),(109,67),(119,1033125766064871882756),(122,84122639949876),(124,118208037281844),(126,10000425012),(127,5903665252851260727429),(129,1013416031379800116),(131,10268876852),(133,1044954973807870087),(134,10000310324),(135,5756068780064155664437),(138,123708816695429),(140,139102986444973),(151,122060220784775),(155,136904298537032),(163,15101288605),(164,963854438668697652),(165,8707908152267560583343),(173,999903581619535899),(177,76171476657660502212845593),(178,118210050556051),(180,7416311779893550694533),(182,114852565098897933273899035),(183,11806208975237974040597),(184,114859316620747408580976669),(185,11806335077677747380245),(187,106115288473652),(188,96725429056282854917644313),(189,1153051262549876912),(190,477902286114187410320435323021),(195,4612122918173140287517),(196,6936818032816577216652),(199,544756488549490770724594622609),(200,15100780697),(202,108211996324561212066406441),(203,7674638251220450508936),(204,66497967581805463070761108),(205,106115489800244),(206,1860047125753815062),(209,1265564827444174880),(211,8191340761509778399374),(213,12986944728737325260817),(240,454892702174224406),(241,1914239869157523503),(242,1335320),(243,1967574491354084945538468139933713),(246,9445872482559229968537),(247,614079015092254635833548767285),(248,139103322104001),(249,12886237208),(250,9445746396615620690065),(251,725115278161518612),(255,767554863326364489163036991513),(260,10773132750418941878293),(261,238048428597286),(262,732948758531360015135107252228),(263,95119098552372),(264,767581161964536707109125267478),(265,92919806599220),(266,125905424130100),(267,1139536611417161780),(268,127558717841460),(269,774711505958502453),(270,1026915284316102788),(271,1026915284114505781),(275,2535563674273743246029881822486553),(277,41376562282337582873147072985474342937),(281,11678310534),(283,15975173135897138208809),(285,1950086129596571684),(288,27038995825529702877376009950071206872135468654617),(289,1008912430745722932),(290,7564011834922329342097),(291,12618689956786087903254),(292,136902151053465),(293,8560253131031535730821),(294,114912388505734),(295,9445872500154838753332),(301,307041168638461097597651427356),(304,614076596539639133972722679824),(305,292760366809874440),(308,37783027477041820805316652),(310,563010433071112265),(311,102266259734690),(314,136901614051380),(316,60755606814109723131379764),(317,114859316620756203868667949),(320,77380550686333686760734924),(324,1855523183349235720),(325,138554371768461),(329,103366442385460),(331,9445872431974714875945),(332,106115288473640),(334,9187442425142901915673),(335,1720443783642538031),(336,123708817088660),(337,14765154356),(338,139101711081605),(339,9335052420824188600454),(342,5050884556652127446364958874894389),(343,3579082729298287919126),(354,66498041319243261519470732),(355,292766964685021216),(357,842263300809064500),(359,101166076821556),(366,1387199398966370324),(368,103366442254388),(369,15385134050510213914643),(371,963854438668705845),(372,8154424756458767228981),(373,11363433067675876794373),(374,1387141674136010772),(378,1445708812538994720),(380,103916265185332),(382,106115557187636),(383,106115557072948),(384,103365100077108),(385,846777896022474804),(386,106115288604724),(387,13134644785966536564809),(388,125357748551812),(389,15238406759255642546214),(393,15385147560757058314260),(394,1116994423688986677),(395,4058720595963329880089),(396,16913195132),(397,11363464594522804396052),(398,864792844556238901),(403,1116998273120665653),(404,139100905775156),(405,14765203508),(407,9187527997381965676596),(409,454898750293614617),(410,765078983506106699037599383577),(411,126035017979635242799349786),(412,170428664791062),(413,1013422629590343732),(414,454897650781986841),(426,13154590772),(432,14020088513049668362285),(433,139104932667576),(434,101166680801332),(435,968380035106021524),(437,1139514621251829812),(438,1135011021691519029),(439,1139514621251829917),(440,16979828788),(441,106115556941876),(442,139101174472756),(445,515044718680813022298317660212),(446,828757999820709940),(448,68916889186249585466777652),(449,1603336997244936233),(450,15100780691),(452,1153045213423935648),(461,106115691282594),(463,8191219155523746316430),(466,563000535318659101),(471,7674768878700193783944),(472,163284255154217),(473,20771439044077621903010668894841487389),(474,118211393167513),(475,53332152950809),(482,170428664815638),(483,2150175606465101724096830399414301),(484,56826646987982165043965189308180258820),(485,1031445275578318996),(486,1176501089039917271056484411686916),(487,887298196832829572),(492,1459208065542299657),(493,99143871148959455724503044),(499,125357748543540),(501,1026932878649892996),(503,828746454008995975),(504,122060220711059),(506,139101375537204),(507,37783433282871452972195881),(509,4612140917727907192873),(510,995399429886844960),(513,7563957791726800871560),(514,136902688120985),(515,117661167575174),(518,11363649242107861958661),(519,8302034753246813757597),(526,139103322169532),(530,13489971252),(531,9445602261633315512372),(532,15053020595190753755202),(534,923326993851793540),(535,123160269340877),(537,932334193106534532),(539,1585320401323090000),(540,986377388634980484),(541,9298167939326604247193),(542,16980385952),(544,11806479192864413949969),(545,1585320401457225760),(546,114860939934234693262360653),(549,1139536063473451095),(553,77380550686333686760472748),(554,1679508),(556,14765236276),(557,1135037413527888044),(558,563003285574262809),(561,13209454077727453339680),(562,2150170653798176453410861072367660),(563,2251609936497299083896645445173292),(565,999917328803684502),(567,139103321661492),(568,9187347846800405168281),(569,562985691106246678),(571,13423403151),(573,932349587209011350),(578,101166412242996),(580,68916188137897948341239860),(581,1013430876330598560),(583,7637857366808617689224),(585,563000535318700064),(587,62871005538427247334113413),(590,240188780772654411993527296020),(595,29319919527907518755242016),(597,549493036447744019),(598,138546787024920),(607,139103322226893),(608,7933005263191407755399),(609,26296830094016060927975446),(611,12617996332616565047303),(615,292766964685078550),(616,905309847033135249),(617,126035128804232467466305562),(620,1010196854899879905402200621122),(621,19647332149671341664116744),(625,2398355981898344538134),(630,269902968640626434001976442908),(634,562985691508899862),(637,1139540462795194525),(641,1139547060267884750),(642,1860034479557951510),(643,435579043897361967706576557386363562172445),(651,136900204765236),(658,479138177808791629520348145693450481958940),(664,8052809885368284702762095335383058),(670,136354073288905),(674,123709756219444),(675,136902151184436),(679,77380403053827703516528797),(681,122113314174702018944639008),(684,12618969110135473422358),(685,103365100068916),(686,13134568224772871233541),(688,6789122479187865673780),(689,1135030266030686356),(690,3726683693039764185108),(691,139104932864184),(692,9445872513347166208052),(693,563001636306796566),(698,139103590449315),(702,1612349146516873289),(703,196819158556719),(704,391853303111426070),(705,196819963920425),(709,138555176222816),(716,86321931657268),(717,2535563670948496279326200072478766),(720,140754468184116),(721,563001636306821145),(722,129757943210147),(726,32947139744644019507281964),(727,1639378441399271468),(733,292766964684947476),(739,16040706222),(740,106113812078644),(751,4612122919273859915805),(753,1153058405080047668),(756,4612122918174616682528),(758,11363649245956354228265),(759,1153045213625295005),(760,139100570230836),(763,10330505473189151449105),(767,67077591777318),(782,210014908981327),(784,25636356155),(786,29319919527919614054105110),(795,67077591801897),(798,1751936540138848260),(799,3481897),(800,12130544221903226470881691335905116169),(801,2924897),(802,3449113),(803,1751958533056086060),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(809,8154424698183241670709),(810,1769972931565568044),(811,423386198627917846),(813,3547445),(814,227055459901478),(815,65967969568596936395267506744143880217),(816,17613731421256547063769279142847102980),(817,633901471001066607665733009607),(818,4612122915424361062417),(819,1139516820946182196),(821,309514328670750137590145556488),(822,7674624745370176069774),(823,51681207738406),(828,3514649),(829,3547417),(830,3219739),(831,3350811),(832,227055728377897),(833,2398355985747843219478),(834,9445872497402972487732),(835,3547421),(841,4058707070319363227680),(842,563010430923350038),(844,3547433),(845,14352044320389790793794),(846,14794766178158820032578),(847,1783483730447679532),(848,14942340130748496445506),(849,1819512527466643500),(850,1842030525603495980),(851,1153060607593242676),(854,391853304453603350),(856,2287567419519688425480),(858,4611978786491584528416),(859,4612235516959581970452),(862,13208323652227797712937),(863,6789090938591941992500),(865,3137847),(868,3547447),(869,47833453740057),(870,12987070831176628543513),(871,75261831034618654268923929),(877,3547457),(878,119997989111268247358480454),(879,4612122919271846354961),(880,103366441467941),(881,436896997510029334),(884,1026900988382969956),(885,188570942292006),(889,3481929),(890,37782510954681564624494617),(892,900800198816596040),(893,1026930676471988276),(894,14610298737421724516418),(895,864771401797632064),(896,1134987379439861884),(897,963850593599782998),(898,9187509980785439440949),(899,684627416702812184),(900,1540284404982276118),(904,3514711),(906,1008886589873487968),(908,307041169708493860410606764060),(910,12986944728737727979552),(911,1121513967912951894),(914,4612122919274463871008),(916,3514721),(917,657604719426961424),(920,3416421),(921,6973432263148120498208),(922,3481957),(925,30528587007530124731269128),(927,3449191),(928,3481959),(931,1117016417277452492),(933,140754468692168),(935,1153058409375342745),(936,103366442246196),(937,136354073264332),(938,119996218102232281767944212),(939,905329638712156295),(940,9445602264933326913681),(941,81922609283096),(942,702645114753835061),(944,18135842874288826065534996),(946,1116978477883990077),(947,11678310537),(950,2398355975300804952081),(951,7416419867934143488133),(959,10330568530181004402708),(962,123709957996701),(964,89618586804285),(965,1153045214564942031),(966,1387177409069359124),(970,139103523578056),(974,4612235510912603635741),(977,9334921797192064974900),(979,11806353092076257116189),(980,1153060608666992797),(986,551306617997880529880193097510144595607556),(989,614076293828537355353701097525),(990,96722367338178761611288624),(992,1134989028707237940),(994,547235391754325861582085693575),(995,140754468438173),(1001,563003284097769513),(1004,9150490364358582894632),(1005,1153060608667033652),(1006,14942159953224739758086),(1007,262472608284849956900842233900),(1008,1117015317967151310),(1010,828746454143139973),(1011,1121476580557750358),(1012,1117010918779699332),(1013,900803498021822473),(1014,20771155060629888646737203813885034520),(1015,8191223667918795579534),(1017,12986944727637813633041),(1018,80273342496854),(1019,8301904129062719258757),(1020,15369576611),(1021,1391667813751791620),(1023,1860038328989302806),(1025,3726634156192440827926),(1027,1121502422436692125),(1030,869298643609600052),(1036,1387212592636117012),(1039,139103321989172),(1041,29319845686892426971840520),(1043,6003756666483628574841076931772422),(1044,229252201406490),(1045,3468379716619109343251),(1046,15369142405),(1047,1540284404713701401),(1048,1139516820946174112),(1049,4462608014786254092587878518456456),(1057,210019539492955),(1061,77378373754334915199254673),(1063,1787965337627713540),(1066,51681408991279),(1067,210013231210558),(1071,136349240836228),(1072,14765236377),(1073,1270064574820999191),(1076,130870131137938629264220189),(1077,262472608284849956898157551620),(1078,170428463538214),(1084,123709488234653),(1089,188022595969097),(1092,106397573627091220791820296),(1096,125908846616709),(1098,12101424440460393652249),(1100,986391683225854100),(1102,9335169523751355654197),(1103,2892057),(1104,118211393142937),(1105,210015110283326),(1106,4612122919271846379549),(1107,28412966809682178847457300),(1108,28412966809682178847457288),(1109,3383639),(1110,3383607),(1111,1153027620231151761),(1112,2287634973514098982932),(1113,3416445),(1114,139103321989273),(1115,1589839396126687324),(1116,37783433354953239219109920),(1117,37783433323428041827393568),(1120,10330361346456203501573),(1121,8818336396435833102476),(1123,188572552904726),(1124,9150274186628532019249),(1125,136902150922312),(1126,552147553871704218008820039700),(1127,170428463489046),(1128,3383679),(1129,4612122918174616723516),(1134,11363757328498918924313),(1135,1121502421430075528),(1136,101715093749800),(1137,932334193576419462),(1138,869299744127860893),(1139,869295893421146248),(1140,196819964174406),(1141,55616233081574214498517032),(1143,136350247157824),(1144,139103053660256),(1145,29319919527919614859722784),(1147,37783433305411993916276796),(1148,4501501003276764282912),(1149,1724931989905735712),(1150,101715093651496),(1151,905324690909896839),(1152,7674764365205163180177),(1156,1445708813008764960),(1157,292766964685078548),(1158,101709120864280),(1160,15101173961),(1161,122060220735623),(1162,37783433305411991298613273),(1164,1720443783642538049),(1165,84672462872628),(1166,269902968419197943425664540733),(1167,2629943),(1168,140754200109240),(1169,12618072899308124168217),(1170,59380406329385),(1171,37780887443024900887068680),(1174,1153045214430568608),(1176,136349710721076),(1177,1135030266232430748),(1178,262470492037476332793191841836),(1179,436899747228819481),(1182,7933005284632488460420),(1184,29319919473868721810046984),(1185,13134536684179162431493),(1186,55528894365737),(1187,16979828884),(1188,1044947826982305928),(1189,3416373),(1190,17613609726801040773935577305480077316),(1191,112713432014995),(1193,12986944728737324965905),(1194,118207298977924),(1195,7896071240446439505981),(1196,1013396238090027144),(1197,11806208975237504278545),(1198,123709488152729),(1199,3383655),(1200,3726571104149061410857),(1201,196819964174377),(1203,4058720597062372016160),(1205,10537312308),(1206,3579078225696647258134),(1208,68725986828317),(1210,328790262736429063),(1213,1391681012522254396),(1214,1711436584387518493),(1215,112713432014996),(1216,125909182554260),(1217,4612100385331260833830),(1218,170428664791078),(1219,1855518784765788192),(1220,292766964483670048),(1224,2629929),(1225,4543789646985258791548578461524104),(1228,1445724208050700348),(1230,549490835746865190),(1232,2941239),(1234,4612122919272450531357),(1235,563003285574238233),(1236,37783433305410893599178784),(1237,169328817643556),(1238,1008890439305035872),(1239,139103120875677),(1240,175926222913568),(1242,4501442454832206561312),(1243,12987070831177568067609),(1245,10920927384338698674214),(1246,170428664815654),(1248,208915598639164),(1249,8302025743298712887456),(1250,1589806406750928928),(1251,29319919527907518889558048),(1252,9445602257235134111805),(1254,19647332235247982129446932),(1255,37783433305411993916112928),(1257,37783433354935644885319712),(1258,3468379737511440990233),(1259,3514697),(1260,197366498344998),(1262,30528070408622418444886021),(1263,1787965337157812228),(1265,262472003526792244406432153644),(1266,136902620020800),(1267,4612235516959112011801),(1268,238048428572710),(1270,1441205211434917905),(1271,4095582550115855319084),(1272,51513832128340463358948482500849377305),(1273,14899962013),(1274,136901614182452),(1276,454900948511522824),(1279,12101519029247312207942),(1282,29319845686869884097691656),(1283,14942340134597927993410),(1284,864776896871931929),(1285,423374103127572512),(1286,196820836663334),(1287,1607818055877165076),(1288,169328817643540),(1289,11806479192865823260701),(1290,1261030437799796743),(1291,8215069157966257656968425051930630),(1292,170427859410966),(1293,1212509),(1294,761877),(1296,15100780596),(1297,563000535318757408),(1299,10920927384338228887560),(1300,990895282853224595),(1301,62870636653085369849487502),(1304,125908846542981),(1307,86321730322579),(1311,1860038328989589545),(1312,3210012724991264759828),(1313,2398355979149968146454),(1314,1787976885251268612),(1315,436896997308899369),(1317,1337586683192967176),(1318,1860047125082587158),(1320,16980385988),(1321,10330847735215691055112),(1322,936844940499099784),(1323,67077592096815),(1324,66497856833787026402869393),(1325,1607853794636169276),(1326,14905446628855839596585),(1329,32038895664264827462058000),(1332,828754151395762311),(1335,19949194611138482535448580),(1338,1333088032240345093),(1340,9445602263833815302304),(1341,1153045214564835488),(1342,1153045214095057056),(1343,1153045214095073440),(1345,127557107785864),(1346,8043748802220925706402),(1347,10268778629),(1348,101165808427141),(1349,120956547833989),(1353,9445602263833815302289),(1355,734167012603887702),(1356,140754468741308),(1358,140754468774076),(1360,228706606759998),(1362,12101501001654058950673),(1363,7674714826158011121799),(1364,1135012671898640540),(1365,139104932896993),(1366,11879637126),(1367,1612344197774909478),(1368,8781650092566125265041),(1369,24181209923189713613799432),(1371,14610298741271156064322),(1372,16980385940),(1373,1153045214429700129),(1374,1139516821281816738),(1376,210015110414398),(1377,9298059818841827450941),(1381,136904298799288),(1382,51509734935509093607023667548965191684),(1383,139102919516317),(1384,14905469169393964777511),(1385,118208037290131),(1387,689119468974743604),(1388,4612163435725574111261),(1390,17613609726801040847736056702350442500),(1391,1585320401255530525),(1392,9335115471767049879709),(1393,170428463259667),(1394,29319919473846178935898120),(1395,123708212748441),(1396,32039854985043497655459884),(1400,887310291930628229),(1401,170428664791087),(1402,196819158614057),(1403,210015110283329),(1404,1333105624627839001),(1405,139104865722574),(1406,1153060609472446652),(1407,16980222153),(1408,136354408882380),(1411,210027525054511),(1413,62871559003799854209179781),(1416,4501500985682296021017),(1417,8276094660117651752209828521984032),(1418,208924121587772),(1421,269902968788186869195566759980),(1422,1711436584052031547),(1424,1044949476249747589),(1426,136353871487108),(1427,210014908588079),(1429,544722937205041189675008729096),(1430,1013431975439507609),(1431,8412679160296561352741),(1434,106113677393944),(1435,170427591024662),(1436,968384431072116881),(1437,9187491968584946090036),(1438,8707908152267493474478),(1442,7674638256168252850309),(1443,195720318328900),(1444,8032705744873831626048321559461917),(1447,140754467790909),(1448,3925101313739088702876491449669232917922283552),(1450,1008926177124515936),(1451,1441220604597854240),(1452,262470492037476332790507159556),(1453,108312969494662),(1454,136904768495800),(1455,136902688121016),(1458,210015110414430),(1460,14094897793815267631136),(1462,1720442134375030846),(1464,139103792046244),(1466,9445602264933595324561),(1467,932341890627543180),(1468,1860157077788606486),(1470,4501428928088392564768),(1471,74961075566961964667256977),(1472,936844940499099788),(1473,36875705778900111823470621),(1474,19647332181198188725927944),(1475,6493974569610130817159),(1476,8187715631),(1477,140752589643936),(1478,12986944728737324933137),(1479,905324690909896837),(1480,114859759342613973703311405),(1481,828750302635278483),(1482,122609909424262),(1485,139104060448988),(1486,140754468774108),(1488,113263121064073),(1489,9445777926760882086064),(1494,101165338599559),(1496,828750302635262087),(1498,309514329740872988338164072470),(1499,106113677393948),(1500,55616491367525793297211525),(1502,53881908879382),(1505,1855527031841275912),(1507,9335174022963675234504),(1509,4612122917624860639254),(1510,136354543149262),(1511,1153045214564786336),(1514,16979828889),(1515,4611978786491584479254),(1516,1802373),(1519,1612344197774909481),(1520,828750302635253896),(1522,170428463489065),(1524,140752589652175),(1525,15101100189),(1527,1153045214564942025),(1528,120959769223301),(1529,11806208975238779346969),(1531,1711436584052072477),(1534,436896996973256729),(1538,1013423726082072711),(1539,3468379719917845553172),(1540,1153060607593291933),(1543,833213764114645015),(1544,59243416400319521383055493),(1545,29319845686869884097708052),(1546,1026932878649893001),(1551,10330613570575056158737),(1552,13134536697924534214661),(1557,210014909087809),(1558,8818588620008420090052),(1559,9445746397715199697049),(1560,1396163717603172377),(1563,1013431975908999325),(1565,139104932896988),(1568,981897982155882520),(1571,14905446628856040955950),(1572,13154590867),(1574,14094852756718811095065),(1576,8117414157133615865989),(1577,15089914069593136472110),(1578,12987070831176427577376),(1579,3726665689087957319702),(1580,4612235510914549817373),(1581,1860038328989589566),(1583,1603411766250586148),(1584,8301827550826086908040),(1586,422001312409900257559334009408367641116678),(1588,195719848296484),(1589,88520954478620),(1591,88520953921552),(1595,136904768757944),(1596,6494042131851214160008),(1597,102266461036706),(1599,76472675441733133644497041),(1600,139103053660188),(1601,11363649248705133297709),(1604,262472003526792244405962391596),(1605,136349710737557),(1606,136349710737540),(1607,136354543165644),(1608,3210003713942310035476),(1609,1116984526607818884),(1612,14765236371),(1613,139104932921528),(1614,139104932528297),(1615,20771398479259925756917312190813782062),(1617,8560253131035562279046),(1618,140752589529248),(1620,986376289861664908),(1622,1044941228771451043),(1623,32039855025575894636969988),(1624,139104932864188),(1625,7674777876553801015432),(1629,1139547607807819828),(1630,1117003218775326857),(1633,18135842811238431282331656),(1635,8264843959344669401113),(1636,436896997510225961),(1638,433311053604868139712348897324),(1639,240188780329932567419241570324),(1640,11363757328498919055401),(1642,9150274191577006022788),(1643,1121520017173192864),(1645,1153060607929049296),(1646,10330505479785952739345),(1647,1044949476249747465),(1650,702645111263600673),(1653,1139547060267901129),(1655,16979828883),(1656,1585320401323024457),(1657,5131999333438996736523977849225361),(1658,139103053307932),(1659,77380587192420445796605976),(1660,8191286718314249896081),(1661,10330613578272711319569),(1662,14905446628856040898589),(1663,14905446626656480772125),(1664,1387141674538803220),(1666,170982246170686),(1667,140754468479133),(1668,1153060604506030237),(1669,1013415480079679516),(1673,436896996973256726),(1674,515041394061004091374806638734),(1675,10330505479785952755729),(1677,1033125766064871907334),(1678,170427859460137),(1680,1139531664957227170),(1681,1008890439170834528),(1682,16980385945),(1684,1387164214594281513),(1685,16980123805),(1687,123708817023136),(1690,1400675013006532637),(1691,2213847997219260776468),(1693,1117002668414541833),(1694,262470492037476332790977060868),(1695,30527775260712291088408584),(1696,1153060608130384072),(1698,139104932405401),(1700,47833453764633),(1701,47833655091225),(1703,981899631423717575),(1704,6287809447624055307756440553619478),(1706,7674638256168252833927),(1707,1153060607929049303),(1708,9298280511169976664088),(1709,968380035106021512),(1710,1540278906215882774),(1711,9335174022963339526329),(1714,12986944719391476154397),(1715,1441187618040913952),(1717,7895909108658213396501),(1718,10330613578271906013204),(1722,6789122479188066500624),(1723,9445602264933327044641),(1724,1365185175439622160390),(1725,1044947826713690286),(1726,15089733919008555704326),(1728,5838675975),(1729,2535563672459985595237813312790574),(1731,2150098845719558013830939430526982),(1735,1540282755445891079),(1736,16980418785),(1740,17249050688),(1741,29318849481636657039179805),(1744,8781663611061588770958),(1746,140753059029157),(1747,3726634156193246257193),(1748,62569032400989367489888392),(1751,107602810669858705757347881),(1753,131406069620886),(1755,53171269930242353736233300007479058438),(1756,136904567431352),(1757,1031446924644434117),(1758,14698127508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676202 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1842019c5230ea5 0x140c6ab87530b6e 0x17ac01281f10c62 0x1a8a012c81f004a) (w 0x159a057c0db0f6a 0x18b454c41f193ea 0xc361c98bf285f7 0x156218fc1f10f6d)) (q (w 0x22ac456811b0726 0xc3619f830d0da2 0xc7a1bfc1f10fa9 0xbec194837f061a) (w 0xbec0f8884485f7 0x7c443d42fb804a 0x2f1a0f8c46f05f6 0xbee205884509fe))) (q (q (w 0x2f1a186c11b114d 0x1f5218fc4ff0816 0x17bc1bfc11b0986 0x34943a987b70936) (w 0x102c316874b17d2 0x21ea18fc31f09fe 0x13fc18f83d1978e 0x9417d81f10816)) (q (w 0x13fc22583d083e3 0x112a17dc1f10816 0x154a18fc093012a 0x217a1e8c06b0c92) (w 0xffe00f808900fa 0x18f2204ca1d0c0d 0x15c220cc113022e 0x185220fc5b10b0a)))) (q (q (q (w 0x2b2c55c84ff05f2 0xbec43a8865067a 0x2aac01a87ad0c4e 0xcf6012883b0726) (w 0x7c09b8d9103e1 0x1fec4d541f1867a 0x1dc0df8cc301d6 0x8d4597859110ca)) (q (w 0x21d40f88873005a 0xcf601a87ad0b0a 0x504035894d144d 0x157c39c867b0d32) (w 0xd041a686190b4e 0x1f2c286833d067e 0x155459780771a7e 0x164443a802d10ca))) (q (q (w 0x189c42688770b0a 0x8d40f88873037e 0x17ca035c0350f5a 0xe84313833d863a) (w 0x10c60358035046a 0xd43d68b710059 0x1ac21881f110e6 0x1dc5258af880d7)) (q (w 0x1eb4018802c888f 0x10c40f88873006a 0x14346db87ca88a3 0x18fc33c86d7142a) (w 0x219457c84470d2e 0x30ec03581f908a2 0x213443b8431005a 0x21cc01a87ad037e))))) (q (q (q (q (w 0x213c5a4406b83e2 0x50409d8d6500da 0x17ca036c6790e52 0x7c2c9862713ea) (w 0xba430a443180d6 0x10c41d08627067e 0x184439a8c5e85d3 0x21d42aa82ef0d72)) (q (w 0x10c417482df0c4e 0xbbe3138b9d03f2 0xbdc4a586d30099 0xbbc2868d6b0f96) (w 0x21cc0fc843105d2 0x2732174c03503e2 0xe4c16f86531ad6 0x21cc0df8c9d13ea))) (q (q (w 0x143401a87ad03e2 0x1c0a177c06b003e 0x31ec24282510462 0x27d402386a70d0a) (w 0x11e2c986270fe2 0x2e746a0833f0559 0x7c443986270c2a 0x7c17482ef008e)) (q (w 0xa7464e404780d6 0x11c41d80350f5a 0xd403087ac80d7 0x11c41d86270ad2) (w 0x73467c404780d6 0x41c0bb836680c3 0x96400f406b806a 0x9661b9830283e3)))) (q (q (q (w 0x2bd210ac215003d 0x4ac42f429d9342 0x88c5214125824a 0x10bc64681a88257) (w 0x1ac25e837b092e 0x203405a82fd06e6 0x1cca111c1cf1002 0x1ac3ea81b709d2)) (q (w 0x6de1ba889706e6 0x1e5c111847f11ed 0xe6c2fa84e9036e 0xdcc17f88970faa) (w 0x14cc400833f06ea 0x40a035c06b0a32 0x21fa0bbc1770b92 0x178c03541b780b2))) (q (q (w 0x178c44242238486 0x66c0bb82230486 0x1ae03588848447 0x1aa111c6350445) (w 0x1ae111819b02ee 0x7a0bbc1cf11fd 0x73c53c40818102 0x7c4468961067e)) (q (w 0x21c41f982490b0a 0x1ac31a874f080a 0xd409881e50646 0x1614225419b8bd6) (w 0x66c315874f006a 0x7940f642238bd6 0x88c0cd862b0262 0x2ba0cdc32316be)))))) (q (q (q (q (q (w 0xd2434c823b14c6 0x1d1408e806f00ea 0x2f7c401873b12c2 0x80411482df07e6) (w 0x2182057c9250b56 0x102450841ed89ba 0xc22111c94b1166 0xc8c0ed81011512)) (q (w 0x8ee31a874f0b0a 0x1e4a121c9610f9d 0xe2c3ac801f10d2 0x25f44d286df0ed6) (w 0x9b42cf85850486 0x7c31a851907e6 0x8ec238833f0e9e 0x17ac01a86350492))) (q (q (w 0x794191806b039e 0x232c205819b0262 0xab64b086e88487 0x32945c58c050029) (w 0xbbe4b0887e85d3 0xfac62482e90559 0xbbc0f48ca51512 0x102c11d824300d6)) (q (w 0x1d3c2c28249003e 0x18d42f5803507e6 0x2ba121c8cb0646 0x90c1ae87cf0fa2) (w 0x1d3c00f80350b0a 0x18d4124823b0bd6 0x102c0cd806b0742 0x12c408540af9196)))) (q (q (q (w 0x36643a5410b89ee 0x8ee12a801e8337 0x2a12121c2230d81 0x9262008aff054e) (w 0xeac1c782b70d49 0x9566b38c53074e 0x26a2146c2d10519 0x233a153c4e90366)) (q (w 0x331c3d742d19a0a 0x6c43db42e999ca 0x1dec0df879085df 0x6ec0e087ae85ef) (w 0xbbe17787d485ff 0xc8e00f8d4b0df1 0x335c2ec82b30f79 0x2bdc30f85110b7a))) (q (q (w 0x22b436486d10ef2 0x8a42fa83930622 0x18cc03c85910fc6 0xc8c20584a11002) (w 0xf3c00f87030236 0xc8c2c985d08647 0x99431981e50b8e 0x10ac42f8955079e)) (q (w 0xbec3808457089e 0xf944aa83dd0df2 0xeae2c2885e86f7 0x255401283230e01) (w 0x32b4190885e87bb 0x7941d583cf07ba 0x1e442f43ab879e 0xfac200c40b07bb))))) (q (q (q (q (w 0xc8a1d5c37b0756 0xf3c1d581f312aa 0x101409b885e880b 0x10161bd83eb0816) (w 0x164409b833d049d 0x18b427f88011596 0xfac2058405100a 0xeac0f9813106f6)) (q (w 0x1adc4fa4137879e 0x1e242fa80df0646 0x169438085a7096a 0x2d6c6dc858516e2) (w 0xeac3f181f312aa 0x279a127c137079e 0x6c1c383010bea 0x140425887010b4e))) (q (q (w 0x16141278b710b4a 0x9ac12f8b5b1002 0x4dc1e783ab03e6 0x93e54b83ce826f) (w 0x7cc12fc0af10bd 0x1f8a135c3cf0f3e 0xf3c2008323876e 0x93c09b871504d6)) (q (w 0x9ac6a5824e867b 0xc8a19ec33d0df2 0x1c545ad805f11be 0x7c135824f026e) (w 0xdee1e78801067a 0x1bcc39587271719 0xfcc6bd841305b2 0x9941e986f907d6)))) (q (q (q (w 0xcf400f859304d6 0x14641bd83cf1002 0x99612781370e2a 0x99420580790645) (w 0x9ac12781370e2a 0x32b2127c3cf1002 0xe4c4e942658642 0x15c42d381bf0bea)) (q (w 0x1f8c3c481370e2a 0x1c041e781e504ca 0x2d6c127858516e2 0x1fe437c81e50d9e) (w 0x4de42f824f079e 0x294426e89370e29 0x1f8c09b87030966 0x7ce380895503e6))) (q (q (w 0x7cc42f859304c9 0x4dc08784b6849f 0xb4098816b04cb 0x4dc2ba840b0896) (w 0xf740128715003e 0x9ac12f879e84d7 0x6c67a8c0884d7 0x1c04127862f04d6)) (q (w 0x34ac38041f383e6 0x9ae09b84b6849f 0x17ac3818c9d0895 0x43c1ba8547153a) (w 0x1e4205824f04d6 0x10e421981310ea6 0x1c0431781f3085a 0x43c12f8c40821f))))))) (q (q (q (q (q (q (w 0x7cc21684390866 0x8a469a89bc821f 0x1c1425986e91902 0x4dc3a98d45003e) (w 0x7cc21684390866 0xd5408786ff0e02 0x24dc478424f826e 0x1bfc09b84b309ba)) (q (w 0x1c041278707021e 0x43e3fa81f30866 0x4ba0f9c595003d 0x11b43f0412f8a5e) (w 0x97e17f82f6849f 0x2ee207fc1d901fd 0x74c3ab426b83b2 0xbfe33387a285ef))) (q (q (w 0x7d2191c49f075d 0x3424b41f583aa 0xdee2ce85ac867b 0x1afa13cc06b04f1) (w 0x170452b438786a2 0x5f6472817c8757 0x20ca013c295004d 0x129406143af83a6)) (q (w 0x34e30780d28187 0x79a1e7c2771635 0xc9400f41e78572 0x7a1eec5f3064b) (w 0xb3400f44018b26 0x83e107801e859b 0x7a15fc2bf003d 0xb5c00f42d585aa)))) (q (q (q (w 0x10162c6801e85af 0x7a204c597003d 0x163c00f442f8b12 0xc86190801e8863) (w 0x7a182c305003d 0xb0c00f42d985b2 0xb06160801e8587 0x7a049c093003d)) (q (w 0x23400f40998132 0x226044801e811b 0x7a03ec07d003d 0x84c00f4085810a) (w 0x8c6118801e8427 0x7a048c091003d 0x94400f444b93ea 0x95e12b801e84a3))) (q (q (w 0x87200fc253003d 0x8d410d421d846a 0x94e11a832c8437 0x26a04fc235013d) (w 0x8d4050409b846a 0xc5611a83148143 0xc9a18ec2350639 0x6fc32f4235846a)) (q (w 0xcb610a8572864f 0x15bc2b982870435 0x20fc02c8838889f 0x115e63b843a88a3) (w 0x31da196c42f0659 0x10ec230c3250802 0x10b40878601026e 0x4c442f81e50872))))) (q (q (q (q (w 0xd441fd86e88877 0x4dc0878275089e 0x10ec42f80af0dfe 0x11b61ab88d287f7) (w 0x180409b83fb08ad 0x79421c842d021e 0xd520f2c13110be 0xfcc15643fb826e)) (q (w 0x43c1a885910df2 0x10ec1fd80af0dfe 0x79642f81e50b0a 0xfec0f285eb05cd) (w 0x79642f80af0dfe 0x2faa173c585089d 0x9960f28265026e 0xfcc0f2882f0e0d))) (q (q (w 0xb9c15643fb80f2 0x2dd41e0833f0642 0x1cac1c582db03be 0x1c843bb8b8d1146) (w 0x6c1fd88ab0e22 0x43c2fa8519122a 0x18d40f28707026e 0x2554381807907e6)) (q (w 0x99438a86ff10be 0x79422e87068037 0x43c13287150036 0x30a00dc9550e06) (w 0x30b420d809b172a 0x2b2c250844b0846 0x6c0f281370b22 0xa1c128409b8c66)))) (q (q (q (w 0x16f411085d308a6 0x18d41368c570187 0x146437f82d700f2 0x112c19686e9076e) (w 0x43c30081370802 0x794383811b0036 0x1e422e86fe826f 0x1c1c08781371a96)) (q (w 0x112c2f9410f83ca 0x26c37c8d4b0802 0x1c1c08787150c66 0x217c25e801b03ca) (w 0x32ba04dc85f0fce 0x8c179410f8886 0x33a011c0eb027a 0x10bc2ea40cf85b2))) (q (q (w 0x223c03c8840826f 0x99618283ba83bf 0xca125c0090495 0x3c04d40338a4e) (w 0x15da007c019002a 0x176a00ac5b307ca 0x16cc16b8639085e 0xb146aa40198936)) (q (w 0x9664b58258850f 0x26a156c08d0fed 0x1f92162c10901f6 0x2046ad42e7811a) (w 0xfee07b809a865b 0x25ac4bf8dbd16a9 0x49c091809a8837 0x20414c88ea8847)))))) (q (q (q (q (q (w 0xcb614c832c885b 0xd5214ec29d17c9 0xcbc2f9443987d2 0xf72197c275020e) (w 0x95a21dc6270802 0x85428b444f8566 0x324142821e88af 0xb6402a805b003e)) (q (w 0x15600484a300fe 0x5144858a69089d 0x37c69181070286 0x6b45eb82ce80b7) (w 0x2c0048a8916b6 0xe4c02d8309096e 0x100421d8887070e 0xc94057883d0222))) (q (q (w 0xb9c18440098aae 0x16e1a785ba8017 0x326057883d0f9a 0x5645d88a8b0135) (w 0x31ac0808cef0a1a 0xd441a788870f9a 0x50e057883d0b76 0x240054145864a)) (q (w 0x221a004c32510fe 0x54c6358ad90876 0x2425b83e9135a 0xc94440814501be) (w 0x348a005c0af107a 0x5160a981570102 0xc940a28a891359 0x5140d6800a828b)))) (q (q (q (w 0x41c22b80088017 0x2ab411d40098016 0xb340f8400b83e2 0x58405c809a828b) (w 0x2e60d281a902be 0x102404c84bd0495 0x404064424b8012 0x5540d680df0a2e)) (q (w 0x8ec005805714d2 0x2e2048099064a 0x55202bc0590011 0x50a064c107135a) (w 0x23fc0aa81ad01be 0x9fc12b8233024e 0x15c064821f04ba 0x2c2048099064a))) (q (q (w 0x41a004c0090496 0x256c36888ad17ca 0x55c63581cd0f22 0xb3a005c39302aa) (w 0xf8c01e87311b5e 0x328c5ad86c107a6 0x26b409381230622 0x8a41c9800b0222)) (q (w 0x24057883d097a 0x3d4244400b8b22 0x26b40db8557128a 0x23c3c8809b0572) (w 0x20f40058083012a 0x6da005c009015e 0x1cc431f8741032a 0x261436086c51296))))) (q (q (q (q (w 0x9d416f80af107a 0x2e004800b0452 0xe8c3a286991375 0x8a46d38bdf12c2) (w 0x3643c8403d87e6 0x5540d681cd00be 0x35742c0405782a6 0x1bac08380570222)) (q (w 0x20f413a82290726 0x219c1f98009015e 0x7e420f40578016 0xb7c3c682f3110e) (w 0x26ac11c83da8107 0x3bc62386e502de 0x20c53a86490c9a 0x1d0436885830b82))) (q (q (w 0x4744a5863f0de6 0x1b0436288ad023e 0xb7c4de887f0b02 0x2144114803d0726) (w 0x219c02b83f31102 0x2bc41e80090016 0x53a004c8850262 0xd24680400b8126)) (q (w 0x2974024886c80af 0x17743024049856e 0x32603e8b868107 0x3be1ca85c11581) (w 0x119207ac5eb10e5 0x187c4748b650afe 0x49e2fa855513de 0x296c2d582050abd)))) (q (q (q (w 0x184a0a1c35b0b56 0x83c0f8416f957a 0x6de118805104de 0x1e2a11cc0991ab5) (w 0x8c404e423b8a4e 0x9fe248800e8497 0xefc2eb836d0b8d 0xb36652800e850b)) (q (w 0x153424884f1001d 0xb9e0f48c2f194a 0x29f45c58a7f001d 0x3a1c3c1d706db) (w 0x32941d1cb8b0a56 0x34bc1d18550877f 0x204046801a87b7 0x2e06f800a8037))) (q (q (w 0x10a21f1c00910e5 0x2dc007441f98a6 0x17e41728336889f 0x1aac33e865502ba) (w 0x4c04d415d8576 0x512006c017001a 0xf8c3d74013841e 0x564091801a802f)) (q (w 0x4d4345820c8247 0xa3209aca750832 0xb7c6684145814a 0xa3603587b0841b) (w 0x180a19bc3491639 0xa3441f441986f6 0xdec0418462851b 0xd444f84083926a)))))))) (q (q (q (q (q (q (q (w 0xe441c6865b0d92 0x8de1a8823688cb 0x1d72238c0730c81 0x13dc0074045808a) (w 0x854217801e88eb 0x33e05380ce88f3 0x79211bc465046d 0x41c22a41e5820a)) (q (w 0x7cc04c8a8288cb 0x125e2178ba2890b 0x71c201844f0199 0x24c227c2d9019b) (w 0xa640e788308933 0x12540074299801a 0x100e16c8403019a 0x120c29c82550851))) (q (q (w 0x17b41bd42558a2a 0x96c179437b99a2 0x71c201425b85e2 0x82a258c05f095f) (w 0x188c34987790522 0x82e1c9851b0b86 0x33740a084b10f2d 0x12042df89668963)) (q (w 0x2da423144c38a36 0x118e39687450ef2 0x11fc24384990f2d 0x222c2d886168933) (w 0x1e5a1b7c00d06de 0x113e29e8097089e 0xd341a080eb0799 0xe9c1d481ab0962)))) (q (q (q (w 0x44c36d867b0e52 0x215416887790eee 0x132c28a85fb10ae 0x6fc16f89750726) (w 0x11c444443cd90de 0xea45798ae31906 0x1b2432d89d70e52 0x2d1c39c87370db6)) (q (w 0xe9a1d4c2df037e 0xdc37b86db113a 0x171409b84950f2e 0xdbc1618acf0ea6) (w 0x11341d4888b0b62 0xf3438c843f0892 0x223c0b586010986 0x1edc43781bf10ba))) (q (q (w 0x4de26e839317aa 0x1c6c2a08c531389 0x13bc28d84810416 0x2caa105c3930e32) (w 0x21bc3cb8d3b090e 0x13ec2e58afc86df 0x108419f853d091a 0x37c3ec893d0b76)) (q (w 0x12d415281f31932 0x6fc26e8137001a 0x4de2f58bd50f6e 0x6e4026806d0db1) (w 0xf360dc805a8753 0x11363ea84b501be 0x2f6458082490fd1 0x137422644cb95fe))))) (q (q (q (q (w 0x1eda09bc5eb026e 0x3ac69e444d90c2 0xe4c2dd84730986 0x223c22681bf06a2) (w 0x21aa26ac86f10ba 0x16ec23986f501d6 0x135e0df83510726 0x13be08081c503dd)) (q (w 0x2c9427784d70f6d 0xe8426e84d517e2 0x137c272885d111e 0x4dc44b84e90faa) (w 0x13561118770826f 0x19aa09bc5eb026d 0x1d143b5808303f6 0x8dc1c8838d0e5a))) (q (q (w 0xd4411382290d6a 0x223c42e81bf00ee 0x222a041c44d10de 0x20c0fdc0310042) (w 0xe0a041c3510faa 0x20a113c201141e 0x13a427284df0bd6 0x3a041c4dd026e)) (q (w 0x14bc6dd42378a5a 0x2174447820a8707 0x2b82105c083037e 0x29c2db849f1702) (w 0x14441b78b01038e 0x20c44b81bf09ba 0x2821c6c00d0faa 0x1714066847d00a6)))) (q (q (q (w 0x28c416480bd092a 0x345678c7f0796 0x114468884280a7 0x2c9404d86710166) (w 0x37c08480fb0282 0x8044fc40458262 0x12e402983d31116 0x333c241820a80a7)) (q (w 0xdbc02980df008a 0x225c0df813109ba 0x21bc1c680770faa 0x1e5a022c1370106) (w 0x50406f81e700a6 0x112444a86f70cf6 0x145429a851b0e32 0x21bc03b838d008a))) (q (q (w 0x2174447813709ba 0x6fc0988083112e 0xf4c2b240458faa 0x14e06f84b30aaa) (w 0x11401884b51116 0x141a022c13709ba 0x19e433d86d908c6 0x223c43780770282)) (q (w 0x89a050c1bf10ba 0xc444584b307a6 0x13841a780e90142 0x4dc26e804509ce) (w 0xd3c0dc82c6808b 0x4dc44b8bd50faa 0x17ac02287b70106 0x20e2db8b9a808b)))))) (q (q (q (q (q (w 0x1074316818306d9 0x27cc3a940a19572 0x21e424d8491017b 0x17ac02288850a52) (w 0x51c24d800e8213 0x14a44ae854b1386 0x24c067413783ba 0x355c11d800e819f)) (q (w 0x16a0c1c62d097e 0x1f543db80e905de 0x60c041803283cf 0x17ac44284dd0417) (w 0x14a44424227808a 0x1e5a11dc5eb008a 0x6b40da854b094a 0x223c26e823b15b2))) (q (q (w 0x89c44b8045110a 0x1162f581090faa 0x18d420083210be5 0x89e11483348213) (w 0x24d40ff86c30c39 0x8a416f805705e6 0x7fe10685f51712 0x8211dc2c118f1)) (q (w 0x96a002c925000a 0xd6c49a425b8cb6 0xb1e50880570583 0x2112164c35b0635) (w 0x1146cc80451a0e 0xcd66cc8b9c8637 0x2b921c6c00d0995 0x24d45038d3b0902)))) (q (q (q (w 0xcfc1a38cff115e 0x1aec17982f1040a 0x6cc42e888f00da 0xe4643782df01d2) (w 0x29540d4849f1601 0x1e5c02f81d3016a 0x44433c85f70282 0xcfc17887610d76)) (q (w 0xe341cd886f0c2a 0x348408c80e90366 0x211426e82df001a 0x1f5444280451b32) (w 0xc6e2f587b70636 0x57c51488e50349 0x4b600681c9025a 0xb1c35d86790ea9))) (q (q (w 0x25d45c481a59afa 0x10a42fa803110de 0xb1e16f888f10ba 0x34dc458835b15d1) (w 0x22b413d8d508797 0x19cc338894b1166 0xf2c0718065027e 0xb7c2fa89dd109e)) (q (w 0x1076489809a8797 0x222c1e5886f17e2 0x146c55b812d058e 0x211426e85110a6e) (w 0x139442e888f008a 0xb1e27487d509be 0x112624088fb0c39 0x112421481a50df9))))) (q (q (q (q (w 0xb7c2fa89751712 0x4b449e84c8834b 0x2a0a231c00d17e2 0x118c580894f0fb2) (w 0x11f65f881f3164a 0x4fa1e5c3cb0df9 0xeba25fc065109e 0x72462880a30112)) (q (w 0x5f40c543af801a 0x72407d815f1452 0x2c040d3417d801a 0x98419184030736) (w 0x5f404d80b300fa 0x6f43cb83af164a 0x72423e886f034a 0x2214006885d111e))) (q (q (w 0x211426e82c7112e 0x1f5426f84e5008a 0x696442889709d2 0x15c1648d1d1269) (w 0x19cc338894b115a 0x1dc0218d7d0282 0xc4448886f0136 0x4b4447885d0852)) (q (w 0x217444783ca84c3 0x2fc45928462858f 0x98444582c710de 0x137428885370a36) (w 0x137c2728045108a 0x2b72130c4e90faa 0x8340ff82eb072e 0x8a41138b89133a)))) (q (q (q (w 0xa1a0ffc2df0bea 0x340e4849f014e 0x223c02181fe850f 0x7fe018886f10ba) (w 0x3ec09683830971 0x3ee44881ff0136 0x3ec096c3331115 0x137c27487d504c2)) (q (w 0x1374022884509ca 0x1edc18d8897034a 0x34ea07dc5eb110a 0x3020d2c05f0646) (w 0xe1a060c5230a4e 0x11442280fb0c72 0xcb41fd40fb8bd6 0x7fe26e84b517b2))) (q (q (w 0x986022884501f6 0xb1e6cc84dd1739 0x222c26e80530969 0x3ec44b81ff058e) (w 0x1f52029c045108a 0x221402984e910c2 0x1532029c0fb09ba 0x8444580c10c72)) (q (w 0xd7413081e909ba 0x211407d88b5112e 0xdb2022c053008a 0x7b43ea40538c72) (w 0x1162f580fb008a 0x2c9405180891b51 0xb540e480b70352 0x2c940be809a81f7))))))) (q (q (q (q (q (q (w 0x125c44541ed875e 0x22bc1c88abd005e 0x121c396879715be 0x19ec1cc847f0906) (w 0xb5c09d88b11826 0x3a41d08d990366 0xbe006886f0faa 0x33fc0e9815b02e9)) (q (w 0x78c2fb8a170f2e 0x1cb4393867b0d0e 0x25d4074885d111e 0x74c679415b85be) (w 0x150c2438797115e 0x1b1c1d08d9902b6 0x6cc447806d0eee 0x56e00680e910ba))) (q (q (w 0x2bec2db88190c31 0xe846cc852f1602 0x444089815a82eb 0xbe43787d5005e) (w 0xe741cd85b902dd 0x1b435d8175005e 0x6cc42e888f008a 0x3a41d08d9905be)) (q (w 0xbe006886f0faa 0x10bc2d8817b15f5 0xe846cc82d7066a 0x14f459087e882b7) (w 0x2c0427b824902df 0x2bfc0f98175871a 0x1f540b1800d005e 0x2bfc0ba402f85be)))) (q (q (q (w 0xbc4424163801a 0x5d6695802f8f6e 0x3a0bdc97b1421 0x28120f1c50b09f2) (w 0x21bc3cb8d3b090e 0x13e405981ec83ff 0x2c0407d800f034e 0xa1c0f640fb8392)) (q (w 0x44426441a78a16 0xe2c1cd88b1018a 0x7fc0d38b0101f6 0x340e482d7008a) (w 0x3c27c81ec818b 0xe6c0528b770192 0x6f43cb81a701f6 0x340e482d7018a))) (q (q (w 0x3163db8885005e 0x142c27c8a8502dd 0x32600681f308fa 0x3ea062c02f018a) (w 0xd6c34f40fb834e 0x120c55b416f8692 0x277c0b789cf1352 0x17d416f8b8912ea)) (q (w 0x7b642e888f008a 0x1d4a064c0c910de 0xe6c44c80a516ee 0x1e5c0d380fb11ca) (w 0x3ac07180c9037a 0x22143db80c501be 0x7240ba889705ae 0xea2017c00d005e))))) (q (q (q (q (w 0x21141a7885d111e 0x3163db87d501d2 0x1e9c29f8d650fbd 0x252c36c872d02f2) (w 0x6fc33986790cf6 0xbc06240c9869e 0x107a062c86f110a 0x150c67882910906)) (q (w 0x26f442b83a71362 0x22b446886d90e5a 0x6fc33886790cf6 0x120c2a140fb8726) (w 0x213c36c8ab70e52 0x6fc34183a7138e 0x333463f41758726 0x33c43cb85150906))) (q (q (w 0x223c3f9853f0a86 0x2b320bcc00d10ba 0x1b2446889b1160e 0x5e439687210db6) (w 0x38c0ba834d0682 0x2b3c25880df01d6 0x3ec24988970a1a 0x6fc42e888f008a)) (q (w 0x21bc442884505be 0x3163db802f018a 0x1142498163112d 0x3140f98845037e) (w 0xbe01788850f6e 0x21140e983151061 0x19cc18988970192 0x21bc0ff80770282)))) (q (q (q (w 0xbc42e888f008a 0x1edc07488850366 0xc409640c5801a 0x3143db802f0193) (w 0x22140d9805b0faa 0x3163ea87b701d2 0x15c3018c550481 0x22cc31f872d0592)) (q (w 0x19cc33b867b1296 0x12740a085150a36 0x84202bc5f500ee 0x44c632412d862a) (w 0x223c09682df022e 0x5ea096c7b710ba 0x5120b1c5f5008a 0xee4179839b03f2))) (q (q (w 0xb6c0e4831505be 0x22cc30185a7001a 0xcfc2fa80451296 0x89c096414582c6) (w 0x1b043db885d111e 0x58c19f8349028a 0x15c0de879705b6 0x225c42e888f0392)) (q (w 0xbc062886f1a56 0x32402287b7110a 0x15e01787b7108a 0x1cb42a1848104a9) (w 0x50433c867b0db2 0x1144378077093a 0x4b60df885d111e 0x124c44b850d0719)))))) (q (q (q (q (q (w 0x6fc0968145808a 0xbc44287b700ae 0x3ac0f64057818a 0x34ac44b886f01c6) (w 0x298c11f412d908a 0x1b14459863f066e 0x8a450c8b890d82 0x1142fa82df07ee)) (q (w 0x225c4378077111e 0x6f409988451a56 0x32644280c9025a 0xd0436c872902f1) (w 0x5d450a83d1069a 0x217444782df01f6 0x114286886f037e 0x120436d825481f7))) (q (q (w 0x27044d489cf0ed6 0x3ec44b83510bea 0x6fc42e888f008a 0x3240df814510de) (w 0x15c06f80eb01c6 0xbc44287b7018a 0x15e006826e805f 0x2032062c00d0735)) (q (w 0x3454940c9801a 0x4b60068abc81f7 0x10ca0a2c00d06d5 0x341be4163801a) (w 0x5e60068a8482eb 0x1a12001c00d0005 0x3468441a7801a 0x7fe0068c7e83db)))) (q (q (q (w 0x238a108c00d1a29 0x340c74227801a 0x9060068806831f 0x40a124c00d084d) (w 0x344184103801a 0x34e00680d284ab 0x212a130c00d1279 0x3405c426f801a)) (q (w 0x3600681b68173 0x18e429988ef06d9 0xa1e01781b7908a 0x60a148c147001d) (w 0xbc060c4ff0182 0xbbc4478ad8858f 0xb2644b82870faa 0x1e5401742c7858e))) (q (q (w 0xba163c2c70592 0x4cc24940a18142 0x1b2432d878d078a 0x114099c9c10ed6) (w 0x225c14383510f6e 0xbc00882c70142 0xd9c07b801a805f 0xbc050c12911ce)) (q (w 0xa1e422802f11c2 0x82a082c1051059 0xa64422420b89fe 0xeb454e42c7805e) (w 0x11dc4b081a91116 0x4a443784c907da 0xb2601781cf04aa 0x1425983e51115))))) (q (q (q (q (w 0x2a7460a42d58a12 0x89c19f84b702a2 0x73c58082c90176 0xb543a9802f0252) (w 0x21146cc819b058e 0x28647080a08177 0x5443f489331741 0x37c0828455096a)) (q (w 0x2840108a111116 0x1dac32d8129039e 0x2ec44b835d12fa 0x221442287d5005e) (w 0x2ee57d81188143 0x211405081e900a5 0x3b40034053805e 0xf34003c2df01ca))) (q (q (w 0x2624368822f115a 0x217425e8393009a 0xb7c1a7802f0262 0x14c050c7d50372) (w 0x196c003878c820b 0x260c3b5822f0d92 0xb7c1a783931382 0x11425e820b112e)) (q (w 0x14c3ea813110ba 0x1e0178105110a 0x4c4486802f0472 0x2bea022c845005e) (w 0xc44458005076a 0x21143178007005e 0xc44454005808a 0x225c1ae81fa80a7)))) (q (q (q (w 0x11400387d5000a 0x1c00888850142 0x54c079801a800b 0x844030400782ae) (w 0x4bc04f84771a9e 0x1d4c5808a871142 0x11340a884f90a16 0x4c4080812906ce)) (q (w 0x2114002802f03b6 0x57c05f4045850e 0x1eec00d80811602 0x4a422681510a16) (w 0xbc0988101038a 0x225a030c3a1000a 0x140178bd50fa6 0x217a022c04500c2))) (q (q (w 0x2212030c3ef04d6 0x4040024045808a 0x2b4c42f4081805e 0x4a40b480810982) (w 0x114002884503b6 0x25243f44081805e 0x5a4079809f84c2 0x140e2812903de)) (q (w 0xbc0f98099005e 0x1dbc13040a18742 0x128c0ec8be10842 0x222c3cb8587012a) (w 0x1d04368819513da 0x22b44a587310c7e 0x8d44c286c10d8a 0xbc00282df0452))))))))) (q (q (q (q (q (q (q (q (w 0x11404080a10742 0x140409b4045910a 0x160178005008a 0x9e1128027047d) (w 0x58a002c5eb0009 0xd44099402f825e 0x2061a7804c808b 0x286128876703e1)) (q (w 0x2fe14e85dd1339 0x1e5c69d81af0271 0x4166a5887a81e7 0x4663db886f000a) (w 0x146400288a710f5 0x22143ea80e90366 0x1443d80251a56 0x2b32012c8450f6e))) (q (q (w 0x9ec011857905c6 0x17d416f830f0c42 0xa7c011cb651166 0x1b2433d865b0eee) (w 0x91c389870b0e22 0x1edc447885d0a32 0x21ec1f98025112e 0xa12099c86f000a)) (q (w 0xe2c26e84a503ea 0x29040bd85a71a76 0x3a41ae89e7124e 0x18e444b85f50faa) (w 0x1edc6a582d705be 0x4de002887b10de 0x252c28289c91421 0x58e09e86730ce2)))) (q (q (q (w 0x5a621584910a9d 0x155436481431599 0xb444458713072e 0x153c2888019048e) (w 0x18e4447885d081e 0x352c2fa8b8905be 0x3ac002887b10de 0x2f200cc7b701c6)) (q (w 0x58c00c849b191e 0x352c16b83f31a76 0x1443d886f0f6e 0x2f631c850102d2) (w 0x153c00c81a502c5 0x4dc28080bd094a 0xfcc3db8d4b05ae 0x225c437800510f6))) (q (q (w 0x4cc44288ef0c72 0x21ec1f98025108a 0x2e3200cc86f000a 0x62012cc1f113e) (w 0x1443d87b70236 0x35b401d86708033 0x2f6002887b01d2 0x32445e588bb0581)) (q (w 0x10d422f844f037a 0x1edc08d888f10ba 0x24d2099c00510f6 0x2f2c45d835b0346) (w 0x17d408d8c910276 0x269c1cb83990a32 0x128c0be8b7e826f 0x78c09b81bd0f2e))))) (q (q (q (q (w 0xb5c447885d0266 0x14642fa80311116 0x225c4d383970732 0x1edc002887b1a56) (w 0x1b1c3888d8e8287 0x9ec3518acd0c92 0x38c01d875f0d66 0x14642fa82df01d6)) (q (w 0xee4d383970732 0x65c52a828b1679 0x6f43cb80970946 0xec09981370286) (w 0x269c28c8399072e 0x21ec447885d0bea 0xb5c0f987b7000a 0x225c0e480311116))) (q (q (w 0xe2c4d340979a56 0x2f404b87d481d7 0x25e42280190f6e 0xc404b81e11115) (w 0x21ec3db811b0032 0x12841ed4097800a 0x25c44288ef0c72 0x21ea00cc019108a)) (q (w 0x12bc69d4097876e 0xffc25740bd80be 0x6404b88848267 0x21ba04bc0050f6e) (w 0xdfc00c4105820a 0x21bc002887b0f6e 0x323c4d787528287 0x13fc0a181690106)))) (q (q (q (w 0x20e44b80970c5a 0x21ec04bc11b08e5 0x6404187b7000a 0x38c13d815c82c7) (w 0x290414a894b1166 0xe4c26786950d82 0xd4416f811b1862 0x357417840e38bea)) (q (w 0x19cc338894b1156 0x1474071415d827a 0x20c002887b111e 0x58c0dd814302d6) (w 0x18120a1c0190f6e 0x58e2fa89c109da 0x21ea08cc1190285 0x1edc0a1c0050b46))) (q (q (w 0x20e08c80190106 0x46627f862d17dd 0x1e120b4c1e70031 0x21ec28c88850942) (w 0x1404181690a22 0x466675811882fb 0x21ec3db83b70031 0x2bfc2a74195800a)) (q (w 0x65444284a10c5a 0x5a404188970a1a 0x20c0be81428107 0x2c4a00cc0190f6e) (w 0x22ac3968d7d0e12 0x19c433d81a307f2 0x30da041c13f1152 0xb7c2c04143991e)))))) (q (q (q (q (q (w 0x5a6002887b10de 0x73c4738c8b02b1 0x65604c88e102fb 0x65e42282990031) (w 0x21bc002865710f5 0x7ec002887b0a32 0x32320cdc897032e 0x22ac12341a3875e)) (q (w 0x14644be81a58ebe 0x1b720f3c00510f6 0x187457486fd0b56 0x1bcc3bb86051146) (w 0x1c2c38787111166 0x223c42e83f3048e 0x1443d851910de 0x68c3cb84870bea))) (q (q (w 0x21bc26e84df09ca 0x79c3ea8101029e 0x181a0d1c019039e 0x21ec28c81a3034a) (w 0x2a20d1c5f5000a 0x28a425c818b06ee 0x137447b40a982be 0x24c3cb84870152)) (q (w 0x21bc08081a30036 0x1443d8519039e 0x640f387d50bea 0x62e04c817c82bf) (w 0x211400c88e102be 0xeb452c415f8336 0x1814222837a8337 0x68e3af86b30e42)))) (q (q (q (w 0x1b044a58d2900a5 0x217a029c1691432 0x5dc0478c8d1726 0x57a047c1cf02fa) (w 0xafc096405380a6 0x225a0afc3bd0782 0x5a600c88450532 0x53c00d80930151)) (q (w 0x137427487d50202 0x1e5a054c019039e 0x14ec24382f10016 0x1dac3b4865b0e52) (w 0xb7c28c85f50c0e 0x73c002887b10de 0x6447081690152 0x2e42280530222))) (q (q (w 0x2384005818b0031 0x7fa005c8450032 0x28fc390414f9326 0x5a6437800510f6) (w 0xb6c45789930259 0xfcc11480be825b 0x125465940bf85be 0xb6c09680c50176)) (q (w 0x28fc1e982888177 0x17c0a684b707e6 0x5a44a987970176 0x21bc00c81cf0a32) (w 0x34ac3ea853310f6 0x4446cc8005112e 0x225c02988450016 0x2f0a029c00b03f6))))) (q (q (q (q (w 0x121c03a83f3147e 0x2ee0cd80c480eb 0x2fc5c483970345 0x17d428c82df147e) (w 0x1443d886f025b 0x2c0fd80530016 0x954096889680a7 0x1443d81cf10de)) (q (w 0x14c00588450032 0x211404780188017 0x1f52005c00b00a6 0x1b8c437405397aa) (w 0x22bc1c580be825b 0x1e5a0a6c00510f6 0xcfc6cc814d00ea 0x238443785190016))) (q (q (w 0x64422800510f6 0x5a628c8074829b 0x29403d805d00ad 0x26c0b487970176) (w 0x21743518649003a 0x4040e78533111e 0x347202ec87b10de 0x2e205dc29f0d86)) (q (w 0x58402e40b9818a 0x4045148193031a 0x3140d0405d839e 0x2ddc05280b702fe) (w 0x78c0b4879705b6 0x47408f80bb00ba 0xd6c3ea812d0222 0x53444b835d0692)))) (q (q (q (w 0x211400c88e1039e 0x21ec437800b067e 0x664054405d800a 0x226424c843709ba) (w 0x1ca41ae87d50202 0xee41c588a30eee 0x211416b8019039e 0x146402e800b067e)) (q (w 0x21ec4378197112e 0x5a43cb40a9800a 0x4040e78a2900c2 0x294001406190de) (w 0x5a43cb82db16ee 0x4b4088806103c6 0x95444b835d0faa 0xcfc4228019039e))) (q (q (w 0x1443d886f0016 0x1af2001c0a900ba 0xd6444788690e8a 0x23c47080311116) (w 0x1f541a3884510f6 0x225c001801917aa 0xa02ec00b000a 0x1864228019032a)) (q (w 0x23e35e89a11431 0x4440a88a371979 0xc4080888b011e 0xc422801903b6) (w 0xd6c030835d0faa 0xe005805d0692 0x2e0dc89090101 0x120c07685fb16b1))))))) (q (q (q (q (q (q (w 0x2c02d8b7d05ea 0x14640dc834f0102 0x344c08f811d0726 0x7044e281aa8017) (w 0xbb468d841080bb 0xfcc62d86b30dda 0x10bc00f81f90726 0x11fc25c83d307d6)) (q (w 0x8ec52a82a90146 0x7fc0678093029e 0x4c402e879705b2 0x47408883930a32) (w 0x4042868d13023e 0x2c3ea81c5112e 0x14cc42e888f10de 0x64001800510f6))) (q (q (w 0x6ac62d872080bb 0x226400d84af0f2e 0x146402e833f1452 0x225c080850d0726) (w 0x21bc00587d5038a 0x1443d885d111e 0x21bc66480190006 0x176002800310f6)) (q (w 0x23443248ad10c45 0x814072804b0bfa 0x138c5be86d1040e 0x2046cd805b1416) (w 0xe4c16f81b9069e 0xc444580530097 0x223c42e889700ba 0x21ec28c80030032)))) (q (q (q (w 0xd443f64053800a 0x4c416f839300a6 0x21ec28c80030032 0x3dc0f24003800a) (w 0x335202dc0b300a7 0x14340ff405d810e 0x13a42ef88f280c3 0x14c0ac40878372)) (q (w 0x14c0a940a9975a 0xab40f48c8d085a 0x6442288e1110a 0x16c3dd40b38006) (w 0x74416c809318c2 0x2dc5e6854a80b7 0x24c630805b033e 0x6d43cb84a505b2))) (q (q (w 0x744692889715b2 0x221405983a1111e 0x152a02dc0190006 0xe46478ca90e8e) (w 0x2b9c28081dd022a 0xe1400d40398202 0x221401c8c8d12b2 0x16c3ea80190006)) (q (w 0x34bc64782e68037 0xc44281e90c72 0x74400c40398032 0x242a02dc003110a) (w 0x54c06f80531192 0x8d41a7805b02ae 0x6c3ea8039108a 0xc44281910032))))) (q (q (q (q (w 0x22cc0b8401b8032 0x10f436088971296 0xe4422805b0672 0xc442888f0faa) (w 0x6c088819105be 0xe00c8003110a 0x211426e89990881 0x662508b2d0a96)) (q (w 0x57c07d83790189 0xc94054401b8642 0x2bc42040398126 0xe43c340538f66) (w 0x1ee405788468073 0x1ec4057883e80b7 0x1ee402c888c8127 0x2ce20483dc8153))) (q (q (w 0x21f2067c0350f59 0x352c43840e5808e 0x714091800681db 0x149429f40078202) (w 0x244042809a81ef 0x1eac05788388123 0x2194115883a815f 0x36c001800510ee)) (q (w 0x14740dd80e28203 0x38e08d85a308e6 0xc00281091075 0x135c2728492822b) (w 0x146c2244123837e 0x3940918114825b 0xc002884d10ee 0xe9c55d8af68247)))) (q (q (q (w 0x88c26e86d30ee2 0x21cc3198393008a 0x3941a885f50246 0x11600281150006) (w 0x20ec38f8b5f0201 0x4060228003000a 0xc07287d30089 0x21d208ac101000a)) (q (w 0xc18e8db90042 0xe840728351000a 0x21cc09880450202 0x1160028003022a) (w 0xc32080c11b02b9 0x14641908255035a 0xc3c887990f0e 0xb7400f4115808a))) (q (q (w 0x275438982210cb6 0x6a091c519105e 0x162c41e801b83a6 0x1cc08a82d90246) (w 0xc200810100be 0x22a2080c04507e6 0x1f3403981bd0a32 0xc8412041158efa)) (q (w 0x1cc0de80828247 0x20f442087870a32 0x36c08a8123008a 0xfcc08d80e90006) (w 0x6c3eb4083808a 0x2e7441f401b8246 0xe2c15885bd0afa 0x231c05a82210e82)))))) (q (q (q (q (q (w 0x18428689d50e1e 0x211c3e18519105e 0xfcc001801b107a 0x20c16c80450236) (w 0x40400dc0e901be 0x189c31a884680c3 0x11408d88b08107 0xeec0d6801b0716)) (q (w 0xcfc16b83210786 0x186001808300c2 0x1c4c46381b304b5 0x2754262830d045a) (w 0xfcc16f811b0036 0x18441e88410a32 0x6e0018083008a 0x22ac0ce89230ffd))) (q (q (w 0xcfc3e340618a32 0xb7c6b682f10f86 0x3a44a387c28203 0x19c4359810101be) (w 0x211c4908c0f00c2 0x6c03c8839107a 0x6e0018083008a 0x12845f48cdb001d)) (q (w 0x13fc5ce8d5f15fe 0x6c06581018ace 0x35da00dc0030106 0x4565208c910716) (w 0xf0c1dd80eb176d 0x2c52075c33f06ba 0x1804030803b0ebe 0x48c3e6414d8236)))) (q (q (q (w 0x3ac08a80e9029a 0xc8416b80db008a 0x1ddc01140eb8006 0x1c4433886b30d92) (w 0x20bc03087130e16 0xfcc011cb890236 0x3ac41e88410a32 0x3ae06d80450bea)) (q (w 0x15400f8a550465 0x17c0fc84a305b2 0x6f409e82f30f0e 0x4dc33886b3035a) (w 0x303c16f803b00c2 0x20d40188921107e 0x1e441c81df107a 0xc200804501d6))) (q (q (w 0x125455840558036 0x17d428c802281d7 0x210441a83f30047 0x198208ac83d008a) (w 0x6f413d813d081a 0xfe43af86710d66 0x2e240308397026e 0x46c4d3803b0046)) (q (w 0x20e4018883f05be 0x20d442085f5022a 0xc02a8635107a 0xa011c01b008a) (w 0xefc2a6403b8212 0x5ec0d684dd00ab 0x4562fa835d1a6e 0x1f0c685850100a9))))) (q (q (q (q (w 0x154074811480ab 0x18cc01d85f3181e 0x1004022801b0046 0x1f1c174401b8006) (w 0x4c4178813b067e 0x3a44a387cc8047 0x38a011c02301be 0x2204011858b11ba)) (q (w 0x19e43888779189a 0x1b0436386c91296 0xb7c00d80031862 0x7a011c0450236) (w 0x9741618231043e 0x33bc0f680910136 0x90a00fc031054a 0xee1a88c310bea))) (q (q (w 0x233202ac01b008a 0x37c4968bef035a 0x185455c8d41067e 0x32c02284ff173a) (w 0x11408d80230006 0x2fa4166402380aa 0x15628081cb028e 0x25c074cbfd0b15)) (q (w 0xc02280230c4e 0x220407140978036 0x3a404b81bf0362 0x8c31986270036) (w 0x352c00dc003008a 0xc441f4023808a 0x1e441c811b03c2 0x6c02280030046)))) (q (q (q (w 0xe8c53d800e812f 0x112071cca51716 0x219a074c097076e 0x162c31385671242) (w 0x8c074803b022b 0x6c04b83a1063a 0x6e00180450262 0x174a011c0e310fd)) (q (w 0xb4c2da80a51186 0x1fc04d403b84ba 0x152022c4a30116 0xfb4022407f8c66) (w 0x1b7c0d68038808b 0x1e9400387c3114a 0x243400186350106 0x1400d80cf0a32))) (q (q (w 0x100448685f30073 0x26aa045c01b0006 0x25e16f82f11af2 0x1ea432485a70ab9) (w 0x155404b833f188e 0x36c2868b9d0f62 0x10041ee879b0f66 0x25a052c01b0006)) (q (w 0x1cbc05287b906a2 0x316c08e811f0d66 0xe4c68988550016 0xf743d9851905be) (w 0x22c001840101b6 0x296002801b019e 0x224c003800b0fad 0x33c06d87b91ab2)))))))) (q (q (q (q (q (q (w 0xc31380050036 0x47c35980968017 0xe4c6898c5b023a 0xfcc28c808706a2) (w 0x2c002801b019e 0x298a005c08b014a 0x251413e83970732 0x258403a89251b4e)) (q (w 0x146400183f300a6 0x21e002801b019e 0x15bc6d283e90435 0x20c02d85b10ae2) (w 0x22e00185850036 0x11141cb82690831 0x9b410680bf0176 0x1acc390808b0bea))) (q (q (w 0x21c0498a3f0ebe 0x33c001851901b6 0x21e00580050036 0x33c0438cc90015) (w 0x1352005c0050036 0x21e57b83510bea 0x2bc3d280390165 0xe600180790036)) (q (w 0x1400d8519019d 0x1eac01887b08117 0x10ec05488708127 0x7c3cd40a58126) (w 0x189c3d987ab0096 0xc20080db0876 0x1c3eb401f8036 0x1ee46ac88930096)))) (q (q (q (w 0x29401c80db003e 0xe2003c0030036 0x2c0458007010e 0x189c18e85f2800f) (w 0x6c3d587b90b22 0x8200fc00300f2 0x16c2288925169e 0x6c00180790106)) (q (w 0x185428687ce8073 0x20404b833f153a 0x1b04456894b0da2 0x344c4c283f9023a) (w 0x6c06782df148e 0x189c0038229000a 0xe431382970006 0x2c003801f0006))) (q (q (w 0x1f5c268879880b7 0x344c02582b90222 0x21c444980a9128a 0x33c06d803900b6) (w 0x1c00f808b000a 0x1e9200fc00b0036 0x291201cc01b0fa6 0x5bc531808f00d2)) (q (w 0x249413b823d0692 0xec405d80210402 0x14c2288229128a 0x1400d80cf01b6) (w 0x1f4c00180790072 0x1e003800b003e 0x2b642c58d9105f5 0x38c03f81ad0f36))))) (q (q (q (q (w 0x118408487b30f4a 0x1400d80170c66 0x2aac17d400b8006 0x7440eb87a4803f) (w 0xc319801b01c6 0xc746dc87b08043 0x38a01cc01b0006 0xf401c804b83a2)) (q (w 0x6c06780210742 0x860018633000a 0x2a01cc6330095 0x6c00380170042) (w 0x37c0fb400b800a 0x13fc67b8ab9125a 0x8600186330036 0x17d42de82231541))) (q (q (w 0x842c5828106a2 0xc425083931222 0x118420087ab0f4a 0x1e400d80170c66) (w 0x2b2a010c0050006 0x1e400d87ab063a 0xc01080390006 0x1400d8007002e)) (q (w 0x2cd407140038016 0x6cc03640058c6a 0x314137400781b6 0x2e07d836906f2) (w 0x6e03981bd0281 0x8629484ff0305 0x1a8201cc49b04fd 0x359456f8a070e3a)))) (q (q (q (w 0x11d202dc1b9007b 0x14bc67c40698a12 0x206585809a80db 0x20e5e783890745) (w 0x74c16d82f70101 0x21e29782368103 0x1362040c4a30101 0x122c148408b89ca)) (q (w 0x23e0e585010542 0x14bc09783f10135 0x13dc03483e102f2 0x25e57f84b5096e) (w 0x3a052c57b1855 0x26a054c899048a 0x10bc5b8407b80f6 0x2ee480839e8167))) (q (q (w 0x41c10a88fd059d 0x19c09040bf8006 0x17541598a4304c6 0x33f4180864b007e) (w 0xc1c98229067e 0x179434086d080cf 0xa3c0338989009a 0x217c068816500ae)) (q (w 0x1fa409783ed049a 0x8a444784bd0372 0x36cc10b884510de 0x16c42f587d5024a) (w 0x16403581070262 0x1a405f8bd508ca 0x221400184390656 0x2c400185eb08de)))))) (q (q (q (w 0xc22b40678006 0x3a6313832e81a3 0x164664800310de 0xc07440fb817e) (w 0x3ee07d803481d3 0x41c07d8ab907c5 0x32ec42240fb8006 0x1ac058806701f6)) (q (w 0x1f0416740678006 0xb5c12881f100a2 0xc1828215085e 0xf7c21885728163) (w 0x11e207dc003042a 0xc161823100fa 0x486001837080fb 0x19c091c5eb0f6d))) (q (q (w 0xc10a80b2825f 0x30444240b38632 0x4de00182e08183 0x4dc06f86e1088d) (w 0x4d20a3c003037e 0xcfc1d4804d1322 0x1ac42f887d5028e 0x155c114839304a6)) (w 0x1dc42e888f00ce 0xc640978845037e 0xc059803110de 0x1362f583190182))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,53),(2,1121520015226175512),(3,129661205300301903387893780),(4,123155570753623),(5,1153060605781278865),(6,574460400068223072287630721064),(7,14631420108),(8,15101255881),(9,8560118007649551155240),(10,127558718431396),(11,123159664394264),(12,2765598695638180157716354157948382842099834897),(13,10330613570575056142353),(15,1139547610023641161),(16,16980386007),(17,1153046859670650976),(18,3579091728798478155793),(19,14094924923711571435528),(22,8412152194057900466201),(23,118211392716932),(24,1876169),(25,1117016417613045964),(26,14362550358),(27,12101501001654058819601),(28,15101280465),(29,77379812776005901575495825),(30,1002837821204430742962548506653),(31,128106527760532),(32,7416329789343385321605),(34,1044945624267628615),(35,139104932773974),(36,122112945239820544485171238),(37,17181712537),(38,125908511359100),(41,136896378830872),(42,17181712541),(43,12483674284),(44,15369576601),(45,1002837821204430742962548776989),(46,1116976830026489993),(48,1860039978256637974),(49,17614238568164833406926900441416704025),(50,14647043593583743614985),(51,15369183356),(52,16980353230),(53,12953264180),(54,7933032301282316173457),(58,3579091736498280931345),(60,16711688264),(61,689131017068421252),(62,1031420531667165224),(63,16711950493),(64,905329638510837905),(65,140752589496480),(66,110510113611816),(67,14967038156),(68,79723788017704),(69,123315045764145496264917058),(70,84121834528808),(71,123708548292756),(72,110510717607976),(73,83569595187224),(75,139102650966164),(76,110511187370024),(77,9798992004),(79,74961961073741640665989252),(80,8560118009301369651240),(82,1720442132630085671),(84,7600905323069748445329),(86,7382507558),(87,1121506263210393624),(88,1135033013131771944),(92,67102504206531478458384516),(93,4503209976729314623042752552771726),(94,74961444497329386017726473),(95,15369183272),(97,5192920850440737541894245085151271),(98,12953575596),(99,564563529583925776382690467982),(100,106115557081140),(101,138555177050236),(102,8043717261627418091656),(103,14362001432),(104,136904566841384),(105,76473118375285377283366964),(106,689133216293068933),(107,2535563672762512274618839613325341),(108,292756517915074568),(109,67),(113,17181712544),(114,136903559970902),(116,139104932659353),(117,1071978770998018193),(118,9298059801250647842841),(119,210015110045743),(121,693321382779975224727099850772),(122,136904230830166),(123,58488547095799759462919605856837566492),(124,118208037281844),(125,15369576488),(126,10000425012),(127,707149264204210309),(128,140754468937953),(129,123708011642932),(130,1117010368754163737),(131,10268876852),(132,16711688232),(133,9335097457920108044423),(134,10000310324),(135,58488181990143066183762951647118114820),(138,1121497470607294536),(140,139104865755337),(144,2072733),(145,14429650968),(146,1117010915356762244),(147,63477898210884890311381085283921903660),(149,19647332181201487462137878),(150,549492486155345952),(153,9150566931600166232104),(154,6003840850637946191236890502553621),(155,12617973908),(161,9150598484838996770973),(162,139100905914420),(164,963854438668697652),(165,8707908152267560583343),(173,1139547060536090664),(177,7707625166437532506185357479870492),(182,114852565098897933273899035),(185,11806335077677747380245),(186,101166747983924),(195,4612122918173140287517),(196,6936818032816577216652),(199,66498594793639009963974801),(211,1153060607593136180),(213,12986944728737325260817),(219,136354543099968),(239,7181238336),(241,14832746653),(248,8560118009300698333224),(249,15638011944),(260,10773132750418941878293),(263,95118829191208),(265,90718635196456),(266,125905154768936),(268,127558717841460),(270,1026915284114505769),(280,96218475716648),(290,7564011834922329342097),(292,1153027619828146228),(293,495228912380657396922425835560),(295,136354408931537),(296,8560118009300832780328),(297,1116998273120534569),(299,8560118009300832550952),(300,869295894159401012),(303,1008889889078911009),(305,292760366809874440),(306,77378373754336014173110312),(310,563010433071112265),(314,136901614051380),(316,7416419867933874323508),(320,77380550686333686760734924),(326,1026875694917255192),(329,103366442385460),(337,14765154356),(339,37783433305404295186980889),(343,3579082729298287919126),(353,11879702568),(354,10537312390),(357,842263300809064500),(359,101166076821556),(363,12953460776),(372,1008892088639037473),(375,1116978479695929377),(378,1445708812538994720),(380,103916265185332),(381,1139536065151549513),(382,106115557187636),(383,1139516820946296884),(384,103365100077108),(385,846777896022474804),(386,106115287646248),(387,13134644785966536564809),(388,125357748551812),(389,15238406759255642546214),(395,4058720595963329880089),(396,16913195132),(399,9335079406134445023319),(403,8052730660229118212312928069328921),(404,139100905775156),(405,14765203508),(407,1153058407227531316),(412,170428664791062),(413,1013422629590343732),(414,7674683292164526555269),(426,13154590772),(432,14020088513049668362285),(433,139104932667576),(434,101166680801332),(438,140752589611168),(439,614084757784973622117358895129),(441,106115556941876),(442,139101174472756),(448,68916889186249585466777652),(466,563000535318659101),(469,8188108847),(473,20771439044077621903010668894841487389),(475,53332152950809),(483,2150175606465101724096830399414301),(484,56826646987982165043965189308180258820),(487,269902968788186869195566759985),(492,1459208065542299657),(499,125357748543540),(501,1026932878649892996),(503,828746454008995975),(506,139101375537204),(510,995399429886844960),(511,1116972981668618280),(512,16712015912),(514,136904835899432),(515,117661167575174),(525,8265069197056572915764),(526,999917328266313860),(529,10268893316),(530,13489971252),(532,15053020595190753755202),(535,15638241320),(540,125904350126132),(545,1585320401457225760),(547,2693409302139673714708),(549,136901613223976),(553,77380550686333686760472748),(556,14765236276),(557,1135037413527888044),(558,563003285574262809),(562,13758570548),(563,2251609936497299083896645445173292),(565,999917328803684502),(566,4612122918174616723485),(568,1480779323962796200058800211902473),(571,13423403151),(573,932349587209011350),(578,112713431982120),(580,68916188137897948341239860),(583,7637857366808617689224),(595,29319919527907518755242016),(597,549493036447744019),(598,138546787024920),(607,983009018693486852242998968324),(609,436892599463690272),(611,12617996332616565047303),(617,126035128804232467466305562),(621,19647332149671341664116744),(634,562985691508899862),(642,1860034479557951510),(651,136900204765236),(664,8052809885368284702762095335383058),(670,136354073288905),(674,123709756219444),(675,136902151184436),(685,103365100068916),(688,6789122479187865673780),(689,1135030266030686356),(691,139104932864184),(693,563001636306796566),(709,138555176222816),(716,86321931657268),(717,2535563670948496279326200072478766),(720,140754468184116),(721,563001636306821145),(727,1639378441399271468),(756,4612122918174616682528),(760,139100570230836),(767,67077591777318),(784,25636356155),(786,29319919527919614054105110),(795,67077591801897),(799,3481897),(801,2924897),(802,3449113),(803,1751958533056086060),(804,1823994134176776196),(806,1842008532686258180),(814,227055459901478),(817,633901471001066607665733009607),(818,4612122915424361062417),(822,7674624745370176069774),(823,51681207738406),(828,3514649),(829,3547417),(831,3350811),(845,14352044320389790793794),(846,14794766178158820032578),(847,1783483730447679532),(848,14942340130748496445506),(849,1819512527466643500),(850,1842030525603495980),(854,391853304453603350),(856,2287567419519688425480),(868,3547447),(869,47833453740057),(870,12987070831176628543513),(877,3547457),(893,1026930676471988276),(894,14610298737421724516418),(904,3514711),(908,307041169708493860410606764060),(914,4612122919274463871008),(916,3514721),(920,3416421),(927,3449191),(928,3481959),(936,103366442246196),(941,81922609283096),(946,1116978477883990077),(950,2398355975300804952081),(959,10330568530181004402708),(974,4612235510912603635741),(994,547235391754325861582085693575),(1004,9150490364358582894632),(1005,1153060608667033652),(1006,14942159953224739758086),(1013,900803498021822473),(1015,8191223667918795579534),(1041,29319845686892426971840520),(1043,6003756666483628574841076931772422),(1044,229252201406490),(1045,3468379716619109343251),(1063,1787965337627713540),(1067,210013231210558),(1073,1270064574820999191),(1077,262472608284849956898157551620),(1089,188022595969097),(1100,986391683225854100),(1105,210015110283326),(1110,3383607),(1113,3416445),(1115,1589839396126687324),(1116,37783433354953239219109920),(1117,37783433323428041827393568),(1120,10330361346456203501573),(1128,3383679),(1148,4501501003276764282912),(1150,101715093651496),(1151,905324690909896839),(1160,15101173961),(1164,1720443783642538049),(1165,84672462872628),(1166,269902968419197943425664540733),(1167,2629943),(1168,140754200109240),(1176,136349710721076),(1178,262470492037476332793191841836),(1184,29319919473868721810046984),(1185,13134536684179162431493),(1193,12986944728737324965905),(1195,7896071240446439505981),(1199,3383655),(1201,196819964174377),(1205,10537312308),(1206,3579078225696647258134),(1208,68725986828317),(1215,112713432014996),(1216,125909182554260),(1218,170428664791078),(1219,1855518784765788192),(1240,175926222913568),(1242,4501442454832206561312),(1243,12987070831177568067609),(1248,208915598639164),(1255,37783433305411993916112928),(1257,37783433354935644885319712),(1259,3514697),(1260,197366498344998),(1265,262472003526792244406432153644),(1266,136902620020800),(1268,238048428572710),(1270,1441205211434917905),(1279,12101519029247312207942),(1283,14942340134597927993410),(1284,864776896871931929),(1285,423374103127572512),(1286,196820836663334),(1289,11806479192865823260701),(1291,8215069157966257656968425051930630),(1293,1212509),(1296,15100780596),(1297,563000535318757408),(1300,990895282853224595),(1301,62870636653085369849487502),(1307,86321730322579),(1311,1860038328989589545),(1314,1787976885251268612),(1318,1860047125082587158),(1321,10330847735215691055112),(1322,936844940499099784),(1335,19949194611138482535448580),(1347,10268778629),(1362,12101501001654058950673),(1363,7674714826158011121799),(1364,1135012671898640540),(1365,139104932896993),(1367,1612344197774909478),(1369,24181209923189713613799432),(1371,14610298741271156064322),(1372,16980385940),(1376,210015110414398),(1377,9298059818841827450941),(1383,139102919516317),(1387,689119468974743604),(1393,170428463259667),(1396,32039854985043497655459884),(1400,887310291930628229),(1402,196819158614057),(1403,210015110283329),(1404,1333105624627839001),(1407,16980222153),(1408,136354408882380),(1411,210027525054511),(1416,4501500985682296021017),(1426,136353871487108),(1427,210014908588079),(1435,170427591024662),(1436,968384431072116881),(1437,9187491968584946090036),(1442,7674638256168252850309),(1443,195720318328900),(1444,8032705744873831626048321559461917),(1448,3925101313739088702876491449669232917922283552),(1451,1441220604597854240),(1454,136904768495800),(1462,1720442134375030846),(1467,932341890627543180),(1468,1860157077788606486),(1470,4501428928088392564768),(1472,936844940499099788),(1473,36875705778900111823470621),(1474,19647332181198188725927944),(1479,905324690909896837),(1480,114859759342613973703311405),(1481,828750302635278483),(1496,828750302635262087),(1498,309514329740872988338164072470),(1502,53881908879382),(1509,4612122917624860639254),(1510,136354543149262),(1519,1612344197774909481),(1529,11806208975238779346969),(1531,1711436584052072477),(1538,1013423726082072711),(1539,3468379719917845553172),(1544,59243416400319521383055493),(1551,10330613570575056158737),(1552,13134536697924534214661),(1558,8818588620008420090052),(1578,12987070831176427577376),(1579,3726665689087957319702),(1580,4612235510914549817373),(1581,1860038328989589566),(1588,195719848296484),(1591,88520953921552),(1604,262472003526792244405962391596),(1607,136354543165644),(1609,1116984526607818884),(1613,139104932921528),(1615,20771398479259925756917312190813782062),(1624,139104932864188),(1629,1139547607807819828),(1636,436896997510225961),(1647,1044949476249747465),(1661,10330613578272711319569),(1662,14905446628856040898589),(1675,10330505479785952755729),(1682,16980385945),(1685,16980123805),(1693,1117002668414541833),(1700,47833453764633),(1701,47833655091225),(1703,981899631423717575),(1714,12986944719391476154397),(1715,1441187618040913952),(1722,6789122479188066500624),(1728,5838675975),(1729,2535563672459985595237813312790574),(1731,2150098845719558013830939430526982),(1736,16980418785),(1740,17249050688),(1744,8781663611061588770958),(1756,136904567431352),(1758,14698127508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676202 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xe842d88d990fb5 0x13618c804d0006 0x1edc1db8d911109 0x225c026887b00ce) (w 0x352c0ad40b3908a 0xc4437887b0166 0x13403387b7112e 0x3061db858a8167)) (q (w 0x39406080b1108d 0x2cc03387b9009a 0x39401880ec8163 0x19c3dc804d0166) (w 0x112c64d40b18162 0x1e92060c003080a 0x17cc00b85471992 0x24c31385851556))) (q (q (w 0x24e00180c10aae 0x2ae42b382f91961 0x24c07240ed8006 0x13405880b300ce) (w 0x2c406080b280cf 0x3061db88668127 0x17cc2a38cbb1a96 0x3b401886270b0a)) (q (w 0x39403380930006 0x13605880b3009a 0x2840f881eb0495 0x18e41b6821904a2) (w 0x3ec10a842f05ae 0x19e0018305017e 0x40a049c0bf0f6d 0x1ac3db40b18006)))) (q (q (q (w 0x70402e87968167 0x604511815101ba 0x41c180833f030a 0x1760018ad70656) (w 0x11aa05fc357030d 0xfc2b685d1049e 0x2fc3ea81e300ba 0x49411485ff0b7a)) (q (w 0xe4c02c81070bea 0x2b5c21c83550656 0x24c01a8003009a 0x13430085330c76) (w 0x2ec3cb403f908a 0xd5c51181ad036a 0x13243ea8d4f08ee 0xcc0928a210a8a))) (q (q (w 0x119421c84dd110a 0xc02680590656 0xce422803f006a 0x211402c8cc910dd) (w 0x1760fc8300807f 0x1e5a05dc1dd0285 0x368451180b7036a 0x30142a5840709ba)) (q (w 0x1f541ab81d1191e 0x17d431b85bd0176 0x15140078491097a 0x260402c804d0006) (w 0xc01f8009020e 0x1edc0498033108a 0xc1b980a88067 0xc0598032807f))))) (q (q (q (q (w 0x166456830a8067 0x3042049c16d09a5 0x1f404d83e90112 0xb2c0e3803b00ae) (w 0x10bc10a896b01f2 0x3f4167403b8006 0xc182825880af 0x2e4407786a280fb)) (q (w 0x22cc46886a116ae 0x1bbc37684e50db6 0xdc41185150dee 0x6c53780291282) (w 0xec3cb8d3b090e 0xe4c44780db022e 0x21bc2fa81bf025a 0x1f540188033009a))) (q (q (w 0xec69d401b8006 0x6fc018801b027e 0x2d4200dc7d50066 0x3bc42b8b571722) (w 0x22cc46886d90e5a 0x19cc33886790cf6 0xe4c44780db0036 0x21bc2fa81bf025a)) (q (w 0x6e0188033009a 0x215c1d38c550b35 0x234436c872d01de 0x4b433886790cf6) (w 0x1e7400d403b8bea 0x18041d083930c76 0x6e442804d0bea 0x2c9458087ef0139)))) (q (q (q (w 0x99c1ce800d0556 0x284128821903e2 0x6c422830505ae 0x5401880330262) (w 0x360018215085e 0x15c42d380d70c15 0x22cc29980db009a 0xe9c5be85bf0da6)) (q (w 0x223c2fa83931622 0x4c41778215085e 0x19c42283570066 0x3451087d5009a) (w 0x132006c00310f6 0x2214019800d08ba 0x6e0018056802b 0x8640f88c9304a1))) (q (q (w 0xc1400d842f05ae 0x15e4228003042a 0x226405e4015802a 0x19c41d3813f067e) (w 0xe4c28281cb0da2 0x19e001896b0236 0x1d94044c505130d 0x4ca033c11b00ce)) (q (w 0xc4b5855b1132 0x27419f8162813b 0x6c42b5851f0a3a 0x36c03381ad05de) (w 0x1d7c299888f0262 0x14143388d170f2e 0x13408d886f07e6 0xe4c0198031001a)))))) (q (q (q (q (q (w 0x15c0018015042a 0x560018826801b 0x1ca40248c55140d 0x1a3c34b88ad0cba) (w 0xec3588141026a 0x1dc06d822904c6 0xee0018393037e 0x21bc447804d0aae)) (q (w 0x340188a21110a 0x1b2024c0030066 0x91401f87c5031e 0x105c3cb847f05b6) (w 0xa44eb809b154a 0x4d45378697003a 0x2884442807701b6 0x25ac44c80f90452))) (q (q (w 0x4443ea83730392 0x111a014c003022e 0x31202bc00300ba 0x2dc24a806d0cda) (w 0x15c0de8797007e 0xdcc4b581110052 0x1f5451088850392 0x17457c40298006)) (q (w 0x15e00186770c7e 0x19b45a28b250171 0xfc58080b7092a 0x307c3cb82db048a) (w 0x25ac0e4802900ae 0x1f541b98a21110a 0x155c02488450006 0xcc3ea886f001a)))) (q (q (q (w 0x2adc4db40298062 0x213c34b872918aa 0x36c0a088c1026a 0xc11481b300ee) (w 0x121c35782bc8093 0x8fc2a1803d04e2 0x18fc396802715f2 0x19dc33d895f11a2)) (q (w 0x6cc03b80db0ce2 0x12409f40278452 0x13a40d98077004e 0x223c026855712e2) (w 0xc443780330052 0x274a013c87b001a 0x11a427584cd079e 0x18dc5118a0b170a))) (q (q (w 0x36c1ab81b10726 0x6dc01ec5f50452 0x155c4378077111e 0xc40068033009a) (w 0x21ec01388850052 0xb6c24a80cc804f 0x146442280250f2e 0x9a014c11b08ba)) (q (w 0x21bc00680331a96 0x14404d400d8062 0xb5c0f882510432 0xc10a801b085e) (w 0x342f580ce8037 0x3e401781e2804f 0x18da017c00308b2 0xce2fa803b0b3e))))) (q (q (q (q (w 0x28201dc5eb0019 0x15c44b58aa90b9a 0x101414985f3059e 0x13430082150896) (w 0x21ca024c003001a 0xf43e580331442 0x155c018886500ee 0x1240018877009a)) (q (w 0x9e013803b0742 0xec41d854716b9 0xc013800d0b0a 0xce1d08048804f) (w 0x1eac13a8c6f1ae9 0x5ac4b580031992 0x1f2201dc0030cca 0xee01d8cc912e2))) (q (q (w 0x36201ec0031441 0x6b40ea877b0fd6 0x5c319832f01c6 0x14600184bd0076) (w 0x352c018803d0181 0x34019803100a2 0x2fca02bc027009a 0x1f245618311123e)) (q (w 0x17608d8d4b0452 0x9c300805100ae 0xc41c9804d0066 0xfcc3564033801a) (w 0x15e4568b7880a3 0x344225801b0f49 0x104a033c003001a 0x1a3c037823d0056)))) (q (q (q (w 0x24c385402b8dda 0x70c21484a91106 0x22c29d853f0906 0xac522864d0d12) (w 0x28fc2df875f0e42 0x17d428c826d00ea 0x47408f822907e6 0xc4057806700a2)) (q (w 0x14c01380db009a 0x1e92015c00d0066 0x6c024404d8a8e 0x6e001800d0896) (w 0x6c024cd4b13c9 0xac019800d0062 0xcbc026402b804e 0x3400b86331b72))) (q (q (w 0x6c6a580030062 0x12f4006803113ca 0x36019802b004e 0x6e00181490f59) (w 0x7645d885610135 0xa4a013c0030b32 0xc167402b8006 0xce00185468063)) (q (w 0xc02026c00305f9 0xc18140518006 0x1b6001896a80cf 0xbe2037c00301f9) (w 0xc08640758006 0x24e00180f080ef 0xca204ec00306e9 0xc49840a98006))))))) (q (q (q (q (q (q (w 0x2ce00180c8815f 0xd9205cc00306a9 0xc0a240bb8006 0x3060018380817f) (w 0x1092064c00307cd 0xc53740cd8006 0xb6001802c81a3 0x116206bc00302e9)) (q (w 0xc24440d98006 0x38e001891a81bb 0x1682078c0030a2d 0xc65d40f98006) (w 0x3f6001827881f7 0x1bea081c003034d 0xc151410d8006 0x47e0018ad6823b))) (q (q (w 0x1d6a092c0030ea1 0xc59d412d8006 0x4ce00183f4825f 0x156a09ac0030959) (w 0xc17f41438006 0x51e001833a828b 0x15120a4c0030be1 0xc083414d8006)) (q (w 0x53e0018274820f 0x16620abc0030491 0xc1b9415b8006 0x34e00180d282bb) (w 0x1aa0afc0030895 0xc47e406b8006 0x596001830482c3 0x83a0b4c0030425)))) (q (q (q (w 0xc197416d8006 0x5c6001841a82df 0x4a0bac00304c9 0xc10440138006) (w 0x5e6001828c82ef 0x1ea001c00308c9 0x1ee0ad815101fe 0x2c202cc22900b1)) (q (w 0x2e4c04d40ff8066 0x56e47f8b8f0846 0x4da058c1650161 0x9c3cb417b82ba) (w 0x19fc4318338804f 0x10a417283451052 0x4bc437417d926a 0x162c44b412f8f56))) (q (q (w 0x17844ec8a0c8303 0x33420e41838bfe 0x2bc406e8308830b 0x3408380b90252) (w 0xbe066802e8173 0x1e5c59c80d50611 0xfb402c86d113da 0x2e458081610992)) (q (w 0xe4c08380030252 0x102001c00d0f6e 0x73421180ab02d2 0x56c0aa8013038a) (w 0x41c04c81f3090a 0x211400180ce8027 0x1bc04381848007 0x1e72020c09715fe))))) (q (q (q (q (w 0x1043ea88970bea 0xf54411402f805e 0xaec503848700e6 0x1a8c04586a9136a) (w 0x130c1d586a50c8e 0xe9c5ab82730bea 0x21bc44781bf1362 0x341c9888b005e)) (q (w 0x5dc4a180928083 0x19414d8141130a 0x1bf40be86690d16 0xd8462a869d0d36) (w 0x2b8c42b8ac116da 0x1cc445986450e52 0x1b5436c88ad11a2 0x6fc02086d10da6))) (q (q (w 0x1e74017886f111e 0x342fa83931116 0xfac00e80d08083 0x45c33d843f0282) (w 0x208c55986f70e32 0x121c01b85150a36 0xf4c0e3879706de 0x2b3c09980c1017a)) (q (w 0x21bc447816b0a1a 0x213a00ec00d112e 0x1a7c50b813f0002 0x2b8c5838cfd08e2) (w 0x26c413986c90cf6 0x61c983a70686 0x1b1c00381770abd 0x16bc5938b070bba)))) (q (q (q (w 0x3594346874919fa 0x4396873900b6 0x6fc1d389b104e6 0x21ac59b40018726) (w 0x39c0b98cfd0a7e 0x1ca4003805b1aca 0x43bc87770d92 0x222c447801d0faa)) (q (w 0x26c4020802f10de 0xe4c0df83a7067e 0x2a400e4001801a 0x12fc5a4401d912e) (w 0x1ca40038d6501ce 0xdc00e87d4806f 0x1b64456864515c6 0x10400086d10daa))) (q (q (w 0x223c1c9802f10de 0xc0df802d01b6 0xda000c87b001a 0x2112001c00701c2) (w 0x26a000c8850002 0xc2003c06f00ee 0x3f200ec07702d2 0x3141dc402f835a)) (q (w 0x5d2018c15d0392 0xde04e82d70c5e 0x26c020c16900cd 0xa02cc125025a) (w 0x59c2b140038cf6 0x5b416b803080b7 0x1960b680a08063 0x10604d80770081)))))) (q (q (q (q (q (w 0xc60b2803100f9 0x102033c06d02f5 0x5b40154041824a 0x2740b28037018a) (w 0x3343ec809e8057 0x1bc02d80e2806f 0x3340f98b25006e 0x1f7408980f2806f)) (q (w 0xee435181d3142e 0xe2c1cc85ab0cf6 0x228c31088b90e5a 0x17d4447885d136e) (w 0x1ac3db81b31116 0x16e006886f09d2 0x1de183864318a9 0x1f61af834b0d49))) (q (q (w 0x181c3b580030ed1 0xeac03b842900fa 0x16c28a851b0aaa 0x222c2fa888f10ba) (w 0x13a403587b70366 0xe006804310de 0x10e2d488b718a9 0x26dc39088d10005)) (q (w 0x2a9a001c06b0f6e 0x11fc243879707fe 0xc28a812680b7 0x21bc021888f10ba) (w 0x1ac3db81b309d2 0x2344006888b0bea 0x1c841af834b12be 0x10402d86cd054e)))) (q (q (q (w 0x1edc0b285f5024a 0x6a2001c86f00d6 0x74c05a833d164a 0x11fc24385110f2e) (w 0x13415389cf073a 0x21bc001833f0166 0x6cc16b85f5006e 0x1f54274806b0f6e)) (q (w 0xb444b88850062 0x1ac3db887b110a 0x4015800d0002 0x1ac44287b7005a) (w 0x17ac000c00d0002 0x4dc1fe80d88007 0x3940df815f00da 0x20ec00080350f5a))) (q (q (w 0x13a40c340318006 0x20ec07287cb12ae 0x3d400080310006 0x213c52940318002) (w 0xf5c33d81370d3e 0x1cb419f835f0696 0x1cc2a182a71046 0x6cc0ab878f090e)) (q (w 0x19c1d587cb09d2 0x6c0af80790c6a 0x21dc42680310742 0x407288730bea) (w 0x6006800310ea 0x1e9409a89710f35 0x28c0c4833c8037 0xc60e382c50136))))) (q (q (q (q (w 0x1e4412f807109b5 0x16f407540378f5e 0x8a41c98183006e 0x282c2d483b28087) (w 0xd5c4e98a230306 0x13611483930bea 0x1eb202dc2290159 0x21cc0008035005a)) (q (w 0x222a000c00d0006 0x5843db4003801a 0x295405f8058805b 0x1e5c18f81cd07de) (w 0x1c842a081ab08fe 0xe4c009886f18b6 0x5243ea88450372 0x40168519020e))) (q (q (w 0xd609a87b7001a 0x14f42108663001d 0x340f98099090a 0x3240d5802680b3) (w 0x41c6de805910de 0x13a42364027801a 0x1ddc39480270faa 0x401685191232)) (q (w 0x18ec42287b70c02 0x2112013c0350c02 0x9e0008027076e 0x185c04285cd04ad) (w 0x7cc05f81030082 0x95c08e8090805b 0xb60f9802d0586 0x4d40af84011935)))) (q (q (q (w 0xedc4234035804e 0x41db80fa8083 0x9c00080350082 0x116c246814a806b) (w 0x2ec18482c303c6 0x7403680d701b2 0x47c3cd4041801a 0x2fdc3cd405989d2)) (q (w 0x1c4009810c80e3 0x146457b87711166 0x10402c801d0002 0x34200815f0c02) (w 0x47c01785e88027 0x4dc0b4833f0612 0x4c3d2810701e2 0x9c006815f0002))) (q (q (w 0x16fc5744013806a 0x17a418b82af06be 0x1f0c5e588bb09d2 0x36c2fa85191412) (w 0x117441f88410236 0x57c020401d801a 0x4c00e802f8802 0xd430080270002)) (q (w 0x9e2dc821c8027 0x14fc2f089e90e59 0x16fc1a983c7136a 0x16c3378a0b0b82) (w 0xd60dc83930452 0x146444781210faa 0x36c09a88450002 0x14c437e40418026)))))))) (q (q (q (q (q (q (q (w 0x1660df844301ee 0xadc1a98063094d 0x1a7a02dc1bf0a32 0x2e0a031c395071e) (w 0x215c02c40718bfa 0xbd446886450e52 0x359c36886d50db2 0x146441580710d3e)) (q (w 0x16c031805b037e 0x223c42e8519064e 0x16409087d480b3 0x1044228001112e) (w 0x28dc03d40418026 0x1e5c2b581d90222 0x1edc05786650726 0x17d428c8c590faa))) (q (q (w 0x10400988450002 0x211422e800080b3 0x2482020c04100b2 0x1e6c02cc627029e) (w 0x1d4085861480b7 0x1c313859106c6 0x1c607487aa80c7 0x16c02c87b30069)) (q (w 0xd606d85190242 0x4d401a8cc900e1 0xd602080130002 0x34c309802700a1) (w 0x33425a8069091a 0xedc01a4027801a 0x3ec42340358002 0x4da01ac041006a)))) (q (q (q (w 0x33410e4051829e 0x41c07880510506 0x11457a4051801a 0x1dec2aa806d146e) (w 0x164402887b10036 0x15ac39f800d0222 0x199457b83930ee6 0x10400980010a32)) (q (w 0x200dc0350c02 0x104009801b0076 0xd4000845d006a 0x27fc61083c88037) (w 0x1bb43978c570e22 0x2f7c51f82290e86 0xee1f985550a32 0x14441c826d0b7e))) (q (q (w 0x3441f8841106a 0x4f42468cde80b3 0x19c43478015001e 0x5ac036897f1b7a) (w 0x1846c084ab07da 0x46c6a48229003a 0x155441a85f50b22 0x3402c87a5107e)) (q (w 0x546a58838802b 0xd400d80590f4a 0x4e02080130002 0x43a00ac02b112d) (w 0x20ac4b68c0701ce 0x352439081b30236 0x223c3ea822900c2 0x46c28c88971a56))))) (q (q (q (q (w 0x4c00a806b0f6e 0x1ac3db40158002 0xcc41af84668037 0x22ec39288f90c4a) (w 0x6cc274896d176a 0x1f5200ec5f50a32 0x223c445801d00ce 0x406d801b0236)) (q (w 0x340098165002a 0x6e00d80128057 0x2f2c2f4891d1171 0x36c2fa85191176) (w 0x33ec0308670806b 0x46c51480810f2e 0x872020c15d0392 0x2ddc0a18a2b0146))) (q (q (w 0x1e5c16d8081016e 0x78c22f8035037a 0x15ac29e804109ba 0x5740e488990a32) (w 0x222c00e87d500da 0x3406d811b111e 0x12ec0bf847a806b 0x125401880c7009e)) (q (w 0x91405b8b770052 0x943cb82db007e 0x226401a886f0192 0x1f540e4815d00da) (w 0x223c445838b003a 0x36c00d811b0ad6 0x5400080130a32 0x1dea00ac00d0056)))) (q (q (q (w 0x316c39089530016 0x5143cd83bb0716 0x1ac28c809d1a56 0x192005c6350066) (w 0xb5c200845304ba 0x9b42de85bf0076 0x36c019800b026a 0x18d41d0817900a6)) (q (w 0x422005c079001a 0x2c00dc0791a96 0x2e00980150002 0x19c41168d870efd) (w 0x141436580891b02 0x112009c11b07e6 0x9c6a4803700de 0x4542c8815f0452))) (q (q (w 0x5c1c9801310ce 0x1f3425e888110a2 0x189c07c800905d2 0x2c4438001110a) (w 0x4c00d883c8027 0x444284bd002e 0x29418840138016 0x46c45688d10a0a)) (q (w 0x425e800b002e 0x37c09b40158726 0x46c1d3813b067e 0xe4c00084bd002e) (w 0xba200ec00b107a 0x240af801d005e 0x19c436880010c02 0x17d4005883d002a)))))) (q (q (q (q (q (w 0xba409f401d8026 0x10c210817100be 0x35242c884a307da 0x352c1148867006e) (w 0x144400a8671003a 0x5c2d1811b0726 0x4c2fa8009097a 0x22140058001107a)) (q (w 0x13ac64f40098016 0x760058884802b 0x257c52680c3155d 0x12e2012c00d07e6) (w 0xf4c05d85db08b6 0x105420980df08fe 0x9433886ed0272 0x55c3c881af00e6))) (q (q (w 0xb5c20080670f9a 0x12f400b811b1a96 0x18d401980130c02 0x2c43f800107e6) (w 0x34004801d00f2 0x18b408080028003 0xe0068001111a 0x3443a85eb1115)) (q (w 0x56404684228013 0x40b081d102a6 0x1b4047400b820e 0x18cc02587b08027) (w 0x17ca00bc00d0002 0x1f3a00ec15f0802 0x1540d686d11426 0x8a41888023115a)))) (q (q (q (w 0x43198533003a 0x3400b811b0726 0x3400180091116 0xc00d883e8007) (w 0x344458009002e 0x54454383088007 0x4a400680af0022 0x48c00085eb03a2)) (q (w 0x2c40004009819e 0x1e0038ab88023 0x60200bc0fb1089 0x6e00085330042) (w 0x60400d804710f5 0x200dc0010a66 0x13ac1d94021807a 0xd5c5118b1116fa))) (q (q (w 0x14cc01087d505de 0x36c2fa81310002 0xe4c00d8009111e 0x8e2f58001036e) (w 0x21ea00ec6330039 0x96000802300fe 0x132013c01d0001 0xa600085330362)) (q (w 0x9c01480ff1075 0xc00d80250f96 0x2443d8877109a 0x1eda004c0230002) (w 0x464437400b8016 0x2df200dc00d05f6 0x13d451189d3002a 0x243ea82ef06ae))))) (q (q (q (q (w 0x17d41c9885d111e 0xc1c6c140158006 0x14143af872f02c6 0x168c5de83f30a3a) (w 0x540b5801310de 0x429985550756 0x46c42e888f0262 0xc2fa83930012)) (q (w 0x12f400d88970047 0x59442280010012 0x8c401640258016 0x1e3168103000e) (w 0x13fc00382fb10dd 0x12f400085330302 0x2c0128023001a 0x4442240078012))) (q (q (w 0xf646344007800e 0x1b943248203047a 0x2005c6a50d46 0x25424740119a4a) (w 0xe9400c82b30f2e 0x3c3ea84dd06ae 0x51c00984b5191e 0x41c2fa806b108a)) (q (w 0x3e00081d1029a 0x1dc44598a1b1381 0x21141ab81071146 0x2dc5a2401980d6) (w 0xacc15c83090f2e 0x152c26e8bcd074a 0x1f5401c80190a22 0x5340e8800f0042)))) (q (q (q (w 0x4409a8001020e 0x1ac4228393000e 0x4aa007c00d0f6e 0xe4c1778015056a) (w 0x29c1f584b88023 0x99c05a8b81067a 0x1db43cb84a501ae 0x72c009850100da)) (q (w 0x6c44b8011001a 0x41d0839304a6 0x46c0988007097a 0x412008c009001e) (w 0x3c00384bd0106 0x21140eb86390012 0x74003c0010022 0x18c55c400f8002))) (q (q (w 0x17d42de86368023 0x244400880cb0502 0x1c31984a10b22 0x46006800f0002) (w 0x261457b80ef1911 0x1dd42fa83071722 0x1b6c36487311166 0x1d1439e87410196)) (q (w 0x2f7c1148393003e 0x4bc0b787b30aaa 0x2425e80030022 0x3c00080070c66) (w 0x1e43d2401381b6 0x1e9200ac40b00a2 0x14cc00a816f000a 0x3c00380010c66))))))) (q (q (q (w 0x1fc02e40058026 0x441c9800101da 0x1400780070012 0x278c263800a8023) (w 0x16a41cc83970bce 0x2d1c188830f03fa 0x1cbc364871118d2 0xf4c3a287430d1e)) (q (w 0x16f4616896300ae 0x46c14085f50956 0x244406585550452 0x164403c81df002e) (w 0x12f4001840b0942 0x36c00786330012 0x40038011000a 0x1c0048049001a))) (w 0x88005001e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h51 h52 h58 h59 h63 h64 h79 h106 h108 h120 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,Z1800,Z3158⟩,⟨⟨Z175,Z4135,Z175,Z175⟩,(R u85 Z1106 85),Z2016,Z3452⟩,⟨(R u106 Z498 106),(R (R Z1338 u89 89) u122 122),(R u106 Z2368 106),Z3668⟩,⟨Z707,Z1545,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z936,(R Z1869 u108 108),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z191,Z1154,(R u120 Z2054 120),Z3522⟩,⟨(R Z534 u15 15),Z1438,(R Z2404 u15 15),Z3758⟩,⟨(R u79 Z771 79),Z1606,(R u37 (R u21 Z2720 21) 37),Z3922⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1906 37),Z3319⟩,⟨Z378,Z1214,(R (R Z2193 u44 44) u59 59),Z3574⟩,⟨(R (R Z591 u28 28) u44 44),Z1501,(R (R Z2460 u44 44) u64 64),Z3789⟩,⟨Z797,Z1657,(R u63 (R u51 Z2824 51) 63),Z3944⟩⟩,⟨⟨⟨Z147,Z4099,Z147,Z147⟩,(R u85 Z1062 85),(R u37 Z1959 37),Z3353⟩,⟨Z460,(R u57 Z1242 57),Z2333,Z3637⟩,⟨(R u79 Z647 79),Z1524,(R (R Z2565 u52 52) u58 58),Z3874⟩,⟨Z818,(R u106 Z1753 106),(R u57 Z2925 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,(R Z1817 u115 115),(R Z3183 u58 58)⟩,⟨⟨Z179,Z4143,Z179,Z179⟩,(R u85 Z1110 85),(R Z2034 u56 56),Z3471⟩,⟨(R u106 Z503 106),(R u27 Z1358 27),(R u106 Z2372 106),Z3716⟩,⟨Z718,Z1551,(R u120 Z2686 120),Z3904⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u51 (R u27 Z945 27) 51),(R u37 (R Z1888 u5 5) 37),Z3302⟩,⟨(R Z296 u69 69),(R u85 Z1166 85),(R u57 Z2076 57),Z3545⟩,⟨(R u79 Z545 79),(R Z1442 u91 91),(R u79 Z2415 79),Z3762⟩,⟨(R u79 Z775 79),(R (R Z1631 u28 28) u64 64),Z2770,Z3927⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4079,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1031,(R u37 Z1910 37),Z3325⟩,⟨Z402,(R u120 Z1218 120),(R (R Z2218 u105 105) u108 108),Z3579⟩,⟨Z596,Z1507,(R Z2482 u108 108),Z3816⟩,⟨(R u79 Z806 79),(R u37 (R u1 Z1672 1) 37),(R u120 Z2898 120),Z3949⟩⟩,⟨⟨⟨Z153,Z4106,Z153,Z153⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z3417⟩,⟨Z471,Z1288,Z2345,Z3649⟩,⟨(R Z669 u69 69),Z1530,Z2580,Z3878⟩,⟨Z822,(R u106 Z1758 106),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z1840 u44 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z183,(R Z4157 u60 60),Z183,Z183⟩,(R u21 Z1130 21),(R u120 Z2045 120),Z3509⟩,⟨Z512,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2382,Z3722⟩,⟨Z722,(R u27 Z1558 27),(R u120 Z2690 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4047 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u101 Z1892 101),Z3306⟩,⟨(R (R Z326 u5 5) u15 15),Z1180,(R u106 Z2161 106),Z3551⟩,⟨Z565,(R u21 Z1449 21),(R Z2429 u127 127),Z3776⟩,⟨Z789,Z1643,(R u120 Z2790 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,(R u101 Z1933 101),Z3331⟩,⟨Z406,(R u120 Z1223 120),(R u37 Z2287 37),Z3614⟩,⟨(R Z613 u108 108),Z1513,(R Z2486 u108 108),Z3835⟩,⟨(R u79 Z810 79),(R u101 (R u65 Z1698 65) 101),(R u120 Z2906 120),Z3955⟩⟩,⟨⟨⟨Z158,Z4112,Z158,Z158⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3432⟩,⟨(R Z484 u42 42),(R (R Z1311 u28 28) u58 58),(R u106 Z2356 106),Z3654⟩,⟨Z684,Z1537,(R (R Z2589 u113 113) u122 122),Z3882⟩,⟨(R u21 (R u1 Z847 1) 21),(R u51 Z1771 51),(R u123 Z3087 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z929,Z1851,(R Z3210 u122 122)⟩,⟨Z187,(R u21 Z1141 21),(R u120 Z2049 120),Z3515⟩,⟨Z521,Z1434,(R u63 Z2388 63),Z3746⟩,⟨(R u79 Z762 79),(R u63 (R u27 Z1571 27) 63),(R Z2697 u115 115),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u101 Z1898 101),(R u120 Z3310 120)⟩,⟨(R u79 Z343 79),Z1199,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3568⟩,⟨(R Z587 u44 44),(R u85 Z1481 85),Z2444,Z3783⟩,⟨Z793,Z1653,(R u120 Z2794 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4091,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u101 Z1938 101),Z3337⟩,⟨(R u65 Z437 65),(R u120 Z1227 120),(R u101 Z2317 101),Z3618⟩,⟨(R Z617 u108 108),Z1517,Z2551,Z3861⟩,⟨Z814,(R Z1734 u42 42),(R u120 Z2910 120),Z3981⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3437⟩,⟨Z491,Z1326,(R u106 Z2362 106),Z3661⟩,⟨Z698,Z1541,(R u51 Z2607 51),Z3886⟩,⟨Z883,(R u51 Z1785 51),(R u57 Z3112 57),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4013,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1809,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z176,Z4136,Z176,Z176⟩,(R u85 Z1107 85),Z2022,Z3454⟩,⟨Z499,(R (R Z1339 u89 89) u122 122),Z2369,Z3670⟩,⟨Z709,Z1546,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z941 27),(R Z1870 u108 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z284,(R u85 Z1156 85),(R u120 Z2056 120),Z3524⟩,⟨(R u79 Z539 79),Z1439,Z2409,Z3759⟩,⟨(R u79 Z772 79),Z1608,(R u101 (R u85 Z2736 85) 101),Z3923⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1018,(R u37 Z1907 37),Z3321⟩,⟨Z396,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3575⟩,⟨Z592,Z1503,(R (R Z2461 u44 44) u64 64),Z3791⟩,⟨(R Z798 u15 15),Z1658,(R u63 Z2826 63),Z3946⟩⟩,⟨⟨⟨Z149,Z4100,Z149,Z149⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z3388⟩,⟨Z462,(R u57 Z1245 57),Z2339,Z3639⟩,⟨(R u79 Z648 79),Z1525,(R Z2566 u58 58),Z3875⟩,⟨Z819,Z1754,(R u57 Z2926 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1818,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z180,(R Z4145 u60 60),Z180,Z180⟩,(R u85 Z1112 85),Z2042,Z3488⟩,⟨(R u106 Z504 106),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u106 Z2373 106),Z3718⟩,⟨Z719,Z1553,Z2687,Z3905⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u51 Z946 51),(R u101 Z1889 101),Z3303⟩,⟨(R Z297 u69 69),(R u85 Z1167 85),(R u57 Z2080 57),Z3546⟩,⟨Z547,(R Z1444 u91 91),(R u79 Z2417 79),Z3763⟩,⟨(R u79 Z776 79),(R (R Z1632 u28 28) u64 64),Z2771,Z3928⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u37 Z1911 37),Z3326⟩,⟨Z403,Z1219,Z2276,Z3591⟩,⟨Z603,Z1510,(R Z2483 u108 108),Z3823⟩,⟨(R u79 Z807 79),(R u37 (R u1 Z1677 1) 37),(R u120 Z2899 120),Z3951⟩⟩,⟨⟨⟨Z155,Z4108,Z155,Z155⟩,(R u85 Z1069 85),(R u101 Z1985 101),Z3424⟩,⟨Z473,Z1305,Z2349,Z3651⟩,⟨Z671,Z1532,Z2583,Z3879⟩,⟨Z823,Z1761,(R u123 (R u121 Z3028 121) 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,(R (R Z1842 u44 44) u52 52),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z184,Z4158,Z184,Z184⟩,(R u21 Z1131 21),Z2046,Z3510⟩,⟨(R u27 Z515 27),Z1431,Z2383,Z3724⟩,⟨Z723,(R u63 (R u27 Z1560 27) 63),(R u120 Z2691 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z988 u91 91) u115 115),(R u101 Z1894 101),(R u120 Z3307 120)⟩,⟨(R u79 Z331 79),Z1182,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3563⟩,⟨Z566,(R u21 Z1452 21),Z2435,Z3778⟩,⟨Z790,Z1644,(R u120 Z2791 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u101 Z1934 101),Z3333⟩,⟨(R u1 Z408 1),(R u120 Z1224 120),Z2299,Z3615⟩,⟨(R Z614 u108 108),Z1514,(R Z2487 u108 108),Z3840⟩,⟨(R u79 Z811 79),Z1712,(R u120 Z2907 120),Z3956⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3433⟩,⟨Z486,(R (R Z1312 u28 28) u58 58),Z2358,Z3656⟩,⟨Z690,Z1538,(R (R Z2591 u113 113) u122 122),Z3883⟩,⟨(R u21 (R u1 Z849 1) 21),(R u51 Z1773 51),(R (R Z3104 u108 108) u122 122),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4031 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z930,(R Z1865 u108 108),(R u63 Z3231 63)⟩,⟨Z188,(R u21 Z1142 21),(R u120 Z2051 120),Z3517⟩,⟨(R u27 Z522 27),Z1435,(R u63 Z2390 63),Z3749⟩,⟨(R u79 Z764 79),(R u79 Z1582 79),Z2700,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1901 101),(R Z3313 u127 127)⟩,⟨(R u79 Z344 79),(R Z1205 u56 56),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3569⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1487 85),(R (R Z2456 u44 44) u64 64),Z3784⟩,⟨Z794,Z1654,Z2804,Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z3339⟩,⟨(R u65 Z443 65),(R u120 Z1228 120),(R (R Z2325 u105 105) u125 125),Z3619⟩,⟨Z618,Z1518,Z2560,Z3866⟩,⟨Z815,(R Z1737 u42 42),(R u120 Z2911 120),Z3982⟩⟩,⟨⟨⟨Z172,(R Z4130 u60 60),Z172,Z172⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z3439⟩,⟨(R u106 Z492 106),Z1328,Z2365,Z3663⟩,⟨Z701,Z1542,(R u51 Z2613 51),Z3895⟩,⟨Z894,Z1787,(R u63 (R u57 Z3117 57) 63),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,Z901,(R Z1814 u115 115),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z177,(R Z4138 u60 60),Z177,Z177⟩,(R u85 Z1108 85),Z2026,Z3456⟩,⟨(R u106 Z500 106),(R Z1340 u122 122),Z2370,Z3689⟩,⟨Z713,Z1547,(R u120 Z2684 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u51 Z943 51),(R u37 Z1873 37),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z287,(R u85 Z1157 85),(R u120 Z2057 120),Z3525⟩,⟨Z542,Z1440,(R u79 Z2412 79),Z3760⟩,⟨(R u79 Z773 79),(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3925⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4076 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1027,(R u37 Z1908 37),Z3322⟩,⟨Z400,Z1216,(R (R Z2195 u44 44) u59 59),Z3577⟩,⟨Z593,Z1504,Z2463,Z3792⟩,⟨(R u79 Z804 79),Z1659,(R u120 Z2842 120),Z3947⟩⟩,⟨⟨⟨Z150,Z4104,Z150,Z150⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z3399⟩,⟨Z465,(R u57 (R u27 Z1248 27) 57),Z2343,Z3641⟩,⟨(R u79 Z656 79),Z1527,(R (R Z2567 u52 52) u58 58),Z3876⟩,⟨Z820,(R u106 Z1755 106),(R u57 Z2927 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1822,Z3200⟩,⟨⟨Z181,Z4146,Z181,Z181⟩,Z1128,(R u120 Z2043 120),Z3495⟩,⟨(R u106 Z505 106),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u106 Z2374 106),Z3719⟩,⟨Z720,(R u27 Z1554 27),Z2688,Z3906⟩⟩,⟨⟨⟨Z61,Z4044,Z61,Z61⟩,(R u51 (R u27 Z954 27) 51),(R u101 Z1890 101),(R u120 Z3304 120)⟩,⟨(R Z298 u69 69),(R u85 Z1169 85),(R u57 Z2083 57),Z3547⟩,⟨(R u79 Z551 79),(R Z1445 u91 91),(R u79 Z2421 79),Z3764⟩,⟨Z777,Z1633,(R Z2776 u56 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4083,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1034,(R u37 Z1913 37),Z3327⟩,⟨Z404,(R u120 Z1221 120),(R u37 Z2278 37),Z3602⟩,⟨Z605,Z1511,(R Z2484 u108 108),Z3830⟩,⟨(R u79 Z808 79),(R u37 (R u1 Z1678 1) 37),(R u120 Z2900 120),Z3952⟩⟩,⟨⟨⟨Z156,Z4109,Z156,Z156⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z3427⟩,⟨Z476,(R Z1309 u28 28),(R Z2351 u42 42),Z3652⟩,⟨Z674,Z1533,Z2586,Z3880⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R u123 Z3083 123),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R (R Z1843 u44 44) u52 52),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z185,Z4159,Z185,Z185⟩,(R u21 Z1133 21),(R u120 Z2047 120),Z3512⟩,⟨Z516,Z1432,(R u63 Z2385 63),Z3735⟩,⟨(R u79 Z754 79),(R u63 Z1562 63),(R u120 Z2692 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1895 101),(R u120 Z3308 120)⟩,⟨(R u79 Z334 79),Z1187,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3564⟩,⟨Z567,(R u21 Z1461 21),Z2437,Z3780⟩,⟨Z791,Z1646,(R u120 Z2792 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1039,(R u101 Z1936 101),Z3334⟩,⟨(R u1 Z417 1),Z1225,(R u101 Z2304 101),Z3616⟩,⟨(R Z615 u108 108),Z1515,(R u57 (R u51 Z2490 51) 57),Z3841⟩,⟨(R u79 Z812 79),Z1724,(R u120 Z2908 120),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R u21 Z1079 21),(R u101 Z1996 101),Z3434⟩,⟨Z488,(R Z1313 u58 58),Z2359,Z3658⟩,⟨Z694,Z1539,(R (R Z2592 u113 113) u122 122),Z3884⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,(R u63 (R u57 Z3106 57) 63),Z4000⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,Z932,(R Z1866 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z189,(R u21 Z1143 21),Z2052,Z3519⟩,⟨(R u27 Z528 27),Z1436,(R u63 Z2394 63),Z3752⟩,⟨(R u79 Z765 79),(R u79 Z1587 79),(R u37 (R u21 Z2710 21) 37),Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),Z3317⟩,⟨(R u79 Z346 79),(R Z1206 u56 56),Z2170,Z3570⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1496 u89 89) u125 125),(R Z2457 u44 44),Z3786⟩,⟨Z795,Z1655,Z2806,Z3942⟩⟩,⟨⟨⟨Z139,(R Z4097 u60 60),Z139,Z139⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z3341⟩,⟨(R (R Z455 u89 89) u105 105),Z1229,Z2329,Z3620⟩,⟨(R (R Z640 u5 5) u15 15),Z1519,(R (R Z2562 u52 52) u58 58),Z3868⟩,⟨Z816,(R u106 Z1749 106),(R u57 Z2923 57),Z3983⟩⟩,⟨⟨⟨Z173,Z4131,Z173,Z173⟩,(R u21 Z1085 21),Z2009,Z3443⟩,⟨(R u106 Z495 106),(R (R Z1336 u89 89) u122 122),(R u106 Z2366 106),Z3665⟩,⟨Z705,Z1543,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3896⟩,⟨Z896,Z1796,(R u63 (R u57 Z3118 57) 63),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R Z1815 u115 115),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z178,Z4139,Z178,Z178⟩,(R u85 Z1109 85),Z2029,Z3458⟩,⟨(R u106 Z501 106),(R u27 Z1355 27),Z2371,Z3706⟩,⟨Z717,Z1550,(R u120 Z2685 120),Z3903⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z944 27),(R u37 Z1875 37),(R u120 Z3301 120)⟩,⟨Z288,(R u85 Z1159 85),Z2059,Z3540⟩,⟨(R u79 Z543 79),(R Z1441 u91 91),Z2413,Z3761⟩,⟨(R u79 Z774 79),(R (R Z1629 u28 28) u64 64),Z2753,Z3926⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1029,(R u37 Z1909 37),Z3323⟩,⟨Z401,(R u120 Z1217 120),(R Z2196 u59 59),Z3578⟩,⟨Z594,Z1506,Z2477,Z3810⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2858 u115 115) u127 127),Z3948⟩⟩,⟨⟨⟨Z151,Z4105,Z151,Z151⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z3412⟩,⟨Z470,(R u57 (R u27 Z1251 27) 57),Z2344,Z3645⟩,⟨(R u79 Z657 79),Z1529,Z2579,Z3877⟩,⟨Z821,(R u106 Z1756 106),(R u57 Z2928 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,Z920,(R (R Z1839 u44 44) u52 52),Z3204⟩,⟨⟨Z182,(R Z4156 u60 60),Z182,Z182⟩,Z1129,Z2044,Z3508⟩,⟨Z506,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2379,Z3721⟩,⟨Z721,(R u63 Z1557 63),Z2689,Z3908⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4045,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u51 (R u27 Z956 27) 51),(R u101 Z1891 101),(R u120 Z3305 120)⟩,⟨Z300,(R u85 Z1170 85),(R Z2086 u42 42),Z3550⟩,⟨(R u79 Z556 79),Z1447,(R u79 Z2426 79),Z3775⟩,⟨Z788,Z1637,(R Z2777 u56 56),Z3931⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,(R u101 Z1932 101),Z3328⟩,⟨Z405,Z1222,(R u37 Z2281 37),Z3613⟩,⟨Z612,Z1512,Z2485,Z3833⟩,⟨(R u79 Z809 79),(R u101 (R u65 Z1692 65) 101),(R u120 Z2905 120),Z3953⟩⟩,⟨⟨⟨Z157,(R Z4111 u60 60),Z157,Z157⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3428⟩,⟨(R Z481 u42 42),(R (R Z1310 u28 28) u58 58),(R Z2354 u42 42),Z3653⟩,⟨Z683,Z1536,(R (R Z2588 u113 113) u122 122),Z3881⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R u123 Z3085 123),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,(R (R Z1844 u44 44) u52 52),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z186,(R Z4165 u60 60),Z186,Z186⟩,(R u21 Z1140 21),Z2048,Z3514⟩,⟨(R u27 Z520 27),Z1433,Z2387,Z3742⟩,⟨(R u79 Z755 79),(R u63 (R u27 Z1566 27) 63),Z2693,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u101 Z1896 101),Z3309⟩,⟨(R u79 Z335 79),Z1193,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3566⟩,⟨(R Z586 u28 28),Z1470,Z2439,Z3782⟩,⟨Z792,Z1650,(R u120 Z2793 120),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u101 Z1937 101),Z3335⟩,⟨(R u65 Z434 65),(R u120 Z1226 120),(R u101 Z2311 101),Z3617⟩,⟨(R Z616 u108 108),Z1516,Z2541,Z3854⟩,⟨(R u79 Z813 79),Z1728,(R u120 Z2909 120),Z3959⟩⟩,⟨⟨⟨Z161,Z4127,Z161,Z161⟩,(R u21 Z1080 21),(R u101 Z1997 101),Z3436⟩,⟨(R u106 Z489 106),(R (R Z1314 u28 28) u58 58),(R u106 Z2361 106),Z3660⟩,⟨Z697,Z1540,(R Z2593 u122 122),Z3885⟩,⟨(R u85 (R u65 Z868 65) 85),(R u51 Z1782 51),(R u57 Z3111 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4035,(R u1 Z36 1),(R u1 Z36 1)⟩,Z934,(R Z1868 u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z190,(R u21 Z1144 21),(R u120 Z2053 120),Z3521⟩,⟨(R u27 Z532 27),Z1437,(R u63 Z2399 63),Z3756⟩,⟨(R u79 Z768 79),(R (R Z1601 u91 91) u127 127),(R u37 (R u21 Z2716 21) 37),Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1014 u28 28) u52 52),Z1905,Z3318⟩,⟨(R Z349 u69 69),Z1213,(R (R Z2191 u44 44) u59 59),Z3572⟩,⟨(R (R Z590 u28 28) u44 44),Z1500,(R (R Z2458 u44 44) u64 64),Z3787⟩,⟨Z796,Z1656,(R u63 (R u51 Z2823 51) 63),Z3943⟩⟩,⟨⟨⟨Z141,(R Z4098 u60 60),Z141,Z141⟩,(R u85 Z1061 85),Z1958,Z3351⟩,⟨Z459,(R u57 (R u27 Z1239 27) 57),Z2332,Z3635⟩,⟨(R u79 Z645 79),Z1520,(R (R Z2563 u52 52) u58 58),Z3873⟩,⟨Z817,(R u106 Z1752 106),(R u57 Z2924 57),Z3984⟩⟩,⟨⟨⟨Z174,Z4133,Z174,Z174⟩,(R u85 Z1103 85),Z2011,Z3449⟩,⟨Z496,(R (R Z1337 u89 89) u122 122),(R u106 Z2367 106),Z3666⟩,⟨Z706,Z1544,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3898⟩,⟨Z897,Z1798,(R u57 Z3124 57),(R Z4011 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
