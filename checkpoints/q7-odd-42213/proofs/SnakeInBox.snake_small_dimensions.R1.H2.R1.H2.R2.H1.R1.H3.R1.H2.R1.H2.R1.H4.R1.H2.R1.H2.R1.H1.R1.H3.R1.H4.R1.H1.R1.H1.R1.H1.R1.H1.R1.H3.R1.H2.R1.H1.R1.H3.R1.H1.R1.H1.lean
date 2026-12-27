import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (lf 57349) (lf 100617059377319) (lf 100344827939109294114897932) (lf 3522835)) (node (lf 927837191354310790) (lf 16040468655) (lf 1126020867820241050) (lf 3244351)) (node (lf 84022336846697872777953286) (lf 105015642742935) (lf 57731273498665) (lf 3285391)) (node (lf 88521357615255) (lf 106115691405495) (lf 16443547861) (lf 125354929586206))) (node (node (lf 11074084997) (lf 10920940888539839889416) (lf 16040714439) (lf 3490079)) (node (lf 3422740499) (lf 97318524493969) (lf 14832738461) (lf 3162443)) (node (lf 1261025489527668744) (lf 12819325083) (lf 16980484325) (lf 3391869)) (node (lf 10625612834976808763408) (lf 35738356260897) (lf 2056379) (lf 126455917625396))) (node (node (lf 11208351879) (lf 12483674284) (lf 186923151433748) (lf 3326247)) (node (lf 46731190509573) (lf 3557187603) (lf 1876069) (lf 3359067)) (node (lf 120407194837147) (lf 68723570745373) (lf 16040911023) (lf 138548129792016)) (node (lf 12953329817) (lf 55531042086981) (lf 1139544861982818492) (lf 1884262))) (node (node (lf 684626317392527492) (lf 15906218149) (lf 972895731106496662) (lf 3375413)) (node (lf 7822230218758660702340) (lf 1387141674136010772) (lf 56631493189671) (lf 3228003)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 2007251) (lf 100066027552796)) (node (lf 125906229469349) (lf 117661570228358) (lf 3326211) (lf 125906229469349)))) (node (node (node (lf 1106053) (lf 127005875314855) (lf 15906480325) (lf 3293461)) (node (lf 82208726765350394861289480) (lf 16040583343) (lf 68725718556749) (lf 3522881)) (node (lf 118209782161559) (lf 104465886920854) (lf 16712016103) (lf 3391859)) (node (lf 18144022470681) (lf 106115691372703) (lf 25233924200) (lf 98967321215016))) (node (node (lf 11074183301) (lf 792726454291169416) (lf 1712335) (lf 3326241)) (node (lf 10403111059) (lf 11879702673) (lf 52232909938719) (lf 3293515)) (node (lf 720660063086346376) (lf 35738222026805) (lf 16980484269) (lf 3342721)) (node (lf 88521357598865) (lf 4362575921) (lf 8389615677) (lf 116560447045686))) (node (node (lf 1122313) (lf 7315267629) (lf 8117540287063797563540) (lf 3522857)) (node (lf 99516071190675) (lf 12282405043) (lf 13134568226422340206660) (lf 3244381)) (node (lf 981886983952621714) (lf 106115557187765) (lf 16040927409) (lf 100065759117336)) (node (lf 29140078370853) (lf 1459221259950268420) (lf 1949886) (lf 125358553464916))) (node (node (lf 9887797121271134789636) (lf 1433647) (lf 16711885015) (lf 3522869)) (node (lf 47830433718291) (lf 1098977826827436180) (lf 13208364209916567142438) (lf 3457381)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 2056371) (lf 117658213859356)) (node (lf 1026915284316102788) (lf 745549) (lf 3383707) (lf 1026915284316102788)))) (node (node (node (lf 1089541) (lf 819750800968704134) (lf 6376005711) (lf 3375385)) (node (lf 6493974569610265067656) (lf 26941189333009) (lf 14832853205) (lf 3260741)) (node (lf 6715326495144419672198) (lf 4094124083) (lf 136904835899561) (lf 3408249)) (node (lf 35736342749209) (lf 12953575583) (lf 2056315) (lf 125355600674856))) (node (node (lf 4764852231) (lf 1044931881915941000) (lf 14698586323) (lf 3260709)) (node (lf 29138736029715) (lf 106114751766673) (lf 14765719712) (lf 3375445)) (node (lf 1269787) (lf 68723570860061) (lf 1957999) (lf 98965710602256)) (node (lf 12953329823) (lf 106115691323553) (lf 8389500989) (lf 138550679928886))) (node (node (lf 22541666230281) (lf 7315365933) (lf 9003002018649834291348) (lf 3260715)) (node (lf 117108525703317) (lf 1482805) (lf 9003074085041039229124) (lf 3211615)) (node (lf 51131384569883) (lf 139100906021045) (lf 130857454665904) (lf 117657945423896)) (node (lf 55528088969221) (lf 116561924366468) (lf 3162371) (lf 138553766936676))) (node (node (lf 112711552966797) (lf 4228243495) (lf 16711884953) (lf 3506487)) (node (lf 30238247673863) (lf 34638307680295) (lf 131407143297191) (lf 3457383)) (node (lf 52231030448159) (lf 35738356211759) (lf 1126034062429536434) (lf 138548935098396)) (node (lf 30239321546759) (lf 1794253) (lf 3326217) (lf 30239321546759)))) (node (node (node (lf 2483200005) (lf 26940786663461) (lf 7449862223) (lf 3522841)) (node (lf 7674638256168252833928) (lf 35737416605713) (lf 14832804045) (lf 3211591)) (node (lf 13745439023113) (lf 8254906427) (lf 68726792429645) (lf 3187075)) (node (lf 35736342732817) (lf 12819292319) (lf 1702428837122097210) (lf 105565196386356))) (node (node (lf 9597689991) (lf 163831125229612) (lf 981902380739747986) (lf 3211559)) (node (lf 29139004497941) (lf 12953460881) (lf 1859683) (lf 3539285)) (node (lf 10404369013426501156891) (lf 35738221912093) (lf 1958095) (lf 116557896908816)) (node (lf 106113677893777) (lf 869299194305052832) (lf 1139548161054703836) (lf 138551351017536))) (node (node (lf 92919001325703) (lf 11879686285) (lf 188022797295638) (lf 3522863)) (node (lf 99516339626117) (lf 1387141674136125476) (lf 9003074083391570215076) (lf 3342687)) (node (lf 51129237020685) (lf 139101174472885) (lf 811059) (lf 138548666662936)) (node (lf 10773348927599370608644) (lf 56630687883271) (lf 3252619) (lf 10773348927599370608644))) (node (node (lf 9961593105863934074886) (lf 7449468943) (lf 8255152219) (lf 3277117)) (node (lf 47832446984211) (lf 1396149973036711974) (lf 1071984270166769830) (lf 3342701)) (node (lf 52231030431759) (lf 34638307647519) (lf 16712114357) (lf 105563719991326)) (node (lf 10846928735012546469894) (lf 6241755205) (lf 3244303) (lf 10846928735012546469894))))) (node (node (node (node (lf 155653) (lf 96218610196615) (lf 14832771277) (lf 3178773)) (node (lf 1187857) (lf 12819226791) (lf 1810525) (lf 3277119)) (node (lf 100615582834835) (lf 104465887019174) (lf 66527500754985) (lf 3342703)) (node (lf 855771900802187414) (lf 106115691405471) (lf 16443547829) (lf 126454441230366))) (node (node (lf 13221568645) (lf 10920940892388331929608) (lf 16040714383) (lf 3522847)) (node (lf 10109040946669330530323) (lf 11879702697) (lf 16980353181) (lf 3195211)) (node (lf 88520954929289) (lf 16845889723) (lf 15906676941) (lf 3416479)) (node (lf 10625612834976674545680) (lf 35738356162593) (lf 16846119099) (lf 138550545711156))) (node (node (lf 11208417415) (lf 1417261) (lf 186922681532436) (lf 3375401)) (node (lf 46732801187861) (lf 3959873587) (lf 59930162520133) (lf 3391835)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 16040960233) (lf 85772107743256)) (node (lf 12953329809) (lf 46734412128261) (lf 2048238) (lf 2031736))) (node (node (lf 756688309476966532) (lf 15906349229) (lf 118761685827734) (lf 3391797)) (node (lf 1237015) (lf 846776247694688404) (lf 13208364209916567371846) (lf 3309923)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 2007219) (lf 105563585773596)) (node (lf 125905424130181) (lf 126457663250566) (lf 3350935) (lf 125905424130181)))) (node (node (node (lf 1204357) (lf 100617059360903) (lf 13758931085) (lf 3227927)) (node (lf 82209907356971112272592904) (lf 16040452239) (lf 51132995575837) (lf 3547567)) (node (lf 118209782145171) (lf 855784546461073558) (lf 15638257833) (lf 3539315)) (node (lf 18144022470673) (lf 12953575607) (lf 16712106216) (lf 100066832859176))) (node (node (lf 13221666949) (lf 1044931881915957412) (lf 1712333) (lf 3178789)) (node (lf 14161207443) (lf 106114751766697) (lf 52232641437727) (lf 3342667)) (node (lf 972865490711134356) (lf 35738222026781) (lf 15906480301) (lf 83572547584016)) (node (lf 106113677910169) (lf 4362575905) (lf 68727732019293) (lf 117659958689846))) (node (node (lf 13745036271623) (lf 4094009381) (lf 9003002018649834406036) (lf 3162411)) (node (lf 99516339626131) (lf 12550840499) (lf 13134568226422340206628) (lf 3277149)) (node (lf 1286173) (lf 106115557187741) (lf 130857723298000) (lf 105563317338136)) (node (lf 55528357437477) (lf 125908377247941) (lf 16779165886) (lf 126458065109076))) (node (node (lf 86321394720901) (lf 3288719399) (lf 14564384921) (lf 3359031)) (node (lf 17044108140551) (lf 9002857884217955877012) (lf 131407277777095) (lf 3539301)) (node (lf 1302559) (lf 1564735) (lf 1859795) (lf 125354795368476)) (node (lf 1368103) (lf 745551) (lf 3178761) (lf 1368103)))) (node (node (node (lf 1409359877) (lf 1035923583082487942) (lf 6375989319) (lf 3408153)) (node (lf 7674566190327676371080) (lf 35737416622097) (lf 16980353243) (lf 3293509)) (node (lf 7895918115861830975622) (lf 8254890043) (lf 16712016041) (lf 3473785)) (node (lf 35736342749201) (lf 12819325111) (lf 8389615707) (lf 126455112319016))) (node (node (lf 2617434119) (lf 385069) (lf 14698602707) (lf 3309861)) (node (lf 46730922074131) (lf 12953460909) (lf 14765654176) (lf 3391829)) (node (lf 17044376608787) (lf 35738221977645) (lf 201218077605934) (lf 100065222246416)) (node (lf 88521223381137) (lf 869299194305052832) (lf 8389369917) (lf 1572928))) (node (node (lf 9739988966106397196292) (lf 90673421238059478307602444) (lf 1761367) (lf 3309867)) (node (lf 99516071190661) (lf 33538661834773) (lf 9003074085041039229092) (lf 3277151)) (node (lf 33537319477269) (lf 139100906021021) (lf 129757943038128) (lf 125354526933016)) (node (lf 55528894341157) (lf 125358017388676) (lf 3187075) (lf 138553901154406))) (node (node (lf 918828891648401540) (lf 3154436111) (lf 1117012018962530456) (lf 3522871)) (node (lf 47830433718279) (lf 34638307680279) (lf 1071984270166999238) (lf 3178861)) (node (lf 34636696870935) (lf 35738356211743) (lf 16980582645) (lf 92369580261406)) (node (lf 56628540153895) (lf 1794255) (lf 3178765) (lf 56628540153895)))) (node (node (node (lf 4630683653) (lf 22542605918217) (lf 6375989263) (lf 3244315)) (node (lf 1204243) (lf 35737416572945) (lf 16980353237) (lf 3227975)) (node (lf 1261025489527685140) (lf 3959840795) (lf 68726792429613) (lf 3219847)) (node (lf 35736342700049) (lf 12819226783) (lf 2072827) (lf 1474612))) (node (node (lf 10134560903) (lf 1433773) (lf 1744981) (lf 3227943)) (node (lf 46731190542357) (lf 1466419) (lf 6913040483) (lf 3359063)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 1958063) (lf 117657408552976)) (node (lf 10805813393) (lf 106115624206496) (lf 1139548161054703804) (lf 1736788))) (node (node (lf 84122371432581) (lf 15906250925) (lf 188022327394326) (lf 3178801)) (node (lf 117110136283269) (lf 1387141674136125460) (lf 9003074085041038983332) (lf 3514795)) (node (lf 51131384569877) (lf 106115557073053) (lf 203417839222834) (lf 86871887822876)) (node (lf 99517413531813) (lf 1468229558850871302) (lf 3260675) (lf 99517413531813))) (node (node (lf 9961593105864873598982) (lf 91277957943850287122137102) (lf 8255168603) (lf 3309885)) (node (lf 47830836371463) (lf 1396149973036711958) (lf 1071983720075411622) (lf 3211631)) (node (lf 86440483642843358226989070) (lf 11732417495893935570990) (lf 16980549861) (lf 1294366)) (node (lf 10847144907794660253702) (lf 7315497029) (lf 3326223) (lf 10847144907794660253702))))) (node (node (node (node (lf 155655) (lf 127005338443943) (lf 15906513101) (lf 3227925)) (node (lf 9346855575561) (lf 11745419407) (lf 68725718605909) (lf 3326271)) (node (lf 100615985504407) (lf 104465887019158) (lf 66527500738601) (lf 3482023)) (node (lf 855771900802154638) (lf 12953575611) (lf 16443416757) (lf 136350046027806))) (node (node (lf 11074117765) (lf 10920940892388331913224) (lf 1712209) (lf 3178785)) (node (lf 10134659219) (lf 106114751783057) (lf 139103053717709) (lf 3244363)) (node (lf 119307280507017) (lf 9224227824150620029082) (lf 15906676909) (lf 3383707)) (node (lf 106113677910173) (lf 4362592289) (lf 2072701) (lf 105565330604086))) (node (node (lf 13355901063) (lf 3288703013) (lf 1531274456545656852) (lf 3408169)) (node (lf 46732801122309) (lf 3691405331) (lf 55531981545509) (lf 3178845)) (node (lf 120409073885339) (lf 95509714830349899919622172) (lf 16040960209) (lf 86871619387416)) (node (lf 7084274890716363292816) (lf 55531042021381) (lf 16779165886) (lf 2064508))) (node (node (lf 24740957921293) (lf 15906218125) (lf 118211594469526) (lf 3473717)) (node (lf 17044108140563) (lf 1098981675319574692) (lf 13208364209916567371814) (lf 3342691)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 2056419) (lf 1277980)) (node (lf 125906229502117) (lf 126458200121478) (lf 3416479) (lf 125906229502117)))) (node (node (node (lf 1204359) (lf 127005875364007) (lf 1695823) (lf 3277079)) (node (lf 82209907429028706310520840) (lf 1450033) (lf 68725718556701) (lf 3178821)) (node (lf 118209782210711) (lf 1531963) (lf 16712016101) (lf 3252619)) (node (lf 35736342749213) (lf 106115691307167) (lf 16712106200) (lf 105564391079976))) (node (node (lf 1543577607) (lf 1044928033423917192) (lf 1712273) (lf 3195173)) (node (lf 7748434236364146507923) (lf 97318390276241) (lf 1576312102422429726) (lf 3539277)) (node (lf 972865490711134344) (lf 33539064504349) (lf 139104127590573) (lf 85771570872336)) (node (lf 10805829785) (lf 4362477601) (lf 68727731888189) (lf 125356540198966))) (node (node (lf 22541666164743) (lf 3020201997) (lf 9002984002601856041108) (lf 3195179)) (node (lf 117110136283283) (lf 12148170899) (lf 13134550210374361710628) (lf 3293533)) (node (lf 33537051025429) (lf 139101174472891) (lf 130857723297968) (lf 1245208)) (node (lf 29139809902597) (lf 125907840311429) (lf 8389599297) (lf 138552693194836))) (node (node (lf 95118293082253) (lf 4228259887) (lf 16711885013) (lf 3408183)) (node (lf 30238650343447) (lf 1098981675319459988) (lf 131407277777063) (lf 3359079)) (node (lf 52229017165851) (lf 35738356244535) (lf 1859763) (lf 126454307012636)) (node (lf 30239724216359) (lf 181425459019852) (lf 3211529) (lf 30239724216359)))) (node (node (node (lf 4630585349) (lf 1035927981531652230) (lf 7449731143) (lf 3473689)) (node (lf 7674638256168252850316) (lf 35737416605737) (lf 14832853149) (lf 3342661)) (node (lf 1253401) (lf 4228341811) (lf 1117020816129425576) (lf 3506553)) (node (lf 18143888220177) (lf 12819325087) (lf 8389615675) (lf 138549740404776))) (node (node (lf 4764917767) (lf 483373) (lf 14430134419) (lf 3326245)) (node (lf 46731190509587) (lf 11879686289) (lf 14497218720) (lf 3473749)) (node (lf 32437673631771) (lf 35738221977629) (lf 1958119) (lf 105562780467216)) (node (lf 106113677893785) (lf 106115624304816) (lf 68726792364093) (lf 125357211287616))) (node (node (lf 9740061023700435124228) (lf 11879686309) (lf 52232641372183) (lf 3326251)) (node (lf 117108257235077) (lf 29140480991253) (lf 8707908163813707907236) (lf 3293535)) (node (lf 51129505521685) (lf 106115557138605) (lf 1007715) (lf 126454038577176)) (node (lf 55528894275589) (lf 1630279) (lf 3195139) (lf 55528894275589))) (node (node (lf 25840603766799) (lf 7449468967) (lf 1794139) (lf 3178813)) (node (lf 47832447000599) (lf 30239992635415) (lf 1071984270166999206) (lf 3244397)) (node (lf 34636696838159) (lf 35738356146207) (lf 16712114405) (lf 98966650126366)) (node (lf 56627600613383) (lf 14631420108) (lf 3244301) (lf 56627600613383)))) (node (node (node (lf 4630814725) (lf 26940786663433) (lf 14027448519) (lf 3326235)) (node (lf 1543675923) (lf 11215908654132681342992) (lf 14832803997) (lf 3260743)) (node (lf 1261021641035644936) (lf 12819341499) (lf 1639370194458083372) (lf 3309947)) (node (lf 10625612834976808796184) (lf 7084410014100092207262) (lf 16980599003) (lf 116560312827956))) (node (node (lf 11208302727) (lf 1532077) (lf 51132995510293) (lf 3260711)) (node (lf 46730922074117) (lf 3691421747) (lf 194620404039779) (lf 3473751)) (node (lf 10404369013426501148690) (lf 68723570810925) (lf 16040714415) (lf 125353990062096)) (node (lf 12953329821) (lf 106115489988768) (lf 1139548161054572732) (lf 1753174))) (node (node (lf 92919001325701) (lf 12684992677) (lf 118761685926086) (lf 3244337)) (node (lf 6641530511650192507012) (lf 1387137825643986964) (lf 1892455) (lf 3162467)) (node (lf 85835946946058649289785356) (lf 139101174472877) (lf 2056437) (lf 92369446043676)) (node (lf 125905692598437) (lf 127008023109831) (lf 3293443) (lf 125905692598437))) (node (node (lf 113810124972175) (lf 11879702695) (lf 12765696389844770185242) (lf 3326269)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 1908841) (lf 3244399)) (node (lf 86441664369572614550798358) (lf 11732417495893935505438) (lf 16980549845) (lf 116558836432926)) (node (lf 10847144912192706764806) (lf 5167947789) (lf 3522833) (lf 10847144912192706764806))))) (node (node (node (node (lf 141838207991812) (lf 100616656707719) (lf 14832738501) (lf 3277077)) (node (lf 26940249612297) (lf 16040452263) (lf 51133398294557) (lf 3350935)) (node (lf 100615582834823) (lf 100617260679318) (lf 15638257893) (lf 3359091)) (node (lf 1318945) (lf 106115691372719) (lf 2039929) (lf 138549069316126))) (node (node (lf 13221601413) (lf 97318121824421) (lf 184723389923404) (lf 3244321)) (node (lf 14161191059) (lf 12953460911) (lf 9298154428528259072156) (lf 3260747)) (node (lf 119307817394325) (lf 1548349) (lf 16980484301) (lf 3309953)) (node (lf 10805829789) (lf 35738221944865) (lf 8389615709) (lf 1490998))) (node (node (lf 13356032135) (lf 4094042157) (lf 9003002018649834406084) (lf 3457321)) (node (lf 83417800140907063963435012) (lf 11289668611578937106450) (lf 59930162274341) (lf 3195229)) (node (lf 981886983952629915) (lf 95509714816837451367415836) (lf 16040960177) (lf 98966247473176)) (node (lf 1351717) (lf 1459212463857246212) (lf 2048190) (lf 117661971955796))) (node (node (lf 9887797121270329483268) (lf 8707709976289488437388) (lf 14564384981) (lf 3506485)) (node (lf 30238247673875) (lf 1098981675319574676) (lf 13208337187768711561254) (lf 3391845)) (node (lf 8117414155484147122316) (lf 9298023808194401632412) (lf 2056403) (lf 116558702215196)) (node (lf 125906229436549) (lf 647245) (lf 3547567) (lf 125906229436549)))) (node (node (node (lf 9798992004) (lf 127005875298439) (lf 5436465223) (lf 3293463)) (node (lf 82209907429036952849072140) (lf 35737416622121) (lf 12839492372788972978204) (lf 3227973)) (node (lf 118209782145159) (lf 4228358203) (lf 15638241449) (lf 3375481)) (node (lf 18144022437905) (lf 12953575599) (lf 16712007896) (lf 1376296))) (node (node (lf 4764803079) (lf 1044931881915957384) (lf 14430150867) (lf 3227941)) (node (lf 1220629) (lf 11879686313) (lf 14765719760) (lf 3342673)) (node (lf 972865490711117960) (lf 68723570860085) (lf 1135037413527748780) (lf 86871082516496)) (node (lf 10805829777) (lf 11806208975238779502624) (lf 8389501021) (lf 126456051843126))) (node (node (lf 22541666164741) (lf 4094009357) (lf 9003002017000365523092) (lf 3244331)) (node (lf 99516339658901) (lf 12550856883) (lf 13134568226422339960868) (lf 3342685)) (node (lf 51129237069845) (lf 103916399665309) (lf 130857723101360) (lf 116558433779736)) (node (lf 55528894308389) (lf 125908377182341) (lf 25770819648) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 7449485359) (lf 14564368537) (lf 3473719)) (node (lf 47830836387863) (lf 1499191) (lf 128108608413863) (lf 3408231)) (node (lf 52229017165847) (lf 35738356244511) (lf 1728691) (lf 136349911810076)) (node (lf 56628003282983) (lf 1695949) (lf 3227913) (lf 56628003282983)))) (node (node (node (lf 4630618117) (lf 1384489) (lf 5302181903) (lf 3490073)) (node (lf 7674638256168252850312) (lf 26941055115281) (lf 139103053766869) (lf 3162439)) (node (lf 18143619768341) (lf 4228341787) (lf 1941613) (lf 3539321)) (node (lf 35736342732825) (lf 12819292335) (lf 8255135803) (lf 100067638165556))) (node (node (lf 4765048839) (lf 483375) (lf 14698569875) (lf 3162407)) (node (lf 46732801122323) (lf 12953460905) (lf 120960776274080) (lf 3490133)) (node (lf 50029859676187) (lf 68723839311925) (lf 16040911023) (lf 1179664)) (node (lf 10805813401) (lf 106115624304800) (lf 14020088513050138345532) (lf 126456722931776))) (node (node (lf 92918464454791) (lf 12685025453) (lf 188022797295686) (lf 3522861)) (node (lf 117110136316053) (lf 33538661720085) (lf 9003056068993060733092) (lf 3318163)) (node (lf 51131384602653) (lf 106115557138589) (lf 1007667) (lf 136349643374616)) (node (lf 10773348923201055662084) (lf 56630687948871) (lf 3227907) (lf 10773348923201055662084))) (node (node (lf 25840603750407) (lf 7449600047) (lf 6376104027) (lf 3244349)) (node (lf 47830836371475) (lf 34638307581975) (lf 1044962122311188646) (lf 3309933)) (node (lf 52228882882575) (lf 34638576148511) (lf 16712114389) (lf 100066161770526)) (node (lf 56628540203047) (lf 5436448837) (lf 3211535) (lf 56628540203047)))) (node (node (node (lf 10000343173) (lf 10920940892388331929636) (lf 16040730831) (lf 3522845)) (node (lf 3422724115) (lf 106114751783081) (lf 16980353229) (lf 3342663)) (node (lf 1261025489527685128) (lf 16845873339) (lf 1639378441399271468) (lf 3342715)) (node (lf 10625612834976808796176) (lf 1581121) (lf 2056411) (lf 125356405981236))) (node (node (lf 13355786375) (lf 1532079) (lf 186923151433796) (lf 3309863)) (node (lf 46732801155093) (lf 3959857203) (lf 15504023779) (lf 3490135)) (node (lf 102815008792731) (lf 68723570810909) (lf 16040911055) (lf 136349106503696)) (node (lf 10805780625) (lf 1613893) (lf 1139548160517701820) (lf 1867876))) (node (node (lf 92919001391241) (lf 11611185293) (lf 118761685926038) (lf 3309875)) (node (lf 7822122132367603810436) (lf 11363464594523139899412) (lf 57731273252903) (lf 3195235)) (node (lf 85837127663781805736280076) (lf 103915996946589) (lf 2007267) (lf 98966515908636)) (node (lf 99517145063557) (lf 127008023044231) (lf 3318163) (lf 99517145063557))) (node (node (lf 927837190414786694) (lf 12819243183) (lf 14832853147) (lf 3211583)) (node (lf 47832446984199) (lf 1396149973036613654) (lf 66527500755045) (lf 3260783)) (node (lf 86441664369572614550798350) (lf 11732412989545260630046) (lf 16980549813) (lf 117658348077086)) (node (lf 10847144912193109417990) (lf 7315628109) (lf 3490067) (lf 10847144912193109417990))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8e171856305d9 0xb8a3eac2c90609 0x5823ebc0d903be 0x9023ecc25d04be) (w 0x1b9a3edc385071e 0x15742df46e78e46 0x2fc16d45bf8b82 0x1aea3eec2bd0b83)) (q (w 0x1c9433546bb8e4a 0x1c8639187208fbf 0xe5c2e282870615 0x16fc1a983650482) (w 0x13542af84da8fc3 0x1fe145807e89ab 0x46a26dc56d09e9 0x159c2e147e381ea))) (q (q (w 0x148401583d28fcb 0x16742dc84470896 0x18423f3c4310afa 0x1fae22c87e98d76) (w 0x112622885610891 0x3f4228c2bd05f5 0x1fbe2cd85b88fdb 0x2e416d47f18afa)) (q (w 0x18f6380863c8fe7 0x1fd63dc81b10f0d 0xe0e1c1838d0481 0x1f0a1c6c4bb09c5) (w 0x166c2de47f788e2 0x1fe23fdc3590ff3 0x156a3fec3590afe 0x16f2383c5e90e0e)))) (q (q (q (w 0x9023ffc59b06c2 0x11bc3dd48018736 0x2016217845e9007 0x1af2403c3910b8d) (w 0x198235ec6f10e0a 0x14d42e248098fbe 0x20361cc83049017 0x4f2407c7230d65)) (q (w 0x20343d24811846e 0x20562b9858c9027 0x1d9a40bc59b0b75 0x90240cc75f01ae) (w 0xadc1de481b8556 0x19ae33582f8903b 0x16fa40fc2bd05b9 0x177c30748218a42))) (q (q (w 0x15fc2be879c8bbf 0x194c36b86a88c1f 0xc1a411c23907da 0x15e43cd4825840e) (w 0xb8a414c7c3104f 0xd642de482b83b6 0xe441dd482d8afe 0x178c32a41ab8356)) (q (w 0x1c8c38846558472 0xe440c2482f8cc6 0x20ce2ac84cc9063 0x20d61b1857f0b79) (w 0x1e72305c70d0c15 0x34640c80cf01a2 0x198a3cec2550481 0x1b6c33348198e46))))) (q (q (q (q (w 0x1c1435a48378d6e 0x20e626684430dd2 0x90241dc59b1069 0x1b6c35b483d8726) (w 0x20fe0e087988d6f 0x1c42420c5170b7d 0x21162218843901e 0xc1a376c7250dd9)) (q (w 0x194c11c48478ade 0x212625188348ca7 0x1f863f085630b71 0x50e21b81430901) (w 0x20c221bc2b70775 0x15742e348318362 0x168e2d185709097 0x175a426c59b0b85))) (q (q (w 0x1c327884f8e1a 0xd441b0824090a3 0x1c42786a490a7 0x74110484f87da) (w 0x215e38686a490ab 0x162a42cc2c905d1 0xaf417c485b8aee 0x1be037809290bb)) (q (w 0x24e1a983650481 0x178242fc1cf0999 0x1acc21f45e18bc6 0x1b6c35f45e38bca) (w 0x87a430c6710d7f 0xb3c1204863839e 0x219e1c083b690cb 0x1342434c5730b15)))) (q (q (q (w 0x14ac1fa44d18a46 0x21ae2a8854d083a 0x96e2a8825b0a95 0x21b62c5855d0b85) (w 0x152e2a5825b0a5d 0xbf2437c5a10481 0x179c30c486190c2 0xeec1ad83828c33)) (q (w 0x1d7a438c1a5077a 0x15e42c548738176 0x17642eb800690eb 0x17662f4866a8baf) (w 0x15342a884050a5d 0x168e21985a28bd3 0x1922335c2c905c9 0x179c33946498bce))) (q (q (w 0x81610282408ce7 0x19a243bc0bf103d 0x214411c45e78bce 0x21460f2866a8cd3) (w 0xbe2327c64f0471 0x1a941f648798ab2 0x21ee1a482408d4b 0xd3e1af834f0481)) (q (w 0x1c8c309487d8ec6 0x2ec3b246638cc6 0x220612e82e690ff 0x21ca441c0bf05b9) (w 0x14b42694873817e 0x221640786128a5b 0x17462e985d1000d 0x174e2f286b30881)))))) (q (q (q (q (q (w 0x191a2f2c6bb0cc1 0x185630a86478e0a 0x116a359c7e908b5 0xe2c2e247e990c2) (w 0x1104442811a90c3 0x22164428440910f 0xbfa078c0f1023d 0x166c2e2488986e6)) (q (w 0x22361b582fe9117 0x135a447c0ef0eed 0x1b404a43cf879e 0x224e077877a9123) (w 0x113a04ac2b50129 0xe542e5444f815e 0x1e94104878c912b 0x22660578440912f))) (q (q (w 0x225244dc2850121 0xcfc3b148958b42 0x21ee1aa887a913b 0xb6a12ec25d06cd) (w 0x13bc43648099012 0xefc22444ef89e2 0x13c6324821e8893 0x21b616e85590995)) (q (w 0x10162a884050a99 0x21ea44fc2850101 0x22861dd83b7054a 0x1632451c48d0881) (w 0x14342c548a588da 0x22a6234858c914f 0x208a455c2a70775 0x229209bc135026e)))) (q (q (q (w 0x14242c548ad8aee 0x2c0048112915f 0x22a62bc88a89163 0xedc12b834b0481) (w 0x10cc22e48b38776 0xef412a82e2916b 0x22e61c585c6916f 0xb9a45dc0510e6d)) (q (w 0xd6c12048bd815e 0xacc120434b8696 0x5a424a8148917f 0xacc1de48c182c2) (w 0x3bc40987789187 0x6f41de481381c6 0x1140238306918b 0x2326284858e918f))) (q (q (w 0x4b2465c4bf09e9 0x8417448cd807a 0xd2a467c0d3025e 0x23461dd83bd070e) (w 0xa9c120834b10cd 0x21ea433c8d10566 0xd5446148d3854e 0x1bc638286f09187)) (q (w 0x84a46ac4290969 0xc0c182827d020e 0x1714276830291af 0x16bc26744ed8716) (w 0x1ba638286e88b5f 0x1c16096801f0255 0xba4173831d04b9 0x236613e83ba84bb))))) (q (q (q (q (w 0xef41c08387117d 0x1aec38748bf876e 0x237609f832491b7 0x201246fc38b0605) (w 0x84171480588ce 0x140c3e048e1803e 0x16ee29085ba91c7 0x1e72472c46b0259)) (q (w 0xbb4165827f84fe 0x22aa176c3bd05ce 0x15b4172479d8fb6 0x14d427d48ab8abe) (w 0x14d42e148e7897e 0x157c2b682e891d3 0x17862f0800691d7 0x23661c388d90605))) (q (q (w 0xc1a430c55d10c1 0xe1c43d48ed841e 0x20f2477c3bd0776 0x79c174483d872e) (w 0xa1c18148f18b06 0x166c1cb85c511e7 0x1f54141830691eb 0x12ec27248f78592)) (q (w 0x220644082e891f3 0x1a2247dc31f0ae1 0x9f418446898d16 0x23fe41e87d491fb) (w 0x1f52480c4bb09cd 0x23d442949038716 0x21bc2e248f58592 0x241e2bc858c920b)))) (q (q (q (w 0x242601e80410121 0x242e006800901bd 0x902486c0430605 0x228a487c35d069a) (w 0x8fc1b449118186 0x23f41dd423f8476 0xa9c4874369870e 0x244e011844c91fb)) (q (w 0x188a48ac3890611 0x14ec43746238d16 0xfd248bc5c90b8e 0x246e2e189198b3e) (w 0x164417d836b0b8d 0x215c347491d8aae 0x203242bc3c907da 0x245a48fc2c9020a))) (q (q (w 0x200629a88951002 0x22563c380fd0f61 0x234e47788d3117d 0x23be2dc856509b1) (w 0x21bc12083950b8d 0xd6417683b69243 0x9412f81e885db 0x1fe211807e804b)) (q (w 0x19aa44fc041113d 0x15e442c49238af2 0x1ffe2bf87fe90b3 0xf3a296c57b0a59) (w 0x3f444443cf8b02 0x23be2bd88ee8b03 0x1f82409c0f51025 0x177400347e18b36))))))) (q (q (q (q (q (q (w 0x17562ea80068bbb 0x28a003c5db000d 0x180405145db8bfe 0x17fe32582388147) (w 0x8e2300c64d0471 0x195c12942398ca2 0x9ee32c827a84a7 0xfb2163c65f058d)) (q (w 0x1a8c1f6464b8d42 0x194635383ec8c9b 0xfb232bc6a907d9 0x1ab420043ed8d56) (w 0x1966360847c8803 0x12f223ec6c308f9 0x1b9425e465f8dc2 0x1a8e36f84bc8d43))) (q (q (w 0x12f2353c6e30979 0x1c242ad44bd8dba 0x156e385855a8d53 0x1662355c71f0b31) (w 0x1c9432c45998e3a 0x11f6391847c8cb3 0x185a354c7230d51 0x1b6c31046178db6)) (q (w 0x176e36d85da8c43 0x17f230fc68b0c3d 0x1a2c05145fd8d16 0x94e34582528147) (w 0x18da13dc68b04f5 0x1c6434b46378e32 0x17fe38c85fe8d17 0x12f2325c7190c95)))) (q (q (q (w 0x1c6c31644bd8e32 0x1a5e38d86c68c5b 0x18022eac71b0ba9 0x1c6c32646018e36) (w 0x1a8e38d86a28c9b 0x18122f7c70d0bdd 0x1c3431746058e1a 0x18ee386863a8c5f)) (q (w 0x1a6a347c70d0d1d 0x1c3432f469b8e1a 0x18c638086308cbf 0x1a42356c7010dfd) (w 0x1c0434e46918e02 0x1e38080068d3b 0x194211cc7010471 0x1b5c30446518e02))) (q (q (w 0x1a4e36b86928c13 0x1b52360c6d70d99 0x1b5c2ee46c38dae 0x195e36b86568bbb) (w 0x17ea342c6870d09 0x1a1c31a45fb8d0e 0x1876343861c8c6b 0x17c2320c6870c81)) (q (w 0x1a1c33e45f18d0e 0x18a634386288cfb 0xb721f8c3f10fcd 0x73c43646878ab2) (w 0x1b3629c83f48d8f 0x1b560838103001d 0xb6236bc1cf099d 0x1dc236dc1cf1066))))) (q (q (q (q (w 0x1efa36ec335066e 0xafc33446df8a0a 0x1b9c36d46e18582 0x3f417d46db9032) (w 0x82427b46e386e6 0xb2c29283668dcb 0x23ac17182e909a6 0xd9e28781e10b06)) (q (w 0x162237fc82f05b5 0x208a380c0c3108a 0x132c266824907f6 0x142c29a854c8e13) (w 0x171c144839c8e17 0x195a1cec59b109a 0xba2386c4ab0952 0x1c6e164871983be))) (q (q (w 0x1e9a38ec429095d 0x1fb238fc77b06e6 0x1c8e1b982bd1012 0x1c9629a820909e9) (w 0x23f43f3c38f0775 0xc1a417c3b7121e 0x940b448339212 0x203c221484585c6)) (q (w 0x7bc0fa866890db 0x23f62cd85c691d7 0xb9c014826103d1 0x16fc2de856905ca) (w 0xac4152824083d3 0xac60f988f8854b 0x19a2484c2cb11b9 0xa9439949258586)))) (q (q (q (w 0x1cce16282fa854b 0x120c42040e781ce 0xe2c1c887769083 0x2cc072811a924f) (w 0x24a6261870681cb 0x139a495c39111f9 0x7c417e492d83e6 0x24c61c883b8925f)) (q (w 0x47a499c3890765 0x1cba075c04d01d6 0xbea49ac1b9034a 0x8e4341493781da) (w 0x24e6187868386fa 0x23f249dc529102d 0x1bcc28f493d8732 0x17fc32d493f8c96))) (q (q (w 0x92428f4941853a 0xf1c2f086949287 0xb2417343c78036 0x251e29a884c928b) (w 0xd5448b49498f5e 0xeca4a5c38b076a 0xbfa4a6c92706ae 0x178a4a7c26d04d6)) (q (w 0xd427345e38782 0x254e49e877892a3 0x2556137826b11f1 0x255e02780bd0241) (w 0x162426586e90e25 0x21ec17149598976 0x257620c84e292b7 0x257e1ac83570ee1)))))) (q (q (q (q (q (w 0x25862bf83591289 0x16224a8c03312a1 0x1c542c449638e22 0x186438b49658c2e) (w 0x222a4b3c589023e 0xdac17c49698a6a 0x25b618c837c92d7 0x5fa4b7c5350aa1)) (q (w 0xd6433549718276 0xb2418349738afe 0xfe41ff84ce92eb 0x25e6164830292ef) (w 0x25ee17585690b79 0x13221e3c43d078d 0x15fc4bd497d87fe 0x25fe29a85c892f7))) (q (q (w 0x25424c0c9270609 0xcac0ae49838976 0x3c602680f0930b 0x46a4c3c0190441) (w 0x185411249898c2e 0x14d427c498b8242 0x263641d87b889f3 0x57a4c7c2a70481)) (q (w 0x16442e5499180ce 0x265629c884c9327 0x1c4e2c486f10e25 0xd862bf83611275) (w 0xee249dc1eb0615 0x69448b89978566 0xa5432949998722 0x83427a499b851e)))) (q (q (q (w 0xacc48b499d8a6e 0x245a4a5c38b1296 0x20f42e3499f8fb6 0x268e2cd83611343) (w 0x16da4d2c1eb0441 0x91412384cb0aaa 0x269e39086e70492 0xacc15387db1209)) (q (w 0xac420a84e6854f 0x24160f984bb0a02 0x112c226840707a5 0x21341448920889b) (w 0x26ae1b089a991fa 0x3ac07289570bad 0xd3c1cd891681d7 0x176432149ad86be))) (q (q (w 0x25ee1b1897a8bb3 0x88c30ac615023d 0x26c61098306935f 0x1f6a4c7c2b3131d) (w 0x15042e4436186c2 0x38c1ea84649367 0x26de06d800e936b 0x5824dcc2b90779)) (q (w 0x26da4ddc2eb004a 0x14e42a549b7819a 0x149c25287f08a97 0x14ec1cd85c4894b) (w 0x26fe20483d2937b 0x27061b881f705f1 0xc0a4e1c3970605 0x142c39249c58402))))) (q (q (q (q (w 0x222607688888e4b 0x11161e280bd0889 0x13be27984ef09e9 0x13ac4e3c42107c5) (w 0x2726054814889d7 0x272e003860d0201 0x22de3ed8355116d 0x16e2176c57f05d9)) (q (w 0x20ba4e6c57b0a42 0x11c42c6482f8716 0xe2c1b488b2939f 0x22ce29a82a686d3) (w 0x205a4e8c5750b19 0x14ec48783b50a8e 0x14a42df49d39116 0x16e02d812e93ab))) (q (q (w 0x1186084884708c1 0xeda423c43508bd 0x276646189d78fb6 0x13ca4edc0fd08b1) (w 0x1a341e449dd8a6a 0x1fc2e549df8ba2 0x794269407f8ad2 0xa2447949e18a4a)) (q (w 0x278e065800e91e7 0x2436164890d0fa9 0x84a1b0c36113a5 0xc1447989d38086) (w 0x27961c5886111be 0x139a453c575114d 0xa041a546bd8d7a 0x6941c883b70b92)))) (q (q (q (w 0x23cc437487190e2 0x279e41e85c90b8e 0x21424f4c7fd0f29 0x364478485186be) (w 0x278e06c89e293d7 0xbec07381f71249 0x11dc220492585fe 0x27be07a845a93db)) (q (w 0xef41db832104fd 0x27c63ef870e84ff 0x199a4f9c2bd05b5 0x27d616d89899312) (w 0x112e223802b0895 0x46a4fbc1c10961 0x20dc16d49f98172 0x27f629d85c893f7))) (q (q (w 0x27fe2e4828b0309 0x1aec500c70f0b11 0x281629d85c29407 0xb8a503c42d0965) (w 0x14e42e44a0983c2 0x16ee2bd85ba9417 0xb6a13fc27f05c5 0x11bc2584a0d8186)) (q (w 0x280c4f74a0f8382 0x284e2cd88489423 0xb6a50ac59b1379 0x24da50bc7070cc2) (w 0x17c0944937857a 0x11422f41a98352 0x12fc4ee4a1988ba 0x286e0d384b093bb)))))))) (q (q (q (q (q (q (q (w 0x157c277c53509dd 0x162a50ec5090b16 0x28862bc8a1f8a26 0x12c22a3c5470771) (w 0x12642584a23893a 0x15ec29087ee944b 0x141628285888af7 0x1fbe46187db0775)) (q (w 0x1202421c8430b11 0x70425a4a278b3e 0x28ae289858e9453 0x16ea219c4331431) (w 0x1fca2ddc59b06c6 0x85c28a47f3857a 0x28be1f1845c945b 0x28c60da80cf02c5))) (q (q (w 0x22e2519c1eb0445 0x149426a4a358b36 0x28e62b485c6946f 0xc2251dc399101a) (w 0x15f42234a3d8716 0x126c3f844478936 0x28fe10483068fe3 0x290606b858505d1)) (q (w 0x118601e803f08c1 0xba2521c2bb05b5 0x29162c181e10192 0x152a523c3990615) (w 0x24222a5c3ef0852 0x2743344395872a 0xbe44e082fd06da 0x78416582e49213)))) (q (q (q (w 0x206e14f881a9383 0xffe1ff847707d9 0x2fc3b188350f31 0xd8c3b14a498176) (w 0x24c60d889309497 0x293605b80c50bc1 0x902527c83d1115 0x16f42dc8263063a)) (q (w 0x27e60c489f894a3 0x272a370c6e105b5 0xb8415e82c1003a 0x118a529c43d05b6) (w 0x75a231c10908d6 0x177431780ff125e 0x116a52ac6530c9e 0x19cc35d82fd006e))) (q (q (w 0x295e07f87170e1e 0x166252cc40f07b5 0x259408d4a5b8cae 0x297606988f092cb) (w 0x273a52fc3871389 0x36c38c49cf8af2 0x220447f47198b0a 0x13b6276821294c3)) (q (w 0x298e0ef801f0459 0x299610380a90225 0x270a465c20d1195 0x38c4b249c3841a) (w 0x10b40df809694cf 0x29a64218440812f 0xe72096c4610259 0xdac47e446186a2))))) (q (q (q (q (w 0x29b63ef8a0094d7 0x27c62c489f105f9 0xf42537c5310b91 0x7041dd44098812) (w 0x230c3ce887a94e3 0xe2c21b479d93b2 0x41c02c812893b3 0x29d6167830294e7)) (q (w 0x258a224c0af0891 0x14ec48749639032 0x20de41b8440921f 0x2102277c50909dd) (w 0xdac4b44509864e 0x170c29a83e29083 0x205a53bc8b50866 0x13fc4804a798ae6))) (q (q (w 0x260e27f89829203 0x28c2428c58310a1 0x160c4e04a3186ae 0xfc624b83f09383) (w 0x7a224bc4ff12b1 0x6d443341e98afe 0xda60de836892b3 0xac2522c2cd1489)) (q (w 0x12242f142b18a02 0xd862bf83608bc7 0x1e3a42fc4bb10bd 0x22ec3a64a7b91c6) (w 0x157429f85c294fb 0x1bfe37f858894ff 0xc3c04e89510cd1 0x87c16e82d904da)))) (q (q (q (w 0x19242f3885d05fa 0x19a60f982bd0ce6 0x19a410f824705b1 0x7cc15e86490bce) (w 0x9dc2ec821e8cd3 0xac40f9850112aa 0x254404e85dc8bb3 0xb7426682fd0036)) (q (w 0x190c40c86e70fbe 0x73c25d82bd0c8a 0xb72321c1f30a02 0xaf42f386690026) (w 0x250c2c9855a8c8b 0x1334265870907f6 0x88410f86450dd6 0x194c2ff86f30c86))) (q (q (w 0x12ec0f98501120a 0x164e0e782bd0bb2 0x156a2ecc5970ab5 0x17641fd893f0b2a) (w 0x133426582490b26 0x87c48286450dd6 0x12ec0f985010442 0x156e37e85328493)) (q (w 0x1d8a2c9c1d505b9 0x144c43445d98946 0x191635d84588c87 0x46a334c4730961) (w 0xc4417c46eb8fd6 0x21e427246f3861e 0x1c2607a811c8dfb 0x1fae249849f07e9)))))) (q (q (q (q (q (w 0x14ec1318a51122d 0x21a63fc85b9109a 0x21e62cd89950fd6 0x1d643d8891f0f0d) (w 0xf5c42749518f46 0x116422b80e914a3 0x193436884ac9503 0xfb4242843e9507)) (q (w 0x2a1e2f089df150b 0x2a2607c82c505f9 0x2a2e2e88603018d 0x16a546c24503b1) (w 0x1914387405b81a6 0x1162322c0f50a0a 0x3fc5454a039406 0x12ca547c0f501f2))) (q (q (w 0x111a548c42b0942 0x82446f4a9388ce 0x2a5e37386c6952b 0x162438b87110bce) (w 0x12a422c4a99817e 0x1a7c1ed4a9b81de 0x2f454fc5e1153b 0x39408f811b005e)) (q (w 0x2f41e184429543 0xf6c34c864d0baa 0x5c417f80e7006e 0x203c35d89ef1542) (w 0x1c3c25486730c32 0x162450187170e22 0xafc2e043c381de 0x3bc0c8811e8b83)))) (q (q (q (w 0x2a8e03c817e9543 0x147a552ca4d07d9 0x12ec42f84cb07f6 0x9e44b8485f839e) (w 0x17742eb86530c36 0x25c62e885ea84f3 0x2a9e0eb85dd0c65 0x296a554c575143d)) (q (w 0x203c354844108f2 0x23161a588c494b7 0x1bb417e855909c9 0x2aae38b870f0ce6) (w 0xe443a487ed0e89 0x117a556c36b0716 0xb7221ac4350216 0x243c4454aaf839e))) (q (q (w 0x8bc010822a921f 0x99413181688043 0xb6c00c8aa684cb 0x2745454ab185b2) (w 0xc1410088649567 0x20f42e548658612 0x283619a8a0c956b 0x2ade15e80f505f5)) (q (w 0xf822e9c5d30e21 0x29b43f6403f807e 0x2aee28384f49573 0x2af6352869b07b5) (w 0x13c628284f10e2d 0xbfa55fc1f310b9 0x47a560c1f301da 0x7cc1114ac3831e))))) (q (q (q (q (w 0xc0c4e98304958b 0x233602188cc93a7 0x12ca563c32705d5 0x10bc5494ac9893a) (w 0x240422a82fe9527 0x92c12884ca9597 0x2b3e2b18302959b 0x2b4615f82c111d5)) (q (w 0x116a4b8c97100a5 0x171a569c3d901fe 0x236c22b4ad58732 0x2b2c32248db8b12) (w 0x1bb438b867303e6 0x71c17046458e1e 0x2b6615f82d895af 0x2b6e0e582950449))) (q (q (w 0x2b7607480b30239 0x7460e883c50999 0x7d456fc3d91201 0x193c0f885d683eb) (w 0x3a407985e095c3 0x2b961b585c895c7 0x1782573c02f13dd 0xc5c09c4ae9806e)) (q (w 0x2bae1c483ba8273 0x1392576c55509c9 0x24ea577c27104ee 0x192416c821f0576) (w 0x3cc08e4af18bce 0xdc1114af3809a 0x2bde1ed802f15eb 0x280c22b80351565)))) (q (q (q (w 0x2be62c4870f0d76 0x2bee0c880ef12c9 0x10fa57ec41308b5 0xf6422d4aff93be) (w 0x10fa580cae30bc2 0x1a541f683c908ee 0x10414282129607 0x69c5238399030a)) (q (w 0x1db450987d2850b 0xf1c18d8658960b 0x147c2cb84c90e0e 0x2c0437c84bb1502) (w 0xf1e35d80b3017a 0x165e1e0897d087d 0x2b6c11183c711d5 0x2f435d84590232))) (q (q (w 0x291c3ad43c78166 0x15fc43c497d8ec2 0x240420a8532960f 0x250c24b821911f2) (w 0x8664aa86f90e06 0x1c3c37686bb1602 0x12ec2cb80b3017a 0x1624388880f0dce)) (q (w 0x250e251897a9203 0x25ee34a83c91509 0x1564542c53309c9 0xd8e1b187f89613) (w 0x257654083d712b9 0x281a585c1a70cd1 0x25743524b0d835e 0x257637686bb0bae))))))) (q (q (q (q (q (q (w 0x2c3e32886cb091d 0x2b8c4f686cf091d 0x1c3c35d845b08ae 0x203c220844307f2) (w 0xfac2474b118e22 0x1a7c3678af71627 0x2c5e41d8764962b 0x1c5c30c8121032e)) (q (w 0x1c4440784410906 0x6bc25b4b198b12 0x1f1458c88bb085a 0x11cc22084830b9a) (w 0x10ec08a858708a6 0x1c444078afb0ef6 0x17c402a4b198b12 0x17343ca4b1b87da))) (q (q (w 0x2c7e4d18794963b 0x2c6658c878b0b9a 0xe64366c6cd0b91 0x173454889430f62) (w 0x2c8e49e87709643 0x2c862e68b210ec2 0x2c843ad89430f0d 0x125c0c381c70b9a)) (q (w 0x8d4188851f075e 0x11ec38382c7062a 0x1c5c3248689078e 0x2c0437c85dd015e) (w 0x17344ae8a9b08ea 0x1bb40fa80b30176 0x1b9c2cb8b19017a 0xb4425d8711101e)))) (q (q (q (w 0xc562c4870f0d76 0x2c6418a85cd1201 0x116c0268af4862b 0xeba1e3cae30bc2) (w 0x7fc11b8271068e 0x45c08c8adb0446 0x116c20983da84e3 0x18e41388459068f)) (q (w 0x2ec2eb85d50cee 0x2f405983c70d3e 0x116c2098af684e3 0x1734138467788b2) (w 0xf1c34f867701e6 0x1aec38b86490d12 0x2cc05e85890e1e 0x250c3e9427185a2))) (q (q (w 0xe642e446778eda 0x1ec43c389018a6a 0x1d6c1cc896895eb 0x19dc57a89430ec2) (w 0x4640778221038e 0x1c5c3248a030cef 0x2c8605d80af0b12 0x2c841a380af0ced)) (q (w 0x175434f863903fe 0x1aec38b86490bc2 0x2f405d85890e1e 0x47a1a3c28f0166) (w 0xd1c079804d075a 0x9c42c487170c32 0x9c658c83150b9a 0x2ec3ae8a131639))))) (q (q (q (q (w 0x9c61388b19062b 0x2af40f98a89109d 0x27b41fc83c515ce 0x19cc22084430e12) (w 0x1c4440787170c32 0x3d422c89ef0826 0xd1e2c4870f0d76 0xac42eb83710ab5)) (q (w 0x1c3c37681f50c8a 0x2f42098a9e8ab7 0xe8c11146778166 0x3c40f8804d05fe) (w 0x2f4059855b0cee 0x192430c8673068e 0x11644f784130e2e 0x162438786bb01ea))) (q (q (w 0x66c5738b1a81e3 0x1c244f683f9078a 0x104c22084430fc6 0xc5407a845913de) (w 0x1c44407870f0d76 0x3c42c487170c32 0xa3451940f184e2 0x257c49983890612)) (q (w 0x9c63d887b90f0e 0x1d8a184c3591495 0x291a18ac7611206 0x6941384389934a) (w 0x9c63dc87870ee2 0x1fec1d1c9530f49 0xd640f4455b8afe 0x1fee48187a683d3)))) (q (q (q (w 0x280c07180f10f66 0x89413581fe9267 0xd3c17149538442 0x1cd6503873492bf) (w 0x25844b9802901bd 0x1cd4247814b0f4e 0xa6241843b0b4a 0x61c22084830e69)) (q (w 0x44c02188de81bf 0x28c15d87a71206 0x114c0cf816b02da 0x228c3e240a38136) (w 0x1b1401480df0146 0x61c1f6864b0c52 0x116c4b280510826 0x257404d80e915ba))) (q (q (w 0x3c408a844113da 0x24cc35d87170c32 0x74438786ed03ea 0x203c37384bb0b2e) (w 0x1d82014c5890e22 0xc244a2809b9426 0x2a441fa40a38afe 0x69c1cc85c90a72)) (q (w 0x11d43d287630ef2 0x7ac29988f881bf 0x5b638786ed11be 0xa3415280510449) (w 0x6f42db83b9098e 0x5b43b087b106ae 0x8dc05180df124e 0xaec1638311061a)))))) (q (q (q (q (q (w 0x11ec37d843f0e0e 0x17741f58a9b08ee 0x2ec059895d0baa 0x7442cb8029015e) (w 0x3c416884bb03ea 0x1b9c40787170c92 0x1bb435d87110e42 0xa649985890e1e)) (q (w 0x1b14051c4130c95 0xfe44f6848f1622 0x1c4440784410886 0x1784026811c82db) (w 0x141ed41d195c6 0x2b8c0e8869908b6 0x156a184c3ed0c9a 0x38c3fd430d8956))) (q (q (w 0x1c3c35d841308b6 0xfe41e287b30612 0x1864220844313da 0x1aec388880f0e2e) (w 0x882184c5890e1e 0x13422d8475806e 0x4644a9473581e6 0x19dc2ea845b0c72)) (q (w 0x1aec38b86490e6a 0x257605980bd0e1e 0x279a4b9c0f10f65 0x1e9c16482e306aa) (w 0xc244ae80af038e 0x24cc01489730b12 0x2a6c1be402981e2 0x9dc1f682c30cfe)))) (q (q (q (w 0x2c042cb82fd0baa 0x7cc0fa86450562 0x203c38b86730976 0x104c37687110dce) (w 0x1aec07a845913de 0x2cc05e85890e1e 0x9b43414309868e 0xb0c11181cb0786)) (q (w 0x295c026873505fe 0x19cc184867703e2 0x104c1a387170c92 0x1aec07a845913de) (w 0x3c401485890e1e 0x1e344a5878a8053 0x176a184c02901e2 0xb140ca818f0272))) (q (q (w 0x17c42f0805501ce 0xf1457383ed0c3a 0x1f8c38489ed07f2 0x27bc20984410886) (w 0x902073c0f508b2 0x194c121886f11ba 0xa0429888f903ee 0xb0c1c883b90b92)) (q (w 0x1dcc38381bd0576 0xfb42ee8a9b08f6 0x12ec58083d90b2e 0x11644f784130dda) (w 0x19a21a3c6bb01ea 0x25a22f8c1bd0946 0x26643b946458722 0xd1c4f784130786))))) (q (q (q (q (w 0x1d7437380bd0166 0x1c4440780e70176 0x1c5438b86730c32 0x1c3c35d80f508b2) (w 0x2ec3ae83570b12 0x203c35d830901ce 0x1c3c38a86730c32 0x1e342c487170e22)) (q (w 0xb1a014c0f10052 0x277a078c1d9046a 0xd1e079830981d2 0x741c4467787f2) (w 0x1de416489df002a 0x38c38b86490f4a 0x3bc07980e901ea 0x110422183f91406))) (q (q (w 0xe262c48711101e 0x16ee3d685bb0ec1 0x744ab83ad0449 0xb245234683802a) (w 0x24ce3d8878711bb 0x110c1c486830ced 0x1c5c32486190882 0x280c2c48711101e)) (q (w 0xa1626e82848713 0x764111823303fd 0xa12341c953151a 0x1e943bc87630592) (w 0x18cc3418a0301c6 0x19242ea86390bba 0xa1616885890e2e 0x8cc125837f075d)))) (q (q (q (w 0xdfe54681d9046a 0x16ec1648a1312f9 0x25742e6893292bb 0xa141bf822103d6) (w 0x17542ee867f0c66 0x2ec05e81170232 0x1a2401482d10712 0x3d407187170c92)) (q (w 0x280c07780f301d2 0xd641de42858b12 0x61c1c4c28d06ff 0x5400e8957044a) (w 0x1c5c324861913be 0xfe450180f301d2 0x1c4440784410886 0x253418a467f8b12))) (q (q (w 0x24543c34933873e 0x19044a949158f62 0x245445189328c83 0x8940c381eb051a) (w 0x5400e89570442 0x1104221867f0cee 0x203c38b86490c32 0x3bc07a80e30e22)) (q (w 0xee233fc5891406 0x1ec1c18089054a 0xbac12182330596 0x71c54681d9049a) (w 0x15fc38b85fd05a2 0x25843bb81a506b2 0x2241c482248113 0x25843bb8761034a))))))))) (q (q (q (q (q (q (q (q (w 0x18cc34183d70bee 0x19242ea86390bba 0x1aec22b82d10e2e 0xb8a044c5890e1e) (w 0x24d41dc41a5838e 0x9ac146807b0116 0xd5c0d28221044a 0xfdc1fe8315124e)) (q (w 0x9c45438489087e 0x18cc34183d70112 0x17542ee85f70c72 0x2ec05e81170232) (w 0xa141cf867f015e 0x3d407480f301de 0xb44501845701c6 0x1c5c2fe86490052))) (q (q (w 0x1c3c35d8711101e 0x23743bc40898b12 0x38c1d681178f4a 0x7ac4ab80ef01ea) (w 0x192400e82250442 0x11041fc8309002a 0xa438b861915e6 0x1624388880f0886)) (q (w 0xa340c3893284e3 0x162438b8649044a 0x228c1bf8914850b 0x7ac1468271050a) (w 0x255c1108225030e 0x3bc1848015003a 0x192401480e301ea 0xfe438b861915e6)))) (q (q (q (w 0x1c4440784410886 0x13c42b42718b12 0x9c422d811d0826 0x110422189ed07f2) (w 0x203c38b86190052 0x162438786bb0e22 0x173408b42718112 0x123c20c84e903d6)) (q (w 0x1bb4388880f1606 0x178407780e30176 0x1a0c38785d10d8a 0x175431c85dd0c66) (w 0x3d407980bd0166 0x11dc16887170c92 0xa1622a81190b12 0xa14152c3e70959))) (q (q (w 0x1b44077808908ee 0x9c405e80b30baa 0x12b2142c02901e6 0x3cc2ea86d101de) (w 0x10fc1a383e707d2 0x1c444078029050a 0x2cc05e80890b12 0x694112428584e2)) (q (w 0xd5c0de8933051a 0x3d4071839f062a 0xfa415241a581de 0x19240d28284854b) (w 0x2ec05785890e2e 0x1cd208cc2710232 0x18d41e385e1151a 0xa1636c84ac834b))))) (q (q (q (q (w 0x116c20984770959 0x18e43198682868f 0x2c0a1c4c5d50bba 0x104c25683c787d2) (w 0x69436c808908b6 0x9c405e80b30232 0x1c5c324870f0d76 0x1c4440782d10052)) (q (w 0x2a34110467f8b12 0x2a7c31981f3158a 0x268c3e246838bba 0x160239ac5cd0f4e) (w 0x13454f873503e6 0x19cc33f87b31542 0x2cc05e87170c32 0x46422d841304e2))) (q (q (w 0x2242c4870f0d76 0x1dac2f887d0809b 0x69436c83468cff 0x1c3c35d80bd0166) (w 0xb442c487170c92 0xf241f484ac868f 0x1b6434a845b0826 0x192438786bb034a)) (q (w 0x203c21f82d10e2e 0x2cc1a385890e22 0x1ff43d84347817a 0xbf41bc8b088e6b) (w 0x23761e181f31582 0x1eb41ab81bd117d 0x2a3411149158ed6 0x252c3b049338442)))) (q (q (q (w 0xd5c4a287a6926b 0x237448a8583126a 0x69438186ed0ce6 0x1c5c324870f0d76) (w 0x2bc1a3858905a2 0x2cc22d84130176 0x162438786bb017a 0xd1e2dd87b0834b)) (q (w 0x9c408c81a50099 0x277a014c0290112 0xa43c7404d802a 0x104c00a88568053) (w 0x27b4044c45b023a 0x110422183f908b2 0xafc56683448233 0x6963cc81cf05c2))) (q (q (w 0x73c170833310bd 0x16ee406877484e3 0xaec0d282710f2e 0x11e454f84bb0e0e) (w 0x177433d848f07d6 0x73c2da82e0834b 0x2c2c3ba42719532 0x10ec2c381a504e2)) (q (w 0x1b9c2f3811508a6 0x3bc07980f501c6 0x110422183f90906 0x1be43678711101e) (w 0x1c3c35d845703a2 0x1c5c30c8a0301d2 0x3a44ef814b0b12 0x110c1fc8a0301e6)))))) (q (q (q (q (q (w 0x1624388880f0882 0x23761d187b88cf7 0x1e5c3ba893d0f45 0x24d619a82e0922b) (w 0x237448a894d839e 0x38c37385e7034a 0x11041fc80ef01ea 0x74437c86cf01e6)) (q (w 0x3a438786bb08ae 0x110c38b86191406 0x6962c48711101e 0x69445182710ebd) (w 0x203c22087170bce 0x69633d85890e22 0x19ee3b08b230eb5 0x3cc07481a513bd))) (q (q (w 0x110422183f91406 0x6962c48711101e 0x91c1a282390cf1 0x220c17082bf0473) (w 0x55c17046798f32 0x179c1d687990cf2 0x1c4440784410e2e 0xb8233cc26b0b12)) (q (w 0x25763cc88dd8b66 0xe9c1708a070e61 0x61c33c895d0336 0x744ab8221044a) (w 0x110c24181a5002a 0x179c32486190882 0x1624388880f0e2e 0x16ec2b48ad4834b)))) (q (q (q (w 0x69405f87970eea 0x280c07780f501c6 0x94428f41a58052 0x73c33cc2e104a3) (w 0x1c5c2f3879b1532 0xfe45018ae30df2 0x1c4440784410886 0x110c50186770b12)) (q (w 0x1624388880f0882 0x9c6138879a8cef 0x110c1fc867713be 0x203c38b85e70882) (w 0x280c07980e90e22 0x2fc3cd46778b12 0x8e233bc67712bb 0x220c17082bf02ae))) (q (q (w 0x1e6a0abc39f0f36 0x894135815711ba 0x1104221801d0442 0x19dc05e804f12ae) (w 0x179c3248619034a 0x1624388880f0e2e 0xc2404441578052 0xfe44f68af30d76)) (q (w 0x147a044c4410886 0xb0456681d10df2 0x73c261888305c2 0x1b9c2f3879b1532) (w 0x224220844307f2 0x1c5c30c8711101e 0x22413885890e1e 0x1c5c2f386190882))))) (q (q (q (q (w 0x16243878711101e 0xb1a044c1570052 0xa44ae41a58bba 0xfac1e340898112) (w 0xa6014879a83a3 0x106431c84e312a5 0x89413588230c02 0xafc12382398442)) (q (w 0xa444182e10ab2 0xfe400e8455044a 0x110c4f68709023a 0x405e804f0882) (w 0x192430c81570112 0x1c4440787170bce 0xa62c4870f0dda 0xb82044c2bb1019))) (q (q (w 0x1e3a0abc33303a6 0x6c433441d38052 0x1d0c509875884e3 0x33c4a143098e8e) (w 0xf1e0e387650f8a 0xb1c11a851f092e 0x1c1c05085dd0dee 0xd8c33d46778976)) (q (w 0x2c1407b8af50afe 0xfe42418677153e 0xc2435d8457006a 0x266c1e3821e86c7) (w 0x12ec0f987070586 0xd8c07c85dd153e 0x1aec22b80350f66 0x121c242879b0612)))) (q (q (q (w 0x280c0e983eb08f2 0x162438b86490e1e 0x24f43a24363878a 0x3e407b83c78e92) (w 0x1d244ed87448cef 0x15044458a4f0736 0x17841f683d70eaa 0x1ffc3fc88530cee)) (q (w 0x19de22b80350afe 0x1d3233dcb0b0e89 0x24f43bd470983a6 0x3dc4a888838f4e) (w 0xfb42f088dd81f2 0xf1401a844107f2 0x1624388880f0886 0x255e4a387c09287))) (q (q (w 0x250c1eb89618f8a 0x203c220844306c6 0x115c0e98a030e22 0x250e2c4870f0d76) (w 0x21124b9c27711f1 0x6dc067897d86be 0x38c3d3876511fe 0x246a4ccc4c10906)) (q (w 0x1f040db85351522 0x10341eb89a58eca 0x266407c85e107da 0x1aec22b803507f2) (w 0xf1450185890e1e 0x250c45183630f36 0x203c22184410e12 0x1f121b1c5890e22))))))) (q (q (q (q (q (q (w 0x7a63cd84c103d2 0x1d9406783571089 0x1d343cd88458382 0x74c1b181e91146) (w 0x203c26084410906 0x1d620f4c5890e22 0xd8e3a984830af6 0xe6438385351325)) (q (w 0x1d243a284bd0eaa 0x28407b868d07ae 0x277c1e4885701f2 0x6ec5034943806a) (w 0xa6c4ccc72b1327 0x250c00a801d044a 0xd8c45184850e86 0x115c38b86491406))) (q (q (w 0xfe4241870f0d76 0x1c4440784410886 0x9c43a243638b12 0x1d2c481874913b6) (w 0x10ec2c3874706c6 0x1aec50180e308a6 0x203c22084830e1e 0x277a1b1c5890e22)) (q (w 0x23761fc803511ba 0x1e7a1a3c307068d 0xd1a4a1c7a30af6 0x11e424387070576) (w 0x4dc1b7817e868f 0x123c0808079031a 0x208c362860b0bf6 0x1e632586a507da)))) (q (q (q (w 0x88427086410d41 0xdbc09a817e8bf7 0x177c2478101031a 0x18e431f86970c02) (w 0x1e420b83d712a6 0xd407185fb068e 0xa6c11081eb04d6 0x258203cc225052a)) (q (w 0x1ecc4a1807903e6 0xc00a801d0442 0x188c3248a0311ba 0x115c1fc84830e2e) (w 0x1e62c4870f0d76 0x33c1a3c2c914c1 0x1ed418a87a50b06 0x38c2e685fb8f32))) (q (q (w 0x7cc42a89de8c03 0x10344d2460b809a 0x180407c860b157a 0x192403c88a3090a) (w 0x110422183f90e2e 0x115c01a8711101e 0x280c2c4870f0d76 0x1e60e981e906c6)) (q (w 0x1e5a300c9030e69 0x2452300c601147a 0x174407b89510ab6 0x88400e8a8d0c56) (w 0x24522adc0350446 0x13407b89510ffa 0x38c30081eb0ab6 0xe7c01a83f90906))))) (q (q (q (q (w 0xdfc0d587868ab7 0xa343cd837f8382 0x1344ef801d044a 0x19242ad89db01f2) (w 0x115c01a83f90e2e 0x280c2c4870f0d76 0x28c41ab827e8ab7 0xc540db827f819e)) (q (w 0xda43af4601873e 0x1fba1b4c6010f2e 0x19063cd86018382 0x277c00e8225051a) (w 0x1924071836901f2 0xd41fc84830e2e 0x162438786bb08ae 0x3e41b446979406))) (q (q (w 0x156c4518697009a 0x38c0e9836300f2 0x110422183f90906 0x115c01a8711101e) (w 0x280c2c4870f0d76 0x7bc411407983d2 0x20d43b541e987ae 0x1d621b1c59b0af6)) (q (w 0xc121b4c74706c2 0x83c27b455b8716 0x121c245884e8d2f 0x4c4c348558182) (w 0x4c00c822491bb 0x261e4ba809a92c3 0x261c2e689750f61 0x4c00c822103d6)))) (q (q (q (w 0x192450180e315f2 0x14a4c3c5890e2e 0x7fc4cd8223011e 0xf5c0bf837506de) (w 0x18e442a840f082e 0x272c2ea85dd0bda 0x3040aa8159029e 0x188c324809d130e)) (q (w 0x115c01a87170bfa 0x280c2c4870f0d76 0x103e0d68a0682b3 0x20ec396c75b0e5a) (w 0x1d0a41dc5a50612 0x103c3a049879332 0x281c39b49998f0e 0x261c39681b7134b))) (q (q (w 0x2be44b0829b0e5b 0x276c38b86490906 0x162438786bb02b2 0x6b40df872e940f) (w 0x284c24189a49427 0xf5c3504a318536 0x1c1c42a864f0396 0xbcc17b8599043e)) (q (w 0x5541d7836d06e2 0x1784246848702b6 0x27406085dd0bae 0x28c433b4155806a) (w 0x122c24389db0906 0x1aec22b81550182 0x1c3c38b86890c92 0x1d620adca030b12)))))) (q (q (q (q (q (w 0x55414d815b1332 0x5644ed8a07091a 0x120c03c81d30f66 0x1c5c32486891406) (w 0x162438786bb08ae 0x56e0e082ec82b3 0xb821b6c2910c9d 0xb824ccc1c90666)) (q (w 0x1b1a4edc1c9048e 0x4a233cc1cf0cf2 0x142436d4a318382 0x1eb2284c43f0dae) (w 0x23c4b846d7905e 0x93c51ec2251467 0x121c1a2424f848e 0x7a431d8952948f))) (q (q (w 0x27720f4c2210c9e 0x73c4ef4a4b8a0e 0x19e44ef4a6187f2 0x1be453082e10b66) (w 0x1b9c38b85e70bc2 0x203c220844307f2 0x1aec22b80350e22 0x298650185890e1e)) (q (w 0x2a663d6893d0f01 0x10ac1fa4add9042 0x6b42598ae38852 0x1e1c1cc85c70b3e) (w 0x16cc56e87b10eb2 0xb7416d81cf064e 0x2b7624182c101ee 0x17fc0f48675148d)))) (q (q (q (w 0x16cc4ed826b0752 0xb841108225057e 0x29840e6801505ba 0x115c56e803507f2) (w 0x1104221870f0d76 0x19242f38711101e 0x276e50185890e2e 0x123c36586910791)) (q (w 0xf5c25e469187f2 0x1c1c1e488570d1a 0x291e1fc86910b5a 0x276e0e989db00f1) (w 0x1f14530c57b0f7d 0x2b762e68483039e 0xdac5308af10f61 0x8944b88193075e))) (q (q (w 0x1a2415f82d31336 0x2bd62e685dd0c92 0x23ac54f83e71629 0xea41998329043e) (w 0x3140618af505b2 0x1c5c2f38649016e 0x17342418a4d0b12 0x133c12886da95eb)) (q (w 0x38c56e8af512ee 0x272c2c487110dce 0x293437c80b7018a 0x9462e6843d006a) (w 0x25ec38383d70d4d 0x2b762e784890b4e 0x1c44407870f05aa 0x31405b85dd0b12))))) (q (q (q (q (w 0x1a9257aca4d0e52 0x1ed2582c489090a 0x1eca584c7ad0ab6 0xdb2578caf10716) (w 0x239c3d7436d852e 0xdb410f8af103d6 0xf5c4a989711612 0xb4c2e7848912f6)) (q (w 0x1c4440782bb057e 0x293439485d707aa 0x2dc06285d50c72 0x162438b864915ea) (w 0x1c44407870f15ba 0x31405b85dd0b12 0x173a473ca4d0e52 0x73c26786db0b6a))) (q (q (w 0x38c21e825111ce 0x1ca42c487110dce 0x1daa128c035149a 0x128c3b244cf8946) (w 0x30c3e28a610b6b 0x5cc23e48e78b9a 0x64c1eb83af07da 0x87c119897103fe)) (q (w 0x132c4cd851f044a 0x155c2ac82bf05a6 0x272c38b86490d12 0x175431c86f90bba) (w 0x1c4437381cf006a 0x2964139808e83ff 0x217c034864f12e2 0xccc1948225043e)))) (q (q (q (w 0x7fc16c83a90756 0x173447381cf0782 0x17f42f386490186 0x1be434f86e70e2e) (w 0xd42eb85f5149a 0x94421f80c5016e 0x280c38786bb08ae 0x7fe2c48711101e)) (q (w 0x61c02481290e99 0x9dc13782790446 0x155432788eb09ca 0x38c2e785b70b2a) (w 0x1c8438b86230c92 0xfa42eb89cb0dda 0x277c1f38a9f07f6 0xd4388880f087e))) (q (q (w 0x1c3c35d84571406 0x72416b826f8b12 0x1ca406280b7015e 0x115c1288035149a) (w 0x1624501870f0d76 0x1ed213cc0c303fe 0x1eb43a9876b12b2 0x9bc19788ea8757)) (q (w 0x10fc4ef83e7153e 0x280c01a8711101e 0x162438786bb08ae 0xcf4129447d8b9e) (w 0xff41fd821f08fa 0xd438b864913be 0x280c38786bb08ae 0x1624388880f087e)))))))) (q (q (q (q (q (q (q (w 0xdb44b842538b9e 0x9bc23e832f0442 0x115c50180350bae 0x1c5c324870f0d76) (w 0x9be12985cf0b12 0x4ec1bd81a31545 0x9bc11a8233052e 0x1a044e5862304a6)) (q (w 0x175c313861b0bf2 0x1c5c4ef83e907ce 0x1c3c35d8457006a 0x1c44407843f1406) (w 0x1ca405782790b12 0x2dc0628035149a 0x1c3c35d845704a2 0x30c0ff85891406))) (q (q (w 0x1d2451887a484a7 0xb6415d830684df 0x7ac2f38a0301c6 0x162438b8649043e) (w 0x1ecc1c5899684f3 0x61c18382cf0482 0x193c1348273011e 0x17d438b85fd00d2)) (q (w 0x125c52c833d03d6 0x9e419385b1065e 0x87c024897104de 0x175c38b8649044a) (w 0x30c34f80c5016e 0x10fc12983c1039e 0x38c388880f04a2 0x1ca40ff85cf015e)))) (q (q (q (w 0x1aec22b8035149a 0x74c50185890e1e 0x25c4110426f93b6 0x175c327836d04d6) (w 0x9e41978ad884f3 0x3142e7826f134e 0x1c5c2f38649016e 0x7fc01a8a4d0e52)) (q (w 0x115c1288253039e 0x276c501870f0d76 0x7fe2c4871103a6 0x250a128c97112a5) (w 0x57a129c48302b2 0x9340b9c3af02e6 0x6340ec8a8d0672 0xce419588ea84df))) (q (q (w 0x25c40478175075e 0x5d60c68225043e 0xea44cd813502bd 0xfdc1fe8a9f02ea) (w 0x18cc13789df07ce 0x2acc4e585dd031a 0x74c129843f0036 0x2742e6839f03fe)) (q (w 0x187c324868913b6 0x1c4440787170bfa 0x1c3c35d8457006a 0x1e820baca030b12) (w 0x105c1eb817f1082 0x5640a788550f46 0xd438b8623013a 0x162438786bb08ae))))) (q (q (q (q (w 0xdd4327414f9406 0x25c4111426f86de 0x193c0bf807504e6 0x6341d7832b029a) (w 0x26420bfc5d704de 0xea44cd829b026a 0x53c21f83c102fe 0x175c2ee818d0bea)) (q (w 0x640e58ab31396 0x17341cf81ff03a6 0x192434489db013a 0x203c38b861f0c46) (w 0x1aec22b80350e22 0x5d450185890e1e 0xa6c04b8730826b 0x88410f8049051a))) (q (q (w 0x14d427d81eb113e 0x12e425d89950f42 0x1e5c3d184cd127a 0x74c0ac843d0e8e) (w 0x17341cf81ff13b6 0x1c4437387170c92 0x1c3c35d845707aa 0x25e09a81750b12)) (q (w 0x25c419c806502e5 0x63404e822502fe 0xa6c10c825080cb 0x17842ea863900ca) (w 0x6c1e08ab31396 0x5d409a8097087e 0x1aec3768457006a 0x1924311861f101e)))) (q (q (q (w 0x1c44387809d0d12 0x17342c48a030e2e 0x1960ff89db03a6 0x25e2f087290b9d) (w 0x4d62ca83310b6d 0x38c3d987fb0f35 0x19603281ff1406 0xa720a7c3e71625)) (q (w 0x5ce21381598116 0x87a0baca330445 0x193a0bfc8eb04f2 0xca40ffc21f03da) (w 0xaf416c83a90666 0x110c1fc89de8433 0x7cc48442518882 0xf9c0a78afe852f))) (q (q (w 0x94414b8a9f0663 0x283410c81cf0392 0x179c32486730b9a 0xaf4388880f0e2e) (w 0x178436785d70b12 0x11e418986aa8433 0x207c0e7825086df 0x1c3c15e8adc86f7)) (q (w 0x8642f087290bba 0x73c2c48711101e 0x139413b8a548753 0x25c2db85550b2a) (w 0xfec54f81f3157e 0xea421f89df07ce 0x19cc0e781c905ae 0x1c3c15e86ed0e42)))))) (q (q (q (q (q (w 0x1c44407837b0432 0x3fc2c487170bce 0x5fc35343a981f2 0x16a4197833d0e0e) (w 0x25e2ee82bd012e 0x173c197827903fd 0x2a7c52c8417049e 0xea416c80970492)) (q (w 0x8641bd80c3033a 0x175c34f87290c4e 0x3f407c81d30bc2 0x17f42f3864901fe) (w 0x1bb4388880f0e2e 0x25e2c4870f057a 0x86606281cd103d 0xccc194899b03fd))) (q (q (w 0xcc20ffc2bd05b2 0x5ca198c5e10d9e 0x1bcc13c417380d2 0x8740ac437b848e) (w 0x9b43274159947a 0x179c10c80968753 0x1e0204bc5890e2e 0x173a23cc7cf1002)) (q (w 0xf9c4ef843f02aa 0x76410f81f3153e 0x177431985e10e52 0x57a23ec0ff01f2) (w 0x1a0c09e89710332 0x10fc4ef83e707d2 0x1a2407e870f02aa 0x203c38b861f0c92)))) (q (q (q (w 0x175c30d85890e22 0x9342e780ff01f2 0x3fc2f087290496 0x2be423e823501f2) (w 0x1c4440786bb08ae 0x1c3c38b86890c92 0x1c1a266ca030b12 0x2a7c35383eb0d56)) (q (w 0x133410f81f305ea 0x1924344847d046a 0x115c388880f0e2e 0x2be42c4870f0d76) (w 0x3fc07c85dd0bc2 0xa6c2e7447d9406 0x25c1cf8252899b 0x162438786bb08ae))) (q (q (w 0x1dd2129c0651406 0x1ecc1b4837f100e 0x1c1c21f859104a6 0xbd41f386a713be) (w 0x25c4499868303e6 0x3f423e828d099a 0x1c4440787170c92 0x1aec22b809700f2)) (q (w 0x178439485890e1e 0x74c07c85dd0c66 0x94e0328a0301fe 0x8cc2db853315d9) (w 0xdb410f81d90496 0x1a0c09a81f312e2 0x277c1f383fb153e 0x1924129848d087e))))) (q (q (q (q (w 0x1c44390880f0e2e 0x25c03c8af90dda 0x162438786bb08ae 0x18cc2f087030bae) (w 0x3fc0e980f90bba 0xeba119c0651406 0x155c1798659029a 0xfb42e782970332)) (q (w 0x165c4b881cb10aa 0x7cc25d8ac509e2 0x94e2f08729153e 0xbcc17a827b0c9d) (w 0x1fac4d242978586 0x61c0cc87c5081a 0x1aac18c8313075e 0xfac07c80ff0bc2))) (q (q (w 0x193c19583ae85e7 0x25c40f682f70332 0x1c1c2628225043e 0x10542eb829705e6) (w 0x1b9c1198253082e 0x10fc07c80ff0ce6 0x1c5c344864902aa 0x115c04b807915f2)) (q (w 0x74c501870f0d76 0x1942c48711101e 0xbdc0cc83ae82ab 0xce456d821f12e2) (w 0x3fc07c81550396 0x2be438b86490d12 0x115c04b807903a6 0x280c2c4870f0d76)))) (q (q (q (w 0x1ca42e7823300ca 0x280c07c80ff0bc2 0x14cc158415580ca 0x94e2f08703153e) (w 0x269450986770e8d 0x1f143f583eb07ce 0x3f41478253081a 0x1aec22b80970dda)) (q (w 0x133411985890e1e 0x3fc2f0872902aa 0x19450180f903a6 0xbe418c870682ab) (w 0x1ca40aa85ce851f 0x280c07c80ff0bc2 0x4d4327415580ca 0x88c0e584c703da))) (q (q (w 0x28c43a64297844a 0x38c3d982970092 0x2bc39087170c92 0x280c07f80f90bae) (w 0x203c57c848d087e 0x94a179c5890e22 0x2692129ca9f12aa 0x24c43a242f78382)) (q (w 0xc4c0e083bc8627 0xa74408815e8633 0x24a20d0c1a100ce 0xdb416181350b2a) (w 0x1ecc18c83270342 0xa344d3825307d6 0x12342f1843f05e6 0x3f411981550b9a))))))) (q (q (q (q (q (w 0x1c8440787170c3e 0x1e457c86ed0e22 0x1c3c35d8457012e 0x189c30d85f50b12) (w 0x3fc07c85d70cba 0x5560e980651406 0x1bcc17c831702bd 0x25c4043836d0586)) (q (w 0xff454f868303e6 0x175c21e89df07ce 0x261c2078774810f 0x120c14d8a070e62) (w 0x1ecc320874c82bf 0x30407e81d302be 0x1c5c3248961051a 0x1e40aa801b087e))) (q (q (w 0x1c3c35d8457012e 0x1624388880f1406 0x15ec3da406580ca 0x1b5c3da40798f72) (w 0x250c4168078812f 0x55618a875e80f3 0xb042f086f90cf1 0x19143ba415f878a)) (q (w 0x24d424741a18f42 0x19442f086cb039a 0x12ac07b80fb07da 0x1f14241857b1532) (w 0xebc15f899a8467 0xdac19a8a0d031a 0x194436588fd091e 0x120c2bd8a990cae)))) (q (q (q (w 0x8cc22d84130f8a 0x1aec38b85e70d12 0x11041fc89ed0e1e 0x1624388880f0886) (w 0x94e2bd8a988467 0x20841938ad711dd 0x24c2df429d8a42 0x2134259853b0a8a)) (q (w 0x1d4c3b584cf036e 0x15ec06185b485e7 0xbce3e280c305e6 0x8ce0e980650466) (w 0xcd437b86c1029d 0xb844bb851f127e 0x110436389ed1332 0x6b43ad4315839e))) (q (q (w 0xc660178474862f 0xfb452680fb08b6 0x220c195c4ab0952 0x14221bfc1cf0782) (w 0xdfe1bf86e7101e 0x1c42207c9470f05 0x1aec38b864906fe 0x8821bfc5890e1e)) (q (w 0xdfc3e24415805a 0x203c373831506ff 0x162438b85e70e22 0xcc20a431580ca) (w 0x8ca18cc31908b6 0x7043da4233862a 0x1f1414e8753012e 0x11042218483077e))))) (q (q (q (w 0x17c43a1409785e6 0xb744bb815e853b 0xdfc0e784410886 0x25c35d81cf0632) (w 0x19438786490466 0x179c388880f0dce 0x25e0e985890e2e 0x1d643d889590ee1)) (q (w 0xb042f0415f8f72 0x1b1c16e83c507fe 0x8ce0e784410886 0x104c25589cb08b5) (w 0xb7411983c50582 0x5fa119c1cf0886 0x3e42ed42f3857e 0x1c540a88251062b))) (q (q (w 0xaf416d8a570432 0x179c388880f0882 0x27b434885890e2e 0x1c4440784410886) (w 0x162438b85e70432 0x1b6419884ac86ff 0xbf40f98a9e8663 0xaf407e84ab08b6)) (w 0x3ff816e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,1044931881915957381),(18,125355601207437),(20,50779349004302458756079641),(31,117661570228361),(38,3689691126247949672454),(45,7969808679346279424133),(50,50779349004306307181355049),(55,62871706505693199774892168),(60,76473782453522244529815604),(63,855782345155928198),(67,1044819714951541797070654058102442028818119397216749677733335256842244),(68,100615985479731),(73,139100905914525),(74,7674624745369370738828),(75,3407751859117066763501077770182697),(77,1139510773430009884),(81,1751952487889862727),(104,689132662241525788),(111,7083959587058554748956),(114,10330559504839942021139),(115,4783975407861244568790436669063792274973073428),(117,119996218156261733401092121),(120,8194816467083355486296141260275716),(139,58035117810536889054576670),(140,6937425968304082457275573987360788),(150,65289927183388373549236359),(154,14020088505352482938909),(155,23576857594774246954082331),(156,10404369016175280226331),(161,1126020867819806867),(167,1567320846287626268),(170,5756059726129482072092),(171,11363649248705133256724),(172,1024599754348577035659837177498153283961501286441985708456300607750148),(173,1139516820744773780),(175,9297717494691404152856),(182,7646775458421620856273920246054916),(185,2059901511579118146673711128078770072421096264048534683652),(186,221518342828355273066421057674500164739153157198757892),(191,402911604487568148167359253387199425593348),(208,9334921794988007653406),(210,17531416866987303042596868),(212,6235715653377287422097),(213,106114684543129),(232,123322977837074493962100740),(233,6198651001501764984857),(244,221502996905067614755245850329550170820898592370262022),(250,108203325431501441642864647),(255,67134046384001826190791403099948130340),(258,1040433780048076967),(268,11363577185613537157125),(281,2182529596036073174343384102084612394399707940487321255942),(284,2194755117516947126656064303126552666013683781319748812806),(287,1135011022027219100),(292,7261835529744121302002566739337252),(295,221518342828355275226497687892252521596360674003435524),(296,102762384398875186411126788),(297,1139531658715119646),(301,130857454665901),(302,623995531359238162279860240532),(306,8744747577974843482260),(311,1783461190794838047),(312,74961518347386322477637784),(316,402911603574837433082326947464624933486596),(317,130870278536229392593764366),(319,8117436686676826235033),(322,1837520880809918494),(327,124833028297921364977139750),(331,36176403068442661775384061922898585558758138814472),(334,626472621175379858889552134168),(338,192420910833694),(339,15973490865),(344,13208364209366676987945),(355,14905230450026009223186),(369,103366241058964),(374,1139516820744831124),(377,3300651863962056875071056174277340010637213700),(379,120959232319504),(388,684615316571127832),(390,626464157476630468185081511990),(393,7121289985949056614424),(394,129660504134863273490284563),(395,725165312181518364),(396,103374078517964623246032903),(405,3813830340553061937886861030064627032518811669),(408,4549814825124322008045969345382974412541706244),(419,1098978926540275860),(421,106115557081245),(423,103915996954781),(432,16980123829),(433,1139531664151314460),(435,76170776109298042581254292),(436,869278299288141848),(438,1783457341564592145),(439,1837536825943236669),(445,28319894875143227690653460422060670010158626160644),(447,168800160675839940233240607665914546298900),(449,106115691282591),(452,402911604467389728549727954827237178523652),(454,13208364209916567396422),(458,9224218816401206665373),(462,1139516271324741790),(465,1139516263136411678),(468,1783460090947706924),(469,8412165692762288783384),(481,2454429084400841996885518811652121),(483,1139494272232570904),(487,8560320698775009263749),(502,224306412503116),(504,139102919524565),(511,3813849394870065750945127459269561787573387268),(512,130567973429475023482552332),(514,130857454641328),(516,130306356584580),(519,139098824949790),(537,120411020517511),(538,118761685704851),(539,106115624149152),(546,12544240884268098854917),(547,1139529467276443844),(548,990910679572062229),(549,9003002018649834406021),(550,73752887684684622807072900),(551,9003002017000365522965),(552,1396149973036736534),(560,9334917296341552373918),(561,118210789040281),(572,1026915279886385182),(587,544994935452770340),(594,16980287693),(606,213861857525859),(616,9003056068993060806852),(618,1062977070777794724),(621,1071984270166614182),(629,131407277514886),(630,5071179339308647699668153648078982),(631,16711999714),(632,36573843420999817516859428),(636,127558852591782),(642,206716307021865),(662,9335097462319832473764),(675,8818611126460476784800),(677,138554036224207),(685,106115154460822),(701,16980418780),(704,11437373174605322436639),(713,11363649242107861958661),(715,107606942200102012205047885),(716,1819522427433730106),(721,9003029041897000100018),(727,107599010100150316762169380),(730,16980353052),(733,6752319076777224208414),(735,139104060407996),(736,11363577188362718978073),(744,213856219611140),(745,207264116547604),(746,216055242866692),(747,218254266122244),(748,1139532214645030940),(749,15827531609519291531283),(750,222652312633348),(751,3318039),(752,224851335888900),(753,1878069770868924493),(754,2810165),(755,3547445),(756,9298230997419579277484),(759,3252489),(760,76473708639572736680894616),(765,475415222032659902390795141148),(766,3547409),(767,213858904293420),(768,106115020226713),(770,3252501),(772,3318037),(773,49183545469686541113659531920555524102),(775,139104663273524),(778,1337586683192983560),(779,3514649),(780,3547417),(782,3350811),(783,3547421),(784,3514655),(785,3547423),(788,3350817),(790,3219749),(791,3252517),(792,3285285),(794,3350821),(795,3186983),(797,3252519),(798,3285287),(801,16980582569),(803,3481897),(804,3547433),(805,213861052039244),(806,216060075294796),(807,217707194990636),(808,220458121805900),(809,222105241501740),(810,224854020571180),(811,222657145061452),(815,218259904036963),(817,2531609),(820,9150575970139931672728),(821,1098981675453816996),(825,3547447),(829,614084758301788733945128665112),(830,3350845),(831,5030602147048882036692485304778780),(834,3350847),(835,1387163114612752404),(836,3547457),(837,3187015),(839,3252549),(841,3318085),(843,8560329705973257527431),(845,3252551),(846,3285319),(848,224307217989731),(849,216060880781411),(850,217709342736460),(851,222108194734179),(852,229256362475570),(853,1837536825943212090),(854,3285359),(857,154487222747158),(859,3514709),(861,3383639),(862,12654934865557425012774),(863,3514711),(865,3318111),(870,14631403710),(874,100615582834820),(877,126034354072493372836585513),(878,1134992872366907445),(879,125352446599209),(880,762589200042650530362150666244),(881,11437373174605322534943),(882,8560329705973257527465),(883,3416421),(884,3481957),(885,3468379716618840883220),(886,3383655),(888,3481959),(894,886458763938104537795170590758),(895,4464580473187864035348),(896,4464580486932766040093),(898,972865490711134341),(899,227057339220018),(900,6198790622437203173461),(901,129757875667113),(902,1824010081726464031),(905,24093073512),(908,959366238378991749),(909,9002835366219214913669),(910,14765719759),(911,100066161860671),(912,3416445),(913,26296534923593984560586772),(914,127008761110697),(918,990808412575170576),(921,1396149973036482579),(922,8117436687227991064630),(974,12953493664),(1002,104465887043734),(1003,846776247090651269),(1004,6383316631413488566420),(1005,12953575596),(1006,11363577188362450542617),(1007,3383607),(1008,9335115471767653818518),(1009,10330568524683647590420),(1010,1949907),(1011,106114684674208),(1012,3210048751039303434262),(1013,16980353230),(1014,11437373172956055117855),(1015,106115020226720),(1016,16980476117),(1017,11363464595622852796441),(1018,1134995625105424414),(1019,14563876984),(1020,139104597278908),(1022,139102986444981),(1023,139102986346669),(1025,14563876948),(1026,14430150806),(1028,1400652473018236948),(1029,16779108542),(1030,100617260621974),(1031,3416405),(1033,7084351412871190749207),(1034,16980582616),(1035,139104597409980),(1036,3416373),(1037,106115355779241),(1038,106115489931424),(1039,1387138925356941332),(1041,3320765255823988736044),(1042,824256599686299783),(1043,16712114228),(1044,16442654772),(1045,846776247359185044),(1046,1139548159443738805),(1047,139101174423712),(1048,106113543618702),(1049,453139858071396603970599354503),(1050,1139548159443640477),(1051,169880721203220),(1052,31435797993682745161973780),(1053,626464157476436782061600309264),(1054,12819292332),(1055,810736453880905780),(1057,22885113960),(1058,68916889154720540321325084),(1059,118761685434515),(1060,139104999612573),(1061,2007230),(1062,2072814),(1063,3320765255821304053764),(1064,1031424932129906845),(1065,139100905971886),(1066,28110661603829374198628358),(1067,3689754181594427990020),(1068,1121496924677243028),(1069,16712007893),(1070,1396149973036736550),(1072,134706147893431),(1073,89464348029142593159110694),(1074,855784546058444950),(1075,106115154313373),(1076,139105000128732),(1077,8781695134059420057773),(1078,229253879201812),(1079,16845750444),(1080,12953313437),(1081,810733700538114069),(1082,16712007861),(1083,11363577185613537116185),(1084,2072820),(1085,106115557138606),(1086,7084401004151520624668),(1087,85767611424789),(1088,1098977826827509908),(1089,16978984990),(1090,154487558414356),(1091,3394583733124747935764),(1092,11437274089914821238809),(1093,16980492478),(1094,1396220891536605206),(1095,6715326459403781218327),(1096,62870636653085369849487502),(1097,86867257270295),(1098,9297978755151536250903),(1099,8523260544995784310824),(1100,186926976696405),(1101,53199193175658590463164552),(1102,7084252354570109820981),(1104,869299193835159697),(1105,1531292598487195668),(1106,16712106197),(1107,2040037),(1108,16711868597),(1109,124807187701924),(1110,2040021),(1111,16712106215),(1112,963857191877664901),(1113,15503728817),(1114,120411020517574),(1115,869299743590973588),(1116,16778797239),(1117,79167588868105),(1118,1098981675319574549),(1119,106115490046112),(1120,465521675725584822268471689356),(1121,106115020202144),(1122,106114684666013),(1123,109413689344135),(1124,16711999704),(1125,8781695141208258961583),(1126,972869339471618183),(1127,73752444805181622010978437),(1128,869295345208918173),(1129,106115154485408),(1130,14497210528),(1131,69520245214845787398537369),(1132,869295345343258784),(1133,544992735825420358),(1134,10920940888539839766533),(1135,106115154460838),(1136,103366240837765),(1137,126451958226985),(1138,968361891083763848),(1140,2048231),(1142,1040432131183132807),(1144,1031423832416747653),(1145,131403921899695),(1146,139100905988277),(1147,100617462079638),(1148,13208364209916567396390),(1149,9003029036947452944562),(1150,2072766),(1151,100617462055062),(1152,15503646879),(1153,106115154485398),(1154,13208332683068297371689),(1155,16711876789),(1157,954848893111279751),(1158,104465887043719),(1159,139101174481085),(1160,1531292598487392285),(1161,73752444949314401467441285),(1162,810716106271916062),(1163,1556652),(1164,16846012620),(1165,15973597388),(1166,170432557146134),(1167,100617461948569),(1168,11678351519),(1169,1121499673590669476),(1170,6287802011520490163807266352971780),(1171,106115690315806),(1173,16980123807),(1174,108202698242201285109932073),(1175,11437229051169969717255),(1177,6004316231099598000573751083728900),(1179,11437260579116945760281),(1180,2361467001749538963486),(1181,855784546460942375),(1182,16980041887),(1184,2361444477154332344336),(1185,990890882390327348),(1186,1098981675453816980),(1187,2072807),(1188,139100435562550),(1189,12953510069),(1190,93091014645392451370721300),(1191,1396146124343336982),(1192,9297717489193711812632),(1193,6004321182859828938078344638955526),(1194,13208337187768912715823),(1195,2072678),(1196,106115154288793),(1197,869294245563105428),(1198,98961750958101),(1199,815247201072816276),(1200,10920940892388331790341),(1201,20737630312),(1202,4464580457792821968916),(1203,4464580457792821968904),(1204,16980435134),(1205,1396220891536703526),(1206,11732683208822041722910),(1207,127558852673712),(1208,885524789128048197636),(1209,108202698242202933907546150),(1210,100617462005910),(1211,13134550210374026240036),(1212,104465887043750),(1214,564567155512712779746717704340),(1215,1892542),(1216,7121267469050297368606),(1217,13208413748962577801223),(1218,703169589535524665697258078220),(1219,990875482784464912),(1220,1391629878721429524),(1221,257506036793989633953746812936),(1222,8117432183076997267520),(1223,12953534641),(1225,14765236369),(1226,2072783),(1229,1819489987478298665),(1230,1044962122311065775),(1231,1581228),(1232,16778715308),(1233,16980041909),(1234,14765260816),(1236,16979951775),(1237,16980025503),(1238,103915996831901),(1239,257506036793998641153001570312),(1240,69519986937908557700579462),(1241,15503704239),(1242,118211593429015),(1243,117110136283270),(1244,106115489857681),(1245,40546078726349731936860903593536077972),(1246,16778649759),(1247,130307430326404),(1248,1031427681311695017),(1249,127005875388591),(1250,855784546461147305),(1251,131407076188294),(1252,981886983952621719),(1253,16321605477540953080250372),(1254,139105000005852),(1255,16711590041),(1256,16711983320),(1257,8486358058452854882472),(1258,139102986404013),(1259,106115489956000),(1260,106115154387104),(1262,127558852845766),(1263,3689691126247949647876),(1264,9003056068993060610221),(1265,99516339626118),(1266,9039940530147129966760),(1267,12282380460),(1268,8117436686677362835496),(1269,1031423832416821381),(1270,1531276106215890964),(1271,1540278906014588953),(1272,4464580470438883541014),(1273,1387141674270367764),(1274,18135842874288826065534996),(1275,120960776151193),(1276,10330415389101976133654),(1277,1535760461839351828),(1278,1556655),(1279,855780147206545558),(1280,27649843304),(1281,544992735825420310),(1282,2048175),(1284,1031427680908943508),(1285,1695934),(1286,11363577191111095369757),(1287,120960574824601),(1288,4464580488032411901977),(1290,16979976351),(1291,4501446939737518915604),(1292,118761685926023),(1293,120960775872669),(1294,2040039),(1295,16712106153),(1296,16711590057),(1297,118761551298717),(1298,118761551667360),(1299,120960977617050),(1300,118761216024729),(1301,16711876777),(1302,1117020816129425449),(1303,8486475169637500305542),(1304,869278850789572744),(1306,16980123831),(1307,1044961020786090148),(1308,1556659),(1309,12282224790),(1310,221518342828355273066421052722740007597632057602260996),(1311,1040432131183288470),(1312,959366238378950809),(1313,1387207095547764756),(1314,1031423831812808851),(1315,562163087389824601733339192000674856665092),(1316,626473225859560463716573192213),(1317,15504023750),(1318,1842018980395655174),(1319,139104194322604),(1320,255042852133805447216663412740),(1321,51177164312283063574896994120959713286),(1322,421966752096624259329823143097241952206852),(1323,1697904891965882375),(1325,8458071843474308219467680442630164),(1326,1031423832416788613),(1327,869295345343258793),(1328,16980344932),(1329,8560104494653659848837),(1330,529893651406141811864989008023),(1331,5571461702991948750868),(1332,544992735691186196),(1333,2072639),(1334,20871848040),(1335,1556591),(1336,106115624206489),(1337,6752269527285920596103),(1338,104466155495590),(1339,1126020317863141582),(1340,139104932954300),(1341,126455112474729),(1342,83572547723273),(1343,16443564239),(1344,6936839128510041640058593185153028),(1345,427891447858561054),(1346,906280311455140562511805661222),(1347,6896328780477671077391603794493444),(1348,1396163716931960851),(1349,15717068780756244143063044),(1350,10773348927599706152964),(1351,26296165952668867930267652),(1352,13758627997),(1353,139102651064516),(1354,1040437629077045417),(1355,1032535084037082625523725967380),(1357,1540281106178498585),(1358,1837524728295251974),(1359,3763487110841554223108),(1360,10330568530181138620424),(1362,27203967239144242988359686),(1363,30224768984008543076139012),(1364,16711983273),(1365,113945317250806005604073494),(1366,93698872323617310477033496),(1367,11363649242107862130708),(1368,6247229764068414440926157362839558),(1369,15717068780757343856017412),(1370,137454926880940),(1371,11437373172956055117849),(1372,36573843357957120254713887),(1373,1071983720276967590),(1374,3763541157889266212870),(1375,11437445230550093045801),(1376,93695551328666361425813529),(1377,10330316306611169271816),(1379,9002826357370357186621),(1380,117111948312733),(1381,59489240657964740403864085509127462950),(1382,13134550210374361653293),(1383,134702926586022),(1384,31131795439656287464644612),(1385,1540287703248461831),(1386,16778715295),(1391,108203325431501441642840071),(1392,143617668984422448746939432964),(1393,1786065),(1394,1949759),(1395,12617964789823162097671),(1396,1842011282874712068),(1397,869295345208918175),(1399,13208337187768711503919),(1401,10330568516986596392967),(1403,807226369962101599172454383657),(1405,36573843357958767911313428),(1406,1540283305202147350),(1408,123625283092460842499850244),(1409,1010261834441314251238525206532),(1410,1783494178157273166),(1411,2072757),(1413,74961518347386320195920024),(1414,14765252753),(1415,4575211414528572620828),(1419,139102986346524),(1423,824258248886419496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293406181d10661 0x19cc35d83ff016e 0xdfc3878711101e 0x1c5c2f3821900ca) (w 0x25c2c482bd14ae 0x28f410e81728663 0x17cc213824f00d2 0x7b403d85d10cb6)) (q (w 0xf042ea85f7039e 0x1ee2e88625033a 0x5ce0e7837b10c5 0x1ee0b986af00f5) (w 0x106c127806902b1 0x5cc0f6807b0822 0x1aec1e083ff033a 0x17cc52680c3039e))) (q (q (w 0x2dc2e8865b0c4a 0x25dc23b848e80f7 0x56403d843e82b3 0x293436780c3039e) (w 0x2dc2ee85d703fe 0xcc40e7881f05b2 0x25c15e821914ae 0x19cc387806503a6)) (q (w 0x1c5c2fe85e70c92 0x162438886e7101e 0x25e16089de80f7 0x178436880f70959) (w 0xf220acc3ed0c9a 0x7bc27441738d2a 0x19541e4868d097a 0x116c0ac841902e6)))) (q (q (q (w 0xcbc2d68a470e0e 0x25c16e82db0392 0x110424489110dda 0x1aec407844313da) (w 0x1c5c2f387110e1e 0xdb439640978b12 0xcc11183c90d1e 0x104c255845b005a)) (q (w 0x1a9a0acc2bf10ae 0xcc27483c90d26 0x215c383845b0832 0x56416d85ad148e) (w 0x120c48886ed012e 0x110c4f684410912 0x1c4438786bb101e 0x162438b86490bce))) (q (q (w 0x9ac0f48238812f 0x8942ac82bf067a 0x5416e82e10442 0x122404b8001039a) (w 0x1924220844313da 0x1c3c37687170bce 0x25e2c48711101e 0x10f42db83fb13bd)) (q (w 0xb5418c82d30aae 0x2bf20acc0b7018a 0x175c1958b051396 0x122405b80c50632) (w 0xb540ac843f02e7 0x1aec39087170c92 0x1624388880f0e1e 0x14d455d4159812e))))) (q (q (q (q (w 0x22e43d341cd897e 0x16dc2c887b303d3 0x23a10ec2d703ff 0x14c22d827302de) (w 0x9e44a983db043e 0xcbc19e865302fe 0x1774256821d05b2 0x175431c85d10bd6)) (q (w 0xfa41fb83fb07fa 0x1b642e683c907ce 0x192452686950d3e 0x1c8438b85fd0bce) (w 0x2dc06287110d76 0x10f42c4870f02b2 0x249c06f4053812e 0x145c26c855d0b8e))) (q (q (w 0x11ec38385b70972 0x31442b40df8952 0x1ecc49385c682ff 0x1a3425e87070b22) (w 0x116c01984e90792 0x5fc20984190956 0x5fe35d80c50dda 0x37c0bf83fb03fd)) (q (w 0x203c48887210756 0x17340e383bf0e22 0x192435d831905ae 0x56421e80530e2e) (w 0x1ec04b85890e1e 0x116a029c1d300ca 0x104c25580df8202 0x293400383ed0c1a)))) (q (q (q (w 0x5ea003c0b7018a 0x4ec148826d0346 0x197c38385951046 0xdc1ec80310446) (w 0x1aec07d845b005e 0x12b41f686290c3a 0x1924582864d0da2 0x162438787170c46)) (q (w 0x1d52018c48908ee 0x67429a808b05ee 0x17d431385c900d2 0x1c1c3d9865f124e) (w 0xcc27484830b4e 0x1064255845b005a 0xc420984110836 0x5cc0e480070b9a))) (q (q (w 0x14c21f84770912 0x25c06280b702b2 0x17f4324806503a6 0x1c3c37686bb0e2e) (w 0x1c44407807b1222 0x146c17940318b12 0x2a7c25d84970e0e 0x272c1f5847b08b6)) (q (w 0x31405b832b000e 0x73c2f183190466 0x192403281d30062 0x1b9c40787170bce) (w 0x162438786bb0e22 0x3e44ef403180f6 0xb6c2448a4708b6 0x1aec220844313da)))))) (q (q (q (q (q (w 0x864388880f1222 0x295c38787170bce 0x13a2029c589057a 0x9b40ba408b83e6) (w 0x1a452a81ed10ba 0x17442f982bd0392 0x25c2d682d8812f 0x22c35087070b2a)) (q (w 0x106425585cd033a 0x2c1420984110836 0x17f432486730912 0x1c4440789110dda) (w 0x18942eb8a4d0e1e 0x295c02980b70ba2 0x1c5c2f38219057a 0x203c0e840978b12))) (q (q (w 0x293438b85e70432 0x1c4415e8a5700a6 0xf9c1e4413b8b12 0x10fc1ff813b050a) (w 0x14c5268695012e 0x1aec339806503a6 0x864388880f00f6 0x295c38787170bce)) (q (w 0x14e0188589057a 0x7b4431826d10b9 0xcbc19e85dd0ca6 0x73c40f82d9016e) (w 0xaf410c8a5700a6 0x19242f3807b0062 0xc62c487170ce6 0x1e943a586d5060d)))) (q (q (q (w 0x237c39a879680a7 0x5741d6805380a6 0x19443658483091e 0xc4411081eb044a) (w 0x5400b82c70636 0xf240088003003a 0xaec32b864b0d1a 0x27b438b861f0c92)) (q (w 0x203c220844307f2 0x254a03dc5890e22 0x183400e80150c7a 0x138c05081011396) (w 0x104c20c84ab08b6 0x1bb435d855900f6 0x203c22187170c92 0x3c203dc5890e22))) (q (q (w 0x1a4c1e440978c66 0x140008319012e 0x110422183f900f6 0x1c5c3888649101e) (w 0x1940e986bb0b12 0x176a03dca010062 0x2612050c13301ee 0x7bc14a899b026e)) (q (w 0x5c4a98221044a 0x2842f0801d002a 0x18fc36884ad031a 0x195c32683ed161e) (w 0x94c4a840f187f2 0x74c24180f10956 0x187c32487150062 0x1944f6807b0e2e))))) (q (q (q (q (w 0x1c4440784410886 0x1a4c31940f18b12 0xb401989330792 0x3de000841308b6) (w 0x1e62080c00110ae 0x1e92099c797146a 0x15a409982c9105a 0x1e8c16487b08267)) (q (w 0x8840f580530266 0x1784008801d002a 0x2c3c36884ad0142 0x3c4241864d07da) (w 0x27b422083f90202 0x1c54388880f0886 0x192438786bb00f6 0x19401885890e2e))) (q (q (w 0xc344a8401183a6 0x3c400884ab122a 0x27b424183f90202 0x203c35d84410886) (w 0x1c5c388870f0c92 0xc403281d30b12 0x14e24189428023 0x23c444086d511fd)) (q (w 0x1f443d885830592 0xfd203dc7a30eb2 0x250c249849f132a 0x12ac080884e81e3) (w 0x6c42b41338952 0x4ee25484ab026f 0x2bc03d89a30f4d 0x1ee057807b01e2)))) (q (q (q (w 0x1ea0acc0b510a9 0x46008803103a6 0x1c4440780530881 0xb1405040538b12) (w 0x182c1ed407b8266 0x193403d86990006 0x12ac22d8101161e 0x1aec38b864901fa)) (q (w 0xfe44f687150e1e 0x1c4440784410886 0x1504426407b8b12 0x11e20b9c8530143) (w 0x16f42dc8263139a 0x22c0bfc57f0b36 0x72620981a38832 0x3e439941d19506))) (q (q (w 0x1c3c37681d083df 0x1fe40b987b683a3 0x8820b9c57f0ffa 0x2a242f0801d002a) (w 0x27b40e8805283ff 0x110422183f90906 0x1ec2c48711101e 0x7343d040538f8a)) (q (w 0x6c54f407b8f3e 0x120c0ac836283a3 0x7cc03d81d1087e 0x16040f781eb03e2) (w 0x203c38b867306e6 0x1aec07e845b0e22 0xeda10cc5890e1e 0x267a10ec1c1116e))))))) (q (q (q (q (q (q (w 0xd6440b82e304c2 0x8643cd857f0f66 0x1f1402980af0956 0x88601789328433) (w 0x88422d423383e2 0x18b42ea80ff03e2 0x3c601880f08443 0x1a2c11cc1f307b5)) (q (w 0x18d4346823303fe 0x93e1f48b030792 0x203c38b86490ce6 0x94e00d85890e22) (w 0x14c42ac896b0b91 0x9ae0f9808b09ce 0xd441ce89bd1241 0x71c0ec82eb0486))) (q (q (w 0xb0c17a899b043e 0x9ac35087070576 0xe7c05786ed05de 0x18ac2ee85e10afe) (w 0x166c00d809d0ba2 0xc438b86490ce6 0x1c3c35d845b01fe 0x19423d82530b12)) (q (w 0x8e422d41d98062 0x1a7400280f91512 0x12b436886d30442 0x19cc018806503b2) (w 0x1c3c35d87170c92 0x7220ecc01b0b12 0x1bb40ec840d0fd6 0x86402985890e1e)))) (q (q (q (w 0x3c403280310022 0x15641b88a848393 0x5fc0f982fd05fe 0x115425686d30d5a) (w 0x1bb438b86730826 0x11dc24185890e1e 0x258414d883a82ff 0x12b436882210182)) (q (w 0x11dc24187170c92 0x10fc0bf845b013a 0x1aec10c8711101e 0x68c02985890e1e) (w 0x72421f848302fe 0x1c3c3768711101e 0xc400882190b12 0x3c607881d300ca))) (q (q (w 0x1b440bfc24f0959 0x3c43e241a38442 0x1d540ad87b681e3 0x68e35d81a282b7) (w 0x6c0d18a6b03dd 0x6860d087988347 0x9ac0d0894702b5 0x56e05786ed0346)) (q (w 0x6863ba892b0f31 0x9ac0d087eb02e5 0x1bb40ad840d0826 0xdb4122894082b7) (w 0x2bdc161862f129e 0x74452b83190466 0x192433982210d32 0x6c38786bb0e2e))))) (q (q (q (q (w 0x10fc241807882e7 0x1924339815b0b36 0x1c3c388880f0e2e 0x14c07882190b12) (w 0x19401885a50022 0x1c1a03cc2170052 0xb0c147415b8586 0x68e4b687068343)) (q (w 0x14cc2ac827705f1 0x7260f9808b09ce 0x74e54488dd018d 0x7b404f81a303dd) (w 0x1a1400d81ff0bc2 0x12f404b87068347 0x6c1e4868d0d26 0x25e35d8319000a))) (q (q (w 0x3dc04b847b026d 0x192410b803100ca 0x162438786bb0e2e 0x1a3425e8706812f) (w 0x11ec54383c9013e 0x85c0088065026e 0x16243878711101e 0x272a09bc0970036)) (q (w 0x4dc57e81d9813a 0x6c35d8065012e 0x85c01485890e1e 0xcc0168932812f) (w 0x2a3457b802d88b6 0xf6c22d40338632 0x18b434e803303b2 0xfa425686d10da6)))) (q (q (q (w 0x194014809707ce 0x1c5c32482170062 0x6c2c4870f0d76 0x5340a9817a812f) (w 0x1ecc4ad879a826f 0x31c09a85ff04d2 0x18ac31982450c12 0xbc01b89330446)) (q (w 0xc6407d81c708b6 0x23a0a6c0af000a 0x175c09a897106da 0x5bc0bb8ab30712) (w 0x16440f4408f813a 0x1a6435187b30e0e 0x116c0e883db013e 0xfec1fe814d011e))) (q (q (w 0x25c255813b07ee 0x44032843d0036 0x1c8438b85fd0c92 0x162438786bb0e22) (w 0x23e10b80290062 0x192c31884130059 0x406386030c0e 0x2a0a016c6bb000a)) (q (w 0x1aec0ec845b0826 0x177c20980de812f 0x254c31c863f0c9a 0x25c00180130032) (w 0x1b52001c02d0d76 0x1d8c16485fb13d6 0x116a04bc7a50e96 0x27635d8ab3157a)))))) (q (q (q (q (q (w 0x274009801912a5 0xc2558b050c76 0x123423b8489005a 0x1924407808f087e) (w 0x162438b87110e1e 0x19401480310022 0x93c22d4003842e 0xc403280ff0202)) (q (w 0x1c5c3248673042e 0x1c3c35d8711101e 0xb64ef80138b12 0x2d401680f713bd) (w 0x192410b80650062 0x162438786bb0e2e 0x16da016c01b0006 0xdf411a830f0a3a))) (q (q (w 0x1a8432f86850dea 0x7b4541847b0e0e 0x2a2c04f8a8903de 0x2a3c22d84130026) (w 0xa40188065005a 0x1c8438b8673042e 0x162438786bb0e22 0x4e00d843d0006)) (q (w 0x17241db854110f5 0x1f4c3c387f50722 0x4c016c7a30f72 0x4e03c82170062) (w 0x1a8c34e80330345 0x1b4436986d90c5a 0xfa400d86bb095a 0xc4032801307ce)))) (q (q (q (w 0x1924339870f042e 0x4e00185890e2e 0x8741dd828110f5 0xd5c1db40338382) (w 0x24743518706811f 0x1404f83db0d32 0x12ac38b867302e6 0x4c07e845b00ca)) (q (w 0xc2c4870f0d76 0xb2009c2170062 0x19423b8a830912 0x10fc03c82170062) (w 0x1624388880f0026 0x1d4c0e68754805b 0x7ac3d9807b0c02 0x2a3c4b088dd051a))) (q (q (w 0x19240148031091a 0x1c44407843f0e2e 0xb4209845b0026 0x1c3c35d821700ca) (w 0x1e43e280030b12 0x1ee2ca815a805b 0x18140e981f11579 0x116c2468489160a)) (q (w 0xb407e84ab0432 0x192433980290062 0x11dc38786bb0e2e 0x1c444078013087e) (w 0x85c03280030b12 0x4e04b87b48007 0x1d12016c94b0e91 0xc1204bc1c10362))))) (q (q (q (q (w 0x160c52e825d0daa 0x1e943a587b50592 0xe2c46c89d2813b 0xb40e087a70592) (w 0xc43cd809d01bf 0x2bc03c82170052 0x2760a5800309ba 0x172207bc3571289)) (q (w 0x704019c8b70066 0x1d2407b87428203 0xeac00985830202 0xeec2b488d68027) (w 0x1e6441f838b1172 0x27400987470f2e 0x2bc10b80310052 0x722009c00309ba))) (q (q (w 0x5fa04ec08b0832 0x1bec368809d0826 0x123421f80650442 0xa432488dd1516) (w 0x1bb456982170062 0x7cc544870f0d76 0x4c38b86730006 0x2762c48711101e)) (q (w 0x5c40bc808702e9 0xbfc22d83f707fa 0x187c03280fd0266 0x192446e8a8b0bfa) (w 0x2b4c10b80310052 0x7cc544870f0d76 0x2742c487170ce6 0x2374545848d087e)))) (q (q (q (w 0x4c0f98a8915a6 0xc10b80290062 0x203c38b86490ce6 0x162438786bb0e22) (w 0x1e72001c0790f8a 0x1e63d980138382 0x1d0c043c1bd0cd1 0x161c229843b00f2)) (q (w 0x228c3d982170052 0x1c4440784410906 0xc43cd80030b12 0x14c0084079842e) (w 0x85c018806500f2 0x247c3ad40038006 0x173400140118ec2 0xe001821701e2))) (q (q (w 0x4dc22d826d15ed 0x175c03b81f501f6 0x1a9454188230d36 0x1de566834280a7) (w 0x1f6c2ae85691101 0x37c29a85c90b86 0xa405787b30f36 0x1e653482170062)) (q (w 0xb204ec4131579 0x12343cd87b3108a 0xc426080790906 0xb600182170052) (w 0xb203cc8f31569 0xc3c2db402d8b9a 0x1a140d1837d0986 0x2af454e84a908f6)))))))) (q (q (q (q (q (q (q (w 0x2a240f781ed03e6 0x1924339870f000a 0x11042f187210e2e 0x1414388880f087e) (w 0x1942098003005a 0xea411140df842e 0xbc16182ff0396 0x181452b81f10632)) (q (w 0x116c06f80c71516 0x110421f83c5151e 0x19cc10b80290062 0x1c4440787170c92) (w 0xb4282870f0d76 0xddc54140df8006 0x7cc04e40f19046 0x3e4544845b013b))) (q (q (w 0x178c38b8673000a 0x141438786bb0e22 0x19423b8003005a 0x21143344005842e) (w 0x12ac3cd87b3012e 0x10ec18c85d7160a 0x1924032858708a6 0x141438786bb0e2e)) (q (w 0xa401884c10906 0xf1406f8005042e 0x21143d940f78006 0x5d41b689870f36) (w 0x106c25581ed033a 0x2c1432780690822 0x1942eb85f50c4e 0x178c38b85fd0c92)))) (q (q (q (w 0xc426084830e22 0x37c00282170052 0x131403d81cb078a 0xc282870f01ee) (w 0xde45414069805a 0x116c17f841301e2 0x72c03480ff03e2 0x178c38b867301ee)) (q (w 0x141438786bb0e22 0x37c23b8003005a 0x16ba034c21700ca 0x1c4403480df0dce) (w 0x180a078c0030a0a 0x2a3c063845b0146 0x1a422180f10032 0x19406f8477000a))) (q (q (w 0x203c10b80290062 0x1c3c35d87110bc6 0x16001802d0a0a 0x9e432781ed09e1) (w 0x130c28d807b0033 0x141438b86490e1e 0x192400c40698bae 0x662eb85050e2e)) (q (w 0x642aa83410b6d 0xc6403481350996 0x1c8437387170c92 0x141438786bb0e22) (w 0x1d5445983128033 0xb8c3cd40698e96 0x16dc063c3270147 0x2bc01886a508f6))))) (q (q (q (q (w 0x178c39084c7038e 0x30400c85d700ca 0x203c21f88a3016a 0x1424685050e22) (w 0xb400182170052 0x1d2c43d806881bf 0x28c440587b680d3 0xa5c024879b00d2)) (q (w 0x164417c836b04da 0x9a424685b70aae 0x116c07180c703da 0x37c20984ab120a) (w 0x19401885d70c9e 0x1aec38b86490ce6 0x72c0e380af0dda 0x131c38784c500f6))) (q (q (w 0x228c05a80c10032 0x203c21f82170052 0x1c443908005091a 0x126001802d0a0a) (w 0x253c02984a91271 0x104c01785b70446 0x7c422d82ff0aae 0x1ec02480ff14ae)) (q (w 0x640e584c5098e 0x228c21f80b50182 0xa40328005091a 0x188c3248673042e) (w 0x178c390880f0e2e 0x1c3c37686bb0e22 0x1734001802d0a0a 0x23d417340058f8a)))) (q (q (q (w 0x7d44a440198592 0x1bb404d80b50bae 0x1a941e284410e1e 0x203c21f83c10956) (w 0x12a400185890e22 0x279a014c21700ca 0x2bc01482c91102 0x1624388880f0882)) (q (w 0x1e6c00288830afe 0x2682014c2170062 0x1e9c016c59b0ffe 0xa60148483000a) (w 0x1e6a024c5350f41 0xa610b80310052 0x7cc2988ae51595 0x19cc03289570562))) (q (q (w 0xa438786ed0e2e 0x85c2c48003000a 0x161cd89208007 0x1d14014c7ff1351) (w 0xf0458083ec8063 0x1114220843f0166 0x1ebc4a587b680a7 0x1a643d83b680cb)) (q (w 0x25c1c882c911b2 0x1ee3a587450e92 0x104c20c87130719 0x31e21f83c11506) (w 0xf0426485190b9d 0x12b436187271506 0x10641c640df8976 0x1bb437480df0826)))))) (q (q (q (q (q (w 0x31e06386b10d6a 0x37e0d38391011d 0x23a078c897022d 0x1940788927037a) (w 0xb4400180e302aa 0x249c4bf40f18176 0xb241cc830281ef 0x104c078845a8203)) (q (w 0x110421f83c11506 0x1c44387880f0d76 0x7e2063c0c70b12 0x17740d2863f046e) (w 0x12ec1c684e507b2 0x9d456f81a481e3 0x1c0c0788533046e 0x1114220809f1602))) (q (q (w 0x1c3c40786a90dda 0x27e25d80030e22 0x27a078c2b715d5 0xb442c4870f0d76) (w 0x1e9444b8100813f 0x27c03280f70ef2 0xc06383eb08f6 0xd2440d406580f6)) (q (w 0x25c1c883bb076e 0x1dc203dc74b0e8a 0x25ca04fc78701be 0x146c492865305e2) (w 0xb0c33a80770b6e 0xf6435485d10bba 0x1c8437380f50976 0x61c1b5843680ef)))) (q (q (q (w 0x2b9c01b811f05fe 0xb4404f8077153e 0x1c5c30c867301ea 0x1aec4f784450dda) (w 0x110405980bb0e1e 0x1ecc2c48711101e 0xf042098a8308f6 0x203c35d843f13de)) (q (w 0x1ec2c487110e1e 0x19aa032c70900ca 0x22e40ed83550aba 0x175a03dc2c913ce) (w 0x116c06080b507b2 0x178c35d84410d4a 0x1624388870f101e 0x101448c409f81fa))) (q (q (w 0x142c29a854b0b86 0x6f43a1809f0eaa 0x1d6426082b70f3a 0x1d2c384807b0e92) (w 0xd5c0de881c813f 0x31e4a587a6816b 0x203c35d80530785 0x14e2c487110e1e)) (q (w 0x1eca07bc50b09f1 0x12ac04f8053018e 0x206a032c0650952 0x25c45c83bb0b42) (w 0x21c43ba409f8e92 0x29a405f80c790e6 0x27e3848927013e 0x2a4429c849507e9))))) (q (q (q (q (w 0x24443a181018cd2 0x16242e48711101e 0x1d143a380970722 0x161c229843b0eb2) (w 0x172403b8048822f 0x1dd4541839108f6 0x2cc1e084130f46 0x10fc4f780bf0176)) (q (w 0x1aec37684450882 0x1c443878673101e 0x27c08b85890e2e 0x2fc534404980ca) (w 0x244203bc7990e96 0x1d0c377809f901e 0x1d540f588c511f2 0x2a5446f88f31036))) (q (q (w 0x17242b485a10a62 0x45e3a4838b1172 0x203c2f18aa50881 0xaf42c48a570e22) (w 0x1c243ac8747022e 0xa7c1a5411780ee 0x4ce1c583bb076e 0x21cc3cb8135837a)) (q (w 0x14c5348137817e 0x12425584a9022e 0x126384806500ee 0x19608a80970f39) (w 0x12208bc0af14d1 0x21c43ae406580ca 0x4ee3b987890186 0x1dea0a6c2bd14ad)))) (q (q (q (w 0xc09d82b70356 0x1ecc534804900ca 0x4ee0a68a4c80cb 0x1c44019880f1131) (w 0x1f6a0a9c5890382 0x21ec4eb415586aa 0x56e3f7829f0556 0x5343c5416f8382)) (q (w 0xfb43ae8a4d12b2 0x203c2f184411222 0x1e543c485890e22 0x210c48841738006) (w 0xef41ad87da82eb 0x1d920bbc2b70776 0x5fe3cd81798186 0xeec1c782b7118a))) (q (q (w 0x5cc0e08a69056e 0x19425584a902a6 0x1d6a024c7b30092 0x267a032c1bd0362) (w 0x1d4c0a9ca0906aa 0x2ec0a9876a82e7 0x1c2405780b502e6 0x1f6a0a9ca690092)) (q (w 0x143c2e4854d0a4a 0x1d0c0de8101056e 0x10ec3a987470186 0x54c384858708a6) (w 0x29a40a9895d0092 0x54e001878e8203 0x8ac38580590429 0x77429281738462))))))) (q (q (q (q (q (q (w 0xadc3cf850f0fb6 0x5ca0cec38f0716 0x1dac0ee85250a1e 0xe2c15b834b0fb6) (w 0xeec0ce80c3071e 0x4c15b81c1077a 0x4e024810102a6 0x12628781dd146d)) (q (w 0x4e3d9801314d1 0xba41a785691409 0x7842c18a0906ce 0x5ce41e89168203) (w 0x20340d4807f0309 0x1fe53981050732 0x166c45c809b026d 0xbb406341378176))) (q (q (w 0x31e05d80af00ca 0x21ca029c4a900a5 0x14a0c2c43b0be2 0xda409b80c70956) (w 0xa72029c7090b4a 0x10ec02980bf0186 0x4c534858708a6 0x31e40d83b280a7)) (q (w 0x10ec14e80c306d1 0x282433f41378b4a 0x4dc05d818506b2 0x29a42d2843b015e) (w 0x1c24009858708a6 0x206c1dd405380a6 0x20741ae834d0fb6 0x14c0a981c1026f)))) (q (q (q (w 0xe0440d40538026 0x29a20c2c3bd076e 0x1dc42487630176 0x4c029859b0e96) (w 0x6761cd89fc80ef 0x620d1c4bb0995 0xb2c1ce40198afe 0x6940ed89a8834b)) (q (w 0x642bf82e705c6 0x214c50a839c8353 0x1e3400c81a906a2 0x21320d4c0af0006) (w 0x6ae25985bf0a8a 0x24c50a89a10739 0x6dc0d5835306ca 0x1e6406187630bb2))) (q (q (w 0x1dc534859b0352 0x1d22009c0530026 0x1de3cb8053817e 0xc94181818114c9) (w 0x6064328241059e 0x6a63a280bf0ee9 0x2a842f0802f08b5 0x116a0e4c0b301de)) (q (w 0x3f42c081ef15d2 0x72e54183ed06e6 0x4c0e8c5cd0f89 0x76627081fa83a7) (w 0x72654181c907d9 0x2a7c01b888d0b8d 0x12a40e541e99602 0x26ac3bd41cb8956))))) (q (q (q (q (w 0x214c50a81a483e3 0x7842bf8a0905d2 0x7d61cd89fe834b 0x1d1a0fccb0703a5) (w 0x7fe43987430186 0xf040e58b0b0351 0x6c2c384530876 0x1d4a0d4c1ff0946)) (q (w 0x6a42bd879f017e 0x1c3c35d87170ce6 0x7fc2518077087e 0x1624388880f0882) (w 0x6a60e9801303f2 0x104c20c838d03f5 0x166454182370342 0x18fc376870708f6))) (q (q (w 0xc9c2da81aa8343 0xc0d084c505b2 0x1c3c2f381d30b4a 0x4ec36c82a50296) (w 0x10fc00d814d0bba 0x1c444078441016e 0x1e9c15e86e3036e 0x4c2c487170ce6)) (q (w 0x1b8c15283c90352 0x4ec15e86950db2 0x6c38b86730f36 0x1c444078441087e) (w 0x1e9c00981f90b12 0x1c44407844102fe 0xc5a009c1f90b12 0x24c4ea401b836e)))) (q (q (q (w 0x7fc25181a1907a 0x1624388880f0882 0x1d920d4c8fd072e 0xf6400341fb836e) (w 0x16d453083c1071a 0x220c25485350f82 0x1bb4220843f0186 0x1c44387880f0d76)) (q (w 0x2134298879b0b12 0x4c0d4811505de 0x6aa003c1d303f2 0x27bc33d40138126) (w 0x1d844f787428353 0x161c58587768357 0x1c3c35d81ab0352 0x10ec54184130b12))) (q (q (w 0x11dc241858708a6 0x7220d4c0070912 0x1c3c05e86190d76 0x11dc2c48afb0e2e) (w 0x1e920d5c4ab000e 0x1c243a481ab016a 0x2f457385e0816b 0x3f43f1811f01ca)) (q (w 0x2f4073811881cb 0x7bc17f80370bae 0x203c35d80e502e2 0x1c3c38a86730c32) (w 0x28442c487170e22 0x1d2a072c0fd0006 0x19a40de80e78b9a 0x114c21d80b501ca)))))) (q (q (q (q (q (w 0xfb435284830b0e 0x1c23b84890956 0x1d840728742816b 0x12ac35283ed016a) (w 0x1c23b84890352 0x114c5858786816b 0x5c63b884830b0e 0xebc2c181e1158d)) (q (w 0x24942cb82990fa2 0x1b8c54f82bb0ab2 0x1ee43a08ae706e6 0x61c0de81bb023e) (w 0x19cc34480f51422 0x1b9c40787170c32 0x162438786bb0e22 0x2f405981710cd2))) (q (q (w 0xfe44078443015e 0x104c2c48b0f0e22 0x1ec43ac87711422 0x161c229843b016a) (w 0x1c2400384770906 0x104c0c48a82816b 0x2ec50880f512ca 0x123424587b10eb2)) (q (w 0x2d60038477016a 0x120c05a80290eed 0x2cc0f44029800e 0x203c35d8443017a) (w 0x1c3c1fc86d90ce6 0x2c3c25687170e22 0x284407a84130b12 0x169400384770612)))) (q (q (q (w 0x284401840b38b36 0x2cc2458a830826 0x1c23b84830052 0x122c0d54029816a) (w 0x1ff43a4809b0f4a 0xc60038483016a 0x1b8c2ac859706c5 0x203c37384431492)) (q (w 0x162438b87110ce6 0x11dc1848b0f07f2 0x120c3fe859b0b4a 0x110a059c4ab000e) (w 0x3043a98171878a 0x203c35d81cb0af6 0x1c5c388870f0ce6 0xfb4072874b0b12))) (q (q (w 0xc4059848b0d4a 0x2d43fe80290956 0xa600384770906 0x1e32018cb170f89) (w 0x37c3bd40338066 0x56c3b140b38f66 0x6c00180b30eba 0x1c24180310b9a)) (q (w 0x11843fc40318052 0x6b43c380b38afe 0x27a43c640b58382 0x214c0fa877a81bf) (w 0x38c3e2857f0ff2 0x1c3c35d841308b6 0x122c54180b50b12 0x11dc2418031091a))))) (q (q (q (q (w 0xca018c029000e 0x1d7406781b70b9a 0x1d8a019c48d0006 0x7040db80b58b9a) (w 0x9fc3d941a9891a 0xa40d485cd0906 0x56c05a41ab800e 0xcc0d481ab0393)) (q (w 0xce0148007091a 0x120c3d887350165 0xcc018816b000e 0x15ec1e287908353) (w 0xdc0e581590886 0x1d742c0845b0916 0x20d4339880f0d76 0x166c38b87110e1e))) (q (q (w 0xc3ca80df0b12 0x3f425580070906 0x165c2ac86e281bf 0xd8c339880f0dce) (w 0x1dc42c487170e22 0x5662418b0f0ec6 0x704059c0b30f71 0x1d042bd873c8357)) (q (w 0x208c19c83af0532 0x110c1e28abd03ee 0x116c01b82c30182 0x1aec2c086e30396) (w 0x1c3c3448673101e 0xdcc2c487170e22 0x6fc0ac848b0356 0x120c0c381c1036e)))) (q (q (q (w 0x12ac0b5800708ee 0x9fc4c640c181fa 0x1dc43fe876282b3 0x6943df415982b2) (w 0x156405785970f8a 0x203c37386e30886 0x162438b87110ce6 0x2c3c1fc8159073e)) (q (w 0x56c05941598906 0xebc14c89a48167 0x2af40fb88230672 0x1b8c22d80370586) (w 0x1a2433986bb0b02 0x6342c487170e1e 0x56424580b306e6 0x6a407e80df0182))) (q (q (w 0xc40b584ab0066 0x1c23b84830052 0xc6428897c8053 0x1d7406781b713ce) (w 0xce16480030e12 0x2d201bc5cd0ef1 0x12340328037034e 0x114c21d8669000e)) (q (w 0x19600384830b0e 0x76c41e80790301 0xb244a282e30aba 0x2ce41e89c480f3) (w 0x306164835f10fa 0x20f40ed82af0451 0xd3a06fc3030076 0xb2403c835f0166))))))))) (q (q (q (q (q (q (q (q (w 0x44c10380de80f3 0x3c10383070592 0xcc03c80cb01b2 0x5ac0038483091a) (w 0x114c01482c900ca 0xc0c103800e80cb 0x97c47f883d0152 0xb240b4816305c6)) (q (w 0x19433440798fae 0xa4019807b016a 0x161c0038483091a 0x20aa032c43b08a6) (w 0x1ee1cb883d069e 0x9fc2e680c100f1 0x2d203cc0cf036e 0x19403c81c90382))) (q (q (w 0x1c241848d0066 0x209400740338052 0xcc01687c480cb 0xa601480070906) (w 0x2c141f680e51505 0x104c00384770912 0xa43cd402d9422 0x171c1cb80128053)) (q (w 0xbc02a40338b36 0x116c08e818f078a 0x17bc077811b0232 0x122423b8b051506) (w 0xabc120402f8886 0x4e418a40798546 0x110c00e85d703de 0x53415e813b05ba)))) (q (q (q (w 0x1c5c2f386730e2a 0x2ce30e8711101e 0x296a05ac0ef13f1 0x175c16082db0652) (w 0x203c22183c50976 0x1b6452684428183 0x11dc54184ad07f2 0x1b3c05986c88197)) (q (w 0x53423b80cb029e 0x1e92059c711101e 0x1de206fc77704e2 0x10ec33481a7037a) (w 0x1c241858708a6 0x20342b488b881cb 0x37c072875b0ec6 0x1c3c35d845b01c6))) (q (q (w 0x120c2c384530876 0x11dc2448a830826 0x37e2e68589000e 0xafc04682470689) (w 0xb8433e8629033e 0x5c367812105ba 0x106c0a78015003a 0x203c06584430822)) (q (w 0x430c85e70bfa 0x16240b687170e22 0x5e0148007017e 0x9ea046c3c70eb1) (w 0xccc31b85ff03fa 0xafc27183a70742 0x104c20d84190d8a 0x48416e868705c2))))) (q (q (q (q (w 0x740008b0f091e 0x5c0b683f9002a 0x179c40786ed0886 0x1c5c388870f0c32) (w 0x37c04680bf0b12 0xa400384770006 0x1d2409a874a8003 0x5c40b640178e86)) (q (w 0x203c35d8119005e 0x1c5c388870f0c32 0xc05f858901de 0x32e2558029000e) (w 0x406585cd002d 0xe5c0d040df8e12 0x1d2406f875911fa 0x120c00080cb0e86))) (q (q (w 0x6c43bb4001800e 0x166c1d188b90197 0x1f4a06fc6690fea 0x71429a87af127a) (w 0xebc1b586690b92 0x1b8403382930106 0x186c09e815d049a 0x7427185d70bea)) (q (w 0x65c2e082e10ab2 0x37c1cf8335141a 0x106422d80f301d2 0x1bb42218a830826) (w 0x179c30f880f0d76 0x1c5c388870f0d12 0x114c21d808d0b12 0x52c23b84830b0e)))) (q (q (q (w 0x122c24680290186 0x1d2a033c0070002 0x20e3a48759146a 0x236077818912c9) (w 0x1d5406083d90719 0x179c37688e90ea6 0x1c5c388870f0af6 0x166c42685310b12)) (q (w 0x2343ac80830d4a 0x123424580670956 0x11dc24180010186 0x1e92000c029000e) (w 0x19e3c5876102ee 0x20e3ae89590f19 0x3063b081b700cd 0x37e0e081b70ec5))) (q (q (w 0x20c072c1330f65 0x4ce06f80030182 0xeec11f82ab10dd 0x4d61c581851172) (w 0xb442d281330ec6 0xc06080830052 0x1d8a099c00101be 0x4cc0af8a350066)) (q (w 0x120c00180c101be 0x17340008115000e 0x4cc01987c48267 0x40fd84830f4e) (w 0x2bc5214133800e 0x1fe082807f101a 0x1eca082c1330ec9 0x4e600081338382)))))) (q (q (q (q (q (w 0x104c20c84e3081d 0x4f60d687871506 0x53e1d782930e6d 0x215c0ab882306ea) (w 0xafc00e813d0956 0x1bb450682e10ab2 0x1c5c38786890bce 0x4e419a87010b12)) (q (w 0x423b8187037e 0x122c24680290186 0x1ec209cc007020a 0x1e3209ec7a5026e) (w 0x5663ca878b146a 0x1eca09ac1350f71 0x56409e8135146a 0xa40a582d10006))) (q (q (w 0x4e40038105091a 0x38c51f8782826b 0x104c20c845b09c6 0xf644ab41599506) (w 0x175c07d845b0f8a 0x1fc0ac84ab0d4a 0xb0400e81530f4e 0x283417082bb0ab2)) (q (w 0x1c3c2f386bb0dda 0xcd438085890e2e 0x12342458139026a 0x11dc00081050186) (w 0x1d2a000c029000e 0x114c21d8743010e 0x1eca03fc4830b0e 0x21e06f876502ee)))) (q (q (q (w 0x1c000802d00fe 0x1c1a016c5cd02a6 0x1754355863903b2 0x110c06280b70276) (w 0x116c1bc837707f2 0x3f43f68b0f05fa 0xc01680b30956 0xaf40a6800708ee)) (q (w 0x1c4440787170ce6 0x42c4870f0d76 0x13140eb402d8052 0x1744355862b0e0e) (w 0x54419d83150bc2 0xb6c221801d065a 0xb4061848d103e 0x1c3c38a85e7101e))) (q (q (w 0x53415e87170e22 0xc01480010b12 0x31a000c00708ee 0x240c4094007827e) (w 0xa7c15581808053 0x280a016c38b076a 0x38c481407f81ea 0x1e243c5878d1406)) (q (w 0x10842e140b38006 0x3164ec813c816f 0x1f82063c83d10c9 0xdbc38340fb8a52) (w 0xb6c2c985e1098a 0x24ea082c44305ba 0x1e4c12088f9059e 0x293c4b485310a76))))) (q (q (q (q (w 0x15ec07d8791107a 0x1e940de8066826b 0x450140678296 0x38c16480288273) (w 0x32e07780ca8053 0x1d243d2879702b6 0x240c014874a8277 0x28e42dd402981c6)) (q (w 0x1d1c3cc80ef0716 0x4e4071813b0052 0x1fc3a640298e12 0x1e5a014c0010052) (w 0x1eca09cc7a502de 0x546059813b82de 0x4e441f89d90f31 0x1a2059c1510166))) (q (q (w 0x3f43b9839103ea 0x1e2450181c101c6 0x16f2034c0030f1a 0x4e62cd857f10a6) (w 0xa4059813b00d1 0x1dda014c79b0002 0x1d243d880ef1356 0x1e1c077875880d3)) (q (w 0xb2440680190167 0x280c08b80e300d2 0x1a600080290b9a 0x1eba08bc9e30e85) (w 0x214c00a80a11502 0x65c2de84430242 0x15fc24584870176 0x1d243d8859b0136)))) (q (q (q (w 0x5622b80350906 0x31c40687ff0165 0x203c35d80150592 0x1c4438780e30c32) (w 0x17342c48a030e2e 0xa400080690906 0x173448a40158e12 0x543a38a0301de)) (q (w 0x1d6200ac0290002 0x1d143a385cd1356 0x1fc0148a0301fa 0x209200ac001002a) (w 0x643e240698592 0x2c7c3c540198f4e 0xb24032409b8006 0x6406480d30f4e))) (q (q (w 0x6650180e30136 0x6407e81f10f89 0xa400a85cd1406 0x94200ac79b0002) (w 0x13145234019803a 0x742d684850e0e 0x2444220844308ae 0x62014c81f05b6)) (q (w 0x110c22082dd020a 0x2fc061801680cb 0x19e03387608137 0xb742d684c50e0d) (w 0x260440940a18dfe 0x291a059c0ef01c6 0x1bfc16e80a1003a 0xaec05980668143))))))) (q (q (q (q (q (q (w 0x244424280170142 0x1c3c38b85e70006 0x1c4440784430882 0x26c0008a030b12) (w 0x4f200bc0150e12 0x19e3a487a50196 0x3a405982bb00c9 0xd7401640a1806a)) (q (w 0x1d2c3ac859b026e 0x114c03380c70142 0x203c00b80e30136 0x1c5c388870f0bce) (w 0x1c240008a030b12 0x5e00088db002a 0x192003c34b000d 0x1c3a181ff1222))) (q (q (w 0x25c556818303ea 0x19cc2f3880f0e8a 0x1c3c07180fd01f2 0x1d2c50187170e22) (w 0x1fc15e8589029a 0x541688001002e 0x128c07d40078e12 0x5c41e88fc802f)) (q (w 0x2fc03b81ff0eb2 0x280c2e680e305a2 0x5e00a80070002 0xb63c3808900c9) (w 0x7ac10484e50f05 0x20f4527830b0a62 0x19429485590576 0x24f43ad87e10dda)))) (q (q (q (w 0x179c0718709005a 0x115c2e680350e2e 0x1104241870f0d76 0x3bc2c48711101e) (w 0x1d343d38a0301d2 0x400a8007002e 0xebc1b58304805b 0x17b432980550526)) (q (w 0x1342ea85dd02ae 0xafc1708121003a 0x283419a81970576 0x1d3407487a7005a) (w 0x5c220844307f2 0x186434480e30006 0x1c4440787170bce 0x1c3c35d8457006a))) (q (q (w 0x540038a030b12 0x173400340178002 0x4e0fa8012805b 0x38c01687590946) (w 0xaf45068743034e 0x1d142c487170bce 0x540038a0301fa 0x1e000801700fe)) (q (w 0x30404180e50ec9 0x30c00bc0df0006 0xfd2016c007002a 0x9640b4804d8942) (w 0x4fc0a083b90482 0x60c2e484230696 0x1d741c8883103ea 0x3f4043878d0ee6))))) (q (q (q (q (w 0xc0168a0301c6 0x30c06f80af0002 0x5a016c007002a 0x5e003801502ea) (w 0x179c40786bb0051 0x162438b87110e1e 0x540008017057a 0x7044174017805a)) (q (w 0xa63c6878b0f2a 0xc01480c50f65 0x41455340298266 0x1104221801d0496) (w 0x179c407881f05b6 0x1c5c388870f01f2 0xaf42c4814d1406 0xc01680170052))) (q (q (w 0x5e00380150002 0x1e543ae84a30269 0x9943f040298f16 0x31c3e287650946) (w 0xc01481fb0f4e 0x162438786ed01c6 0xa606180af0b9a 0x1f1425180130ef5)) (q (w 0x3f400d80e30b9a 0x400b8a030052 0x1d9400380150186 0x53a009c0150186) (w 0x9440ab865304de 0x294c00e85dd0bae 0xcd416082bf05c2 0x61c0df81fb141a)))) (q (q (q (w 0x1c5c2f38689022a 0x203c2218441006a 0x1e9a00dc5890e22 0x110424187c50066) (w 0x28fc3e040298eca 0x175c35287a707ae 0xaec16082e1003a 0xa45068335090e)) (q (w 0x179c071801b02a6 0x115c2e680350e2e 0x4501870f0d76 0x110c22083f9000e) (w 0x1624388880f0026 0x2a9a003c015002e 0xb6c082801d0666 0x1c15e80f9103e))) (q (q (w 0x173400984410886 0x203c35d8457006a 0x1c5c388870f0bce 0x5400b85891406) (w 0x902000c0010006 0x142c37240038702 0x28fa003ca3f0ada 0xe1c00140138592)) (q (w 0x203c25d85968007 0x6f443340158dce 0x8a412b883c802f 0x297c43d401b8606) (w 0xfc117401d8592 0xb629b84f48053 0xce120886f0729 0x12da01ac6bd13dd)))))) (q (q (q (q (q (w 0x1afc08c403f885a 0x19b4338880f0c2e 0x22ac296824080ab 0x8c413e88531382) (w 0x11c45154065845a 0x17402c800e80cf 0x1de067895e80b3 0x1022032c1e100c9)) (q (w 0xae26b84d30056 0x1f0a026c4950099 0x14a453c407f8002 0x21e510807e8107) (w 0x2914287805900c9 0x196043879a80b3 0x21e12082050059 0x136c21080790051))) (q (q (w 0x82451f8007059e 0xa64c482e0800f 0x3a017c413005d 0xe644254089918e) (w 0x19c3a64097943e 0xbc220409b80fe 0x185c35b89ef08b2 0x1f7433086670d76)) (q (w 0x85c19b87a701ea 0x1fc03280bf012e 0x46a017c09b0f66 0xb0458040978322) (w 0x1aec1f682db078a 0x1214255881910da 0x1bac30986110912 0x64408d80a1910e)))) (q (q (q (w 0x1dec3df87c101de 0x1ecc03280bf066e 0x1fc50f8575143a 0x221a017c09b005e) (w 0xbc3e240b381ea 0x3060de8176805f 0xef2062c2890bd1 0x312063c1b50696)) (q (w 0x6f446283bb0476 0x32e2ae88b8818b 0x32c2c540df943e 0x1ae42f387dd0f4e) (w 0x3143b28911067e 0x1fc0178513056e 0xbe032809b0982 0xbc03f8aa90f7d))) (q (q (w 0xf64528402f8f8a 0xb601682408137 0x203c436801905c1 0x3bc04b40199032) (w 0xbc321807e812f 0x1fe3ed88fc805f 0xc1a062c549054d 0x206c11740cb814a)) (q (w 0x191c378824881cb 0x3a615e81cf0cde 0x86010803b00c1 0x120201dc66305c1) (w 0x3e62b0855d028a 0x21e207dc5010345 0x150c52741058ae6 0x41608287c28233))))) (q (q (q (q (w 0x90208cc5290231 0x66c4c54133933a 0xb2438c413580a2 0xce1a78032826f) (w 0x1a046c0b90119 0x73c12440078a16 0x16602c81008277 0x4064ca87eb0af5)) (q (w 0x4ee37686470275 0x46a04dc09b09cd 0x15643f4413d832e 0x73201ac0f5006a) (w 0x21fc3a6413f8506 0x53e0d384b2829b 0x21a0a8c6df0f1d 0x1f02043c07910d6))) (q (q (w 0x414000815389fe 0x40608089470f7e 0x1b82082c1530f7d 0x55e0ab82e103aa) (w 0x23420acc819152d 0xf2c1fa415d8372 0x50e0a183f482bf 0x24ba0b6c0f5111d)) (q (w 0x112417040ff81fe 0xf4c223416f8db6 0x46c33189f282e3 0xd743ed890e8237) (w 0x140c0f989f082eb 0x16220bbc0f5057a 0x76c17241819556 0x5d404187da8307)))) (q (q (q (w 0x3f407a87448107 0x2e401d812081fb 0x15f443c403b866a 0x14f41c785c8830b) (w 0x15f42258170833f 0x7cc01a41718936 0x37605280dc806b 0xea0d0c809156d)) (q (w 0x1fc201dc197039e 0x6143dd41198232 0xaa412041858202 0x3941c08a748347) (w 0x69605c896481cb 0x8a20d4c20912f1 0x77c03b82a11136 0x6ae02f81b300d6))) (q (q (w 0x2674279886b0481 0x17142b2859f0b42 0x6ce1c585351166 0x6e62ad85630b19) (w 0x170c22e8a1909d5 0x16342c7855d0ac2 0x119c22e41bf88d2 0x158422e41c5885e)) (q (w 0x72e11383b48393 0x24420e9c1ed15c1 0xf8a0eac0c313f6 0xfcc53b41d79432) (w 0x4043de81d98b3a 0xfc40c287c683d3 0x1f220ecc1d903d2 0x1ef20f4c4ff139a)))))))) (q (q (q (q (q (w 0x7643dd818508ce 0x66160801883db 0x7c60cd81910e5d 0x1e3a0fac35d13a9) (w 0x14456141f794fa 0x7ee20e83f483f3 0x28a20feca6d05fd 0x2408841ff88d6)) (q (w 0x86619f87f2840b 0x73652580470399 0x274c1dd82cf131d 0x87e0ce89d2843b) (w 0x3c2110cacf0b19 0xaf40d040f18362 0x88e28185888343 0x1992113c41d07c5))) (q (q (w 0x4ee15e86610276 0x12d2116c5e513dd 0x117408882270362 0x100c258411188be) (w 0x8ce24884b0845f 0x444210838b0b91 0x72c335411187c6 0x76164801d0606)) (q (w 0x167c2d0808709e5 0x23a429a850b0aca 0x72e1038228810f 0xeba034c10700d1) (w 0x1a2425d8aef12aa 0x8d638786ed0e2e 0x752116c22d0fb9 0x185411241d5867e)))) (q (q (q (w 0x8de28684d0844b 0x12d4248849903f5 0x258c40f41fb8962 0x9161ee845c8473) (w 0x91e05280a902c1 0xbf2124c47f0291 0x3a615e81f301d2 0x92e291850f0aa5)) (q (w 0x1132040c28b0101 0x28644e340dd81ba 0x8fc51c89d2849b 0x287415c815d076a) (w 0xd2c1dc415d8716 0x74e16181d2849f 0x31e0da87e7018d 0xbec17f824303a5))) (q (q (w 0x6ca0dac36b0706 0x10cc1f141b389fa 0x108c04041d3916a 0x292c0e683e08103) (w 0x94e3f2845c839b 0x244a12bc41f083a 0x166c43440d581aa 0x1bb44c1815684b3)) (q (w 0x8d405c81a50bce 0x1d3c3b387170e1e 0x61c19380930b12 0x12bc25985bf08d6) (w 0x1f24307842b0a4e 0x15ec0f4825907ea 0x21343f5828903da 0x166c3e388fd132a))))) (q (q (q (w 0x24e2e687cd030a 0x9e013840b07a1 0x15442e185a100f1 0x55e0fb811c80f3) (w 0x696164831d05cd 0x29c0d280ab0fa9 0x2943ea40a78b06 0x15c418f8323128a)) (q (w 0x160c16484bf014e 0x8344f08240814f 0x2ae0538583097e 0x32e05582c90195) (w 0x794269826305d5 0x32c01681a58b06 0xb2425f80a70156 0x90421c88fa805b))) (q (w 0xac29283f305d6 0x240f384d307c2 0x232c107800f0b06 0xb2425f84f509e6) (w 0x4c535005a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,106115691372716),(2,12819202207),(3,1040449173949063318),(4,70126220964852522586398901),(8,6678424000340991131676),(9,1040432131384615062),(10,15385052988466640101453),(11,12953510045),(12,1032472219045714252643984113670),(13,57128497286855859746668680),(14,9002880407164230738089),(16,574457377200226669261870989449),(18,125355601207437),(19,14228693133),(20,18135842811238431282348052),(21,73753035317191154599231637),(22,8560329707621518319763),(23,92915712581717),(24,544748932320315260028465684628),(25,815247201609703581),(26,31435871731111196889522201),(27,864777998263328798),(29,30527775260712291088408584),(31,120960775880849),(36,125907236135081),(38,14832746653),(41,6715299436706505596949),(42,93997672215712058747043860),(44,8449473576404574740628),(45,7969808679346279424133),(50,761165517469425716),(51,16711491737),(52,824258248953766023),(55,62871706505693199774892168),(59,815247201072816281),(60,130857454665897),(61,7047480494406002516116),(63,16980123820),(64,131402243891334),(65,139104932602047),(67,1892521),(68,896316943107244164),(69,108202919607636518030991401),(70,36573843357952170841579545),(71,869299193835159709),(73,954829648368926785),(74,7674624745369370738828),(75,10330568530181138620436),(77,59485062437019035182344139724971720708),(78,235235811099388466403981189126),(79,1878069769794920477),(80,25669016442412009104552095826994144634952711585812),(81,103365100077108),(89,27808503967441503524167700),(90,10330568523584068886553),(91,16778911943),(96,12953395357),(98,15637946545),(99,106114684526745),(104,689132662241525788),(106,73752444949314401802985605),(110,40546078795684046724044777734865608836),(111,136902151168169),(114,8560158545545971155080),(115,864774699728445464),(116,3800484172986658922518),(117,119996218156261733401092121),(120,106115154387103),(123,127006881947814),(124,1103502869683200157),(125,13134568225872583925796),(126,711652309847171095),(127,11437373169107428777991),(128,16979255381),(130,126459139006569),(136,4665489063924366814906339290136710),(139,6678405983748827086872),(140,139103859024055),(141,18135916674775919785852948),(150,65289927183388373549236359),(153,8560329705972452221100),(154,257511174986999933356833144849),(155,959367338091946117),(156,139102986346670),(157,11400551763843150684201),(158,10330469431197724491796),(159,127008962502831),(161,9224362942036186472595),(166,85772108210197),(167,120960239001757),(168,125355600846953),(169,126451958227045),(170,106115691421877),(171,84631006163659118514192404),(172,126034501659974902867107860),(173,106115020169376),(174,76171513983565690840613009),(175,1031444175731146949),(182,819741999438700567),(183,567642167764628043597491691458048284762148),(184,9335079440773625299148),(185,1499308),(186,16980123837),(187,36573806464465124410597401),(188,85767611654165),(191,98966516178965),(192,36574064795469738422878230),(193,9002857884217955950761),(194,2072663),(206,1433759),(207,13893116079),(208,26296424243129542303227924),(209,102266461061265),(210,70126147164347284642439316),(212,1040435979809628329),(213,6678482549341814923397),(217,127006546518121),(218,6288024879719256187144262660538372),(220,1121515067424563350),(223,2040023),(226,14430150854),(228,134704671678662),(229,6752301057431852613767),(230,127008962691278),(232,16912425025),(233,1035948325315731662),(234,562996686222671901),(235,8486475169637500305607),(236,16980336856),(247,1396163717401862163),(248,711647910324084761),(250,139102986444973),(252,10330361345906179227665),(253,118761551618208),(254,4464580474287509782550),(255,118211460210841),(258,6715326495144419672197),(268,11363757329598631878681),(270,69520355926838175625183392),(271,8486358058452854833311),(272,1121515067223236774),(273,206716307038249),(274,257506036793989633953746829320),(275,126457864577158),(278,26297272838395678129823769),(279,118761283231904),(281,120411020501152),(283,9187577552925684768964),(284,4464580470439084851220),(287,1135011022027219100),(290,1040450275608510671),(291,6936696433976968110220),(292,995397782834733202),(293,1031438677635891369),(294,8818579613909146812615),(295,7121298993149788815517),(296,102762384398875186411126788),(297,130856380981446),(299,118761685917903),(300,16980541660),(301,130857454665901),(369,103366241058964),(388,684615316571127832),(419,1098978926540275860),(423,103915996954781),(432,16980123829),(454,13208364209916567396422),(487,8560320698775009263749),(512,130567973429475023482552332),(514,130857454641328),(538,118761685704851),(551,9003002017000365522965),(552,1396149973036736534),(561,118210789040281),(594,16980287693),(618,1062977070777794724),(630,5071179339308647699668153648078982),(631,16711999714),(675,8818611126460476784800),(701,16980418780),(721,9003029041897000100018),(745,207264116547604),(753,1878069770868924493),(755,3547445),(779,3514649),(780,3547417),(784,3514655),(801,16980582569),(809,222105241501740),(817,2531609),(821,1098981675453816996),(825,3547447),(843,8560329705973257527431),(845,3252551),(850,217709342736460),(857,154487222747158),(859,3514709),(861,3383639),(863,3514711),(870,14631403710),(874,100615582834820),(878,1134992872366907445),(879,125352446599209),(884,3481957),(886,3383655),(894,886458763938104537795170590758),(895,4464580473187864035348),(898,972865490711134341),(902,1824010081726464031),(909,9002835366219214913669),(910,14765719759),(911,100066161860671),(913,26296534923593984560586772),(914,127008761110697),(974,12953493664),(1002,104465887043734),(1003,846776247090651269),(1004,6383316631413488566420),(1005,12953575596),(1007,3383607),(1010,1949907),(1013,16980353230),(1014,11437373172956055117855),(1019,14563876984),(1025,14563876948),(1026,14430150806),(1031,3416405),(1034,16980582616),(1036,3416373),(1039,1387138925356941332),(1043,16712114228),(1044,16442654772),(1049,453139858071396603970599354503),(1051,169880721203220),(1052,31435797993682745161973780),(1054,12819292332),(1059,118761685434515),(1062,2072814),(1068,1121496924677243028),(1069,16712007893),(1072,134706147893431),(1075,106115154313373),(1077,8781695134059420057773),(1079,16845750444),(1082,16712007861),(1083,11363577185613537116185),(1085,106115557138606),(1088,1098977826827509908),(1089,16978984990),(1090,154487558414356),(1091,3394583733124747935764),(1092,11437274089914821238809),(1093,16980492478),(1096,62870636653085369849487502),(1097,86867257270295),(1098,9297978755151536250903),(1102,7084252354570109820981),(1104,869299193835159697),(1105,1531292598487195668),(1106,16712106197),(1107,2040037),(1108,16711868597),(1110,2040021),(1111,16712106215),(1112,963857191877664901),(1113,15503728817),(1116,16778797239),(1117,79167588868105),(1118,1098981675319574549),(1119,106115490046112),(1120,465521675725584822268471689356),(1121,106115020202144),(1122,106114684666013),(1124,16711999704),(1126,972869339471618183),(1127,73752444805181622010978437),(1129,106115154485408),(1130,14497210528),(1136,103366240837765),(1137,126451958226985),(1138,968361891083763848),(1140,2048231),(1142,1040432131183132807),(1145,131403921899695),(1147,100617462079638),(1150,2072766),(1151,100617462055062),(1152,15503646879),(1155,16711876789),(1157,954848893111279751),(1158,104465887043719),(1163,1556652),(1164,16846012620),(1165,15973597388),(1167,100617461948569),(1168,11678351519),(1169,1121499673590669476),(1174,108202698242201285109932073),(1179,11437260579116945760281),(1182,16980041887),(1189,12953510069),(1190,93091014645392451370721300),(1202,4464580457792821968916),(1203,4464580457792821968904),(1207,127558852673712),(1210,100617462005910),(1215,1892542),(1225,14765236369),(1226,2072783),(1231,1581228),(1234,14765260816),(1238,103915996831901),(1239,257506036793998641153001570312),(1240,69519986937908557700579462),(1241,15503704239),(1242,118211593429015),(1243,117110136283270),(1244,106115489857681),(1245,40546078726349731936860903593536077972),(1247,130307430326404),(1248,1031427681311695017),(1249,127005875388591),(1252,981886983952621719),(1255,16711590041),(1256,16711983320),(1257,8486358058452854882472),(1260,106115154387104),(1262,127558852845766),(1266,9039940530147129966760),(1267,12282380460),(1270,1531276106215890964),(1271,1540278906014588953),(1273,1387141674270367764),(1274,18135842874288826065534996),(1275,120960776151193),(1278,1556655),(1285,1695934),(1287,120960574824601),(1291,4501446939737518915604),(1292,118761685926023),(1293,120960775872669),(1294,2040039),(1295,16712106153),(1297,118761551298717),(1298,118761551667360),(1299,120960977617050),(1300,118761216024729),(1301,16711876777),(1302,1117020816129425449),(1303,8486475169637500305542),(1306,16980123831),(1309,12282224790),(1312,959366238378950809),(1329,8560104494653659848837),(1331,5571461702991948750868),(1334,20871848040),(1335,1556591),(1336,106115624206489),(1340,139104932954300),(1341,126455112474729),(1342,83572547723273),(1343,16443564239),(1345,427891447858561054),(1348,1396163716931960851),(1352,13758627997),(1353,139102651064516),(1357,1540281106178498585),(1366,93698872323617310477033496),(1367,11363649242107862130708),(1368,6247229764068414440926157362839558),(1370,137454926880940),(1371,11437373172956055117849),(1372,36573843357957120254713887),(1375,11437445230550093045801),(1376,93695551328666361425813529),(1380,117111948312733),(1384,31131795439656287464644612),(1386,16778715295),(1393,1786065),(1401,10330568516986596392967),(1410,1783494178157273166),(1414,14765252753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12fc0f2802b0349 0x3a053c5830592 0x2ae00781e7079e 0xb425f84f5041e) (w 0x2aa004c5350012 0x1a5a055c4bf005a 0x168c09940cb87be 0x79c26b83cd07ea)) (q (w 0x160c16480a7001e 0x12fc06580ab005a 0x141c00489dd07ba 0xb60c8875a8013) (w 0x1ee2053c10711d9 0x2ae16c86dd113a 0x22e2065c3550305 0x15d411b41338b3e))) (q (q (w 0x4b6083812c8307 0x55a09ac29b0269 0x4441f24157822a 0x6962cf88e88223) (w 0x96a0a7c495029d 0x13f429a81a515c6 0xf44011823083cb 0x1240ee85530856)) (q (w 0x29ec08282af0a4a 0x5cc011c4fd03ca 0x21ba024c43b0002 0x23a42e48151027e) (w 0x1d6a043c535010e 0x1adc3f684410186 0x2ac33086670fbe 0xaf40808483092a)))) (q (q (q (w 0x10a4215891a827f 0x79641b881e82a3 0xbec3f680371129 0xde05586610fbe) (w 0x29ec27e815100f1 0x10ec0008023010e 0xaf4080803680f3 0xdc09f8142806f)) (q (w 0x7840f1879b001e 0x1e9c0828a7b038e 0x1e1a01bc00107ea 0x40436e85cd0e46) (w 0x7543dc40ab8186 0xaf408087650156 0x135c01381668157 0x3e4513856b0056))) (q (q (w 0x9e18e8321092a 0x9c05589c10f35 0x1e9c0828a7b09fa 0x21c29c83f50092) (w 0x90418e80050fb6 0x10ec01180790a76 0x6dc07040278002 0x264c039816502ce)) (q (w 0x1e6c00680ab027e 0x71c0f081e3006e 0x14190831d004e 0x41453d836b0fb6) (w 0x21bc12080490f4e 0x1e429c83f50a76 0x421d8023010e 0x421d8023122e))))) (q (q (q (q (w 0x6b4055879a800b 0x11cc0938059036e 0x114c2c384b3095e 0x92c15b80490f4e) (w 0x29ec00281050856 0x421d8023010e 0x1e6c06181e4804f 0x1d9426a81c703c2)) (q (w 0x9c24184a1080e 0x4143d380050a46 0x8c024808714f6 0x600084fd0876) (w 0x16005800d00c5 0x2a0a006c0d305c5 0x116402a801513da 0x19c435f866d101e))) (q (q (w 0x12742368a1a802b 0xae4e7879a804f 0xde246814d110d 0x272024c74d0296) (w 0x27bc22c8489090a 0x1aec22080ff05fa 0x184c308880f0fbe 0x16605f82bd01ea)) (q (w 0x1a6c35b8b050881 0x104c43b83db0cce 0x27bc22c81f30436 0xaf43ef86bb05fa) (w 0x1f1402c811d15e6 0x1ce05f80f50202 0x94410d80551511 0x19843588877155e)))) (q (q (q (w 0x2bcc08e804f00e6 0x3d415e80bf00b2 0x1f0202ac1010f8a 0x3d417e81f3115e) (w 0x43e180551052 0x1e6c0c3815a80b3 0x3043b281d50092 0x1f02039c1010f8a)) (q (w 0x8b41ea84df09ee 0x21d42b2879b066e 0x1f1401784fd0b8e 0x1e60f5836b0202) (w 0x1f0c03c80730f65 0xbf402c878f0002 0x16607a811505f6 0x13e02780bd0239))) (q (q (w 0x2284047814d02ad 0x29f408f4079822a 0x45403c81870386 0x6c43bd40878f1e) (w 0x3d41b58086811f 0x16415e879b0c32 0x6d202cc7b30ce6 0x164027807903de)) (q (w 0x1e6c07a86730c32 0x1ecc0d8878f00aa 0x6f40248764809f 0x1a9202cc79d030e) (w 0x185c35f80eb1536 0x1e633686710bc6 0x1643d988890322 0x7cc01a879b07ae)))))) (q (q (q (q (q (w 0x229c3df850100aa 0x1eec08a8a1d0f82 0x1cda043c0ef115a 0x221c09a84831326) (w 0x220417280af038e 0x15e4164817306be 0x1e3c45387bf0a02 0x22b43dd8a1d0f82)) (q (w 0x2763bd819101de 0x2fc19b81cf0051 0x1243b2809d0f36 0x45445387bf0322) (w 0x1e9c07788ad0f76 0xa63c7877b010e 0x1d9439b818b0091 0x1ecc02c801702ba))) (q (q (w 0x3bc04387a70052 0x1eec3bd878f022a 0x55a014c7c5115a 0x185c2168163015e) (w 0x19c40a784950282 0x14e40f982ff07ea 0x171c2e187c106d6 0x69c548878f11d2)) (q (w 0xbfc45e801480b3 0x7cc12d836b09fa 0x103429c84291416 0x167c27783f50f82) (w 0x2a4402c85650ad2 0x6740d389ad1242 0x20a43cd80f502d6 0x43e1878f00aa)))) (q (q (q (w 0x1f0c08087a70052 0xa43e140158002 0x1b3202ac1010002 0x2b541cc8a910b3e) (w 0x5402a8059834e 0x15a427789d2802b 0x67456a83990aca 0x3bc0c4804880ab)) (q (w 0x12608a81010f8a 0x1e9c07a813d009d 0x1864024877b00aa 0x1d940a688a30d72) (w 0x4043e28115002a 0x12d200ac0010f86 0x6ec01f404f845e 0x1560eb81c8807f))) (q (q (w 0x146028819b135d 0x242043c59f0b8d 0x10415a806d007a 0x3542b788ce8123) (w 0x2ae10480e4813b 0x68a05ec8f313a5 0x221409040c1856a 0x1562b080548187)) (q (w 0xfd204ac06d0129 0x283c24c80d591aa 0x3963ce879a81c3 0x27da075c42b0965) (w 0x38607080f98922 0x172207fc87b0f35 0x7cc0c0411d850e 0x49e23382328243))))) (q (q (q (q (w 0x90209ac561068d 0x48c04e413d863e 0x13b204ec585024a 0x15742b18861050e) (w 0x1634110858f020e 0x1fda091c38b0372 0x144c09141258b0e 0xb7a091c1250b1e)) (q (w 0x1d940bf833f0276 0x1f143dd82bd039e 0x15e42bb8829018e 0x1e9c2c680c5102a) (w 0x14343c787bf0246 0x23242c787c10a26 0x2aba062c1250b0e 0x29e2063c2bd0276))) (q (q (w 0x20c0ba888b0a8e 0x48e11f821c8107 0x1ef400a80f500e5 0x28ac3c7401588d2) (w 0x1f043df80c700e7 0x2fc00a88c913a2 0x22b415e874d0f76 0x48a00ac0c501ca)) (q (w 0x22fc4ec838b143a 0x543d3808310ce 0x1e9a00ac0e505a2 0x2e419f89f301be) (w 0x20c32187c48107 0x15dc45187ba8107 0x1adc32187c5143e 0x20e05c80830cce)))) (q (q (q (w 0x20c06fc1bd0ec9 0x1ef4024808e8107 0x37c23684690f76 0x31c4f287a68093) (w 0x158c2bb87bb017e 0x1f0428687bf0b1a 0x1e3c02488c90b1e 0x3143a680150106)) (q (w 0x287c0d880288093 0x1e6c3a6857906c2 0x5606280150092 0x1e6c00a88a90f79) (w 0x6f451140158092 0x1da400087668053 0x20e4a5879a8093 0x1e3c53d8a7d12cd))) (q (q (w 0xc00e408f8e9a 0x1e6c16485850196 0xadc1258105011a 0x1d343b280ef011e) (w 0x61c0e081bd0386 0x10ac3de84b30856 0x562001c77b0932 0x26fc2b38711089e)) (q (w 0x153c2e285890a2e 0x1e3c3df86df10c2 0x27640e685351166 0xfbc469879b0716) (w 0x259a00ec4990856 0x1d343c78a7d0366 0x2ac1048020811b 0x23415b850b000e))))))) (q (q (q (q (q (q (w 0x7040e1874d01de 0x1dec001801d030e 0x6c4259401d8f7a 0x1264215801d0043) (w 0x10ac0108002803b 0x126407540038932 0x3bc003808c8043 0x70c3a6877b1162)) (q (w 0x840c381c10362 0xe3de801d0006 0xc1c581330d99 0x289409383f48007) (w 0xfd2003c46711aa 0x4440e2401d8266 0x286400e8245086a 0x1c0e0842f08ce))) (q (q (w 0x10ac24c84ae800f 0xe0018467000e 0x1f04111809f0e21 0x28d43e2838b12fe) (w 0x1e041878f0f76 0x15a40118a670609 0x6241c588b902e6 0x53400380f10ef6)) (q (w 0x1eec3a680170eca 0x211c00740078006 0x424235812d0e0a 0x43de80070382) (w 0x2ac2001c0030f76 0x94a003c2db0162 0x5ba00bc53f07ba 0x1e6a00ec1cf1032)))) (q (q (q (w 0x98c297402190ea 0xb3406682ea8107 0x23e483879a811b 0x27e4dc81551141) (w 0xcdc0d083a50235 0x4043e280bf01ea 0x72405b80548157 0x27c3cd40b18aba)) (q (w 0x153c2928514813f 0x2de20e83dd10d6 0x1e6a062c0cf0f35 0xfcc0e940c78faa) (w 0x21e1cc80868197 0x1e6a066c25703fd 0x76c3cd40cf86be 0x3ae172879a81bf))) (q (q (w 0x1e6a077c2e70f35 0x35c3cd40f186aa 0x4463eb879a81af 0x1e6a06cc0d90f35) (w 0x34c3cd40c98192 0x36e06d879a81a7 0x1e6a091c5850f35 0xb243cd412583be)) (q (w 0x4b6165879a824f 0x1e6a099c66b0f35 0xd3c3cd413b9246 0x50642c879a827f) (w 0x1e6a0a1c8c30f35 0x247c3cd414d91c2 0x546440879a829f 0x1e6a0aac8ff0f35))))) (q (q (q (q (w 0x26dc3cd415791ee 0x56e486879a82b3 0x1e6a0aec9bb0f35 0x29043cd416594c6) (w 0x16e02d879a82cf 0x1e6a09bc1370f35 0x45c3cd416f92ea 0x4e009879a822f)) (q (w 0x1e6a019c0330f35 0x1ec3cd40318062 0x46008879a80f7 0x1e6a03bc0770f35) (w 0x4e43cd41758352 0x5fe0d5879a8273 0x372034c0690f35 0x243cd40dd85a2))) (q (q (w 0x6061a3879a8013 0x1e6a006c00d0f35 0x4d43cd41898e36 0x236046879a826b) (w 0x32a04ec09d0f35 0x1ec0ba40cb88d6 0x62e24a899282eb 0x24b20cdc1a71521)) (q (w 0x19cc37682f90ab2 0x1f120d0c7170e1e 0x7cc0d041a38202 0xdac537808a8343) (w 0x22e38781a10dda 0xed2024c0490edd 0x100c4fb40ff81fe 0x10c41fa41a183fe)))) (q (q (q (w 0x1ac06c8168834f 0x2ec0cb80b282d3 0x812059c1a3091a 0x7d403f400b8016) (w 0x49c03d830280ff 0x39e1c580e68177 0x7c2a7826302c1 0x1403180810292)) (q (w 0x1b444880990072 0x6343a1818b085a 0x16060816b030e 0x7e3d480010f55) (w 0x1e3a01cc0bf13e9 0x70407240638462 0x26615b878e8103 0xc92060c05b0e7d))) (q (q (w 0x15a407740e5825a 0x144c3c740ef8aba 0x19e033878e825b 0x5520a4c5250a9d) (w 0x11ac066416b8212 0xc0c100813e819b 0x17343ab41a9824e 0x13f401780bc8357)) (q (w 0x1d5c413858b0b92 0xbe1cc81270002 0x1d3c0d581231149 0x1f140868751005e) (w 0xbe1cc80c7127a 0x49c185811d0425 0x2f41cb89b0817b 0x95441940bd824e)))))) (q (q (q (q (q (w 0x33c03687570276 0x436093883d01ce 0x282c216806f07e9 0x21bc12080e5028a) (w 0x104105813f0122 0x2f4086830b007a 0x12020c743024e 0x1cac0ad883d0726)) (q (w 0x1601787450326 0x33c03682471181 0x49c4f3406d847a 0x104002811700da) (w 0x6343a18309030e 0xbc3a281930e56 0x3c05480e4800b 0x1b408880ef0482))) (q (q (w 0x2ec06381a90402 0x1063a1811700f6 0x20f415680df0395 0x10410380570606) (w 0x6340c9872b000a 0x61c093802f0e8a 0xbe08488e4800b 0x1063b380650ed2)) (q (w 0x1df4032802f0efd 0x1dc27e8041031a 0xab406f823102ce 0x17c0c381270476) (w 0x53c0c6877a805f 0x5040244041800a 0x34c09b817f024a 0x5540818041001e)))) (q (q (q (w 0x1a40a7802f02d6 0x6a4024402f800a 0x50400d81090602 0x4dc02e800d0252) (w 0x61c09380d3024a 0x209c0918048801b 0x11ac063818100f6 0x3c08180c90256)) (q (w 0x360348187001a 0x340cc818d0e5d 0x36002814f005e 0x3a00dc14f0ef5) (w 0x27439c402f8182 0x34409786d500b6 0x1cec02d800e80af 0x23c01780570002))) (q (q (w 0xbe08181070212 0x15e00281090f79 0x15c3fb80011005 0x10400d8193005e) (w 0x12200dc005030e 0x31406b846308e2 0xf402388cd0252 0x6c0ab816f0426)) (q (w 0x61c002800d0082 0x363f28464800b 0x37c2e3855d0265 0x6a418182010066) (w 0x87a00dc399024e 0x1dec00d8399024e 0x65c3b280050322 0x6e4808005800a))))) (q (q (q (q (w 0x3bc4e4823d1569 0x1dc09f802502c2 0x2409380c51386 0x13ec2b285c2804b) (w 0x940898043008a 0x140c38535034a 0x5940c440258036 0x3dc285855f0112)) (q (w 0x9410481270e4a 0x1f640514025800a 0x1061cb883d027e 0x1574026853f0b95) (w 0x4fa022c15d02c6 0x10402280479366 0x9405280a902ea 0x140048187024e))) (q (q (w 0x65c0c687448013 0x940168742804b 0x124237802e805b 0x28740c3818d0326) (w 0x6c004802d000a 0x1df4237805a805f 0x3c0cc80010e5e 0x61c00887850efe)) (q (w 0x40c0178011805a 0xbbc004802d014e 0x6c0028a1d024e 0x14fc2d085ca8013) (w 0x5a40b0804d0492 0x39c017c04700d6 0x3c18481170e56 0x61c0c881930eae)))) (q (q (q (w 0x43c0858005143a 0x24084802d004a 0x20f401740258036 0x3c0f880d900da) (w 0x43c01680250e8a 0x6c00481090216 0xb2004c005030e 0xfd200dc0051202)) (q (w 0x2a4415a8465016e 0x14d450e81730fca 0x2b243be4025834a 0x10b4012877f0002) (w 0x28740c881f10f0a 0x1400489010026 0x39c4bf4025830e 0x287401287570612))) (q (q (w 0x6e00d814b000a 0xc40c08a7f0099 0x4e0aa8013018a 0x11ac024818d0021) (w 0x60409580ad0246 0x53c50e82ef026a 0x6c0098127014e 0x460c380050012)) (q (w 0x9606980c9001d 0x9400881a5028d 0x29c0aa823d0026 0x14004801b029e) (w 0x24da002c187024e 0x48c046400994da 0x4e23581a08023 0x15740a8813d01dd)))))))) (q (q (q (q (q (q (q (w 0xabc3c7401b8ad2 0xb606f878e804b 0x1e3a017c5110f1d 0x142c3c740318a1e) (w 0x116101878e8083 0x1e3a023c1dd0f1d 0x8a43c740498456 0x16e10b821080af)) (q (w 0x10202ec12d0b15 0x159427984fb00b6 0x154a02dc8e90a6a 0x10ac29180990062) (w 0x196449874c80bf 0x162a034c0f501d1 0x26a017c575005e 0x16ac50b82c115a2))) (q (q (w 0x3ec220851b090a 0x199c37686e90d6e 0xf041e286610cca 0x14040e7883905c2) (w 0x2bca035c1a30976 0x1b607983d90d66 0x1f6a037c5d30445 0xb40314077805a)) (q (w 0xf6022803d0482 0x1161da80770145 0x1c5c33981f30df9 0x1f2a031c70f0dda) (w 0x64444140778126 0x1194071896508a2 0x19cc376838d07aa 0x2fc2c487170e1e)))) (q (q (q (w 0xdac3df87c10e9a 0x414426853111fa 0x158402a846b00ee 0x1fac2bd82590272) (w 0x21344ca88e90a76 0x1560c287bd0b36 0x26543f5807f0f65 0x12940b8405580aa)) (q (w 0x126c217871d02be 0x15423381d91526 0x154a02ac1850f7a 0x960188525004a) (w 0xc63d9805503a1 0x5a03bca19145d 0x26d4045401788ce 0x70c04f407b8242))) (q (q (w 0x67c00d85c280ff 0x1dc50c842102b2 0x6e2178467038a 0x119c0e2824d0b91) (w 0x1543e24089885e 0x23e0de8a90811b 0xcfc13380710ec9 0x1bfc29581c7064e)) (q (w 0x167c01183f50472 0x2fc15e85c7133e 0x29c43dd87a70e9a 0x23401880991416) (w 0x33406583f480e3 0x455c877c811b 0x1d3200fc7bd003e 0x4c04640098012))))) (q (q (q (q (w 0x7c3d3877b0012 0xdac3ed83910046 0x1ba004c03100e2 0xacc4628761091a) (w 0x14c3d7899f0476 0xc402a87b10f52 0x282c48c85c680a7 0x1d54076878280df)) (q (w 0xdac1c88abf05f6 0x162438b867300de 0xc40468053057a 0x1ea037c00911c6) (w 0x172429885c70ace 0x1d5410c876c80e3 0xdac038407b8fa6 0x179c047807b157e))) (q (q (w 0x14c2c487170ce6 0xc402a806f0026 0x1eea004c00911c6 0x24000c7bd0002) (w 0x4e4fe80fe8013 0x85402b814d00c1 0x1fc46280a31216 0x1f6c1c7802d01e2)) (q (w 0x2401880990102 0xc400480990026 0x15440a48a2c8013 0x32029c4290a72) (w 0xbfc1ea853101c6 0x19cc0f9808b00c6 0x1c43e0400d8e2e 0x1f0202bc8e30b12)))) (q (q (q (w 0x162402b836b001a 0x400488e30f4e 0x52406e801a8003 0x14e406683b10016) (w 0x7ec3ed8391044e 0x2c450c80770052 0x119c40281c50112 0x260008031085e)) (q (w 0x2e23781c101c1 0x1d94006c1bd049d 0x1543a687c50432 0x1c5c2f380310132) (w 0x2c2c487a713fa 0x269200dc0310002 0x2e408d8187032a 0x1d9419f874d01ea))) (q (q (w 0xfd424889fd001a 0x1f1408287a700be 0x1ef404c8a0b0036 0xc4000800b0012) (w 0x2adc3d3400d80aa 0x162438b8673155a 0xc41b580090f7a 0x1c3403a86528037)) (q (w 0x63c200817d02f6 0x1cdc19785b10b66 0x2143a680070ef6 0x63c08f817b0096) (w 0x4c43a6877b0e6e 0x185c3108491144e 0xfd40d383bf1032 0x135433686710ce6)))))) (q (q (q (q (q (w 0x11442128429085a 0x17c02380250a4a 0x4140a982bd01fa 0x6c27e87a70f8a) (w 0xdac3ed83910486 0xc4000800b001a 0x1e00487bd00aa 0xc400380990025)) (q (w 0x4e01e8048801b 0x13f407e89650e99 0x36c00787a70026 0x1140088187015e) (w 0xe44078802d0286 0x1c00687db070a 0x401880990016 0xfd2003c0090f7a))) (q (q (w 0x11bc0e08a2501f2 0x1d340bb87c08017 0x1e9c0188a0b0016 0x1c00487bd0002) (w 0xacc029800a801b 0x161c00687db0036 0x1c47180010062 0x3d453781208003)) (q (w 0x2043a688e30f82 0x400387a70062 0x7f2005c0090f7a 0x1e9c07e87c103e6) (w 0x204005836b0722 0x1ef400388e30002 0xfd2000c0310012 0x2644b784050852)))) (q (q (q (w 0x1e29a81a50082 0x1192004c97f0001 0x1f9402d84fb0086 0x2e47485650a6a) (w 0x36215852b0a9d 0x2c1ee800f87ea 0xe3c01182b3003e 0x241b587db0722)) (q (w 0x429a81a50062 0x9842b480ea8017 0x29fc008c54f11d2 0x3c415985350852) (w 0x243ed82b3001e 0x14d40d280310016 0x11bc51440098002 0x2ab40b689668017))) (q (q (w 0x61c0e1867314fa 0x2c2c483bd0e2e 0x5243de84fd0106 0x10a400b896f0a9e) (w 0x14d40d2805507ea 0x1f6c1598391000e 0xc4000800912fe 0x29fc0788010800f)) (q (w 0x341fa80070852 0x14d44bf87db0566 0xc0188001034a 0x8cc06a40018062) (w 0x1f41fa4003809e 0x65c0614007812a 0x6fc3e14009817e 0x129c20381828017))))) (q (q (q (q (w 0x21c02c8b0d0aca 0x2c3de400d95aa 0x1cc23687ba801f 0x543e140118f86) (w 0x2ac3d340138f66 0x5e00780130022 0x1dec03280a1012d 0x28743e087bf15aa)) (q (w 0x68c19b80bf022a 0xbc009800f0022 0x5c096858b0aba 0x2b543bd40118f86) (w 0x162c2ae80110322 0x4c3e1812d002e 0xe23680028023 0x1f0c00bca1d0f81))) (q (q (w 0x7e45387be8037 0x3c00f80690f4d 0x8e00d80110f86 0x22012c8ad0f85) (w 0x22ec01d4009891a 0xc01381af0eca 0xe3e180130022 0x2e405a86631299)) (q (w 0x7e401f8736804f 0x1d9424e801d0c26 0xc3bd8065004e 0x216c08c87c5066e) (w 0x45400f850108da 0x5c0098011001e 0xe3dd87c30046 0x1d9400688bb0011)))) (q (q (q (w 0x1f0403580590f7e 0x8c00887c3143a 0xcdc05f81010876 0xc009800f0346) (w 0xe400c86128013 0x1b40358191012e 0x4543e0877b00ca 0x240d18337017e)) (q (w 0x440078a1d0006 0x1eea001c0130f86 0x11c42584009804a 0x6dc46a804d036e) (w 0xe001874c801b 0x1aa006c4710019 0xcdc03387bf02f2 0x1ef400481a30026))) (q (q (w 0x6c23889d10016 0x43e18003001a 0x600087c28007 0xc000850d0041) (w 0x2e0d187bc8013 0x209a006c003019d 0xc093400f8006 0x4e001813a8023)) (q (w 0xca00bc00302a1 0xc01540198006 0xe00180048037 0x1f0a002c19d0031) (w 0x4a00cc74d0036 0x3c02e4013838e 0xa6c028401d8002 0x22b4000401f803a))))))) (q (q (q (w 0xf5c03c40218f76 0x8428080351582 0x340094023803a 0x4e0df8000801b) (w 0x243df40258f7a 0x6e00d80008013 0x62c002819b000d 0x8a002c1bb085a)) (q (w 0x143bd871f0322 0x2cc00f87650e6e 0xbbc2c3801901ea 0x94004850103e6) (w 0x8400080130016 0x450e87c1003a 0x42c38018800b 0x1e9c51d8064800f))) (q (q (w 0x94002801b01c6 0x279c05780168033 0x440078483110e 0x279a007c0210002) (w 0x1cdc14d8225001a 0x3c008899314fa 0x400287a70006 0xdc3b2400d803a)) (q (w 0x643d38003001a 0x24280801b000e 0x8400280130016 0x450e87c1003a) (w 0x5400040038f66 0x6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h64 h81 h92 h100 h111 h112 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z967,Z1931,Z3410⟩,⟨(R Z352 u69 69),(R u85 Z1159 85),(R Z2325 u111 111),Z3609⟩,⟨Z533,Z1384,Z2651,Z3823⟩,⟨Z751,Z1580,(R u121 Z2980 121),Z3973⟩⟩,⟨⟨(R u65 Z64 65),(R Z1013 u28 28),(R u101 Z1996 101),Z3465⟩,⟨(R u1 Z420 1),Z1214,(R u112 Z2370 112),Z3661⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1487 85),(R u120 Z2790 120),Z3874⟩,⟨(R Z802 u48 48),Z1609,(R u127 (R u121 Z3144 121) 127),Z4043⟩⟩,⟨⟨(R u65 Z126 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3506⟩,⟨Z477,(R u57 Z1245 57),Z2541,Z3733⟩,⟨Z648,Z1520,(R u127 Z2850 127),Z3916⟩,⟨(R u112 Z822 112),Z1729,(R Z3210 u128 128),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1109 85),(R Z2220 u123 123),Z3563⟩,⟨Z509,(R (R Z1314 u28 28) u58 58),Z2610,Z3769⟩,⟨Z718,Z1544,(R u121 Z2933 121),Z3945⟩,⟨Z924,(R (R Z1813 u97 97) u100 100),Z3327,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z971,(R u101 Z1937 101),Z3418⟩,⟨Z374,(R u85 Z1170 85),Z2346,Z3619⟩,⟨Z548,(R (R Z1392 u92 92) u123 123),(R u120 Z2678 120),Z3835⟩,⟨Z778,Z1585,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4017⟩⟩,⟨⟨(R u65 Z69 65),(R Z1036 u92 92),(R u120 (R u112 Z2045 112) 120),Z3475⟩,⟨(R u65 Z443 65),(R u120 Z1218 120),Z2395,Z3668⟩,⟨(R Z612 u92 92),Z1501,(R u120 Z2794 120),Z3892⟩,⟨Z808,(R u64 Z1621 64),(R u64 Z3162 64),Z4054⟩⟩,⟨⟨Z141,(R u21 Z1080 21),Z2165,Z3515⟩,⟨Z488,(R u121 Z1265 121),(R Z2562 u58 58),Z3745⟩,⟨(R Z670 u69 69),Z1527,(R u120 Z2892 120),Z3924⟩,⟨Z894,(R (R Z1735 u33 33) u36 36),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),Z4116⟩⟩,⟨⟨(R Z272 u5 5),Z1129,(R u112 Z2255 112),Z3570⟩,⟨Z516,(R Z1338 u92 92),(R Z2619 u59 59),Z3780⟩,⟨Z723,Z1551,(R u121 Z2941 121),Z3951⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),Z3341,(R Z932 u81 81)⟩⟩⟩,⟨⟨⟨Z35,(R Z983 u81 81),(R u37 Z1960 37),Z3432⟩,⟨Z400,Z1188,(R u112 Z2356 112),Z3637⟩,⟨Z559,(R u21 Z1452 21),Z2688,Z3859⟩,⟨Z783,(R u127 Z1589 127),Z3105,Z4026⟩⟩,⟨⟨(R u1 Z101 1),(R Z1041 u92 92),(R u121 Z2096 121),Z3493⟩,⟨Z462,Z1222,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3707⟩,⟨Z618,Z1510,Z2806,Z3901⟩,⟨(R u112 Z813 112),Z1640,(R u64 Z3173 64),Z4063⟩⟩,⟨⟨Z158,(R u21 Z1085 21),Z2169,Z3522⟩,⟨Z498,Z1288,Z2588,Z3752⟩,⟨Z681,Z1533,(R (R u120 Z2910 120) u128 128),Z3930⟩,⟨Z899,(R (R Z1760 u97 97) u100 100),Z3317,Z4146⟩⟩,⟨⟨Z293,(R u21 Z1140 21),(R u112 Z2268 112),Z3578⟩,⟨Z520,Z1352,Z2639,Z3789⟩,⟨Z734,Z1558,(R (R u121 Z2945 121) u123 123),Z3959⟩,⟨Z944,(R u101 Z1891 101),Z3359,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z990,(R u37 Z1972 37),Z3439⟩,⟨Z405,Z1196,(R u112 Z2366 112),Z3644⟩,⟨Z567,(R u21 Z1462 21),Z2770,Z3866⟩,⟨Z791,(R u127 Z1598 127),(R (R Z3129 u53 53) u63 63),Z4035⟩⟩,⟨⟨(R u65 Z115 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2112 u97 97),Z3500⟩,⟨Z471,(R u120 Z1228 120),Z2488,Z3715⟩,⟨(R Z642 u5 5),Z1514,(R u127 (R u120 Z2840 120) 127),Z3907⟩,⟨Z817,(R Z1656 u128 128),(R Z3205 u128 128),Z4077⟩⟩,⟨⟨Z175,(R u85 Z1105 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3543⟩,⟨Z502,(R (R Z1310 u28 28) u58 58),Z2592,Z3757⟩,⟨Z689,Z1539,(R u57 Z2927 57),Z3938⟩,⟨(R Z908 u17 17),Z1785,Z3322,(R Z908 u17 17)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1145 21),(R u37 Z2284 37),Z3602⟩,⟨Z528,(R (R Z1363 u28 28) u59 59),(R Z2645 u123 123),Z3817⟩,⟨Z744,Z1570,(R u121 Z2976 121),Z3966⟩,⟨(R Z957 u17 17),(R u37 Z1910 37),Z3385,(R Z957 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z968,(R u101 Z1933 101),Z3412⟩,⟨Z353,(R u85 Z1166 85),Z2329,Z3610⟩,⟨Z541,(R (R Z1389 u92 92) u123 123),Z2656,Z3825⟩,⟨(R Z773 u111 111),Z1582,(R u121 Z2981 121),Z3974⟩⟩,⟨⟨(R u65 Z65 65),(R Z1014 u28 28),(R u101 Z2000 101),Z3467⟩,⟨(R Z429 u41 41),(R u120 Z1215 120),(R u112 Z2371 112),Z3663⟩,⟨Z596,(R u85 Z1488 85),(R u120 Z2791 120),Z3875⟩,⟨(R Z803 u48 48),Z1614,(R u121 Z3150 121),Z4048⟩⟩,⟨⟨(R u65 Z128 65),Z1076,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3508⟩,⟨Z478,(R u57 Z1248 57),Z2547,Z3735⟩,⟨Z651,Z1521,(R u120 Z2886 120),Z3918⟩,⟨(R u112 Z823 112),Z1730,(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1111 85),(R (R Z2221 u111 111) u123 123),Z3564⟩,⟨Z512,(R Z1335 u92 92),(R Z2615 u59 59),Z3773⟩,⟨Z720,Z1545,(R u121 Z2934 121),Z3946⟩,⟨Z925,(R (R Z1814 u97 97) u100 100),Z3328,Z925⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z979,(R u101 Z1938 101),Z3425⟩,⟨Z375,(R u85 Z1171 85),Z2347,Z3620⟩,⟨Z554,(R Z1393 u123 123),(R u120 Z2680 120),Z3841⟩,⟨Z779,(R u127 Z1586 127),(R (R (R Z3100 u92 92) u123 123) u128 128),Z4018⟩⟩,⟨⟨(R u65 Z70 65),(R Z1037 u92 92),(R u120 (R u112 Z2051 112) 120),Z3488⟩,⟨(R u65 Z447 65),Z1219,Z2400,Z3670⟩,⟨(R Z614 u92 92),Z1503,(R u120 Z2795 120),Z3895⟩,⟨Z809,(R u64 Z1622 64),Z3166,Z4055⟩⟩,⟨⟨Z146,(R u21 Z1081 21),Z2166,Z3517⟩,⟨Z491,(R u121 Z1268 121),(R Z2563 u58 58),Z3746⟩,⟨Z671,Z1529,(R (R u120 Z2906 120) u128 128),Z3925⟩,⟨Z896,Z1755,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4117⟩⟩,⟨⟨Z284,(R u21 Z1130 21),(R u112 Z2256 112),Z3572⟩,⟨Z517,Z1339,Z2626,Z3783⟩,⟨Z724,Z1553,(R u121 Z2942 121),Z3953⟩,⟨Z936,(R u37 Z1879 37),Z3351,Z936⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z985 u81 81),(R u37 Z1969 37),Z3433⟩,⟨Z401,Z1190,(R u112 Z2358 112),Z3639⟩,⟨Z560,(R u21 Z1456 21),(R u120 Z2691 120),Z3862⟩,⟨Z785,(R u127 Z1592 127),(R u57 Z3111 57),Z4027⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1044 21),(R u121 Z2102 121),Z3495⟩,⟨Z463,(R u120 Z1223 120),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3708⟩,⟨Z619,Z1511,(R (R (R Z2830 u53 53) u56 56) u63 63),Z3902⟩,⟨Z814,(R Z1653 u92 92),(R u64 Z3174 64),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R Z163 u36 36),Z1102,Z2170,Z3524⟩,⟨Z499,Z1294,Z2589,Z3754⟩,⟨Z683,Z1536,(R (R u120 Z2911 120) u128 128),Z3932⟩,⟨Z901,(R (R Z1761 u97 97) u100 100),Z3318,Z4152⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1141 21),(R Z2273 u100 100),Z3579⟩,⟨Z521,Z1353,(R Z2641 u123 123),Z3810⟩,⟨Z736,Z1559,(R u121 Z2973 121),Z3963⟩,⟨Z945,(R u101 Z1895 101),Z3372,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z992,(R u37 Z1973 37),Z3445⟩,⟨Z406,Z1199,(R u112 Z2367 112),Z3645⟩,⟨(R (R Z588 u28 28) u44 44),(R u21 Z1464 21),Z2771,Z3868⟩,⟨Z794,(R u127 Z1599 127),(R u127 (R u121 Z3132 121) 127),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1060 85),Z2117,Z3501⟩,⟨Z472,Z1235,(R u57 Z2490 57),Z3716⟩,⟨(R Z643 u5 5),Z1517,(R u127 (R u120 Z2841 120) 127),Z3908⟩,⟨(R u112 Z818 112),(R (R Z1657 u92 92) u128 128),(R Z3206 u128 128),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z178,(R u85 Z1106 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3545⟩,⟨Z505,(R (R Z1311 u28 28) u58 58),Z2593,Z3763⟩,⟨Z690,Z1540,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3940⟩,⟨Z920,(R (R Z1788 u33 33) u36 36),Z3323,Z920⟩⟩,⟨⟨(R Z326 u5 5),Z1154,(R u37 Z2290 37),Z3603⟩,⟨Z530,(R (R Z1364 u28 28) u59 59),(R Z2646 u123 123),Z3820⟩,⟨Z745,(R Z1575 u63 63),(R u121 Z2977 121),(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z959 u17 17),(R u37 Z1911 37),Z3390,(R Z959 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z969,(R u101 Z1934 101),Z3415⟩,⟨Z354,(R u85 Z1167 85),Z2335,Z3612⟩,⟨Z544,(R (R Z1390 u92 92) u123 123),Z2662,Z3830⟩,⟨(R Z775 u111 111),(R u127 Z1583 127),(R u121 Z2982 121),Z3978⟩⟩,⟨⟨(R u65 Z67 65),(R Z1015 u28 28),Z2011,Z3469⟩,⟨(R u65 Z434 65),Z1216,Z2372,Z3665⟩,⟨Z600,Z1496,(R u120 Z2792 120),Z3881⟩,⟨Z806,(R u64 Z1616 64),Z3158,Z4050⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1077 21),(R (R Z2143 u44 44) u58 58),Z3509⟩,⟨Z479,(R u57 Z1251 57),Z2551,Z3742⟩,⟨Z654,Z1524,(R u120 Z2888 120),Z3919⟩,⟨Z824,Z1732,(R (R u127 (R Z3259 u123 123) 127) u128 128),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨Z261,(R u85 Z1112 85),(R (R Z2222 u111 111) u123 123),Z3568⟩,⟨Z513,(R Z1336 u92 92),(R Z2616 u59 59),Z3774⟩,⟨Z721,Z1546,(R u121 Z2939 121),(R (R Z3949 u36 36) u100 100)⟩,⟨Z927,(R (R Z1815 u97 97) u100 100),Z3331,Z927⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z980,Z1958,Z3427⟩,⟨Z376,Z1182,Z2348,Z3632⟩,⟨Z557,Z1447,(R u120 Z2684 120),Z3854⟩,⟨Z780,Z1587,(R (R (R Z3101 u92 92) u123 123) u128 128),Z4019⟩⟩,⟨⟨(R u1 Z90 1),(R Z1039 u92 92),(R u120 (R u112 Z2057 112) 120),Z3489⟩,⟨Z455,Z1220,(R (R Z2406 u48 48) u63 63),Z3679⟩,⟨(R Z616 u92 92),Z1506,Z2797,Z3896⟩,⟨(R u112 Z810 112),(R u64 Z1626 64),Z3168,Z4057⟩⟩,⟨⟨Z149,(R u21 Z1082 21),Z2167,Z3519⟩,⟨Z495,(R u121 Z1271 121),(R Z2565 u58 58),Z3747⟩,⟨Z677,Z1530,(R (R u120 Z2907 120) u128 128),(R (R Z3928 u36 36) u100 100)⟩,⟨Z897,Z1757,(R u64 Z3277 64),Z4122⟩⟩,⟨⟨Z287,(R u21 Z1131 21),(R u112 Z2261 112),Z3574⟩,⟨Z518,(R Z1340 u92 92),Z2627,Z3784⟩,⟨Z728,Z1554,(R u121 Z2943 121),Z3954⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3352,Z941⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z988 u81 81),(R u37 Z1970 37),Z3436⟩,⟨Z403,Z1193,(R u112 Z2359 112),Z3641⟩,⟨Z565,(R u21 Z1458 21),(R Z2697 u100 100),Z3863⟩,⟨Z788,(R u127 Z1595 127),(R u57 Z3112 57),Z4032⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1046 21),(R u121 Z2106 121),Z3496⟩,⟨Z466,(R u120 Z1224 120),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3712⟩,⟨Z621,Z1512,(R u127 (R u120 Z2837 120) 127),Z3903⟩,⟨Z815,(R (R Z1654 u92 92) u128 128),Z3178,Z4071⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1103 85),Z2188,Z3525⟩,⟨Z500,Z1296,Z2590,Z3755⟩,⟨Z684,Z1537,(R u57 Z2923 57),Z3933⟩,⟨Z903,Z1765,Z3319,Z903⟩⟩,⟨⟨Z308,(R u21 Z1142 21),Z2276,Z3598⟩,⟨Z522,Z1355,(R Z2642 u123 123),Z3813⟩,⟨Z741,Z1561,(R u121 Z2974 121),Z3964⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3375,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z995,(R u101 Z1985 101),Z3449⟩,⟨(R u1 Z408 1),(R Z1206 u56 56),(R u112 Z2368 112),Z3647⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1475 85),(R (R Z2776 u53 53) u56 56),Z3871⟩,⟨(R Z800 u48 48),Z1600,(R u121 Z3137 121),Z4039⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),Z2135,Z3503⟩,⟨Z474,(R u57 Z1239 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3721⟩,⟨(R Z644 u5 5),Z1518,(R u120 Z2842 120),Z3910⟩,⟨(R u112 Z819 112),(R (R Z1658 u92 92) u128 128),(R Z3207 u128 128),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z181,(R u85 Z1107 85),(R (R Z2217 u111 111) u123 123),Z3547⟩,⟨Z506,(R (R Z1312 u28 28) u58 58),Z2594,Z3765⟩,⟨Z692,Z1541,(R u121 Z2931 121),Z3943⟩,⟨Z922,Z1808,Z3325,Z922⟩⟩,⟨⟨Z335,(R u85 Z1156 85),(R Z2299 u41 41),Z3604⟩,⟨Z531,(R (R Z1365 u28 28) u59 59),Z2647,Z3821⟩,⟨Z747,(R Z1577 u63 63),(R u121 Z2978 121),Z3970⟩,⟨(R Z960 u17 17),(R u37 Z1912 37),Z3399,(R Z960 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z970,(R u101 Z1936 101),Z3417⟩,⟨Z370,(R u85 Z1168 85),Z2336,Z3613⟩,⟨Z546,(R (R Z1391 u92 92) u123 123),(R u120 Z2674 120),Z3833⟩,⟨Z777,Z1584,Z3052,Z3979⟩⟩,⟨⟨(R u65 Z68 65),Z1016,(R (R (R Z2032 u36 36) u48 48) u56 56),Z3471⟩,⟨(R u65 Z441 65),(R u120 Z1217 120),Z2380,Z3666⟩,⟨Z604,Z1500,(R u120 Z2793 120),Z3891⟩,⟨(R u112 Z807 112),Z1620,(R u64 Z3161 64),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1078 21),Z2164,Z3512⟩,⟨Z480,(R Z1256 u17 17),Z2560,Z3743⟩,⟨(R Z668 u69 69),Z1525,(R u120 Z2889 120),Z3923⟩,⟨Z883,(R (R Z1734 u33 33) u36 36),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),Z4114⟩⟩,⟨⟨(R Z270 u5 5),Z1128,(R u112 Z2250 112),Z3569⟩,⟨Z515,(R Z1337 u92 92),(R Z2618 u59 59),Z3776⟩,⟨Z722,Z1550,(R u121 Z2940 121),Z3950⟩,⟨Z929,(R u37 Z1873 37),Z3339,Z929⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z982,(R u37 Z1959 37),Z3428⟩,⟨Z377,Z1187,(R Z2353 u48 48),Z3635⟩,⟨Z558,(R u21 Z1449 21),(R u120 Z2686 120),Z3858⟩,⟨Z782,(R u127 Z1588 127),(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1040 u92 92),(R u121 Z2093 121),Z3491⟩,⟨Z459,(R u120 Z1221 120),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3696⟩,⟨(R Z617 u92 92),Z1507,(R Z2804 u117 117),Z3897⟩,⟨(R u112 Z812 112),(R Z1627 u28 28),(R u64 Z3172 64),Z4058⟩⟩,⟨⟨Z155,(R u21 Z1084 21),Z2168,Z3521⟩,⟨Z497,(R u121 Z1274 121),(R Z2567 u58 58),Z3749⟩,⟨Z678,Z1532,(R (R u120 Z2909 120) u128 128),Z3929⟩,⟨Z898,Z1758,(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),Z4141⟩⟩,⟨⟨Z288,(R u21 Z1133 21),(R u112 Z2262 112),Z3577⟩,⟨Z519,Z1341,Z2630,Z3786⟩,⟨Z731,Z1556,(R u121 Z2944 121),Z3958⟩,⟨Z943,(R u101 Z1889 101),Z3353,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z989,(R u37 Z1971 37),Z3437⟩,⟨Z404,Z1194,Z2361,Z3642⟩,⟨Z566,(R u21 Z1461 21),Z2753,Z3864⟩,⟨Z789,(R u127 Z1597 127),(R u57 Z3124 57),Z4034⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1050 21),(R u121 Z2109 121),Z3498⟩,⟨Z469,(R u120 Z1226 120),(R (R u112 Z2487 112) u128 128),Z3713⟩,⟨Z622,Z1513,(R u120 Z2839 120),(R (R Z3906 u36 36) u100 100)⟩,⟨(R u112 Z816 112),(R (R Z1655 u92 92) u128 128),(R Z3183 u58 58),Z4072⟩⟩,⟨⟨Z173,(R u85 Z1104 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3534⟩,⟨Z501,Z1305,Z2591,Z3756⟩,⟨Z687,Z1538,(R u57 Z2925 57),Z3937⟩,⟨(R Z906 u17 17),Z1782,Z3321,(R Z906 u17 17)⟩⟩,⟨⟨Z317,(R u21 Z1144 21),(R u37 Z2278 37),Z3601⟩,⟨Z525,Z1358,(R Z2644 u123 123),Z3816⟩,⟨Z742,Z1565,(R u121 Z2975 121),Z3965⟩,⟨Z954,(R u37 Z1906 37),Z3384,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1011 u28 28),(R u101 Z1987 101),Z3458⟩,⟨(R u1 Z414 1),Z1213,(R u112 Z2369 112),Z3651⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1482 85),(R (R Z2777 u53 53) u56 56),Z3872⟩,⟨(R Z801 u48 48),Z1606,(R u127 (R u121 Z3143 121) 127),Z4042⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1066 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3505⟩,⟨Z475,(R u57 Z1242 57),(R u121 Z2516 121),Z3722⟩,⟨Z647,Z1519,(R u127 Z2849 127),Z3915⟩,⟨(R u112 Z821 112),Z1712,(R Z3208 u128 128),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z184,(R u85 Z1108 85),(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z507,(R Z1313 u58 58),Z2604,Z3767⟩,⟨Z695,Z1543,(R u121 Z2932 121),Z3944⟩,⟨Z923,Z1811,Z3326,Z923⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1157 85),(R u101 Z2311 101),Z3608⟩,⟨Z532,(R (R Z1366 u28 28) u59 59),Z2649,Z3822⟩,⟨Z748,(R Z1579 u63 63),(R u121 Z2979 121),Z3971⟩,⟨(R Z962 u17 17),(R u37 Z1913 37),Z3408,(R Z962 u17 17)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
