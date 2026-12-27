import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2755148 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 7315529805) (lf 130857723297968)) (node (node (lf 9961593105863934074886) (lf 138550679928886) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 186923151433796) (lf 8523620417)) (node (node (lf 18790744086) (lf 15772467302) (lf 18790744086) (lf 18790744086)) (lf 68723839311925) (lf 69825498701915) (lf 3326251)) (node (lf 2214846481) (lf 565315) (lf 131407143297191) (lf 3539297))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6375989319) (lf 2056419)) (node (node (lf 6493974569610265067656) (lf 14362001475) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328347856932) (lf 119311441748167) (lf 3457285)) (node (lf 120409073901723) (lf 106115557073053) (lf 123710025162911) (lf 3408183)) (node (lf 123705863954577) (lf 97926681115943859833552900) (lf 991337) (lf 3309933))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (lf 7449485359) (lf 5436465169) (lf 16712130777)) (node (node (lf 117110136283283) (lf 1597566) (lf 117110136283283) (lf 117110136283283)) (lf 12819292327) (lf 136354476007638) (lf 3424537)) (node (lf 103914654638221) (lf 69823350956087) (lf 123709622460577) (lf 3408201)) (node (lf 6778298373) (lf 98531217821735768159698950) (lf 68726792429645) (lf 3473785))) (node (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 6107603027) (lf 139105067180221)) (node (node (lf 3691175943) (lf 138552827412566) (lf 3691175943) (lf 3691175943)) (lf 12685107379) (lf 51133398294557) (lf 3178789)) (node (lf 88521357615247) (lf 105015642808479) (lf 13134568224772871192612) (lf 3391829)) (node (lf 56628540203047) (lf 745551) (lf 69826438291535) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 129757943038128)) (node (node (lf 96217938927759) (lf 116561118134336) (lf 96217938927759) (lf 96217938927759)) (lf 3691405331) (lf 118761551708308) (lf 8120967233)) (node (node (lf 1269787) (lf 16643981419) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 69825498701903) (lf 3211569)) (node (lf 2214830097) (lf 1614019) (lf 9076843046387410583718) (lf 3391845))) (node (node (node (lf 13221798021) (lf 126454441230366) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 14966989007) (lf 1859763)) (node (node (lf 7674638256168252850312) (lf 15301640259) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058213) (lf 9076798002144061571270) (lf 3547567)) (node (lf 981886983952629915) (lf 139100905971885) (lf 1008928926708973774) (lf 3391803)) (node (lf 123708011454621) (lf 125908377182341) (lf 16712016101) (lf 3285391))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 7449468943) (lf 6510223377) (lf 8523849851)) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (lf 12953510069) (lf 8255152219) (lf 3244315)) (node (lf 846764701413228692) (lf 69823216705591) (lf 123709957996704) (lf 3162443)) (node (lf 125906229502117) (lf 127008023044231) (lf 16980484325) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 12080627764) (lf 112711552868493) (lf 112711552868493)) (lf 3288702993) (lf 14430150867) (lf 139105000063164)) (node (node (lf 47832447049751) (lf 15033262176) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 53332555767837) (lf 3309863)) (node (lf 105014032031887) (lf 1581121) (lf 130307497435301) (lf 3539285)) (node (lf 127005875364007) (lf 1679555) (lf 16040911055) (lf 117657408552976)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 15906480325) (lf 811091)) (node (node (lf 927837190414786694) (lf 126456722931776) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550840499) (lf 1761367) (lf 3195139)) (node (node (lf 10404368998033204142098) (lf 1032299) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187741) (lf 69825364451359) (lf 3309875)) (node (lf 4362346513) (lf 1613893) (lf 7047274597) (lf 3359079))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 16040714439) (lf 16712130775)) (node (node (lf 10134659219) (lf 1925187) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 9076798002144061472918) (lf 3195149)) (node (lf 51131384569883) (lf 9298023808194401697964) (lf 6510338081) (lf 3440961)) (node (lf 319523) (lf 1630279) (lf 909419) (lf 3359091))) (node (node (node (lf 9664798852) (lf 105565196386356) (lf 9664798852) (lf 9664798852)) (lf 16040468655) (lf 14027448465) (lf 16980598971)) (node (node (lf 954862087519248516) (lf 138552693194836) (lf 954862087519248516) (lf 954862087519248516)) (lf 12886393012) (lf 14967070931) (lf 3490077)) (node (lf 1302559) (lf 96111964126363120197550110) (lf 6913040483) (lf 3293515)) (node (lf 125355869642884) (lf 5436399685) (lf 16980484269) (lf 3539325))) (node (node (node (lf 774704907479523460) (lf 116560447045686) (lf 774704907479523460) (lf 774704907479523460)) (lf 12953460911) (lf 14430134419) (lf 8523604031)) (node (node (lf 118208171532435) (lf 15033417824) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 51132995575837) (lf 3457321)) (node (lf 8191210140627843104918) (lf 11806208975238779502624) (lf 1062975421309026468) (lf 3490135)) (node (lf 126455515504774) (lf 1794255) (lf 1076488969238724782) (lf 9664552976)))) (node (node (node (node (lf 10000343173) (lf 98966650126366) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 1695823) (lf 2056439)) (node (node (lf 44533509529617) (lf 138551351017536) (lf 44533509529617) (lf 44533509529617)) (lf 837769598330101906) (lf 1540278906820018198) (lf 3293443)) (node (node (lf 120407194837147) (lf 16912466044) (lf 120407194837147) (lf 120407194837147)) (lf 139100906021021) (lf 105785658228184424664121374) (lf 3473717)) (node (lf 88521357631633) (lf 5704818693) (lf 860263) (lf 3539303))) (node (node (node (lf 9597689991) (lf 12885426211) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 16040714383) (lf 16577650871)) (node (node (lf 14161240211) (lf 16644595832) (lf 14161240211) (lf 14161240211)) (lf 1396149973036711958) (lf 136904298930391) (lf 3358995)) (node (lf 103914654638235) (lf 1564735) (lf 6510223393) (lf 3227973)) (node (lf 3557138469) (lf 5839052807) (lf 1958123) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 117659824472116) (lf 42333143965709) (lf 42333143965709)) (lf 12819226767) (lf 15101206673) (lf 8389615709)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 1531963) (lf 1126021967331868826) (lf 3490079)) (node (lf 52231030431767) (lf 106115691372719) (lf 1876069) (lf 3211601)) (node (lf 6912598055) (lf 180326886932550) (lf 130307497500845) (lf 3539327))) (node (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 11879686289) (lf 1531274456545771588) (lf 8523849825)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 105181121531399715726917660) (lf 3195179)) (node (lf 1318945) (lf 12953559217) (lf 13208364209916567371814) (lf 3342685)) (node (lf 1333122667527847972) (lf 1053962173398220994) (lf 15906709713) (lf 9664708624))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 483375) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 9961593105864873598982) (lf 12214845494) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 119311307530437) (lf 8389599329)) (node (node (lf 2293782) (lf 136354877866086) (lf 2293782) (lf 2293782)) (lf 35738221912093) (lf 53332690001999) (lf 3391789)) (node (lf 4362346527) (lf 581699) (lf 9076870068535266394310) (lf 3309923))) (node (node (node (lf 13221601413) (lf 117658348077086) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 7449731143) (lf 2056403)) (node (node (lf 7674566190327676371080) (lf 14362894422) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328817643556) (lf 122610110881991) (lf 3482023)) (node (lf 120409073868947) (lf 139101174472877) (lf 123710025097375) (lf 3473719)) (node (lf 123708011454623) (lf 125908377247941) (lf 15638257893) (lf 3342701))) (node (node (node (lf 13355835527) (lf 15301640227) (lf 13355835527) (lf 13355835527)) (lf 4228243495) (lf 6510223437) (lf 16712016089)) (node (node (lf 99516339626117) (lf 117661971955796) (lf 99516339626117) (lf 99516339626117)) (lf 12819292311) (lf 136354476007636) (lf 3473689)) (node (lf 103914386137229) (lf 69823350956079) (lf 123709958062288) (lf 3457353)) (node (lf 55528357404677) (lf 127008023109831) (lf 68726792429613) (lf 3506553))) (node (node (node (lf 112709673787525) (lf 15772057652) (lf 112709673787525) (lf 112709673787525)) (lf 4362477615) (lf 5704933395) (lf 16980590828)) (node (node (lf 5838659591) (lf 14362329174) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 68725718605853) (lf 3309861)) (node (lf 105014166282395) (lf 864796144299327662) (lf 13134568226422339960868) (lf 3424597)) (node (lf 56628540137479) (lf 876635) (lf 69826438291503) (lf 105562780467216)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 14027432133) (lf 1007715)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 3959840787) (lf 972894631594852500) (lf 1729450434685042752)) (node (node (lf 17044376608787) (lf 16644923512) (lf 17044376608787) (lf 17044376608787)) (lf 68723570745373) (lf 69825498701855) (lf 3244337)) (node (lf 4362346525) (lf 1630403) (lf 9076870068535266164902) (lf 3457381))) (node (node (node (lf 7231862348606289805445) (lf 10604077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 16040730831) (lf 1728691)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 8191327264458147414166) (lf 3358983)) (node (lf 981886983818403986) (lf 139100905971869) (lf 1008928926708908190) (lf 3244349)) (node (lf 123708011454609) (lf 954875284410613892) (lf 136355080093924) (lf 3309935))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91277957943850287122137102) (lf 12396644407632502292496) (lf 8389615675)) (node (node (lf 810733704834072708) (lf 14227955796) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711606453) (lf 6241869851) (lf 3293467)) (node (lf 846764701413228684) (lf 69823216672815) (lf 1013431976446263456) (lf 3195211)) (node (lf 125906229436549) (lf 963883583311200390) (lf 15906676941) (lf 3391869))) (node (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (lf 4362477585) (lf 14698586323) (lf 16980476092)) (node (node (lf 47832446984199) (lf 15772418144) (lf 47832446984199) (lf 47832446984199)) (lf 16845889723) (lf 53332555702301) (lf 3375401)) (node (lf 122606218076303) (lf 4362592305) (lf 1062977070778040516) (lf 3359063)) (node (lf 127005338427527) (lf 1794253) (lf 16040911023) (lf 123154966773776)))) (node (node (node (node (lf 4630814725) (lf 136349911810076) (lf 4630814725) (lf 4630814725)) (lf 1925295) (lf 13758931085) (lf 811059)) (node (node (lf 927837191354310790) (lf 12885778496) (lf 927837191354310790) (lf 927837191354310790)) (lf 12148170899) (lf 52232641372183) (lf 3227907)) (node (node (lf 10404369013426501156891) (lf 1925246) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 139101174472891) (lf 69825364418639) (lf 3375413)) (node (lf 6509830161) (lf 5704884293) (lf 7047274597) (lf 3408231))) (node (node (node (lf 4764917767) (lf 10604232734) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 13893165199) (lf 16712130743)) (node (node (lf 10403094675) (lf 1597547) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 9076798001593970114710) (lf 3293455)) (node (lf 51131384602653) (lf 9298023808194401697948) (lf 6510321745) (lf 3506497)) (node (lf 417827) (lf 5839118407) (lf 876643) (lf 3391859))) (node (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 15101206733) (lf 16846119099)) (node (node (lf 1237015) (lf 14228111444) (lf 1237015) (lf 1237015)) (lf 16644489396) (lf 14967070875) (lf 3522845)) (node (lf 52231030448159) (lf 96114251527134608856825886) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 125356406513796) (lf 1477237857751449668) (lf 15906480301) (lf 3359103))) (node (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702673) (lf 14698569875) (lf 69827243532351)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 68725718556701) (lf 3506473)) (node (lf 8191210140627843104910) (lf 12953575613) (lf 1062977070777794724) (lf 3539287)) (node (lf 3288653861) (lf 1925327) (lf 16040960209) (lf 15771762704)))) (node (node (node (node (lf 11074084997) (lf 100066161770526) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 5436465223) (lf 2023651)) (node (node (lf 10035389081661512728588) (lf 12885934144) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 1482805) (lf 1540282755446259734) (lf 3326211)) (node (lf 120407060603027) (lf 106115557138605) (lf 123710025195735) (lf 3506485)) (node (lf 106113677910173) (lf 6778560517) (lf 8121032805) (lf 3178861))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 8781650092566125265038) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146124410372118) (lf 136904298930389) (lf 3277079)) (node (lf 86322065875085) (lf 35738356244535) (lf 12986944728738600452128) (lf 3211591)) (node (lf 6778363941) (lf 6912794631) (lf 1925347) (lf 3375481))) (node (node (node (lf 9887797121270329483268) (lf 123157382692916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 1008921229322190992) (lf 8389501021)) (node (node (lf 2080563207) (lf 14362173526) (lf 2080563207) (lf 2080563207)) (lf 4228358203) (lf 53332555817045) (lf 3522847)) (node (lf 86441664369572614550798358) (lf 106115691372703) (lf 13134568226422340206660) (lf 3293521)) (node (lf 3691307015) (lf 180326886932548) (lf 139104127393965) (lf 3211649))) (node (node (node (lf 25840603766799) (lf 12214689846) (lf 25840603766799) (lf 25840603766799)) (lf 12953460881) (lf 186923151433810) (lf 8523849793)) (node (node (lf 118209782145159) (lf 138553766936676) (lf 118209782145159) (lf 118209782145159)) (lf 68723570860061) (lf 105181121531399715324264476) (lf 3244331)) (node (lf 2214846493) (lf 12953559201) (lf 13208337187768711561254) (lf 3211615)) (node (lf 162734700544036) (lf 1679437) (lf 15906709681) (lf 86871887822876))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 876591) (lf 7315497029) (lf 130857723101360)) (node (node (lf 87420906365063) (lf 12885450816) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 119311307415701) (lf 8389599297)) (node (node (lf 18790744086) (lf 138553901154406) (lf 18790744086) (lf 18790744086)) (lf 33538661785629) (lf 69825498701911) (lf 3440943)) (node (lf 6509830175) (lf 680003) (lf 9076870068535266394278) (lf 3342691))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307602444) (lf 5302181903) (lf 2056371)) (node (node (lf 7674638247921714299016) (lf 15033172035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 122610110881943) (lf 3514795)) (node (lf 837756402579759250) (lf 139101174472861) (lf 122610245099679) (lf 3506487)) (node (lf 106113677893777) (lf 117111747289221) (lf 136904835916005) (lf 3211631))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 3154436111) (lf 5436448785) (lf 136905708339416)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (lf 12282290327) (lf 1794139) (lf 3490073)) (node (lf 6936696433977169445004) (lf 69823350956063) (lf 1013431976446263456) (lf 3490121)) (node (lf 55528894275589) (lf 118211393151111) (lf 13429720636300764741676) (lf 3539321))) (node (node (node (lf 95118293082253) (lf 136351522422836) (lf 95118293082253) (lf 95118293082253)) (lf 3288719377) (lf 6107619411) (lf 139105000063164)) (node (node (lf 5838921751) (lf 125359358771296) (lf 5838921751) (lf 5838921751)) (lf 16845873339) (lf 53332555767885) (lf 3211559)) (node (lf 122606352326807) (lf 864796144299262110) (lf 130307766132933) (lf 3473749)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 15906513101) (lf 1007699)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 92484965266054652776169490) (lf 117112082825364) (lf 3162371)) (node (node (lf 32437673631771) (lf 16912449643) (lf 32437673631771) (lf 32437673631771)) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3309873)) (node (lf 6509830173) (lf 1728707) (lf 9076870067985174806694) (lf 3506533))) (node (node (node (lf 2617368583) (lf 15771877406) (lf 2617368583) (lf 2617368583)) (lf 12684992677) (lf 14027448463) (lf 1126035161941164210)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 12148056213) (lf 9076798002144061571222) (lf 3383707)) (node (lf 981886983952621714) (lf 139100905906333) (lf 1843297) (lf 3211583)) (node (lf 864779649745649808) (lf 1026932878448541828) (lf 1925227) (lf 3342703))) (node (node (node (lf 9195012228) (lf 1032227) (lf 9195012228) (lf 9195012228)) (lf 11879702695) (lf 15101206735) (lf 8523833403)) (node (node (lf 954862087519248530) (lf 15772319828) (lf 954862087519248530) (lf 954862087519248530)) (lf 16711688375) (lf 6376087635) (lf 3391773)) (node (lf 846763051944411276) (lf 69823216672799) (lf 123709555343520) (lf 3244363)) (node (lf 98967590576260) (lf 1035941177349128326) (lf 15906676909) (lf 3416479))) (node (node (node (lf 112710479093893) (lf 12214362166) (lf 112710479093893) (lf 112710479093893)) (lf 11215908654132681342992) (lf 14295916691) (lf 8523735135)) (node (node (lf 84023517546408279781031942) (lf 136354475212896) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12550824091) (lf 68725987057693) (lf 3408169)) (node (lf 7010483411371519295630) (lf 4362575905) (lf 1062977070778040484) (lf 3408215)) (node (lf 127005875298439) (lf 1925325) (lf 16040714415) (lf 125353990062096)))) (node (node (node (node (lf 1170973288927690757) (lf 138548935098396) (lf 1170973288927690757) (lf 1170973288927690757)) (lf 128655344124076) (lf 15906480269) (lf 679987)) (node (node (lf 1187857) (lf 15772155968) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 1540282755446358086) (lf 3252619)) (node (node (lf 87421711769747) (lf 138555109113976) (lf 87421711769747) (lf 87421711769747)) (lf 103916399665309) (lf 69825364418591) (lf 3391797)) (node (lf 6510092321) (lf 6778626117) (lf 8121032807) (lf 3457383))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 16040845519) (lf 16577781975)) (node (node (lf 10403111059) (lf 1925315) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 123709622509781) (lf 3457297)) (node (lf 10478164998020239958042) (lf 9298010295745849426076) (lf 53332555735073) (lf 3522881)) (node (lf 811043) (lf 6912860231) (lf 1007723) (lf 3506547))) (node (node (node (lf 15944059559941) (lf 13087703092) (lf 15944059559941) (lf 15944059559941)) (lf 11745419407) (lf 123709085556881) (lf 1135045110511911098)) (node (node (lf 2080563219) (lf 123159664394326) (lf 2080563219) (lf 2080563219)) (lf 16644571318) (lf 14698569883) (lf 3359007)) (node (lf 17044242358287) (lf 106115691405495) (lf 15504023779) (lf 3391821)) (node (lf 1368103) (lf 180325276237892) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 918828892453732493) (lf 123157516910646) (lf 918828892453732493) (lf 918828892453732493)) (lf 106114751766673) (lf 8043744303020015894674) (lf 14093884496544365527102)) (node (node (lf 100615985488007) (lf 15301697636) (lf 100615985488007) (lf 100615985488007)) (lf 35738222026805) (lf 68725718491165) (lf 3522857)) (node (lf 8191210140627843072142) (lf 12953575601) (lf 1892455) (lf 3277149)) (node (lf 7046750245) (lf 1794243) (lf 16040960177) (lf 136349106503696)))) (node (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 6376005711) (lf 2023635)) (node (node (lf 10035389090457605750796) (lf 14227767363) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 3350935)) (node (lf 120409073885339) (lf 106115557138589) (lf 123710025195679) (lf 3522869)) (node (lf 123705863954589) (lf 55531042086981) (lf 8121032805) (lf 3195245))) (node (node (node (lf 11208302727) (lf 14227767331) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 1712209) (lf 25233924200)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973036613654) (lf 123159866687700) (lf 3375385)) (node (lf 103914386186381) (lf 69823350956091) (lf 123710025179297) (lf 3342663)) (node (lf 3557072901) (lf 56630687948871) (lf 2056427) (lf 3408249))) (node (node (node (lf 9887797121271134814221) (lf 125356405981236) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16040452239) (lf 1728595) (lf 8389369917)) (node (node (lf 3691241495) (lf 15772336214) (lf 3691241495) (lf 3691241495)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 3211553)) (node (lf 86441664369572614550765582) (lf 106115691307167) (lf 13134568226422340206628) (lf 3342673)) (node (lf 6912663591) (lf 647245) (lf 9298226494919463764140) (lf 86871082516496))) (node (node (node (lf 43432789811215) (lf 15772074038) (lf 43432789811215) (lf 43432789811215)) (lf 864788446912544912) (lf 186922681647172) (lf 8523817057)) (node (node (lf 819742003734659206) (lf 15301853284) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738221977645) (lf 1826911) (lf 3260715)) (node (lf 18144022470673) (lf 869299194305052832) (lf 128108608413863) (lf 3318163)) (node (lf 162734700625958) (lf 5436448837) (lf 15906513073) (lf 10469269532))))) (node (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 876603) (lf 7315628109) (lf 130857454665904)) (node (node (lf 96216999387271) (lf 13087801408) (lf 96216999387271) (lf 96216999387271)) (lf 3959873587) (lf 118761551708356) (lf 8389402689)) (node (node (lf 2293792) (lf 15436071014) (lf 2293792) (lf 2293792)) (lf 68723570810925) (lf 53332690001951) (lf 3178801)) (node (lf 53330676293663) (lf 811075) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 13221666949) (lf 125354929586206) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 14027448519) (lf 1859795)) (node (node (lf 7674638256168252850316) (lf 15033983072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170917) (lf 118211661586583) (lf 3522821)) (node (lf 981871590655615122) (lf 103915996946589) (lf 122609976598687) (lf 3522871)) (node (lf 123705863938193) (lf 125907840311429) (lf 16712016103) (lf 3244399))) (node (node (node (lf 13355901063) (lf 1925155) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 53331750395921) (lf 2056315)) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 6376104027) (lf 3522841)) (node (lf 720662262378037388) (lf 34638576148511) (lf 123709958062240) (lf 3539273)) (node (lf 88255274414894044026257412) (lf 127007486173319) (lf 13429788191944845393964) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 138550545711156) (lf 112710479126669) (lf 112710479126669)) (lf 4362477613) (lf 5839151123) (lf 16980590780)) (node (node (lf 47832446984211) (lf 126458870415456) (lf 47832446984211) (lf 47832446984211)) (lf 12819325107) (lf 68725987057749) (lf 3227943)) (node (lf 122606218076311) (lf 860289795624386718) (lf 128108474179749) (lf 3490133)) (node (lf 100617059360903) (lf 1695949) (lf 13503584176538449985582) (lf 116557896908816)))) (node (node (node (node (lf 106662426886276) (lf 126454307012636) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 14027432077) (lf 1007667)) (node (node (lf 113811198828687) (lf 125357211287616) (lf 113811198828687) (lf 113811198828687)) (lf 12282405043) (lf 118761551593620) (lf 3187075)) (node (node (lf 50029859676187) (lf 16913358972) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187765) (lf 52232909938719) (lf 3277107)) (node (lf 53330676293661) (lf 1859779) (lf 1908841) (lf 3539301))) (node (node (node (lf 4764852231) (lf 136350046027806) (lf 4764852231) (lf 4764852231)) (lf 11611185293) (lf 14966972615) (lf 16712130791)) (node (node (lf 10109185075051814371347) (lf 15436636262) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 103915996881045) (lf 9076770979996205891734) (lf 3178765)) (node (lf 1286173) (lf 7084401006900703232156) (lf 6510338129) (lf 3277119)) (node (lf 303139) (lf 1026937276495052932) (lf 893035) (lf 3482023))) (node (node (node (lf 9664798854) (lf 100067638165556) (lf 9664798854) (lf 9664798854)) (lf 12819243183) (lf 123709085573265) (lf 16980599003)) (node (node (lf 954862087049461892) (lf 136353669906516) (lf 954862087049461892) (lf 954862087049461892)) (lf 16711688373) (lf 6376087579) (lf 3440925)) (node (lf 846764701413179532) (lf 69823216607263) (lf 1859683) (lf 3260747)) (node (lf 125356406571173) (lf 1035945575395639430) (lf 16980484301) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 14698602707) (lf 8523735103)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 16845856923) (lf 68725718556749) (lf 3424553)) (node (lf 8191075032088930599054) (lf 4362477601) (lf 1044961022799544484) (lf 3473751)) (node (lf 100067236438150) (lf 1695939) (lf 131407143362735) (lf 126453501706256)))) (node (node (node (node (lf 9463472261) (lf 10470015004) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 1062963875027648652) (lf 1666398938913718322)) (node (node (lf 44533509398541) (lf 136352327729216) (lf 44533509398541) (lf 44533509398541)) (lf 12282388627) (lf 1540282755446358038) (lf 3260675)) (node (node (lf 102815008792731) (lf 16644030584) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021045) (lf 69825364353055) (lf 3424565)) (node (lf 87046201075363972919820304) (lf 6778691653) (lf 8121032807) (lf 3506535))) (node (node (node (lf 9666409167489918418951) (lf 12214255651) (lf 9666409167489918418951) (lf 9666409167489918418951)) (lf 15906218125) (lf 14966972559) (lf 16577781943)) (node (node (lf 12013756563) (lf 16643981379) (lf 12013756563) (lf 12013756563)) (lf 1396149973036711974) (lf 136903762043093) (lf 3522833)) (node (lf 10478164998020239958028) (lf 9298023808193998979228) (lf 6510321697) (lf 3547567)) (node (lf 1351717) (lf 6912925767) (lf 1941739) (lf 3539315))) (node (node (node (lf 24740957921293) (lf 116560312827956) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 14027432081) (lf 2072701)) (node (node (lf 3691175955) (lf 125358687682646) (lf 3691175955) (lf 3691175955)) (lf 16644571316) (lf 16846119067) (lf 3440927)) (node (lf 52231030431771) (lf 106115691405471) (lf 1053968771944571074) (lf 3178833)) (node (lf 3691372583) (lf 180326886850628) (lf 139104127590573) (lf 3506559))) (node (node (node (lf 918828892453707908) (lf 125356540198966) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460909) (lf 1744981) (lf 8523849849)) (node (node (lf 118208171532423) (lf 15772450916) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 105181121531399715726983196) (lf 3162411)) (node (lf 8191210140077751713934) (lf 12953575585) (lf 13208364209916567371846) (lf 3293533)) (node (lf 162730942447652) (lf 1925339) (lf 16040730801) (lf 138548129792016)))) (node (node (node (node (lf 10000375941) (lf 10603749406) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 7449747535) (lf 2023603)) (node (node (lf 10035389090458612408334) (lf 14228676692) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 169328817643570) (lf 122610110882003) (lf 3416479)) (node (lf 120407194820755) (lf 139101174472885) (lf 123710025162959) (lf 3359031)) (node (lf 106113677910161) (lf 55531042021381) (lf 860261) (lf 3244397))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 6510223439) (lf 16712130793)) (node (node (lf 117108525670547) (lf 1032259) (lf 117108525670547) (lf 117108525670547)) (lf 12282388647) (lf 136354006221012) (lf 3408153)) (node (lf 103914654638229) (lf 35738356211743) (lf 123710025113761) (lf 3375433)) (node (lf 6778429477) (lf 56630687883271) (lf 1941613) (lf 3449251))) (node (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8781505959783715618958) (lf 5839167571) (lf 14020088513050138345532)) (node (node (lf 5838725143) (lf 136353804124246) (lf 5838725143) (lf 5838725143)) (lf 12819341499) (lf 68725718605909) (lf 3244321)) (node (lf 88521357615255) (lf 105015911309471) (lf 13134550210374361710628) (lf 3375445)) (node (lf 6912532487) (lf 745549) (lf 1957999) (lf 98965710602256))) (node (node (node (lf 43432789794823) (lf 136351656640566) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 1531274456545771588) (lf 8523817025)) (node (node (lf 18790744086) (lf 15435915366) (lf 18790744086) (lf 18790744086)) (lf 35738221977629) (lf 53332690034775) (lf 3309867)) (node (lf 53328528793629) (lf 1597507) (lf 127008828350631) (lf 3514795)) (node (lf 162734700625956) (lf 6241787981) (lf 130857723298000) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125248dc3b70929 0x125a48ec3bd0a06 0x1f343c4491f88be 0x1ab43b5849a9243) (w 0x141c491c1050d7a 0x249e140829e924b 0x1cfc494c7d50ed5 0x15ec30982ba9257)) (q (w 0x1a8c35287950e4a 0x77424d876f0ee2 0x1c7a496c3b70b32 0x24c635e892f8faa) (w 0x24ce14081010572 0xada3e5c7cd0f95 0x1bec104834b03ae 0x24d600086930d2a))) (q (q (w 0x161249bc25d0121 0x40249cc61f0c52 0x9c1d6493b81ca 0x198c24384890b92) (w 0x4b249ec46b0c9e 0x24fe0a3814f05c6 0x125c4a0c9290d79 0x185424b4943820a)) (q (w 0x198c3118488928b 0x3a414082b8928f 0x252e22f847a9293 0x12623e9c7d50fa5) (w 0x1874258494d81d2 0x62c07f44ab8956 0x185417f829e8963 0xa5c14a812a929f)))) (q (q (q (w 0x219c2e4885c92a3 0x23442e488c692a7 0x255e30c866292ab 0x23bc44c81a31061) (w 0xd5c1ae821492b3 0x256e2a8857686af 0x1d7a366c7cd0d99 0x225a4aec76b0faa)) (q (w 0x257e476882f0346 0x11f24b0c7c90e95 0x1ec430b496392ba 0x1efc38b47b18d5a) (w 0x1e543d7876e8e2f 0x259e497871292cb 0x1d824b4c6110abd 0x1c54150496b8f9a))) (q (q (w 0x1efc3b1496d8d3e 0x25be29084ac8ec7 0xdc439887170545 0x446265811092e3) (w 0xa82265c71f056d 0x18c447149738502 0x25de2e4866a92eb 0x1d42368c6a50da1)) (q (w 0x8241f286ff0efa 0x25ee18f866692f3 0x1c024bec2f30ccd 0x1ef2380c2090d3a) (w 0x12224bfc7150f9a 0x184c2af498188d2 0x261619586669307 0x1c524c3c6510429))))) (q (q (q (q (w 0x22e400749898f9a 0x262e2e7866a9173 0x26363b3877f0e35 0x1d924c7c47d0542) (w 0x11f44c8c78b0f5e 0x1dfc3b349938abe 0x265e2df866a932b 0x1e424ccc5210955)) (q (w 0x15ec3c3899b8faa 0x267e32784d8933b 0x8224d0c61508f9 0x46c26c46ff8dfe) (w 0x84414c411b88e6 0x1f3a239c2cf03de 0xd0415b47178e2e 0x1c543e686ec9347))) (q (q (w 0x1bbc3df8730934b 0x10bc26985288ddf 0x18b2294c17502da 0x185414f49a78ca6) (w 0xf944b087a49353 0x18bc32249618bca 0x26b612686069357 0x1bec4d7c7b90d25)) (q (w 0xca410a49b18002 0x125430a82a09367 0x1ab434f876b0e2a 0x6fc0fc86eb0dda) (w 0xc5e18b89b2936b 0xf9400089af0e99 0x26ce2828494935f 0x26de3b087cd0e81)))) (q (q (q (w 0xada4dcc11909b1 0xcb410a49bb8502 0x6fc2af43198632 0x5bc1748362937b) (w 0x1a7434d436382ea 0x1a7614980ba8d37 0xf9435787c70e91 0x2706308855a937f)) (q (w 0x1a7c3b0878908f2 0x271611682149387 0x19524e3c2950c59 0x129c239862d09ae) (w 0x1240b98175016a 0x129e3bf877088e7 0x184423e47718e4a 0x272e274847a9393))) (q (q (w 0x19441fc85db0429 0xc6433586670c9e 0x27362df86008bb7 0x157a4e7c43d0c0d) (w 0x223a4e8c1bf0b3e 0x172c2b549d3872e 0x109c2e983f893ab 0x275e1c586070c02)) (q (w 0x2766303822b0bfd 0x7ba4edc4b70c89 0x1dc415d49dd849a 0x394140849b0ee3) (w 0x109c30349df8a0a 0x9344f1c3cb13c3 0x1241c582cd03de 0x279e1c589e293cb)))))) (q (q (q (q (q (w 0x27a602481ef049a 0x5e40c285291039 0x37c49245298a5a 0x1d124f5c819124b) (w 0x27be37989ed8efe 0x1a1c44d49f187b2 0x27944fac67913e7 0x1b1a4f2c57d0b02)) (q (w 0x27de08386c78d52 0x276c4fcc67911a5 0x27962be862f13ca 0x7ea4fdc0d30209) (w 0x11e24f8c59f13e2 0x1d8c3e749fd872e 0x1a5434980008ec7 0x132e35684ca8d27))) (q (q (w 0x1a5624089b707a9 0x5e43e7c6bf020d 0x1c5405089ff8d3e 0x73401082a10036) (w 0x1a541c8856f036e 0x172c21e842708b6 0x95412686010c0e 0xec416681ef0416)) (q (w 0x1202050c29b0092 0x1a943b38695872e 0x23f40df82a10e36 0x15fc2c0857d0142) (w 0x1d9e16688828143 0x1a1c44d80a10502 0x2864f284e70a5a 0x2796150861508f5)))) (q (q (q (w 0x2806129824d06f9 0xf5a050c6790141 0x10342ee4a03936e 0xf5a502c6010c0e) (w 0x27342ad4a078b3e 0x11e40fe861104c2 0x1a943b087890de6 0x1a963a087450d3e)) (q (w 0x19e443482cf13e5 0x1e2608b81708e8b 0xeaa050c0a10e89 0x269a3a2c0290816) (w 0xe5c42e49a788de 0x28261cb8876939b 0x1c9a37ac6a90de9 0x1aa438e47278d52))) (q (q (w 0x1c763b489730d53 0x8224d8c9b10411 0x184c15b46fb8df6 0x28360bc81069417) (w 0x8523a6c74d07c9 0xc5410a430f861e 0x22544018a0f864e 0x7bc32889c69423)) (q (w 0x181c4ec824d042a 0x176c1928a009427 0x6540c6889b102e 0x41a2edc91302f2) (w 0x1a8e3a186a30d86 0x176c50ac59f07ae 0xe2c48c88fd072e 0x12022edc3c30762))))) (q (q (q (q (w 0x285e3a0869f0ec2 0x1afa50cc5c90ad9 0x15aa50dc7150f9a 0x286450985c90e8a) (w 0x246432284a11226 0x124317838b0bb6 0x11dc2bf85810afa 0x1d1611681cc8bb7)) (q (w 0xa8250ec9210e81 0x24843764a1f9342 0x3741a689329443 0x288e34088509267) (w 0x1b0c3a1c7af0e85 0xa6605b8298944b 0x24ca513c9b708f9 0x1840a74a29830a))) (q (q (w 0x28b62eb856c9457 0x19aa517c0dd0579 0x8542e789d70452 0x275e327865107f2) (w 0x16f44eb4a318c5a 0x18bc1c582bf0c5a 0xf0c2bf85810afa 0x128432249d783d2)) (q (w 0x15f431789d71467 0xb3c14c84d893af 0x193c02481ef0422 0x6540c68802946b) (w 0xb441528666946f 0xfe4327862d146a 0xe2c25186010b9e 0x84c1e185810c5e)))) (q (q (q (w 0x275c02481ef049a 0x412152c57d0afe 0xa9432249d79262 0x18bc519857d0c5e) (w 0x25ac35f42a58afa 0x1a3c34680009467 0x1a3e34085da8d1b 0x1a3c51ac2cd1131)) (q (w 0x11ce0cf84729473 0x116c2398a291061 0x18043038a050b96 0x84412a8253049a) (w 0xb3c0f788670416 0x28e444086450946 0x15f4024852d0c5e 0x176c1e1857f0b02))) (q (q (w 0x94e3478899121e 0x94a239c34d145d 0x1bc2129c0a1054a 0x176e36182a58f5e) (w 0x1912347c5051231 0x14b431786f1897a 0x94e12984770afa 0x24ec51cc9410931)) (q (w 0x28f622f80e51477 0xa043b8c7710931 0x1a0444c4a3f81ca 0x290e35482a09483) (w 0x11ec522ca330201 0x6bc0d982a0948f 0x292e07081049493 0x235a526c1851249))))))) (q (q (q (q (q (q (w 0x1efc3604a4f837e 0x1efe14a82f08d83 0x26ca528c33f0579 0xb3c44d4a5388be) (w 0x222c166887294ab 0x296606f881a94af 0x296e192819b1401 0x27a644484b713d1)) (q (w 0x234a52ec38b0795 0x29744ed8a5f8d02 0x94c2c0804913c2 0x7a44f4857d0c5e) (w 0x19141298581049a 0xcba4f4c57d0c5e 0xc641718a61846a 0x279a531c6670cc6))) (q (q (w 0x16042be80490922 0x299e50d82a094cb 0x167c4da4a69820e 0x249441988270a0a) (w 0x188c531817713d6 0x7542ff8a130b92 0x9840f782c1058a 0x10cc213842f032a)) (q (w 0xec41c583cb07e6 0xb2c2bf80490922 0x15f402489e903de 0x26d6532862f0b02) (w 0x188c40e8a6302ed 0x10bc2948a13124a 0x22541e58433084e 0xb2c16282c1136a)))) (q (q (q (w 0x1241d8838b03de 0x15f4317857f0b02 0x2222294c49113d2 0x128451849b594be) (w 0xe2c46684bd0786 0x15fc2c0857d0a5a 0xafe02481ef057e 0x6fc411834512e1)) (q (w 0x199c46b817705e6 0x17fc31185c914c6 0x10bc4f082611426 0x238c0ca8433084e) (w 0x222c52e88dd10b2 0xb1416082bf096e 0x27a429481ef0596 0x94c2bf85810092))) (q (q (w 0xafe2be862f0c8a 0x14a632284b713cd 0x10f44aa81bf13e1 0x230c2508a130c02) (w 0x21c442b88d313be 0x27740f782130a52 0x191415f82cf059a 0x1240ea862f0762)) (q (w 0x94c2bf85810afa 0xea42b742bf8cae 0x15f431789da8943 0x16042be89e08a53) (w 0x934024838b0796 0xb2c0f745298a52 0x2342294c0490a52 0x94c29489e18142))))) (q (q (q (q (w 0x167c0fd4529857e 0x1c7c15d49e7837e 0x94c4f0471f8d5a 0x277c4404253857e) (w 0x19405349df91c2 0x27a6512810493c3 0x123a4f5c279014d 0x253c4d949f18752)) (q (w 0x1ab434f876b0e2a 0x279a34fc6bd0d7e 0x2ea356ca0713de 0x246238ac0bf022a) (w 0x41a3b5c1d513be 0x5d40cc88150d3e 0x2764492827d1062 0x22640ca89190c0e))) (q (q (w 0x7a416682c1058a 0x28443388e10ed6 0x10bc21384330786 0xafc2c0857d0762) (w 0x276c1e540a18a52 0x18bc12980a10716 0x1baa050c57d0092 0x11a425642538faa)) (q (w 0xbbc176862c857f 0xcc617183308a53 0xc3a34fc2550121 0x83419b430f8636) (w 0xe5c356431b8666 0x93425c89e28667 0x23c41c581ef0c8a 0x15f42c080a10092)))) (q (q (q (w 0x27fc05143378c5e 0x11f400e80230ec2 0x7da356c3910756 0x15bc0db82a3134a) (w 0x172448c83010d5a 0x27642ff826104fa 0x23f4469889b0c0e 0xf9c21384330666)) (q (w 0x238c1e588d308be 0xb3432284b90976 0xcdc0f482cb10d2 0xec431781d511e2) (w 0x15fc2be80490716 0x15b2199c0a10b02 0x62c51e43378822 0x15f6234848a8797))) (q (q (w 0x15fe15086130ab9 0x1ab6303840d0c01 0x1dae06e89d7145d 0x176c08349258682) (w 0x277e1e184bc929f 0x278e1db85150935 0x27be24c86110aed 0x11ea4ffc4f31295)) (q (w 0x43c4bc4a2589e6 0x15542c44a31821a 0xf6a531c62f0b4a 0x291423e49b7936e) (w 0x147c2544a4582f6 0x11bc28d84a894cb 0x3cc23884ae94d7 0x25a423e4a6d8c72)))))) (q (q (q (q (q (w 0x3cc45c4969872e 0x247c4ae847a94df 0xc7c487830e92bb 0xc44190821494e3) (w 0x29d61c8857094e7 0x1e4a53bc9d308f9 0x28741eb4a798f9a 0x17842f1897894f7)) (q (w 0x29fe2aa858494fb 0xf3e1c584b9079d 0x11fc3b1c7630cbd 0x2a0e3bf878c9503) (w 0x1e52542c5a910ed 0x29e43b047958f5e 0x117c4e6847c8ec3 0x2a1e290854a94f3))) (q (q (w 0x2a26226851f0a95 0x151a545c4530a99 0x94c3c84a8d8a36 0x1e403d89b084a7) (w 0x56c0ae810d0216 0x263423f410b82fa 0x1e2e3d7878a88ff 0x16223c8c08904bd)) (q (w 0x15ea547c1d50762 0x45c1784a918762 0xafe25a82be9527 0x7ba54ac3910abd) (w 0x17243324a97808a 0x2a6e33b88d09533 0x5d254ec03f0b11 0x10342a64a9f811a)))) (q (q (q (w 0x1a6e34d80009543 0x4d409b80571461 0x28c41858aa382fa 0x5740ad807d00f6) (w 0x1b3e0be86cf0dae 0x15542d186350b11 0x28c633b88828daf 0xd92552c08902e9)) (q (w 0x15442bc42df85be 0x2a9e51383d686cb 0x1cd2554c2e50c59 0x840a747358e6e) (w 0xedc2a8857a9557 0x2a0e54186c4955b 0x2abe19183130429 0xcd610582110669))) (q (q (w 0x2572558c5550b05 0x1cdc36d495d88be 0x2ace31085708db7 0x3a443c4ab58cc6) (w 0xe5c47d4ab79052 0x2aee11781d09573 0x10e449b4abd8042 0x1a7e020869e926f)) (q (w 0x17c232ac5bd0ca9 0xe2c1e645f18b72 0x155e1c78556879b 0xeaa23ac38d08e9) (w 0xe241d643ab8712 0xebe1c483ae875b 0x276a2eec5b70bb9 0xbb414c49db8c62))))) (q (q (q (q (w 0xbb62d785c68533 0x7922e2c5af0b89 0x6cc14641e58362 0xe861c083a0851b) (w 0x179a1e0c3830781 0x16c42f245c78b62 0x154e2d985528bcb 0x2ab20e3c1af038d)) (q (w 0x37c4f145e78b22 0x24960c1892493c7 0x29f249ec3f51279 0x6bc49a4a7d8b62) (w 0x1a6634c8000926b 0x2348c6910001 0x1a8400a40018d2e 0x5635380148d2f))) (q (q (w 0x2ba01bc6ab006d 0x1bdc10440af8d72 0x1a9e37c82088d43 0x892104c6fd0411) (w 0x1c1412542258e06 0x1aae387828c8497 0xb72146c7110519 0x1d241f242dd8e52)) (q (w 0x1bde3a583e48d73 0xf9237cc74f07c9 0x1d4c1f246fd8ea2 0x10263aa840887cb) (w 0x154a381c7850aa5 0x1ecc30b45538f06 0x1c3e3db86168e0b 0x1b5230bc7b50c2d)))) (q (q (q (w 0x1f5401b46d58faa 0x2be3ea80ae806f 0xb72112c7cd0449 0x1f3420442dd8f9a) (w 0x1c163e687048813 0x1a5a35ac7af0d69 0x1dfc36246978f5e 0x1b663bf86d88d8b)) (q (w 0x1ada369c7370da5 0x1cdc00a46b78e6e 0x1a863e386a0802b 0x1ac235cc7c70d71) (w 0x1f243ce46b18f92 0x1a463e486908e23 0x1bda353c7c90d4d 0x1ee437346f78f92))) (q (q (w 0x1ca63dc87388dcf 0x822000c7a90001 0x1ea437c42098f52 0x1ace3be86b28df3) (w 0x1d6a365c77d0d95 0x1df43bb47378efa 0x1a663be86988e73 0x3a37ec77d0df9)) (q (w 0xfbc0074749916a 0xe361c6800e87df 0x3a1c4c389001d 0x22cc007474b9076) (w 0xdfe1bf800e8e9f 0x3a1c5c38b001d 0xfa4007438f871e 0xfd61fa800e87d3)))))))) (q (q (q (q (q (q (q (w 0x3a3a8c8ab001d 0x221c0074753913e 0x1d6e45e800e8eab 0x3a3bbc8c1001d) (w 0x21bc007477d9146 0x1e0e457800e8eff 0x3a3c2c8a7001d 0x1f94007479d90aa)) (q (w 0x3600683f8801f 0xfe2003c00707f1 0x6d4381400b8016 0x154e0da855287f3) (w 0x15fa381c3eb1279 0xa0c4d8457f837e 0xa8c14f81bd050a 0x2c00688b88f53))) (q (q (w 0x16223d7c90b000e 0x1c9c15c47b38c6e 0x1ede4bf829e8f6b 0x16bc10e840512f1) (w 0x217a3dcc55d0abe 0xee434947c7876e 0x1f2624b849b08ce 0xe5402c84450811)) (q (w 0x23f2204c5c109ea 0x166c47e47cd872e 0x1f962cd88768fab 0x246241dc59b118d) (w 0x150a42ac6850cfe 0x1e2c2ae486f889a 0x34c25748878e32 0x118c23089ae913f)))) (q (q (q (w 0x229e33c89169147 0x1202455c6a307b5 0x13a4457c1071466 0x25ac4d0829e9167) (w 0x8ac4c348b59312 0x26c2115c66b0cce 0x85245ec1d903be 0x1a4a13ac27504de)) (q (w 0xa1c3dc48c181ae 0x188c25747b98c26 0xd960ee8364927b 0x25fe08282b503f9) (w 0x193c292846f1371 0x11c407880ba930f 0x2ee05e81150526 0x25fe37a86c712fd))) (q (q (w 0x3b607680010d75 0x1a6c14380d70571 0x6ec0ed81d70e02 0x1aee0ff81fd0382) (w 0x35c4d0c2890571 0x2ab6164887e9363 0x20ca55fc4db08f1 0xae2560c88306b6)) (q (w 0x24bc23d8ac38c2a 0x40435f86bd12d6 0x19443334ac581ba 0x2b262098076958f) (w 0xeb2565c0dd0209 0x189420882b10052 0x31c333866b091a 0x7742bd4acd88d2))))) (q (q (q (q (w 0xdfa568c551159f 0x1222569c0c10192 0x3242444ad5818e 0x149c29287ae95af) (w 0x2c006875495b3 0x7cc3dc4adb800e 0x6c40d781fa8f73 0xf6a56fc6f515bb)) (q (w 0x76c15d4ae1872e 0x1c005877695c7 0x3844604ae59226 0x2b9e06e82b89183) (w 0x1cba36dc6db02b5 0x82616d83530412 0x123420980230759 0x22e216dc0c7029e))) (q (q (w 0x29ba1a9c0f101ee 0xe0423c472f81f6 0xa3c16a4a6f870a 0x1e6c1764ae98562) (w 0x8742008aeb8d72 0x16bc5754aed8b5e 0x2bbe1ab837c95d7 0xf140054af18ba2)) (q (w 0x2bd610e8aea95e7 0x1c1e13686a10e0d 0xbb235cc6b90ead 0xd843c84757843a) (w 0x2bde36381048f23 0x2be61c18381140d 0xc5a57dc5b30ab9 0x15ea57ec5b904ae)))) (q (q (q (w 0xb244414aff8c26 0x8fc11e82bc9603 0x2c1611f82b69607 0x226a583c0330af5) (w 0x1f12584c8830592 0x1f02585c63d13ee 0x2bdc3e24b0d8f16 0x2c4606e8b0f8c7a)) (q (w 0x1a6c39e83c107b1 0xc7c18e88149627 0x2c1e0188b06962b 0x18f258bc7bd0c79) (w 0x205a58cc6c50f86 0x234c48c8b1b959a 0x2c760c6889b162a 0x8640f98b0504d9))) (q (q (w 0x1c2c3cf87570aba 0x18441cf839d0d26 0x35c23d84810c2a 0x2c74537810301c2) (w 0x1b1c393819315be 0x2c1620087568e17 0x1fe4419819f15dd 0x1c2c5854aef9226)) (q (w 0x1ef4490867d12d6 0x1a24341863d0f8a 0x2c762a8855a8e17 0x19f4344870b1611) (w 0xa943e0863c8e17 0x101e2038aea8f83 0x2c2607080d70d21 0x199a578caf10cd5)))))) (q (q (q (q (q (w 0x2c861588b1f8c4a 0x16bc3ab87010f45 0x1c2458482ba8eaf 0x1c26383826d050e) (w 0x199a385c5370e15 0x1c2c5854b098556 0x2c8e234848c8e17 0x198a592c54f0ab9)) (q (w 0x16bc57d4b278b7e 0x2ca6014838895f7 0x23f2595c1e9058d 0x2c3a84b2d8cfa) (w 0x2cb2597c007001a 0x1b14080470b8e16 0x2cce33e889a9663 0x1b0c59ac2a503f9))) (q (q (w 0x200c1958acc966f 0x7fa566c8991112 0x1f0a59cc1070bb6 0x19f44694b3b93da) (w 0x2cfe3e081fe967b 0x8525a0c19b0259 0x14dc5854b4384e2 0x2b363418acc968b)) (q (w 0x2b6a5a3c0f9058d 0x1a245994adb912a 0xff420089c29667 0x2d2e1cb88ae9693) (w 0x2b323e0c7c103f9 0xb6a566c18d032a 0x234440a8b4d88d2 0x2d3c58d88d2969f)))) (q (q (q (w 0x2b34341867d162a 0x2b36585818d02f2 0x2d2421f8035135d 0x2b841eb846108c6) (w 0x25ac4f681fd08f2 0x1f143de87c30dea 0x9ec3fc4b1b872e 0x29bc2d78b1a969f)) (q (w 0xe5c3de896b1386 0x2cfc0d781c10c7a 0x1c2e5a2870b159a 0x270e2d785b30ab5) (w 0x29a566c0dd0575 0x10ea58dc08b08a2 0x22c22885e90786 0x1e842e24b458a4e))) (q (q (w 0x174411c4b518dfa 0x1c2c5964b5380ca 0x2d562df86088e17 0x1c2e385859d1659) (w 0x2d5e13182670dfd 0x2d662f581e90b09 0x34003800b0ef9 0x19f44714b5b91ba)) (q (w 0x160a385c70b16bb 0x5125afc4b30c4e 0x1cbc2564b618186 0x77c2bd4b638c72) (w 0xec4501847896cb 0xe5c25684ab08ba 0x11e2501c8cf0986 0x1a0448b4b6788c2))))) (q (q (q (q (w 0x2dae3858b69912e 0x2db61b289f70f31 0xf6a5b7c25303f9 0x16325b8c6c30e86) (w 0x1c2c48b4b738786 0xc740cd82da96eb 0x13b4467881308d2 0xe6c1eb4b7789ce)) (q (w 0x12cc34983b116f3 0x2dee06980d701c2 0x7742af8a2103f5 0x19e45ba4b7d8aa2) (w 0xaec143897896ff 0x1d0c0fe8b7b04d2 0x1af4361892f054a 0x1fd4275874d020e))) (q (q (w 0x66c0cf81d51026 0x23c2f6837d04be 0x8543d7823b04e2 0x188c328864f06ae) (w 0x199c2e785d10c32 0x242c48488490cd6 0x26ba275c59f116e 0x1d0c1ed839b072a)) (q (w 0x35c07081070d86 0x167c45b89091092 0x2c0c3dc49af91f2 0x248449782bd0572) (w 0x26bc08286bf0d7a 0x167c45b88490ce2 0x2dd42848501155a 0x1ee638588f916d6)))) (q (q (q (w 0x2bc2581c5d10cd5 0x11243fa8af1833e 0xc7c48582610f72 0x20bc5b58b7f122a) (w 0x1ee63858b750a16 0x1aec1ed839507c9 0x1b0c49782a50e86 0x19c44d781050d7a)) (q (w 0x167c45b89091092 0x14bc280850911f2 0x2dac5ba8aad0f72 0xe6c58946bb8e16) (w 0xf6c1ec802f03ba 0x1d0c0ae84731362 0x1af436186d5125e 0x167c1a680dd020a))) (q (q (w 0x13740cd8812805f 0x2b641ab84eb06fa 0x193c2e787af0832 0x19ac2e8821504e2) (w 0x13ae48586670ca2 0x13ac4178533005d 0x173c32787af0832 0x22dc424866b0cce)) (q (w 0x7740fd402f91be 0x14ec4fb878089d7 0x1acc3d585e48f73 0x75c30780810cea) (w 0x11cc15c802d03ba 0x1b5449787d302ba 0xd3406e81050d7a 0xb4578882e805b))))))) (q (q (q (q (q (q (w 0x112421f87f504f6 0xb2443f802f0f72 0x2dfc48a831f0d76 0x1c2c47c890b16ea) (w 0x275c15e402d96d6 0x2065618478805f 0x1afc35e896b125e 0x67c1be46bb820a)) (q (w 0x108c2bd47ab84f6 0x7742a8859306ca 0x1ee61d884aa8847 0x26be082893108e5) (w 0x16242c182570429 0x199c2e886210ca2 0x17a43d74af18cd6 0x26be06e89ae9627))) (q (q (w 0x2d325b5c6791229 0x30c5154b4d863a 0x14b45bb8a0306a6 0x1eba501c31d11f2) (w 0x24544c38a2b9316 0xc7431a8b451406 0x266c5484b75969a 0x12041a9875f0956)) (q (w 0x280c30f82b10186 0x14b4261831d16ee 0x23e42a888cf072e 0xdf45a983569407) (w 0x2df40db8a03122a 0x242c5ba890303ba 0xe5c2cf827b063a 0x280e47c8b4d119e)))) (q (q (q (w 0x2140b58b610099 0x19c22b80a70156 0x9ec18e8a0315b2 0x225c4178aad0fea) (w 0x6540c281931026 0x237c0168179031a 0x304244402d8e16 0x280e32886648e17)) (q (w 0x41a498c9311361 0xdac0fe4a919506 0x23f256cc6c3054a 0x17443324b4d8d02) (w 0x3f25a9c215062e 0x1c2c25684a9008e 0x2d863188469096e 0xb2c5bac6811105))) (q (q (w 0xe441eb4b77805a 0x1b0c06487430916 0x3dc1d881050716 0x1c2c25684a901a6) (w 0x2dee3188469096e 0x21aa5bfc6791135 0xb45bb8b818596 0x2e0e00383ac96ef)) (q (w 0x2dea5bacb7510d5 0x2d8434088fd0b3e 0x1c9c3cc4b858566 0x1424280874c970f) (w 0x1a4c49881048a03 0x2e1452f45099182 0x2dec5b04931805a 0x24c444788890b3e))))) (q (q (q (q (w 0x24c65bb82b3005a 0x1bec36388c10209 0x2d860e081bb0f32 0x1bf455fc461157d) (w 0x2b845ab843f0886 0x25ac152874303fa 0xe5c2cf86bf0d86 0x25fa19dc33b020e)) (q (w 0x2dee4e1878f06d6 0x2dec42688bf0675 0xcee1cb859f0682 0x1d0c2ad8b0515c1) (w 0xadc39087231242 0x14243cf86fb050e 0x167c2a88b7d0382 0x2dee01780e1072e))) (q (q (w 0x7f414384cb0dd5 0x14240dd8b7b0df6 0xe5c2cf8b7d0382 0xdc2265c02f01c2) (w 0xc340fe86ef8dde 0x1cac265820304c6 0x2df40e081bb0a12 0xbc07083970b3e)) (q (w 0x277c2f48b5e8407 0x169c4c5864515ca 0x241c4c3832b0176 0x80c48c88171066) (w 0x18c414d852d0d0e 0x34c1cb88b308ee 0xcec340802f01ba 0xc363518af88407)))) (q (q (q (w 0x167c1018a911385 0x157a101c30d072e 0x6bc0da8add1442 0xcee0068ae4861b) (w 0x2bc44c283c30c9e 0x1426195898b1226 0x142219dc9130675 0x246440b89070b4e)) (q (w 0x22cc31886870d02 0xe5c186820303ba 0xf0c5af42038b3e 0x80c5a6430d8bd2) (w 0xf0c5784203805a 0x142644a86310b4e 0x22445be8b6106c9 0xd241a5866f0a12))) (q (q (w 0x167c44988851072 0x22644c3898b15b6 0x142645988030cf2 0xc3631885a70619) (w 0x224426585e316d9 0x142401780d3061a 0xcac4c3898b15b6 0x26bc33c881d1132)) (q (w 0x224c44288391136 0x22cc401888f0b3e 0x1a9c0dd855e8997 0xf042c4873b0a9e) (w 0x2b841eb843f0762 0x1afc36189210e86 0x167c1a482b5020a 0x76c0eb81dd03aa)))))) (q (q (q (q (q (w 0x193c1e18ada856b 0xcac4c2898b15e2 0x225431884e71132 0x261c56d45098b4e) (w 0x34c06e830d103a 0x2264195898b0d76 0x226c15a85090cf2 0x132c0ee88910b4e)) (q (w 0x224c4e988b31006 0x24c4101888f1072 0x80e5bb802d0c62 0x11a415ac4b7090d) (w 0x132e1c88a5f061b 0x1a8e23484b70911 0x281c08283b1113d 0x25fc37987470d8a))) (q (q (w 0x167c23484b703fa 0x1aee318836b11a6 0x12dc25783b11429 0xbc06988d308d2) (w 0x18c426586810d76 0x241a265cb4d005a 0x1a0446989db0b4e 0x132e01684cb03ba)) (q (w 0x12242e782ab0cd5 0x2074292852715b6 0x169c44881dd135e 0x226c33c89db1132) (w 0x132c4448469096e 0x132e1018b77005a 0x22ba35dc33f0ed5 0x1b0c3a183db0a66)))) (q (q (q (w 0x23f41cb859f020e 0xcac4c5472b8d02 0x14942938ada8ed7 0x24bc2848080913f) (w 0x1afc35e889112d6 0x26bc1a6810503ba 0x1dac44f881d01ba 0x200c44d86791132)) (q (w 0x132c39589d31166 0x2060168b770406 0x15440ee8b6f0af5 0x176c08242038b26) (w 0x9dc5a144cb83fa 0x176e33c88d08a13 0x20601682cf0101 0x1a8a395c4e71101))) (q (q (w 0x24c61678a37018e 0x7f41b282410e11 0x1cfc39386f51336 0x65444d47098e8e) (w 0x1d04490855a92ff 0x136c2728ae115d6 0x14d61cb859f0a6a 0xd92384c1dd0e11)) (q (w 0x228c2ef84790ec2 0x110c1d883bb0876 0x14d43848ae1140e 0x15445be81c10376) (w 0x22c2288b451122 0x1dac44f8adb0832 0x28dc33c8899130e 0x207444988851072))))) (q (q (q (q (w 0x64c0ca87e3030a 0x21ac4bf83970b3e 0x65444788890596 0xb404082cf1262) (w 0x14d613980a68103 0x512384c0c10715 0x95c0f747618232 0x155a44fc5890b06)) (q (w 0x34c15e45578b76 0x25fe238838c9263 0x4d250ac6c70f31 0x22405346d38da6) (w 0x1b1c4fd4a2184e6 0x2d0e34088e295cb 0x12225afc0811116 0x186430e86670556))) (q (q (w 0x3744114b618c8a 0xb41678b5e96db 0x2d7e30e8488805b 0x17061ca85c10ab5) (w 0x2dbe06e833f0571 0xaea5bbc4110759 0x1a644608b7b83c6 0x15da5c2c6ff0df6)) (q (w 0x294220fc41f0836 0xccc2c24a5181ba 0x2e2605a812c8667 0x1da5c5c2eb0ca9) (w 0x5e05380a9002e 0x5c40b782590121 0x2e362e486628153 0x17e43314b8f8c9e)))) (q (q (q (w 0x182c3088a809723 0x2a06306865e8c17 0x2a725c9c39707ad 0x16fc2ad4a9d807a) (w 0x26fc02d4b958aa2 0x12b421783cc80b7 0x18c423884af137f 0xa42b381d0972f)) (q (w 0x17340e4856c9733 0x160c05085849737 0x2e762aa856c8143 0x2e7e2d285550ad5) (w 0x18125d0c469095d 0x15540504ba3887a 0x2baa5d2c62f0b4a 0x38c34d4ba78442))) (q (q (w 0x1d341f287c901b2 0x126c4b285769753 0x2eb64b2857a9757 0x121a5d7c5df1745) (w 0x12d44c04bb18722 0x24a44cd89ee9767 0x2ed607d8ba093df 0x51a5dbc9c108f9)) (q (w 0x11ea0b2c16502ce 0xada0b3c4c7099a 0x1262266c1b10366 0x5e40824bb981ca) (w 0x2ef649787ba9777 0x1c6a5dfc5550c59 0x2f0614f8b319662 0x22725e1c5471149))))))))) (q (q (q (q (q (q (q (q (w 0x12e425b88a51166 0x201440f84ad02f6 0xe0408d811f016a 0x18c426984d509ae) (w 0x22a42aa88ac8237 0x1d0c1eb8af90b32 0x2274316847d0eca 0xe041c28383096e)) (q (w 0x6345e14bc58c62 0x11f43b486c70202 0x12225e3c381070a 0x22745e4c487004e) (w 0x57c08c8805178e 0x2f1425680d301fa 0xa6c14c811b06fe 0x18c426984d509ae))) (q (q (w 0xe044598bc2978b 0x20140c58ad7113a 0x12b407e815f0232 0x221431884d309aa) (w 0x214c08d837f059e 0x28cc537411b978a 0x22ec06e84e7020a 0x201408c8985103e)) (q (w 0x229444e81951166 0x221408d84b9096e 0xe045e28853059e 0x22ca08dc4d710da) (w 0x19e445f48b3831a 0x2f0e340888495af 0x24ea5e2c4e714dd 0x46440f4bc7832a)))) (q (q (q (w 0x1b1c5e34bcb900a 0x2f2a5e3cbb90ee6 0x1dca5e5c185031a 0xe1451d4af795ee) (w 0x22845e580e50706 0x12ec56984889797 0x2f3e21e8548979b 0x151c25d847d1139)) (q (w 0x2f2c452810102f2 0x1dcc3b686c712d6 0xe041c283831772 0x2f2e45080e509a6) (w 0x22b25e8c4e90901 0xe0c2c785a7159e 0x2f563ca8bd3870e 0x46e436811b1795))) (q (q (w 0x2f2e1c283831771 0x1dcc363818b1275 0xe1423e4bd79796 0x1db44b58bd98702) (w 0x13cc5374bdb9796 0x2f6e5ed889c94df 0x22fa4c6c98d053d 0x1d7c23e4bdd8cfa)) (q (w 0x2f8633b88be97bf 0x25ec45d4be39176 0x18f25f2c4d717c2 0x22da5f3c9290f76) (w 0x249a5f0c11b17c2 0x11f43b486a912fa 0x32a5f4c381070a 0x122424380b3004e))))) (q (q (q (q (w 0x2ee44504beb89aa 0x24a45f584b517db 0xbcc192829f0e26 0x22ec5f4889d0cce) (w 0x135c1c2838317c2 0x21b45f288530502 0xa7a5f0c11b116e 0x37440f4be585e6)) (q (w 0x2fae5ee88a497d3 0x2f8608d88b717c2 0x15225f7c67f117d 0x2fbc45b4bf188b2) (w 0x2f84442811b17e7 0xe141c1894c8237 0x1b6e36d8772929b 0x25364a6850701d2))) (q (q (w 0x151a5f0c3a91705 0x1b6c24e4bf58a42 0xdfa36dc3850706 0x11345fbc00d000e) (w 0x11fe23f829e97f3 0x2fee2a5842d02e9 0x157a5feca991151 0x2ffe2ce863d161a)) (q (w 0xe041c185a107ad 0x300e11881cc9803 0x19aa602c4fd0a91 0x4544024c07864a) (w 0xe1c1c18ace9813 0x303619286669817 0x12325fcc45317f1 0x26140954c0f8ad2)))) (q (q (q (w 0xac431282910526 0x22a2149c31f0236 0x6dc1c3838117fe 0x2f8c18f829312ee) (w 0x2ffe2d0863c8527 0x11f44b58c118f7a 0xe141498ad3113a 0x18ec16942938702)) (q (w 0x3141bf42938526 0x2fbc4424ad38166 0x1ed63da87729827 0x207a149c2931825) (w 0x1aa414f4c099812 0x305e34088be982b 0x123c291840d17c1 0x67456985470a9a))) (q (q (w 0x198c171812d0256 0x12ec5e486230cce 0x22925f0c37f1162 0x2f865f08c19982e) (w 0x26f260bcc171109 0x1ec260dc3870702 0x30761c383850c8e 0x1aa449382f30cce)) (q (w 0xe1423e87690ebe 0x1a60fc2810702 0x30862a68523081a 0x249c38d899508f9) (w 0xcac4298381070a 0x308e17982e30256 0x2f2a610cc210a8d 0x12e4450896392c6)))))) (q (q (q (q (q (w 0x1944096819d1842 0xe14458866b0cce 0x199a610cc230702 0x308c610812b05de) (w 0x2f8444e8c17114a 0xa4c45b811b10da 0x2f7a5f0c88506fe 0xa041c08385183a)) (q (w 0x53c011848c97bf 0x2f7c44e4ad395a6 0x4b40cd8ad3182f 0xdfc33386230ca2) (w 0x21b41678853064a 0xa4c45b8be10236 0x3076354878e95a7 0x6fc2b08c218542))) (q (q (w 0x2a6445483870702 0x214c14086650b7e 0x4ac17182ef059e 0x46c4368be115a6) (w 0x12ba177c293116e 0x12622b0c4ad085e 0x12b2569c3850706 0x30225f0c631096e)) (q (w 0x22720c3c187031e 0x63e1c184bb0796 0x30263d88713053d 0x3a428a81830db5) (w 0x2f5c4028115103e 0x3236dc3410212 0x12e4256851f1316 0x2e445886db1142)))) (q (q (q (w 0x1a0445246db816a 0x127236dc8bf0db6 0xe0c072818d15ee 0x2f5e2828af7870a) (w 0x305a611c4bb182d 0x2f5c4528c230912 0x2f5e1678853117e 0x22724b7c4b912dd)) (q (w 0x22845ef8c178d46 0x214c05c880517ae 0x186436d8885059e 0xa045734bd78166) (w 0x2f7c382872097bf 0xd341408387070a 0x214c5eb8115103e 0x22fc36d8885059e))) (q (q (w 0x1b6e33386190c8e 0x11fe1c0838508fd 0x18c4094896f1831 0x56c36c871a97af) (w 0xcfc06e8183124e 0x454195881f10a6 0x42425684fd17ae 0xb8c17980b50172)) (q (w 0x307c4294bd78c62 0x1b4c3b44c198656 0x30644028bd109d2 0x12dc452889d030e) (w 0x4241c08bd70972 0xf2c402418785e6 0x1aa449388530656 0xbcc1c18bcb0ee6))))) (q (q (q (q (w 0x63e0c784888797 0x20140c78bc71149 0xf2c44e83850706 0x12ec4a688a4831f) (w 0x207c244833f0306 0xf2c44e818f022a 0x2cc08481871142 0x63451d41098172)) (q (w 0x61e07283850706 0x1db20c7c4bb0911 0x63c44e8bcb116a 0x61e1c08187114a) (w 0x229460b84e908fd 0x61c450863112de 0x201409488530502 0x4244428325063e))) (q (q (w 0x2d436d82f305c6 0x21b417780b30172 0x42614988b70236 0x2212094c5991815) (w 0x2b5c4524187832a 0xf2e08488bb05df 0x221223fc8b117f1 0x1d0c1eb46d38cf6)) (q (w 0x1e5c4f68a068db7 0x28ee2d38644929b 0xb3c3694ad78c5e 0x16944d546d390a6) (w 0x2f5e072849c978f 0xe141c184b917d9 0xe141c18bd697db 0x2fe61a68bde97af)))) (q (q (q (w 0x2f5c4508521103e 0x185c38784a70e4e 0x19241c383850502 0x152260bc6d309fa) (w 0xa0430b4c198352 0x307e3248387070a 0x150a369c4a70da6 0x1b4c5f68c1708fe)) (q (w 0xf2c08d81091176 0x42614988b710da 0x12ec45089631139 0x46e1c083850972) (w 0x306c149c1bf1841 0x1b4e2d486448797 0x22b2084c109117d 0x11c25649638b4e))) (q (q (w 0x302c4b14bed8952 0xf5c39f89639336 0x21b41c083831817 0x2044524c178b1e) (w 0xf2a040c4910972 0x22a404088530502 0x11a425b8bec8103 0x266c09443cb8c62)) (q (w 0x1b643924c1b8ebe 0x308e31886449843 0x12dc44e8c1b08f9 0x18c43228381070a) (w 0xeaa60dcc1710da 0x7ac2b583191316 0x1b5c2aa85c9100a 0x22c42cf88a91166))))))) (q (q (q (q (q (q (w 0x22741e480030702 0x191425c88a513b6 0x12e41774c258c62 0x309445d86310c8a) (w 0x309607b84b285df 0x309e31884b90c89 0x30a62aa80811845 0x2f140db8a191175)) (q (w 0x1d0437a896b03f6 0x227404083d70e8e 0xe041c18c23096e 0x2294318858903aa) (w 0xf241778c29184e 0x21b460b8c1b115a 0x11425740818212 0x2f160ce854685df))) (q (q (w 0x228260bcc1f10a5 0xb3c0c34c1b97b6 0x25dc4544187820a 0x2bdc40289d1064a) (w 0xae445d8341110a 0x61c4298281183e 0x129c39386c71242 0x26cc07287730eda)) (q (w 0x306c25d88a50a0a 0xe1c1c083850706 0xb3c5e141879142 0x61c45f49d190a6) (w 0x21b40408ad7030f 0x229425d8bda95ef 0x306e154856c97b7 0x30a621e84fd0a85)))) (q (q (q (w 0x30ae2e485cf0759 0x134c21484530015 0x1b1c5dd85470a9a 0xe0c0728bb90ee6) (w 0x2f6c45283851162 0x21b408480811142 0x214c0ee8a3e97b7 0x2f0c1c28383059e)) (q (w 0x21b404088a1117e 0x2065ed8af7115a 0x22c41ab8a9f0429 0xf161e284b2947f) (w 0x2a7e32884d70255 0x199a57bc309053d 0xbcc4c54bc38c46 0x2045ee88b697b7))) (q (q (w 0x2fce0408bf297bb 0x34c5698c150ee5 0x23426981a302ea 0xa04095812506ba) (w 0x214c17982e3155e 0x2fcc442897b0cce 0x2f74452886d1162 0x2b4e0848009153e)) (q (w 0x25dc454859d0ab5 0x19ac2df83870702 0x24845f78885064a 0xe0c5698bb90eda) (w 0x21b404088b7070a 0x12cc2068af295a7 0x4b429080f70a92 0x1864311865109ae))))) (q (q (q (q (w 0xc9433586670012 0x49a579c8b10352 0xdf25f7c4d30a42 0xba42a4866b0bfa) (w 0x49c09581a305c6 0x28fc1918666824f 0xba607b81a30242 0x28fe09282e30ccd)) (q (w 0x2fbc54f812705d2 0x22846098af30012 0x42404088b715a6 0x2fb2084cbdd114a) (w 0xae2093c6190c46 0x19aa174c15b1842 0x2cec6004a9f9542 0xdf2550c5a10c7a))) (q (q (w 0x4245f145f78bee 0x522040c081116e 0x2eea084c1a9063a 0x25da569c19d17d2) (w 0x9442ff4af3863e 0x11fe005847e9677 0x12225eec59d0c79 0x2c5fb4be388da)) (q (w 0x2fbe2e48a0297d3 0x11fe22688b108fd 0x11ca5f4c8b117d1 0x146c4cf4bf38e4e) (w 0xe144c6847c933f 0x147c5f44bf78702 0x2fb41c54c018a36 0x121c31186629827)))) (q (q (q (w 0x3086205840d182b 0x30b614d836905a1 0x2f7e06e89d717bd 0x207c5ef834d117d) (w 0x5e461688850346 0x15325efc86d0a9a 0x3943b986c71776 0x163c4b14bbb97ae)) (q (w 0x2f5e35e810492c7 0x207c06e818312c6 0x228431885210c8a 0x13f416788851776) (w 0x21b45ef88530a86 0x151a4b1caa1116e 0x21b4537880515a6 0x1d044b587470d8e))) (q (q (w 0xe044b1843d07aa 0x305c45f48058706 0x201444e846b179a 0xe041c183d513da) (w 0x10f455088b710da 0x11bc5f6480592c6 0x2ee449583d494df 0xe0c4028a6f1142)) (q (w 0x10f44368381070a 0xf564b1847f12c6 0x20430c861d09b1 0xf564b1847f07aa) (w 0x191423f864f1721 0x22dc1ea88bb12c6 0x136423f43d59542 0xf5430c861d0102)))))) (q (q (q (q (q (w 0x2f4c322408192c6 0xaf40ee88ad0c5e 0x1dcc3b787270f2a 0x207c074834d093a) (w 0x22845f4851d117e 0x20427e8c010852 0x22dc43683850706 0x258c22989631542)) (q (w 0x20408d886c8103 0x1912040caa1116e 0x4a4456862f030e 0x2f2c3b7879517aa) (w 0x40a08dc86d0922 0x2ff445d41299466 0x1d0c60f864715f2 0x1d944ca82f30f62))) (q (q (w 0xa045ec8bf70ebe 0x22744e88387070a 0x21b408d88a113b6 0x46e45f8081114a) (w 0xe0c08d858f1815 0x2faa08dc86d0702 0x20608d88b70102 0x12a208dc1b70ae5)) (q (w 0x11bc2564187879a 0x15bc601856a87ab 0x127627e8bce88ff 0x156a402c639058d) (w 0xfac295481f964e 0x1b9e37381e490db 0x15b2456c22f0399 0x251415d492b8b9a)))) (q (q (q (w 0x1c006875292c7 0x25fa4e8c8cd0016 0x18d425584ad0792 0x294e1de8a5292ff) (w 0x25e24e3c637138d 0x1912537c3490696 0x19444e24aa18976 0x15b412b866312ee)) (q (w 0x155453185c90b06 0x7324e2c5a70c5e 0x15ac1168ad38052 0x198c310856d15f3) (w 0x200a5c8c5c912ee 0x11bc4cf4bbb8656 0x2f2e4a282b8933f 0x2f36494892f01ca))) (q (q (w 0x2b8a5e9c17b0201 0x3ae37f869901d6 0x2132571c9d70575 0x1a1c4204bd58d02) (w 0x2fa61db8a4c97bf 0x21225f5c6c5020d 0xe5c2af4bf78cee 0x21225fec1b5035e)) (q (w 0x19dc4264c018cfa 0x29fe0f48a7e9807 0xb2441c867f1099 0x2e72605c2cb1092) (w 0x268c4264c178b92 0x2c006874a983f 0x11642a6474b800e 0x18f456f87c4985f))))) (q (q (q (q (w 0x210a618c5a115bf 0x25dc4214c338b3a 0x305c4214c358b3e 0xaa42cc859f108a) (w 0x307a60bc58f186a 0x7ec375892f0366 0x6bc0d88c17183f 0xaea60bcc0b106e)) (q (w 0xb3c41c4c3581ca 0x30c44248c17186f 0x28b60e48a2c982f 0x309a266c3390999) (w 0x163c60f4c318b4e 0x6bc0d884b90c8a 0x20e43188c0b106e 0xb3c41c8bdf059e))) (q (q (w 0xeaa5efcc171096 0x117c3824c1f8822 0x2b72382c1b50366 0x2a8431788450b32) (w 0x212c3248705107a 0x1c8c1528721182e 0x2f7c41f80e50576 0x6cc0d88c0b106e)) (q (w 0x163c56e4705909a 0x1c8c15287051873 0x6cc0d880e50576 0x2f7c41f8c0b106e) (w 0x6cc0d88c348e0b 0x305c343884a97bf 0x1c1661b87051082 0x12ca605c4e71295)))) (q (q (q (w 0x300c4254c3781a6 0x1c163828849182e 0x41a601cc031091 0x165c31e4c178312) (w 0x30f62188a5c9877 0x6cc38282a11069 0x300a61fc989035e 0x30e45504c03859a)) (q (w 0x212431986871082 0x20f460188390d0a 0x20da601cc3f0dda 0x6cc0d88c03186a) (w 0x2f7a601cc3f0e42 0x6bc4b9896792ce 0x11ea61ac705106a 0x1c6c3d889950cb2))) (q (q (w 0x300c22f8a490e26 0x1c1441a81b50366 0x212c5c688428cb3 0x1ef431e859d0c8e) (w 0x1ec432c8a491312 0x1c1441a81b50366 0xbcc4cb41b588be 0x6d60da88489807)) (q (w 0x20d40da87131491 0x2ff442141b58e0a 0x41c1b781f6987f 0xa9436282cd1072) (w 0x20dc52487190e36 0x6bc0d881b5186a 0xa8a0dac705106a 0x199c41b82f312ce)))))))) (q (q (q (q (q (q (q (w 0x6bc55086190c66 0x6d441e8705106a 0x210a0dac6591096 0xa9456e859f1722) (w 0xb3441b8bdf0e46 0x196632c884b0e0a 0x20e40da8bd51081 0x188c24641b58cb2)) (q (w 0x259e2d481b48cb3 0x179a4b6c96d0dd9 0x169c4228add04a6 0x163c0d889671086) (w 0xbcc33541b5836a 0x2f56214854c92cf 0x21245efc9891821 0x6bc0d982a1036a))) (q (q (w 0x29fa0dac705106a 0x167c5fe4a7f8c6e 0x21040ca810697fb 0x30460da883f0972) (w 0x19142c785a9187d 0x1c6c3c586c51822 0x6d441f86310e32 0x292638288351492)) (q (w 0x6c438c82a503f5 0x276c2c782a1035e 0x20d40d781b31823 0x20fc524883d0e0a) (w 0x13341be4a49836a 0x1ff45d285eb14e6 0x5e40c68261108a 0x210c08381f70b32)))) (q (q (q (w 0x12e44208bfd15ba 0x6d441f88470362 0x1e2c1528713125e 0x25cc38d86c50e32) (w 0x20e40d782cd106e 0x191438288351492 0x6c60da883f0c62 0x2ff43c786f51871)) (q (w 0x6c60d885a91086 0x6cc0d88c111079 0x20fc3828835035e 0x211c3a541b1836a) (w 0x182421585f0836b 0x116454341f78c02 0x1d2e01483aa899b 0x1ff62e784530c11))) (q (q (w 0x181c2e885ed0429 0x1ff40da844d0c12 0x211c33f88390a12 0x193c32881b11092) (w 0x20de0d88c00836b 0x21040da8b8d1865 0x26243de863d106e 0x20d40d781b30542)) (q (w 0x21340d888490e0a 0x6ce3dc857a835f 0x163c0d88adf1091 0xc944c541af835e) (w 0x6be0d7884a836b 0x21340d781b117ed 0x46432a862c835f 0x154a0d8c5290532))))) (q (q (q (q (w 0xe1c1fc4553870e 0xfe62348be0870f 0x25ba050c62f0141 0x18bc5df47058c62) (w 0x20d631c8bb48f73 0x2b8241bc009172d 0x164c5be48398b3e 0x13c0018050907b)) (q (w 0x33400280d0809f 0x161c30d858a80a3 0x3462c98364819b 0x2d821b2c46d0e15) (w 0xffc5a445878976 0x1c2e2d48b908b17 0xf9241fc4130295 0x26f2420c4db09ca))) (q (q (w 0x188c60748438aa2 0xcac333866b1642 0xa40e84845818e 0x19ac3118231091a) (w 0x31c19589851642 0x18f445a87bc908f 0x1ede3db863c9093 0x212e0df828112d9)) (q (w 0x6fc0ee859303f6 0x25be1c387b0909b 0x7ea4dec1c50541 0x141444d4a4983be) (w 0x140ce812c95bb 0x2af40e8814d029e 0x2b7e327898483a3 0x12041dd83ff1145)))) (q (q (q (w 0x26542bd883914ee 0x1e1c3c6899b13da 0x77441e855b0382 0x16fc44288930aa2) (w 0x223c2cf89d30cd6 0xf1c5094ae1835e 0x22445788585084e 0x25dc20c889515c2)) (q (w 0xf1e165886b0bda 0xf1c2d38ae11121 0x25dc20c82cb10d6 0x211c2e882151112) (w 0x186431086230ca2 0x22544c289770cd6 0x1dac56f8adb0656 0x1a841458616878f))) (q (q (w 0x191c18b868d0476 0x228c331866b0f36 0x7040dd85bf05da 0x156c200841b0776) (w 0x1e2c41c8a070abe 0x1a543b289950e86 0x195c4428893112a 0x15da145c1af0aa2)) (q (w 0x2bac1da889b0bc2 0x1e542af855b0376 0x154432b88850f16 0x374382881c8c2f) (w 0xb2c081886b01a6 0x29dc22e845f1116 0x223430b87650d86 0xa2c27084e909e2)))))) (q (q (q (q (q (w 0xf1c401888913a6 0x223c2d388910b1e 0x1044335428b8b52 0x32415583ad0c2f) (w 0xb4446818f090e 0x63e4458469096e 0x150c509c43d07b1 0x24b43cb84fd13da)) (q (w 0xedc0ee80e50bce 0x2e02570c4bb1702 0x28dc56e892301ca 0x163c1e38ae1111a) (w 0xa2c0c783b7111e 0x63e2d388910b52 0x3342f5831715e1 0x24bc494896303aa))) (q (q (w 0x22441d886bd0c5e 0x22544968923020a 0x223456e83c7146e 0x276c44580e50b0e) (w 0xa2e0c782cb10d6 0x161e497892912c5 0x2ee24b1c5df139d 0xedc4e7c1031282)) (q (w 0x21ac22f8add81ca 0x2b8614588890596 0x29dc5dc83b11389 0x1afc35e896b1252) (w 0x39457088910206 0x2224435889508be 0x2a624e2c2cb0516 0x15ac2b986210552)))) (q (q (q (w 0xb42e488b30722 0x27144458c27111a 0xf1c401828b1112 0x36424c418f831e) (w 0xf1e1db828b88ce 0x27161508c1d0abd 0x247a570c4bf0a8d 0x15e24a0c1011282)) (q (w 0x90411f8a0b9416 0x2d861db85769693 0x3940814b7d8aa2 0x2cb659688e49703) (w 0x19aa597c8f7165d 0x14625c8c5d10652 0x244428cc6f70ef6 0xedc24c477b917e))) (q (q (w 0x1c260648708972f 0x247a5dac219038d 0x141c4714bbf97ce 0x14144194be18a16) (w 0x24625f0cbe11046 0x24525f3c6830cfa 0x19dc4784bf7914e 0x156c11082ec97fb)) (q (w 0x3a110c6110abe 0x1fcc0058007001a 0x2f565ea8546801f 0x121a600c4530a91) (w 0x24842bf4c0f896a 0x37c28784969823 0x3076141829e8a1f 0x30ce22a844f000d))))) (q (q (q (q (w 0x41261ac6270919 0x42a61cc0df0306 0x6bc367410b835e 0x2a8e0d78aa28d9f) (w 0x1ea253ec1af14f9 0x6bc45e47a9835e 0x1a360d7868c917b 0x1a42000c1af0001)) (q (w 0x6bc4514691835e 0x1a6e0d7869a9147 0x1a62349c1af0d25 0x6bc37f4699835e) (w 0x1c060d787008dff 0x1a8237dc1af0df5 0x6bc35346a1835e 0x1f260d787c88d4f))) (q (q (w 0x25e2076c1af01d9 0x6bc5ab4979835e 0x1c1e0d7870696af 0x8223abc1af0ead) (w 0x6bc4604209835e 0x2e160d78b849183 0x29ba5d4c1af1751 0x6bc0754a6f835e)) (q (w 0x84096814c81d7 0x241a096c005004a 0x3944a041af8c5e 0x1c0058784987f) (w 0xf92620c8eb001a 0x6941be4c438d36 0x18e407984ac988b 0x17243044c4788e2)))) (q (q (q (w 0x312e0df82a09893 0x156a626c6250cc5 0x13540954a7b94f6 0xf34255412b8172) (w 0x37c4a04c4f92fe 0xcba629c18318a3 0x1d262ac20b0422 0xe4c6214075846e)) (q (w 0x3166064848c98af 0x316e310862905e1 0x317614080e50571 0x317e28a80df092d) (w 0x1ef4354896b13c9 0x19dc48749e58f8a 0x318e0ea858498c3 0x160a632c1bf03fd))) (q (q (w 0x16e4633c5850092 0xf246124c698b76 0x16dc2de8664984b 0x31b60ee89ba98d7) (w 0x28ba637c181020d 0xb3c5694a2f83ba 0x83c2d4856b0ada 0x29d2638c5bb0b6e)) (q (w 0x27b40ff83db036e 0x2ffc3e287c30dea 0x112453ac5bb0b6e 0x6040824c739216) (w 0x77c451847c98eb 0x1ef437a896b03fa 0x18f422084450f8a 0xe441d5801114ea))))))) (q (q (q (q (q (q (w 0xfcc00788b10b5a 0x16b646683ed07ee 0x29d62b881b7167d 0x16b62dd85b70b5a) (w 0x16ec2db826114e9 0x29b43a44a759216 0x21f45ad84b5106a 0xf5c0ee83b1076e)) (q (w 0x1f0c37a89ed03fa 0xfcc1f6863d0f8a 0x31cc1d488eb07ee 0x9842d68a750722) (w 0xfdc1f9827b001e 0x31c4485859707da 0xfb63638102801f 0x18c41e58469030d))) (q (q (w 0x3e00788f6830f 0x31821f9c1dd03f9 0xfde1bc891318d6 0x266c636866f01a1) (w 0x7e22d6c6eb125e 0x218c0ee81bf1096 0x98416682cf10fa 0xfdc485800f0b26)) (q (w 0x243c5388c6a801f 0xb344ee41f98426 0x19be0d5854c8427 0x1d2600785a71201) (w 0x1d242c28c690425 0x240431785bb0b72 0xec4066400f801e 0x1d2607285868427)))) (q (q (q (w 0x242a41ac1a302e9 0xeaa007c00f07ee 0x16f433143f7804e 0x2b4c2b5484b8b6e) (w 0x39c24b4a6d8ada 0x11c021836294e3 0x2cfe1cb847c94eb 0x2972561cac31771)) (q (w 0x11a46074c618972 0x31a62348bc8981f 0x157254aca950919 0x522635c21f0446) (w 0x243a638c14b003e 0x2254425c67b1096 0x22f2007c913001e 0x1402639c283050a))) (q (q (w 0x1a6c39e45018d26 0x31de1cb88428e7b 0x1c9c4cd8aff056d 0x77431e87c50f76) (w 0x60c06f892295ff 0xbbe02482ee98f3 0x1eb62e387010f59 0x180263dc0490799)) (q (w 0x31f600785b70b72 0xa8a63fc929172d 0x28741e94c81836e 0x6fc14e4a1d8ab6) (w 0x16b62d689e69907 0x218c43e8c8583ba 0xf32643c2cf059a 0x321c4894c898086))))) (q (q (q (q (w 0x16a447b85a71202 0x198c4874c7d98fa 0x31f444a89130cf6 0x1f122dec5b70b7a) (w 0xbcc3db490f87da 0x16f433e890a8f6f 0x12aa475c8eb1226 0x23744168521096a)) (q (w 0x40c06980e501ba 0x20e446687c50d8e 0x27b41ec83b111ee 0x16f4485863d0f86) (w 0x1814300858f087a 0x31f600785b70b72 0x218c0fcc67703f1 0x18dc2c681d513ce))) (q (q (w 0xec44758c7d10fa 0x1f0c37a89ed07b2 0x168c47b863d0f8a 0x16f448589130b76) (w 0x10f4300858f112a 0x3c2db85b90c0a 0x7ec0db857091ef 0x24042dd85ab03ba)) (q (w 0xf6c1c887c50dea 0x242c31e87c313da 0x18042c7843d0b7a 0x3c2db85b90c0a) (w 0x321e46086fa98fb 0x16f448581f91225 0x322e01281cc83f3 0x12d423485710916)))) (q (q (q (w 0x83e2dd85b7041e 0xd6c1428be506f9 0x5e40c0882d01da 0x23341cc8103020e) (w 0xe4446e85ab041e 0xf641ed83bb076e 0x1f0c36386a913da 0x7e4431863d0f8a)) (q (w 0x11643f98c7d10fa 0x10f447b890111d6 0x16e430086050b1e 0x225400788b10b6e) (w 0xa72007c5bd1216 0xe5c45a40ed8506 0xe5c26f8b6683f3 0x16de350879a841f))) (q (q (w 0x7fa2dcc8bd0af5 0x112a2ddc1bb04ce 0x3bc38a45bd8d72 0x157a14bc46d052e) (w 0x244a35cc1c1073e 0x1a4a007c00f1096 0xa8238ac6fb03b6 0x38c34d479b928a)) (q (w 0xcf437f47f381b2 0x6e43d4482d8686 0x218e06289f09097 0x40a43ec4590c09) (w 0x1aac3d8489581c6 0x241a103c5b5040e 0x1dd427c46ab8cfe 0xf8427c46f98df2)))))) (q (q (q (q (q (w 0x25ac22f8b3e87c3 0x81a3bac63d0f7a 0x1b1c5c042078b66 0x18f4466c7c51163) (w 0x2204164889891bb 0x23de18f8bba91d7 0x7ec0ff823d03c9 0x21063f9884083cb)) (q (w 0x38c24c803503f5 0x71c100828c806b 0x1b8c26481e50f62 0xe1c1d98ba90dca) (w 0x3943f986910d32 0x12541c180e301b2 0xe640e3c4031252 0x1bd41db889308be))) (q (q (w 0x125423d829b0f8a 0x117c23e87bb1252 0x2efc31e87bd12d6 0xa3633b88988403) (w 0x4c083836f03fd 0x410381c69203 0xe0c07180d901ca 0x24040e3c929092a)) (q (w 0x11ec23e8201076e 0x1f1437a86c70536 0x117c24a87bd12d6 0x2efc31e87bb1252) (w 0x172443b42018eea 0x39418f866b0592 0xedc0e34901977e 0x2c020e3c929092a)))) (q (q (q (w 0x24041b488eb0cee 0x1dd41008bbf01ca 0xf6420e83e48403 0xe043f98001040e) (w 0xe6424980d901ca 0x1f0c4f687bb0536 0x1b1c44a820102ce 0x11ec23e84030f8a)) (q (w 0x18f43de896b08be 0x18f43e286c70206 0x66c0d488248003 0x25dc19588168403) (w 0x15162a288e8840f 0x23ae0fd8bb503f9 0xa8a480c67f102d 0x416b490b8266))) (q (q (w 0x88c17640018c76 0x91404e42ed8546 0xa0c37f826503fa 0x65c1f184c90f62) (w 0x244202fc4f900be 0x8142d883510cea 0x4cc5d48c1d0b6a 0x7940dc805f09c2)) (q (w 0xedc1e883b30aa6 0x1b1c3ba81c7020e 0x1f1435b86a90dea 0xda406f80e50fa6) (w 0x1b743f987790d32 0x1abc348872d0dca 0x12541c180d90d1a 0x2efc07187bb1252))))) (q (q (q (w 0x117c23d847d0806 0x17e31e87bd12d6 0xecc5d486771221 0x11f4201805f09be) (w 0xe0c3de896b08f6 0x1eec494845f092a 0xe6423e405f8c7a 0x117c000805f013b)) (q (w 0x631e87bd12d6 0x10740bc854507c9 0xf6425f8107087a 0x13f424884930fe6) (w 0x59c23b81030702 0x117c23d847d0806 0x1ef44b587c313da 0x18ec31e87c50d8e))) (w 0x18002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4464580492981355323396),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,235),(10,1950096024462786565),(11,515044718053547161499015979150),(22,125356473065558),(23,279253416017133590),(26,103374078517964625997496327),(27,15237325877750203006983),(39,1179785),(40,116560313417877),(45,2150158270771006118234128973406212),(58,1067465272343003277),(64,1491011),(78,186922681647109),(80,9187550532977523703905),(84,549707643026093256057979797638),(87,15237379927543069720595),(93,968373436358566035),(102,1071984270166769830),(104,1612349146651205687),(117,421967749017640905964235237204143015870468),(118,1387141674538803236),(132,8301904127413720400020),(133,389300641935207681905832873525591345864708),(136,10404382508832086253586),(141,1062977070777794597),(147,1130525566757953671),(148,2793494),(149,116010960257179),(150,65893393982529255817584773),(178,8227964015537009361036),(179,186923352809557),(195,75264118773202451481403598),(199,1139547607808778304),(215,136905774579814),(216,5111776354931606614421562975297691),(217,7261652348774667755353967336112166),(218,139101979811997),(232,4624946528543653260316782477156500),(242,89471357805428340108328966),(251,1062977070844739758),(252,1878056575655444533),(256,869283249305419806),(257,463926291654434864),(259,1139536611953852444),(260,311992928795602618697247981598),(263,1531292599561445461),(265,1071984270166507591),(272,901327947572963502295234478148),(274,126034501461787381667758092),(277,1139539361203101870),(293,126941269622481847775969294),(297,2941225),(314,1053948428160475281),(325,188022327394323),(326,1135012667737448512),(329,196269603987506),(331,959367336615452819),(332,100067639189659),(338,3481897),(346,1121514519011147972),(351,9076811516241478590614),(365,68916630976868551216070813),(366,126035017979635242799349786),(367,864796144500588702),(372,232751467765222564116929134614),(374,110023613337786942260420644),(375,9076770979996205637767),(390,136903627808964),(391,1053948428361834670),(395,1139539361270243502),(396,1139539361270186141),(397,1135012671898681500),(408,9298023808193998979227),(409,616568497283720817802066059390),(410,1135011022027219100),(411,8560320698774472663204),(413,119860593524862),(425,9150553421901131186296),(427,1053948428495978655),(433,549703412597448901392638066830),(434,118761551470739),(447,80273342496835),(451,224307217989731),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(464,11953940565911115702276),(469,116561924366468),(470,125358017388676),(471,125358554259588),(480,12027736550504854511622),(482,74357129229057803783684231),(483,188023401275411),(485,1121518367436087431),(486,126457663250566),(487,9187514500331274297478),(490,9076798003793396162710),(496,105181121531399714988720156),(498,15053020595190753755202),(500,112709740839044),(502,3547158),(503,113809252466820),(505,1333122671218974768),(506,120406322233476),(507,116561924366485),(508,1121518367436087446),(515,37480722217145821701881900),(516,15385147562957692182545),(527,13208337187768711651407),(529,1612345298226110519),(569,1396185707164516383),(570,981902380739747986),(575,8560320698773868544132),(590,123705796321361),(592,8560320698775009263749),(595,3514711),(597,999917878962077846),(600,153935990202390),(613,468400752075997206),(614,8302007728897048961169),(629,1333122671218974756),(640,2576128492272046993798198600974340),(644,128655813984433),(647,1540281106178916383),(652,2555846082366163931527589801771038),(660,1108009767241474203),(666,7674633752568625479820),(683,15436906723),(688,9076770979996205965462),(702,972895731307806868),(703,13135468948547038912565),(707,15237433991081509568534),(709,15385052987366054699085),(726,4685936921012873895974),(731,1643872141999194156),(732,487301963811353673864000347711182460829700),(733,1333122671084838957),(734,262472305868950137102397882384),(736,13134644787616005505101),(738,1639370194458083372),(739,1648386740299874350),(749,1135023662853529684),(750,1135037413527748780),(754,1648378493358686254),(755,1612345298226176038),(760,131407076245678),(763,8818485025670910410912),(773,37782916805584029322084412),(779,139101979844796),(810,138555311210682),(812,138003005079700),(823,1013428677374386321),(839,1134975282328625239),(840,1769950938648330244),(841,1787965337157812228),(842,186923755470933),(843,1914067227443822597),(844,1823994134176776196),(845,1842008532686258180),(846,7748447747163028619411),(847,113260906021007),(848,1751958533056086060),(849,136903627808916),(850,6673502089181634325819466980032550),(851,1769972931565568044),(852,3547445),(853,126451958202433),(854,130857454641328),(856,3219725),(857,3318031),(858,3481873),(860,13134550210374361849861),(861,292764214899245087),(864,3449113),(866,3514649),(867,3547417),(869,3318043),(870,3416349),(871,4683326650489069047411050351887272877389692945),(872,3514653),(873,136905708314840),(874,3383583),(875,1040457422433992870),(876,3514655),(877,233653200797764),(883,14647174191377277050886),(887,10957658747848140128288),(888,9187586561774072807636),(890,3547433),(891,14499618272979467206722),(892,2515281263158786803703400460992540),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(897,139102919524565),(898,9187491976835109216406),(899,32038895664264827462058000),(900,959376134184804486),(901,139104932896948),(903,1945622115810689074),(904,3219821),(906,2150098843603716468584701136879620),(907,3121461),(910,187470423957540),(911,1860016886029533206),(915,3547447),(916,3252549),(917,9297978721614351212598),(919,9150553435095270719608),(922,3547457),(923,3318097),(924,3318109),(926,1472713363241877508),(929,3481929),(930,103915929772164),(932,1860038328989442086),(933,116561924366501),(934,14610298737421724516418),(935,80273342496875),(936,1026900988382969956),(937,954843394345042004),(938,864771401797632064),(939,37480722140567033904218156),(941,1134987379439861884),(944,66195625320336024197562508),(945,12581242475300793319484),(947,136902150701110),(949,139101979713693),(952,26297162157928486757777430),(955,80273342496894),(957,38084705520614419095715870),(958,963850593599782998),(959,819735405523927094),(961,1035908187637710950),(962,1008886589873487968),(964,67102393593621030745907350),(965,3481957),(968,71937838568131166416920721),(970,3481959),(973,103374521194786396806873110),(974,810728206269186100),(980,762603103169254499858438782982),(981,869299194304913553),(982,38085258972469627871150124),(983,1117012568181407864),(984,1860053722890649650),(985,8560329705973257527462),(986,1544768760739938326),(987,851246857006260274),(988,9224493560170953719986),(991,9224227824150620070042),(992,66527433195558),(995,1035926876180766772),(996,119998505593084561080893444),(997,3416445),(998,125352781979717),(999,3407904),(1001,3383679),(1002,125352782274665),(1010,1026920778719633462),(1017,1842020080779714564),(1022,1139538264174731440),(1026,7932955736241568268438),(1039,107603733124160381808033860),(1046,14905541226988472623148),(1050,68010268576990810476822670),(1051,9187514495383337353363),(1052,180326685646928),(1053,1026937271394050132),(1054,463926291520217124),(1055,7564052382712339865754),(1056,2150175606465433851069546549665796),(1057,13134550211474074665013),(1058,1139536614101786781),(1059,1139536064345972893),(1060,4464580486932766097461),(1061,762603103169254499858438725638),(1062,56631627276341),(1066,16912425025),(1073,1031443076219117701),(1078,1008928925903593630),(1079,123709958062287),(1086,1071986468787191953),(1091,11400574283493642354724),(1098,18791194631),(1103,74357498236005667501949062),(1105,262468981064678267941168398340),(1107,136347831435361),(1109,57179973910560),(1110,98967120617604),(1111,50583239688224),(1112,29058850871),(1113,53332018757661),(1114,1878047778421571637),(1116,1116972980930379896),(1118,262474420603587145679784525828),(1120,1787965339640979460),(1126,25300754487),(1134,66527433515063),(1141,89471284018450945624293380),(1147,1139514621720789020),(1152,85770027671580),(1157,11363613213309903577117),(1159,3088406),(1165,1540287703718486098),(1166,12618036870511105556559),(1167,1540282755446382614),(1168,3416421),(1169,423386198426517526),(1170,571992890495254559),(1171,169328817659957),(1172,3383639),(1173,1044961022799356068),(1174,463922444504588310),(1175,3383607),(1176,1396198901773951014),(1177,571987392802848799),(1178,3456788386828252150479121184780894575161032708),(1179,131401304367238),(1180,1071984270166614182),(1181,153937466810400),(1182,9261373529272213880982),(1183,65892360838755939798630540),(1184,423386199433150486),(1185,423386199231823894),(1186,1540282755446104086),(1187,1139540462594072724),(1188,11437373172956055117855),(1189,186923151450197),(1190,197369115754564),(1191,2433056),(1192,981885336094474395),(1193,1067452076055625780),(1194,1067469668241670228),(1195,16980566252),(1196,9297884160865784561694),(1197,13208364209916567396422),(1198,423388948346871830),(1199,9150310206077084893214),(1200,274854729019115366590001463342),(1201,127555160891473),(1202,2941271),(1203,16980475965),(1204,13135613061535890055204),(1205,3416405),(1206,163281033904164),(1207,124836643967869845626306610),(1208,19647332235247981995261984),(1209,169328482099236),(1210,136905774579798),(1211,16980418748),(1212,262470492037476332793191841836),(1213,139104999710901),(1214,16980590653),(1215,8523395679932774531204),(1216,118761685950612),(1217,13134550210372348305444),(1218,139104999612573),(1219,1139531116677685405),(1220,3416373),(1221,16980222140),(1222,187470759501874),(1223,3136315825087020679204),(1224,2924885),(1225,31435797993682746101760036),(1226,3514709),(1227,16980082797),(1228,8302007728899599098006),(1229,3383655),(1230,13171443699621292458022),(1231,1139534415481462938),(1232,1396149973036482579),(1233,11437553318590417354790),(1234,2531625),(1235,9076816018191838306482),(1236,169330361204789),(1237,136904768807128),(1238,1071984268623077543),(1239,571987391796215839),(1240,170428463505427),(1241,12618144956902162448454),(1242,116561118240852),(1243,187473712513092),(1244,9224371956382669463709),(1245,1396149973036736550),(1246,1387164214124494853),(1247,609136020532996765652402487430),(1248,13134568226422340083780),(1249,1603340298196131908),(1250,31435797993673398306619428),(1251,9224412492627606724791),(1252,186923621195844),(1253,1531277205324840989),(1254,1026919676791791668),(1255,391858252256043030),(1256,981901280825409620),(1257,1026926273861558336),(1258,1044961022799618244),(1259,20871118870),(1260,130857454665901),(1261,136904768676053),(1262,100067437764742),(1263,8523404687681584226503),(1264,62870636653085369849487502),(1265,1540300898461999135),(1266,1697907642758242340),(1267,162734499340326),(1268,22079078422),(1269,7674624745369370738828),(1270,3514697),(1271,124825649627337670324174870),(1273,105561573007457),(1274,12885925985),(1275,3547168),(1276,116556621946964),(1277,18791718944),(1278,1531279404817883218),(1279,1531292598621872157),(1280,869298093920936096),(1281,139104060145851),(1282,76171108339870595208839340),(1283,180326685524036),(1284,1026920776303419446),(1285,886458763938104537795170590758),(1286,2293921),(1287,1053946228801650845),(1288,7084401004151520624668),(1289,180333933559878),(1290,2941209),(1291,180875837481028),(1292,1139538264443338916),(1293,2531609),(1294,32644834507279763107266628),(1295,12545173125541533229092),(1296,7674633752569565028492),(1297,864790093025255476),(1298,1531292598487629853),(1299,180875367694404),(1300,572010482681421855),(1301,9335169513865214394488),(1302,9335097462319832539309),(1303,1396172513494884383),(1304,100063947726902),(1305,2793753),(1306,1135044007576961088),(1307,105563586043937),(1308,1265559329550417942),(1309,136905708331224),(1310,391859901523484704),(1311,9335178488075764588690),(1312,1135012667737473121),(1313,238047824592932),(1314,3136315825085544112150),(1315,414377900465455126),(1316,1333122671218819079),(1317,153935319138311),(1318,53332152991775),(1319,1026938368556441637),(1320,1396151622304055327),(1321,103367843513969610435764303),(1322,136901345394752),(1323,1121513960731312182),(1324,819741999438938135),(1325,9334921792243591536797),(1326,117661570228358),(1327,116554742792257),(1328,8744621485983115149468),(1329,1121523316177813670),(1330,74357239914028594649227462),(1331,154484940881956),(1332,29140413874208),(1333,9076811514592278274246),(1334,8707908163813707776172),(1335,2576128490155799620174094440783916),(1336,12617996332616565317651),(1337,1053948428361777309),(1338,549705528586604144961552375943),(1339,12544812896396356763712),(1340,12544812889799421239348),(1341,3984965149814424125508),(1342,314470321470415540720478142508),(1343,8781695141208258961583),(1344,14020088505352483135548),(1345,2924825),(1346,1121524412534521910),(1347,8302007728900270194847),(1348,1013428677844263072),(1349,123709555318944),(1350,1013430327178879136),(1351,9076843046387409543207),(1352,2924576),(1353,75564874335441879278280861),(1354,881477691019384335615975505956),(1355,100067236438167),(1356,139105000005820),(1357,1135023662853726292),(1358,9076843046387410083975),(1359,9335065929974206136480),(1360,1121531562716569813),(1361,386578382959305069783817540949021254983697),(1362,67102393539577835217404049),(1363,468421095994212420),(1364,9076816013242291151026),(1365,6936718953624775065733),(1366,1116998822607650870),(1367,1139539361538744494),(1368,9076870068535266418886),(1369,1130533264211607716),(1370,1139540463466348708),(1371,8486322015906839584791),(1372,1135032458745126981),(1373,125355399684228),(1374,15302172813),(1375,1531277205727518788),(1376,869299739899117598),(1377,103374594950228149008785430),(1378,3394583749619435700255),(1379,16980082875),(1380,887303695062114436),(1381,153935319138335),(1382,1396146124410372127),(1383,13208337187768711561271),(1384,13208337187768912887863),(1385,108313976340645),(1386,972894631594729629),(1387,16711999704),(1388,1265568674258346022),(1389,981897982156210240),(1390,56630687973431),(1391,139102919237789),(1392,9150598492536249680032),(1393,247725469846470678),(1394,29059375136),(1395,1396149973036711967),(1396,9150449855054633795732),(1397,37480722203628425615786028),(1398,37480722203630075017445425),(1399,58337607564905673344139280),(1400,76473634942679432056848572),(1401,139103590424757),(1402,37480722203628425615786033),(1403,1387177408264028189),(1404,71335183677961894706446501),(1405,1603340298196131876),(1406,1139542110049312935),(1407,4464580496828504981559),(1408,106115019817014),(1409,16980082861),(1410,1639378441399312433),(1411,13208337187768711176199),(1412,139104999612565),(1413,8121024544),(1414,3088741),(1415,66527433064470),(1416,544992733207724063),(1417,9150661547879103561848),(1418,869298644079050780),(1419,27918278760),(1420,18858582120),(1421,7637744768021773295756),(1422,13134568226422474448964),(1423,16980082867),(1424,1139514071965794452),(1425,118211795779732),(1426,13135104156977221902372),(1427,16980590701),(1428,108312969494662),(1429,74357461157846294518423702),(1430,125359358943332),(1431,1026940575633997924),(1432,20736901142),(1433,12885893217),(1434,233653200617510),(1435,154488363417638),(1436,57177826164768),(1437,1062977069368352943),(1438,116556353511508),(1439,186923755413586),(1440,65893578449967793822720146),(1441,117654254436417),(1442,1040449725315408017),(1443,74356870862035935812698271),(1444,886458763716739078921877053478),(1445,55531511914528),(1446,125351037247553),(1447,106114751381520),(1448,269902968788186869195566759980),(1449,9335178529859219923118),(1450,127557308907629),(1451,1819512527936503857),(1452,9076843046387410460847),(1453,981902380337037398),(1454,117655865139286),(1455,135804183290004),(1456,13208364209916567371863),(1457,614085362838499057492575682680),(1458,13208337187768711561223),(1460,136352327729249),(1461,1135043454063018081),(1462,963857187447693335),(1463,1396151622304153631),(1464,154488363679812),(1465,74357719596934553157623974),(1466,105565330874422),(1467,130307430326404),(1468,1477237859160735749),(1469,11437445226701466550279),(1470,13208364209916567396439),(1471,105561505669184),(1472,18791194679),(1473,8634103167071704154309),(1474,421967749342159459622661963987299036446724),(1475,2941239),(1476,981886983952621719),(1477,138555311210687),(1478,16980590821),(1479,16980418779),(1480,16980025517),(1481,1477237859160858694),(1482,13135149190774405242948),(1483,1540287703248683030),(1484,128106326491301),(1485,1044961022799421613),(1486,1062977070912282788),(1487,1121526065091354820),(1488,9076770979996407218326),(1489,130857722839121),(1490,1121527164602982497),(1491,37480722203628425615786021),(1492,6936846556150277352341345514569732),(1493,272378244514564324466885181462),(1494,12654934865557425012774),(1495,129754184147025),(1496,118761551708229),(1497,123709488275604),(1499,107606942218118060183298116),(1500,1540278906820018231),(1502,3088695),(1504,270245118056071190),(1505,16980271292),(1506,1013431976445862045),(1507,136904701681880),(1508,118761551708293),(1509,103374594981762692249214998),(1510,1860038328989499447),(1511,123709957603409),(1512,1531277205324726301),(1513,153933708501014),(1514,123709555335328),(1515,27649114134),(1516,22817710147),(1517,16980222013),(1518,25233924197),(1519,2531449),(1520,117658348167263),(1521,118761551200403),(1523,16912425057),(1524,56631359103007),(1525,3514400),(1526,9076798002144061571207),(1527,139103590383803),(1528,123709957603473),(1529,1950128461331087391),(1530,1013428677843878047),(1531,138555109081185),(1532,1396185707164639263),(1533,557140121031335525053537443990),(1534,123153691910240),(1535,3080313),(1536,123709957972128),(1537,16979435581),(1538,123709018079327),(1539,139104060186781),(1540,4501446951832616607794),(1541,1531292599292977237),(1542,139104999710877),(1543,123709488275652),(1544,15385971725539604209717),(1545,609133602681357536394053042308),(1546,1139540462594072772),(1547,18790719505),(1548,1013431975909269661),(1549,8707908163813707849909),(1550,169328817692725),(1551,130306356584580),(1552,1139529467276435661),(1553,136904768684247),(1554,74357461301979076927676551),(1555,136904768757975),(1556,123709554417745),(1557,139104127328388),(1558,12214345781),(1559,123709554950289),(1560,136904701649111),(1561,8634089656273022886021),(1562,124808865546388),(1563,9076798001593970114583),(1564,153937466892319),(1565,25233924199),(1566,131406002446470),(1567,423386199433338912),(1568,1008926177124515936),(1569,262470492037476332790507159556),(1570,7121298999746992775313),(1571,999917878961954963),(1572,1139538264443191472),(1573,169331569106994),(1574,16980476083),(1575,67103352950438941372235908),(1576,423386199433150495),(1577,423386199433420831),(1578,864795044384989340),(1579,2150158272886700103058918511525892),(1580,959382182505652357),(1581,1022421581635739802),(1582,1396163717401862197),(1583,1540300897388216351),(1584,9187491977934352736390),(1585,9076870068535266394151),(1586,1333122671084740656),(1587,9076870068535266394247),(1588,118761685950597),(1589,13134550210374361653293),(1590,1396172513494884405),(1591,18790735889),(1592,846764701413228677),(1593,262474420603564631530274086916),(1594,153933708443665),(1595,13134550211474074804277),(1596,423386198426787871),(1597,126457663250599),(1599,1860043276791988246),(1600,169335864131637),(1601,1387164214594281522),(1602,572013784303329333),(1603,262463237744594295481530769412),(1604,126457663250575),(1605,98967590576277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755148,get4 s2755148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef44b5845f0139 0x21a2000c0010c7a 0x14dc083405f8cfa 0x1f14363845f08f6) (w 0x431e87bd12d6 0x2762e48c068003 0x18641158a01058d 0x4ce007866706fa)) (q (w 0x310a0e3c2870dfd 0x1bea102c3990766 0x7b42c442458dce 0x16d42d987b086a3) (w 0x132637281e487c7 0x1bea146c67f0519 0xbf4151454584ca 0x86c15145538372))) (q (q (w 0x8740ff468d8372 0x1ade17989768d5f 0x15fa36ec5eb0b19 0x4ca176c1bf05da) (w 0x6e449a4133963e 0x19dc43346e58502 0x12e042804a8dcf 0x1164229800b0121)) (q (w 0x3c2a48175089a 0x2004192886a8e5b 0x13bc26f874c8eeb 0x151613485448f63) (w 0xf82076c2f901d9 0x1cdc22543dd87ba 0x20e123808287c3 0x21a2123c31f1531)))) (q (q (q (w 0x320455a47379602 0x17244bb82f31227 0xe4c1dc8204926b 0x22b601088ac840b) (w 0x27c60dc83050545 0xae40ee867312dd 0x10142e246738576 0x25be310856a880b)) (q (w 0x2682580c5a30ad5 0x155458040e781ce 0x217442f89531343 0x85600782149603) (w 0x28121abc00f06ad 0x3c18c4a05801e 0x283e0078a0e8633 0x29ca187c00f061d))) (q (q (w 0x3c5574a73801e 0xc5e0078316955f 0x8aa003c00f000d 0x3c13a422b801e) (w 0x2e007800a84eb 0x2bc2006c00f0019 0x3c5a94af1801e 0x2d4e0078b82963f)) (q (w 0x30ca284c00f0a11 0x864383400f801e 0x2e0e003879c96cf 0x29bc4bc83470a31) (w 0x1c006877e868f 0x9cc2f58790976b 0x6845f84bbb83d2 0x2f96006875a977f))))) (q (q (q (q (w 0x1c006800b0f05 0x202c0d187fa9867 0x2c5c14c7d8402 0x15442ae4b83801a) (w 0x1c0058be49903 0xbd417e86fe97cb 0x32362a8855e85fb 0x2072647c0df17a5)) (q (w 0x206a648c19d0352 0x5ec5874c938346 0xd7c10a4c9581be 0x2c5da4c9786c2) (w 0x32661aa8214976b 0x21d264dc4e9102d 0xce40ba4c939926 0x32661ac8c98993b))) (q (q (w 0x315a64fc67d10b5 0x148c5c14c578732 0x11342a44ca18a3a 0x325c3c482149947) (w 0x329e284837c994b 0x289427983090ec5 0x3d407788b88ec7 0x2e5c4b285e681df)) (q (w 0x32a62f5858492cb 0x1eba655c12908f9 0x30ba656c44f08aa 0x28cc49d4caf834e) (w 0x2ee2658c45f08fa 0x148c5154bad975a 0x148c3d74a2b8c9e 0x26145158ae09967)))) (q (q (q (w 0x28ae0ce89150656 0x152265ac5231945 0x173c3d74cb7881a 0x181265cc66b0c9e) (w 0x1b140814cbb8bda 0x85265fc725197b 0xfb43b94cc18bae 0x15b40138c1e9987)) (q (w 0xec45dc40278ade 0x1ffc1928850998b 0x332608c87ae998f 0x412665c0cd1205) (w 0x69c5f84b7196e2 0x333e3a183d8999b 0x245a668c67b112d 0x196c2ad4cd38cf6))) (q (q (w 0x335e340886899ab 0x315a66cc1151171 0xee46214cdb8a26 0x32f665e871a9887) (w 0x23c266ec0e5124e 0x75415d4cdf8cf6 0x13bc26f897899c3 0x3396121820899c7)) (q (w 0x24522dbc5b70b89 0x114c1d545c58cf6 0x1b6e1db86da99cf 0x2f5428e84530f5d) (w 0xb1a674c54d0a8e 0x2a2c3d74ceb86c2 0x249a676c51d0a46 0x229c4764cef85e6)))))) (q (q (q (q (q (w 0x33ce33d888299e3 0x1da267ac67b102d 0x286c4934cf793ee 0x33ee340891899f3) (w 0x812009c01308f9 0x1ed448f4cfd89b6 0x38c35f81028f6b 0x3326664817099ff)) (q (w 0x11f423d839f1081 0x29742c6484188be 0x340e2e882149a03 0x14546294d058cd6) (w 0x341e654821498a7 0x325c1638629052a 0x141448b4d098c6e 0x343628a89169a17))) (q (q (w 0xe1a687c1b70541 0x14dc4ae43878d36 0x1b92688cc3f0a6f 0xe5c4c746e5837a) (w 0x33f423e4d13837e 0x24a44ca89b308f6 0x26ce22f87130e36 0x28ea67ec35702e1)) (q (w 0x109c2a44a3b897a 0xa6c3854d15885e 0x1ade35b829e9a2f 0x23ca68cc44907b5) (w 0x214268dc5a70b52 0x30f444f4d1d831e 0x14140728d109a3f 0x34860c981049a23)))) (q (q (q (w 0x348e06f81851281 0x394692ccc3123d 0x124423b8a3a9a4f 0x14dc4a04a3b8a5a) (w 0x248417645378a0a 0x1e2c1764d299312 0x21043b487650d52 0x1e8c694876d14a6)) (q (w 0x264c1ce839f0fe6 0x14dc22f8551037e 0xe760c9810685db 0xbb429bc70b10ed) (w 0xbb6040829b0cae 0x21e23d1c35706f9 0xb3451d8d1105da 0x2106072892c85db))) (q (q (w 0x1414167885f109e 0xbb651d82ed059a 0x28ee68986131325 0x294e43b8a09037e) (w 0xa6c385845f1a4e 0x34a60df89729a23 0x34ae0728cbf18b9 0x344e140845f1a25)) (q (w 0x6e435e87010ce5 0x32f4339c9730206 0xd241a58d13197e 0x117c07282811a56) (w 0x3444385845f14a6 0xd2c3394a538536 0x34ac65f8cbd0692 0x19ce22f80e50502))))) (q (q (q (q (w 0x28ee0df83971475 0x349a529c2cd14a5 0x330c5cb46738ce6 0x34460d18546972f) (w 0x3492696c2f30545 0x315a697c0df0a2a 0xb3c42d4c578702 0x3940948a789a63)) (q (w 0x4a61678559109e 0x1140208c9d0579 0xec4531889f03aa 0x68c49789290932) (w 0x40c40c84fd0d7a 0x16942aa8d2f1a4a 0x117c427885d01ca 0x2592094c129059e))) (q (q (w 0x217c42781dd01ca 0x217c56e884e92cb 0x34c409482cf193b 0xbb41668a5308be) (w 0x15b41918ad285db 0x1724698ca990ad6 0x25f41514d3390ee 0x5ec4a0497d8d52)) (q (w 0x21724a0c0df0a2a 0x18bc22f82cf12ca 0xd343da49658c66 0x117c64e47b58a2a) (w 0x18bc30c8965048e 0x91e52982ed0c66 0x1ea2176c5071a45 0xb3c434496593e2)))) (q (q (q (w 0xb344274a53848e 0x28ec47e4c9d859e 0xec451e4d2388be 0x241c1048a6302a6) (w 0x6e40ea81dd03ae 0x32f465f89730576 0x34ac6918cdd1a4e 0x1d9c12380e50502)) (q (w 0xaea104ca53048e 0x28f61408247997e 0x117c51d4a5381ca 0x337468b888e99bb) (w 0x17543314cdd8412 0x34ae35482a29a47 0x300e1518c030afd 0x8261048cdd1a39))) (q (q (w 0x337607282cd10f5 0xf8c69ac6bd0205 0x117c166887b0502 0x224c66e82cf10c2) (w 0xa82104c20919bb 0x11dc3784d378dca 0x8242c7852d0922 0x216c094885e8de3)) (q (w 0x167c33985368253 0x1bc416682cf0252 0x4a610485990412 0x294c65e81f512e5) (w 0xb3444181f581ca 0xb3c43482090252 0x63c38541298252 0x4a4104859f111e))))))) (q (q (q (q (q (q (w 0xb3c689885e8253 0x4a4319862f10f2 0x34ca29bc2090b26 0xb3c319861b0c32) (w 0x21744a98d308de3 0x163c32b86f103ea 0x14dc167861b0c32 0xb420fac1290412)) (q (w 0x4a431981f5031e 0x3a43da412999ba 0xeac191861683eb 0x15ac2b6802915a6) (w 0x8262aa85c90b46 0xdf2022c0450b11 0x16744724537955e 0x1ed62f58aae8de3))) (q (q (w 0x167430085c911f9 0x163c2848aaf0bd6 0x167442e4a538626 0x4dc02c8aa299bb) (w 0x344e4bb88f89547 0x66c47682ed105d 0x1b1c1ce42ed8352 0x67c4e587f50ed2)) (q (w 0x204c4a0882f12be 0x2b82176c45f05da 0x14744a84d3189fa 0x329a699c17502da) (w 0x5e41be4d3986ae 0x39406f8c929a77 0x28ee2cf8a3a9a7b 0x23b24d9c9b31269)))) (q (q (q (w 0x2a9c1c889b319d2 0xedc5cb80d90b32 0x28ec47c82091206 0x20bc48488b708be) (w 0x12fc43282ed1a5e 0xbb6094849108ee 0x18024d9c52317f5 0x168400047b58f6a)) (q (w 0x32aa176c2ed17f7 0x32ae072845f072e 0x1414476895f0a8d 0x12fc69384fd0a2a) (w 0x34fe094849108ee 0x2ab25f7cbef0a11 0x2fec09482ed1a7e 0xbb4094891685db))) (q (q (w 0x342440e42ed97f6 0x5da69fc0d301be 0x19445c64d4181a6 0xbb45fd88969a87) (w 0xbb634081298252 0x194405085eb0429 0xcea6a2c5d10c42 0x2d646824d478bd2)) (q (w 0x341633386210ca2 0x33468480f514b9 0xc640ce81e9196a 0xbb617689169a93) (w 0x325c16382571359 0x34ac3c749ad842a 0x32062c98c809a57 0x9ac4b84d4b8f16))))) (q (q (q (q (w 0x3536113860892e3 0x15b26a7c18b1015 0x15b26a6ca6d1a9a 0x2e326a8ca6d044e) (w 0x19a26a9ca6d0c42 0xa0c2dc46698c9e 0x28ec47e45b9850a 0x4a43408d5588be)) (q (w 0x35660ea80cc9aaf 0x355e6ab8cd70251 0x85251dc45f1475 0x18843288d5b96b2) (w 0x26b40698b969abb 0x19443128d5d11e6 0x169c0f383ce9abf 0x357c2fd854304be))) (q (q (w 0x148c2f6808f0876 0x2cbc10a8c97089a 0x193c32885d10b9e 0x314c41386670cd6) (w 0x117c6aa8a3b11ca 0xc621e7c6330252 0x62c3d4880d0476 0x1aa467f81070aa6)) (q (w 0xbcc3b4896b0d8e 0x352267fc8a911ea 0x352618c832d0bd6 0x126424a80e319b5) (w 0xa1466dc20508be 0x1af44c48929053e 0x62c27081070d7e 0x1ff42298b3a9aab)))) (q (q (q (w 0x13e42628b2f0b9e 0x23cc5cb87f30ef2 0x22a432b84911a92 0x20340ce8cb50632) (w 0x190c2a64b3b91ca 0x13e42628b2f08a6 0x346c5cb87f30ef2 0x20340ce8cb51676)) (q (w 0x11f420183991aaa 0x314c4138cff08f6 0x23d445488e511fa 0x117c1e782f31476) (w 0x23f21e7c1290cae 0x28ec47a88770ce6 0x1ffa1e7cd57079e 0x169c68244038316))) (q (q (w 0x265c53d44c58c66 0x131442f87c70aa2 0x131642e859f139a 0x1b1c6a48403020d) (w 0x29e469787691032 0x248a201c1290922 0x169c20144f98762 0x100c3e38aa68807)) (q (w 0x273422f8869098a 0xb4442e859f10b6 0x4a41b48d57079e 0x15b430b874a879f) (w 0x172454c86210ad6 0x1a0448344038b52 0xf3e38583ce898b 0x19ce2b6822d12ed)))))) (q (q (q (q (q (w 0x17242d1855514da 0xbb617688ec8e97 0x28ec6894a79879e 0x59c28986f894f7) (w 0x24a44ca84951296 0xe4c49a87130e36 0x14b432b845f0722 0x112a59dc45f154e)) (q (w 0xedc59d43dd87ba 0x29b42c785a31206 0xcb45c689170c42 0x172445b8909025e) (w 0x29e453d8a3b11f2 0x2e7253cc3cf10ca 0xedc5534b3b8b46 0x15b41c889030b1e))) (q (q (w 0xcbc1168ab51676 0x117c5c686210ca2 0x23e42e4812906d2 0x29e44328a7b1476) (w 0x221c14e43cf879e 0x150a443c2f30b7e 0x64459c4a3b8a46 0x29ee3288cc094f3)) (q (w 0x19aa5cec6bf0739 0x29ee18c866714f6 0x19ca660c1e919d5 0x8b42b846738bae) (w 0x44e267811299d7 0x7f2267c1b90539 0x18dc6604cff83b2 0x2e426a84749983)))) (q (q (q (w 0xa544e382f10173 0x23412e8d00938f 0x8c5644d01811e 0x1d620a80749593) (w 0x210a634c4b518d1 0x18dc5ac48438b26 0x228e1c288a296b3 0x143a10ec21d0ead)) (q (w 0x165c1f9450f88ca 0x61e25b818687e7 0x2c023abc59f18ed 0x169c6a24b018cae) (w 0x8161c1820498ef 0x2d22680c2551a01 0x211442341e183c2 0x211e2c88b7c908b))) (q (q (w 0x1da25a4c2cb079d 0x1f3423e8b7d9162 0x100a689c88308be 0xec4531858315fa) (w 0x2e0435e89291772 0x344c2aa85a50c5e 0x2d2422f84771106 0x2b744414d13879e)) (q (w 0x344c5a4845f120e 0x20041958af09693 0xec436381070316 0x167c59f8aa70ed2) (w 0x2cea578c8771412 0x344e2e484030552 0x11dc31785a715e2 0x2a9e5048aa695e3))))) (q (q (q (q (w 0xaa42b686210cc5 0x2a9c2e484030b52 0x2bc443c83b70b32 0x4a422f84770596) (w 0x23d453188fe954f 0x75423e83b1040a 0x2cfc15e80e71772 0x14344b5892f1252)) (q (w 0x2b7469286bf0d7a 0x2a9c1a080e51702 0xf3c5a4812908be 0x19ac3288d02954f) (w 0x2bc618c8add8cce 0x1c625a4c191020d 0x2a9c1764d039a96 0x186431282c685db))) (q (q (w 0x32ce28e8cb28c4b 0x852692c68111d9 0xc5c6ae8c97138e 0x155431b8cc1145a) (w 0x240c2d18d45851e 0x204c32b8a2a9a97 0x28ae0c1818b105e 0x1da43638d55820e)) (q (w 0x117c23b8491167e 0x2a9c17683cf0252 0x246c0698d4a9aaf 0x117c23b8491092e) (w 0xf1c66d83d69a97 0x35126afc3b70b32 0x2cec0e585a301de 0x352c2868d5f1206)))) (q (q (q (w 0x1b0c41789290e86 0x12446aa8c530d7a 0x4a445b890908ee 0xbb443f8917079e) (w 0x2a9c6ab88f90b92 0x325c5528ca498a7 0x12445158c3e954b 0x1a0447683cf08ee)) (q (w 0x2a9c6298129122e 0x26c466d8cb0987f 0x24ec35e892f1252 0x124461f8a2b0a1a) (w 0xf3c45b890908ee 0x245c0948c530682 0xc5a094c2ed154e 0x114c30b85ff0bd6))) (q (q (w 0x2cec2b581cb0756 0xbb62e485a30aaa 0x1af21e7cb870af5 0x6f415046178e3e) (w 0x2eb430987708e3f 0x8c40e8493b81ca 0x2b7c3358b210ca2 0x15220e8c9850656)) (q (w 0x113c2a44a2b833a 0xc0e1818370954f 0x2e1e0ce8cb30a91 0x241a5d6c59711cd) (w 0x2fec0944c3f8b2e 0x329620583aa98a7 0x2cea658c51d0a8d 0x21a257cc55515f2)))))))) (q (q (q (q (q (q (q (w 0x2b1c10a4cdb8cfe 0x16544794ac7862e 0x18843334d458b36 0x35560df8a429a97) (w 0x15fa6abc59f10b9 0x2624490845916aa 0x98413586bf0fce 0x167c0df8b39020e)) (q (w 0x15fe4638857118a 0x279c01a82830489 0x262449482a50542 0x1af4361826304ce) (w 0x6fc0838b390d7e 0x2d5647288e90b3e 0x34140df89891a59 0x2a8408388f90d7e))) (q (q (w 0x15d45aa8d5f8c6e 0x2194550885a96ab 0x18dc629857f16aa 0x34166a48d0496ab) (w 0x18dc4628821100e 0x2eee5dd8af09a93 0x358641287eb1016 0x2a844178d051025)) (q (w 0x6440c58d491ac2 0x29a2682c6370306 0x239442d8a69837e 0x2a846af88649ac3) (w 0x15fc5aa86151ac2 0x18dc62984911a0a 0x26244908c028aff 0x2cc41504b55837e)))) (q (q (q (w 0x250a598c28501b2 0x3042601c46701b2 0x2d543764c119312 0x2cba6afc1bf03fe) (w 0x2f544138c211962 0x35860bc81830a9a 0x151c40c8c211941 0x30860bc81830a9a)) (q (w 0x1f8a5f1c0bf17c5 0x21ac51b881d1776 0x21c25ddc193030a 0x2d543e74ca1859a) (w 0x35962f586069ac7 0x180438183a31625 0x1724260856b1aa2 0x1e6a589c5550b46))) (q (q (w 0x1afc35e89891252 0x359e012848e8f37 0x35a61be826f0455 0x2abc2f58d0104bd) (w 0xd6c163837d0c52 0x37c0ea8261105e 0x40c4f381ff01a6 0x167c5aa86bf0dda)) (q (w 0x12443a588f9037e 0x35a26b5c63710ca 0x2245574d6d86b2 0x2bc4138837c9adf) (w 0x16746084d71864a 0x148c04581749ae7 0x17541d185709aeb 0x35e606584889aef))))) (q (q (q (q (w 0x199c11581e90c49 0x3404699422b86fa 0xc945578cc10c52 0x37c40c835b0456) (w 0x8ae31b849101a6 0x1b0a63bcc770ccd 0x193c4e84d33999e 0x6744c58667196a)) (q (w 0xc1437f4d7b900e 0xe6c4c14d7d85ee 0xeb20e2c1c5137a 0x119c69b49838816) (w 0x2042828349092e 0xa0415d81db0566 0x24a462e8917137b 0x1afc35e8989125e))) (q (q (w 0x1bea69bc90901ca 0x9ec3034d7f8f92 0x324664888029b03 0x24e26c1c26b03fd) (w 0xe2249ccc4d0bf2 0xea41d1800b001a 0x341c6848c9b0b 0x2d4e005800716a6)) (q (w 0x310a6c3c1e915e1 0x310e1ed83d9072a 0x3aa264c6910991 0x17ac10940eb8372) (w 0x37c28a89230427 0x34146a48af11b0e 0x341662988070922 0x35261928c77180d)))) (q (q (q (w 0x3aa6c4c4bb15ad 0x3ae15980810502 0x35c252cc0e514b1 0x29c26b8caf106ba) (w 0x75c4dd4a7188ce 0xa545304d8b8696 0x189416386670cc6 0x28e04280a294c3)) (q (w 0x172447281bf0ab9 0x174469c4d8d8b7e 0x34e6333866b0ca2 0xa8a6c7c3ad090d) (w 0x262462549a5934a 0x364e69c882e9b23 0x39414081dd15c5 0x36466c8872095c7))) (q (q (w 0x33e40804d958502 0x2f345eb4cf985e6 0x3a46ccc1851b2f 0x245c282882f069a) (w 0x3940c68bc09b37 0xc944098bc18502 0x20c04d4d9d85e6 0x25e43598055088e)) (q (w 0xef42328d7d170a 0x126c24b834b03c6 0x24a45e685870d6a 0x40435e86c3125e) (w 0x2f0418282f71806 0x66c0cf88130fea 0x141448488b702f2 0x34e407281510502)))))) (q (q (q (q (q (w 0x78e14d82d28107 0x367404143058566 0x20e48189171b36 0x24a41dec945053d) (w 0x111e35f86bd1312 0x204c359c0df17a6 0x20bc28282f3064a 0x1af449489e2970b)) (q (w 0x2dda6cdc0df17a6 0x188c6cec4871792 0x301c33389771b3f 0x36846cd88129b43) (w 0x240c48b882f170a 0x111e2238100970b 0x41c35f898912c9 0x111c0718d9b831a))) (q (q (w 0xbcc48488b7031a 0x2abc11d83251026 0x164c5aa8b9c9b47 0x1eac3fa897711f2) (w 0x21fc5c2835b1b46 0x245c28289030106 0x1414359882e8107 0xc9440982f3122e)) (q (w 0x1fd4362839c8d67 0x7a415187910e36 0x2f0447c887f037e 0xa6c29684911626) (w 0x168c57c4b858bd6 0x13746214af98b92 0xf6429d839b0766 0x13762cf84491a32)))) (q (q (q (w 0x204c2848b850d65 0xbcc1928313155e 0x323c0df879a8d67 0x124458980df11f2) (w 0x27c4353479b8536 0x19d412485e50f4a 0x126c24b84250c1a 0x1b6425387d902ba)) (q (w 0x1c94393810d1312 0x3a44a482e90e42 0x204a124c281069a 0x14b44178da10f36) (w 0x109635989170a0a 0x4022f2c19b1a71 0x1372353c0e51a6e 0x1b0c36387430f02))) (q (q (w 0xd6c3d587f5073a 0x23e460186a710fe 0x14b42488b13031a 0x204c48488b70536) (w 0x20c35984250bca 0x111a041c9170a0a 0x184424a442581be 0x25dc5aa8b2c8bcb)) (q (w 0x1a9e2d0863d0f7a 0xef4359c0e312c9 0x205c17988bf1222 0x19f4557823b064a) (w 0x1eec49487c50d52 0x1aa43598b0e877b 0xef4298863d0f8a 0x244461f83bd8c7a))))) (q (q (q (q (w 0xc9440b82f3117e 0x14c633e8aaf0476 0x8ec2988a530779 0xbcc1928aaf102e) (w 0xef633e88bf1222 0x20c1de852d0d4d 0xef65998b688107 0x63457140838106)) (q (w 0x14b424884c08a63 0x5fc12440838106 0x184454a42498a0a 0x2d5435f44c188ba) (w 0x2b1c30c86dc8d4f 0xc7c4bd8b911a96 0x1c9c4948bca8d67 0x1b6631e87c50f76))) (q (q (w 0x23f236ec39b0d21 0x634082479b92ee 0x2f743e286c701ca 0x211440b831f0f36) (w 0x19f4041873710d2 0x7744d7479b877a 0x1f661a68d968f4b 0x2114409817f0a0e)) (q (w 0x5fe4178aad01be 0x141e18f8cb912f5 0x21941de817f122d 0x1aca0bfc0830f36) (w 0x41435e858703aa 0x1372359c0e5084e 0x250c3a1878108ce 0x4143fa86c30d8e)))) (q (q (q (w 0x174447c83570f56 0x242445b86050b92 0x35642c34949831a 0x248c35e85fb0762) (w 0x1fd43288d210cca 0x1acc4a4827b0a12 0x39442089030bd2 0x14140c682c910fe)) (q (w 0xef448b831f0a0e 0x2194422881302fe 0x1812041c0830f36 0x12320bfc5d10452) (w 0x1c005838d0196 0x141e2ea8d85001a 0x3202359cd9d0cc5 0xa4e14081bf0526))) (q (q (w 0x92640688f50491 0x1fec3cdc1850f49 0x312a4a4c531102e 0x2a565e98a539436) (w 0x61454a87d9102d 0x412556c0e50502 0x1fec529c18d14a6 0xa042488be1155a)) (q (w 0x9244134aad81ca 0x9264a48aad11fa 0xa4c47e879b104d 0x2adc1a68d988f37) (w 0x16fc3cd89071052 0xacc1248d49180e 0x2512124c49117c2 0x37c35e8a951252))))))) (q (q (q (q (q (q (w 0x205c419879b991e 0x2a5616688009293 0xb3440d4aad8f36 0x2ab62488be1155a) (w 0x2ab455bc2cd10ed 0x2fa440d4aad8492 0x2ab46a482cd10f2 0x2c92124c70b0492)) (q (w 0x1804050878b0b7e 0xde414e85eb0e32 0x2ab62d382f3155e 0x167c5568c770cd5) (w 0x205c2d6880c955b 0x203a298c1dd0a62 0x2ab22d6c8f314a6 0x26f45e64a53837e))) (q (q (w 0x1af44c4892f1252 0x63408089bd8d7e 0x23f447a880d0a0a 0x39429885ad14a6) (w 0x66c6b845318502 0x41a298c5310b5b 0x2fac38d4a539a66 0x1c1a571c2a3155b)) (q (w 0x7ec26e8283047a 0x1d0c3c08c4b0d1a 0x1b0c3638989054a 0x41c59c868d8d7e) (w 0x220c43d85050b3e 0x6fc0c68b310102 0x2a5455b8369059a 0x1c2c12485ad0a62)))) (q (q (q (w 0x14c606f87d88493 0x14140418185193a 0x2abc3d547d990d2 0x137406687df0bd6) (w 0x1e04538833903aa 0x24a45e685870e86 0xec435e86c30d8e 0x1ffc0c68923020a)) (q (w 0x210442f85a71a92 0x3274429886101ca 0x21a428287d91032 0x20c385824910ba) (w 0x23f4340888e8493 0x161e262889089bb 0x9243ecc2b305a1 0x29c65f488329083))) (q (q (w 0x29c43408be91039 0x366c1318b38952b 0x38c2c981bf05fe 0x98e0ca83b71246) (w 0x9fc62688870ccd 0x279a443c2c70c4a 0x221a129c5e704a6 0x34c40b8af106c2)) (q (w 0x15440df892304c6 0x65445f89110b26 0x98e12981d5076e 0x210c640839515e9) (w 0x1d0437a892103fe 0x140c27f83d90e8e 0x22fc1db82630a5e 0x164c0df86571136))))) (q (q (q (q (w 0x98e0418633152a 0x1a644c489210389 0x300c0838d7d0d7e 0x164c4018a371b36) (w 0x7640ef88851126 0x333c3b7439584a6 0x34c491849b0a72 0xe545788361110e)) (q (w 0x14141db825303aa 0x18cc54a82630d02 0x164c2a881bf0106 0x98c38584dc84c7) (w 0x924041884116ea 0x2bc46c3821284c7 0x2f844198949149a 0xbfc57142138922))) (q (q (w 0x2d5435f8104872b 0x361c1058d0901a6 0x84c1ca881715e2 0x6fc44d81950b3e) (w 0x2ce4598868c8427 0x140e2cf81bf020e 0x17ac69f84f90199 0x200c5788d870416)) (q (w 0x224c4428bbb0a06 0x137410986810a0a 0x98c2c385a70e16 0x924041884116ea) (w 0x84c66b88508427 0x190435942138492 0xf62124c6190c3a 0x2e3c6c2426393d2)))) (q (q (q (w 0x17245d28b9f0bd2 0xaec30883ce89bb 0x1a9c5c043cf8ee2 0x140e670858889f3) (w 0x39428289bd1701 0x14be29782628a73 0x161e07283b7125a 0x1a360828ad9005d)) (q (w 0xf3e49d8615079d 0x205c0c685990b0d 0x352a2c3c213108a 0x3342c485eb062e) (w 0xec4297849a8d4f 0x1af40ea89290d4e 0x226c2cf81050d1a 0x169c26e82cf11fa))) (q (q (w 0x3942c38907035e 0x211440b818d0106 0xb2c109452f8426 0x14be041852f1106) (w 0x1a042c3c2cf031d 0x20e10980830a5e 0x84e31e8b550f79 0x2592297c00d0195)) (q (w 0x1bc410946a7912a 0x20c42d88ed11ca 0x203411d86a68d67 0x23d41798325155e) (w 0x28341be46a79152 0x17443288c990a12 0x2d54353866b0cce 0x1f143de86c70d52)))))) (q (q (q (q (q (w 0xf62353c5a10c7a 0x7fc3c5855d160a 0x1d0438c8551076e 0x2d5415189030dda) (w 0x195c179837b1ad6 0x1e6a3b8c59f037e 0x6a44af88131a1a 0x194464c850906fa)) (q (w 0x1dc433586670ba2 0x1a2c47c87db0e22 0xda404186570d4e 0x14ba353c6b305a6) (w 0x1c0c2298b53000e 0xc941bd854d17aa 0x84e2ce82128a5f 0x1c463358d9f0ccd))) (q (q (w 0x258c1ec452f8a5e 0x16ac42f87c7108e 0x1dc64328cdd10ba 0x62440c87910fbd) (w 0x7a4115810502f6 0x2abc3ff87710bd6 0xb4c192837b06f2 0x41406986248457)) (q (w 0xdf43b8817903d2 0x194464c82150a12 0x8ac33586670ba2 0x1b1c4cd89ed05a6) (w 0x18f43e287bb0f86 0x1acc353886519ba 0x17b45d183d28457 0x35dc2b88c410722)))) (q (q (q (w 0x1aa44f682a3036e 0xedc31e87c50f86 0x17245c686210c9e 0x2abc1bc82f310b6) (w 0x1a9e57c8bad11ce 0x2094083835b1a75 0x1f1436382d3192a 0x1a9c5f785a10c7a)) (q (w 0x23b42e48c071016 0x15c4645848c85a7 0x2abc2848cba8d4f 0x361422683138626) (w 0x1884311864f0d4e 0xb4c33586630646 0xb5c041822b0b92 0x18242f585aa8457))) (q (q (w 0xb4e0ff82610c0a 0x21d2359c13f128d 0x223437882c911ba 0x20c47688f10cfe) (w 0xd3436c46f18456 0x23c2074c51501d2 0x1dc644686d98cfe 0x20c47686f115e6)) (q (w 0x34e440d46f18456 0x23744008c951926 0xb2418f88450b3a 0x14540bd89428f23) (w 0x181c2c788dc8f37 0x2b1c284844d0bda 0x20c3c88877165e 0x193c3288b910592))))) (q (q (q (q (w 0xc7c33585cf12f6 0x14c23c8c6f10456 0x364a298c51502f6 0x21fc298836912be) (w 0xb243c889171026 0x8ac4228083063e 0x23c29181768f23 0x205c0c58b0a9083)) (q (w 0x22a6422889b0faa 0x1634310854f103d 0x22440f485eb0c6e 0xe4450383b70762) (w 0x23c40e481f891a 0x13f428a83b10876 0x2102496c4970932 0x34c06f881d192e))) (q (q (w 0x2b6c22685ed125a 0x11ac09586630b9e 0x24b6108862308ba 0x325c49dc6251611) (w 0x1d5440e81e701ea 0x207c06080c9192a 0x24a44f682d5125a 0x1ef43dd87c31242)) (q (w 0x200c2ce8ac70c7a 0x2114454867f111e 0x1e4411586f11722 0x16ec08686fa903f) (w 0x24a4152815b0f92 0x30e435e86c30daa 0x22dc28a834501be 0x56e2cf818b1212)))) (q (q (q (w 0xdc4338833d1afd 0x6842dd87f504d6 0x152449482a50e66 0x10f435e86c30d8a) (w 0x242445b8b71020a 0x7cc26048a98b3e 0x20b433683711236 0x266c2dd85e7108e)) (q (w 0x1cd437a89211252 0x281c3a387410e7e 0x330434c8903076e 0x22a406980d901c6) (w 0xbcc0ad882f1966 0xeb4008802915d2 0x62c11d8909116e 0x167c1c8828f112e))) (q (q (w 0xa9416941f391f2 0x30e40ad86c30382 0xb4e47c859f0476 0x3bc66085ab1359) (w 0x198c30c82d3105e 0x7cc2e78453074a 0x8444228813091a 0x225c48b8b91158e)) (q (w 0x1e4440f82d5051e 0x1e6a169c22b0de2 0x1306409882f01be 0x1d402782a90055) (w 0x21040d081f301de 0x204c2608c97196a 0x11743c882d5122e 0x199c10888450256))))))))) (q (q (q (q (q (q (q (q (w 0x188c33185cf0f5e 0x207c56382d308d6 0xae11586f11722 0x167c0e0839b0abd) (w 0x37c3cd861102b6 0x325c077893a809f 0x1afc490804e80eb 0x1d4417818b020e)) (q (w 0x30406488b903ce 0x8ec48b82d50056 0x23e444b8813158e 0x2e444228791103e) (w 0x2b943a3402b8456 0xedc16a83d70c4a 0x93c2d18907009f 0x17b430285ff049a))) (q (q (w 0x12341c88d85089a 0xe4436d40758c46 0x2cec55a86c3120e 0x168403a82af020e) (w 0x81c44d8ac70316 0xc7c32785c91722 0x13a03acb8d12ee 0x168c3f188910312)) (q (w 0x17fc1268273049e 0x361422685ed0c0a 0x4ae311848d0722 0x181429182730359) (w 0x11342f68bd50a86 0x35dc55a8adb090a 0x1684563812b055e 0x211403a867f1006)))) (q (q (q (w 0x193c31085c91722 0xac5c68977063e 0x240a03ac6f10456 0x93c2c785a3009e) (w 0x17b430285ff049a 0x12341c88d85089a 0x163c36d404f8c46 0x15b436189030722)) (q (w 0xabc0838b3b156a 0x204c563818b009e 0x193c18f8075112e 0x17245c689770c42) (w 0x21143788b910056 0x2abc56e402b8456 0x1d60c48104809f 0x2d4a095c5f30a91))) (q (q (w 0x56e38189470b9e 0x363a0f9c4530a85 0x19b44ad42079792 0x8ae2c883b71236) (w 0x774126c0e5079d 0x7741db824c849f 0xabe30e848c849b 0x21d2169c0b10195)) (q (w 0xb3c42d82cd09f2 0xf3e041802b11ca 0x13065e686bd1871 0xae406686151989) (w 0x24bc49485a70bd6 0x7540ee86bd11ce 0x202c0c5868d020a 0x1f644228b91158e))))) (q (q (q (q (w 0xac478834101ca 0x13e61e78083111a 0x266c64186150455 0x1e3c3c386a91252) (w 0x198c3338d8d05e6 0x2eba2afc5510106 0x7fc1ec884704c2 0x2d5437687410f26)) (q (w 0x179e1db81bf0cc2 0x266c11586151895 0x1e3c3c386a91252 0x157c2f3866b1b1a) (w 0x15fa2afc0830aa2 0x216c2af88e70b4e 0x13e443a88f10c76 0xac47283cf111a))) (q (q (w 0x13e443a82cb0106 0x2e021e7c0830056 0xa040df84f994ce 0x62c0df83948abf) (w 0x1c2c3108c1a8aff 0x16a42e48b8d12ee 0xf3e01583cf0bcf 0xa040ee8d950575)) (q (w 0xf3e2cf83ce8cc3 0x20c1e785e711c9 0x1b7450343cf8056 0x1f6c1db83c71492) (w 0x224437687410eda 0x195c56b8b550d16 0xf3c25d863b0106 0x21440df88850056)))) (q (q (q (w 0xac1e784bb0a5e 0x2ddc31184868107 0xaac064866b0cce 0xac2c38082878f) (w 0x1e3c311897c8107 0x16fc2e78c81040e 0x1e2c4214587837e 0xa8c24387190722)) (q (w 0x19ac33182f30c46 0x161e25d81bf0b0e 0x9ac0ce8c2f0fdd 0x203c61c81ff1052) (w 0x2d542bf86bf0dda 0x12ec56b8587037e 0x281c22e8bb08b0f 0x24a44cd87430456))) (q (q (w 0x21a408386bd0d86 0x161c610885f0f8e 0xf3c04184bb15ae 0x113451d422b8056) (w 0x7421b80a48b0f 0x2ddc5648543035a 0x11345ea85870bf6 0x2e440ad8947091e)) (q (w 0x8ac422815b878e 0x924322808306d2 0x20e01583cf0976 0x121c27e845d1235) (w 0xf5c21e83910a86 0x1b0c494874307b2 0x223c6b081070d7a 0x191468d83b70a5e)))))) (q (q (q (q (q (w 0x56a115c4bb0492 0x19141158845059e 0xf3c04184bb0492 0x186455040838056) (w 0x30520adc5a9171a 0xe32115cd850a0e 0x218c3118d230016 0x3614115848717c6)) (q (w 0xf3c0ad80828457 0x2e3412440838056 0x20c2c78aa10c32 0x6b2015c02b079e) (w 0x2cf2041c437014a 0x23221e3cc530056 0x314c463859f049a 0x12f456b43cf8056))) (q (q (w 0x141c1e78ca08a0f 0x23141e388cf0922 0x93a1e7cc530056 0x314c01588c70b3e) (w 0xf3c4da424f876e 0xf3e0158c53118a 0x34e2283c2c910ad 0x68c6948857063e)) (q (w 0x1f1435480e91042 0x234c2cd83cf0c7a 0xac62988c7119e 0x19b606f810281d3) (w 0x233c31e87c50d8e 0xdf2345cc530056 0x20840d1835b1a5a 0x6fc0ff82610d16)))) (q (q (q (w 0x18f43e286a90dea 0x141c629802b119e 0x231c2cd80e910e2 0xac62988cf079e) (w 0x222433f88d281d3 0x314c46780e90a0f 0x174430240e98056 0xb3c2af88568d17)) (q (w 0x314c463802b18a6 0xa6c168468d8056 0x130236ec2b30db7 0x2b0a260c3410a2a) (w 0x33449789290762 0xbc08281d50d7a 0xcac6bd46f181ca 0x2e44563470b900e))) (q (q (w 0x20823c5c5eb0e6b 0x1bc4260818b0e16 0x93c46485a70f16 0x22241a086dd10ae) (w 0x314c07488d30d1a 0x3284127c3cf0056 0x1a36629802b01d2 0x98a36ec51518f1)) (q (w 0x357a24ec923093a 0x221c069849d06de 0x1b744108c97033a 0xedc2a8825303aa) (w 0x234c0df86330b3e 0x15fc4038af10416 0x93c438868d1112 0x314c01588c7079e))))) (q (q (q (q (w 0x169c682436f81d2 0x14b4469836f1192 0x1a34444857f0c76 0x3a41e7824f10e2) (w 0xdbe629802b118e 0x21c41b782cb10ad 0x3a4629802b049e 0x93e2cc824c81d3)) (q (w 0x233c1b7c5e701d1 0x314c01588c5078e 0x8261768208878f 0xf64176c43d0a99) (w 0x1f0c41089ed0346 0x16841e38bff192a 0xedc25f802b18a6 0x301c40382091192))) (q (q (w 0xf1c07484910b92 0x141c629802b119e 0xdbc629802b119e 0x3a60c6880e8057) (w 0x5e0538233002d 0x1884191831f14d9 0x8262e48b8d12ee 0x12521e3c2730429)) (q (w 0x331a1c1c383070a 0x6fc151438591ee 0x12761198214879f 0x124e1d884930a05) (w 0x1a9a281c3b707ad 0xe4455a468d99d6 0x3d607a82c68d4f 0x5236ec3550f7d)))) (q (q (q (w 0x7b407a40158382 0x846108873481eb 0x264a385c415014d 0x167c1cb89c50c2a) (w 0x264458e4791837e 0x1efe06981028f37 0x1f1e23484b50951 0x19d43f884fd1999)) (q (w 0x1f4c0ff836b04d6 0x20443c787870dea 0x23d40df857f15f6 0x2184449858f0b52) (w 0x12e416582cd0c8a 0xdae31c85b10b6a 0x1a042dac2cd1125 0x1eaa1b5c36b11d2))) (q (q (w 0x14841ad81751ade 0x5ec0c4882b0fe2 0x34c2e48c071022 0x35cc081817911ea) (w 0x1f143de86c7020e 0x16bc164886117fe 0x1f6e1bd866a8fb3 0x243444987d911d1)) (q (w 0x242433b867f0cfa 0x3e46ba436b86d6 0x1fc61cb89c28fb3 0x151a408c5e91561) (w 0x564080481f8352 0xdac488415382a6 0x11ea0acc87b11b6 0x75c38a436b9352))))))) (q (q (q (q (q (q (w 0x107c20e85e48e2b 0x20ae2ed88c48bcb 0x16142c1804903dd 0x186430f8a92905b) (w 0xa7c38b865e8c3f 0x335238bc30909e6 0x21061cb89fd0b3e 0x263a423c98d1449)) (q (w 0x492431c1bd0732 0x57c05a82e30272 0x22a638188ce910f 0x16442a885bf1439) (w 0x23e43318903072e 0x12ac5c686350762 0x237c4cf815f07aa 0x10f432788a918a6))) (q (q (w 0x2d22454c5470a86 0xe5c2c88b1d1506 0x222c3f488d911ae 0x2b5c5c685f91846) (w 0x23de32786630b7e 0x17e461187031185 0x23de327866311ee 0x18cc13180e510e1)) (q (w 0x23243228591076e 0x1c0c56b85f912aa 0x23dc094843d0cae 0x5e432788a90cc6) (w 0x151c0d081a30a86 0x235c2cd8b0a8253 0x31ec12f82149153 0xfc41ea84ab0c6a)))) (q (q (q (w 0x2e342fe85f31152 0x4840af816302c2 0x151c0bc81290056 0x198c33382350a86) (w 0x2e34454415f8c9e 0xac327815f133e 0x4a62a381790252 0x49425580090799)) (q (w 0x57e33382e3110e 0x199a0b0c67f11c5 0x193c2a3899f0272 0x4e462988a88273) (w 0x4a42a38179035a 0x150c22c864f171a 0x17cc162858482c7 0x3f46a5866b0bf2))) (q (q (w 0xf545f680b5110e 0x11bc4cf815f0c6a 0x150c0afc64f07e2 0x17f62a381a90252) (w 0x235c2cd83971155 0x193c5c681630bfa 0x150c21e854702f2 0x57c2a3416398a6)) (q (w 0x4a609c81290a86 0x199c22c837b11ed 0x151c09488df0c9e 0x4e60b18c530a86) (w 0x1c0c0afc02b1185 0x222a094c1290272 0xc9428341398056 0x20ea0b1c64f0cce))))) (q (q (q (q (w 0x58409c4507971a 0x58c01584b5181a 0x2dda0b1c1290c9e 0x14059848d171a) (w 0x199c1718663024a 0x166c5c688d6824b 0x2243df81748bfb 0x1f140c486c70fd2)) (q (w 0xd742fe863d1616 0x85419781250346 0x198c26c82e3046a 0x230c404846b0cce) (w 0x49601581630c9e 0x25ec09c802b02c1 0x2c2a092c64f024a 0x11643f341398a0e))) (q (q (w 0x4e40bc81890a92 0x58c09284b5100e 0x2172092c1290c9e 0xb5a09cc9cd176e) (w 0xd841638255106a 0xb8e0c48b0a82c7 0x141e0c881830fb9 0x141c40e81810fc5)) (q (w 0x20d60bd8b0a8fbb 0x28fa41dc8190ffe 0x2cac10a48878c9e 0xc8c58148a99932) (w 0x12cc1e688a91157 0x2405a8123016e 0x68c0d480b7910e 0x11bc31c899f07e2)))) (q (q (q (w 0xfc405b41238a36 0x146c4cf846f0c72 0x22413a8536816f 0x24dc49c88048a6f) (w 0x10c1e685370d3e 0xd6c07c81750966 0x11bc31c83f10242 0x174464c837c8a6f)) (q (w 0xc94603811d0a12 0x15244cf8537016e 0x168458540b78a36 0x2de09180b68a6f) (w 0x48e42b8c5310b1 0xdee327837b0ccd 0x5ec411851d15c1 0x237c2fe84771616))) (q (q (w 0x20d441148878c9e 0x17f444381250a3a 0x2dc32782cd11be 0xac1bd80b71012) (w 0xdee3278c0c816f 0x31a46bc40b7816e 0x14ba2fec469096a 0x84c46f4887896a)) (q (w 0xb34443885911ae 0x23de28f8ca2910f 0x7fa109c213118d 0x8f60df89e7047a) (w 0x221c42b8213119d 0x84e01582c9059a 0x2322443c1791615 0x25940698b071152)))))) (q (q (q (q (q (w 0x1edc11d86130206 0x201c1798323155e 0x3134603866b0ca2 0x23dc4e885d50cc6) (w 0x1b1c354899b110e 0x168431e87c50f76 0x18e442b889d016e 0x1edc16688ce8f6f)) (q (w 0xb2415981591186 0x8aa3dbc2130056 0x12d46348b630a3e 0x304a44ec8df08d2) (w 0x8ac28f87c7188e 0x18e423484b518d2 0x2c2c0bc8ca28457 0x29ea496c5a11153))) (q (q (w 0x20243f483251ada 0x221c585817b0302 0x148c41182cd113a 0x82249bc0b70456) (w 0x24dc49649398b1e 0x2dc166889d1272 0x1884311868c913b 0x2d6c2ea86630cd6)) (q (w 0x1edc115889d1b0a 0xac05b82c90426 0x8ae1cb8b1c8427 0x3122346c4310c09) (w 0x163c2ce88d704f6 0x15b41178a6c8f6f 0xde45018274913b 0xb3429b88de84eb)))) (q (q (q (w 0x27921bcc21318a6 0x242e3e286a91216 0xdf417986a71169 0x242c0db8a4f04ea) (w 0x1fa40bc863d0f7a 0x1eda353cc530312 0xb3446f86a708b2 0x5ec3f4882306b6)) (q (w 0x216460388090312 0xde41098c530592 0x1a9e2e488d686f3 0x35cc35347b78b3a) (w 0x16fc16488590f7a 0x18f41098c5306f2 0xde41098c530f6e 0xde416688de86f3))) (q (q (w 0x13a1bcc21318a6 0x262435b46a786b2 0x24d235bcb5511f2 0x1adc30a847d0722) (w 0x2d5447c896b1312 0x84c16682c910ca 0x10b434f86248d6f 0xc942a481750cce)) (q (w 0x34c41788130a42 0x40c0bc81810312 0x1a9c35b86bf020e 0x10b61bc82cd0fea) (w 0xf0443180d50e79 0x1544081841b0066 0xf6c1eb86130c22 0xe5c3c886bf0e82))))) (q (q (q (q (w 0x1812353cc5316aa 0x2abc1b9862504ae 0x175433582750cc6 0x20bc3d786a711f2) (w 0x1534290851f094a 0x6ac45b82130a92 0xb2443280b7195a 0x95e1bc82cd085a)) (q (w 0x23e213ac35b0fb1 0x95c2c782090b3e 0x9d44134257859a 0x5e40c4817b0fda) (w 0x2f3a13ac80d1616 0x20ec41c85210346 0x1ef43e18b5513da 0x95c10985a10592))) (q (q (w 0x95c2d0863d06f2 0x10b6290854886e7 0x5ec3f6882708aa 0x2cbc58581790312) (w 0x168405b8373101a 0x2702252c37904ae 0x2484335847d0b7e 0x1ef4179862592d6)) (q (w 0x1292353c63d1092 0x16841bc837304ea 0x262c597427584ae 0xc940d480b711ee) (w 0x4e21b9c37904ea 0x2c5c4b5892116aa 0x95c2d0821306e6 0x9d460385bf0592)))) (q (q (q (w 0x52407c8b888273 0x1c64c80cf0266 0xde423b80b7001a 0x17540d482130592) (w 0x199c3288c070bae 0x7c0394275864a 0x3e45c4814b0292 0x152422784270966)) (q (w 0x188c32882750a3e 0x6a433385d50bae 0x18e405b8325180e 0x1aa4489427586f2) (w 0x18f442487c50722 0xbcc1918d530b1e 0xb2412b85c90cd6 0x2aba109c2130272))) (q (q (w 0x5c4099895102c6 0x14840d1835b01f2 0x9d410985a11076 0xde41668639016e) (w 0x2de09c82c904ae 0x235a099c90f0c79 0x274209cc8df0b3a 0xf320b1cb5b18a6)) (q (w 0x2e0a109c4270016 0xe24607425788a6 0x3c4e8800b001a 0x146c094400f88aa) (w 0x12bc29080fc8253 0x9d630c893c81fb 0xac5b543738cc6 0x3ec079838886f3)))))))) (q (q (q (q (q (q (q (w 0x70e0e1855c894b 0x18bc2aa85a50b05 0x175e6c284868b3b 0x2eca267c307099d) (w 0xe3425446b7818e 0x19fc3bb473d8716 0x21cc62988708f6f 0x20ee28e81248fb3)) (q (w 0x15ba47bc6811111 0x1bbc0ff490b8b4a 0x19ec46846ef84d6 0x24b62ef8baa9227) (w 0x244a49bc2cd1111 0x234c16688890056 0x1194286891a9227 0x27346ab83da9277))) (q (q (w 0x184459f493d90ae 0x26bc40c49498f22 0x258e015885892a3 0x2cea23fc5a908fd) (w 0xed41e9497d8b92 0x17542b843d3883e 0x2636231847a883f 0x22e24c8c4270799)) (q (w 0x1c744a449938cfa 0x68c543471d837e 0x184c29081b2933f 0x345452e41b381a6) (w 0x18444cb855a9353 0xd6c163499785e6 0x2a924d6c63901f2 0x12e425449b581f2)))) (q (q (q (w 0x12dc24549bd8c62 0x279628d8bec9387 0x19ba4f4c02b1229 0x189c050466f88b2) (w 0x211e184884693fb 0x2462501c4e71231 0x28ee0158a1d8d0e 0x23c41678a3f9136)) (q (w 0x292625b88e30976 0x2042527c02b1231 0x2e643224a678786 0xb423481c90916) (w 0x2e92245c8e312ea 0x9344834a839a8e 0x936322858f15ae 0xab424582cb1106))) (q (q (w 0x89c11881f69527 0x93c0d74a958416 0xab42458a931563 0x21a452482cb1106) (w 0x238a245c91711a6 0x9362448469049a 0xb2c156863f1106 0xab45af8aa08c7f)) (q (w 0x25d231fca490c7e 0x18fc47849759562 0x234c48b88690916 0x25d425d824c8917) (w 0x7744b681fa849b 0x940e985a5120e 0x25d4550824d0b1e 0x93614d81b70502))))) (q (q (q (q (w 0x18cc31fc5a91541 0x25b614d802503a6 0x25d6014856703a5 0x123a1cac18b0729) (w 0x18cc4b68aa112ea 0x12ec14d824d1106 0x13e614084f8849b 0x2b8a4b6c0291acd)) (q (w 0x2a52524c1950602 0x74c0e685a91356 0x25b648b829b12da 0x292440b8a7b1231) (w 0x220c166889b072a 0x8c45cf8907049e 0x12140e981cd0416 0x23c414d81b7004a))) (q (q (w 0x29ee25b88e3049a 0x238c1268a3f11e1 0xc245274a93896e 0x41c35f89890546) (w 0x93c3b34a4f831a 0x12342358a83120e 0x18223b3c4b711c6 0x6bc1d8881108b6)) (q (w 0x20cc5388a4d120e 0x8bc0a781a50336 0x25d42b48227045a 0x238c478876715a6) (w 0x16a44ea445b896e 0x116e22d83a3186a 0x53c24684d51681 0x8b40028029029a)))) (q (q (q (w 0x2af40e781d3041a 0x6dc527881708b6 0x238c12688f10536 0x25b45498a7b096e) (w 0x14941ea41cf922e 0x93623489c2841b 0x3c607880f70eed 0x73e46981cf0915)) (q (w 0x11a428f851b0bad 0x226c4bb885488b7 0x1a0c4bb89188917 0x242268c4e89ab) (w 0x150c0d480cb05a6 0x23c425a845b0a8e 0x1d14012848b09aa 0x73c46982ad004a))) (q (q (w 0x122e21a84a888b7 0x135622d898111a5 0x246431d82090779 0x12d447881cf0d06) (w 0x2c8a104c8d309aa 0x116c46982090ace 0x116022889e8413 0x116e31a83c314c9)) (q (w 0x1f5426ac0d30265 0x124401681d28acf 0x9459145698412 0x15a646985690052) (w 0x241c31c883d1105 0x20ca3b3c97f095a 0x205c3b38521106a 0x23f423481b7018e)))))) (q (q (q (q (q (w 0x74c1c884b50faa 0x15a44788c0f0052 0x234c10481cf0ace 0x15a447884b50912) (w 0x27120e9c8d308d2 0x215444d42098aa2 0x15a62aa87b28acf 0x13523b3c3090545)) (q (w 0xb1a26ac1cf0b42 0xa740ea827f055e 0x1f1437a86a903f6 0x2b4c01285a117fe) (w 0xbcc1168c99039a 0x1d9a0fdc869036e 0xac48c81b717be 0x40c06f8ac0853b))) (q (q (w 0x1f1411386c706fa 0x53c0128bff039a 0x22b414e88170352 0x23c40fd88690566) (w 0x238c01589190d06 0x73c46984d50592 0x23345ff41fb83a6 0x7ec44188e3044f)) (q (w 0x7fa0fdc1cf03a6 0x7ec2b3429d8b42 0x73c0e988e30056 0x51c198814e839f) (w 0x7ee1fe83a083a7 0x292104c1bf0411 0x8a40048093009a 0xcbc2fe8c55035a)))) (q (q (q (w 0x19ac2a68651027e 0x31a45bb84890cc6 0x81c209840b07ce 0x18e42568521181e) (w 0x8a6234852f05a2 0x248445a899708f9 0x146c1ea42af92d6 0xe862aa890a8663)) (q (w 0x26721eac5251b09 0x164c2a8884303ba 0x183c30a8762895b 0x211c306871689ab) (w 0xccc2ce45fd89aa 0x126a0d7c555035e 0x3944948749151e 0x1a0e1d1848e8667))) (q (q (w 0x24a466c67b10d1 0x19ec428409384ba 0x25b601588669217 0x1bac255892f1261) (w 0x16a44ed49318762 0x25fe22b8a2092eb 0x1a524c0cb1b0be1 0x254c4e685910f36)) (q (w 0x1e6e43385bf0b92 0x2c024a9cc550be1 0x13a45e886950722 0x1a560c6886719ee) (w 0x182464e842b12a5 0xa9413084eb0c02 0x41c0db86c31672 0x273420185a90ae6))))) (q (q (q (q (w 0x1e6c67b8bd10722 0x219c34a85750b32 0x1ffc2748477031a 0x32e00180ca8857) (w 0x158441b83cd0912 0x11a425b8631095e 0x2f2416984888d2b 0x12dc2348ad70d2a)) (q (w 0x25b442c842b10ae 0x1a562f58af08857 0x169c34a8d4b0141 0x335c215812f070a) (w 0x2ddc60340a190ce 0x12dc23484871792 0x1e6e19284028d2b 0x301a4a9c8670856))) (q (q (w 0x11a424389db0aca 0x21644338953096e 0xb422b2c42b12da 0x1594511495381f2) (w 0x36043ef456590d2 0x273449e8d19087a 0x2bac115499790ae 0x1a9449084db09ca)) (q (w 0x108c2ef89970e82 0x7742cc885301a2 0x215c4e6883d0376 0x10fc57640d190ba) (w 0x7f455f822b127a 0x1bd44b5892113da 0x3443cc87930f2e 0x214c64e864303ba)))) (q (q (q (w 0x2734050885f0b32 0x159442e84b710ae 0x346428896d10b2 0x25ac4908221167d) (w 0x1bf43d081070d7e 0x21a434080d08443 0x120427288a281a3 0x25342bd4423967e)) (q (w 0x108a352c5510b32 0x704430874112d6 0x1a941da83bb107a 0x2fcc40c442383ba) (w 0x17442ad83570f1e 0x122c5c147a18b7e 0x199433486050c46 0x69413d837d0f42))) (q (q (w 0x24f468c843d0fbe 0x273435283b10846 0x6d464e885703ba 0x335c42883850d2a) (w 0x159442e855101a2 0x4bc050885f0b32 0x25b442c86310856 0x2e0a050c86910ce)) (q (w 0x3460948a891516 0xacc16881a312a1 0x113412b41a582f2 0x1f7c13581fc84af) (w 0x1ffc36181a7054a 0x11840698a45020a 0xfec2e7822106e6 0x273443088531706))))))) (q (q (w 0x3440bc81290ab2 0x88643384770246 0x95c110851f0a85 0x69464e88510252) (w 0x48c43484b901a2 0x28442d886708ee 0x20644a989988443 0xed40d28c9d0442)) (w 0x164443486a50762 0x12e42ac80d1139a 0x28442d84770246 0x1a590ce)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,68010121102127861117100116),(9,1531270608053379077),(10,1950114168552128517),(11,515044718533180521813973803150),(19,8560320698774942154901),(21,2072663),(22,125356473065558),(23,279253416017133590),(26,103374078517964625997496327),(27,15237325877750203006983),(34,74357498236005667501949079),(37,59847953106111429574983815),(39,16980123822),(40,116560313417877),(45,2150158270771006118234128973406212),(47,98964167467060),(58,153933574225937),(64,1491011),(65,37056449636267300702109819199862964360),(73,1076473571243581574),(78,139103590424733),(80,1121495271584047156),(81,62870046294216368882516103),(84,549707643026093256057979797638),(87,15237379927543069720595),(91,139103321989303),(92,117661972979867),(93,968373436358566035),(101,810733704834072711),(102,1071984270166769830),(104,76472860098354193691312180),(115,1396163717401862163),(116,1035913683048079393),(117,51509734987502575441508606129532452868),(118,1387177408666705956),(119,9150409306713055330424),(120,968361341193584766),(122,74357461157846294518292615),(126,40878324964733532166222064296324644998),(132,8301904127413720400020),(133,389300641935207681905832873525591345864708),(136,10404382508832086253586),(137,10404391531424638009371),(141,1062977070777794597),(145,1139528367697461300),(146,9335065933273679994964),(147,1130525566757953671),(148,1139534415481471191),(149,1076490618170753184),(150,65893393982529255817584773),(153,8121024534),(156,1117018066275606614),(169,153938003746847),(172,7181353014),(173,1139547610292166869),(175,139102583947348),(176,117655865049153),(177,9335034403677772824780),(178,8227964015537009361036),(179,186923352809557),(191,1139541561568633005),(195,9187514498681872752846),(199,1139547607808778304),(210,616548545801258491785255485478),(215,75264413966151874383954022),(216,5111776354931606614421562975297691),(217,59487516888390889538912365582802534423),(218,139101979811997),(225,107598382910851810972770309),(226,13135468946347813937157),(227,14905446623357811671084),(231,11073994836),(232,9335079445719279706260),(233,623979814880775734392358338700),(240,108210298305266000844955695),(241,16644489269),(242,89471357805428340108328966),(249,123709958062285),(250,4685864854622742921247),(251,1062977070844739758),(252,1878056575655444533),(253,11953940565911451246596),(256,869283249305419806),(257,463926291654434864),(258,32039855025580842439712786),(259,1026939476592181452),(260,3837386693623106936882),(262,9076784491345179041942),(263,1531292599561445461),(264,16980074677),(265,1035947775090065607),(266,12483674284),(270,4575283464424686755886),(274,126034501461787381667758092),(275,8120885303),(276,626466576952128181862521012374),(277,13134568226422474448981),(286,1333122671084740655),(290,262474118076966323544475885574),(291,30239925518358),(292,1139547611500150997),(293,126941269622481847775969294),(294,1121514519011033236),(295,6912925751),(297,463926292795269158),(299,1013429776953016372),(305,468418346409525270),(314,1130522268155822230),(325,188022327394323),(326,138551351042169),(329,486445391383289909),(331,959367336615452819),(332,100067639189659),(334,162735841476644),(338,3481897),(343,126039851215756280784781365),(346,1121514519011147972),(351,9076811516241478590614),(361,810733704968315012),(365,68916630976868551216070813),(366,126035017979635242799349786),(367,864796144500588702),(369,66527433039889),(372,232751467765222564116929134614),(374,123709554950225),(375,9076770979996205637767),(382,14905446628856040955950),(385,96716463925149484414402589),(386,16643448885),(390,136903627808964),(391,106115557138606),(393,9335115465172194959549),(395,139100905971886),(396,139100905914525),(397,1135012671898681500),(408,9076811514592278274198),(409,1022612829947960112727198457911),(410,1135011022027219100),(411,8560320698774472663204),(413,119860593524862),(419,144295676237479092629783422816950273032236),(424,74357498236005667501957255),(425,9150553421901131186296),(427,106115691282591),(433,549703412597448901392638066830),(434,118761551470739),(437,12545173129390964834357),(439,16980582487),(444,1116962534630105175),(445,139102919336093),(447,80273342496835),(449,188022797295683),(450,1139514613868953628),(451,30831298194880434066735108),(452,108311694327940),(453,109411205955716),(454,116008275722372),(455,124804368744580),(458,35737684967453),(462,18791276561),(464,1121523316177797284),(469,116561924366468),(470,125358017388676),(471,125358554259588),(478,16644571233),(480,12027736550504854511622),(482,74357129229057803783684231),(483,102266461061265),(485,1121518367436087431),(486,126457663250566),(487,169331569164341),(489,108210962388052657274740804),(490,69219231389185426411004063),(494,7059110475257423684873332975697936),(496,14942295089804420415504),(497,227056332455986),(498,15053020595190753755202),(500,112709740839044),(502,3547158),(503,113809252466820),(505,1333132017067810864),(506,120406322233476),(507,116561924366485),(508,1121518367436087446),(513,1139547610292060348),(514,1639370194458026028),(515,37480722217145821701881900),(516,15385147562957692182545),(527,9335083949870273822884),(530,3468379732013882802207),(534,1013428127618302111),(547,3468379732013882802198),(557,8523409190731657134287),(569,1396185707164516383),(570,981902380739747986),(575,9187509997279993299076),(585,51512574883901990418802218112551149618),(590,103916332499085),(592,8560320698775009263749),(594,968382234062151812),(595,3514711),(597,999917878962077846),(598,3800484181234002878517),(600,153935990202390),(608,572004985794387999),(610,126450683093057),(612,6003850765039109418190511309635588),(613,468400752075997206),(614,8302007728897048961169),(615,1387177408264028205),(618,4612172453919945285661),(622,9335174024613211054177),(629,1333122671218974756),(636,47832447229988),(640,2576128492272046993798198600974340),(641,1477237859295092804),(643,86871082803233),(644,12953534641),(647,188022595969055),(652,2555846082366163931527589801771038),(660,1108009767241474203),(663,76472970819351584565633204),(664,572004985123102749),(666,7674633752568625479820),(667,991264),(668,4685950429614880251957),(674,1783483730447704081),(681,169329153187885),(683,15436906723),(687,55531176124469),(688,9076770979996205965462),(691,138551351033977),(692,8560329707622524969126),(702,972895731307806868),(703,55529699713053),(707,123709555335327),(709,15385052987366054699085),(718,1121527164602982598),(726,139101174227101),(730,136901479456832),(731,32947139744644019507281964),(732,487301963811353673864000347708434151735300),(733,1333122671084838957),(734,262472305868950137102397882384),(736,13134644787616005505101),(738,1135043454063018049),(739,1648386740299874350),(747,8449590689239293116622),(749,1135023662853529684),(750,1135037413527748780),(754,886468435123296013549608493126),(755,16980582629),(760,131407076245678),(763,8818485025670910410912),(766,563009332753899549),(773,37782916805584029322084412),(779,1265541735216627734),(783,9113547359708362563741),(786,126039851594060299825225796),(799,1121531562515243221),(810,138555311210682),(812,138003005079700),(816,463926290647785494),(822,18791194655),(823,123709555220625),(825,1139538264443338925),(833,1031443076219510932),(837,1139541561568526509),(838,1062963875161890992),(839,1134975282328625239),(840,1769950938648330244),(841,1787965337157812228),(842,76473745596112929493098653),(843,1914067227443822597),(844,1823994134176776196),(845,1842008532686258180),(846,7748447747163028619411),(847,113260906021007),(848,1751958533056086060),(849,136903627808916),(850,463926291654541350),(851,76469022671121025300201525),(852,3547445),(853,126451958202433),(854,130857454641328),(855,1333125420065071140),(856,3219725),(857,76473265926722716393808029),(858,3481873),(859,1013428127954018461),(860,13134550210374361849861),(861,292764214899245087),(864,3449113),(866,3514649),(867,3547417),(869,3318043),(870,3416349),(871,4683326650489069047411050351887272877389692945),(872,3514653),(873,136905708314840),(874,3383583),(875,1040457422433992870),(876,123153423269953),(877,12886392885),(878,9224241334949502181530),(882,51510160965148391581760664216128339974),(883,1135006070667681844),(887,31434469665966105446055953),(888,71939646596699983966560288),(890,3547433),(891,14499618272979467206722),(892,2515281263158786803703400460992540),(893,1783483730447679532),(894,14942340130748496445506),(895,1819512527466643500),(896,1842030525603495980),(897,139102919524565),(898,9187491976835109216406),(899,32038895664264827462058000),(900,959376134184804486),(901,71636529581036133147615374),(903,1945622115810689074),(904,1139536064547561660),(906,262463237744594294381683556356),(907,37783433354946639397535773),(910,55531041906741),(911,169328347856901),(915,3547447),(916,3252549),(917,9297978721614351212598),(918,557140121105045931358617329814),(919,9150553435095270719608),(922,16980025518),(923,106111328239668),(924,3318109),(926,74357129233564148096352388),(929,3481929),(930,103915929772164),(932,1860038328989442086),(933,139103724937396),(934,14610298737421724516418),(935,80273342496875),(936,1026900988382969956),(937,954843394345042004),(938,864771401797632064),(939,1603338098971418677),(941,1134987379439861884),(944,66195625320336024197562508),(945,37783433354946641343717405),(947,1387177408263913501),(949,139101979713693),(952,123158188204128),(954,9334903781686459678748),(955,80273342496894),(957,38084705520614419095715870),(958,963850593599782998),(959,819735405523927094),(961,1035908187637710950),(962,1008886589873487968),(964,67102393593621030745907350),(965,139104261824693),(968,55531914567733),(970,3481959),(973,9335174023512558411933),(974,810728206269186100),(977,7121289985950399856799),(978,572013781216133151),(980,762603103169254499858438782982),(981,869299194304913553),(982,38085258972469627871150124),(983,1117012568181407864),(984,119688268305299409180672066),(985,8560329705973257527462),(986,76473265998790206305050800),(987,657599221734514753),(988,9224493560170953719986),(991,2293911),(992,66527433195558),(995,9076811516241478590662),(996,119998505593084561080893444),(997,3416445),(998,125352781979717),(999,3407904),(1001,3383679),(1002,125352782274665),(1004,1139528367697477686),(1005,139104060186785),(1006,105563720646689),(1010,1026920778719633462),(1016,1603340298196131925),(1017,1842020080779714564),(1022,1139538264174731440),(1026,7932955736241568268438),(1032,9076843046387611984070),(1039,1013431976446140573),(1045,1135030265627795540),(1046,74357719601440902302056622),(1050,66527433056285),(1051,9187514495383337353363),(1052,180326685646928),(1053,9335065931620386021460),(1054,463926291520217124),(1055,7564052382712339865754),(1056,107606942294677604379828306),(1057,1603338098971279413),(1058,139102516584605),(1059,4612068869479248314397),(1060,4464580486932766097461),(1061,762603103169254499858438725638),(1062,56631627276341),(1066,16912425025),(1073,382851051860410373),(1078,1008928925903593630),(1079,123709958062287),(1086,1071986468787191953),(1091,10805518440),(1098,18791194631),(1102,8707908163813707776141),(1103,74357498236005667501949062),(1105,32039670540121858879045636),(1107,136347831435361),(1108,1013431975841570920),(1109,16980123821),(1110,12080947341),(1111,50583239688224),(1112,29058850871),(1113,53332018757661),(1114,1878047778421571637),(1116,1116972980930379896),(1118,262474420603587145679784525828),(1120,1787965339640979460),(1126,98964435640372),(1134,66527433515063),(1141,89471284018450945624293380),(1147,954868682642432084),(1152,85770027671580),(1157,864790093025484852),(1159,3088406),(1161,1121512867729432660),(1165,1540287703718486098),(1166,12618036870511105556559),(1167,1540282755446382614),(1168,3416421),(1169,423386198426517526),(1170,571992890495254559),(1171,169328817659957),(1172,3383639),(1173,1044961022799356068),(1174,591766774650192435390859231254),(1175,3383607),(1176,735403486688466248008510922790),(1177,571987392802848799),(1178,1387247788820561973),(1179,1121512867729408064),(1180,139103590424681),(1181,1540300898462031959),(1183,65892360838755939798630540),(1184,572004987136368669),(1185,423386199231823894),(1186,1540282755446104086),(1187,1139540462594072724),(1188,186923755413557),(1189,186923151450197),(1191,2433056),(1194,1067469668241670228),(1195,16980566252),(1196,9297884160865784561694),(1197,13208364209916567396422),(1198,423388948346871830),(1199,9150310206077084893214),(1200,274854729019115366590001463342),(1201,139102583685172),(1202,762603103169254499858438660102),(1203,16980475965),(1204,13135613061535890055204),(1205,3416405),(1207,1130533264413204676),(1208,19647332235247981189922833),(1209,169328482099236),(1210,136904567349461),(1211,16980418748),(1212,262470492037476332793191841836),(1213,139104999710901),(1214,139103724937380),(1215,7563953288127307718796),(1216,591804858507077240831853338764),(1217,125358352932996),(1218,139104999612573),(1219,1139531116677685405),(1220,3416373),(1221,16980222140),(1222,186923151433747),(1223,3136315825087020679204),(1224,126457864577158),(1225,9150242659781672165473),(1226,3514709),(1229,3383655),(1231,8302007728900270465183),(1232,129757876101316),(1233,11437553318590417354790),(1234,163281503690788),(1235,9076816018191838306482),(1236,1013427577258508422),(1237,136904768807128),(1238,7932969247040450379935),(1239,571987391796215839),(1240,170428463505427),(1241,68010047279112320812572822),(1242,549710363957796166458557046929),(1243,187473712513092),(1244,9224371956382669463709),(1245,1396149973036736550),(1246,9187491980683735875782),(1247,609136020532996765652402487430),(1248,13134568226422340083780),(1250,31435797993673398306619428),(1251,5071174397523272421231499501068471),(1252,186923621195844),(1253,1531277205324840989),(1254,1026919676791791668),(1255,391858252256043030),(1256,981901280825409620),(1257,1026926273861558336),(1258,1044961022799618244),(1259,20871118870),(1260,130857454665901),(1261,136904768676053),(1262,100067437764742),(1263,8523404687681584226503),(1264,62870636653085369849487502),(1265,1540300898461999135),(1266,74357239927539943622721671),(1267,162734499340326),(1268,136347764326487),(1269,7674624745369370738828),(1270,3514697),(1271,124825649627337670324174870),(1272,169328347815965),(1273,105561573007457),(1274,12885925985),(1275,3547168),(1276,116556621946964),(1277,18791718944),(1278,9187550532977523581025),(1279,1531292598621872157),(1280,869298093920936096),(1281,1134976381840236629),(1282,9298230997419579277484),(1283,180326685524036),(1284,1026920776303419446),(1285,886458763938104537795170590758),(1286,2293921),(1287,103915996954781),(1288,7084401004151520624668),(1289,180333933559878),(1290,2941209),(1291,180875837481028),(1292,1139538264443338916),(1293,2531609),(1294,138546921611329),(1295,12545173125541533229092),(1296,7674633752569565028492),(1298,1531292598487629853),(1299,180875367694404),(1300,572010482681421855),(1301,1013431975908991133),(1302,9335097462319832539309),(1303,1396172513494884383),(1304,100063947726902),(1305,2793753),(1306,1135044007576961088),(1307,105563586043937),(1308,1265559329550417942),(1309,69275742822465),(1310,30240126844950),(1311,105561572778071),(1312,1135012667737473121),(1313,238047824592932),(1315,414377900465455126),(1316,563003284097769508),(1317,153935319138311),(1320,1396151622304055327),(1321,57179973926944),(1322,136901345394752),(1323,1121513960731312182),(1324,100066162040855),(1325,9334921792243591536797),(1326,117661570228358),(1327,116554742792257),(1328,5132058754258650952861813956640918),(1329,1121523316177813670),(1331,9076843046387612049615),(1332,55528894382112),(1333,9076811514592278274246),(1334,8707908163813707776172),(1335,2576128490155799620174094440783916),(1337,106115557081245),(1338,549705528586604144961552375943),(1339,12544812896396356763712),(1340,468410098595954705),(1342,314470321470415540720478142508),(1343,8781695141208258961583),(1344,14020088505352483135548),(1346,1121524412534521910),(1347,8302007728900270194847),(1348,1013428677844263072),(1349,123709555318944),(1350,1013430327178879136),(1352,2924576),(1354,127558785278117),(1355,100067236438167),(1356,139105000005820),(1357,1135023662853726292),(1358,9076843046387410083975),(1359,9335065929974206136480),(1360,1121531562716569813),(1361,386578382959305066761281567925472439017489),(1362,549700692145356836058130727057),(1363,1013431975841890449),(1364,9076816013242291151026),(1365,6936718953624775065733),(1366,2531360),(1367,139101174472878),(1369,1130533264211607716),(1371,1121521664493649974),(1372,1135032458745126981),(1373,125355399684228),(1376,869299739899117598),(1378,3394583749619435700255),(1380,108313439338637),(1381,153935319138335),(1382,1396146124410372127),(1383,13208337187768711561271),(1384,13208337187768912887863),(1386,972894631594729629),(1387,16711999704),(1389,981897982156210240),(1391,139102919237789),(1393,32988905898016),(1395,1396149973036711967),(1397,37480722203628425615786028),(1399,58337607564905673344139280),(1400,16979968157),(1403,1387177408264028189),(1406,1139542110049312935),(1407,4464580496828504981559),(1411,13208337187768711176199),(1413,8121024544),(1414,3088741),(1415,66527433064470),(1416,544992733207724063),(1418,869298644079050780),(1420,18858582120),(1422,13134568226422474448964),(1423,1139548157161939118),(1424,1139514071965794452),(1427,16980590701),(1428,108312969494662),(1431,1026940575633997924),(1434,233653200617510),(1435,154488363417638),(1436,57177826164768),(1437,129757876101284),(1439,186923755413586),(1441,117654254436417),(1442,1040449725315408017),(1443,74356870862035935812698271),(1444,18791014417),(1445,55531511914528),(1446,125351037247553),(1447,106114751381520),(1448,269902968788186869195566759980),(1451,1819512527936503857),(1452,1044962122311065775),(1453,981902380337037398),(1454,117655865139286),(1456,13208364209916567371863),(1458,13208337187768711561223),(1459,32038895664264827462000656),(1462,963857187447693335),(1463,1396151622304153631),(1465,74357719596934553157623974),(1466,105565330874422),(1467,130307430326404),(1468,1477237859160735749),(1469,11437445226701466550279),(1470,22884835383),(1471,105561505669184),(1472,18791194679),(1473,981897982156111924),(1475,74961702787801061480702072),(1477,138555311210687),(1478,16980590821),(1479,16980418779),(1480,16980025517),(1481,1477237859160858694),(1482,13135149190774405242948),(1483,56630687973398),(1485,1044961022799421613),(1487,1121526065091354820),(1488,9076770979996407218326),(1490,1121527164602982497),(1491,37480722203628425615786021),(1492,6936846556150277352341345514569732),(1497,123709488275604),(1498,981897982156128310),(1499,107606942218118060183298116),(1500,1540278906820018231),(1502,3088695),(1503,123709957595281),(1505,16980271292),(1506,1013431976445862045),(1507,136904701681880),(1508,118761551708293),(1510,1860038328989499447),(1513,153933708501014),(1514,123709555335328),(1515,27649114134),(1516,22817710147),(1517,16980222013),(1518,25233924197),(1519,2531449),(1521,118761551274131),(1522,1135026966690889852),(1523,16912425057),(1525,3514400),(1526,9076798002144061571207),(1527,1139536612759666865),(1528,123709957603473),(1530,1013428677843878047),(1531,138555109081185),(1532,1396185707164639263),(1533,8120885333),(1534,123153691910240),(1535,3080313),(1536,123709957972128),(1538,123709018079327),(1539,139104060186781),(1540,4501446951832616607794),(1541,1531292599292977237),(1542,139104999710877),(1543,123709488275652),(1544,1878060425221546037),(1547,18790719505),(1548,1013431975909269661),(1550,169328817692725),(1551,130306356584580),(1553,136904768684247),(1554,74357461301979076927676551),(1555,136904768757975),(1556,123709554417745),(1557,139104127328388),(1558,12214345781),(1559,123709554950289),(1560,136904701649111),(1561,1035947774888738918),(1562,124808865546388),(1563,9076798001593970114583),(1564,153937466892319),(1565,25233924199),(1566,131406002446470),(1567,126452293902441),(1568,1008926177124515936),(1570,7121298999746992775313),(1573,169331569106994),(1574,16980476083),(1575,67103352950438941372235908),(1576,423386199433150495),(1577,16979255381),(1578,864795044384989340),(1579,32039855016569794759639046),(1580,959382182505652357),(1581,1022421581635739802),(1582,1396163717401862197),(1583,1540300897388216351),(1584,9187491977934352736390),(1585,9076870068535266394151),(1586,1333122671084740656),(1587,9076870068535266394247),(1588,123709488275589),(1589,13134550210374361653293),(1590,1396172513494884405),(1591,18790735889),(1592,846764701413228677),(1593,262474420603564631530274086916),(1594,153933708443665),(1598,869283245211238428),(1599,1860043276791988246),(1600,1603340847884836900),(1601,1387164214594281522),(1602,572013784303329333),(1603,262463237744594295481530769412),(1604,126457663250575),(1605,98967590576277),(1606,13134550211474074664996),(1608,8301899612812734611484),(1609,7121262956101197283358),(1610,544992735355199517),(1611,105015642783903),(1612,106115691372716),(1613,702630817612669013),(1614,136902150111284),(1615,1008905281101307956),(1616,1121512868400496694),(1617,123709957988512),(1618,116562259910788),(1619,869299194305134752),(1620,9076843046387410395302),(1621,55531176370231),(1622,9150598490336890331256),(1623,123709554925713),(1624,1013430327178428575),(1625,9150598493085333971064),(1626,123708950970527),(1627,1067476821644779680),(1630,2531350),(1631,2547734),(1632,8523220018653901873302),(1633,2809878),(1636,41210571074357361143712565876545994872),(1637,74962182511230070920511590),(1638,123709957578897),(1640,1116998269227999352),(1641,136347831435329),(1642,107599010100150317097918532),(1644,74959267587872811111186552),(1645,98964167204916),(1647,123153691705409),(1649,2535563671855448907461402672087084),(1650,311992928795602618697113722910),(1651,1013426478418272388),(1652,9150598489234090483832),(1654,74961702855361653028151416),(1655,169337474703413),(1656,136354475253880),(1657,100063947268150),(1658,85770296107036),(1660,851210569699819542),(1661,138546787393601),(1662,67102504206531478592635030),(1663,1333122671218917423),(1664,74357461319992923332534415),(1665,1391671665398423588),(1667,74357498236005666696560806),(1669,1116958684795887703),(1670,1116958684661604383),(1671,169335864074290),(1672,1013431976446140575),(1673,9335174024613211046069),(1675,139104932896821),(1677,136904834859108),(1678,1139547607807819828),(1679,609138741206458775317889073286),(1682,1117015861414002753),(1683,51682885673015),(1685,196266852524068),(1687,69824827531295),(1688,9150598488138068525151),(1690,3375126),(1694,7121262956101197553687),(1696,8191210140077751648279),(1697,16980418747),(1698,126459139006569),(1699,1076487319165960318),(1700,9335174024610794676321),(1701,16980402364),(1702,8707908163813708005556),(1703,1008892084880941089),(1704,8707908163813707776177),(1706,238051045842994),(1709,74357498236005666696650924),(1710,76473819464163364680687788),(1713,1139467887107809312),(1714,1044962121103048879),(1716,9334921800491338039441),(1721,1878067572315562037),(1722,68009715161141307633746065),(1728,1071984268623224977),(1729,1333122668668682257),(1730,1031444175731146949),(1731,1139537711600033949),(1732,136904701649109),(1733,1396185707164639279),(1736,170980836548658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fa110c5210a85 0xcbe62a832f0be2 0xf3436089fb04e9 0xebc1b880030e62) (w 0x5043ef841704d6 0x1944179832f034e 0x2e0c2e786630cd6 0x20641a285430a3e)) (q (w 0x77464e88510442 0x3440bc8257034a 0x11dc09184b90252 0x15642ba886710d2) (w 0x1e72068c0a110b6 0x31a416880fb01e6 0x12ec42c852f0452 0x216c06888570056))) (q (q (w 0x3462ac88670142 0x216c433815b0245 0x48e068885d0142 0x1b4a0adc17b135d) (w 0x48c0d2c6310972 0x28442d80d110ba 0x48e0d3854c81a3 0x217c0158c3110b1)) (q (w 0x219c050885b01a2 0x153428d82568143 0x233442840d18a8e 0x5ec56542218142) (w 0xcc412b899f1032 0x13343ef42298c62 0x5e40bd81891032 0x8a611480d3020a)))) (q (q (q (w 0x2b12197c1a901a1 0xd344344331869a 0x206456b885f145e 0x1af449780d10346) (w 0x327419787ff0452 0x3272068c4b90442 0x34442c885f049e 0x8a64b186e681a3)) (q (w 0xcbe31c80f9057d 0xdce2ff82710be1 0xdf2211c50512b9 0x2e4294442b94e6) (w 0x133614387148917 0x292c07081db0c2d 0x39464e45058c2a 0x219433c80a08acb))) (q (q (w 0xdcc304466990d2 0x161402489a886e7 0x18bc2d285550b3a 0x161402489dc8e63) (w 0x2e0464e40498b06 0x215c48f87730d8e 0x34431785a71542 0x1594334885b10ca)) (q (w 0x3274432456590ca 0x45c53981488f3b 0x216c61880d08f43 0x6c2429c8650cd2) (w 0x135c32a48618172 0x1e7232ac5290c5a 0x214c42c885d1956 0x18bc2d38aa110ae))))) (q (q (q (q (w 0x19a442d886501a2 0x21765be89fe8f3b 0x28cc4a548cd8ffe 0x22740a5493d9702) (w 0x15242f585f314e6 0xb3446688610e62 0x215c3ce8555193a 0x20640d185a71542)) (q (w 0x21642b284fd0a2a 0x216c068862f10a6 0x28432b88690cd2 0x2abc5f740d190ca) (w 0x18d4533456584e2 0x1e762e589a08cd3 0x18e425948539b0a 0x10e4049485781f2))) (q (q (w 0x3e40cd81708127 0xeec1da8c5690c3 0x284068890a913b 0x12dc23484a8919b) (w 0x146c0c3490b8c62 0x2c1c5bd494d87e2 0x254e66d886492a3 0x9bc0cf8089002d)) (q (w 0x67e5888818802f 0x3112137c3e710d9 0x168c334486d84f6 0x25760cc89b48cd3) (w 0x21f203bc23300ed 0x18ec466423384f6 0xfe4058838a90fb 0x158a466c90b0796)))) (q (q (q (w 0x327c432421f843e 0x24065487d90fa 0x146c28f8b828197 0x2f2446686a29217) (w 0xeaa466c469096e 0x1792011c0230826 0x1a7c0b645e58836 0x258e14a8117058e)) (q (w 0x2f923efc0750fbd 0x18c20b496d8a3a 0x36c3494063874a 0xf7c27b43a581aa) (w 0xb1434e43df89f6 0x29fc12d82c689ef 0x1eca27dc63703d2 0x11c40048555187a))) (q (q (w 0x15bc60f856c8d3b 0x142aa89c70552 0x11c6238846d0c46 0x11c4160869d0b09) (w 0x2972238c5550c6e 0x1614163843101e6 0x18b417580090f66 0x18dc2aa828f08e2)) (q (w 0x1a76156802681e7 0x14a407984f70182 0x3ce2aa863708e2 0x15540f48b9b0429) (w 0xab4495447181e6 0xa3c05884fb042a 0xac227bc55501e6 0x24ae0e4856d046a)))))) (q (q (q (q (q (w 0x3cc23884f71a0e 0x3ce14785550c6e 0x11c648a828d1231 0xac410a84751551) (w 0x297401385cd07e2 0x13de00181cb0ada 0x199a4cbc67711c5 0x11c27d83171aba)) (q (w 0xa3c31b81ed0f66 0x1df24ccc555145a 0x3cc4cc875318a6 0x267633b88d29333) (w 0x1dda4cbc99711c1 0x19e4446499f8cee 0x19fc44c49b58cf6 0x277632b828c9387))) (q (q (w 0x27744fdc67911d9 0x2fec48b49dd8592 0x27764ee88e311a6 0x29fc2f78a5d0f65) (w 0x9c158831703d2 0x15544cc80030396 0x27742388999851e 0x13dc1c544718592)) (q (w 0x16142c18a7f03da 0x3cc14785550c6e 0x724013892a89ef 0x150a495c28f0aaa) (w 0xfac1d5856b0be6 0xbac316847509a2 0xb2c16384bf08e2 0x18dc0f687b3008e)))) (q (q (q (w 0x13dc079828f0aaa 0x288e33b88b893bb 0x1ddc516c75b0596 0x8544cc80f313ba) (w 0x13442a149999256 0x17a42f9862d000e 0xac423884bf05ca 0x15b401382cb074e)) (q (w 0x8544cc81cb0ade 0x13dc14785550c6e 0x11c52e42e59256 0x7a42f784fb0f66) (w 0x13dc147855505ca 0x36144ea800a85cb 0xb1c175862d08d6 0xa3c2c08a5d008e))) (q (q (w 0x15545ac8b9b042a 0x11e2f4863705ca 0x72c0e78a230eb5 0x12841c4447183da) (w 0xb2c23844d18ade 0x7b426884770b92 0x155407980470b12 0x2ca42b5863705ca)) (q (w 0x11c2c481ed09a2 0x18dc17280f30aaa 0xe2c0e584d0808f 0x15542c2858303da) (w 0x11c31b82e501e6 0x160c5168d46808f 0xe2c1f483f51aba 0x3cc26881cb0392))))) (q (q (q (q (w 0xa3c02384690c5a 0xd420f6c6370aaa 0x1a172c6370792 0xd461c483a70bd2) (w 0xfa46a385c91459 0xd442b7856b0396 0x7a44958215134e 0xa3c31b85890b06)) (q (w 0x11c17281ed01e6 0x269c6ad43518aaa 0x72c2b783a7000e 0xa3c31b892b0716) (w 0x155417281ed01e6 0x11e02383510786 0x72c00383a7083d 0x11e2d1804681e7))) (q (q (w 0x7260e483290561 0x1fea07ac63701e9 0x314c46f41ed8306 0x16940d74351919e) (w 0x1bdc230847c835f 0x15d40d743c98e76 0x107e3408a3a835f 0x35d2197c521065d)) (q (w 0x168c40844718342 0x13de23789e489a3 0x2d1a27dc4bb090d 0x166c5c945818c72) (w 0x3e227800e8def 0x2182281c5990a05 0x664552473b86b6 0x13ae2cc84ea9023)))) (q (q (q (w 0x1f22104c5930411 0x9ac53c43838706 0x5f60be8aa28f93 0x21e21e7c989079d) (w 0x8b40a748618b2a 0x159a116c8ad03a6 0x47436e428d851a 0x15222b3c65314e6)) (q (w 0x180a36ec52d18fa 0x135442346038092 0x266628e8a2a9257 0x2cba4eac6e710d1) (w 0x231a4eec453089a 0x105a4f2c8d718a6 0x222a511c06f0ba6 0x28ae44b888917f6))) (q (q (w 0x28b62e48ab31531 0x18d40e58ca50c05 0x168c4d08b3b0aaa 0x108412183468c07) (w 0x2ee462e82bb092e 0x394140892f1252 0x14640c181068487 0x146622c85348843)) (q (w 0x69c2a68a8d001d 0x12e435589028a6b 0x1aae62988d9195e 0x1aae35581b51121) (w 0x1aac619851f1999 0x3332355cc5311b2 0x314c46c86ab0a36 0x232425a8cae8d57))))))) (q (q (q (q (q (q (w 0xac46c46ab8d56 0x26f2355c6ab1467 0x30cc28f85430426 0x19ac31185cf0427) (w 0x12e4094813f0cce 0x114c6194a3b9466 0x4a451d854d17aa 0x20da51dca330972)) (q (w 0x14fc49f8147016a 0x26f205ac4b90a42 0x188c05a8127079a 0x4a4206840f0cc6) (w 0x25c205ac3e70972 0x241c1a28d1b037e 0x15340bc819d1052 0x18c432286ab0fde))) (q (q (w 0x22441798a330972 0x49e195885f064a 0x30cc0a3c51f10dd 0x4a409380b5081b) (w 0x2d651d8a330972 0x188c2e784b90425 0x4a405a86670cd6 0x224205aca330972)) (q (w 0x241c4c583250cfe 0x103405a8903024f 0x30ca109ca330252 0x261c206c4531946) (w 0xabc35f440f9466 0x23cc6a28b49072e 0x193c56f885f171a 0x12d44648549081a)))) (q (q (q (w 0x2d448182131466 0x3512109c6ab0fde 0x21e406e8b0f12ee 0x84c44880b7064a) (w 0x152420788290302 0x1aac3f780b51206 0xabe2d088868427 0x30ca206c0b51206)) (q (w 0x84c28f851b024e 0x28cc05a8903081a 0x49e07d8804816b 0x84e0df81a511f5) (w 0x24a419984931771 0x103e3828830881b 0x3192249cad71209 0x1af45c046ab8b3e))) (q (q (w 0x24641a08837979a 0x93c249485f89fa 0x2140f58362927f 0x1fdc44f804514c6) (w 0x2ee40bc81910762 0xacc36284a7020a 0x155431780e506d2 0x5e453a40458b4a)) (q (w 0x1dcc36381051952 0xec42188bb914ba 0xaf40ea8a630b0a 0x15542d280450e4a) (w 0xd041b482b30922 0x1304418862f01ca 0x11465588fa808b 0x2344127845f120a))))) (q (q (q (q (w 0x11642f893f0976 0x184c4c743639232 0x37420744c18f22 0x25345f2440f81a6) (w 0x12ec56b8a8b1512 0x217c02288e090bf 0x774017485f9232 0x11a42078ad7120a)) (q (w 0x12ec1a0804511c2 0x11648c885f02f2 0x5e425580d3005d 0xec44188a870a42) (w 0xf6c3528925087a 0x163c47d8ab903ba 0x2b5c61381a5120a 0x238448c83410972))) (q (q (w 0x11602288d106c6 0x1121e0c3c90781 0x30c4470404593da 0x6cc41843c986c6) (w 0x166451782bd056e 0x1e5c1e4890503ba 0x24641a080450e4a 0x1161b188e10972)) (q (w 0x374418895917e9 0x84c27541b38a5a 0x6cc15d8723054a 0x12e416788670502) (w 0x11444c824f11c2 0xb3c05041b383ba 0xd8e0d984928427 0x1af42d285550819)))) (q (q (q (w 0x1c7408188fb197e 0x117c072862f0502 0x12ec47088d10426 0x6cc48283630972) (w 0x282022c0451132 0x28602288810596 0x315a0d9c45f172d 0x246c1ec8167083a)) (q (w 0x25ac494874308fa 0x117c35f86bd0d86 0x140a0b3c3b70b32 0x315a109c45f144e) (w 0x246c26383638a26 0x1cfc4b589291296 0x252a1e4c45f0e82 0x12543b6896b07ba))) (q (q (w 0xd8a1eec3b708be 0xf641ee83638a1a 0x3641db85990792 0x84c1c981b301c6) (w 0x22645a4818b1232 0x1fcc3ae8779059a 0x59c08382130732 0x24140d980d901c6)) (q (w 0x220429688bb121a 0x234425c88e1008a 0x172c6a641678976 0xa6c22c899917ca) (w 0x2840b385550b4a 0x161416288108793 0x148c31985e913b2 0x205441883c9089e)))))) (q (q (q (q (q (w 0x6440c581830fee 0x15542d280451102 0x28d444043c982ce 0x1ee426b812c87bb) (w 0x8b405c8529033a 0x20541798025029a 0xe5415181cd04fe 0x6dc45682310542)) (q (w 0x11f41c883a1173e 0x41c35f898912d6 0x15541ee83690792 0x114440863302ce) (w 0xa6c25c88e108be 0x4b625d88d10142 0x23ec55c81bf0981 0x234422f80a1025a))) (q (q (w 0x28625c84bb11c2 0x1e443b486131485 0x25a2096c1bf1292 0x25b20b3c96b1242) (w 0x151c5ea883108aa 0x5e40c187f70a9a 0x219c0df8b390f92 0x28d447d859f0596)) (q (w 0x8b602288810142 0x15fc3fb8caf1029 0xb2c116886704d6 0x22040508a3511f6) (w 0x18cc05086d3008a 0x20c2022c0451102 0x64c3fb40a1869a 0xf265fd8914845b)))) (q (q (q (w 0x33ec477440d808a 0x1a3c477440f881a 0x2202206cd27081a 0x22641e4840d059a) (w 0x10c12f43c9881e 0x10e2d181eb019a 0x11ec230846318ad 0xd3457341eb8902)) (q (w 0x103e35c88a2881b 0x281c30885050836 0x24843a18b3f1072 0x1afc36184f112d6) (w 0x167c0c58107115e 0xec4025441d872e 0x208c0ea80d30fd2 0xae45a48a07153a))) (q (q (w 0x1d0c3be8b6f1346 0x30c05e87270d8e 0x2cfc59087690eca 0x23643098611036e) (w 0x167c115855b0ac6 0x19ac2df8d4b072e 0x236c20e88090656 0x12e1a0812d10b2)) (q (w 0x106c1ff84610df1 0x20e45038481167e 0x12c3c689ed132a 0x222c439841d11c6) (w 0xb3c32182cb0c82 0xe5c46d88a111c2 0x12f409688590a5a 0x16f2025c477097e))))) (q (q (q (q (w 0x83c20d83ff89de 0x2d2441c8a070902 0x1e3436389ed132a 0x3352107c3970f1e) (w 0x113e2408b3f0c22 0x14b410783970b3e 0xffa249c8a111b6 0xdb430543ff89be)) (q (w 0xdb61cb85c10802 0x1ac4348805d0029 0xffc1b6844b0eb2 0x106c165887301ae) (w 0x20e4503818b0066 0x41c0818b490b76 0x1d9436386f50e86 0x12fc1cb859f0ed2))) (q (q (w 0x12c107812d10b2 0x236c23b84bd0a5a 0x11dc25e84931142 0xb3c44540158096) (w 0x4b442c84bf002a 0x30bc3f4401588ee 0x540838b4902f2 0x4b442c802d11aa)) (q (w 0x2d6a025c6c70ab2 0x1be202ecbd5153e 0x281c230841b088a 0x25ac3a18b3f1072) (w 0x41c45786bf0d86 0x172107c52d072e 0x83c0bc89850c9e 0x4bc00a88db1142)))) (q (q (q (w 0x238409688590656 0x83c65787e8841f 0x32c402e420f802a 0x2c2c0bc817b1046) (w 0x167c18f82cf11be 0xb446a820f1012 0x238400a812d10b2 0xb2c46f405d8ab2)) (q (w 0x10743e288730c7a 0x202402e888b0096 0x236c01688d5041e 0x4b442c859f0ab2) (w 0x1da43c7844e80bb 0x1741cb859f0096 0x83e17688388097 0x18f4176c2cf11bd))) (q (q (w 0x6a410789ed0f86 0x167c24084f31012 0xb446a805d072e 0x5409688590ab2) (w 0x103a00ac04b1116 0x1762cf86110b82 0x25ac3de8bdd05d9 0x2164025888b002a)) (q (w 0x10542ee4015825a 0x9e41e3404b846e 0x18ec0688220841f 0x2e414c862c81a3) (w 0x8862d083d88173 0x254a11bc06513d5 0x2dc4ea429981a2 0xa6442880d110ca)))))))) (q (q (q (q (q (q (q (w 0xa6402f885a8533 0x21a202fc0d110ca 0x336c428429990fa 0x67a176c0d110ca) (w 0xbb42a481790346 0x213c06888650532 0x1f7c3ff419f80be 0x173c0da85df0466)) (q (w 0x19dc30788670cea 0x20641a680dd15ce 0x67c27e85211216 0x1eec39386c70fa6) (w 0xbb414c863d0f8a 0x2194434805f109e 0x2194434822901a2 0x146c114405f81a2))) (q (q (w 0x67e14c80d110ca 0x4943278b8d1399 0x1b9c14c80d110ca 0x18f43e189ed07b6) (w 0x17c21e8257033e 0x21a406888650532 0x3442d0886480bf 0x604587405f80be)) (q (w 0x4962198c8881a3 0x17a0cfc65305e1 0x2ef461d4229861e 0x2f7c4934257945e) (w 0x25dc05b887305e6 0x2f746aa87c48533 0x21cc140829911ae 0x16342d54299816e)))) (q (q (q (w 0x11346518607085e 0x28046538b5b04b6 0x173c30c864f04e2 0x25dc6a587350422) (w 0x84618f866b12f6 0x5646b80151185 0xa6402f863b0421 0x19dc44588d511c2)) (q (w 0x846471867f0cfa 0x18ec18f89770271 0x2c3c471893300be 0x68c41180dd02f2) (w 0x4e605b88730422 0x4e609c8b5d11a9 0x6ec13480570449 0x15e49085c318d6))) (q (q (w 0x8aa108c139132d 0xb5a112c63d161a 0x58444542698536 0xc7c02f41618422) (w 0x15542d18b9a8533 0xbb625a8a8c85af 0x1934143834905b9 0xc3e27488d085bb)) (q (w 0x6640b9813d1441 0x149459741738112 0x19e447e431f8a4e 0xf1e33d888e86db) (w 0x13321ffc85315b5 0x19e41e442898512 0xf24468440198a6 0xb3c02f440f91c2))))) (q (q (q (q (w 0xf8c0a98ce4882b 0xc1c21182bb092e 0xa0449380e518ba 0x1b1c393845f09ce) (w 0x1d7c49487690d52 0x19e444141539816 0x10be33c890487c7 0x31b2225c02b1101)) (q (w 0x7da227c2811b22 0xdd41ab835d0b9a 0x124e2fa8d5083ef 0x125657b8a1b182d) (w 0x1d9a255c615148d 0x26e2260c5bf1a06 0x10dc0b644c78a3a 0xb2402f44cd82e2))) (q (q (w 0x5845fd899c8593 0x2fec40344d7881e 0x2c7c02f45639012 0x9c43d085088b77) (w 0x13b440345dd8336 0xac09c44ed89ce 0x182e01588d48273 0x322a320c02b11ad)) (q (w 0x2e7c1d08231055a 0x347c416464d890a 0x734067820b0012 0x16942aa862f004a) (w 0x19342d28555004e 0x16942aa84910d3a 0x5e441f40098c9a 0x15ac1c883ab115e)))) (q (q (q (w 0x2cc0e687450462 0x942738051019e 0x12e40138875055a 0x1934438800910e6) (w 0x1d2a004c5a50aaa 0x137468982d1059e 0x12ec25c87d880a3 0x1465e3805110ea)) (q (w 0x21aa024c0490c0d 0x220444180b38cf6 0x6a40a440cf80a2 0x2ed44008311023a) (w 0x17342e58763042a 0xa4673411d8b7e 0x15ac2b68609055b 0x17a42f58493023a))) (q (q (w 0x19241678c9d0012 0x21cc22f85551106 0x220425d88710972 0x262d28bc700a2) (w 0x12639885410091 0x155431780cf0012 0x2f1c43a84b90b4a 0xeac20586088013)) (q (w 0x33e2b58d510052 0x2402883e31101 0x2dfc2f388988013 0x2462028c009059a) (w 0x1a1c08ec6810bce 0xbd460e405180a2 0xc4633c889885eb 0x1a1f1c4b90251)))))) (q (q (q (q (q (w 0x11447743a7874e 0x1a3e62988d48c9b 0x12ec348ccdf1119 0x1ac62f3864d059a) (w 0x1b9e38d86c51871 0x1b9e37383010545 0x1b9c37cc67b11c5 0x1b9c33d88328dcf)) (q (w 0x34bc44546e780be 0x1b9c444889b103a 0x200c64881d28dcf 0x2224445845f1256) (w 0x271a38ec15100be 0x6740e9473f8ca6 0x33d426a87168e8b 0xe5440344d580be))) (q (q (w 0xc6c4e3864709aa 0x1b9c64b871d0e8a 0x9410a86910972 0x16fc2e681b7115a) (w 0x17c5cf83a108fe 0x16945ac82cd008e 0x1ac42f3864d0aaa 0x15b41568d4c872b)) (q (w 0x15042f98730855b 0xb0439f44d58972 0xc6c21a8589000e 0x74c2a487311352) (w 0x11c2d285550c5e 0x19ec46941d38006 0x150445a87ce8a83 0x222c28a84248b13)))) (q (q (q (w 0x6742c4889b103a 0x5e402f82f30636 0x222c4a088028637 0x5dc33d8889103a) (w 0x10cc2c281af058a 0xbac1d384d10bd2 0x155424585a50ca6 0x318453141778c5e)) (q (w 0xbc423a82c107e2 0xc6c0a681770f72 0xe442f381d30a7a 0x1414a83f70046) (w 0x13542e583ab0006 0xab42e682150916 0x12e42d28b59008e 0xe54348862f0aaa))) (q (q (w 0x179c32682cd0d62 0x260288009178e 0x28244e08a0908f9 0x11542a6405190ee) (w 0x41c31286be829b 0x74e2908bc482ef 0xab646b812d1185 0xb16447812d1111)) (q (w 0x23ea175c12d1019 0xb402f431b825a 0xe9e66f864c872b 0x4b446244258056) (w 0x109446a89db08eb 0x21d42d382cd111a 0x1932212c00911ca 0xb2c02f44d58cf6))))) (q (q (q (q (w 0x109643a84250b13 0x1c600806d02c9 0x230a036c4c7033a 0x19ec16241659226) (w 0x189609688d68be7 0x17a323c3450ddd 0x4b447e4691825a 0x17c61381650d63)) (q (w 0x169c55080090596 0x1a42373c8830c5e 0x1b9c0598691859e 0x114438800910ee) (w 0x18bc2d38aa10fb2 0x10942d38c27084a 0x17c2f986e68e3b 0x169c55082cd0596))) (q (q (w 0xab22f9c0090c5e 0x112373c05f0056 0x2461386e70be6 0x169c165862f1542) (w 0x209a212c4250e3a 0x19ec02245f3825a 0x220c33c84248dcf 0x1a445ba444b8896)) (q (w 0x112c43984b710e2 0x1094004887715ae 0x109434086b08897 0xb3456b84b7058a) (w 0x2422582cb00be 0x12dc162842514be 0xb2c02f82cd15ae 0x295a004c0090896)))) (q (q (q (w 0x109401588e30d02 0xb340048a410597 0xb2c48c84250896 0x109433c80098012) (w 0x112c166842513e6 0xf0c06640098012 0x2fc24442cb8bd2 0x54a05fcbc90eaa)) (q (w 0x54e62983c90d0e 0x1f343ce8d47035d 0x22c43b944258722 0x39422f89ce8897) (w 0x1dea38ec00911c6 0x2239fc4ef09be 0x8123a2c8e3127a 0x25ac497847d1362))) (q (q (w 0x108419f86bf0d7a 0x1d1427784df0e7e 0x117c48882b30102 0xecc0048c530792) (w 0x1c7425e852d11c6 0x247a102cad708ee 0x238c07282050896 0x90a102ca550012)) (q (w 0x1af40dc84ef09be 0x20408184f9127a 0x314c1e4845f0566 0x24440a9824381ca) (w 0x24102805f11c6 0x8161d5847e82a7 0x5e40a2433f8006 0x8542738529115e))))))) (q (q (q (q (q (q (w 0x351c2e688f108de 0x8c20881a50bd6 0xe842b680270722 0x2bdc17981b7102e) (w 0x11dc317892712e6 0x1554004828102a6 0x4b447e81af0b4a 0xe841c884808757)) (q (w 0x29cc01281448843 0x20cc40b847f0232 0x5e40c68391084a 0x41c24080dd1136) (w 0x108445681030d0e 0x6942f588f109ce 0x1554004829b02a6 0x1b1409688fd035e))) (q (q (w 0x961d5871b132a 0x9448c85e70d61 0xe445cf87cc804b 0xeae6188152828b) (w 0x17ac50784031439 0x124401681af08ee 0x23c4012805f02a6 0x9402f8a550756)) (q (w 0x10944d382148843 0xe8411882a70bd6 0x6bc4598391028a 0x17c0a9862f0aaa) (w 0x23c42108817004a 0xeac478802d0756 0x54c248802500be 0xa040df89c4804b)))) (q (q (q (w 0x234c2428ad6805b 0x28fc4714145804a 0x9446981450d46 0x944698d8911e2) (w 0x17ac5d28a04828b 0x2f5a0a9c5a70416 0x13f41be833302f2 0x18b426c82e705c2)) (q (w 0x54c10a86530a52 0x2407285a70c5e 0xe8c2e68d470926 0x23f42aa81af0ada) (w 0x26ac47884830abe 0xb3c02f802b1542 0x73c004862f0b4e 0x5160a2802511a6))) (q (q (w 0x238c0a9c4b715ad 0x51601288d3028a 0x276c02f855f11c5 0x234c00485a7059e) (w 0x73c0a283a111fa 0x107c4784145804a 0x169c4ed8aa111c6 0x226c01288d30c5e)) (q (w 0x51633d8025828a 0x920d7c6810049 0x1a3c46242a78cf2 0xae414482bc85c3) (w 0x2232144c2b30102 0xcdc1d042e78cf6 0xcde32088fa8667 0x2db21d5c25d014d))))) (q (q (q (q (w 0x1c1c6442181ca 0x324428a8942884b 0x69c0a6444b82f2 0x120e21e8838829b) (w 0x24159862f0091 0xcca024c5a50aaa 0xba199c5a50aaa 0x160c0ea8627186e)) (q (w 0xd0401240cd819a 0x51432644858012 0x12e4461855f8056 0x190656b8889118a) (w 0x522347ccab111d 0x21744018a110896 0x1a742f582150916 0x1a3c2aa82d70092))) (q (q (w 0x117c0a2888d004a 0x2b5c004849101ca 0x190402f862f0b4e 0x223425c888a8093) (w 0x2b5c02481450897 0x122e2f380148093 0x149c3f581910199 0x7544928825168a)) (q (w 0x31044ef85e90596 0x1074405876b15be 0x12e447485e711ca 0x63c24280250916) (w 0x169c024864d0056 0x2b5c02f80090c5e 0x157c46a40498c82 0x12425d888d096e)))) (q (q (q (w 0x12602f82cf15ae 0xc42066c529033d 0x94024805f031e 0x2c212418f882a) (w 0x94340818e833f 0xce46a040498092 0x2fe44dd82bb1046 0x1a04445418f8502)) (q (w 0x10960c68a68883b 0x2414085ad1012 0x1074024802b11ae 0xac0048bf91046) (w 0x12ec156441d8092 0x124015841d11aa 0x235c00482811b22 0x107601280490056))) (q (q (w 0x10d4242cb8f02c5 0x107425e853d0e62 0x1216242841c8917 0x10cc2188c63031d) (w 0x75421c818e8867 0x24bc2198a630b06 0x199c17989270e26 0x24159862f0172)) (q (w 0xa6c01585a50aaa 0x68c41140b98092 0x1cc40bc82d11266 0x2e432882150bde) (w 0x24159848b090a 0x942d285550ce6 0xa6c015841d097a 0x175453640b98092)))))) (q (q (q (q (q (w 0x16942aa86730172 0x2e620e80490536 0x2e425d84dd11a9 0x231205cc02b083a) (w 0x2e425b84b911ee 0x35242128806831f 0xa0446288c7031e 0x12dc25c80090092)) (q (w 0x22ca0c7c5e70172 0xbdc372441d872e 0x272c2318505124e 0x26244b5892f0542) (w 0x23d408386bf0d7a 0xacc040818d083a 0x2a5c259441d8502 0x17a44fe831f14b6))) (q (q (w 0x261c59789df0596 0x18bc4068827036a 0x12dc25c80090566 0x4b42d385e70172) (w 0x179c004841d1452 0x2392165c049031e 0x124165841d825a 0x63c2f380b90972)) (q (w 0xa6c00482b305a2 0x153205cc0250092 0x91a007c1ab001e 0x20437d87151182) (w 0x2fd20c7c2810566 0x32fc5fc42cb8346 0x2e456b42d181ba 0x10964da80248173)))) (q (q (q (w 0x241408aad15ed 0x2ae2219c18d0092 0x6dc45983910742 0x23445f5871b12e6) (w 0x2e4004818d0866 0x12e45fa44858092 0x122e46288c31042 0x189420e87050be5)) (q (w 0xe4438b85bf173e 0x211c240860d08ba 0x3740bc848b09e6 0x1b14081810701a6) (w 0x193457b871b132a 0x12414080b9090a 0x12dc46a44858012 0x122e2428ad70976))) (q (q (w 0x122c05c843311c1 0x2262219c48502a6 0xc6c46841af835e 0x54c02480b90637) (w 0x17340678b3a890b 0x20c40cd837d06ae 0x945398a290926 0x12414d80090bd6)) (q (w 0x16942aa80b902a6 0x20540d78485174a 0x15b20d7c2a70172 0x1554024829b019e) (w 0xd5c43640cf8b4a 0x33c2f585cd14e6 0x173453987a2890b 0x10cc0d7448b8bd6))))) (q (q (q (q (w 0x3745fa8826835f 0x209c5fc80248927 0x40c35e892f17ea 0x124004812d0926) (w 0x107417581a90972 0x121441644938092 0x18bc0b880a906ba 0x16942aa80090566)) (q (w 0x218c1c3870e8153 0x33c2fa848a86bb 0xf0c25180a8870f 0x6c41c3859d18ce) (w 0x94324835d08ba 0x37406b80e1104a 0x1b140818a0d01a6 0x18bc2ba871b0d52))) (q (q (w 0xa0414d82b30102 0x11dc05c864d0012 0x2f1c2d285550ab2 0x2a624980491016) (w 0x920d8c19b0ec1 0x31040d8882505a2 0x814001889f0786 0x9c1d083330046)) (q (w 0x25cc49381b705e6 0xacc317880b0152 0x12423b829b0012 0x9e24985a50aaa) (w 0x124c01384b9178d 0x9c0a988c4804f 0x109432640279862 0x6bc0138c310172)))) (q (q (q (w 0x362400a40278866 0x172c19f40a9804e 0x169439880cf1a3e 0x6a46c480a90aaa) (w 0xa6c00482b30c5e 0x10cc01388090092 0x2e40a288e08153 0x2a601380a91116)) (q (w 0x235405c82a711c1 0x44a013c0270152 0xe0c23380af02ae 0x1b2c27c81bd01d6) (w 0x317449486fb0dfe 0x39449782bb03ae 0x32f457b40a98502 0x243429c8024815f))) (q (q (w 0x9c05c80490c9a 0x33e33c80b98012 0x232c22f83ed0e1d 0x16cc47485a71542) (w 0x2407282810c5e 0x22075c0270092 0x2a2089c0271702 0xd241408af7099e)) (q (w 0x1af44c4892f18ba 0x2402481130d7e 0x9432480cf01d6 0x2262004c0270172) (w 0x27fc1e44025936a 0x18c4535402798a6 0x2a618e805e8093 0xb3c25d85e70a5d))))))))) (q (q (q (q (q (q (q (q (w 0x33e25c85468173 0x17a075c0dd01a1 0x31c02f41138d6e 0x51645a86be818f) (w 0x17a0a9c32700bd 0x30c02f41578562 0x2f605e805e8187 0x17a060c0c100bd)) (q (w 0x32402f41af8556 0x6c6147805e8193 0x17a102c29100bd 0x72c02f428f862a) (w 0x73614d81cc8397 0x17a148c2a900bd 0xca402f42a78656 0xaae4c2805e8553))) (q (q (w 0x17a158ca0f00bd 0xa6c19a42cf862e 0xc5e56a805e862b 0x17a05dc0bb00bd) (w 0x1dac02f42db85b6 0xc9e1b2805e863b 0x17a194cb1500bd 0x2bf402f432b9642)) (q (w 0x426084805e8667 0x17a19ac97b00bd 0x2b7c02f433f9722 0xd96422805e86bb) (w 0x17a1c1c70900bd 0xa6c62a438798b2 0x7460e8805e8743 0x14ba1f6c29b14c1)))) (q (q (q (w 0x1cd402f44258536 0x119e14d847e8867 0x17a169c29b05a5 0x3cc02f4047808e) (w 0x7260e4805e81e7 0x17a065c29b0195 0xb5c02f429b8c06 0x17e3c5805e85af)) (q (w 0x232223fc16111bd 0x40a242c8cf0012 0x6e4151448b81c2 0xa8c11d884a8927) (w 0xaec6c58c868947 0x18442bc44bd8502 0x13ac0db8a2c89bb 0x312c46b800911b2))) (q (q (w 0x10541b48a570502 0x73227cc723054a 0x4451685a9152a 0xa0462588d70012) (w 0x141620a836914ae 0x16a454c85c912dd 0xbdc27c84bc8a5f 0x23640ee88a111b6)) (q (w 0x295c47189f10012 0x13e6282841506d2 0x235a26ec4dd08f5 0x19ac2df82930a5e) (w 0x23641b48a57082a 0x235a282c3250012 0x105414082091a2e 0x23641c8836914ae))))) (q (q (q (q (w 0xa94275452f8012 0xd2437245398e32 0x13e617984f88a7b 0x36444c4893511ad) (w 0x295c20a82810e42 0xa8a2afc52f06d2 0x14bc282880909f2 0x238c4dd83490dca)) (q (w 0x38445088db01ae 0x1054140855f0576 0x295c00488d903ba 0x384372853906d2) (w 0x26ec15d834901ae 0x228446d88e30abe 0x295c0ee84150502 0x13e600488d906d2))) (q (q (w 0x295c004853911b1 0x14f4471450586d2 0x35c07085050a5f 0x1c4c49789bb0576) (w 0x105414088a111b6 0x23641b48a5703ba 0xd2447142bb8012 0x133c46d823f0df6)) (q (w 0xa0427c88e10576 0x14161b48a57082a 0x17341ab8cef06f9 0x20240cd843d0c12) (w 0x13e447082bb15ee 0xda452b84150502 0x44432f453d8b52 0x171c179864b05ba)))) (q (q (q (w 0xd5c120837d0df6 0x15cc2a785cd0af2 0xe4420283b50ade 0x1e5429e83db07b2) (w 0x1c8439187cb0e86 0x1e7c3d3850518da 0x6dc0de88c10d92 0x133c0ee88a111b6)) (q (w 0x37400488d90b32 0x2024210819b01ae 0x13e447082bb15ee 0xda452b84150502) (w 0xa8413085a90ab2 0x295c20a82810576 0xaec150411186d2 0x10541b48a570502))) (q (q (w 0x1bac49789bb0a5e 0x228446d811103fa 0x23642cc841503ba 0x295c07080d70012) (w 0x213446b411186d2 0x4440ee8a3c8483 0x23641b48a570482 0x12f2088c4150012)) (q (w 0x6f40dc89bb0692 0x24bc15284eb0483 0x191215dc7130e32 0x314c46c42498492) (w 0xa3c0ab42dd890a 0x11a42eb428f840a 0x5c1144405896a 0x12f64978a2e802f)))))) (q (q (q (q (q (w 0x220227cc5c5122d 0x19ec48245059462 0x14f60ce8c008a5f 0x303a2afc29912ed) (w 0x16763358c691856 0x20c4470832f1101 0xf22197c8d111de 0x2c424443c998a6)) (q (w 0x11a45f682bf0e7a 0x2c66348635096a 0x344401814d0fc5 0x225c40e8adb17a6) (w 0xe4460740d18012 0x2ffc3e189ed07ae 0xec400488970b42 0x11a425a80d3095e))) (q (q (w 0x1b1c06844af8c6a 0x146c290863d0f8a 0x225c23484b508b6 0x223a068c4af0012) (w 0x2444b859b07fe 0x12d422d851b01a2 0x1812058c0b108d2 0x10cc2e785df04e6)) (q (w 0xae45fc860f0cea 0x1f8c39387d308aa 0x226463a87c50f76 0x37433b8b190c7a) (w 0x225a068c89b069a 0x22621ffc0090b42 0x1f0433b82610ffa 0x2444b87b303aa)))) (q (q (q (w 0x6dc06d84c8895f 0xe642e585730206 0x1bdc1eb888f0722 0x1d5405684af0762) (w 0x1b1c2ba888505ca 0x1f0c4f687c50dea 0x344435889b0c7a 0x207428d8adb07fe)) (q (w 0x222427e851f0a42 0x2b600488970162 0x19dc2ad8b271131 0x153c2aa888f13a6) (w 0x18f43de89210c42 0x13222adc009112e 0x40c0db80db01aa 0x223c1c885cb0ae6))) (q (q (w 0xec400886f707ae 0x15d444284af015a 0x27b43e286f50d8e 0x21ac2ad863d0f86) (w 0x207428d8adb01a2 0x2444b84fd0a42 0x222428f889b07fe 0x36c08140ad8162)) (q (w 0x20e437b841b0782 0x2b42d1888f13a6 0x15d42488893110a 0x207428d8adb07f6) (w 0x25ac3e286c70a42 0x18f43e189ed0f7a 0x2c4444851f07fe 0x204a056c009112e))))) (q (q (q (q (w 0xde448b40b18ac6 0xf0627988ae81a3 0xdae4c4896b06d5 0x11ea1ffc1b90d5d) (w 0x1aa44ca87d11502 0x44444544af8e36 0x58408888de8ab7 0x237a2d2c88b0ac7)) (q (w 0x2ff447745a78422 0x108443945c597ce 0xac0b0442194b2 0x11b4235819e8b8f) (w 0x34606888de833f 0x332a235c2c9112d 0x237a236c1d503ba 0x7644b245d58056))) (q (q (w 0x1f4220809a8bdf 0x184061814e8137 0xa6e023829a80c3 0x15b41c881b7143d) (w 0x17dc2a4456d8ad6 0x12427b83cc8be7 0xf92024c6310972 0x122288c5110a2e)) (q (w 0x87a024c00907e2 0x106c37b421f8446 0xa9c335422387b6 0x846629821087e3) (w 0x33e22b1c02b0ac5 0x68c159842102f2 0x2f5428f89770bef 0x17dc333460390de)))) (q (q (q (w 0x180c103862308d2 0x4e22fbcbd507ce 0x12d42ea85f7096a 0x44209cc5f70976) (w 0x44609c83510056 0x17de25c851f1a21 0x1fd2301c24112e5 0x24cc0bc8181154e)) (q (w 0xacc0d281e28c1b 0xb4435841118222 0x231c47c85f7104e 0x44609c811113ca) (w 0xda4296895f1945 0x17de09c83510a3e 0x147c2fb860d122d 0x12122fbc13906a2))) (q (q (w 0x44409c812d0cc2 0xce44d9460d81ba 0x198422784b901a6 0x121441081a302be) (w 0x4442fb812d0c1a 0x18ec18241118272 0x18ec0f141118222 0x1ebc0048c328273)) (q (w 0x17de61388f8889f 0x2742306c51b0f5d 0x183e22989dd025a 0x4444e8812d165d) (w 0x173c3ed854c8c4b 0x69405c860f0c4a 0x158c18284b907c6 0x1fc447a40b98222))))))) (q (q (q (q (q (q (w 0xc1665b866a8223 0x105446785a10265 0x1a2c1ab41338172 0x984464837d00be) (w 0x1bd42d081ff09d6 0x27442268bff0f8a 0xa640d18521060a 0x4cc06e88211076)) (q (w 0x2e40af8415119e 0x181402f85aa8ac7 0xd5c1ba85d10c12 0xb6438a81fc80bf) (w 0x17c1be8ca704c2 0x231c2b181c10376 0xacc040844d0abe 0x274406b85a11196))) (q (q (w 0x2ffc3e286f51076 0x68c14c8521060a 0x233c09980dd1042 0x17e05c815f082a) (w 0x81c25d802b0b4d 0x19ac2ce85cf12ee 0x2e419a86230532 0xe5c0bb405f80be)) (q (w 0xcc20afc8f90267 0x5e40af42d982f6 0x109c1a984b28663 0x186431180c30f5e) (w 0x7441ae83050a92 0x20bc40985210556 0xcc40af81810312 0x157a0afc4150532)))) (q (q (q (w 0x10543fa815f0172 0x17da0afc0b900be 0x7462c7859f1272 0xd9c3d782590e15) (w 0x32b42a485210a3e 0x35a4327865106ea 0x105414c83350cd6 0xacc0e8815f0356)) (q (w 0xe5c5db415f8172 0x25dc2e78b2f03a3 0x19ac2df83350c9e 0x24844b580b90532) (w 0x168402f863d0f7a 0x147c454425982be 0x57c2d08259060b 0x84420a835082bf))) (q (q (w 0x2e402f847702be 0x57e2e3835080bf 0x15342a185870105 0x17ec2fc8b5b003a) (w 0x251c564841116ee 0xaa40d78703091e 0x92438886db06ca 0x20e01588df0976)) (q (w 0x54004824f05b9 0x17c159808306a2 0x1232108c5c70107 0xd844024259833e) (w 0x8aa0f3c0fb03ce 0x1cac438422b8b22 0x13b4187881485bb 0x21c45fd8872861f))))) (q (q (q (q (w 0x179c31d80828663 0x2a842f382ac8107 0x20c43986330b12 0x34c16f83ec855b) (w 0xe840bc81a101fe 0x1fa422c8123185e 0x279c35581d504d6 0xbcc1e786bf0dda)) (q (w 0x5425d85890e22 0x222c15685a911ae 0x20c4398633016e 0x545a188d4802b) (w 0x20e4a784ea802b 0x17200ac0150ab5 0x1f3447e84790446 0x2bfa02ec9110b42))) (q (q (w 0x165c00041238b2a 0x6fc4d286aa8003 0x149c2928c40855b 0x5c40428cd885bf) (w 0x9dc11c436782ea 0x7b60c581ec87db 0x11e60ca81831049 0x20ca246c1951a9d)) (q (w 0x28a276c1830cfe 0x60c417403d807a 0x158e0c588128147 0x16242b1818b1201) (w 0xe2c29088568b0f 0x1c0b1800d0016 0x188c32785cf06ca 0x5e415583f1196a)))) (q (q (q (w 0x54c03042ab8b0e 0x22e20a9c3671022 0x28841588061007a 0xb1c0a98cb300ce) (w 0x52a01ec4590362 0xac4032823702d2 0x52e22c8361192e 0x187c0338a210429)) (q (w 0x21401e8cb3046e 0x18445c80ef06ce 0x32ca01ec14b08b2 0x5cc044851900ce) (w 0x522030c4590562 0x18401e8115017a 0x5e442a87f50296 0xaac0c885870b12))) (q (q (w 0xf436c88ec807b 0x28a01ec1950b12 0xf62c4803d09da 0x2c2c3ea8047187d) (w 0x18ec16a803d0cfe 0x1edc3aa406186d2 0x52633d8776822b 0x52e05b805f0efd)) (q (w 0x1e120a9c02b0ef9 0x1ddc3ad814b0cfa 0xe24186815282d3 0xfbc1fa81690f5e) (w 0x22e20a9c75b07d2 0xac3ad41698d12 0xe3415a816882e7 0x54c3aa8c0f0f0a)))))) (q (q (q (q (q (w 0x54e0b9877d0712 0x4520b4c67d0eed 0x1d6c0b487850296 0x119c09687508297) (w 0xe3c0a587af02e7 0xfd40a987530712 0x26f20a5c3ef07d2 0xe543c284b901fa)) (q (w 0xe341c586310b12 0xfa43ad83f502c6 0x54c3a983c907de 0xac00a40fd8296) (w 0x8de33e837882c7 0x61a155c52105bd 0x302c1e441878012 0xad61f388528563))) (q (q (w 0x10a11ec59f0479 0x16bc2db40438bd6 0xd9e2d8896085bf 0x3a1bcc5af16a1) (w 0x2a400b400f8252 0xd7e1af8962802f 0x88a1c5c85d0791 0x3f44c942238b36)) (q (w 0x17c08a438d8eee 0x22e43ad838d0f0a 0x1edc45c438d81fa 0xb243aa40fd81fa) (w 0x52c1c6877f01fa 0x52c2af875a81fb 0x15ac2d488b9022a 0x1d6c1c783890b92)))) (q (q (q (w 0x4564cf80fd81fa 0xe362d4814b9172 0x294456682870e0d 0x18f43e2872701d6) (w 0x13b633b80fc87e3 0x73420a86870ea9 0x15ac2b78c410462 0xe3c08a88b9034a)) (q (w 0xfd41f480fd0712 0x22e2118c38d07de 0x5a43c2438d8d0a 0x4b4118875082d3) (w 0xb34426877e8463 0x1d440df8a490eaa 0x1e0c27d878508ce 0xe3c1c480fd0012))) (q (q (w 0x8c6118875308d2 0x1ddc11884ed1171 0x1e0c127877e87d3 0x52c1f7c009059a) (w 0x30221fac3e90efa 0x2de463988bd0c96 0x15443a0876d0516 0xab413383b704a6)) (q (w 0x163c2d48751079e 0x1e0c30e845d0c8a 0x1d3c1bf800909f6 0x3f418083e90efa) (w 0xe341c483f50eaa 0x94e07e83f50eaa 0x52e12984bb0295 0x5a2129c2610d55))))) (q (q (q (q (w 0xfbc45c41698296 0xfa43be875502d2 0x52c3c280fd0d0e 0xfa45fd877c8297) (w 0x22e20b4c14b0ea6 0x52c3a9816902e6 0x3f20a5c38f0712 0x22e420a87550292)) (q (w 0x45608a80fd8296 0x27b441c843d1831 0x18120a4c63d0f86 0x2c6403a404b8096) (w 0x5ce11388e082d3 0x2454296885512b1 0x134447d4227808a 0x10434f812d03e2))) (q (q (w 0xb244d6817504aa 0x11448a828d06b6 0xcbc07c82270c72 0x1484315852d0922) (w 0x5c2113c8311102 0x1402641718a3a 0x30442e588fa800b 0xa2e2df863d0f7a)) (q (w 0x246414582291385 0xa2e022891505e2 0x1964145816b0a91 0x54c00e801900c6) (w 0x2140d0840f000a 0x22410a8295192e 0x48432984d8800b 0x140cf8be50a3a)))) (q (q (q (w 0x22c044840f042a 0x67c11a8062800b 0x54e0d8838702ae 0xa0c45e80350991) (w 0x279c0df8615050a 0x15c417988fb1906 0x238445d890d0472 0x176412c4035842e)) (q (w 0xd42df8c1111f6 0x1eec37a86a91252 0x54c31e87c50f7a 0x6c00e8019186a) (w 0x2ac20782b30022 0x24540558005009a 0x29c0458085008a 0x263434c40058342))) (q (q (w 0x661b587ce8023 0x183200dc5e112b5 0x12e40a340358a3e 0x230c2908820809b) (w 0x172c1d185728117 0x5ae1f582b482a7 0x16840b585991205 0x2140f842178976)) (q (w 0x8d60e682c8810b 0x316c65340218042 0x1c40d481430276 0x842b88c35003e) (w 0x28542bb401f9932 0x15c42ef854f182e 0x1bc11786051026 0x114c20b801f04ee)))))))) (q (q (q (q (q (q (w 0x21fc1db82170fea 0x303c46f8903049e 0x7e2e584bb0746 0x32c163831503e1) (w 0x9ec16482d306fa 0x15c430d8629186a 0x326411a81ab016e 0x18c20b806700d2)) (q (w 0x21fc2e5801f08aa 0xe8c60788df049e 0x13e200fc4bb1206 0xe8c60788df0056) (w 0x7e25d801f112e 0x29a010c2550b19 0x7a01cc0ab0072 0x314077401f82d6))) (q (q (w 0x20c44ac842c80c7 0x148467e40698a5a 0x31cc01884c880df 0x312c0e28103050a) (w 0x248435486c7037e 0x1f1437a89e70f7a 0x2ae4df8ba080e3 0x15f2077cbc905a5)) (q (w 0x31340f3413b8752 0x1044065852b15e2 0x121c2448561075a 0x18c400180fb0796) (w 0x1c0c61185a908d2 0x2f8c06280fc81f7 0x11a405540fd8d46 0xec01f8ba08157)))) (q (q (q (w 0xfe4da88ee8077 0x22520a1c2f91839 0x5ae07183bf1472 0xd94405817b1621) (w 0x71459f88c4838b 0xae430a855f11ca 0x1f143de872712d6 0x7161a680dd0c7a)) (q (w 0xd5c3d582e30fd5 0xd9440582990ba2 0x85e213868c83cf 0x209414c81e70cd5) (w 0xa644c541e7838a 0x31042848216845f 0x188c32786510952 0x239211ac6650c32))) (q (q (w 0x8d42df85c903a2 0x25ac490822f0556 0x2314261863d0f7a 0xa640e2882503ce) (w 0x23920e2c60b0c76 0x1aa414085c91896 0x19ac0e2863d0f8a 0x1f14354892705e6)) (q (w 0x168447881c50c7a 0x40c01881fc838b 0x27c4141870712ca 0xbcc557829f0476) (w 0x1aa460b87eb0f56 0x18f43e286c70dea 0x22941ad85ad1016 0x2092018c36911d2))))) (q (q (q (q (w 0x2392018c031106a 0x301c2df85c91ae6 0x18f43de80311016 0xb242d081c510ea) (w 0x1dc42e281c510ea 0x7161c888488063 0x8ac64683d3174d 0x1ed44bb41d18aa2)) (q (w 0x79e2b285a30b92 0x61440b85ad1065 0x226c2e28537031a 0xc6018867d0d12) (w 0x282a117c4290965 0x266c3e2872703ba 0x148441942358f76 0x2c2c0bc81830a92))) (q (q (w 0xac0b0833b08a6 0xc1433f80310b42 0x5840188b8d0c9e 0x18211cc5a10056) (w 0x18633f88fd025a 0x17c40bf827d0c09 0x234c11c806082ff 0x184458340618cfe)) (q (w 0x17c05b88708473 0xbcc0e242599112 0x101a0e2c977126a 0x120423083d3043e) (w 0x29dc2a881f90456 0x27b40e2888f13a6 0x1aa44b589211336 0x1f143de87bb0f86)))) (q (q (q (w 0x165444286570c7a 0x2fc4290881c843f 0x2c2c3f1817902f6 0x5844bb838505c6) (w 0x9f603080310056 0x262a141c5951615 0x207456d817b070a 0x5e42a485210a36)) (q (w 0xac0b080310506 0x2484115428380c2 0x198c1ed85bf0e82 0x10f42298adb0c9e) (w 0xc403082590506 0x16ac2ff42838b2a 0xa142df8224850b 0x274c141844d0bda))) (q (q (w 0x87c219827d111e 0x96431d88910b2a 0x7e210fc03100c2 0x14443b85bf12ce) (w 0x1aa44b58921038a 0x14631e87c50f7a 0x193c4c583051769 0x218402883350532)) (q (w 0x58410f805f016e 0xc403082590056 0x11ec11c81ea838b 0x1b1c4b5899b0206) (w 0x30ec3e287bd0f76 0xa40e641f98b2a 0x25f44d086730053 0x7362e485a30aaa)))))) (q (q (q (q (q (w 0x223c4e9859b0d4d 0xc412c81c5039a 0x172414d41cd80c2 0x10f44438548843f) (w 0x18f43e189ed07b6 0x87c44789d30b36 0x2b40e684330bd6 0x714018806104b2)) (q (w 0x10ea056c02b02c2 0x147c22683c30042 0x193c2f5898b176a 0xcd421982990c42) (w 0x2dc0f387e500a2 0x18412c80ad00be 0x5840e286350062 0xec05240218056))) (q (q (w 0x94419381ad022a 0xa142f8825d0742 0x104c4ab8521027e 0x2ddc4c181f31516) (w 0x16740a38d85040e 0x31a45d984690c76 0x8425a8129181e 0x146018802b02c2)) (q (w 0x36144c182af0a99 0x4a4234805108b6 0x8425a8c0f18d2 0x146018802b02c2) (w 0x16842ce82e30ee9 0x11dc00787e106d2 0x17c05b8021096a 0xc4015816100a2)))) (q (q (q (w 0x8622c87f6801f 0x2202028c00f0519 0x20c2030c9050106 0x20e482888104ae) (w 0x2b6482890f1875 0x716482824f1101 0x10aa0e6c1a91801 0x1c08a41e78352)) (q (w 0x1134003c00d0016 0x114c2e986048017 0x87e00784d6801b 0x8960078a9b11a5) (w 0xb2a11cca8b000d 0x3c2824251896a 0x20c407587f684af 0xb8c5df87f684bb))) (q (q (w 0x2564418837d0652 0x7741f9847304c2 0xc42968919120a 0x1f1437a872706d2) (w 0x168412b800f0c7a 0x2b3a13ec0510272 0x7e43088283876a 0x2a440b84f3144a)) (q (w 0xfc441981a306fa 0xfcc13081e10432 0x244448381dd09d6 0x894018827d0cee) (w 0x25ac3e286f50e4e 0x18f43dd899b0f7a 0x95c02881390b42 0x1bfc009869883f3))))) (q (w 0x178c10c8615050e 0xfcc15b82bd0066 0x7742758123046a 0x1bd448c890d120a) (w 0x1c9c4d887bd12d6 0x9c63d0f8a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527366406229),(2,343042014734638115482657430219157798879336),(3,14631420108),(4,2040039),(5,123709689569484),(6,1071980420131061933),(7,2072697),(8,122416283436329225825599492),(9,5111736710019457210301597969006647),(10,139104932773974),(11,62871669760841433184608308),(12,414377898989232160),(13,108203546796935026236317766),(15,8449622214986440482936),(16,1135030815182258192),(17,14228693133),(18,1135030264285618240),(19,186922815889437),(20,108313439412277),(21,2072663),(22,3837377684774584770613),(23,279253416017133590),(24,1835129),(26,9150598493086072537208),(27,15237325877750203006983),(28,7674638256168252833927),(29,9076770979996406718599),(30,100609676443681),(31,1135030264285618272),(33,8523427190833897922695),(34,138555177050236),(35,127008962437172),(36,136904298946775),(37,9298230995219213844621),(38,136904298913999),(39,16980123822),(40,1572985),(43,1032479775533247791200620224529),(45,2150158270771006118234128973406212),(46,59157542643851577104233573499552833542),(47,139103321989175),(48,9298194941127789150240),(49,614082641537667584993763958904),(52,76170628638943084720685086),(54,5071159537406802331595579984085125),(55,557138004562443329582142800022),(56,933438829992774182128528564268),(58,153933574225937),(59,918838238302544004),(64,1491011),(65,76170812957737546322747454),(66,8486285992061448626319),(69,8302039252440206442526),(73,131402243891334),(77,10035384578062824906764),(78,139103590424733),(80,9297870651718048931895),(81,1116979577060073505),(84,106115556941876),(85,74357424381469331945603206),(86,1135033558257049622),(87,562979093835128854),(88,1117010369560412188),(89,864791192537112630),(90,1139537164662710374),(91,139103321989303),(92,1139534413735321653),(93,968361341596360756),(94,86321663205428),(95,65289853518026861104382016),(96,117107988783156),(97,86321663090740),(99,117108525670452),(100,117107988668468),(101,85771907293237),(102,609134811717835086471494066354),(103,1121520017173307552),(104,136353804124257),(115,1396163717401862163),(116,1035913683048079393),(117,544992733207715857),(118,1387177408666705956),(119,65289853518007069492551733),(120,968361341193584766),(121,76473007717344430653481012),(122,8523251546600273862791),(125,5132066191571252596885660804112437),(126,75263602232841537061961848),(132,8301904114219379490868),(133,389300641935207681905832873525591345864708),(136,1603406818850963541),(137,1013428127953821748),(138,9798992004),(141,1062977070777794597),(142,1121522209618927681),(145,544992184458788919),(146,15436669071),(147,7932955736241568268423),(148,1139534415481471191),(149,1076490618170753184),(150,6778691637),(153,9334899235208362106912),(156,12214804533),(157,8449581681490282053765),(161,169333179768885),(162,1265558229099184181),(163,123709555400911),(164,557140120182560079744619814997),(165,80273342496821),(166,1013428677172764817),(169,1044961021927202980),(171,846774597487591476),(172,7181353014),(173,571987391796207645),(175,139104865665236),(176,14362288214),(177,16980582614),(178,1121513969188003924),(179,1878058225996832804),(180,544992731462811665),(181,56630687973383),(184,68010157882999076663017622),(185,1135024762164027447),(187,76471494534826902380118048),(190,47189744013587044282383003897085272081),(191,5132034006943324717971336720662672),(195,1121518367436087502),(199,262460819782265594581669265412),(207,117112150016204),(210,136904567431383),(215,12684795956),(216,12282388532),(217,56630687997974),(218,139101979811997),(225,107598382910851810972770309),(226,1135033562149388375),(227,14905446623357811671084),(228,9335083923479846879284),(229,125905155432500),(230,1013431975707943069),(231,11073994836),(232,3992318007128340062201930750295545948561506370),(233,1013428677843869853),(240,108210298305266000844955695),(241,16644489269),(242,89471357805428340108328966),(243,8301904132362797957277),(245,12544263402266236141574),(246,86871888109601),(249,123709958062285),(250,4685864854622742921247),(251,8560325204022562119839),(252,8486502189584654712953),(253,11953940565911451246596),(256,869283249305419806),(257,463926291654434864),(258,12550823988),(259,1026939476592181452),(260,463926291520200754),(262,9076784491345179041942),(263,12483698833),(264,1139536065151549495),(265,56630687998020),(266,12483674284),(267,129756265242800),(270,4575283464424686755886),(271,14363033721),(272,180328027783238),(273,12101609103439419793476),(274,14228070484),(275,5111724358125447590035734879715358),(276,106115557081140),(277,1603340847884836949),(278,1134986279256858657),(279,74356870952122223957688470),(280,9187446902900583858229),(281,1071986468787331217),(282,13909340484717530038327),(283,136347965464663),(284,1013429777422991520),(286,162734499340335),(288,767561211662715546355712180261),(289,3911142137025113022517),(290,262474118076966323544475885574),(291,30239925518358),(292,9335174025162899783893),(293,126941269622481847775969294),(294,1121514519011033236),(295,6912925751),(296,1013428127954116767),(297,162739600007221),(299,12214804534),(300,1139534415010627648),(302,76168156455435454408097847),(305,468418346409525270),(308,16644571189),(311,123160269267102),(314,1130522268155822230),(321,13208337187768711634999),(324,93695662009130803884376068),(327,842263300809064500),(328,12684927028),(329,486445391383289909),(331,959367336615452819),(334,162735841476644),(338,3481897),(339,139100905775156),(340,139100905906228),(341,1004420928095117408),(342,55529364168752),(344,186923486994517),(346,1040457422635442381),(349,765085331584311425039574933542),(351,9076811516241478590614),(354,1026937276158443573),(356,12953509940),(359,139100905914420),(360,69822679785503),(361,702644564997996597),(363,127008962355252),(364,4685887372620879618077),(365,68916630976868549806759988),(366,9298113876332685008950),(367,4021840609816753848364),(368,1139533865390080096),(369,66527433039889),(370,8560329705974398378119),(371,1008911878171107424),(372,232751467765222564116929134614),(373,1026906482652127260),(374,1013430327111753888),(375,9076770979996205637767),(378,169329153237045),(382,14905446628856040955950),(385,96716463925149484414402589),(390,136903627808964),(391,1135023664799686749),(392,1135012667737251904),(393,9335115465172194959549),(394,1135011021691519029),(395,972894631594532916),(396,139100905914525),(397,1135032464651026485),(398,139101979516980),(399,8412719718539650654308),(404,869298640253255708),(405,1139514070824812596),(408,963886880704634934),(409,1139542110049198132),(411,125358687879268),(415,16979959860),(419,144295676237479092629783422816950273032236),(424,1139547059529613432),(425,9150553421901131186296),(427,106115691282591),(430,139102919041076),(431,4989982850318530796942535959953552),(433,314468810017979611403778146310),(434,139102516387892),(435,33551455035463848864268334),(437,1878051627853119541),(438,125352714993761),(439,16980582487),(441,8707908164362255843521),(444,32946918338680239438708780),(445,139102919336093),(449,959376132037197876),(453,47834460512285),(458,125350835830836),(462,18791276561),(464,864795044049289269),(466,1787965338030366724),(467,1135044010328195137),(469,72240992360238508785410188),(470,125358017388676),(471,125358554259588),(478,16644571233),(480,562996687229157405),(482,74357129229057803783684231),(483,1026926276680589412),(484,8322211925),(485,1121518367436087431),(486,126457663250566),(487,229254952878133),(490,69219231389185426411004063),(494,1135044003617046582),(495,12839492374438441811996),(496,14942295089804420415504),(497,1139547610023682263),(498,15053020595190753755202),(502,8707732500884695056524),(504,2454434036764281294446036074676255),(505,1333132017067810864),(507,116561924366485),(508,1121518367436087446),(511,1333125420065136685),(512,69825498636373),(513,1139547610292060348),(514,8449622215536330580174),(516,15385147562957692182545),(518,1396185707164614687),(519,138552828133500),(522,16711688244),(526,1026943866785931317),(527,6510272577),(528,117659959279639),(529,4685909894469455093782),(530,76472970819351584565633077),(534,1013428127618302111),(535,1135033558458220641),(537,16979968052),(547,3468379732013882802198),(549,9187455935386055524416),(551,981897982155620454),(557,8523409190731657134287),(565,1116993320955412532),(566,74962182511230067832971303),(568,8301967182756440096913),(569,1396185707164516383),(570,1008922871542317109),(572,123155906043937),(575,16644751446),(577,180333933535317),(578,116556286443604),(581,18790932487),(582,123155771826209),(585,169328817643565),(586,562979093835128849),(590,103916332499085),(592,8560320698775009263749),(593,93093744948170093207396358),(594,968382234062151812),(595,3514711),(597,414377898385080342),(598,3800484181234002878517),(599,11400650846885726822460),(600,153935990202390),(606,1860043275114045471),(608,71633466962111496502673437),(610,126450683093057),(611,9224385467181551575197),(612,6003850765039109418190511309635588),(613,468400752075997206),(614,7637807818416556556438),(615,1387177408264028205),(616,1108012517295775942),(618,1135044003818635329),(622,886467830881751647515994398758),(629,162734633574436),(635,9076811514592278274183),(637,1121520016569286852),(640,2576128492272046993798198600974340),(641,180326819881028),(643,86871082803233),(644,12953534641),(647,188022595969055),(648,123315119551120690450546719),(660,1108009767241474203),(663,1135033558458220609),(664,572004985123102749),(666,8302007728896847519828),(668,169881459154980),(670,1013431975707664541),(672,116556621840449),(674,1783483730447704081),(681,169329153187885),(683,15436906723),(685,136903559659584),(687,139103590424628),(688,9076770979996205965462),(689,1116978477548445729),(690,139103590424753),(691,8080543201829485658269),(692,8560329707622524969126),(694,841892322710077077191563845685),(703,55529699713053),(704,7932955736241568268447),(708,16711606324),(709,15385052987366054699085),(718,1139534415213011132),(722,14362001472),(726,139101174227101),(730,136901479456832),(732,487301963811353673864000347708434151735300),(733,1139548157161881652),(734,262472305868950137102397882384),(736,13134644787616005505101),(746,139104865665144),(747,8449590689239293116622),(749,1135023662853529684),(750,869292045533159572),(754,108211478896886720404004943),(755,16980582629),(759,6247244632345318086733580237774854),(760,131407076245678),(761,72241619756712495387476128),(766,563009332753899549),(769,767615916330996509454211915814),(779,1265541735216627734),(799,1121531562515243221),(803,314468204448143535536160890897),(806,138555176222816),(810,9298267022916855414939),(820,127008962699471),(822,18791194655),(823,123709555220625),(825,1139538264443338925),(833,1031443076219510932),(840,136902150496341),(841,1787965337157812228),(842,76473745596112929493098653),(843,1914067227443822597),(845,1842008532686258180),(847,113260906021007),(848,1751958533056086060),(849,136903627808916),(850,463926291654541350),(852,3547445),(853,162734499340336),(854,130857454641328),(856,125352781979701),(857,76473265926722716393808029),(858,3481873),(860,13134550210374361849861),(861,292764214899245087),(864,3449113),(866,3514649),(867,3547417),(870,3416349),(871,4683326650489069047411050351887272877389692945),(872,3514653),(873,136905708314840),(874,3383583),(875,1040457422433992870),(877,12886392885),(878,8302034746648736022556),(883,1135044010395557953),(887,31434469665966105446055953),(888,71939646596699983966560288),(890,3547433),(892,117656133484609),(894,14942340130748496445506),(896,1842030525603495980),(897,139102919524565),(899,32038895664264827462058000),(904,1139536064547561660),(911,169328347856901),(915,3547447),(916,3252549),(918,557140121105045931358617329814),(919,9150553435095270719608),(923,106111328239668),(924,3318109),(925,67103315957858958371430554),(929,3481929),(932,1860038328989442086),(934,14610298737421724516418),(939,1603338098971418677),(947,1387177408263913501),(964,67102393593621030745907350),(973,9335174023512558411933),(974,127008962617540),(978,572013781216133151),(980,762603103169254499858438782982),(981,869299194304913553),(982,38085258972469627871150124),(983,1117012568181407864),(984,119688268305299409180672066),(991,2293911),(992,66527433195558),(995,9076811516241478590662),(996,57178967015441),(997,3416445),(1001,3383679),(1004,1139528367697477686),(1006,105563720646689),(1026,7932955736241568268438),(1039,1013431976446140573),(1045,1135030265627795540),(1051,51682885484599),(1052,180326685646928),(1054,463926291520217124),(1055,7564052382712339865754),(1056,107606942294677604379828306),(1057,1603338098971279413),(1059,4612068869479248314397),(1062,56631627276341),(1067,8191322758108935544991),(1078,869299194304897169),(1091,10805518440),(1102,32040334654437557770166290),(1105,32039670540121858879045636),(1107,136347831435361),(1109,16980123821),(1111,50583239688224),(1113,53332018757661),(1116,1116972980930379896),(1118,262474420603587145679784525828),(1126,136904097587413),(1134,66527433515063),(1141,89471284018450945624293380),(1165,1540287703718486098),(1166,12618036870511105556559),(1167,1540282755446382614),(1168,3416421),(1169,423386198426517526),(1170,571992890495254559),(1171,169328817659957),(1172,3383639),(1173,4612172453921891459101),(1174,591766774650192435390859231254),(1175,3383607),(1176,735403486688466248008510922790),(1178,1387247788820561973),(1179,1121512867729408064),(1181,1540300898462031959),(1185,423386199231823894),(1186,1540282755446104086),(1187,1139540462594072724),(1189,186923151450197),(1192,886458763716739102561779728391),(1194,1067469668241670228),(1195,16980566252),(1196,9297884160865784561694),(1198,67103315912816914783772817),(1199,9150310206077084893214),(1205,3416405),(1209,169328482099236),(1210,136904567349461),(1211,16980418748),(1212,262470492037476332793191841836),(1215,7563953288127307718796),(1216,591804858507077240831853338764),(1217,125358352932996),(1219,1139531116677685405),(1220,3416373),(1221,16980222140),(1224,126457864577158),(1226,3514709),(1228,1013430326641549469),(1229,3383655),(1235,9076816018191838306482),(1238,7932969247040450379935),(1239,571987391796215839),(1241,68010047279112320812572822),(1242,123158188253309),(1243,187473712513092),(1252,186923621195844),(1253,1531277205324840989),(1259,20871118870),(1261,136904768676053),(1262,1026944424730042468),(1264,62870636653085369849487502),(1265,1540300898461999135),(1267,162734499340326),(1268,136347764326487),(1270,3514697),(1271,124825649627337670324174870),(1272,169328347815965),(1274,12885925985),(1275,3547168),(1276,116556621946964),(1277,1117015861414043768),(1280,869298093920936096),(1281,1134976381840236629),(1282,9298230997419579277484),(1284,1026920776303419446),(1289,180333933559878),(1291,180875837481028),(1292,1139538264443338916),(1294,138546921611329),(1296,7674633752569565028492),(1297,936861435589664925),(1298,1531292598487629853),(1300,572010482681421855),(1301,1117010369560707136),(1302,1139536612960993444),(1303,1396172513494884383),(1307,105563586043937),(1312,1135012667737473121),(1321,57179973926944),(1332,55528894382112),(1333,9076811514592278274246),(1335,2576128490155799620174094440783916),(1342,314470321470415540720478142508),(1346,1121524412534521910),(1347,8302007728900270194847),(1348,1013428677844263072),(1349,123709555318944),(1352,2924576),(1356,139105000005820),(1360,1121531562716569813),(1365,6936718953624775065733),(1369,1130533264211607716),(1371,1121521664493649974),(1372,1135032458745126981),(1373,125355399684228),(1376,869299739899117598),(1380,108313439338637),(1384,13208337187768912887863),(1393,32988905898016),(1397,37480722203628425615786028),(1399,58337607564905673344139280),(1400,16979968157),(1403,1387177408264028189),(1413,8121024544),(1422,13134568226422474448964),(1434,233653200617510),(1435,154488363417638),(1436,57177826164768),(1437,129757876101284),(1439,186923755413586),(1444,18791014417),(1445,55531511914528),(1446,125351037247553),(1447,106114751381520),(1451,1819512527936503857),(1452,1044962122311065775),(1456,13208364209916567371863),(1458,13208337187768711561223),(1459,32038895664264827462000656),(1465,74357719596934553157623974),(1467,130307430326404),(1468,1477237859160735749),(1472,18791194679),(1475,74961702787801061480702072),(1477,138555311210687),(1478,16980590821),(1482,13135149190774405242948),(1488,9076770979996407218326),(1492,6936846556150277352341345514569732),(1497,123709488275604),(1503,123709957595281),(1505,16980271292),(1508,118761551708293),(1510,1860038328989499447),(1516,22817710147),(1517,16980222013),(1521,118761551274131),(1531,138555109081185),(1532,1396185707164639263),(1535,3080313),(1538,123709018079327),(1539,139104060186781),(1542,139104999710877),(1543,123709488275652),(1544,1878060425221546037),(1547,18790719505),(1548,1013431975909269661),(1553,136904768684247),(1554,74357461301979076927676551),(1555,136904768757975),(1556,123709554417745),(1558,12214345781),(1559,123709554950289),(1563,9076798001593970114583),(1575,67103352950438941372235908),(1576,423386199433150495),(1577,16979255381),(1579,32039855016569794759639046),(1583,1540300897388216351),(1587,9076870068535266394247),(1588,123709488275589),(1590,1396172513494884405),(1591,18790735889),(1592,846764701413228677),(1593,262474420603564631530274086916),(1594,153933708443665),(1598,869283245211238428),(1599,1860043276791988246),(1600,1603340847884836900),(1602,572013784303329333),(1608,8301899612812734611484),(1609,7121262956101197283358),(1610,544992735355199517),(1611,105015642783903),(1612,106115691372716),(1613,702630817612669013),(1616,1121512868400496694),(1617,123709957988512),(1619,869299194305134752),(1620,9076843046387410395302),(1622,9150598490336890331256),(1624,1013430327178428575),(1625,9150598493085333971064),(1626,123708950970527),(1631,2547734),(1632,8523220018653901873302),(1633,2809878),(1636,41210571074357361143712565876545994872),(1638,123709957578897),(1640,1116998269227999352),(1641,136347831435329),(1649,2535563671855448907461402672087084),(1652,9150598489234090483832),(1654,74961702855361653028151416),(1656,136354475253880),(1657,100063947268150),(1658,85770296107036),(1661,138546787393601),(1663,1333122671218917423),(1664,74357461319992923332534415),(1669,1116958684795887703),(1670,1116958684661604383),(1671,169335864074290),(1678,1139547607807819828),(1682,1117015861414002753),(1685,196266852524068),(1687,69824827531295),(1688,9150598488138068525151),(1690,3375126),(1694,7121262956101197553687),(1697,16980418747),(1701,16980402364),(1713,1139467887107809312),(1714,1044962121103048879),(1728,1071984268623224977),(1729,1333122668668682257),(1730,1031444175731146949),(1731,1139537711600033949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78410c82870f59 0x8d41f982b7076a 0x241c0ee84eb0246 0xce400986771222) (w 0x1c9c112808103f2 0x1eec4cd87c50dea 0x95c2d0800f0c7a 0x246405080828027)) (q (w 0x78410c83f08067 0x20cc0ee84eb07e6 0xcc33b8911120e 0x266c3e286f50e4e) (w 0x1684007863d0f76 0x87c009852104ae 0x3740b440138062 0x20540ad88308067))) (q (q (w 0x7740b0811304a2 0xc448c8905038a 0x4e40098257001e 0xfc4419408380a2) (w 0x13ac12881e10432 0x1bd44cd81610f82 0x1eec12781dd0e4e 0x18f448889070f8a)) (q (w 0x168401880830cee 0x4e009825700a2 0x21b40f382f30945 0x1fdc40a827b0107) (w 0x28606d818102f6 0x89c4d680890109 0x5d409288570c56 0x5e405088310a42)))) (q (q (q (w 0x3c0568b0b01a6 0x12440ac85a100a2 0xc400982b3043e 0x25ac5ec87c50d52) (w 0x2161128bff0f7a 0x1fe45a78083102d 0x20e06d818102f6 0x11bc4d682550e59)) (q (w 0x5d409288570c56 0x5e404188330a42 0x40c585867701a6 0x5642d08051010a) (w 0x4c159821f0922 0x1f1435486c70062 0x2ffc3de896b17b2 0x10e42f84083844a))) (q (q (w 0x21622c823313c2 0x6040bd87f7102a 0x23ec2e68b0b06ee 0xc448288310eae) (w 0x1ef449085a1001e 0x32641ac822517fe 0x20c1aa850906b6 0x205a056c0510026)) (q (w 0x6040bd87f9010a 0x23f40bc8ac10b9a 0x2b40968b0b0cee 0xd641aa8c990a12) (w 0x14401882250106 0x20e00982b30b42 0x12d454482ed0471 0x1aac0de81fa810b))))) (q (q (q (q (w 0x41c3948099053a 0xff42f2874d0b7a 0xedc49d85030442 0x27b4443808502c2) (w 0x1b1c37a89291336 0x18f43e287bb0f86 0x246445d890d120a 0x168400780310a5a)) (q (w 0x2ea204cc08308ee 0x246c30a84650e3e 0x10f42f28c05015b 0xedc281822107fa) (w 0x20c018808502c2 0x19dc4838911117e 0x24a43e286a90132 0x1f0c4f687bb1336))) (q (q (w 0x168444385a10c7a 0x4e02880130592 0x20e6588523000d 0x14840ba8bbf0121) (w 0x243445d80a11062 0x84304409981a6 0x20c428485cd0302 0x2641ad83551932)) (q (w 0x40c09c8b5905ca 0x19a43e286c70d52 0x2ffc58585a30aaa 0x87c2d088870636) (w 0x3c00980510062 0x26646e81608043 0x15a45ac82c103cd 0x582050c5a30aaa)))) (q (q (q (w 0x2ffc3e286c70cda 0xc40108887010a 0x31403641238b42 0x18a4313814b058e) (w 0x3404047808d0c42 0x79c2f581e904be 0x1b61ad8637052e 0x15540a984a100ed)) (q (w 0x6dc22c80050b46 0x1c415187f711f6 0x1b440a8c1713e2 0x243445d837d05e6) (w 0x1f1435486c7010a 0x1612002c88106b6 0x168c2aa8b3b0bea 0x7f447d81b703aa))) (q (q (w 0x141308253053a 0x220431b81231062 0x2143e280990dea 0x842d0888717fe) (w 0x4c028800f0062 0x305c22c87f8800b 0x1d1c0c089f68043 0x10f422c83d90ff2)) (q (w 0x173436b86090762 0x79c5608c990582 0x168c2aa8b590566 0x182435f802080ef) (w 0x17f427985bf06d6 0x168c03b88170612 0x87c112812d11fa 0x19dc00980510062)))))) (q (q (q (q (q (w 0x8609c85a1000a 0x144036866d1065 0x4e400286770026 0x2ffc3e286c702c2) (w 0x1de0188021010a 0x67c003865502e1 0x11c42d1855502a6 0x1fe413f88fd01a6)) (q (w 0x1c40818ac11066 0x325460b8af713e2 0x1b1c3548077102e 0x73c0b08bff0f8a) (w 0xc40108477010a 0x244445f8051001e 0xacc2d080050cee 0x1600981390c6e))) (q (q (w 0x75436387bf058d 0xa545ff87c10f8a 0x98413b85091932 0x18dc2d08051000a) (w 0x168444380130272 0x162c0e088a2800b 0x122c23e81670446 0x24342d08ab91072)) (q (w 0x5ca010c96b11f6 0x841124071801e 0x27b43e286c70f7a 0x1c4042863d0f86) (w 0x168400782c904ae 0x8602880050062 0x20c403bc0dd0205 0xb5c194837d06ae)))) (q (q (q (w 0x5ec22c8068811b 0x2341718b0b0fee 0x1b1c00983690042 0x95c038863d0f8a) (w 0xc42d0800f0592 0x1ba010c051000a 0x205408b810301a6 0x14243fb825d05c6)) (q (w 0x1b1c010827b04ee 0x95c038863d0f8a 0x142d080310592 0xb22010c00f00a2) (w 0x95a034c051000a 0x20543fb80690066 0x840d481ab12b2 0x1441b4800f0a5a))) (q (q (w 0x23f2007c5a10062 0x14841ab82d70292 0x21411280771066 0x1f1436382570026) (w 0x3c33b82c90c7a 0x14400280310b42 0xce5c081608043 0x205c054837d0042)) (q (w 0x18f43e286c704ae 0x168400786770592 0x15ba010c051000a 0xb5c1c88aef0522) (w 0x12040bd85a30aaa 0xb8c585848b00ba 0x95c33b801309e6 0x24844b587c50d8e))))) (q (q (q (q (w 0x18f43e189ed0f7a 0x14400285a1001e 0x234c04280328027 0x1b1c12b80210026) (w 0x19dc164863d0f8a 0x1401885a1001e 0x3c4037401380a2 0xa3c06380c3043e)) (q (w 0xa740db8509022e 0x18f43e286f504c2 0x16845a780eb1066 0x1416482570062) (w 0x19dc028801304ee 0xb8c40b4021801e 0x16840098b4f0042 0x4e007867700a2))) (q (q (w 0x20cc3fc80eb0e6d 0x19dc00981a30356 0xc400285a1001e 0x9540f8400580a2) (w 0x30c5558156801f 0x8610289a68027 0x133a007c041001d 0x3dc1e240318502)) (q (w 0x10664d88d28067 0x149c09e897f000d 0xd84044895d02da 0x66407c8319065a) (w 0x45c2664051930e 0x261c0da8ca7000e 0xef202ec19b064a 0x1a04020406986d2)))) (q (q (q (w 0xb4c06580aa8083 0x1c62f886ac80df 0x1eba03bc68719f5 0x210a044c669056a) (w 0xf52046c1bf1a56 0x22447c408f8a4e 0x2426240898b3e 0x262c48c409980d2)) (q (w 0xeb447e808d05e6 0x2f244ed83910b52 0x234c234830d096e 0x15aa062c6810157) (w 0x2e343108a190052 0x3ae07d80fc8053 0x26434380c500d1 0x3ae25b80ea818b))) (q (q (w 0x12dc3518bc900dd 0x18c4004806f88d2 0x1944339821481f7 0x16a45c683a10c42) (w 0x3f607d88c70806 0x2407e806f11a1 0x1724014406f8c62 0x82c5a680298b52)) (q (w 0x2d5c67f40fd95e2 0xf641da86fd12f2 0x1d0c17a85530a66 0x1afc3618989054a) (w 0x24340ca8599020e 0x139426d80fd1176 0x31423b8041025a 0x10634380690132))))))) (q (q (q (q (q (q (w 0x2ecc042813f0b39 0x31647288c70133 0xe441d68bdb0119 0x11a418684b71792) (w 0x3f6578820b0052 0x7cc0c886470115 0x13429a80070fce 0x231417e80490972)) (q (w 0x2ac2c980fd1196 0x6fc11d86570922 0x2bc41058029018a 0x2ae05a88e68117) (w 0xf7c39c80090116 0x22e09780410cae 0x19ec47881a511f9 0x69c6c187ee816b))) (q (q (w 0x309c04282a50b1e 0x23415188e70e32 0xc341c880b5037e 0x19342a083010012) (w 0x22e020808b016b 0x82c091c0290839 0x51407f413995e2 0xc1e6827501a6)) (q (w 0x50420b8391075e 0x198c179854d02f2 0x1c2e7898b08a6 0x69425c804d07c6) (w 0xe00484770272 0x17fa045c08b0082 0x19c2e58a210be2 0xe9a09cc19908ae)))) (q (q (q (w 0x1f2209ec0410116 0x23f43fc8593037e 0x1c0a6867b120e 0x240d2804d0092) (w 0x104045864d0972 0x194424e408b827a 0xe4433183a1082e 0x2342e784531316)) (q (w 0xf8c026806f000e 0x3ec40382ff06d2 0x3ec24288c500df 0x4f607d85410c9a) (w 0x198c2d486210ce5 0x48c09685d111ca 0x202c279864d027f 0x17c4107800c8283))) (q (q (w 0xe840bf8651042a 0x173c229898b0cc6 0xf8c004804d000e 0x5041b4864d001b) (w 0x5042798cf48283 0x1060458041027a 0x67429e8ca3000d 0xda4134408b8a42)) (q (w 0x4a40a38006827b 0x10409e414183e6 0x3be07784888083 0x51644480eb0db5) (w 0x16fc242829312a9 0xb34603869510e2 0x16a40208657028a 0x3ec40341499846))))) (q (q (q (q (w 0xb4441341498292 0x6d418f414b90ee 0xb34096880d0296 0x1040a48477058a) (w 0x29a20a4cc230b52 0x231c438818d0502 0x13a4091415b918a 0xb1416688ab02b6)) (q (w 0x16a40a4812f01f6 0x92091c0411846 0x12b447d4025859a 0x21d20a4c881120a) (w 0x19e447388e5095a 0x3dc5d083b10292 0x9436983ad04de 0x3ec5f183910462))) (q (q (w 0x24234830d1792 0x48c020882b0c62 0x22342738898804b 0xc6c273841c81ef) (w 0x9423b86d30293 0xb12012c6310246 0x200c578820b0052 0x48e446888909d2)) (q (w 0x10a421a86430c0d 0x9c40da837b000e 0x13a4175415b809e 0x16640c68d6282c3) (w 0x58424288c7100e 0x22ac25b802902b6 0x5a609f88c482b7 0x12dc020812302b6)))) (q (q (q (w 0x3dc444415b804a 0x5b625b85da81ef 0x8b4205811b00c1 0x1c2e5813906e6) (w 0x28a441885250a4e 0xc6c2d482cd05ba 0x24187816d09ce 0x14e44b94061896e)) (q (w 0xdcc2058573036e 0x209415585270b96 0x16a4166887505a2 0x239c462812d11ca) (w 0x56c07b800900c2 0x960208025096e 0x12144638c851941 0x16b4096814a80c3))) (q (q (w 0x46e4558029059a 0x18408d8161027d 0x10409188ab0052 0xaea030c025119a) (w 0x98459a411b83ba 0x48e120837d0e46 0xa84179819b03ee 0x46c14f85991062)) (q (w 0x24141408a2903ba 0xc3c27382dd121a 0xbcc091413f8102 0x80449382a103ee) (w 0xb4408d880b104a 0x1664279828103ba 0x23a4473864d10ea 0x16a41668081027e)))))) (q (q (q (q (q (w 0x3dc41581490012 0x10401288cd00c2 0x1861838492804b 0x4b446980fd01f5) (w 0x241c455802911fa 0x3de02080091136 0xb207eca911085 0x241c44188fd0aa2)) (q (w 0x2436989db0b1e 0xb34318830d0722 0x280c469402d896e 0x10407b889b005a) (w 0x9601288f1004a 0x412016c09d112d 0x1b1c2148427186e 0x32042d5878f0c0e))) (q (q (w 0x361c5b9409d8aea 0x6142f6809d1206 0x6d4284882f0f5e 0x18e4234804f0b5a) (w 0x16fc1928d4b06f6 0x23e46068651180e 0x23b401688f9037e 0xc4a016c041112e)) (q (w 0x36142528217045e 0x2e3449a864f0752 0x11a44bb85c90aca 0x41c35f89890c72) (w 0x358a027c041112e 0x13c47c809d8b3e 0x23b40168813031a 0x85c259402d804a)))) (q (q (q (w 0xea46c2808f06a6 0x2e3449a89570c9e 0x13e23485c90aca 0xb6012802d03c5) (w 0xba44c48131053d 0x2fe406e834d0e42 0x4b447c408f8502 0x13a4409832512ee)) (q (w 0x225c476802d119e 0x2452016c041004a 0x245c012802d13f6 0x2dc43f4025804a) (w 0x147c202402d80be 0x49425940f78a36 0x131c08c861902de 0xe641ed412388de))) (q (q (w 0x3bc0658c4e8263 0x32e2348bc90912 0x16ac0df84c106e5 0x32c07b853f11f2) (w 0x204c01689151206 0x3be25a8147010a 0x1a5a065c4b50195 0x36c26480550736)) (q (w 0x1bb438c80ff01aa 0x6fc1e787670d7e 0x3dc047808911f2 0x15d406584fd0a36) (w 0x5e448b87f501de 0x2143378147105e 0xc2446784b504a2 0x245445b881309e6))))) (q (q (q (q (w 0x940208897005a 0x46439d81e28113 0x29f41a7824a811f 0x9941d284ca8197) (w 0xed43d8897903b2 0x1840a1813107b2 0x1afc36189890e86 0x23c4178181020e)) (q (w 0x10f422687f50f5e 0x24240e68c19199a 0x233c27784df116e 0x245404481a9010a) (w 0x10444b8599005a 0x1fc01b40d5804a 0xed40de8c7301b6 0x338c571829f0f52))) (q (q (w 0x29f433a834f0cba 0x26243e980610286 0x242408386bf0d7a 0x192427784df116e) (w 0x19c1d585f0806f 0x6043fa823304f6 0x20bc22985cb006e 0x147c2908035122e)) (q (w 0x245448180d509fa 0x233c09688f9005a 0x225c04481a9010a 0x15b201bc0250082) (w 0x26244b582150b9a 0x41c5ac86bf0ace 0x20bc168818110fe 0x33343d787f5011e)))) (q (q (q (w 0x245c2aa85a3039a 0x233c09688f90cd2 0x15b203fc1a9010a 0x41c35f898912d6) (w 0x182413d87f50302 0xd441784530b96 0x168c2aa807f0a42 0x233c09688f9006e)) (q (w 0x225c04481a9010a 0x2a1201bc0250082 0x2dc32282590d22 0x1fe25c863100be) (w 0x231c18481bf15c5 0x1140bc81a5100e 0x6a407d804100fe 0x12400384530a9a))) (q (q (w 0xdc01284b9009a 0x22427982ea8113 0x6a407d807f008a 0x114c2a681a50082) (w 0x12e40268049000e 0xb12044c025006e 0x262c2e7800d0d66 0x1c229854d034a)) (q (w 0x2de25c804d0092 0xc341c8865d0119 0xb140048891111e 0x69404480b7008a) (w 0x960208025006e 0xde23184611139 0x62020ccf11229 0x8340034089831a)))))))) (q (q (q (q (q (q (q (w 0xd6c07c805c811b 0x2624027405d83c6 0x21fa027c1070d7e 0x9fc14081d5135a) (w 0x13c47c8a6913ce 0x13e08386c3054a 0x4dc0de810f00b5 0x27c43668ae3026a)) (q (w 0x16e08386bf1312 0x304411e821d0d55 0xbdc4bb88f90b3e 0x10fc224805b05e6) (w 0x20bc285853b0886 0x24240128917009e 0x1b0c15286bf116e 0x63408386c70f02))) (q (q (w 0x343c516404f8cae 0x23e41c882f30c2a 0x4b4459836b08f6 0x2624012804f119e) (w 0x63408386bf12d6 0x23b4409889717ee 0x151404f404f827a 0x15407f83a502aa)) (q (w 0x61404e405b821a 0x1744bb882f11f2 0x225c02788ed064a 0x10647680690082) (w 0x12d41768cad0a99 0x285c098404f8356 0x31bc3fa405d8732 0x18ac0078804813b)))) (q (q (q (w 0xdaa007c12510ae 0x31cc0fe409f85e6 0x29c049823281ab 0x145c08540398072) (w 0x16416f8379069e 0x50c32f810f00aa 0x1b5409a813700c2 0x1af436689890f96)) (q (w 0x192418480ff0d7e 0x34c07b82be80ab 0x2424012855900aa 0x18e40168915116e) (w 0x5e4128882f03c6 0x6a4409804f0fea 0x1560208897010a 0x4d409b809700b5))) (q (q (w 0x1c6c35a86c50da2 0x6fc15687670e32 0x15448b40598612 0x1fd4409805911f2) (w 0x13c41781790352 0x24240128251010a 0x225c0168915116e 0x116421640558082)) (q (w 0x5e40bd87f5105e 0xdac35f8107182e 0xb448a80250612 0x1544678041112e) (w 0x1ebc334800e80b3 0x3e4047853d02ea 0x23e40f1852106b6 0x6a402a88cf025a))))) (q (q (q (q (w 0x10444b80591026 0x163c5098c1880b7 0x12cc2e683b10ae6 0x18e41be82c31932) (w 0x77c065408f8352 0x228c4bc890300f2 0x159c3d784190cd2 0x23c130850904e2)) (q (w 0x117445b8909039a 0x1e4065408f88c2 0x228c4bc8261117a 0x168c04d837d1206) (w 0x288c2b980531932 0xd422985cb082e 0x118415081b7011e 0x11ec179861508c6))) (q (q (w 0x1ad43a180610286 0xe4c4c4896b06d6 0x1b0c36083910732 0x60404e88af0d7e) (w 0x22dc4848025012a 0x23e40f1802d122a 0x6a402a88cf025a 0x10444b80591026)) (q (w 0xe2029c05b105e 0x11640d485cb00ce 0xd4666403984f6 0x225c02987f50072) (w 0x233c09688f90082 0x16c02c881300aa 0x3dc0a04035922e 0x644674039896a)))) (q (q (q (w 0xd609e80348083 0x228a007c00f02e9 0x18444a8857b076a 0x12044e583990726) (w 0x1c843c9871b132a 0x14e140836b124e 0x1402007c0f9001d 0xf6429d84630776)) (q (w 0x25ac3a1878108f6 0xe4c35f86c30d8e 0x15602e88af020e 0x11ec0f5861116c9) (w 0x1af421f896b1336 0x41c02a83d10d7e 0x26dc2404055915e 0x11ec01b83d880b3))) (q (q (w 0x1afc361896b0e86 0x774301403780b2 0x7aa02cc6a90e4e 0x1e6426e405b81c2) (w 0x17602c81dd0ed2 0x19e17f818b0031 0x50c38f80d7031d 0x46c12385e30062)) (q (w 0xc614081dd00ba 0x20447a805d118d 0x3a453440798566 0x23c34a842e811f) (w 0x16a4004890711e6 0x1a5407d408f8502 0x213401a88fb0127 0x25c426836c812f)))))) (q (q (q (q (q (w 0x23e01a85a9011e 0x24479812d1191 0x1da42f0805a812f 0x231c02c8079048e) (w 0x20414088f511fa 0x234a02dc1dd0566 0x16c03cc12d190a 0x94047809700b7)) (q (w 0x23e01a85a90b1e 0xf72049c0930069 0x220c049809b8cf2 0x23c01a85a9059a) (w 0x31cc15289e68127 0x29a41cd821b0d86 0x3f45718b39020e 0x4b4650409d837e))) (q (q (w 0x23c04980a7956e 0x203a047c0350b52 0x100c17983250112 0x241c21780091192) (w 0xc8c01440898012 0x24e4ed88d10806 0x1642f0876903d5 0x1664159808100ba)) (q (w 0x774140824701c2 0x100c04f879280b3 0x16c42d9890d0af2 0xc94029881680bb) (w 0x16448c840305e6 0x7742cc809300ba 0x1c32029c9db0112 0x8fc13681bd0022)))) (q (q (q (w 0x13ac0fe899507fe 0x1c6c2578c6d073a 0x249c39086bf0dda 0x1664159808106d6) (w 0x774140824701c2 0x112401b839c80bb 0x17417987ab0ff2 0x19e4488883303ee)) (q (w 0x91c06e805313f2 0x7742cc82810012 0x16a01bc9db0112 0x276c01b80970b32) (w 0x20043cd809a806f 0x21c42cc8055031a 0xb3404088791106 0xdc0ac80a70012))) (q (q (w 0x94248808f13b6 0x32144784037806a 0x6a407d405391ca 0x14c43a405b810a) (w 0x24166805b11ce 0x23f401888c680b7 0x20403f804511ea 0x25c159805300f2)) (q (w 0x14e23a88e48063 0x163c018c031014d 0x21d202dc5a900b6 0x23c447488c500b2) (w 0x240d282cd11ce 0x25c2cc803080bb 0xdc02d89db00ba 0x272018c035004a))))) (q (q (q (q (w 0x16644498885146e 0xdc0a28310806f 0x24448889b111e 0xd423b80310a5a) (w 0x100a01bc03512ea 0x20743f1831100a2 0x21ac0c28193146e 0xb14444805900aa)) (q (w 0x224c4428025006e 0xc4448889b0b32 0x49a01bc0350012 0xbbc13f862d1716) (w 0x13ec1c880bf0412 0x11a436d80b701f6 0x6942ab888f058a 0xdc225888d0092))) (q (q (w 0x2424880311122 0x22ba018c0350c62 0x6446940378732 0x65420182f30d02) (w 0x5a200cc07712ea 0x26d43264051834a 0x25d400c88f100a2 0xc200cc1a506d2)) (q (w 0x3ac50e40518d02 0x21342bf8883102e 0x24028890711fa 0x14b401280350032) (w 0x1ac446940558062 0x6402a805100b3 0x14601280350062 0x23cc055857f101d)))) (q (q (q (w 0x2394062806e80ab 0x202a02dc65708ee 0x1ba02ec03501d6 0x15fc02e806f8132) (w 0x11dc004805500b6 0xd41b486db0cae 0x1ba02dc03509aa 0x16a02ec4770cae)) (q (w 0xc401280350032 0x2d401a405b80a2 0x23c402e80fb08ee 0xd4004805b120e) (w 0x203202dc0510062 0xe46380670006 0xd144c582f30ddd 0x1f9c4108507000e))) (q (q (w 0x201c29a81d3028e 0x174097800c80bb 0x163c00181bf025a 0x14c25c8049184e) (w 0x16426a801906d2 0xd400c805100b6 0x1eba001c031004a 0x1a0a006c5d7003e)) (q (w 0x27a446f4019803e 0x185463f40258006 0x248c46f40318d7a 0x204c0c68d0b0006) (w 0x237c01685ad11da 0x2e1a01ac8970006 0x40a028c3e7089a 0xc46f80af0062))))))) (q (q (q (q (q (q (w 0xf642228a7c8063 0x1d0c0a180611276 0x1b0c4c4892913de 0xedc08186bf0d7a) (w 0x154449640538b32 0x7c47c85ab140a 0x1b745c3854d09fa 0x166440983b702a2)) (q (w 0x14c3fa405b9206 0x240c00188df116e 0xc8402d4053922a 0x14c13d84590f56) (w 0x21fc1ad80311026 0x14e12788de8063 0x23b44af80310006 0x54444b8917046e))) (q (q (w 0x240c1db8035122a 0x342018c00311be 0x116430440358006 0x2cec095858280b7) (w 0x23e41d885a30aaa 0x6dc0df849909fa 0x2bdc3b38615128a 0xc46f802b122a)) (q (w 0x1af449486bf1312 0x144031835e80bb 0x1b413d85090bba 0x40a031c6370006) (w 0x18dc031881300ba 0xd4476895f03c6 0xc60a888970062 0xf242738423122d)))) (q (q (q (w 0x247a02ec00311be 0x40c35e89291a62 0x233c02e88ed12be 0xc0a888df0062) (w 0x45c266835e8063 0x66c1ad827b0a12 0x6e44cd85b880bb 0x2b8c35e8613037a)) (q (w 0x16640c48c17092a 0xc54038406d8612 0x7c13d87ab0b56 0x11c45df866f1966) (w 0x22dc409806d0fea 0xedc01689151212 0x1b600188df1206 0x2b2037c1cd1991))) (q (q (w 0x1aa4494899b0036 0x16fc2ae878f0f0e 0x16ac2a881bf06e6 0x114c545801f11f2) (w 0x13f4659891707f6 0x1664036805100de 0x242445b8903076e 0x32ca00dc00311be)) (q (w 0x2442d1817502a6 0x6fc07a8cc111f2 0x1254571827f036e 0x1b618487f50312) (w 0x1ba41ed83b307c1 0x13240f2839b16f2 0x1d9c38c82a50e86 0x7c47c81bf0b3e))))) (q (q (q (q (w 0x2efc3378cb307f6 0x204c65a806d012a 0x245400d857500c6 0xd4476895f005a) (w 0x38c0698151116e 0x39443f835b01b2 0x225c00188df0062 0x13fc62b85028037)) (q (w 0x24a43a1891b123a 0x2424158875f0eca 0x237c22f80d901c6 0x17bc2bd40638006) (w 0x1da430987930d52 0x13cc013884706d6 0x9e1e4845f0612 0x9c4098ced00dd))) (q (q (w 0x23b44af89b30b32 0x22dc48183b700c6 0x38c06981511212 0xc4072887f06b6) (w 0x12fc467889711be 0x16a031c0030036 0x16fc0c487f504f6 0xc24279892b0082)) (q (w 0x237c46783c908be 0x1740f340418006 0x100447680411026 0x168c2aa891716b2) (w 0x18c31b812d11f2 0x21fc1ad801b119e 0x237c01880d301ca 0x79a00dc8970006)))) (q (q (q (w 0x2f3469a40319aca 0x10628a80df069a 0x20bc06f8cc313c5 0x245c00188df0036) (w 0x3434223405b9206 0x20bc06f817b0612 0x245400188df0036 0x225c01a88ed005a)) (q (w 0x23e42cf85c080bb 0x1c7c5d486110142 0x24a44a2850f092e 0xec41d989891242) (w 0x41449186bf0d7a 0x245406f8909116e 0x225c01a88ed005a 0x174409805b03c6))) (q (q (w 0x6c41789170a2a 0x3262031c00311be 0x168c01886090b9a 0xee426782448063) (w 0x126c4a289e7047a 0x262449482a501da 0x6fc35f86bd0d86 0xc447c810300db)) (q (w 0x18c0c087f508b2 0x37c48489170a2a 0xc46f801b105e 0xd4476802d122a) (w 0x15d40f182b3112e 0xc602e881300b6 0x23e422e84d10019 0x1b44a183b1119e)))))) (q (q (q (q (q (w 0x31d428a892318a2 0x1fd448b85670302 0xc413d850904e2 0x15d431b805d1026) (w 0x24240f182b300b6 0x237c00d882f01be 0x23b401689150006 0x9200dc897006a)) (q (w 0x6e48b801b0cf6 0x9628483750f11 0xc644b867b13d1 0xd600480e510f1) (w 0x238202dc1bd15c5 0x93c483405d802a 0x2244166887880c7 0x30a4491406d8012))) (q (q (w 0x19ec02e406f84c6 0x6c001855a80e3 0x1e6545808280ef 0xc00d807100ed) (w 0x1a038c00311c6 0x35414f40778272 0x1b0c0dc8989054a 0x2d243e4805b0d7e)) (q (w 0x16e2cc819104d6 0x1fe00d800302c5 0x135203cc0790a8d 0x22ac014408980fe) (w 0xc0b181c48053 0x19e4038801b0012 0x224405c8878811f 0x24600d800911ce)))) (q (q (q (w 0x1f6425d80290849 0x244127886b10ea 0xa6038801b0006 0x12ec5458083103d) (w 0x232463e8829101e 0xa041218041015e 0x239c4488879006a 0x23c01481c511fe)) (q (w 0xd600d800900e2 0x10f425d8c930a95 0x98c43884fd0a2a 0xedc2cc81b31246) (w 0x1e2020c24f10ea 0x17943d840798976 0x25ac494899b1296 0xe6435f86bd0d26))) (q (q (w 0x21c4109810714a6 0x38c69e842100f2 0x204001804101b2 0x21d443d83b70b32) (w 0x10600d8071049e 0x206c0c08c2f0fc1 0x20e0bc84bb00f2 0x252c1ec84410f61)) (q (w 0x1db43b7896b0e86 0x65c1b1891b0123 0xe6401386930dbe 0x84c697816b01b2) (w 0x20c438845f0366 0x21ac43d88750082 0xd42cc824f076e 0x1c40408029038a))))) (q (q (q (q (w 0x30b4047801b0012 0x6c00489068053 0x220a020c029006b 0xa40388041049e) (w 0xa4159806c8053 0x1b634080418036 0x14ba041c19d00f1 0x239c55085a900aa)) (q (w 0x18cc004804100da 0x6a02ac01b0052 0xc44036c029059a 0x166404e407f80fe) (w 0x1f72047c893110a 0x23c0bc8079185e 0x2a8425d85a9111e 0x18cc03f806d111a))) (q (q (w 0x15602a801b0052 0x1802036c457000d 0x9e42e680651302 0x22400d40658416) (w 0x15602a80798d02 0xb8203fc68100fd 0x2d82044cc5304b2 0x179453e83e50b66)) (q (w 0x266c0a180611276 0x1afc35e89891252 0xedc2cc8a53020e 0x246c048819680c3) (w 0xedc2cc8363004e 0x18434986df01be 0x117c0b583990d36 0x84c1c981b301b2)))) (q (q (q (w 0x24dc10985b50702 0x103c014801b0082 0xc038807f0112 0x226a013c07900aa) (w 0x6c0138029059a 0x1560bd88028083 0x10201ac0270069 0x23c2030c071083e)) (q (w 0x18cc46988fd0c7e 0x184013801b0052 0x37c0c1806e80f3 0x205c25d80831066) (w 0x1e42bf816511e2 0x9c014801b0006 0xedc2cc80610082 0x19a001c071006a))) (q (q (w 0x11c403b406189e6 0x11640328999192e 0x16c2d4819d0ff2 0x16447888171066) (w 0xa400d80091222 0x1a1c1808477004e 0x37c06980410792 0x1c410983810366)) (q (w 0xc1e48061006a 0xca001c04100e2 0x14001401b8a4e 0x9e4c3808a8007) (w 0x502014c2b5000d 0x114c0054035896a 0xae01588ee8017 0x203a007c521001d))))))))) (q (q (q (q (q (q (q (w 0x1602020c9050156 0xc0104059992e 0x144ba89148043 0x186064813a80b7) (w 0x141de803911d9 0x157a01cc97500b6 0xe402d80658006 0x1448a85d50073)) (q (w 0x242c481c480b7 0xc01c805b00ba 0x16c01c816280bb 0x16e33d803980ba) (w 0xa6291851d0051 0x17600181cb0941 0xaf415c81d7038d 0x186001806080cf))) (q (q (w 0x1be0028cd30071 0x1c600288a70071 0x2144178179135d 0x19ec44b81dd04a2) (w 0x1c44768039122e 0x29aa03bc00511be 0x3424484f70706 0x1dc481863508b6)) (q (w 0x11a403888ed096a 0x36001800511be 0x181c26985e9000d 0x1cc13d8459199a) (w 0x2a40d48109029e 0x168c02e806f112e 0x93c481855505ae 0x1c44768019001a)))) (q (q (q (w 0x6600180c7000a 0x22e410a85090085 0x1ebc26c811f0242 0xa42aa85a300ba) (w 0x187430c82d706ae 0x5c3d540298006 0x2a2a00bc7f508b2 0xec4236401f803e)) (q (w 0x1bc433889230e92 0x814066404381ca 0x8540cf87af0052 0x15542f585e90452) (w 0xa600182d706ae 0x62403a80430d79 0x5c127890301ca 0xd5c33c88ed0052))) (q (q (w 0x225c16b8531105e 0x6440985a30cf6 0xe4006824f1206 0x257c00f8003000a) (w 0x19ec33c88ed0a62 0x3400c88130072 0x360028917000a 0x20437e834700cd)) (q (w 0xc16440178566 0x21fc037846a8033 0x360018005001a 0x20cc07885610119) (w 0x6540ee81530d76 0x23c44418907039e 0x2423b81a50b52 0x12dc030863108d2))))) (q (q (q (q (w 0xe200fc05b001a 0x3200fc01f0df2 0x7e00f85a512ea 0x16c006800900c5) (w 0x33cc01c4029803e 0x105444840298052 0xc0068009049e 0x21aa00fc029003e)) (q (w 0x34014801f082a 0x1624006401f8006 0x1622006c003003e 0x12ac30b401f8006) (w 0x1945fb40298202 0xe60028069112e 0x105408e8d1d1131 0x1052021c0390006))) (q (q (w 0x27d4021405b8006 0x233a01cc03900b6 0xc0ab4043800a 0x18600180c680bb) (w 0x6ba032c0030181 0xc06440678006 0x1be00181b080d3 0xaa2038c003054d)) (q (w 0xc11440738006 0x1e600182ce80ef 0x2ea03fc003062d 0xc16d40838006) (w 0x22e00185ba8113 0xcaa046c0030639 0xc199408f8006 0x24e00183948123)))) (q (q (q (w 0xcfa04ac0030211 0xc1ae40978006 0x27600183648137 0xe0a04fc0031a39) (w 0xc47540a18006 0x2ae0018432814f 0x3ca056c0030225 0xc0e440af8006)) (q (w 0x11e0018046816b 0x2f205bc00305ad 0xc05440b98006 0x2ee00180c28153) (w 0x4a01ec0030079 0x1447640038006 0x2f600289168027 0x16146338a0103dd))) (q (q (w 0x16c2f3803e817f 0xfe01c800511da 0x30641284790d75 0xfe01c803f11e1) (w 0xb5205dc0bb0229 0x30e1b4803f034a 0x34207816306a1 0x31606180050cf6)) (q (w 0x245c004806311c5 0x18e0618005018a 0x77406e8cbf08e5 0x48c02887ae8187) (w 0x14f40d282bd01a6 0xcc3d740c58a42 0x45430d8627098e 0x8c03585711566)))))) (q (q (q (q (q (w 0xdf41ab85cd07da 0x13ac0fe81b704c2 0x6942cc81dd001a 0x148429e80830152) (w 0xdf43df80248047 0x24bc36280c50672 0x2a401186eb0de6 0x8e29081dd0aea)) (q (w 0x7f40c481e116cd 0x1bd44cd810709d6 0x28943b4875f0d8e 0x242415b8615050e) (w 0x29a012c59903ba 0x122c1cc80110dc6 0x25ac15286c50902 0x4639087230e4a))) (q (q (w 0x1b840c48037014d 0x7f410c86a10e0e 0xce2cc81dd09d6 0x122c308828303d5) (w 0x25ac4cd86c5144a 0xcc37686eb0de6 0x4401283490696 0x257c011881309e6)) (q (w 0x7742cc80c3105e 0x242401c80810ab2 0x18c44b805f122a 0x6940068005119e) (w 0x127c2944011807e 0x1e740e6854d107e 0x854010844f08a6 0x2a40d480bf0bd6)))) (q (q (q (w 0x19a42d180b70aaa 0x860d289030c6a 0x32a42c280770be5 0x240c31a85a30aaa) (w 0x34c0144023834a 0x1fd434f818902ea 0xd5c01181d5177e 0xb64417895f0a42)) (q (w 0x19a4010881309e6 0xe40088903016e 0x18c44b805f122a 0x6940068005119e) (w 0x6940028917007e 0x93c4454011807e 0x8402d80528043 0x860318011000a))) (q (q (w 0x8e44880091455 0x1fd42ef84591b01 0x1af43eb8c750cea 0x145462f8bcd094e) (w 0x20ba012c0e5069a 0x2c40d4802519d2 0x240c22f838b0b46 0x103c32488df097e)) (q (w 0x16c006848500be 0x1400680210046 0x9601f80630022 0x84011805b122d) (w 0x18c0088005004a 0x1443f4011801a 0xe40088875034a 0x8e02d886a8043))))) (q (q (q (q (w 0xcc4440887f0cf6 0x4400680210fb2 0x2452008c0111106 0x16c46740218c9a) (w 0x16c48140259112 0x2cdc5a440299122 0x2f40028d248067 0x3e64b800e806f)) (q (w 0x17b4057872f058d 0x1884327809104b6 0x1bc5c689770156 0x116430280110c72) (w 0x1724130826b0fea 0xfe1fb8ab28073 0x6dc4c58a9900ba 0xe41b881ff05e6))) (q (q (w 0x1724037800d068a 0xa9402389030b32 0x41c36287330d86 0x3a01cc011007a) (w 0x25dc3fa80730342 0x3e008804704d6 0x2d4045898b007d 0x6dc02c820b00e6)) (q (w 0x3c0fe81ff03aa 0x1b0c1528039105e 0x17246a181070b32 0x340028903122a) (w 0x4401e804700de 0x3e33d80bd006e 0xde052845100d9 0x3e002800f122d)))) (q (q (q (w 0x3e007801f0021 0x11c4838001122d 0x600680430022 0x3c006815f081d) (w 0x423f400d8cf6 0x4400f800f001a 0x1400c88968003 0x4400f80010022)) (q (w 0x19403481148003 0x3e05c80ba801b 0x461cf89c90d71 0xe618582fb0e01) (w 0x266c3a1859103a1 0x1404988ec807b 0x4049403f8002 0x11a425b807e8087))) (q (q (w 0x10c1734047807e 0x23c00d800e80b3 0x3040db80711786 0x2340038397107a) (w 0x77402c88ef0136 0x239c318801f10ea 0x11c462803f0012 0x4021888d11ca)) (q (w 0x173c033866a8037 0x12dc1fc82ab0912 0xed4575404788d2 0x8ac0dd84e109e2) (w 0x2a4441e88af0d4a 0x202c45288e5072e 0x231202cc00103ba 0xbc0698059008e))))))) (q (q (q (q (q (q (w 0x77433d88ef0182 0xfc00488e70682 0x10c446801b091a 0x1384278803c8037) (w 0xf645786bd0d86 0x10c00d801f10e9 0x6e01f805b007e 0x400d809311a9)) (q (w 0x6a01fc2370037 0x19e401f8a4106de 0x10c02d803e8087 0x10e0008336807f) (w 0x26d401f802b0035 0x16c01f80128037 0x9ac01940138036 0x209c54381a10fda))) (q (q (w 0x7744ee858f124a 0x23e41f184b9184e 0x17c44788d7000a 0x23e200dc0010026) (w 0x6c4798009000a 0x7c47c401b8002 0x23ec00d8877000a 0x1244021401b8002)) (q (w 0x16c1e3401b8036 0x400d800511f2 0x23402680068037 0x24c4101402b8092) (w 0xacc01582d48067 0x9cc01b403f80be 0x6b44ab803b010e 0x1e45bb8413001a)))) (q (q (q (w 0x303c5d98085040e 0x4a4234859d18d2 0x275c517400d8002 0x3740c18341090a) (w 0x3625a800c8077 0x204c00487a50081 0xc0a020c0130a5a 0x44088828904ce)) (q (w 0x25ac490892f0e66 0x12c435f86bd0d8a 0x374006803b0082 0xfc02f81510306) (w 0x4c29680210682 0x2a4401e40118002 0xe5c414803b820e 0x7b400680091042))) (q (q (w 0x14b4010882f0ff6 0x9ac01981fc807b 0x33c0ee81a10fce 0x148446784850972) (w 0x106c13585bc8067 0x13c41eb883906e2 0x1d0c39982f309c2 0x1b0c3628177115e)) (q (w 0x204c2b18107072e 0x12e40a040419212 0xd401980410087 0xfc008803d0a42) (w 0x8402f801b0682 0x204009852d000a 0x27c44b40118566 0x8402f80110067))))) (q (q (q (q (w 0x46009852d000a 0xac46780a30265 0x102015c09900e2 0x22dc41788cf068a) (w 0xf600d80130a5a 0x21c44008a090075 0x2400f88790102 0xac0f6800d007a)) (q (w 0xda429680210036 0x25e2006c0010026 0x6ec1eb8903076a 0x1e40b387431982) (w 0x13842788343067a 0x1040bb86bf0d86 0x3e41cb8107115e 0x204c2b188cf00de))) (q (q (w 0x4c29688b710fe 0x9c01a80430036 0x14b4010800d0a42 0x16c016400d8026) (w 0x440ac800d0066 0x4c29680050042 0x4600a88de801b 0x84008859f0019)) (q (w 0x1400d80130a5a 0xd9a008c67b001b 0x2c7433a807d00f6 0x248436a87d302ba) (w 0x150c35f86bd09fa 0x2f241c8898301fe 0x13d4271865b181e 0xacc040801b0c92)))) (q (q (q (w 0x12d4234834d01ba 0x5f200ac0010026 0x145c28881d70072 0x102449786cf08e6) (w 0x1afc35e86c10d9a 0x374159808101fe 0x1fd40bc8015069a 0x2b402780851026)) (q (w 0x20bc00d80131212 0x103430a8b3e802b 0x1afc35e896b125e 0x9e06e81050043) (w 0x233c06e80210205 0x4444b882f002a 0x56002801b001a 0x1b0c3a184830db9))) (q (q (w 0x860a8812f020e 0xe5c01083c11025 0xd4c61281228043 0x2546388619001e) (w 0x1c2378119098e 0x14f405481a300a2 0x2efc3fa400f8a42 0x3c40981890057)) (q (w 0x148412888cf0042 0x4c0088897002a 0x3e00680050036 0x207200ac67b0049) (w 0x5401380218cf6 0x5602d80050036 0x1f74544814d000d 0x34056801502f2)))))) (q (q (q (q (q (w 0x3c02484b900b6 0x12f401440078026 0xd3407f867b0d7a 0x34002802101ba) (w 0x56007800900b6 0x540f680551039 0x1e007805b000e 0x9844908b950c09)) (q (w 0xa456882030f26 0x264412683910cf6 0x61c1d884310142 0x18c400487c70796) (w 0x13cc5a540158026 0x5433d8c91004a 0x54429080cf02f2 0x4c007805b000e))) (q (q (w 0x1e00680050036 0x21fc006801919a1 0x2ca007c005000e 0x34007805b003e) (w 0x167c00d4007800e 0x442ad4007800e 0x1e003800511be 0x53c0018abb00b9)) (q (w 0xb52001c00100c2 0x18ac001400d86d2 0x40d480a90112 0xc29888128007) (w 0x225c43f80070026 0x3e002882f001a 0x184c3af87871081 0x233c22f81f5179a)))) (q (q (q (w 0x20bc28a834d001e 0x245443f80070036 0x4c0068897005a 0x20dc43f400f800a) (w 0x70a008c005000e 0x5c34d86130b86 0x24bc1f280e70572 0x75c0ed89210812)) (q (w 0x1d401786bf0d7a 0xac2cf80e50312 0x4427e85130a1a 0x22dc484801b0a5a) (w 0xc409802d122a 0x4c0068897001e 0x46002800710fe 0xecc204805714dd))) (q (q (w 0x248c35f861108ca 0x3940c480751286 0x5600d859f000e 0x1dc2f5804b1441) (w 0x68c22c827b0f56 0x19c400a40178002 0x4419c80170fea 0xc02988131206)) (q (w 0x21fc45b89090922 0x3c0168915000e 0x4c002800d112e 0x124425f8ce88007) (w 0x3444b800f0346 0x1c00280030026 0xc00c80308007 0x1f62001c007000a))))) (q (q (q (w 0x6b2002c0010422 0x148c21b801d006e 0x17ec0cf83ad1592 0x251c244848f0b9e) (w 0x2c033854d0a86 0x1c0c3888249012e 0x1b9c00084bb013a 0x361b480130006)) (q (w 0x3433d80050089 0xc00384910026 0x93c02d8890800b 0xc00380230012) (w 0xe001801f000a 0x12440494005817a 0x360c186ba800f 0x1a007c01f1105))) (q (q (w 0x12e42a140018002 0x20ca003c0490016 0x7740038521001a 0x4478801f1106) (w 0x226c0018009120e 0xc4718003000a 0x140048907049e 0x3c00240018006)) (w 0x1402d80010006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h20 h28 h36 h44 h58 h59 h64 h81 h92 h110 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755148 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z323 u5 5),Z4063,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u64 Z3274 64)⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z4149,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,Z1513,Z2385,Z3525⟩,⟨(R u12 Z782 12),(R u37 (R u1 Z1666 1) 37),Z2639,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3970,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z400,Z4083,Z400,Z400⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2198,Z3334⟩,⟨Z660,Z1540,Z2415,Z3574⟩,⟨Z812,Z1737,(R u36 (R u20 Z2667 20) 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3999,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1133 21),(R u36 Z2018 36),(R u92 Z3088 92)⟩,⟨⟨Z495,(R Z4102 u127 127),Z495,Z495⟩,(R u92 Z1372 92),(R (R Z2274 u76 76) u100 100),Z3434⟩,⟨Z711,Z1560,Z2479,Z3653⟩,⟨(R u20 Z899 20),Z1791,Z2770,Z3862⟩⟩,⟨⟨⟨Z284,Z4044,Z284,Z284⟩,Z1182,(R u57 Z2070 57),Z3193⟩,⟨⟨(R u12 Z520 12),Z4131,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1478 85),Z2336,Z3488⟩,⟨Z752,Z1596,(R Z2566 u58 58),Z3708⟩,⟨Z954,(R u37 Z1879 37),Z2823,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1931,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,(R u57 Z1251 57),(R (R Z2166 u110 110) u122 122),(R u64 Z3283 64)⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1519,Z2390,Z3546⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1692 65) 101),Z2644,Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3974,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z404,Z4087,Z404,Z404⟩,(R u92 Z1325 92),Z2217,Z3339⟩,⟨(R Z668 u69 69),Z1544,(R Z2429 u127 127),Z3591⟩,⟨Z819,Z1758,(R u120 Z2684 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1145 21),(R u36 Z2029 36),(R u57 Z3106 57)⟩,⟨⟨Z505,Z4117,Z505,Z505⟩,(R u92 Z1421 92),(R u37 Z2284 37),Z3445⟩,⟨(R Z720 u110 110),Z1566,(R (R Z2485 u110 110) u128 128),Z3661⟩,⟨Z927,Z1811,(R u120 Z2790 120),Z3868⟩⟩,⟨⟨⟨Z289,(R Z4049 u127 127),Z289,Z289⟩,(R u20 Z1194 20),(R u121 Z2093 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z531,Z4135,Z531,Z531⟩,(R u85 Z1487 85),Z2342,Z3505⟩,⟨Z764,Z1606,Z2586,Z3715⟩,⟨Z980,(R u101 Z1890 101),(R u120 Z2838 120),Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R Z349 u69 69),Z4072,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1268 121),Z2170,Z3319⟩,⟨⟨(R Z640 u5 5),(R Z4160 u127 127),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1529,Z2398,Z3560⟩,⟨(R u12 Z794 12),Z1712,(R u36 Z2650 36),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1339 u122 122),Z2221,Z3373⟩,⟨Z681,Z1548,(R u64 Z2445 64),Z3616⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4035,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R u85 Z1159 85),(R u120 Z2047 120),(R u121 Z3138 121)⟩,⟨⟨(R Z511 u76 76),Z4122,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u101 Z2313 101),Z3456⟩,⟨Z724,Z1574,(R u57 Z2490 57),Z3668⟩,⟨(R (R Z932 u81 81) u84 84),(R u36 Z1819 36),(R u120 Z2794 120),Z3879⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4054,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u120 Z1217 120),(R u121 Z2106 121),(R u64 Z3221 64)⟩,⟨⟨Z551,(R Z4140 u127 127),Z551,Z551⟩,Z1496,Z2347,Z3512⟩,⟨Z773,(R Z1627 u28 28),(R Z2592 u122 122),Z3722⟩,⟨(R (R Z985 u81 81) u84 84),(R u101 Z1895 101),(R Z2858 u127 127),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3964,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z1958,(R u121 Z2935 121)⟩,⟨⟨Z373,Z4077,Z373,Z373⟩,(R Z1282 u81 81),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨⟨Z648,(R Z4167 u127 127),Z648,Z648⟩,Z1536,Z2406,Z3568⟩,⟨Z805,(R u36 Z1727 36),(R u36 (R u20 Z2657 20) 36),Z3792⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3987,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u101 Z2000 101),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z450 65),Z4098,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1364 u28 28) u59 59),Z2255,Z3401⟩,⟨Z700,Z1553,(R u64 Z2455 64),Z3635⟩,⟨(R u20 Z894 20),(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨Z262,Z4040,Z262,Z262⟩,(R u85 Z1169 85),(R u120 Z2057 120),(R u64 Z3161 64)⟩,⟨⟨(R u12 Z516 12),Z4126,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1447,(R Z2325 u110 110),Z3465⟩,⟨Z743,Z1584,Z2541,Z3690⟩,⟨(R u20 Z943 20),(R (R u36 (R Z1843 u4 4) 36) u44 44),Z2798,Z3886⟩⟩,⟨⟨⟨Z305,Z4058,Z305,Z305⟩,(R u120 Z1224 120),(R (R Z2138 u44 44) u58 58),(R u64 Z3267 64)⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,Z1507,Z2353,Z3519⟩,⟨Z777,(R u92 Z1643 92),(R Z2616 u59 59),Z3749⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 (R Z1904 u69 69) 101),(R u120 Z2897 120),(R Z3917 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨(R Z326 u5 5),(R Z4064 u127 127),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),Z2145,(R u64 Z3276 64)⟩,⟨⟨(R (R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28) u44 44),Z4151,(R (R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28) u44 44),(R (R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28) u44 44)⟩,Z1514,Z2387,Z3528⟩,⟨(R u12 Z783 12),(R u37 (R u1 Z1672 1) 37),Z2641,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3971,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z401,Z4084,Z401,Z401⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2201,Z3335⟩,⟨Z663,Z1541,Z2417,Z3577⟩,⟨Z813,Z1755,(R u120 Z2674 120),Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1140 21),(R u36 Z2022 36),(R u92 Z3098 92)⟩,⟨⟨Z502,Z4114,Z502,Z502⟩,(R u92 Z1373 92),(R (R Z2275 u76 76) u100 100),Z3436⟩,⟨Z714,Z1562,(R (R Z2482 u110 110) u128 128),Z3656⟩,⟨Z902,Z1808,Z2771,Z3863⟩⟩,⟨⟨⟨Z286,Z4045,Z286,Z286⟩,(R u20 Z1187 20),(R u57 Z2074 57),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z521 12),(R Z4132 u127 127),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1481 85),Z2339,Z3495⟩,⟨Z753,(R Z1601 u127 127),(R Z2567 u58 58),Z3710⟩,⟨Z956,(R u37 Z1885 37),Z2824,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z335,Z4069,Z335,Z335⟩,(R u57 Z1254 57),(R Z2167 u122 122),(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,Z1520,Z2392,Z3547⟩,⟨(R u12 Z789 12),(R u101 (R u65 Z1698 65) 101),Z2645,Z3780⟩⟩,⟨⟨⟨Z87,Z3975,Z87,Z87⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z405,Z4088,Z405,Z405⟩,(R u92 Z1326 92),Z2218,Z3340⟩,⟨(R Z669 u69 69),Z1545,(R Z2432 u127 127),Z3601⟩,⟨Z823,(R Z1760 u100 100),(R (R Z2697 u84 84) u100 100),Z3824⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,Z1154,(R Z2035 u56 56),(R u57 Z3112 57)⟩,⟨⟨(R Z506 u76 76),Z4118,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u92 Z1424 92),(R u37 Z2285 37),Z3447⟩,⟨(R Z721 u110 110),Z1571,(R Z2486 u128 128),Z3663⟩,⟨Z929,(R Z1813 u100 100),(R u120 Z2791 120),Z3874⟩⟩,⟨⟨⟨Z290,Z4050,Z290,Z290⟩,(R u20 Z1199 20),(R u121 Z2096 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z532,Z4136,Z532,Z532⟩,(R u85 Z1488 85),Z2344,Z3508⟩,⟨Z765,(R u64 Z1615 64),(R Z2588 u122 122),Z3716⟩,⟨Z981,(R u101 Z1891 101),(R u120 Z2839 120),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3958,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1068 85),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨(R Z352 u69 69),Z4073,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1271 121),Z2188,Z3321⟩,⟨⟨(R Z642 u5 5),(R Z4161 u127 127),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1530,Z2399,Z3563⟩,⟨(R u12 Z795 12),(R u36 Z1723 36),(R u20 Z2651 20),Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3980 u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,Z2222,Z3388⟩,⟨Z687,Z1549,(R u64 Z2449 64),Z3618⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨Z247,Z4036,Z247,Z247⟩,(R u85 Z1166 85),(R u120 Z2051 120),(R u121 Z3150 121)⟩,⟨⟨Z512,(R Z4123 u127 127),Z512,Z512⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u101 Z2317 101),Z3458⟩,⟨Z734,Z1577,Z2511,Z3670⟩,⟨(R (R Z933 u81 81) u84 84),(R (R u36 Z1839 36) u44 44),(R u120 Z2795 120),Z3880⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4055,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1218 120),(R u121 Z2109 121),Z3227⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,Z1500,Z2348,Z3514⟩,⟨Z774,(R u92 Z1633 92),(R Z2593 u122 122),Z3724⟩,⟨(R u20 Z990 20),(R u101 Z1896 101),(R u120 Z2888 120),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R Z375 u4 4),(R Z4078 u127 127),(R Z375 u4 4),(R Z375 u4 4)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨Z651,Z1537,Z2409,Z3569⟩,⟨Z806,(R u36 Z1728 36),(R u36 Z2661 36),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2009,Z3052⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R (R Z1365 u28 28) u59 59),Z2261,Z3427⟩,⟨Z702,Z1554,(R Z2457 u44 44),Z3644⟩,⟨(R u20 Z896 20),(R u36 Z1775 36),(R u101 (R u85 Z2745 85) 101),Z3858⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R Z2059 u100 100),(R u64 Z3172 64)⟩,⟨⟨(R u12 Z517 12),Z4127,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u21 Z1449 21),Z2330,Z3467⟩,⟨Z747,Z1585,(R Z2562 u58 58),Z3694⟩,⟨(R u20 Z944 20),(R (R u36 (R Z1844 u4 4) 36) u44 44),Z2799,Z3888⟩⟩,⟨⟨⟨Z308,Z4059,Z308,Z308⟩,(R u120 Z1228 120),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u64 Z3268 64)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1510,Z2355,Z3521⟩,⟨(R u12 Z778 12),(R u92 Z1644 92),(R Z2618 u59 59),Z3752⟩,⟨(R (R u20 (R Z1013 u4 4) 20) u28 28),Z1905,(R u120 Z2898 120),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z331,Z4065,Z331,Z331⟩,(R u57 Z1245 57),Z2158,(R u64 Z3277 64)⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z4152,(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44)⟩,Z1517,Z2388,Z3539⟩,⟨(R u12 Z784 12),(R u37 (R u1 Z1677 1) 37),Z2642,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3972,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1102,(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,(R u92 Z1315 92),Z2203,Z3337⟩,⟨(R Z665 u69 69),Z1542,Z2421,Z3578⟩,⟨Z817,Z1756,Z2675,Z3820⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1141 21),(R u36 Z2024 36),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z503,Z4115,Z503,Z503⟩,(R u92 Z1375 92),Z2276,Z3437⟩,⟨Z718,Z1563,(R Z2483 u110 110),Z3658⟩,⟨Z903,Z1809,(R Z2776 u56 56),Z3864⟩⟩,⟨⟨⟨Z287,Z4047,Z287,Z287⟩,(R u20 Z1188 20),(R u57 Z2076 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 Z522 12),Z4133,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1482 85),Z2340,Z3500⟩,⟨Z757,(R Z1603 u127 127),Z2579,Z3712⟩,⟨Z962,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,Z1256,(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨⟨Z621,Z4158,Z621,Z621⟩,Z1525,Z2394,Z3550⟩,⟨(R u12 Z790 12),(R u101 (R u65 Z1703 65) 101),Z2646,Z3782⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1107 85),(R u101 Z1988 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z406,Z4089,Z406,Z406⟩,(R u92 Z1328 92),Z2219,Z3341⟩,⟨(R Z670 u69 69),Z1546,Z2435,Z3608⟩,⟨(R Z824 u76 76),(R Z1761 u100 100),Z2700,Z3825⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4015 u127 127),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u85 Z1156 85),(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨⟨(R Z508 u76 76),Z4119,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u92 Z1427 92),(R u37 Z2287 37),Z3452⟩,⟨(R Z722 u110 110),Z1572,(R (R Z2487 u110 110) u128 128),Z3665⟩,⟨(R (R Z930 u81 81) u84 84),(R Z1814 u100 100),(R u120 Z2792 120),Z3875⟩⟩,⟨⟨⟨Z291,Z4051,Z291,Z291⟩,(R Z1206 u56 56),(R u121 Z2100 121),(R u64 Z3219 64)⟩,⟨⟨Z538,Z4138,Z538,Z538⟩,(R u85 Z1490 85),Z2345,Z3509⟩,⟨Z771,(R u64 Z1622 64),(R Z2589 u122 122),Z3718⟩,⟨Z982,(R u101 Z1892 101),(R u120 Z2842 120),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3959,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨Z353,Z4074,Z353,Z353⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨⟨Z645,Z4165,Z645,Z645⟩,Z1532,Z2401,Z3564⟩,⟨(R u12 Z796 12),(R u36 Z1724 36),(R u36 Z2655 36),Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z443 65),Z4094,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,Z2250,Z3395⟩,⟨(R Z694 u10 10),Z1551,Z2450,Z3619⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),(R u37 (R u21 Z2720 21) 37),Z3840⟩⟩,⟨⟨⟨Z258,Z4037,Z258,Z258⟩,(R u85 Z1167 85),Z2052,(R Z3155 u127 127)⟩,⟨⟨(R u12 Z513 12),Z4124,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u101 Z2320 101),Z3460⟩,⟨Z735,Z1580,(R u121 Z2516 121),Z3672⟩,⟨Z936,(R (R u36 (R Z1840 u4 4) 36) u44 44),Z2796,Z3881⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4056,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1222,Z2112,(R Z3237 u59 59)⟩,⟨⟨Z555,Z4142,Z555,Z555⟩,Z1501,Z2349,Z3515⟩,⟨Z775,(R u92 Z1637 92),Z2594,Z3746⟩,⟨(R u20 Z993 20),(R u101 Z1898 101),(R u120 Z2889 120),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R Z376 u4 4),Z4081,(R Z376 u4 4),(R Z376 u4 4)⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),Z3328⟩,⟨Z654,Z1538,Z2412,Z3570⟩,⟨Z807,Z1729,(R u20 Z2662 20),Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3995,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2011,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2271 u76 76) u100 100),Z3432⟩,⟨Z705,Z1557,Z2468,Z3651⟩,⟨(R u20 Z897 20),Z1782,(R u101 (R u85 Z2746 85) 101),Z3859⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4042,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1171 85),Z2064,(R u64 Z3174 64)⟩,⟨⟨(R u12 Z518 12),Z4128,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1470,Z2333,Z3470⟩,⟨Z749,Z1587,(R Z2563 u58 58),Z3696⟩,⟨(R u20 Z945 20),(R u37 Z1873 37),Z2804,Z3897⟩⟩,⟨⟨⟨Z309,Z4060,Z309,Z309⟩,(R Z1229 u84 84),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u64 Z3270 64)⟩,⟨⟨(R Z559 u76 76),(R Z4147 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1511,Z2382,Z3522⟩,⟨Z779,(R Z1656 u128 128),Z2630,Z3756⟩,⟨(R (R u20 (R Z1014 u4 4) 20) u28 28),(R u37 Z1906 37),(R u120 Z2901 120),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z332,Z4066,Z332,Z332⟩,(R u57 Z1248 57),(R (R Z2164 u110 110) u122 122),(R u64 Z3280 64)⟩,⟨⟨(R (R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28) u44 44),(R Z4153 u127 127),(R (R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28) u44 44),(R (R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28) u44 44)⟩,Z1518,Z2389,Z3545⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2643,Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3973,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z403,Z4086,Z403,Z403⟩,(R u92 Z1316 92),Z2211,Z3338⟩,⟨(R Z666 u69 69),Z1543,Z2426,Z3579⟩,⟨Z818,Z1757,(R u120 Z2678 120),Z3821⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),Z2026,Z3105⟩,⟨⟨Z504,Z4116,Z504,Z504⟩,Z1393,(R u37 Z2278 37),Z3439⟩,⟨(R Z719 u110 110),Z1565,(R (R Z2484 u110 110) u128 128),Z3660⟩,⟨Z908,Z1810,(R Z2777 u56 56),Z3866⟩⟩,⟨⟨⟨Z288,Z4048,Z288,Z288⟩,(R u20 Z1193 20),(R u57 Z2080 57),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z528,Z4134,Z528,Z528⟩,(R u85 Z1484 85),Z2341,Z3501⟩,⟨Z763,(R Z1605 u127 127),Z2583,Z3713⟩,⟨Z979,(R u101 Z1889 101),(R Z2830 u56 56),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3954,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨Z346,Z4071,Z346,Z346⟩,(R u121 Z1265 121),(R (R Z2169 u110 110) u122 122),Z3318⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,Z1527,Z2395,Z3559⟩,⟨Z793,(R u101 (R u65 Z1704 65) 101),Z2647,Z3783⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1108 85),(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨⟨(R Z429 u10 10),Z4090,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1331,Z2220,Z3372⟩,⟨Z671,Z1547,(R u64 Z2443 64),Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1762 u100 100),(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4034,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u85 Z1157 85),Z2046,(R u121 Z3137 121)⟩,⟨⟨(R Z509 u76 76),Z4121,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u92 Z1433 92),(R u37 Z2291 37),Z3454⟩,⟨(R Z723 u110 110),Z1573,Z2488,Z3666⟩,⟨(R (R Z931 u81 81) u84 84),(R Z1815 u100 100),(R u120 Z2793 120),Z3876⟩⟩,⟨⟨⟨Z293,Z4052,Z293,Z293⟩,Z1216,(R u121 Z2102 121),(R u64 Z3220 64)⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,(R u85 Z1493 85),Z2346,Z3510⟩,⟨Z772,(R u64 Z1626 64),(R Z2591 u122 122),Z3721⟩,⟨(R (R Z983 u81 81) u84 84),(R u101 Z1894 101),Z2851,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3960 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R Z1957 u110 110),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z369,Z4076,Z369,Z369⟩,(R u121 Z1277 121),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨⟨Z647,(R Z4166 u127 127),Z647,Z647⟩,Z1533,Z2402,Z3566⟩,⟨Z801,(R u36 Z1726 36),(R u20 Z2656 20),Z3791⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3985,(R Z113 u4 4),(R Z113 u4 4)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u28 28) u59 59),Z2252,Z3399⟩,⟨(R Z697 u10 10),Z1552,(R u64 Z2451 64),Z3620⟩,⟨Z883,(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),Z3841⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,(R u85 Z1168 85),(R u120 Z2053 120),Z3158⟩,⟨⟨(R u12 Z515 12),Z4125,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u101 Z2322 101),Z3463⟩,⟨Z740,Z1582,(R Z2537 u81 81),Z3689⟩,⟨(R u20 Z941 20),(R (R u36 (R Z1842 u4 4) 36) u44 44),Z2797,Z3885⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4057,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1223 120),Z2117,(R u64 Z3265 64)⟩,⟨⟨Z556,Z4143,Z556,Z556⟩,Z1506,Z2352,Z3517⟩,⟨Z776,(R u92 Z1638 92),(R Z2615 u59 59),Z3747⟩,⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R u101 Z1901 101),(R u120 Z2895 120),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3967,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨(R Z378 u4 4),Z4082,(R Z378 u4 4),(R Z378 u4 4)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2197,Z3331⟩,⟨Z657,Z1539,Z2413,Z3572⟩,⟨Z811,Z1732,(R u36 (R u20 Z2663 20) 36),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3997,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u36 Z2016 36),(R u92 Z3087 92)⟩,⟨⟨Z492,(R Z4101 u127 127),Z492,Z492⟩,(R u92 Z1369 92),(R (R Z2273 u76 76) u100 100),Z3433⟩,⟨Z709,Z1559,Z2470,Z3652⟩,⟨(R u20 Z898 20),Z1785,Z2753,Z3861⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1180,(R u57 Z2067 57),(R Z3183 u58 58)⟩,⟨⟨(R u12 Z519 12),Z4130,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u85 Z1475 85),Z2335,Z3471⟩,⟨Z751,Z1591,(R Z2565 u58 58),Z3707⟩,⟨(R u20 Z946 20),(R u37 Z1875 37),Z2806,Z3901⟩⟩,⟨⟨⟨Z318,Z4062,Z318,Z318⟩,Z1235,(R (R Z2142 u10 10) u58 58),(R u64 Z3271 64)⟩,⟨⟨(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),Z4148,(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28)⟩,Z1512,Z2383,Z3524⟩,⟨Z781,Z1659,Z2636,Z3763⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),(R u37 Z1907 37),(R (R u120 Z2906 120) u128 128),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
