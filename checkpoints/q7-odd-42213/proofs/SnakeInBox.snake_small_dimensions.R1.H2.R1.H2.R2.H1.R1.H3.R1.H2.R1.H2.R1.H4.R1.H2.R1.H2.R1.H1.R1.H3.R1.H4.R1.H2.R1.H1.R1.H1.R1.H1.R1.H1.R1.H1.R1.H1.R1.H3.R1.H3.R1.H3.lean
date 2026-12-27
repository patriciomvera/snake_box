import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2696052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 56630687883271) (lf 136904835915945)) (node (node (lf 92919001325701) (lf 92369580261406) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 5436465223) (lf 62129655382064)) (node (node (lf 17044108140551) (lf 126458065109076) (lf 17044108140551) (lf 17044108140551)) (lf 12550856883) (lf 6241820755) (lf 141304224522429)) (node (lf 855771900802154638) (lf 106115691372719) (lf 5839118367) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 1035945575865442438) (lf 9150666052578913616040)) (node (node (lf 96216999387271) (lf 109962437656616) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 62127843434569) (lf 811059)) (node (node (lf 100615582834835) (lf 136354743648356) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 1108003719927611542) (lf 141303956250817)) (node (lf 88521357598865) (lf 106115691421873) (lf 140752589553824) (lf 3309867))) (node (node (node (lf 11208302727) (lf 126453501706256) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 128106595131529) (lf 139104396091597)) (node (node (lf 2951695242168969052172) (lf 131953475846196) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 91880723694654925561987088) (lf 132505178595529) (lf 16712130743)) (node (lf 7895918115861830975622) (lf 12685107379) (lf 68725987057755) (lf 3326211)) (node (lf 29139809902597) (lf 46734412161093) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 22541666164741) (lf 136349643374616) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 7315529805) (lf 7449927727)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (lf 132504104607913) (lf 8855378520966094717072) (lf 1007675)) (node (lf 102815008776339) (lf 11658630518499585720364) (lf 1008927827197329612) (lf 3326229)) (node (lf 125906229502117) (lf 117111478853765) (lf 60480052314150) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 118211393167559) (lf 132506789388457)) (node (node (lf 110511187435657) (lf 109961766567966) (lf 110511187435657) (lf 110511187435657)) (lf 3154436111) (lf 7449731143) (lf 132507057660081)) (node (node (lf 47830433718279) (lf 123159664394326) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 120960574963908) (lf 1153060609606779068)) (node (lf 35736342749209) (lf 105015642808479) (lf 1843297) (lf 3260709))) (node (node (node (lf 13221601413) (lf 83572547584016) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 44535120453641) (lf 62129722662957)) (node (node (lf 113811198713999) (lf 125355600674856) (lf 113811198713999) (lf 113811198713999)) (lf 26941189333009) (lf 62127843418185) (lf 2023651)) (node (node (lf 118208171548823) (lf 138553901154406) (lf 118208171548823) (lf 118208171548823)) (lf 3691298838) (lf 761947) (lf 1157563659344281792)) (node (lf 123705863954577) (lf 141300197744801) (lf 194620404039779) (lf 3244337))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957384) (lf 1044949476249747592) (lf 139104127590573)) (node (node (lf 7674638256168252850316) (lf 116560447045686) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 132505178595473) (lf 1117028512710705334)) (node (lf 2214797335) (lf 16845889723) (lf 68725987057741) (lf 3227913)) (node (lf 55528894341157) (lf 46734143692805) (lf 1062977070778040484) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 1474612) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 6241755149) (lf 132507191861423)) (node (node (lf 5704687635) (lf 138551351017536) (lf 5704687635) (lf 5704687635)) (lf 8855301943827497320616) (lf 6107603027) (lf 138555311210682)) (node (lf 119857371898002) (lf 106115557187765) (lf 1135030266232471756) (lf 3293463)) (node (lf 1026915284316102788) (lf 125907840311429) (lf 8781695141208057757862) (lf 3293521)))) (node (node (node (node (lf 1089541) (lf 3195245) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 118210990497927) (lf 136905372803273)) (node (node (lf 7379382255801213173892) (lf 125354929586206) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 30238650327047) (lf 136353804124246) (lf 30238650327047) (lf 30238650327047)) (lf 32988906012708) (lf 14765695172) (lf 999534)) (node (lf 35736342700049) (lf 1581121) (lf 53332555735073) (lf 3211559))) (node (node (node (lf 1543577607) (lf 98965710602256) (lf 1543577607) (lf 1543577607)) (lf 26391030824968) (lf 40136872591368) (lf 68726792429645)) (node (node (lf 927828394321764486) (lf 138549740404776) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416605737) (lf 53331750363153) (lf 2056403)) (node (lf 100615985488019) (lf 1107989974220161174) (lf 1007707) (lf 3162371)) (node (lf 123708011454617) (lf 141300197630113) (lf 59930162520101) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 105563317338136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 483375) (lf 181425459019852) (lf 1135037413527748780)) (node (node (lf 188435) (lf 126456051843126) (lf 188435) (lf 188435)) (lf 132503030849681) (lf 123709085556881) (lf 17181909238)) (node (lf 88520954929289) (lf 1548349) (lf 12839492372788973043788) (lf 3211535)) (node (lf 10773348927599370608644) (lf 55531042021381) (lf 1892455) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 1736788) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 14027432077) (lf 131407076245678)) (node (node (lf 5704687621) (lf 125357748158536) (lf 5704687621) (lf 5704687621)) (lf 3557187603) (lf 12470404365078758055954) (lf 68727664902236)) (node (lf 18144022454295) (lf 139101174472885) (lf 794711) (lf 3244315)) (node (lf 25841275035655) (lf 1026937276964839556) (lf 132506789404901) (lf 3277139)))) (node (node (node (node (lf 106501) (lf 3244399) (lf 106501) (lf 106501)) (lf 127005875298439) (lf 127007486173319) (lf 9150666052579048063176)) (node (node (lf 112161729937549) (lf 138549069316126) (lf 112161729937549) (lf 112161729937549)) (lf 11745419407) (lf 16040714383) (lf 1007715)) (node (node (lf 84022336846697872777953286) (lf 131956428636256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148162724) (lf 47834259308566) (lf 141304224686305)) (node (lf 10625612834976808763408) (lf 4362567712) (lf 140752589652176) (lf 3162411))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 97318121824393) (lf 128106595147973) (lf 13429788191944442740780)) (node (node (lf 44533509398537) (lf 116560312827956) (lf 44533509398537) (lf 44533509398537)) (lf 35737416572945) (lf 101553310987325458780586000) (lf 1728691)) (node (lf 118208171532423) (lf 4094124083) (lf 16846119067) (lf 3252619)) (node (lf 1008911880453030032) (lf 9445602264933595480224) (lf 59380406698020) (lf 3178813))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 14631420108) (lf 62129856897071)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 132505178546321) (lf 1024123)) (node (lf 10268885128) (lf 35738221977645) (lf 123709890928845) (lf 3195157)) (node (lf 99517145063557) (lf 117111747322053) (lf 61029808136231) (lf 3195211))) (node (node (node (lf 110511187370119) (lf 1884262) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 15906611405) (lf 62129856716849)) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 11289668611578937106450) (lf 14698602707) (lf 563017030879117372)) (node (lf 88521357615247) (lf 1135012671898730668) (lf 745559) (lf 3178785)) (node (lf 56627600613383) (lf 56630687899719) (lf 136905372803303) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (lf 10846928735012546469894) (lf 12027664488512367419398) (lf 128108608430249)) (node (node (lf 110511187370117) (lf 98966650126366) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 663631) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 131955623329876) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 6241820741) (lf 139104127525053)) (node (lf 855771350710796430) (lf 106115691372703) (lf 712735) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 26940786663461) (lf 1646665) (lf 1941613)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 62128917192783) (lf 679987)) (node (node (lf 118207768879251) (lf 138553766936676) (lf 118207768879251) (lf 118207768879251)) (lf 3691397158) (lf 135254360244374) (lf 141303956119745)) (node (lf 106113677910169) (lf 106115691421857) (lf 1153045214430625952) (lf 3326251))) (node (node (node (lf 13355786375) (lf 131951059927056) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 1044949476249747652) (lf 139104396091565)) (node (node (lf 6493974569610265067656) (lf 138550545711156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 16577781975)) (node (lf 7896026202252887867526) (lf 12685107355) (lf 68725718605909) (lf 3350935)) (node (lf 55528894308389) (lf 55530505183301) (lf 128108474179749) (lf 3178821))) (node (node (node (lf 40133852209157) (lf 138548666662936) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 6241755205) (lf 13503521126143398363182)) (node (node (lf 945853788618670227) (lf 126456722931776) (lf 945853788618670227) (lf 945853788618670227)) (lf 132503030800529) (lf 8855446076609906966672) (lf 16980599003)) (node (lf 120407194820755) (lf 11658900736126696767532) (lf 1135030266232520916) (lf 3211543)) (node (lf 125905692565637) (lf 125907571875973) (lf 128108608413863) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 127007486189767) (lf 136904835899593)) (node (node (lf 110512261177481) (lf 116558836432926) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 909391) (lf 141303419314385)) (node (node (lf 47832447000599) (lf 125358687682646) (lf 47832447000599) (lf 47832447000599)) (lf 4094074931) (lf 14765695186) (lf 1139548160517701820)) (node (lf 53328528793625) (lf 864796144299327662) (lf 6510321745) (lf 3309861))) (node (node (node (lf 13221798021) (lf 1179664) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 44535120437257) (lf 68727060930637)) (node (node (lf 96217938911367) (lf 126455112319016) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 62128917192781) (lf 2023635)) (node (node (lf 100615582834823) (lf 138554572243056) (lf 100615582834823) (lf 100615582834823)) (lf 105015642742935) (lf 6241869907) (lf 1157563659344150720)) (node (lf 123708011454623) (lf 106115557105825) (lf 15504023779) (lf 3260721))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (lf 1044931881915941000) (lf 1044949476249731208) (lf 1135039063399366828)) (node (node (lf 7674638256168252850312) (lf 117659958689846) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 123709085556937) (lf 2039929)) (node (lf 1677910025) (lf 12550824091) (lf 68725718556749) (lf 3293449)) (node (lf 55528894275589) (lf 55530236715013) (lf 1044961022799544484) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 1490998) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 14027432133) (lf 131407143362735)) (node (node (lf 3556974597) (lf 116561655005256) (lf 3556974597) (lf 3556974597)) (lf 1466419) (lf 5704933395) (lf 2072701)) (node (lf 119859250970779) (lf 139101174472891) (lf 6510305367) (lf 3326231)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 9076843046387410583718) (lf 3342673)))) (node (node (node (node (lf 73733) (lf 3309933) (lf 73733) (lf 73733)) (lf 127004935774343) (lf 127007083520135) (lf 136905372803241)) (node (node (lf 7379454313395251101828) (lf 126454441230366) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 14027448463) (lf 9445818464107209818288)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (lf 103915996995749) (lf 1761367) (lf 141304224751857)) (node (lf 53328528744465) (lf 35738221944865) (lf 53332488618016) (lf 3227943))) (node (node (node (lf 2617319431) (lf 100065222246416) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 43985364631560) (lf 68726792429613)) (node (node (lf 927837190414786694) (lf 100067638165556) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941055115281) (lf 62127843385361) (lf 2056371)) (node (lf 118208171532435) (lf 1107986125593821334) (lf 745499) (lf 3187075)) (node (lf 123708011454609) (lf 869299194305052832) (lf 55531981545509) (lf 3195187))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 163831125229612) (lf 1695949) (lf 1957999)) (node (node (lf 221203) (lf 131953610063926) (lf 221203) (lf 221203)) (lf 106114751766697) (lf 132505178579089) (lf 16712122600)) (node (lf 87971199107208) (lf 35738222026805) (lf 123709890978005) (lf 3244303)) (node (lf 99517413531813) (lf 11953868503918762827780) (lf 61029808365639) (lf 3293511))) (node (node (node (lf 92918464454791) (lf 1753174) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 14832738501) (lf 1974385)) (node (node (lf 1243022086067339268) (lf 126457259802696) (lf 1243022086067339268) (lf 1243022086067339268)) (lf 3959873587) (lf 14430150867) (lf 68727664902204)) (node (lf 2214846491) (lf 139101174472877) (lf 6510272543) (lf 3277083)) (node (lf 56628003282983) (lf 1630279) (lf 136904835916005) (lf 3342675)))) (node (node (node (node (lf 303109) (lf 3260783) (lf 303109) (lf 303109)) (lf 819750800968704134) (lf 127008023044231) (lf 8855486620552901755048)) (node (node (lf 112161729912964) (lf 98967321215016) (lf 112161729912964) (lf 112161729912964)) (lf 16040452263) (lf 1071971074416623758) (lf 1007699)) (node (node (lf 84023517438318590189256710) (lf 138553498501216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241173668) (lf 135254360342726) (lf 141304224686273)) (node (lf 10625756950164884619280) (lf 35738154827808) (lf 123709823778976) (lf 3195179))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 128107132035271) (lf 139104396091621)) (node (node (lf 44533509529617) (lf 123157382692916) (lf 44533509529617) (lf 44533509529617)) (lf 62126769446953) (lf 101553901283135817486237712) (lf 1126035161941164210)) (node (lf 118209782210711) (lf 8254890043) (lf 1126020867820241050) (lf 3260675)) (node (lf 1351717) (lf 1153027620231053472) (lf 55531914428452) (lf 3244349))) (node (node (node (lf 40133852209159) (lf 125354526933016) (lf 40133852209159) (lf 40133852209159)) (lf 12483674284) (lf 1679437) (lf 7584211023)) (node (node (lf 3422740499) (lf 116561118134336) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 132506252353681) (lf 8389615707)) (node (lf 87971199107208) (lf 68723839311925) (lf 139103322218709) (lf 3227925)) (node (lf 125906229469349) (lf 125907840344261) (lf 60480052543558) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 1966192) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 15906480269) (lf 62129789829200)) (node (node (lf 17044108140563) (lf 117661971955796) (lf 17044108140563) (lf 17044108140563)) (lf 12282405043) (lf 14430134419) (lf 68726725247036)) (node (lf 105014166282395) (lf 1135011022429913260) (lf 6107619359) (lf 3211553)) (node (lf 30239724199943) (lf 47833655336967) (lf 132506789404873) (lf 3342685))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (lf 10847144907794660253702) (lf 12027736546106405347334) (lf 136905372803301)) (node (node (lf 110512261111941) (lf 100066161770526) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 7449747535) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 50583239802948) (lf 1153060609606910172)) (node (lf 1318945) (lf 106115691307167) (lf 647199) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 22542605918217) (lf 44535120453701) (lf 68727060930661)) (node (node (lf 96217938927759) (lf 117659019165736) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 87421443301511) (lf 131956831289446) (lf 87421443301511) (lf 87421443301511)) (lf 3691397142) (lf 1108003719927611542) (lf 141303419248833)) (node (lf 123705863954585) (lf 141300197744829) (lf 1859683) (lf 3178801))) (node (node (node (lf 10134610055) (lf 138548129792016) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 936859236700815496) (lf 132507057627309)) (node (node (lf 7674566190327676371080) (lf 105565330604086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494649641645491191824) (lf 132506252353743) (lf 16577781943)) (node (lf 7896026205551422750854) (lf 16845873339) (lf 53332555767885) (lf 3178761)) (node (lf 55528088969221) (lf 42336097181701) (lf 130307497435301) (lf 3195205))) (node (node (node (lf 40134925950981) (lf 1294366) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 7315497029) (lf 132507192058063)) (node (node (lf 3556974611) (lf 131954281152576) (lf 3556974611) (lf 3556974611)) (lf 132504104607889) (lf 1728595) (lf 16980598971)) (node (lf 120409073901723) (lf 11658900734477227950124) (lf 1135030266232520908) (lf 3227927)) (node (lf 125906229436549) (lf 125908377247941) (lf 9076870068535266394310) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 113812943986823) (lf 136904835899561)) (node (node (lf 110512261243017) (lf 117658348077086) (lf 110512261243017) (lf 110512261243017)) (lf 495422350444249102) (lf 647183) (lf 9445818464107210014928)) (node (node (lf 30238650327059) (lf 126458199326806) (lf 30238650327059) (lf 30238650327059)) (lf 3557187621) (lf 14295908548) (lf 1153060608667254972)) (node (lf 35736342749201) (lf 864796144299262110) (lf 6510321697) (lf 3326245))) (node (node (node (lf 882795696314450053) (lf 86871082516496) (lf 882795696314450053) (lf 882795696314450053)) (lf 22542538801160) (lf 43985364631620) (lf 68727060930605)) (node (node (lf 113810124955783) (lf 131952670539816) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622097) (lf 53331750395921) (lf 2023603)) (node (lf 118207768879239) (lf 855784546461073558) (lf 8255152219) (lf 1157563658807279808)) (node (lf 106113677861009) (lf 141300197728433) (lf 1876069) (lf 3309873))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 647245) (lf 1080994217999302828)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783057) (lf 132505178579145) (lf 140754200477928)) (node (lf 2214797321) (lf 16845856923) (lf 12839366271999406669900) (lf 3178765)) (node (lf 10773132750418941878276) (lf 55531042086981) (lf 1062975421309026468) (lf 3162439))) (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 7315234829) (lf 14832771277) (lf 131957436235982)) (node (node (lf 5704458245) (lf 117661166649416) (lf 5704458245) (lf 5704458245)) (lf 3691421747) (lf 6107619411) (lf 68727732019293)) (node (lf 119859250946194) (lf 139100906021045) (lf 794715) (lf 3162395)) (node (lf 1368103) (lf 954875284611965060) (lf 9076870068535266164902) (lf 3162451)))) (node (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 127008023109831) (lf 132506789159081)) (node (node (lf 7379454317793297612932) (lf 131951999451166) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040468655) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 47832447049751) (lf 125359358771296) (lf 47832447049751) (lf 47832447049751)) (lf 103366241173668) (lf 5839151127) (lf 141304224751841)) (node (lf 53330676293657) (lf 35738154827808) (lf 141302345474257) (lf 3309863))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 92919941079177) (lf 43985364615176) (lf 13429734148748914294828)) (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 62128917192721) (lf 1859795)) (node (lf 118209782145171) (lf 1107989974220062870) (lf 16846135515) (lf 3195139)) (node (lf 864779649745617040) (lf 1153027620231151792) (lf 59930162274341) (lf 3277107))) (node (node (node (lf 13745036271623) (lf 116558433779736) (lf 13745036271623) (lf 13745036271623)) (lf 1433773) (lf 1794253) (lf 7584211047)) (node (node (lf 417811) (lf 136351656640566) (lf 417811) (lf 417811)) (lf 97318390276241) (lf 132506252353737) (lf 17181909224)) (node (lf 87971199107208) (lf 68723839311931) (lf 139103322218715) (lf 3326223)) (node (lf 95119098552453) (lf 11953940561512800755716) (lf 61029808365607) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 1835104) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 15906480325) (lf 62129856946257)) (node (node (lf 1243039678253383684) (lf 131954818023496) (lf 1243039678253383684) (lf 1243039678253383684)) (lf 3691405331) (lf 14698586323) (lf 68727664771132)) (node (lf 2214846487) (lf 139100905971885) (lf 794703) (lf 3293467)) (node (lf 30239321546759) (lf 47834058006599) (lf 128108608659657) (lf 3178845)))) (node (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (lf 1035923583082487942) (lf 963883583378350214) (lf 9150634525732254580904)) (node (node (lf 9961593105864873598982) (lf 100066832859176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819226767) (lf 1712209) (lf 1007667)) (node (node (lf 84023517546408279781031942) (lf 126459138850916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12617949348) (lf 118211594469526) (lf 141304224555201)) (node (lf 10625756967207516225560) (lf 4362469408) (lf 140752589652128) (lf 3244331))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 128104447385737) (lf 114912455614601) (lf 132507057823949)) (node (node (lf 1771031555610981269512) (lf 125356405981236) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 62125695639569) (lf 101553901350691461298487312) (lf 16712130791)) (node (lf 118209782145159) (lf 549472143847866394) (lf 1810525) (lf 3293443)) (node (lf 29140078370853) (lf 1153027620096835744) (lf 59380406452260) (lf 3309885))) (node (node (node (lf 40134925950983) (lf 126454038577176) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 5436448837) (lf 7584210991)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 132503030833297) (lf 8855446076609906966728) (lf 8389615675)) (node (lf 10738671752) (lf 68723839311917) (lf 139103322218701) (lf 3277077)) (node (lf 125905424130181) (lf 112713432342661) (lf 60480052543526) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 2031736) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 8707854109071898083468) (lf 62129789829168)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 12550840499) (lf 14698569875) (lf 141304224768221)) (node (lf 88521357582479) (lf 106115691405495) (lf 745503) (lf 3277089)) (node (lf 56628540203047) (lf 56629748359175) (lf 132506789404841) (lf 3211615))))) (node (node (node (node (node (lf 141838207991812) (lf 3195235) (lf 141838207991812) (lf 141838207991812)) (lf 10847144912193109417990) (lf 12027736550504854511622) (lf 132506789388489)) (node (node (lf 92919001391241) (lf 105563719991326) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 647239) (lf 132507057856721)) (node (node (lf 30238247673863) (lf 138552693194836) (lf 30238247673863) (lf 30238247673863)) (lf 837769598330101906) (lf 121510330785989) (lf 1153060609606910140)) (node (lf 18144022437905) (lf 105015911309471) (lf 12913153246644708950046) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 40136939708425) (lf 62129722662989)) (node (node (lf 113810124972175) (lf 123156577386536) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622121) (lf 53331750395977) (lf 2056439)) (node (node (lf 100615985504407) (lf 136354877866086) (lf 100615985504407) (lf 100615985504407)) (lf 30239925518358) (lf 1794139) (lf 1157563659344281824)) (node (lf 106113677910161) (lf 106115691323553) (lf 6913040483) (lf 3211569))) (node (node (node (lf 11208351879) (lf 1245208) (lf 11208351879) (lf 11208351879)) (lf 1044928033423917192) (lf 1044945627757707400) (lf 139104127590605)) (node (node (lf 7674638247921714299016) (lf 109963377180726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783081) (lf 123709085573265) (lf 16577650871)) (node (lf 1253401) (lf 12819325083) (lf 68725987057749) (lf 3211529)) (node (lf 29140078338053) (lf 55531042054213) (lf 1062977070778040516) (lf 3227973))) (node (node (node (lf 22541666230281) (lf 1376296) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 7315628109) (lf 132507192058031)) (node (node (lf 5704458259) (lf 136352327729216) (lf 5704458259) (lf 5704458259)) (lf 7084346957107568115856) (lf 5839167571) (lf 16846119099)) (node (lf 102265185853586) (lf 11658900736126696718380) (lf 1135028616763703500) (lf 3277079)) (node (lf 810742502202318980) (lf 117111747289221) (lf 9076870068535266394278) (lf 3244369)))) (node (node (node (node (lf 9798992004) (lf 3178861) (lf 9798992004) (lf 9798992004)) (lf 100616656707719) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 6198790635083801870468) (lf 123155906297886) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 14027448519) (lf 9445818464107210014896)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 4094074917) (lf 120960574963908) (lf 1007727)) (node (lf 53330676293663) (lf 860289795624386718) (lf 6510223393) (lf 3162407))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 360328107062231048) (lf 62129722466349)) (node (node (lf 783713206245908614) (lf 136350717116456) (lf 783713206245908614) (lf 783713206245908614)) (lf 62126769446959) (lf 62128917192777) (lf 2056419)) (node (lf 118209782161559) (lf 1107989974220161190) (lf 745555) (lf 1157561459784024256)) (node (lf 123705863905425) (lf 141300197728417) (lf 59930162520133) (lf 3326257))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 745551) (lf 1135039063399170220)) (node (node (lf 1204243) (lf 125356540198966) (lf 1204243) (lf 1204243)) (lf 132504104607919) (lf 132506252353741) (lf 140754200477928)) (node (lf 17593863946248) (lf 9224227824150620029082) (lf 12839492374438441861196) (lf 3260685)) (node (lf 10773348923201055662084) (lf 46734412128261) (lf 1062977070777794724) (lf 3211591))) (node (node (node (lf 79791760533807327459983364) (lf 1638472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 15906513101) (lf 131957436039342)) (node (node (lf 5704687641) (lf 123158724870216) (lf 5704687641) (lf 5704687641)) (lf 3959857203) (lf 5839151123) (lf 68726792364093)) (node (lf 1302559) (lf 106115557138605) (lf 6510272591) (lf 3195163)) (node (lf 30239724216359) (lf 1026932878649892996) (lf 9076870067985174806694) (lf 3227987)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 118211393151111) (lf 136904835670185)) (node (node (lf 1207006484530044932) (lf 136350046027806) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12819226791) (lf 13893165199) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 126458870415456) (lf 47832446984199) (lf 47832446984199)) (lf 12617949362) (lf 5839052823) (lf 141304224751809)) (node (lf 53330676293649) (lf 4362567728) (lf 141302345474209) (lf 3326247))) (node (node (node (lf 1543626759) (lf 109960827043856) (lf 1543626759) (lf 1543626759)) (lf 128104447402149) (lf 114912455614661) (lf 13429788193594314162220)) (node (node (lf 44532435656713) (lf 109963242962996) (lf 44532435656713) (lf 44532435656713)) (lf 62126769446957) (lf 101553901350691461298487368) (lf 1859763)) (node (lf 100615985488007) (lf 9076653868811560468630) (lf 14832853147) (lf 3227907)) (node (lf 1008911880453079184) (lf 1153027620231151776) (lf 59380406698052) (lf 3309875))) (node (node (node (lf 40133315338247) (lf 117657945423896) (lf 40133315338247) (lf 40133315338247)) (lf 1532077) (lf 1794255) (lf 62129856897103)) (node (node (lf 679955) (lf 138550679928886) (lf 679955) (lf 679955)) (lf 132503030833321) (lf 123709085524113) (lf 2056315)) (node (lf 10738671766) (lf 68723570860085) (lf 139103053766869) (lf 3178773)) (node (lf 125905692598437) (lf 11953940565911115702276) (lf 56631493189671) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 1867876) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 13758931085) (lf 62129856946225)) (node (node (lf 1243039680132431876) (lf 136352864600136) (lf 1243039680132431876) (lf 1243039680132431876)) (lf 3959840787) (lf 14295916691) (lf 563017030879117372)) (node (lf 88521357615255) (lf 864795044787683500) (lf 794655) (lf 3326235)) (node (lf 56628540153895) (lf 56630151028807) (lf 128108608659625) (lf 3277149)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 1035927981531652230) (lf 1035941177416278150) (lf 9150666052579047833768)) (node (node (lf 87420906365063) (lf 105564391079976) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 53331750412361) (lf 811091)) (node (node (lf 87421443301523) (lf 131956697071716) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 135254360342678) (lf 141303956250849)) (node (lf 10625756967207516225552) (lf 35738154827808) (lf 1153045214430625952) (lf 3260715))) (node (node (node (lf 10134560903) (lf 125353990062096) (lf 10134560903) (lf 10134560903)) (lf 128104984289417) (lf 128106595147913) (lf 132507057823917)) (node (node (lf 2951623176328392572936) (lf 126455917625396) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62126769446929) (lf 123709085573321) (lf 16712130775)) (node (lf 6715326495144419672198) (lf 12819341499) (lf 53332555817045) (lf 3318163)) (node (lf 55528357437477) (lf 1613893) (lf 130307766132933) (lf 3326269))) (node (node (node (lf 13745036271621) (lf 131951596797976) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 6241787981) (lf 7449927759)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 106114751733905) (lf 8265082710607389065360) (lf 1007707)) (node (lf 1270064574955216914) (lf 68723570810925) (lf 139103053717709) (lf 3293461)) (node (lf 99517413499013) (lf 125908377215173) (lf 56631426072614) (lf 3293515))) (node (node (node (lf 110510650499205) (lf 2064508) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 1695823) (lf 62129789599792)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 12148170899) (lf 1744981) (lf 139105067180253)) (node (lf 720663361889681550) (lf 106115691405471) (lf 712783) (lf 3293473)) (node (lf 56628003266567) (lf 56630687948871) (lf 136904835915977) (lf 3244383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb619686ad0669 0x141219ac2fb0661 0x3a496c6f10d36 0x24c603c892f8106) (w 0x24ce2ef86a1064d 0x94c49ac1ef0645 0x1ce43c1879d039e 0x1c39887370e66)) (q (w 0x24e632a8710926f 0x116404d80a3018d 0x24ee27a850a8147 0xc9249ec069029d) (w 0x1ac4285493f8d3a 0xc924a1c7051283 0x251e08a894585da 0x3a4a4c6d90de9))) (q (q (w 0x148a4a5c11f024a 0x102428ec51d0d56 0x25361f0850c8a47 0x253e38b871511bd) (w 0x253c48d872311d1 0x25463538704929f 0x246c47481ab1131 0xdfc1c2825a92a7)) (q (w 0x255e0d1815a92ab 0x1f624acc5a70bb5 0x68c447495b904e 0x257e0ad895d8362) (w 0x237a4b0c8270f35 0x694443496392be 0x258e0ad89630362 0x16ea4b2c6170da9)))) (q (q (q (w 0x183c2e349678d3e 0x25ae20785ea92d3 0x14824b6c6c70661 0xf64284496f881e) (w 0x25ce36c871092e3 0x1dba4bac4110a39 0x25de3fe876f904e 0x96a4bcc6110da9)) (q (w 0x1ab418b497b83a6 0x25fe3b1811a92fb 0xc8a4c0c2d304b5 0xf6428842898512) (w 0x261617083bc9307 0x1c424c3c4d50b45 0x18ec38649898d3a 0x1cfe39f87689317))) (q (q (w 0x19fa3b4c6b30e0d 0x20043ef498d8caa 0x263e12984510f42 0x1b424c8c6bf0da1) (w 0xbfc18b49938d82 0x265e30b86d2932b 0x3a4ccc2e10769 0xdc4384499b8822)) (q (w 0x94c3a187a2933b 0x267e279850a8f47 0x96a4d0c6a10b75 0x208c3b249a38dca) (w 0x269617d83168ecb 0x269e223846b0891 0x96a3b5c7430ed5 0x190438649a984de))))) (q (q (q (q (w 0x26b620885209357 0xcb24d7c303001d 0x195433d49b18412 0x218a4dac6251367) (w 0x6c445a49b78a8e 0x6c446d49b99176 0x6c446e49bb91fa 0xb8412549bd9212)) (q (w 0x27062d385ba937f 0x1a324e1c6230e19 0x1ae419949c58c76 0x1b8c29d49c78d56) (w 0x272e2ae85989393 0x19c23d0c7a104a5 0x1c9434a49cd892a 0x27462398458939f))) (q (q (w 0x4b44e9c123001d 0x27544a5888c93ab 0x2766363833293af 0x4ac4edc121001d) (w 0x1854170824893bb 0x105420588ec93bf 0x278e044815493c3 0x1bca4f2c2bb0739)) (q (w 0x27a631189e78db2 0x25224f5c53d0de9 0xbb419149ed86b6 0x27c61ef85ca93df) (w 0x1aea4f9c4f508b1 0x256c40b46e78dce 0x27de33189f588a2 0xe724fcc3bf0859)))) (q (q (q (w 0x1ac41449fb831e 0x27fe411873693fb 0x171c2e5827b0c9d 0xdb41ba825a9403) (w 0x1c4ff87da9407 0xfac50049ff88a2 0x281e1768310940b 0xc62504c8230fb5)) (q (w 0x191c2e34a0b85f6 0x283e32385c8941b 0x16ea508c6a10645 0xd1c1c54a138386) (w 0x1d021c5c18102fe 0xbfc07147418e86 0x1d3441287d68e87 0x16da50ac09708a2))) (q (q (w 0x3ca50bc5050d3e 0x9dc12d4a198002 0xcd418c8317070e 0x198c3884a1b85f6) (w 0x1aec29c86e8943b 0x28860e1822a943f 0x1bc2511c30104b5 0x1b8c35d4a258db2)) (q (w 0x28a60e185bc944f 0x234a515c6a30a09 0x164a516c8cf0c4a 0x1b42194a2f895e) (w 0x1bca519c4af1463 0xa941cf4a358c5a 0xaec1174a378d2a 0x28ee07c814e9473)))))) (q (q (q (q (q (w 0x1bc251ec3c70a09 0xd6c37a4a3f8c46 0x94a520c6d90a8e 0x1cdc39c879d8f3a) (w 0x1cdc0034a43800e 0xed239cc7390e6f 0x21ba522c297051e 0x11bc3284a4780da)) (q (w 0x10c2524c68f0d2a 0x127434a4a4b878e 0x23c431288f4949b 0x15c42bb888c949f) (w 0x294e23583ec94a3 0x79a52ac4f90dcd 0x1b42184a578056 0x296e3d1882094b3))) (q (q (w 0x1c40b88270e69 0x11943784a5d8cc6 0x2986523886694bf 0x854531ca230661) (w 0x299e17d831494cb 0x96a534c06d045d 0x12bc2194a6b841a 0x29be0f08a6694db)) (q (w 0x1bc2538c4af0859 0x8444634a738d3a 0x1a642db4a759142 0x29e63ed845094ef) (w 0x21da53dc36904b5 0x1a6c37a4a7d8c4a 0xac1f64a7f8a0a 0x2a0e13b83169503)))) (q (q (q (w 0x178c542c6bd0da5 0x2a2638986ce950f 0x21a2545c19510d9 0x12d441b4a8d81de) (w 0xbac18d4a8f895e 0x2a4e32485c89523 0x141254ac1030651 0x1cc40034a978a8a)) (q (w 0x1cce08387318e66 0x53a54cc57110e5 0xbb41934a9b820e 0x2a7e2bb888a953b) (w 0x1162550c53d0a15 0x3a551c55f0aae 0xfac2e54aa589ee 0x2aa63518518954f))) (q (q (w 0x53a555c02b001d 0x18943784aad80da 0x2ac60e1822c955f 0x1bd2559c0f90a3d) (w 0x20943b64ab58d3a 0x2ade1f585108edb 0x1aea55cc06d1561 0x1cda55dc4f70606)) (q (w 0x53c41180ff0212 0x1bda39bc4510fb6 0x1f6e31186f78db2 0x171a55ec2bb10f5) (w 0x11c426e4a5794ae 0x219255fc0cb0186 0x6840ad4ac18aee 0x3e41934ac38112))))) (q (q (q (q (w 0x2b1e094851e958b 0x94a564c5470de9 0x198a3cdc8270f36 0x151c4384acb94b6) (w 0x2b3e279851e959b 0xd2e1a6834b0d75 0xd36316835f0de5 0x1ff6228895b0ff9)) (q (w 0x572059c2990165 0xae41cf495b811a 0x29ee1b78a7a95a3 0xde2569c27706f1) (w 0x144256ac25504b2 0x13cc2864ad7877e 0x2b6e0c2839895b3 0x2b7628c869f0bb5))) (q (q (w 0xeec1db82cd14f5 0x1c1c2e0831495bf 0x1b5436886a70d5a 0x1acc13783148b83) (w 0x1e42570c2750e0e 0x81c4b0c25312c2 0x2b9638f86ce95c7 0x17aa573c6bd0bf2)) (q (w 0x2ba635e85f30b56 0x2bae00580090281 0x2642576c29f071d 0x13e428d4aef8e46) (w 0x4d427d852095e3 0x4d40074af38d8e 0x2bde34c86f095eb 0x19c41b4af98b6e)))) (q (q (q (w 0x19542f04afb80da 0x2bfe2d385dc95fb 0x1f943e2c8270f89 0x13402783329603) (w 0x2c160dd831c9607 0x263a583c4950cdd 0x177a584c65f0cc2 0x16ac2f34b0b8d3e)) (q (w 0x2c3e2ff86d2961b 0x271c19882970439 0x7dc2f04b118d72 0x2c5632a8afe9627) (w 0x2c5e0ae80230631 0x19f258cc6550bb5 0x1a642ed4b1b8caa 0x157426585a2963b))) (q (q (w 0xef416d8954963f 0x13142d04b21876e 0x2c9631286f29647 0x16f2593c3f30bdd) (w 0x160c44c4b298c4a 0x1442596c9131657 0x17cc3694b2f8a7a 0x17e436a4b318d7a)) (q (w 0xc5c19f8ad29667 0x12cc21a4ad38632 0xeea59bc06b166b 0x29ec4aa8b39851e) (w 0xb644aa4b3b86de 0xa8a59ec3b7077a 0x25541668b3f814a 0x2cf41b78a7b1676))))))) (q (q (q (q (q (q (w 0x2d0635983169677 0xdf41c082db04b5 0xcba5a1c3b7077a 0x2c2c28c4b45842a) (w 0x2d1e1f985de9617 0x16ea5a4c37d04b5 0x8c18e4b4b877e 0x2d3e025821a969b)) (q (w 0x24025a8c63b0e0d 0x14625a9c9030caa 0xa444d44b5587f2 0x2d5e02185ea9353) (w 0xc5c18e82fd1351 0x2c142de4b59877a 0x2d7635b831496b7 0x1a525afc6b70631))) (q (q (w 0x1a5b0c60709aa 0x1b0c2f547418e82 0x10d25b1c5ab0be2 0xb3c53d4b6580d6) (w 0x2da610c833296cf 0x2dae093812f1659 0xeec5b6c38114f5 0x160c44b4b6f877a)) (q (w 0xe3619f838c912f 0xcba5b8c1e50631 0xa5c1994b738536 0x96c5bac2fb066a) (w 0x26325bbc6a70dca 0x1b145a24b798966 0x2dee3628334968b 0xe3619a8b750719)))) (q (q (q (w 0xc625bec4130891 0x240a24a839506 0xaec1ca4b7f8016 0x2c161a88b049703) (w 0x2e0e15d82b91085 0x6025c2c59702b9 0x2e1e1c4832d0532 0x177a5c4c4b30d01)) (q (w 0x2e361fc8b8b8b4e 0x2e3e31186d70e0d 0xe325c8c6d70e15 0xbec18b8b751436) (w 0x2e4e1ef81e8871b 0x264a5cac3190a1a 0xaf44954b978e46 0xaf44814b99908a))) (q (q (w 0x17ec2244b9b9072 0x189444a4b9d89aa 0x6ac4aa83ba973f 0x2e8e25988289743) (w 0x96a5d2c55b0a15 0x220a5d3c37306d6 0x9641bd4ba98b06 0x16ac2f24bab84aa)) (q (w 0x2ebe012850c975b 0x2e725d8c12702ad 0x28243e34b9d8826 0x2d0a504c3d508a2) (w 0xef25b7cb6f16ce 0xeda5d9c36f05b6 0x1c225acc37116b2 0xf1c4914bb59346))))) (q (q (q (q (w 0xbfc0a24bb791f2 0x9e40f44bb985f6 0x11c0594bbb804e 0x2ef635f86cc8167) (w 0x25e25dfc6bf0da5 0x1af45874bc18e3e 0x2b861ba8ae0961f 0x2cf2532c6c514c9)) (q (w 0x1aac5884b3d834e 0x2cee0d38b3a9623 0x1a50dcb751435 0x1cd4003473d8e7a) (w 0x1e39d80068e6b 0x94a39dc79904a5 0x1ed417c42538f3e 0x1e7e3d982f88f33))) (q (q (w 0xbe23d9c7b705f1 0x1f5c22842f98f62 0x1ed63ec84508f63 0x11423dbc7dd08a1) (w 0x1f8422847d78fbe 0x1f663f784f088a3 0x13c23eec7f109e1 0x1fb427847df8fe6)) (q (w 0x1f8640485a889e3 0x16a23f6c80d0b51 0x202c2d447ef900e 0x16a640285a88fe3) (w 0x1f323c7c8250f1d 0x209439d47cd904a 0xbe641282f88e77 0x13c23d8c8250f61)))) (q (q (q (w 0x20942d444f1904a 0x1d6641387588b53 0x20423c2c8270f09 0x209c39a47f3904e) (w 0x1e7e413879e8e6b 0x1fba3dac8270f69 0x208c3a447ef904e 0x1d6e411875a8e93)) (q (w 0x1e4a3c3c8230f0d 0x208c3e347939046 0x1f4641187d08f8f 0x1f823ecc8230fb1) (w 0x20743c447e19046 0x201640e881a8f13 0x1eaa3a7c81d0e9d 0x207400347ab903a))) (q (q (w 0x94e40e8252800f 0x1d2a3dbc81d0f6d 0x20043af474b9002 0x1dd640087748ebf) (w 0x1f223bfc8010efd 0x20043e947c99002 0x1fa640087e88fa7 0x1cf23fcc8010ff1)) (q (w 0x20043eb473d9002 0x1d563e087548faf 0x1dda3c6c7c10f19 0x1f043cb47778f82) (w 0x1d863e087608f2f 0x1e023dfc7c10f7d 0x1f043d747818f82 0x1f06532832c8f5f)))))) (q (q (q (q (q (w 0xc42051c0090145 0x3a400c1c31342 0x144427b880787c2 0x21fa404c55b0a16) (w 0xf7c225480b86b6 0x7a2406c4d50c0e 0x204618c8a830046 0x181c26a83e30895)) (q (w 0x207608a83249037 0x844411c6c50bd5 0x1b9416b8376904b 0x18ec38687050d2e) (w 0x9fc38448278c12 0x11d435889a18c9a 0x156c4a1850b0a22 0x76c17f831894cb))) (q (q (w 0x135430a84489787 0x98c232898e978b 0x22fa5e3c5b90b76 0x1ce25e4c8b707f2) (w 0xafc1ce4bcb87f6 0x2f3e0ec8318979b 0x26843824bd185f6 0x2f4e26285989343)) (q (w 0xc42552caa50a15 0xb645a44bd58386 0x2d261de83b7059a 0xb345ebc3810775) (w 0x143a5a4cb49174e 0x1a745ea4bd9877e 0x194c3884bdb964a 0x1b5c5efc5ef17bb)))) (q (q (q (w 0xbac1924be18d5e 0x2f960ca8a2e97c7 0xa46148829d0185 0x1ec40e287c307a5) (w 0x16e25f3c5b90b6e 0x13a44ff4af795ee 0x12bc21a4be989d6 0x2edc47c806d17d7)) (q (w 0xdc44364bed920e 0x29841e38bea97df 0x164a5f8c87110de 0x6ec2dd4bf38956) (w 0x2fd6282869f063a 0x11e45fbc27b0c99 0x1ab43838709062a 0x9d44d14bf98d4e))) (q (q (w 0x290a4d1c70d0e12 0x1c225fdc1f303f2 0x7b41154bfd9682 0x299c5ffc32f0376) (w 0xbf418b4c0185f6 0xb64166825a9807 0x8c402980cc980b 0x301e11081bb1776)) (q (w 0x2f1a604c0fd0e71 0x1772605c6a105e6 0x30362d3865503ee 0x303e2f7840f0c41) (w 0x304625184ab08a1 0x6ec609cbe30635 0x30560a681490462 0x19ea06cc0d902bd))))) (q (q (q (q (w 0x1ac42904c178c4e 0x306e2b68c109833 0x304438886e10f45 0x2bfa60ec56d0cf2) (w 0x3f44ff4c1f83ee 0x169460785e69843 0x8840f682230b72 0x308e1798a42981f)) (q (w 0x30961168323038a 0x19cc3298677181d 0x19ec5c78710981f 0x24043618c0e971f) (w 0x16e2607c8ff03ee 0x3f43508c250452 0x303c1948323020e 0xad415588ff0cee))) (q (q (w 0x1cec3dc8364981f 0x309e0738a42984b 0x29e2600c6c71801 0x300c6024c298ada) (w 0x22440d3883e9857 0x30be0038766985b 0x39c01c8c31823a 0x30ce0a7822f01da)) (q (w 0x304a61ac1490649 0x204c31c4c138292 0x2fa428246398fae 0x39c0838740986f) (w 0x1d0261cc14f01da 0x30e461dc06100b2 0x15d42284c3d81ce 0x30fe60885930a8a)))) (q (q (q (w 0xc92620c56d187a 0x1e8c3a082f301fa 0x7140df81f503de 0xc92621c231045e) (w 0x311e07e8c4585ea 0x30ee6238c3b1885 0xcf2621cc151881 0x140af858d1456)) (q (w 0x1e8c10383670dc2 0x11443bb87970f7e 0x99c2b686270b6a 0x30061c18c009457) (w 0x8ba624c891119e 0x534515c2311456 0x195432d865d1892 0xc242c786810cfe))) (q (q (w 0x31260c583910dd6 0x312e09d83830661 0x1d02626c6c705f6 0x30cc07680e70202) (w 0x16bc3524c4f829e 0x164073874098a3 0x15b461f8c4f00c2 0x31264388c431892)) (q (w 0x312462189a51195 0x14fc2824c4390e2 0x314e103822a9893 0x18402c80e70e71) (w 0x128c61f8a79189e 0x270a61fc56d0956 0x164c34089c38a7a 0x31563518324989f)))))))) (q (q (q (q (q (q (q (w 0x81a62bc14d045d 0x1144515879700b2 0x15d432a865d0c4e 0x15b42c78b8f0d02) (w 0x62c4708c1518ae 0x28ae3758309032a 0x313a5c7cc3d1835 0x28ac6278b8f187e)) (q (w 0x21c433985890e5e 0x15145f94a2b9886 0x306e60283b2971f 0x4e461fc133001d) (w 0x313e60688789887 0x219460a8c0110d5 0x30064398a8b0316 0x114260ac0070eb9))) (q (q (w 0x2fcc251856d1876 0x21dc285853d0b26 0x4e40074bf389e6 0x315e35682ff0a3e) (w 0xf4a62cc4770135 0x316e2db85b9038a 0x31763d887f50aa1 0x2fcc4354c5f8a52)) (q (w 0x28ae5158c01134a 0x177a5f9c02b07dd 0x28ac4394c0183ee 0x157e2af89709457) (w 0x1a024b8c5a71631 0x12bc21a82310b6a 0xe7c4364c6180da 0x28ac1b88a8b06a2)))) (q (q (q (w 0x318e34e83229457 0xca419282231815 0x302e2ba852501f2 0x302c632c40f10f1) (w 0x319e2b68c0d0556 0x303463386c310f1 0x31ae0fa874098d3 0x5242288c6d8652)) (q (w 0x15d428283cd07a2 0x1394623856d0b1a 0xf1c21a4c6998d2 0x31a45f84c6f80da) (w 0x7d41934c698442 0x3b40fa8c2298e3 0x308e6238329064a 0x19ea634cc6910ed))) (q (q (w 0x31344354c738c46 0x62c4328a8b18eb 0x28ac4398c6918ef 0xe0c1d94c6990e2) (w 0xa94560886b18f3 0x53a63dc2bb10da 0x20ca63ec0590202 0x2b0463fc1a7189a)) (q (w 0x21b2641c2bd1903 0x310463d8c830576 0x21cc63488711456 0x31a651582bb17de) (w 0x319c1f98a3310dd 0x1b0c155856d1816 0x3022633cc0d10f2 0x31ee1938c09820e))))) (q (q (q (q (w 0x13cc63c8c6710d5 0x2a2c43b887310ca 0x28ac15281850316 0x31944374c6798d2) (w 0x31e629e899e98cb 0xaac60e8c838b26 0x28ac4398c85856a 0xc92633cc6718d2)) (q (w 0x2a2c6424c878206 0x31a4633837111ba 0x25d2515ca2b0576 0x151c51249758272) (w 0x232446b8a2d18cf 0xaac0a48c2298d3 0x18942db4c23856a 0xa940c283bc990b))) (q (q (w 0x32262c486730e4e 0x322e1528c810779 0x189460e8c0f0cf5 0x322c620890711fe) (w 0xad415582bd1912 0x303e2c486730e4e 0x2264644c5470b25 0xeec1c18577183a)) (q (w 0xaac15e8c81054a 0x2c9260ecc77056a 0x241c47f8c818db2 0x19cc60e8c689917) (w 0x30746118c40983b 0x1c9c60783511916 0x319a607c5890ce6 0x238446d8c1d8c4a)))) (q (q (q (w 0x303e15d8c0f11d2 0x1cec611c7b906c1 0x3042633c33b1883 0x164c36d833b0f46) (w 0x2bda645c6fb0de2 0x303a646c6250a8e 0x1ec46114c0f9456 0x128c25586db0676)) (q (w 0x6fc34086fb0de2 0x323e2a38c8d0c4a 0x21fc1c8830910ee 0x324e245867e9923) (w 0x32466078a2b1921 0x2f9e34c86db17cd 0x12ac5f3858b0de1 0x189463086810946))) (q (q (w 0x324448388ff0947 0x23825f3cc0f1456 0x323a630c195191e 0x21fc6308877073a) (w 0x6541ce4c618612 0x2f9c63088db191f 0x1bc25f3ca2b181e 0x1634607c6fb18ce)) (q (w 0xaec15582b50c4a 0x320a630c87f0612 0x21fc3128c8b0b16 0x21dc63082ab056a) (w 0x26b2630cbe71456 0x1b7437a49ad8272 0x21fc251887698cf 0x28ac5f384ff18c2)))))) (q (q (q (q (q (w 0x189451244a390e6 0x2f9e361851a9457 0x1c4257ac13d15e9 0x1b5c5ee4c61850e) (w 0x1364641c7070d26 0x20ac38d83711917 0xa940c9887b1516 0xe43984c918c46)) (q (w 0x39c2da814f045a 0x12ec282806701da 0x204c3d887e909d2 0x11842418637101e) (w 0x324443f4c958b26 0x32462118263192a 0x1a4a64bc69d1869 0x190c64cc7110ca6))) (q (q (w 0x13641dc8955192e 0x20ac432871b06e2 0x64c43d8a8b18ee 0x8b264bc1850316) (w 0x326e02c814f0072 0x11444328c3d18e9 0x31d6241856d0aee 0x12ec64ec7b50fc9)) (q (w 0x327c15c886c993f 0x164c2418c750ada 0xf3421182a5192e 0x21fc2518c91142e) (w 0x18dc3f987a698eb 0x32461318461058a 0x325e437858f18dd 0x32863d8880f0c6d)))) (q (q (q (w 0x28f2651c26308c2 0x98c6518c9509d2 0x21ba64ac5930906 0x325c64a8a17078e) (w 0x322a63ac4a318ea 0x64c43d882b0e36 0x25541dc4c8b86e2 0x219438d8c958c86)) (q (w 0x6141b88c8b10f6 0x21fc645ca8b0316 0x302c1f98432992f 0x1a9c36b8c610b1e) (w 0x25542b686430e0e 0x2194279871b0772 0x21c44378a6110f6 0xa94110837118ee))) (q (q (w 0x2986545818b030a 0x3182605c2631941 0x101a652c28518c6 0x2f1c11685a7007a) (w 0x3294162824f04be 0x15b43da87a70f9e 0x10cc1e18ca7890e 0x1e92654c58f086a)) (q (w 0x32b61628cab8e76 0x235a657c01d0b79 0x22640368c4d1952 0x325c53088f911d2) (w 0x128c0ca818b0326 0x320a530cc75054a 0x1c6c1dc89550c86 0x88c1914c9791a6))))) (q (q (q (q (w 0x32a62db85bd0d42 0x32ce64f8cb188ba 0x325c648cca51922 0x32d61c8849d054a) (w 0x313465a8c9118fd 0x146a648c3710722 0x224c65ac6c3081e 0x327c22e85b70b4e)) (q (w 0x324444584f31946 0x108c24185770ada 0x18de1318636996f 0x155c65cc40908b1) (w 0x13cc2af850b0a3a 0xbcc1914cbb9192 0xf4c3a087ca997b 0x7144ff4cbf803a))) (q (q (w 0x41c6508cbf0b7a 0x32ec660c56d01a2 0x12b40a780f9134a 0xdc465b80670566) (w 0x32de21185930906 0x8544458389167d 0x240c480825b0cce 0x2cfe3638acf1072)) (q (w 0xdb459f8ca91975 0x53c07c831d06ea 0x16f42d381bb0452 0x327c22e84610b6e) (w 0x32ea59fc423054a 0x3e46608acf0d8e 0xacc256814f11b6 0x15b459f80670572)))) (q (q (q (w 0x2cfe21184830aee 0x32ee0a78227064d 0x1cd4657c1c5195d 0x1a8465d80fd020e) (w 0x1f143f9863718b6 0x2cfa3e2c4bb0fca 0x164c63a84a3196e 0x31fc64b47f394c2)) (q (w 0x296259fc371110a 0x114465387410796 0x1b40a780d1020e 0x316e2b68483193e) (w 0x316c2538c911111 0x120c24e82a5167e 0x15dc4d2856d0722 0x33044634c9186e2))) (q (q (w 0x12c415984ad029e 0x120c4d28c9100ce 0x6ec5484c9186e2 0x324664885929523) (w 0x23cc371841508b1 0x14942d285a70d76 0x117436382fb0b6e 0x328c279813b08b6)) (q (w 0x23ac4448c9f118e 0x4743b58450992f 0xa0c1624ca79936 0xe643d8825b0f4a) (w 0xc741a8837506da 0x34465381bb04be 0x325c03684a7029e 0x15b42bb84830946))))))) (q (q (q (q (q (q (w 0x327c6518cb0992f 0x32a41e589fe9963 0x53c65180d1020e 0x325c658806d094e) (w 0x325e2b684830946 0x325c15c84b111b1 0x31d425187f31922 0x53a3f9ca610b26)) (q (w 0x19c15984ad1982 0x32462b684831966 0x324425884a718b5 0x22641c88c4d11ae) (w 0x120c2b68ca30aee 0x1b1c09d8ace98b7 0x226464bc8d71923 0xf2c3ab80f69963))) (q (q (w 0x32a422e87c50f62 0x23a415c8cb1188e 0x15dc2b68ca318b6 0x1f1648384830612) (w 0x2bd262dc6a10bbd 0x328e2798acf129a 0x29842c987f30f89 0x11423e2c4a318ea)) (q (w 0x18c416287f38f5e 0x15d43788c6104c2 0x298636c89490ada 0x298263ac2850651) (w 0x263a654c1950326 0x31845308cb186aa 0x164c241894904c2 0x1b6437886310ada)))) (q (q (q (w 0x16c42ef86629967 0x326c01c803b0e22 0x19c0a780e7023a 0x1d9c63085771966) (w 0x15b43eb881f0f6e 0x120c36c86f10c62 0x120c2288c3d0b26 0x1bc4318856d0b26)) (q (w 0x407b4cb78db2 0x1edc3ab8767023a 0x19c0a780d10f62 0x164c24183091966) (w 0x1bc4318856d0aee 0x32c208eccb70db2 0x32c613086d918c2 0x198c659c5a70d49))) (q (q (w 0x207c4c7871105e6 0x3443db87dd0fae 0x32c45308067029e 0x9843188cb7023a) (w 0x25242b686f118c2 0x164c24184a30db2 0x298613086fa823b 0x32c631883cd142d)) (q (w 0x2be265bc35518cd 0x1eb257cc63108ba 0x2c0425d4cc18f92 0x305660a80f69603) (w 0x1f142518ca90239 0x1f1601d85de823b 0x32a6143828515fd 0xc72661c5a70b71))))) (q (q (q (q (w 0x122c2ed4cc594f6 0x1d02664c487198f 0x8a40e2814f01a2 0x33361b8887e9997) (w 0x1f12667c3711349 0x1ce43d447c58072 0x334e22e83d299a3 0xc6a66ac5a70b6d)) (q (w 0x33664748cd79406 0x234a662c2fb198a 0x336e46b88c50e36 0x1d643da854501ed) (w 0xa0c06882c50f4e 0x8a40e28cc5029e 0x1d6618481bb04be 0x331623184670b79))) (q (q (w 0x1ce43fb80e70aa1 0x28722a8ca790f6e 0x1f5c34c881f18c2 0x33146058cc30b72) (w 0x15d4294858d0eb2 0x2fc2348a148eb3 0x3440e28c31006e 0x28546628ca6942b)) (q (w 0x19c159814f01a2 0x14a42bb85750eb2 0x336c3acc58d0b16 0x1cd250ac4a3023a) (w 0x53c3d3810701fa 0x97c11481c5058a 0x746108cba994f 0x302c2dc85bd0d42)))) (q (q (q (w 0x25a610cc9b198a 0x1d3404e80bf08d2 0x3f439a87310ea2 0x714653814f020e) (w 0x15d4610825f0452 0x16342c585290aee 0x128c50a8469994a 0x163408e4a15823a)) (q (w 0x31fc64a870c9843 0x2314469888506e2 0x14f4152875911ae 0x6ec64d4c7f8aee) (w 0x1acc657831b1862 0x1c3438480d10c46 0x23140338371029e 0x11a43ac8c7f11ae))) (q (q (w 0x1c22234c53d0aee 0x1d661b8831b0d66 0x285408e84a308d1 0x119c60544699842) (w 0x30861a88398942b 0x31fe0ca81bb063a 0x1a643da88171439 0x325666285b91986)) (q (w 0x14a42ba8a1518fe 0x11a4153811d0946 0x2856666831c88d3 0x179263fc4670b6d) (w 0x169c3e24ca7881e 0x336e279850e9977 0x25c162858b017d 0xdc3ae874f0f56)))))) (q (q (q (q (q (w 0x53c0688c1501ee 0x97c11481c50b1a 0x1b6463085490a8e 0x1e442ba87b4806f) (w 0x742dd85a7040e 0x8b40a780d1182a 0x1d3e64d86d918c2 0x326e31982610de5)) (q (w 0x8b43a781f71439 0x1e9440b82c500ce 0x16342ba87b10f6a 0x15242a38309006e) (w 0x1b6464d8c610a82 0x1d3e3d88756806f 0x7140a780d101ee 0x1bbc1cc4a1d8452))) (q (q (w 0x6542ba8a1d192a 0x15242a38309006e 0xde36c8c610a82 0x1bb42d8c5b10d49) (w 0x325653b86f2943b 0xe6264dc0d11829 0x1dbc0af4cdd86aa 0x3386258843499bf)) (q (w 0x128c08e803708d1 0x16454d403790ee 0x11a600d822c823b 0x263a530c26314c1) (w 0x1841184ce38aea 0x328c47c4061838a 0x25ba651c6c7120e 0xdc1ce4ce589e6)))) (q (q (q (w 0x53c01c8c9a99cf 0x31345604ce9845e 0xcd2675c86d10d6 0x339c6754ced8d8e) (w 0x14f44cf887099cf 0x1ce42ba8a7899d7 0x339c07680e7023a 0x163467585450a7e)) (q (w 0x33be09d833699cf 0x16f2678c56d0f69 0x1ae428f4cf38376 0x39c39c87e699eb) (w 0x1f9e02c80670976 0x285a67bc3511291 0x147267cc45d08c2 0x33f607c8cfb87e6))) (q (q (w 0x8bc282803917d1 0x10d467c849f029e 0x33fe03683c701da 0x1414680c6a31869) (w 0x8bc0f78c0f0b6a 0x21b2607c231037e 0x2c02681c037073a 0x1472580ccd308ba)) (q (w 0x11644a684091886 0x1b46744cd38aae 0x12ec67887e49a0b 0x2be4241806719e3) (w 0xc246744d078b26 0x341e0308d0719d3 0xc9a678c48319e1 0x16f435082250296))))) (q (q (q (q (w 0x2c0467884610b6e 0x896030848300ce 0x234c41982e5167d 0x19c24e822511ae) (w 0x89446b4b01934a 0x89658083711946 0x33a2580c6e10e21 0x341c2bb822500c2)) (q (w 0x1846818d050b26 0x339c01b84a30612 0x1434239856480c3 0x27404b80bc844b) (w 0x8bc08181bf03de 0x1d34033814f0462 0x1cd439884bb0ea2 0x30f408e80e70fd6))) (q (q (w 0x1f9c619409781da 0x33e424180970aee 0x128c67f80ed0b26 0x1860308ce7006e) (w 0x315c18d40979516 0x13644a68c0709e6 0x2194437882b1856 0x326205ec4f30e4e)) (q (w 0x21bc41584d905ca 0x1bc431180bd10f6 0x322a05ec6eb0db2 0x21ec437882b05ca) (w 0x162405e82e590fe 0x2f60c9818b030a 0x1d361a889491999 0x31dc438814d181d)))) (q (q (q (w 0x2f417281950612 0x126a05ec74d0326 0x29c2648665082a 0x1f9e0af833c85cb) (w 0x6ec5338c1310d5 0x1d3405e806d0462 0x128c6738061012e 0x11844964037806e)) (q (w 0x204c31a406188ba 0x2f613580978fae 0x21da251c461012d 0x31f46134037806e) (w 0x188c34b474d81da 0xa9c15887a08fd7 0x199c10a85e6967f 0xde01b8872980f))) (q (q (w 0x1bc2607c3810769 0x2a0c5ca4c278c62 0x14825cac94d05fe 0x1b1c2088c2b827a) (w 0x315e27485049867 0x1c2a1c3c38704b5 0xf2c2184c8b8dca 0x339e0fb822c9947)) (q (w 0x177a674c6e308b1 0x7dc2d381070806 0x33c653c87d1029e 0x32d267fc4e50a09) (w 0x5f40634d0389e6 0x103c224417d819a 0x341e3e987a09a0b 0x342626084cd08b1))))))))) (q (q (q (q (q (q (q (q (w 0x142c286847307dd 0x1592686c00b1a17 0x1b943834d0f88ae 0x344e61e84509a23) (w 0x345635f8a3b0719 0x31f407380ed0e71 0x345e1df843098fb 0x1afc2798a3b0a3d)) (q (w 0x291c68a886a9477 0x27442864d15806e 0x15b43eb49d18a16 0x332c1164d198aea) (w 0x30a261dcc3b023a 0x332e6048c298aea 0x346e19483cb0786 0x10d261dcc3b08a1))) (q (q (w 0x30ec68d8d1d894e 0x53a61dc5750ada 0xf2c1e18c291812 0x1f442038a589a37) (w 0x7dc68e85751852 0x23fc61d81f51a36 0x291c01b8a3b11d6 0x13a46244c3b9a2a)) (q (w 0x151425385929893 0x127c2538d129a37 0x21bc1e3856d086a 0x34545238c3b10ee) (w 0x30ee24784dc948f 0x2cec56f829f14f5 0x164a59dc1a7167a 0xb3c12d4d13895a)))) (q (q (q (w 0x7dc43c4d1585b6 0x347e25888389a3b 0xdc52387211321 0x348e1f985249a43) (w 0xf1c5fa4d2581f2 0x267c29e8a249a4f 0x34a638b88f9149e 0x28ee694806d1475)) (q (w 0x1b6452785470de1 0x17aa527c8eb11f2 0x24aa694c5250d6a 0x2fb6693854717da) (w 0x248c644c4af1911 0x2fb65278bed123e 0x2fb46668c8910f5 0x1c5c51d8a4f10e2))) (q (q (w 0x28ee6908a47006e 0xda4dac4af1369 0x1ae418b4a479322 0x28ee51d8a46949f) (w 0x291e5fa835114fd 0x2fb62a38625142d 0xa401280cd1055 0xc741f78c3b075a)) (q (w 0x14344cf8aab08e6 0x13cc68687210836 0x13cc5df861b0a36 0x21da5fac7210d7e) (w 0x1c845fa887b17e2 0xdc11085891516 0x264451d8193030a 0x279443d4a3b806e))))) (q (q (q (q (w 0x25325fac86d17e3 0xf742254c3b89e6 0x3226207851c87bb 0x2b3a690c4090a35) (w 0x26b40074d2b8266 0x26b62798c3b1a56 0x34ae4d383f1088d 0x86a696cc3b001d)) (q (w 0x34be2f585e50536 0x138e22489a709c5 0x34c622480250885 0x110a699c1f71529) (w 0x15dc4424d3587e2 0x1b4c3088bf49a6f 0x2fd651d80370d7e 0x8aa69cca8303d1))) (q (q (w 0x11f465c4d3b83ee 0x10e4286447d8876 0x13cc28d8d3d89e6 0x350636c89389a7f) (w 0x3a6a1c5350dd1 0x13cc6198d3d15e6 0x88c33e4d3d9876 0x34da6a2c5b915fe)) (q (w 0x22524d6cd3d135a 0x147269ecc4d0aee 0x3a6a3c411027a 0x15dc4494d4989f6) (w 0xcbc0f68b151a97 0x17fc36889a5074a 0x313417d86bf0da6 0x35362bb8890874b)))) (q (q (q (w 0x1c846268d3d074a 0x26b463486bf0da2 0x1b4c36887170e42 0x28ec01b86bf17ea) (w 0x1afc69f86d2874b 0x33c40338c9e935b 0x164c2b68575184e 0x249449585470db2)) (q (w 0x2402613c91f1206 0x31a66068929183a 0x1a841f98ac50a39 0x19540fb85dd0bc2) (w 0x26b46138c69123a 0x1c8438b85ff074a 0x1afc5fa86d10da6 0xe9601b8a3b0846))) (q (q (w 0x21dc63b8c4f10f5 0x1b4436987210bfe 0x1afc51d83a51516 0x30a01bc873006e) (w 0x40c44643a5813e 0x169c32a8d448bff 0x28ee248866e935b 0x3382562c7d5080d)) (q (w 0x121c2164bf580d2 0xe72627c49f184f 0x32a41ce42ad855a 0x31de1fb8cc698d3) (w 0xfba64fc3f30a35 0xf42014ce188ea 0x34f60fe832299e3 0x302469fc201064d)))))) (q (q (q (q (q (w 0x35163d0879d0e7a 0x353e24284810bb5 0x354606580210191 0x7326a9c209065d) (w 0xd6c3794d5584ce 0x35662a984589aaf 0x158e2b484550ac5 0x15a639d880f0c69)) (q (w 0x356e00387670231 0x18446aec7210da9 0x32c010809a9abf 0x12fc2d040218192) (w 0x358e38a86d09ac3 0x3a6b2c6250cf9 0x20c0ae4d6780f2 0x35ae38e8b589ad3))) (q (q (w 0x358a6b6c7190e09 0x156c2884d6f8d82 0x35ce31d87049ae3 0xdac5d38d1517ad) (w 0xf1c5234d759686 0x2da63628b68948f 0x27aa6bbc12f02ad 0x1045ab49eb86a2)) (q (w 0xccc020815896af 0x35ee31185b69af3 0x35d26bec12f0a3d 0x1f40ae4d758e36) (w 0x360638b86d09aff 0x1a026c1c7130da1 0x182c3694d85896a 0x362625a85929b0f)))) (q (q (q (w 0x1afc6c5c4fb0a3d 0x363e092815a9b1b 0x176a6c8c0710342 0x3a6c9c65707ee) (w 0x170c0f44d95823e 0xfc0ae4d978056 0xebc18e4d9982ae 0x366e012802b02ba)) (q (w 0x172a5c9c3e11725 0x1f0c1ea4d9d96be 0x34e418c4d9f8e62 0xa64362821c9a73) (w 0xb6616c83b29b43 0x368e31f81e10b91 0x1d3a6d2c5ab0b91 0x1814367474f893e))) (q (q (w 0x17cc2d585c69b4f 0x2dce14f8b729b53 0x36ae0988137001d 0x14426d6c4f30a41) (w 0x1c4c6d34b939726 0x36c6025821c9b5f 0x36ce35e85f30d9d 0x32826dac7171321)) (q (w 0x4243a04db784ce 0x25446d74db981fe 0x169c64249518c76 0x306e0d38c1a990b) (w 0x2cd26ddc3df0a11 0x2e4c18c4dbd80d2 0xcb4147821c9727 0x37062ad870c9b7f))))) (q (q (q (q (w 0x6026e1c4d50d2d 0x2d226e2c32d008e 0x280c3834b498366 0x372609e8dac9b8f) (w 0x372e1ae8a61073d 0x14626e6c4d50b41 0x16ac35d4dcf8216 0x374e1ad8bda9ba3)) (q (w 0x2aaa6eac6d90d49 0x375e18e831705fe 0x6942ce4dd98a1e 0xa8615081809bb7) (w 0x167a6eec4d50b31 0x378638c8ddf89b6 0x166a6f1c1db0639 0x1b0c6534de5893a))) (q (q (w 0x37a60c6839c9bcf 0x14826f5c1a302d1 0x9ec0f34ded8d86 0x37c60d181569bdf) (w 0x25ba6f9c08d02b1 0xf7c286496f8d86 0x34d66988d349beb 0x37de6e184d50c82)) (q (w 0x55a6fcc4c70b41 0x1afc28f4dfb8362 0x37fe1768c869bfb 0x38060d0808702a5) (w 0x380e28584730a19 0xe72112c2250a15 0x1c8c36a4e058572 0x38262ac85109c0f)))) (q (q (q (w 0x382e28d804d0a3d 0x4e4706c4170a39 0x1afc2798e0a9c1f 0x384e09c85249c23) (w 0x1722572c6bf15c9 0x16fc3664e158c76 0x385e4a18d710d56 0x157a70cc0770491)) (q (w 0x105c2924e1b89e6 0x387e4aa83b29c3b 0x382a710c6b10e11 0x1672711c6a70d62) (w 0x389e38e8e258362 0x1442714c1890731 0x13ec0714e2b87be 0x3442716c12305fe))) (q (q (w 0x4b47064d118c76 0x206e041881a9c1b 0x2672717c4f71be9 0x13cc5f34e318e3a) (w 0x1c12719c41517cf 0x20c2224e358d62 0x38e60d885a09c6f 0x251251ac35d1469)) (q (w 0x12cc33f4e3b8216 0x9fc3274e3d857e 0x390627c8e0a9c7f 0x19fa721c6010da5) (w 0x13ec4b74e458576 0x392604688109c8f 0x130430383df0885 0x19a43474e4b8812))))))) (q (q (q (q (q (q (w 0x393e096851c9c9b 0x115c728c41f0a35 0x1412729ce030aca 0xf7c66d4e558a8e) (w 0x396627c851e9caf 0x171a72dc6b50b8d 0x37be35a85cb1bde 0x56a72ec4d50895)) (q (w 0x39860958e5f80f2 0x167a6bcc12b1af1 0x1c644c54e63893a 0x399e36383369ccb) (w 0xcca734c55b0a11 0x940ac4e6b8422 0x39be36086d29cdb 0x2a22738c6c7159d))) (q (q (w 0x1b046c34e738bf2 0x39de046815a9ceb 0xd3a724ce4902b1 0x76c5054e7982c2) (w 0x39f603f84449cf7 0x110c698847507e1 0x147c20d8d489cff 0x19ba6a4c6c30a3a)) (q (w 0xbf418a4e81852a 0xb1c4c04e8383b6 0x3a16362832e9303 0x1082743c4e70a31) (w 0x110c22584950086 0x3a2e29484509d13 0x1b0c6724e8d88ce 0x177c145820299cb)))) (q (q (q (w 0x16ac4124e8f8bb6 0x65c0c7882c9d23 0x3a407887409d27 0x3a5e2a38a7e9d2b) (w 0x27223a1c4f70e85 0x5b24e4c55509f2 0x132c22c4347868e 0x1d047464e99897e)) (q (w 0xc4437a86f30036 0x11409380b09d37 0x5fa058c0b3065a 0xd7c37a40b3868e) (w 0xd1e2fb8e9082ff 0xd7c18882670df5 0xc9c01e85189d23 0x205c3314e9d822e))) (q (q (w 0x3a8629e89489d3f 0x2c325a5cb4b0a1d 0x188c2dc4b0d842a 0x3a962ad899e9d47) (w 0x1c1a753c6b90631 0xeda754c55d0c9a 0x13cc6fa4eab8346 0x188c1a8870a9d5b)) (q (w 0x329e2d58ca69d5f 0x1f72758c4650859 0x6c41dd4eb38f6e 0x3ade31a86f29d6b) (w 0x2e5275cc1b112b5 0x68c70f4b9589ee 0x3aee1b48e829c3f 0x179c75ec4950839))))) (q (q (q (q (w 0x3b0603b81529d7f 0x3afc4124ec38256 0x84c20985ea9d7f 0x3b1e0ea824a9d8b) (w 0x38a764c46f0b8d 0x38845d2416182c2 0x1b145864e218ab6 0x119c22f8680961b)) (q (w 0x18941ad89e69d97 0x3b3e040815c9d9b 0x391a4e1c3511385 0x133c34b4e478246) (w 0x136c2d04ed18c82 0x13cc6fe4ed3835e 0x374635e8dd09bfb 0x25426e4c6c71b91))) (q (q (w 0x155c49d49518e26 0x32c62a58cb09277 0x2d22156c18d0559 0x1a9c5f04b498e3a) (w 0x343e2298d0e97c3 0x37da5c9ca831725 0x1aa42f64df78e32 0x13dc68645e98bd2)) (q (w 0x33e622f8cf88bdb 0x18257cc45f15f1 0x151422840618a96 0x169c5094d0d8a7e) (w 0x2bec4fe88529427 0x28f44e18a2893fb 0x7dc4f749c39002 0x3b5e654822a9dab)))) (q (q (q (w 0x3b660fc80590459 0x2a2276dc6c10d9d 0x11d43864edd8c26 0x29363298a4c9dbf) (w 0x1724770c4731501 0x254631d89510b8e 0x3b8e27780ff0a31 0x184c76d4ee587f2)) (q (w 0x3b9e19c83229db7 0x28461438a110bb9 0x170e01585c307dd 0x176a774c077001d) (w 0x3bb62d38eeb87f2 0x1c32777c4e517b1 0x1782778c64306ea 0xfec32a85190072))) (q (q (w 0x11443eb87410fe2 0x141234fc69f0afe 0x1d046cf84510a86 0x43c17a83269de7) (w 0x152c52f85049deb 0x1cc43ab80f29def 0x3bee12f81d09df3 0x57277ec12302ad)) (q (w 0x8347294eff8362 0xeac5bf824114f6 0x57428581590346 0xbec35680810012) (w 0x25340ec831d06e2 0xeea729cbcf0d72 0x38640074f019302 0x3c0e10582409c33)))))) (q (q (q (q (q (w 0x3c782cbc30bd9 0x246a783cd9912b6 0x14f41a883711292 0x3417f8aa5062e) (w 0x160c4474f099ca6 0x4b44848f070346 0x3c24007807702b2 0x394c70c4f079ca6)) (q (w 0xeac11d815c9c33 0x386404685ec9e13 0x386678481db0492 0x292422b842109c5) (w 0x48c14d820d044a 0x3c12d84f70bda 0x2604781825a844b 0xda417f800f00ee))) (q (q (w 0x394c18e831906de 0xda41d782249e07 0x74c0ed8e5306e2 0x5740d682370466) (w 0x3c0c11a81590096 0x375c56c8bb8844b 0x68c0258225062e 0x3c0c11a815d02b2)) (q (w 0x8ce0d18a50844b 0x8de487862515ed 0x8dc2b98b9f15ed 0x36641198f06846f) (w 0x8ce03b8159025a 0x394c18b82ff001e 0x242c11b891294a3 0x20b425a8894846f)))) (q (q (q (w 0x277c11b85930ae6 0x3c29e85ed0246 0x6b40d18233154a 0x8f40ae8159030a) (w 0x89452883711c32 0x3c1c78181bb03b6 0x12c447a42259ca6 0x45c77c4233896a)) (q (w 0x19fa11bc10b021e 0x18e24efc2850516 0x294633d867f04c6 0x1bd23eec52f0fb9) (w 0xe408d4b9f86ba 0x147270cc3250646 0x1472729c04b009e 0x263a781c03f0086))) (q (q (w 0x16ec2dc84650c52 0x1b0c2078af09e0f 0x39f61f08e7c9e13 0x1012785c93f0e21) (w 0x263a786c7410faa 0x1162787c5790afe 0x1c12268c4d1098e 0x143a788c9a10c92)) (q (w 0x6240a74f138d6a 0x1afc5444f15820a 0x3c5e3068e6e9513 0x210278cc6bf1b05) (w 0x240a78dc85d010e 0x249278ec9070e26 0x81278fc65b0cbe 0x329a790c73d0f2a))))) (q (q (q (q (w 0x1e541014ca78bea 0x3c8e06887c50e7a 0x16ac10885f70bcd 0x3c9e39887449e4b) (w 0x3ca60e7873d0f15 0x3cae3ce87930405 0x1772796c4af0cfd 0x147a797c3270d42)) (q (w 0x3cc627d86c7026a 0x158276fc4731dbd 0x1586383870d0dc6 0x3cce12480230485) (w 0x214a79ac6b30e09 0x21925d1c85f1746 0x3bc4384f37830e 0x3cee78181549e73))) (q (q (w 0x1532738c12f1ce1 0x3ca279ec7b10fea 0x173a794c3110036 0x120c33d4f3f83c6) (w 0x19842f04f418cb6 0x3a543f083fb03fe 0x3d0e4c7845114f2 0x3d1612a825906ed)) (q (w 0x3be27a3c1c90621 0x15ac53c4f4981a2 0xa1c3314f4b8ade 0x3d3e14080989e9b) (w 0x5727a8c3c113fd 0x3d561f68f53804a 0x1442735c6c51cd5 0x1adc1a74f5787c2)))) (q (q (q (w 0x7b45934f598d5e 0x3d6e10d85ee964f 0x8c27aec0430839 0x1ae42864f5f8386) (w 0x36647b0c3171bae 0x179c02785e49ec7 0x29e43e884049ecb 0x384e20d8e129ecf)) (q (w 0xc8a7b4c12f0665 0x19547964f6b8baa 0x3dbe08b89fe9edb 0x2c227b8c6551ac9) (w 0x164a7b9c7110afa 0x61c0a74f758326 0x3de635f8d869eef 0x1afc70884f31ca1))) (q (q (w 0x3dee67d85e09ca3 0x8ba7bec62d131d 0xfcc4b84f7f83ee 0xcbc6d883309f03) (w 0x3e0e4a68d389b63 0x8927c2c0831dfd 0x6cc2d14eb99d72 0x3e261f985e89f0f)) (q (w 0x32027c5c067045d 0x1a8c6e74f8d86a2 0x295c2e44f8f864e 0x3e4627786a494af) (w 0xe727c9c12f02b5 0xbec69c4f958312 0x3e6615283969f2f 0x3e6e0858c551b9d)))))))) (q (q (q (q (q (q (q (w 0xcb27cec9c70a3d 0xbec1974f9f824e 0x3e8e28b83289f43 0x9ac2dc4fa59716) (w 0x4a40a94fa784ca 0xd4c1ac87a29f53 0x3eb60fb8a209f57 0xc8a7d7c7391851)) (q (w 0x1f5262dc1f718b6 0xd744c74fb18e82 0xf1c5094fb386aa 0xbd439a897e9f6b) (w 0x3ede0e0823092ff 0x2c2a793cf2700dd 0x1e72585c401022e 0x150c3784fb98f0e))) (q (q (w 0x7dc7d24fbb8db6 0x3ef635683149f4b 0x316a7dfc06d0461 0x8727d1c1f71f46) (w 0x107a11cc0410472 0xc3c1cf4fc1809e 0x3f160e18cc29f87 0x1cf43ca4fc78c4a)) (q (w 0xfe44b84fc99d1e 0x14740278b109f97 0x3f3e0dd82309f9b 0x6947e8c12902ad) (w 0x3f56024841e9fa7 0x3f5e07580e51a89 0x291a7eccc090f39 0x35542db4fdb8a8e)))) (q (q (q (w 0x3944ff4fdd8b76 0x3f8617783109fbf 0x326a7f1ccbd1959 0x1f2c1eb4fe5803a) (w 0x15e44ff4fe78e82 0x3fae2a18c569fd3 0xac41184fed878e 0x327425e4fef837e)) (q (w 0x145c0858e8e993b 0x16ea747c5a71976 0x2e2a7f8c1c507a2 0x11427f9c1f90802) (w 0x118c2c94ff58afe 0x164a7fbc4a7086a 0x3fe625383c318fe 0xb0c031805b19a1))) (q (q (w 0x3fee33a897299a3 0x324a7fec54b0de1 0x1b421a4c938906 0x40060fa87389fff) (w 0xaec1cb50038f3a 0x3f3e0368fcea00b 0x401e36d85290de1 0x402636e83570de5)) (q (w 0x19743ce500b931e 0x403e15b8396a01b 0x98c33d501186ba 0x1fdc2a750138cfe) (w 0x117c33d47b78f6e 0x309a3fbc62b0de2 0x25841024c278906 0x40561c183ba92c3))))) (q (q (q (q (w 0x3bda58ecb1d1271 0x1b8449c501789ce 0x406e15c8396a033 0xca280ec6c3159d) (w 0x20440a9501f83da 0x408e34c85dca043 0x409639d87b906c5 0x1ce2689c5491a25)) (q (w 0x8045855027822e 0x27bc1118310a053 0x30bc70c502b872e 0x40b61358680985f) (w 0x38124b3c3c712cd 0x3c439c502f832e 0x40ce01e822ea063 0x2f3281ac405006a))) (q (q (w 0xec7a450378322 0x40d40688e86a073 0x29e43b087d101e6 0x714118503b88a2) (w 0x3d9c28c503d8026 0x410600f8230a07f 0xe72821c4870a31 0x100428c50458292)) (q (w 0x315a823cdb90e82 0xc47434c578a52 0x3a1e0fc8401045e 0x41263d98339072d) (w 0xf342828e8d0b6d 0x1464243853114f2 0x412435284e7208a 0x139c823873d0e72)))) (q (q (q (w 0x169c74380e701da 0xf3463f85049d1b 0x41262bc845098ff 0x330c1118aff0cbe) (w 0x18de82388150c6e 0x29e41cc81492085 0x1e8465b83550a86 0x3b4273873d0e72)) (q (w 0x14b4352504b81ce 0x11441ff8cc68a5b 0x153a663c4e7208e 0x121c3d8504d889e) (w 0xa9c8258636a09f 0x31fc74682bb0562 0xc2427385a71fe6 0x40ca31bc0e701da))) (q (q (w 0x36e43a0851900b2 0x9441b283949d1b 0x52c7f7822f040e 0x121c81a43658292) (w 0x1f5482284e70a32 0x39c07684e71d1a 0x29641fa8e8a872b 0x31bc1e38a3d19f2)) (q (w 0x3b42738e8d072a 0x3d345804e8b81ce 0x1e74828c57f2067 0x3b43a087391042) (w 0xa9c158867301ce 0x2064819879ca0a7 0x415634c8710a067 0x20842288f4d18fe)))))) (q (q (q (q (q (w 0x1a8463f87b4a0af 0x1b84331833d102e 0x1ddc3d1815f1602 0xe4c2bc9057a0ae) (w 0x146478a814f090e 0x139c829810900b2 0xa9c158867301ce 0x4248254e8b9d16)) (q (w 0x32da825c2a70562 0x414e53c879d0a86 0x41662a186db0de9 0xd9459f82bb20a1) (w 0x1cf441087bb0f22 0x4246dc87390e6a 0x33e4294855086cb 0x139c6378a3d07f6))) (q (q (w 0xe522a8c48701da 0xd9428c8551157a 0x3a2c07380ed09ce 0x41121b2c3090c6e) (w 0x1142745ccb12096 0x139c1ca8e8d1fda 0xe5665880e701da 0x53c1c9905920ad)) (q (w 0x414c39c80591e2a 0xe5415d82b1054e 0x32c47458519090e 0x39c07684e706ca) (w 0x3fb420243658c6e 0xe563a087d508a2 0x219a31bc6330de5 0xf34282436586ca)))) (q (q (q (w 0x154467c83949d17 0x3b42438f0d18de 0x7d4194439581ce 0x373c7d283950aa3) (w 0x219c7d2c10b09ce 0xe0c19a436586ca 0x235c47488990d8a 0xa14103504b9252)) (q (w 0xc72829c22d0462 0x15e4663505b97de 0x169c7f88c7f01ce 0xf41164cc789ce) (w 0x42402c851920bb 0x1e440a59052a0bf 0x417c1ca87350a32 0xe5607380ed09ce))) (q (q (w 0x1a9419c82f91845 0x14142da85b30df2 0x289217cc5290a62 0x198c5804c238b6a) (w 0x67c63082bd0f42 0x53c0df85830db2 0x3a3440b822920c3 0x1ed43eb87811b72)) (q (w 0xbe465880ed08a2 0xc240738395037e 0x23a42b8857f09ce 0xd941ca81bb20b6) (w 0x333c43542f9998e 0x8a4830854ea0b7 0x36e474687f5102e 0x1ec43da87d70f02))))) (q (q (q (q (w 0x139c2bc857f08a2 0x41861ca80e701da 0x139c8308c230a09 0x6ec50a8cb1072a) (w 0x331c17c8571072a 0xbe64338fa506ca 0xd961b8871d17f9 0x3ada1cac7f50a9d)) (q (w 0x1ec44c7880f0dba 0x1b743794a158a86 0x331e2328a249847 0x81a75bc54b0a0a) (w 0x3bec0e8822f049a 0x120c2284fa5a0a6 0x3fc6dc8d9f1462 0x175435250618a2e))) (q (q (w 0xe52831c3391602 0xe621cac7b1142a 0x2cfc11686e120c6 0x52443690451df6) (w 0x1cf43c58fa509ce 0x52c07387350f22 0xbe4085810901da 0x15e48304a158612)) (q (w 0x41862948ff4a08b 0x139c83090450a09 0x416c43f50458212 0x41142738eb720b7) (w 0x3b417c8741142a 0x2856084810b01ce 0x3a343a08efb20bd 0x7940074e8d8f1a)))) (q (q (q (w 0x41162ec87109d6f 0x3bec59f822d0dc2 0x9941cb50618f16 0x1e2c830823103a2) (w 0x4186243873d1e1a 0x3bec15d87872065 0x417c81a825f054e 0x146424390610802)) (q (w 0x1a92830ce8d0faa 0x2c041cc85d30672 0x3c341ce8b3f0dc2 0x418402c814d0e7a) (w 0x117c7ff886d20c3 0x3b40738e8d08a2 0x1464243830905f2 0x140c29484e7142a))) (q (q (w 0x1e443c58fa4a0c7 0x4182832c7350e7a 0x121c2bc84510782 0x3b40738e8d0a32) (w 0xf04786506189ce 0x3e8c19481f508a2 0x139c28c84870af2 0x2854830886ca0cf)) (q (w 0x418c282830905f2 0x2694435506189ce 0x11442a5905aa0c7 0x14a427383091d1a) (w 0x3a74548905ea0d3 0x3c340fb83289523 0x152c6668a919522 0x121c294906908a2))))))) (q (q (q (q (q (q (w 0x139c1848e8d0a32 0x3ffc22f8450a0bf 0x121c281852920be 0x3b40738e8d0a32) (w 0x416a82fc4e70612 0x11945128ccd1522 0x1f2c28c848707aa 0x139c28283091d1a)) (q (w 0x2a441e090489523 0x1464243905f0a0a 0xc2407680e71d1a 0x3bec1174a9189ce) (w 0x2a448304e8d845a 0xbe643382f9142a 0x285678585d90651 0x3fd2548c2612049))) (q (q (w 0x405c2284ff58af2 0x41262bc857f0db2 0x18da17cc2f91519 0x32cc202463786ba) (w 0x17ec26a8442a0b7 0x418617987a0a0bf 0x1a5a834c5d30d49 0x3e92835c63b0c0e)) (q (w 0x16a43f687830f2e 0x263c1aa8394a0db 0xd5461143958a86 0xf241fa89fe9847) (w 0xdc438e83bca0df 0xffc0f9898ea0e3 0x41d619d86a4a0e7 0x17aa820c0172081)))) (q (q (q (w 0xe0412d50778432 0x41ee198907986fa 0x8c2234c01308d1 0x1ba83ec0130036) (w 0x6bc416507f8182 0x1e448295081834a 0x1204244867aa107 0x42160d88d6a8913)) (q (w 0x421e667884f119a 0x41c2154c2a90f39 0x98c11850898362 0xe1e1c48386a117) (w 0x199c2f7508d8f82 0x741e39064a11f 0x35842aa8458a0cb 0x424e1c183b6a123))) (q (q (w 0x42564678d75123d 0x425e21383f920a5 0x9a411880c11e4d 0xf1c4e140c184c2) (w 0xbb40de893684d3 0x426632485cc9387 0x1424e1c1c31385 0x133c22c509b813e)) (q (w 0x1f5c3f8509d898a 0x42861fa83f9213f 0x1e72851c7f10d49 0x29e2852c2b50556) (w 0xaa2853c54b0a86 0x181c2e742a98566 0x3c9c11642b38c76 0x1ce43ce82a9050a))))) (q (q (q (q (w 0x3f861ab8fe09e4f 0x94419d8cb3040d 0xfe421390649967 0x1136226904ca0cb) (w 0x3c9e5fd8f270455 0x2cfc11581ef0f39 0xbb4188835906a6 0x425684a88e0a09b)) (q (w 0x22d21b3c3670679 0xfec8374cd999b2 0x44c74a506f8782 0xf0483784510a32) (w 0x16042bd80e909ce 0x42ae0d28864a153 0x146482ec03520b9 0x15ec2288e950226))) (q (q (w 0x8b2089c4e70b02 0x417428c80390062 0xc3c80d84bca0bb 0x41bc02e905d0866) (w 0x1ed45048e950fca 0x3a407884e708a2 0xe6415c819aa037 0x21ba856c30f072e)) (q (w 0x21d485587191b9a 0x42c61e090af908e 0x33a46b9501ba036 0x37842cf883f098a) (w 0x42ba859c7192102 0x14f417c90b316ca 0x211c43a84e70a0a 0x14143db845b08be)))) (q (q (q (w 0x15e42bf85832036 0x21ec27382f90ae2 0x3314745501b90fe 0x3a43a090af88a2) (w 0x406c0e1905d01e2 0x406e27385790afe 0x42d638c871b11bd 0x33a2058c0b10301)) (q (w 0x35cc674c4cf098a 0x211c0d290950b3e 0x21e284ac86510ea 0x17342d285ab0f8a) (w 0x3a5428c905d0376 0x18ec2288a0920de 0x3a407884e710ee 0x14f428290b1077e))) (q (q (w 0x21ec27390b5212a 0x160c2bc857f10fe 0x15fc85750958ae2 0x70c82e8e950af2) (w 0xbe4273901b212a 0x42562328680a037 0x42a4857ca0908ba 0x42c62bd80f11926)) (q (w 0x1414765cecb0f6d 0x324c273857b2162 0x324c2948ecaa163 0x304484a84509d97) (w 0x42de2328638a12b 0xc3c1cf858f0d02 0x425474a905d037a 0x15ac27382bb1926)))))) (q (q (q (q (q (w 0xe7c187905ca173 0x1414686858d1d2a 0x139c15d8c932172 0x42ee1ac8396a173) (w 0x324c34084650c72 0x42b482e50bd8576 0x117422887811d2a 0x3b2c2828579217a)) (q (w 0xaec64990b92162 0x42c680d82f909ce 0x1a9415586e11e1d 0xe40de830d045e) (w 0x3a5428c905d00ba 0x282434f845120de 0x3c42bf857909ce 0xe0c43250b981d2))) (q (q (w 0x2ec444750bd8776 0x21ac4ae90bd0e3a 0x119434090bd854a 0x160c2b890b908ba) (w 0x141485e8ecaa173 0x139c43688472172 0x160c2b890b105f2 0x2e6411750b9a036)) (q (w 0x3c0a9805300fa 0x87436283310606 0x6040f680470532 0x2dac4a98383065a) (w 0x23a443188d7165a 0x42c42b885832172 0x406c33982f90a26 0x2e661778f2696d7)))) (q (q (q (w 0x330c29886a50c52 0x121c78684510b4e 0xf340898d5b0a32 0x3a5407480f1078e) (w 0x3c9e27381c320ba 0x33142948f4b0a9d 0x1ce43fd8f270a0a 0x417407880e91d2a)) (q (w 0x139c80d8b6b0386 0x42b48264b6b85f2 0x1de439c873d103a 0xbb474e80e90e62) (w 0x3c32793c0f109ce 0x42a428c832703ee 0xbb427381150b02 0x1b8419e501b81d2))) (q (q (w 0xbb40de830f126e 0x93404e80c0926f 0x1fb4352833b06c6 0x24dc18880c19daa) (w 0x57c22883c108ba 0x406c0ce85790afe 0x1de474a84e705da 0x1c3b987310f72)) (q (w 0xcee07487350ea2 0xc9428b842d0181 0x6740af89370622 0x153c226845f0b06) (w 0x3c9c19d85050a52 0x1ee43bc8e950ff6 0x1d4400387730e62 0x3a7407880e90e6a))))) (q (q (q (q (w 0xbe45b584e705da 0x14a42a740c18ae2 0xf347fa433b998a 0x70c273833b0a0a) (w 0x3a2a19dce950ff6 0xcec2b78f4b1a1a 0x3040748e950e72 0x2dac17680f11d3a)) (q (w 0x425c28c40c189ce 0x11940898d9f1ab6 0xc2c34e85030df2 0xc3482e87350f22) (w 0xcee07480f109ce 0x44c8538d5b2085 0x3c4273905d0e72 0x1414226c54b01d2))) (q (q (w 0xcee273830d0676 0x25222a7ce952091 0x140c2a7905d061e 0x146237cc0c109ce) (w 0x121c2c087518232 0x3a5400384510ece 0x1d9e07480f109ce 0x1fee1fd805d0861)) (q (w 0x18d40fc840115f9 0x1b6435286f30fc2 0x139c85387d71026 0x1d9c2bf854b0a52) (w 0x152c22681bd061e 0xcec37c85050a52 0xcee27380c105f2 0x330c35286331731)))) (q (q (q (w 0x14c428c8f0d0b4e 0x1d9c6ad8a3d089e 0x3c40748113089a 0xcec0e18cb120ba) (w 0x44e06082f909ce 0xbb474e854f0181 0x3e92060c11309ce 0x44e28c8b55084e)) (q (w 0xcee45d87191181 0x113638786552145 0xf542a7c7c90f15 0xc401c84331d1a) (w 0x424384830a32 0x3a3401c85188df3 0x28243c583fb00ba 0x24de00086f90fae))) (q (q (w 0x44a57ec0471b41 0x44e068878b0f2a 0x139c6ad90650a31 0x1f5c0898b6b803a) (w 0x139c00e83c1126e 0x12745b288308227 0x141429e859f1bc2 0xcec6e688b70226)) (q (w 0x21340d284e71182 0x42ba19dc8bb1106 0x14125ccd07d0226 0x2e6615d8b991d96) (w 0x15e42c184e70676 0x44c504433b8afe 0x6946e64d9f803a 0x3686432887b10de)))))))))) (q (q (q (q (q (w 0x181c745c6af0b8d 0x217c429863b1ae6 0x3c9e1df8da110b6 0x371a7d2c5831b41) (w 0x1a342e386690d5e 0x116431d860709aa 0x3e9442d885f10a6 0x44c1df8f270aaa)) (q (w 0x15e42bf8d9f08b6 0x1aa42e34dc78b06 0x18ec0938607071a 0x245448c888f11de) (w 0x44c6e38f2790b2 0xe442bf85790b06 0x37344634dc7877e 0x234c4428113034a))) (q (q (w 0x160c6e3884f119a 0x55a6e3c57f0af2 0x3fd60938fa5834a 0x3c9c38c885f112a) (w 0x234a793c3bf0226 0x371c79388cd0e32 0xe442bf85790b06 0x42cc5b28da09b8f)) (q (w 0x1edc43d845b08be 0xae44144da18a7a 0x6140d48351073e 0x216c42f859d1cca) (w 0x141429e8da11092 0x49c5bb4da189ce 0x24644478d731de2 0x14f46d08859122a)))) (q (q (q (w 0x2dde43584e70a0a 0x2ddc43a871910f5 0x15fc2bc85831b8e 0x160c2738b990676) (w 0x2ec219dc57f0af2 0x213445988831372 0x2e667fa888696ef 0x421c462885111be)) (q (w 0xcee2c1833b16ee 0x235c48d8ff51131 0xbe42c1833b10c6 0x171a19dc5710182) (w 0x43c6224da18be2 0x238431d88e4988b 0x23926e3c99d0e0a 0x42d442f89192112))) (q (q (w 0x41f477c4dc79b8e 0x41bc7864f278576 0x4c21a501b803a 0x419601a8e8ca09b) (w 0x419428c508983ea 0x1e1439a811703ea 0x79e32481e6a0cb 0x31b66228c6d20cd)) (q (w 0x1e6a833c01d046e 0x3be440b907d0562 0x7d40f78f270cc6 0xc941948f0b05e6) (w 0x1df40cd8398a12f 0x1a943708253184a 0xae419090330fc2 0x41f411682a70562))))) (q (q (q (w 0x3c9c11b80130036 0x31147d19097022e 0xcec2c184e70afe 0x3682129c2f90182) (w 0x97c656477d8b56 0xbcc3c38c750552 0x3a7482e9089206a 0x41943e7901b20de)) (q (w 0x15e4622801d09ce 0x4292154c5170afe 0x422481a82f30f0e 0x41bc6d0c7cf1d3a) (w 0x7427390652036 0x15fc2bc82a9188a 0x3c9e22f904c8553 0x22ec4268e271169))) (q (q (w 0xd9c3d1501b8a7a 0x1dd43f680d90f7e 0xad4387844d0d4a 0x2d046e343678cf6) (w 0xa940f7832106ce 0x4c00d907d045a 0x8dc5f7846708be 0x160c28c901b0f6e)) (q (w 0x15e417c80c104a6 0xcec282853d0afe 0xd9e27382210dd6 0x1b843bac2f30d49) (w 0x1f3c3e987a10fde 0x41f42028c75056a 0xb418002 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(27,8412530502476195242009),(48,68725181653069),(75,33853944789827131569438764),(81,539804728798110070748749037703),(88,510088726914237362483756187792),(89,65893504545896808691417230),(94,33853944789827131569438781),(96,756652571858739241),(108,1270064574955216919),(137,1115159776035701347041614808927225817315131416),(142,247720521641435143),(176,7748474781955536371859),(190,62870636590030026458628232),(191,563017029805056045),(243,76473302878739515617616004),(274,8265100717857529208985),(281,1080973868241920017),(283,391843407640846340),(284,1035925232752582793),(297,415985333590077034011120115753),(308,633901768398830479986183807017),(324,30239925592079),(328,7047444454062500708488),(336,8818399447380372218006),(340,16949685402645301675637355475221512233),(342,35737282273297),(345,9335137994714801275044),(364,7121298999746791473297),(370,8892371093253319286929),(380,92364815900697),(406,104465886920854),(410,1107989974220185750),(413,50779459666752502504013865),(419,1040457421293019305),(421,1108009767241474203),(422,563017031214342189),(434,1139534415548391605),(435,5131702199718574491922517121859625),(451,105015642783903),(453,58035154740059337426911374),(454,1107991073731813526),(458,170159794680888893517279396277449465905196),(466,53198639737299335484866695),(494,8560226111637156855941),(550,14905478179344817471538),(552,224306412503116),(564,2751774725),(574,4787225613019065034864830428250252),(580,62129655373895),(593,33853944789827131770781740),(616,123709689569425),(625,594281344819589377503037358216),(632,14351972260597132320786),(654,14430027926),(657,118211393167510),(662,441403896880578610),(679,2662693),(680,30239321407495),(687,1139527817807634633),(688,77380587570810235804811452),(689,138553499295956),(692,33853944789819433645621292),(724,213861857525859),(728,4501496501875354517541),(736,9445872513349582291125),(737,1049450876786745509),(756,1071984270166769830),(758,125358621393043),(767,7895918079571503816727),(795,563017030409134125),(796,37480722248671019093557292),(847,2292159903144730675211312935616516),(883,9076816018191502762162),(891,68726725247036),(892,2028456386717896928537610088161287),(920,213856219611140),(921,14351814601070975533060),(922,216055242866692),(923,222855504085979434330626260996),(924,218254266122244),(925,213858904293420),(926,222652312633348),(927,3318039),(928,224851335888900),(929,959366236768223379),(932,3252489),(933,3318025),(934,210467337800197694562903515161),(935,10219933115482406223945),(936,5638725296167562123506259887013894),(938,3350799),(940,9445872497404247711908),(941,3252501),(943,3318037),(944,3350805),(946,3252503),(947,222855504344233863459067068422),(948,1153060608666992819),(949,3350807),(950,3186971),(951,3219739),(954,549493036112371767),(955,3350811),(958,1085497268072390852),(959,3318049),(960,3350817),(962,3219749),(963,3252517),(964,3285285),(966,3350821),(967,3186983),(969,3252519),(971,3350823),(972,14757656497436332810258),(973,216057927548972),(974,217707194990636),(975,14499402080404399087634),(976,222105241501740),(977,224854020571180),(981,3285297),(983,3350833),(984,213861052039244),(985,14905230450026009223186),(986,216060075294796),(987,4575224926977527496780),(991,3350845),(992,1040435979809554582),(994,56631425687559),(995,3252549),(996,3318085),(998,3187015),(1000,3252551),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,130300517253180),(1006,1801487135586017298),(1007,15052948535398095282194),(1008,218259904036963),(1011,698235057715136902917244829714),(1012,3318097),(1013,9445818460806795624557),(1014,224307217989731),(1015,216060880781411),(1016,222108194734179),(1017,167681563672652),(1019,563017031214809165),(1020,3318109),(1021,391853304319385607),(1022,192970331111500),(1024,454900949786730537),(1026,3285359),(1027,959377234770149510),(1028,1139534415078695046),(1029,138542827675701),(1030,8892362091552025682056),(1032,1026920232789541001),(1037,8892362091551219982469),(1038,47832447205407),(1041,8560329705973257527462),(1042,8560329705973257527465),(1043,5192923329040936262423042153939113),(1099,136350046027863),(1174,563009333223923780),(1175,905307647540011142),(1176,110511187443849),(1177,463909248217432086),(1178,30239925592105),(1179,2028463815869400595801988208599047),(1180,8188207207),(1181,16980336853),(1182,328780366661992465),(1183,8254840854),(1184,16846127317),(1185,1153060608667254997),(1186,3691421718),(1187,47832447229983),(1188,8389361724),(1189,87421443301508),(1190,117112082866309),(1191,1157562001754161216),(1192,626472924403049034315885871304),(1193,9297884160865784561694),(1194,106115691282591),(1195,869282149525799048),(1196,60480052568134),(1197,110512261300377),(1198,869283249036984350),(1199,7121132345667374284830),(1200,30829748429675369062522886),(1201,5645379301272462032926),(1202,140754200109225),(1203,454910297179234340),(1204,8707894651363880632489),(1205,74357498236005668642955430),(1206,968378385771675798),(1207,1040449725517078678),(1208,62129320009798),(1209,1024110),(1210,118210990170247),(1211,2875675),(1212,140754200436937),(1213,837769048171552933),(1214,16577429685),(1215,212942311368808125136680042500),(1216,106115355779241),(1217,120960574922953),(1218,9445818439364976648352),(1219,9445818456959310438560),(1220,901171),(1221,9445872508951536042172),(1222,62129319837744),(1223,3320765255823988736044),(1224,17181909207),(1225,17181909175),(1226,12617949331),(1227,136905708085417),(1228,9445818439365111021737),(1229,968384434159108228),(1230,9445872513898734166197),(1231,14765711573),(1232,77380587633869427754893516),(1233,9445872497403912134830),(1234,12617965749),(1235,1044947826982305928),(1236,105015844151461),(1237,9445872508950931939516),(1238,508966138433806377),(1239,100617327526020),(1240,855784546259771542),(1241,62129655570512),(1242,4612194981816908390473),(1243,9297843613625530097688),(1244,6641553030194527731764),(1245,7822144650911939199040),(1246,7895931627206777421888),(1247,8892375584755768656008),(1248,56631627382820),(1249,143617669242663352779558404100),(1250,77380587593335931865440464),(1251,116010759012502),(1252,1139534415481462938),(1253,1153060607928959181),(1254,131407076188334),(1255,72846562326919316090921136),(1256,119861063336142),(1257,968358042658717828),(1258,118207768879236),(1259,689133764974657566),(1260,968374537145335958),(1261,824242854582861956),(1262,100615582834820),(1263,62127776063527),(1264,1040445326731427912),(1265,905311496300576913),(1266,62126769381408),(1267,8389492796),(1268,15905824828),(1269,121508719468666),(1270,68725651284021),(1271,3691421734),(1272,8560320698775009566884),(1273,117112150016204),(1274,201766424133708),(1275,33854018585810625662386222),(1276,108307264643142),(1277,53330676416543),(1278,900803498021822473),(1279,3320765255821304053764),(1280,76171182117838041390874820),(1281,139100905971886),(1282,623994323909329235074650570885),(1283,32989040255012),(1284,30226466255621554296102916),(1285,12282405028),(1286,9335097462319832735940),(1287,9335097462319832735908),(1288,463901001477644326),(1289,463926291520200745),(1290,56629614010390),(1291,486444291267928132),(1292,1243022086067339271),(1293,1107986125795090582),(1294,37782953708079925550268453),(1295,76171403451734880096239771),(1296,454892702644117542),(1297,100617327853740),(1298,8389492828),(1299,9335160511064878760114),(1300,486444289657053225),(1301,68727060865116),(1302,8855464076159572877366),(1303,508960090381426720),(1304,360328107062009881),(1305,4169401049959085973529),(1306,563017031214440493),(1307,633898146676441610708996030496),(1308,508942494772543496),(1309,131957436063918),(1310,454914145604223049),(1311,130300517498972),(1312,563003285440045109),(1313,2140029502323630850052),(1314,1153027620096827559),(1315,6678284360167790911561),(1316,633901471333153050184327233708),(1317,454910296508121096),(1318,9445818460804647608401),(1319,14161510581),(1320,307043285955912527111399260236),(1321,954878033391034500),(1322,9076816018191838306482),(1323,71335183677961894102401192),(1324,328801260268757017),(1325,201764276387884),(1326,277332120254906584634660798468),(1327,563017029805252677),(1328,68725651152941),(1329,9076653868811292082326),(1330,9445872508401713160405),(1331,103366375415972),(1332,328789163828887577),(1333,1040433780048076967),(1334,508960089106333704),(1335,1031427681043259565),(1336,508960089106333764),(1337,68726725247027),(1338,8523296573793340145704),(1339,67627213692996),(1340,217709342736460),(1341,106115557138606),(1342,125352715100269),(1343,563000536661000252),(1344,954875284611965093),(1345,12148162733),(1346,16712007911),(1347,136904701436071),(1348,1139547611097530583),(1349,105559626096665),(1350,12080291865),(1351,900799097895395409),(1352,4575080794195117875246),(1353,9335097462319832473764),(1354,30239120154649),(1355,436895898602676292),(1356,1753185),(1357,247715573369208839),(1358,30240126844950),(1359,116558836539476),(1360,14295908445),(1361,139103053717710),(1362,120960574341252),(1363,8560320698775009263749),(1364,47833453846550),(1365,108312969494662),(1366,328785314934104086),(1367,563017031214735452),(1368,454892702174330888),(1369,135254360342551),(1370,68725651243059),(1371,125908847075461),(1372,3726571094801937383449),(1373,9224480046622218576019),(1374,131945757810729),(1375,4868332964281059952614886513688712),(1376,1294433),(1377,905310946544763025),(1378,15053002578593220976646),(1379,1108003719927292057),(1380,563017030140862524),(1381,33854018585804027250196524),(1382,116556621946973),(1383,135254360367254),(1384,292766963879641105),(1385,1135012672032907442),(1386,138551351550127),(1387,14765695045),(1388,14430150852),(1389,10805059644),(1390,495452589698629654),(1391,9445602264933125587089),(1392,1153060604975915181),(1393,30829748465705265861550086),(1394,1121528813937500375),(1395,136905372786913),(1396,1121523316177813670),(1397,963857191877664901),(1398,1076465326785740958),(1399,136904298913985),(1400,135254628819142),(1401,118210789040275),(1402,118209782145156),(1403,563009333827960868),(1404,68726255394893),(1405,900799093062967305),(1406,1112489724550111375),(1407,60480052568102),(1408,901179),(1409,1107994922022486151),(1410,12147204133),(1411,131957435981998),(1412,4095641104608263618604),(1413,463918594066268167),(1414,8781695141208258961583),(1415,16711999689),(1416,8486452634044358377606),(1417,495452588557656105),(1418,62129320009766),(1419,815249399827603589),(1420,62129319985222),(1421,62129655570480),(1422,62129789788230),(1423,9445872500153832251552),(1424,9445818439364976574623),(1425,1153054010859184288),(1426,563017031214735420),(1427,9076870067985173766183),(1428,563012082606833700),(1429,138549069316183),(1430,138552827691132),(1431,14295793757),(1432,16711999717),(1433,140754200436967),(1434,508946894630821896),(1435,508946894631018513),(1436,9445602264932722991264),(1437,1153027619626934417),(1438,1153027620096696465),(1439,1819489987478298665),(1440,153824579533654449271144824276682337861637),(1441,9445818439364976763040),(1442,1040435979809603759),(1443,109408319979558),(1444,1139534413736370321),(1445,8117526774608332341284),(1446,103366240837765),(1447,819750800968704151),(1448,9445872513900143747260),(1449,1080990368634101844),(1450,463918595878494230),(1451,9076843046387410083975),(1452,1153060605781254304),(1453,846776242996551748),(1454,124807187701924),(1455,15235195044),(1456,77380144857962415681773744),(1457,8892371100950437871782),(1458,360328106927792145),(1459,1085473625753428145),(1460,1040432131183132807),(1461,118432388216728553130814500607594898538502),(1462,869299744128032949),(1463,9445818439364641202336),(1464,125906229543045),(1465,1108016912255041711),(1466,1107986125795221654),(1467,54405203945780531551256600),(1468,508963387641036817),(1469,1040435979809628310),(1470,8560329696077853819015),(1471,963870386419851397),(1472,508942496047636512),(1473,1080943079768596521),(1474,1157548814124654728),(1475,824254949814952086),(1476,508966136420106257),(1477,56631627399206),(1478,463926292795432998),(1479,508960089911697440),(1480,1139540462862303355),(1481,8117526769665899380904),(1482,959377233696587923),(1483,136904298733751),(1484,8301899624913335484446),(1485,8855391997672062066729),(1486,8892371098750474584199),(1487,563017029805154349),(1488,9445746381770133438623),(1489,8855337958878606925848),(1490,139103322153170),(1491,139101174472878),(1492,98966650413108),(1493,138551150149807),(1494,9076870068535266418886),(1495,117112082342021),(1496,100616052662425),(1497,9445818439364506919072),(1498,9445872497403912110252),(1499,9298185943824139460677),(1500,7896021713497137275014),(1501,125355601207437),(1502,140754200363223),(1503,16712007895),(1504,136905372737737),(1505,125906229469331),(1506,8892344063958369771656),(1507,250093509938992619872183500836),(1508,8486403092793753395252),(1509,14647106647829904506884),(1510,62126769307665),(1511,99517749076101),(1512,100617462030469),(1513,1153054010859290831),(1514,454896551270432809),(1515,9445602261084499468448),(1516,120960574963781),(1517,4612194980714644938793),(1518,1958010),(1519,9076838540037124833402),(1520,138004213055654),(1521,12012937238),(1522,4169401060404647960601),(1523,127008023158982),(1524,3136320334185749331972),(1525,508960089106317320),(1526,4612194980717128228932),(1527,139100905971776),(1528,131945757745184),(1529,1026932878649893029),(1530,436889300592959505),(1531,1080994217999302821),(1532,77380587620358628872519861),(1533,31131979875570177766735876),(1534,1153060607593250997),(1535,74355948493304303291072553),(1536,463924642386993193),(1537,12617998517),(1538,106115355779217),(1539,74357830281905344559374511),(1540,1787959290313760772),(1541,37480832969667857997201457),(1542,508963389520142377),(1543,9445602263833748308143),(1544,1837530776884428881),(1545,6936791013410990202905),(1546,378330957209452548),(1547,508967237811044429),(1548,1130538760830238870),(1549,7121298999747663880337),(1550,563012082607071317),(1551,495452590638030889),(1552,12684107808),(1553,68726725025851),(1554,4575067281746565644332),(1555,5302198340),(1556,26575904844),(1557,9076766473646994022535),(1558,8412584580857035210768),(1559,212942311331914636988925394948),(1560,25993897505195122300600324),(1561,968389382095954055),(1562,30239925477401),(1563,27808430148951558582222852),(1564,15089819488501457166344),(1565,118211795820677),(1566,15089819488502061203481),(1567,968361341193601156),(1568,2361457992901419450412),(1569,118208171532420),(1570,5838921747),(1571,3691192339),(1572,53332421550148),(1573,9076766464300138512543),(1574,968380035039142047),(1575,53331616145476),(1576,4501496501875354673202),(1577,727939572700668332718904606726),(1578,5570486294),(1579,6107603012),(1580,108313439215748),(1581,56629546901545),(1582,4575211414528975290444),(1583,558497486722416716),(1584,8187682863),(1585,8254840870),(1586,118210855485512),(1587,68725651243067),(1588,463926291318824992),(1589,15089684372816524361732),(1590,26297272833889328783605764),(1591,3726625152843020312601),(1592,247725470047715335),(1593,130299712094288),(1594,30239858483222),(1595,56631426146377),(1596,14430150749),(1597,14646962519995230396420),(1598,14647097623035846582297),(1599,454917444139106381),(1600,68727060865084),(1601,77380587593334830742864048),(1602,563012082741321796),(1603,30239925461017),(1604,127008023060630),(1605,1139540462862303419),(1606,4612194980717128228900),(1607,53330676416537),(1608,118211795673247),(1609,7583948848),(1610,563009333827764284),(1611,9298127404178158354486),(1612,9445818463005818880122),(1613,378330957544996868),(1614,33853465129440271045066768),(1615,135254360342599),(1616,37480832969667857997201452),(1617,454903699236519941),(1618,3691388975),(1619,9076870067985376272585),(1620,56631627227183),(1621,167679415926828),(1622,33852284393686771224117264),(1623,59380406231045),(1624,68726255427661),(1625,5963278512146756822074980332527622),(1626,127008023134409),(1627,68725651284027),(1628,981902929958609095),(1629,56631627014151),(1630,3959873574),(1631,3099395317541934088198),(1632,2662705),(1633,59380540940324),(1634,55531578957860),(1635,68725651382341),(1636,6913015887),(1637,3579010654109580845060),(1638,106115557138556),(1639,139101174423733),(1640,18610672678221916912980718385530798089),(1641,626464460962995461239009255583),(1642,59380540940356),(1643,1139510223473852580),(1644,58035007166108944424239156),(1645,120960709206212),(1646,68723839295520),(1647,1769964133593341970),(1648,1067478469435760772),(1649,3579073716051450904620),(1650,1040449725718405270),(1651,463901000940683272),(1652,1139548710609101009),(1653,14429167700),(1654,968378385771700374),(1655,74356870862035935812698271),(1656,12027664488512367419431),(1657,90716957876292),(1658,135254360088726),(1659,12684599388),(1660,55531042119757),(1661,14429634631),(1662,14428987415),(1663,116004651442244),(1664,45633423810585),(1665,127008023158985),(1666,8560329699926614810760),(1667,179774043832364),(1668,132505782591689),(1669,1026937827123331204),(1670,1837521980522930254),(1671,138553499295951),(1672,9445872508951535780027),(1673,563003284902903825),(1674,132504104681649),(1675,108306794856456),(1676,27179884620),(1677,436895898267099168),(1678,126447528517671),(1679,7822068058931142991945),(1680,1108003719927685321),(1681,1108003719927218247),(1682,1108003719926571031),(1683,6936790978778857381961),(1684,74357498235999620187865238),(1685,70126110207819738898301060),(1686,968391031363092614),(1687,609136625549358428175966994566),(1688,1044949476249747589),(1689,463901000940642329),(1690,70126110207823587592184006),(1691,100066162122806),(1692,1026920232789540996),(1693,463901001410486308),(1694,56628540227631),(1695,463901001544548359),(1696,8389533799),(1697,138555311235258),(1698,2089231806845254059076751080964100),(1699,118210990366855),(1700,127008022642820),(1701,126454441230433),(1702,125354929586273),(1703,56631426162767),(1704,7674638256168252850309),(1705,9076653868811560542377),(1706,10773389459995748507652),(1707,563017030878896181),(1708,1013431426489106636),(1709,16321605477540953080250372),(1710,136905372795073),(1711,136905372541121),(1712,1153045213558153376),(1713,139104933036257),(1714,563012083211083824),(1715,905307647540011140),(1716,110511657263237),(1717,1139534413736353952),(1718,9335178533710866424028),(1719,139104932864183),(1720,139103322153156),(1721,9445872513900143747292),(1722,1139543209829392544),(1723,118209782218905),(1724,1107986125593714823),(1725,130298906689604),(1726,1108003719927488665),(1727,87971199066245),(1728,139104933036225),(1729,139104933036273),(1730,508966138030718993),(1731,136905708314825),(1732,508960090381090833),(1733,135254359851155),(1734,136903627292819),(1735,720663361822457991),(1736,87421443252359),(1737,508963389319012425),(1738,716156463525970052),(1739,1049447026616762533),(1740,10738671751),(1741,9482513769128321556613),(1742,1044961020786155684),(1743,1115159776035701347042521503291936789196161048),(1744,293339547611649321325860134682195875435326450096463876),(1745,8892375604550803300525),(1746,1062977070912282788),(1747,1153058410315260133),(1748,1121526065091354820),(1749,100615985488004),(1750,1108003720128938134),(1751,1139547611433148645),(1752,74357424264358147099312296),(1753,140754200355045),(1754,139104932782273),(1755,37480832969667857997201445),(1756,1842020078028251140),(1757,1031445275242807497),(1758,508946894630887441),(1759,69520245214845237038596230),(1760,9445872506202488479932),(1761,77380144848956865694474416),(1762,7010586994713040175239),(1764,968391031162069127),(1765,563000535318634528),(1766,1153054010859135136),(1767,391858252256043033),(1768,9224493560170953719986),(1769,4612194980714980483113),(1770,68726054076466),(1771,108314513285254),(1772,8117526774614171492486),(1773,1153045214430224537),(1774,1153054010859290825),(1775,9445818456959310102673),(1776,9335137992517052792977),(1777,125906699329705),(1778,123709823385681),(1779,8781695141208057897161),(1780,35737349382161),(1781,8043649699386536173714),(1782,1040449725517054102),(1783,70126147096801536703266948),(1784,106113543643286),(1785,110512261243030),(1786,125908377288905),(1787,5132046386948918436923737523142832),(1788,1153045213557817489),(1789,123708011389078),(1790,136903627808918),(1791,30240126787609),(1792,761195758468907153),(1793,14295908557),(1794,35736879628305),(1795,136904768757953),(1796,123709353992388),(1797,135254360342663),(1798,118211392774279),(1799,118211392823431),(1800,136903627808903),(1801,9076838533990616129671),(1802,9335137996365948010660),(1803,633901773859715322775500136659),(1804,84023517550922874994491410),(1805,1139528917520589001),(1806,9076766473647597731975),(1807,7121289985950399848601),(1808,1153060607929000124),(1809,16846086279),(1810,1153045214430503065),(1811,1139534415548391577),(1812,35738154688537),(1813,125908847075529),(1814,968373436022988947),(1815,125908377215123),(1816,9335178524913699397813),(1817,127008023158991),(1818,1153060608667254995),(1819,7674750867053080682629),(1820,1153045213625196697),(1821,47832447229977),(1822,508967235931873297),(1823,1135039063399170237),(1824,135254628819079),(1825,136905708331177),(1826,508967236401635369),(1827,1040449724912705683),(1828,8412620620654405951638),(1829,8892362086054467592393),(1830,77380144848956864486310063),(1831,118210788794503),(1832,9187514494833447780552),(1833,14429773959),(1834,563003285440184388),(1835,1031445275377049801),(1836,135254628819094),(1837,1062977070777917636),(1838,8892375602350102446216),(1839,905311496300576903),(1840,905324141154082951),(1841,1153045214430232657),(1842,9335137994716412084412),(1843,7932955736241568268438),(1844,1139534415078768836),(1845,1040432131183288470),(1846,108312164221061),(1847,16712007863),(1848,118211795673241),(1849,1139547611433148647),(1850,136904567234743),(1851,905316444572688534),(1852,75564874335441879278280851),(1853,125906363785385),(1854,7859249834636969386117),(1855,71637415128354257066598598),(1856,131957436039345),(1857,1031427681311695017),(1858,1040435979809603750),(1859,3800421139084214607879),(1860,72241878047169870420320452),(1861,1130533264413204676),(1862,88255274414892394825711620),(1863,88859848225865822313324567),(1864,563000534513369133),(1865,711647912471830561),(1866,224855832567814),(1867,563003285440069692),(1868,123709689569481),(1869,309521884936805635531355602950),(1870,391858251249369095),(1871,14462751817976295047214),(1872,14832083004),(1873,130298906689572),(1874,139103322169557),(1875,14161453220),(1876,5192923331761425220963724221186220),(1877,9445602264933595340953),(1878,125908511531209),(1879,1139548159443050557),(1880,490936345016475718),(1881,27204004159657838140555282),(1882,9445746381771072995481),(1883,1031423831544316038),(1884,7859218305040390627481),(1885,1031430430090764457),(1886,1076477972109123718),(1887,40878466961410820634091620507504132230),(1888,761196308224721031),(1889,824251651280019591),(1890,74357498236005667703169159),(1891,8560081978854747472005),(1892,8560320698774741164228),(1893,558508482644123696),(1894,563012082606809141),(1895,92919471218821),(1896,77380587593332632860598448),(1897,1153054010858741905),(1898,56628540252201),(1899,3800484168587807080484),(1900,463893304023654407),(1901,1153058409979240617),(1902,1139547611433148585),(1903,1153060606586691772),(1904,995412079304810661),(1905,47833453633555),(1906,463918595274121235),(1907,33539064520742),(1908,761192459464155268),(1909,495452590436966473),(1910,495452590638293065),(1911,120960573923397),(1912,9445872508950931742893),(1913,20771215885574268217015515326938398724),(1914,47832447107091),(1915,563017029335531597),(1916,234200375970807812),(1917,10773348927599706152964),(1918,118208238657683),(1919,123708011389064),(1920,9445602264933461205152),(1921,14429528199),(1922,959376683940782227),(1923,279804977871408416812245041188),(1924,127008291610825),(1925,7382425622),(1926,30830486416546749686530052),(1927,391854952915779628),(1928,77380587633869427217891501),(1929,124809335447748),(1930,391848903789715464),(1931,136904567087273),(1932,139104932995287),(1933,8486263457566811160592),(1934,9482747966750479745108),(1935,131956831281231),(1936,30829305680793252013326340),(1937,255045268767824442580340498436),(1938,9076870067985376010409),(1939,418877101442629637),(1940,247606143699950350403966746630),(1941,17531416839961858464342022),(1942,508967237542551600),(1943,495452587550883862),(1944,14429905043),(1945,1044931881915957381),(1946,1153060608667254963),(1947,86863633391633),(1948,14227513369),(1949,968361891083763847),(1950,3542193746401240399948),(1951,8707908163811694452869),(1952,7584186447),(1953,136129397790455515307314723108239717081132),(1954,105565801316527),(1955,454896551270432813),(1956,234200376306352132),(1957,217709812572236),(1958,13503521126143398363185),(1959,130305819279501),(1960,222854899623056136557652131844),(1961,108312634007685),(1962,7822338331541218001049),(1963,120960574890117),(1964,1022421581635739802),(1965,4990062091780815668180820811907206),(1966,963883583378350217),(1967,454892702644117512),(1968,117110606307462),(1969,959370086870941849),(1970,9076870068535266394247),(1971,30830929165428868883472390),(1972,9076766458802244731033),(1973,499956190131183666),(1974,508963389251854384),(1975,222855504085979446974875844612),(1976,563012082741321776),(1977,4501469466532084285471),(1978,436899746758729745),(1979,139625333820366856),(1980,136904567349449),(1981,968356390639558694),(1982,309519165997544756920166334510),(1983,463901001410486280),(1984,109408991109221),(1985,68916630976875698041798824),(1986,1013420430030217349),(1987,9445746396615688069265),(1988,1071984270166507591),(1989,216195324652494865),(1990,103912238358629),(1991,3210048751038498021398),(1992,549493036447842323),(1993,968374535937269896),(1994,35737349382169),(1995,1026921332502495364),(1996,11878801468),(1997,47833453879321),(1998,1108003718115410070),(1999,855784545655709849),(2000,1107989974220185766),(2001,56630687752233),(2002,123705729687702),(2003,55531914371117),(2004,968361891486441608),(2005,1842007985816510510),(2006,3800484172986658979881),(2007,436890946504802308),(2008,179771359150084),(2009,37782252628212986168188974),(2010,3800484189480675614761),(2011,238717171281231877),(2012,161082346160172),(2013,68726725238869),(2014,135802303979684),(2015,328789163828871193),(2016,1035941177416278183),(2017,292763116058746912),(2018,486445391383273513),(2019,4612194981816908029993),(2020,255045269358156281734655688708),(2021,508963389520404553),(2022,69521167678153010617573526),(2023,743134073912107033),(2024,118208238706841),(2025,123709487833241),(2026,1035941177416278159),(2027,255033179546553315131432206361),(2028,17531453733450004876681220),(2029,6678284360168126455881),(2030,88255311515560969450618884),(2031,27203708975707365537005572),(2032,68723436593188),(2033,277317913642401565425711497232),(2034,378340305340129286),(2035,30226244885681618611650564),(2036,3210084791379046744068),(2037,68725584339012),(2038,563005484866117705),(2039,454899299512557576),(2040,454917444138770437),(2041,463926292795170823),(2042,123707340349593),(2043,436891499951816712),(2044,3726683708984293662752),(2045,68727060930641),(2046,563017030879060045),(2047,360328106927792153),(2048,14646962515047495122948),(2049,143617668984422448746939432964),(2050,62126769537065),(2051,8389492827),(2052,68726724976693),(2053,309517654139239919536151314476),(2054,1783487582295244844),(2055,62126769537069),(2056,68727060570157),(2057,62129789599789),(2058,9445602261084499345567),(2059,563017029469773901),(2060,7584145467),(2062,127008023158934),(2063,11207630870),(2064,68915450241121649203290262),(2065,67627347927078),(2066,4575080794195117850668),(2067,14647106637931078631428),(2068,56630687752199),(2069,2398346975800010883113),(2070,508950742452011053),(2071,53330676359185),(2072,1787975784867184646),(2074,98531217785703672605704233),(2075,62126769250321),(2076,319784162456428548),(2077,1137460521234231970184057332236040194681405444),(2078,55528558764037),(2079,2069028635076703945660931598630918),(2080,37936372719621),(2081,47834259382294),(2082,67077122088999),(2083,123616465476733266517180420),(2084,224308761387093),(2085,623976489227750945065361915934),(2087,213861052022855),(2088,13503521121194589249585),(2089,88859811120683203371794438),(2090,901219),(2091,10231648936810477264425593746521496312278174384146),(2092,68725584339004),(2093,6612367618688432753611712451985414),(2094,391858250309730311),(2095,8892371098750475092164),(2096,1819484489450373164),(2097,12617949238),(2098,7971234588540125643039092055883780),(2099,3210116312730631045161),(2100,4501505510174121058354),(2101,77380587593330982452273328),(2102,2069053397503233977329353310126084),(2103,27204041057644087159070738),(2104,9335065917328211706016),(2105,2089311044680134223620899460161575),(2106,441397847553171506),(2107,74357498236005667501957255),(2108,106115691372716),(2109,9076667379610442629270),(2110,3221561349),(2111,359351473208921209955036354238706356371460),(2112,1013398437112299536),(2113,118478493701241618152095750),(2114,1139534413736353945),(2115,9334921795537360830488),(2116,722987208707837831306771750916),(2117,490917101146767368),(2118,1040432130780553366),(2119,74357830277398994273820838),(2120,77380587521268990099398816),(2121,9445602263833748177055),(2122,123314603001751481291939888),(2123,2068998917865672847361058256633874),(2124,9335083949869669654692),(2125,59847953106111429574983815),(2126,132506252427473),(2127,3763586205431351590988),(2128,30226798351064124178899015),(2130,1783487578738401321),(2131,1783494178157273166),(2133,123705863905310),(2138,1157564208629153856),(2139,37480722248671019093499948),(2141,35737685065773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696052,get4 s2696052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d048328da11e19 0x1edc7938ef89683 0x198c78547fb8ff6 0x101463a87d3103e) (w 0x1e726d0c00120fa 0xbcc3c38c7504be 0x3a7482e9089206a 0x36848328f0d0f9e)) (q (w 0x15fc2bc87fb1682 0xd9c28b84e70a0a 0xbe406086eb0676 0x1bac19d8c450442) (w 0x8dc28c43678442 0x139c1b3801d0552 0x1bac12980c10676 0x11a477c42a98442))) (q (q (w 0xaa40fb8ef51616 0x1bac19d82f90182 0x11a407942a98442 0x15c415443679dea) (w 0x1fee00e8ef88553 0x7425a0c2f320e9 0xce43cc4da184ce 0x1e0c3c485a90d4a)) (q (w 0x14c480390591b42 0x7419d82f91b3e 0x30437c905d000a 0x41b237cc4e70442) (w 0x35428c86a5084e 0xbe42738b6b01a2 0x109e00e82210182 0x3543e185a90d49)))) (q (q (q (w 0x14c42138ef307aa 0xbe406084e71b3e 0x1be400e82210676 0x109e0688d5a87ab) (w 0x7437c83d52086 0xf56273822105f2 0x146401c80311d19 0xcec66383d48df3)) (q (w 0xf562c185030442 0x1ec43c484870df1 0x407987570eba 0x42846ea46f9800a) (w 0x146406a84871ece 0x1d423ccc4271df2 0x1e543da873f090e 0x4c00d90530f22))) (q (q (w 0x1d4637c87990006 0x1e6609386c51435 0x14a42a585830ea1 0x139c19d83d50a0a) (w 0xf5611082f90182 0x1d025b5c7412091 0x15fc49b8451188a 0x88406084e70af2)) (q (w 0x55a49bc01d07aa 0x356e6cc8cc79b2a 0x254c47c8dc79ad2 0x11945128b2d10c6) (w 0xbe428989370782 0x140c2b882a90442 0xad47a649378b06 0xbcc83e8f0f0e22))))) (q (q (q (q (w 0x207c62286a51df2 0x1f5c3f081f503de 0x152c853876106ce 0x30427390490db2) (w 0xd9e110852905f2 0x24dc28282a910fe 0xf562bf84e707aa 0x3ca3bac6dd0ee9)) (q (w 0x28243b08b5501a2 0x3bea49bc01d08a2 0x1d7482e8e870f12 0x30427380f31df2) (w 0x21223aec22105f2 0x1e264ae88590356 0x21ec5b7c72516dd 0x21d46a0886b1bab))) (q (q (w 0x220a743c86d0f12 0x3a1c5bb4bb19762 0x88406082f90b06 0x2daa5bbc57107aa) (w 0x7dc77a8b0b08d2 0x5725bbc3d516ee 0x1cc43c18e8d00a6 0x7dc77a84691616)) (q (w 0xcec431858312a6 0x3041ea857116ee 0xaa6154822105f2 0xcb41988afd0301) (w 0xcee17d81270706 0x40d21eac1370659 0x1e6c3e68afd83e6 0x1bc28c87470e8a)))) (q (q (q (w 0x41741158231084e 0x146457e822e8e8b 0x3cc00280d100de 0x1f3439d874b0ebe) (w 0x1d140e887830f16 0x1bec0cb835d0726 0x44c22e84650b26 0x15cc06082f91b3e)) (q (w 0x151c65b856b0ade 0x395400e82a90442 0x7d43fd411389ce 0x263a0e8cc450652) (w 0x1d1665b8b9f202e 0x74089823703a1 0xbe406084e71caa 0xaec34041138442))) (q (q (w 0x1a942e9897283a3 0x1d747a480d50a32 0x405c2c187510df2 0x139c06085790db2) (w 0xe5237cc22105f2 0x41f415382b10576 0x139c6cf85050df2 0x160c08982f90182)) (q (w 0x1b6480b857f0af2 0x1412089c2210552 0x44c8338fa306ce 0x88406084e70afe) (w 0xd9e035819a8227 0xaa4089857104a5 0xc428c41138442 0x2c1437d4253845e)))))) (q (q (q (q (q (w 0xe568398ed68553 0x14642438f67131e 0x16d4319905d1e92 0x416437a86fb0dba) (w 0x32c411082f90182 0x139c28283d1147a 0x35477c46f98226 0x16d42d7905d0d4a)) (q (w 0x1a92298c531200e 0x1d842d780f301aa 0xf4436c9049144a 0xbe406084e70a0a) (w 0x314a37dc1130442 0xa2c4b94747858a 0x1b64630822b0e97 0x414c03587470ea3))) (q (q (w 0x32545928633143a 0x10a434047478db2 0x19e421a4429845e 0x198c21482290cf3) (w 0xd841288cb30e22 0x1d1c37785bd037e 0x146435285a71ece 0x1b6400280d101aa)) (q (w 0x414a114c7d7103e 0x4c00d8ff10b4e 0x8a4128c0f30002 0x1e5c3b087bf0f5e) (w 0x14a4273857f2092 0xbe406081130a96 0x8a637d85030442 0x1a9417b83950f41)))) (q (q (q (w 0x169c2dc86ed0c66 0x10a63768c50872b 0x7cc117902f00dd 0x3cc81d87a3000a) (w 0x1d243ad8b3f06ba 0x28f465b83d10df2 0x39547a584510fae 0x139c2b7856b0a8e)) (q (w 0x44c65882f90182 0x7c4129406f8442 0x1ec439d8b3f090e 0x3cc77c87570ebe) (w 0x1b646288a2484a7 0xd74298825301aa 0x141465b86f907a2 0x32c406082f909ce))) (q (q (w 0x16da298c2210226 0x1be62d38395143a 0x9463ad879304a1 0x143eb83951ecd) (w 0x10a47d986f2872b 0x1d441ca851901b6 0x2c2481f43958db2 0x1a9438882f701b6)) (q (w 0xf1c1ca81bf0b66 0x32c42bf86d909ce 0xbde00285290226 0x1bbc7879051072d) (w 0x16f43a886330c4a 0x14a42bf87d7103e 0x8bc1b3839c872b 0xd544c78b3f0516))))) (q (q (q (q (w 0x6fc50e8c950e22 0x146437c8f67072a 0x1417b80d101aa 0x1b642c1806f09ce) (w 0x44c658857f0fae 0x41243c085310a52 0x944110822905f2 0x14c4294857f14f2)) (q (w 0x44c65882f90182 0x3d9a037c2210452 0x311403742298af2 0x44c1e88b6b05ef) (w 0xe5608b855086cf 0x415a1b3c06f06ce 0x44c03784e7103a 0x14c60ce80be8853))) (q (q (w 0x15463d08cad0efe 0x1eac3bc85310589 0xcf406c87730eda 0x12342c085190aa2) (w 0x7bc21484870906 0x4c00c903d08d2 0x1bbc35085a71df2 0x417437686330c4a)) (q (w 0xbe406085bd0b76 0xbdc11085290a8e 0x1bc27383670df6 0x413c3ab44298226) (w 0x6c11b80f30a32 0x1bec29482f70852 0x88417c80c109ce 0x10a6089806f1962)))) (q (q (q (w 0x1dec3b787e70f35 0xa9c15c83990336 0x1a8477c881d207a 0xbe406085bb20ba) (w 0x88429485470852 0x1bc273836705ee 0x1bbc08986330dda 0xbcc129448d8df6)) (q (w 0x18cc246801b143a 0x10a465880c105f2 0x1bec17b82210a52 0x1be089806f09ce) (w 0x32bc1aa835d04a5 0xbdc1b3806f192a 0xbe427386fb0a52 0x44c65882210182))) (q (q (w 0x41fc118406f8852 0x3c1c5e3826d096e 0x41cc04e81bf1986 0x1c3c3708aff03e6) (w 0x1f8c2d3819d0d4a 0x3d9c3a487550f02 0x15e453c84510f62 0x146424385710b06)) (q (w 0x139c00280d501a2 0xf1c1e8822105f2 0x412a0cec113079a 0x218c46b8b2d024e) (w 0x2ec44594253a10e 0x94e3c48253109a 0x2314443879911c5 0x3fcc12988b510a2))))))) (q (q (q (q (q (q (w 0x15e42bf8a790e72 0xf340ce85710b06 0xbe4060851307a2 0x141403781130442) (w 0x121c114419d89ce 0x43c77a851903ee 0x1ce2114c4e7000a 0x15e42bf8a79072a)) (q (w 0x14141e883cd0452 0x44c273819d147a 0x213471388c2833b 0x1bc43f42299176) (w 0x9b62b8887484a7 0x67429e825306ca 0x1bc17c80c10452 0x8842b8819d0a7a))) (q (q (w 0x49c724419d90da 0x88417c88468453 0x2194114886e84a7 0x160c2d6886b05f6) (w 0x94c08984e7147a 0x3c06782508453 0x6940aa80790106 0x22cc44188b7024e)) (q (w 0x29e412982291176 0xf342c185790afe 0x3042738a3d0a0a 0x15c4110811305f2) (w 0x6ec505886a819f 0x1bc08987b7198a 0x15fc06785290ae2 0x33e11080c110d2)))) (q (q (q (w 0xf441e68f6f18d9 0x31142bf85790226 0x6c6624229819e 0x141484b87b7046e) (w 0x15fc7d18c450452 0x6742b880cf0af2 0x88417c80c109ce 0x20aa037c06f0226)) (q (w 0x2e82060c86d034e 0x33e39282e11766 0x44e0ed86091b39 0x67643a81ab10c9) (w 0x173a02bc0570865 0x8a630481d70c7e 0x2192128c36b1301 0x1b9475442538346))) (q (q (w 0x2b844c089a31d76 0xdc48388985058e 0xedc1be898085ef 0x26045eb42f9877a) (w 0xd9e17c836b174e 0x49405680b30301 0x22cc077884e815b 0xe5634e8310824b)) (q (w 0xc44794825f072d 0xd4c1ac87a087a3 0x1236098800e8853 0x24a21cac3950de9) (w 0x20aa25bc1ed1716 0x18ec2e745318322 0x6944ad45518c12 0x23022c0c86510de))))) (q (q (q (q (w 0x211a376c85f01de 0x42ac43a46f9951a 0x1d1e0d0882a8df7 0x18546e1474990ca) (w 0x21ac6e788468ea3 0x1d762c088748eab 0x96a3afc0a50185 0x22123b6c2cb05ae)) (q (w 0x6c443647738356 0x94612890148f33 0x142213c0f1084d 0x1c32055c20b0156) (w 0x185434a47ab84ee 0xd647a347af89aa 0x1f9e0d7882a8f7f 0x39aa3fdc6590cfd))) (q (q (w 0xabc1ce481d85f6 0x261603788669187 0x2abc1a8850316b5 0x216c42f8625164a) (w 0x21243c48e7b019e 0x20924d1c859109e 0x8447424afd8c06 0xbec43288790706)) (q (w 0x139c824904710d6 0x1b644d180ed01ce 0x268e2c18571130a 0x21b2585cdb92091) (w 0x140c59449a39346 0x1d0401e8328965b 0x42c6e780e701da 0x268c82484e7108e)))) (q (q (q (w 0x35ac43f49a390d2 0x2d6e436819d10ea 0xbda3b9c7731199 0x268c5ad42f78e3a) (w 0xf524d1c5710b06 0x94417c43d5841e 0xbe64d186f884a3 0x268e50183871361)) (q (w 0x94638e81ab04a1 0x74c0ec89db20f5 0x2d6e17d831d12fa 0x21d443b86251ba9) (w 0x39ec5ad83510de6 0x15c42c1895d1d86 0x252c4af4b5b8db2 0x7640e98e1f0476))) (q (q (w 0x1dd24afc865063a 0x18b47878d410fe2 0x21d4067887b0c4a 0x29ec379828310ca) (w 0x2574273895f06a2 0x15e436c90170fae 0x160c5ad886b0afe 0xbdc43f495f8ae2)) (q (w 0x183c4c0824a96b7 0x2d6a5b5c1db1d76 0x257c2b8858312ba 0x21b417c898504da) (w 0x824108823885f3 0x49c7cf83b302a6 0xbe443442398706 0xef4169895485f3)))))) (q (q (q (q (q (w 0x26045d0495d9d56 0x1c744ae837306d6 0x92430481ea92bf 0x443a04b5b8482) (w 0x2ec65018a6696ef 0x198c28282b71d95 0x1e6c4109049079e 0x1e443cb87b50e6a)) (q (w 0xa2c179803d040a 0x3c2c19283290bb2 0x15e42b884e70a32 0xf3e0378c450afe) (w 0x2f5e1e480130861 0x268a628c3c91ea1 0x2f444d28a831b56 0x39c07687409347))) (q (q (w 0x1a9406a87b298a7 0x282465b8a250b5e 0x1f5c36c801d0a06 0x21bc57e88788f67) (w 0x3c0ec8b5f1413 0x211c07380ed208e 0x41244c283f309ce 0x4dc09884e70a32)) (q (w 0x314c4234afd90d6 0x14648248afd07f6 0x6c6aa4afd89ce 0x21742d385bb0b6e) (w 0x100443c4c6d90b6 0x139c3d98c6d18a6 0x405c2bf857900de 0xbe4824878d0db2)))) (q (q (q (w 0x14644c2881d1cf6 0x32ce4358afd09ce 0x2d541fd8c5310b9 0x2bf4435881d1966) (w 0x139c28c9049130a 0x180c5ee85e895fb 0x314c20088930422 0x412436c83f31112)) (q (w 0x160c44284e70a32 0x2f741fd8c5297bb 0x26148248afd1092 0x2bf627385190b06) (w 0xf561ea848d1361 0x268e17d89a310c5 0x3c098881d10f1 0x139c6299047005e))) (q (q (w 0x28225eecbd101ce 0x114463f85a50b4e 0x268c43b80ed17ba 0xfcc2bf857909ce) (w 0x28262c188651cf6 0xe7a4d1c9a31091 0x7340a6826504be 0x1e0c22f8cc5086a)) (q (w 0x314c398850508a2 0x3b41fd906f10ee 0x1bc2738a0901ce 0x268c73d857f0af2) (w 0x21ac17c89850b06 0x2826273851915fa 0x1ecc3c6c78d18d9 0x15e403784e72092))))) (q (q (q (q (w 0x1b6417c90170afe 0x2c2e0768b0a95fb 0x3e440e8e7b15fa 0x2bf64c2886b1412) (w 0x216c82483c70f19 0x39ec57e8b0b00de 0x21ac50480f9103a 0xce43cf478d930a)) (q (w 0x1e4438786a50732 0x21e474789590b4e 0x1bc273814910ee 0x1e344d180ff0a2e) (w 0x3e44358e7b103a 0x160c4c282f91412 0xc7c27387548f1b 0xbe43c683cf0a2e))) (q (q (w 0x1e3632e87108eab 0x1d1451283c70c6a 0x139c28187b3173e 0x1b6480b87d71026) (w 0x1e7e4ad88c68e8b 0x416a3d9c95b11e1 0x10124d1c00501aa 0x3cc000801b1382)) (q (w 0x1e7c73d87b31346 0x8445ef47b3828e 0x1a942d288790d8a 0x276c40e49a381aa) (w 0x268c079801110f2 0x1ecc5aa886b1d86 0x1f3c36c851907e6 0x15e40a3857f0f6a)))) (q (q (q (w 0x1ece2b885830df6 0x1ecc0688a190231 0x160c4c284e70e8a 0x1b6480b857f0af2) (w 0x51c824876b0ec2 0x219208cc2f90eaa 0x54c4358745824e 0x117c3ae843500a6)) (q (w 0x10c23aec6fb0f6e 0x1ece1fd85190062 0x160c2b885030eb9 0x1d544c2857f0af2) (w 0x44c43b475d8232 0x10943878a5110f6 0x34406a85190d4a 0x24dc3f8875701e6))) (q (q (w 0xf041e387d70f62 0x51c4c2857f0af2 0x741df81190eaa 0x356273875d0a0a) (w 0x3543cf874502ad 0x1d542c185710df6 0xe1c7cf40d5930a 0x3bac34c89388227)) (q (w 0x8de5eb82368233 0x8dc37d8e7710dd 0x3541e780f90a2e 0xbe42b885830eaa) (w 0x117c21a40d5930a 0x35606a8868846f 0x1b141a38b071e49 0xa94765889485f3)))))))) (q (q (q (q (q (q (q (w 0x6ec12382410bfa 0x8441a38891198a 0x14c0a981271126 0x14645aa843507e6) (w 0x109c37d904908be 0x139c3d98e950ece 0x15e42c1857101aa 0xc2437c43cf828e)) (q (w 0x17a2213c0d5084b 0xf3c43547458d0a 0x6944af43cf884e 0x139c1e785048eab) (w 0xf3c2c18580879f 0x1d9e37d81528ebb 0x23bc447808d024e 0xf3c2c185710eba))) (q (q (w 0x1ece13383108ebb 0x1bcc3888677072d 0x257e36c835b126f 0x26163888f4d072d) (w 0x1e7a213c75d084d 0x221409288cd034a 0x35418483cf084e 0x167a092c5830ae2)) (q (w 0x219a1e7c719098a 0x23a2092c06f024a 0x492213c7250e32 0x160c432475d8a06) (w 0x268e63083968f3f 0x289446c85af1e85 0xd5c35290170472 0xd44185835b06be)))) (q (q (q (w 0x35427386d91292 0x154411a81128473 0x21fc43b887b0452 0xbe478d4113877e) (w 0x1a7c25987c5107e 0x146421981130ce6 0x3a54700906f00a6 0x35427380e90ece)) (q (w 0x6940938b87028e 0x11441e383c10792 0x8e42c185710782 0x1d740d281271cee) (w 0x16042bc857f024a 0x21d42c188650b06 0x19f2089c86b0ae2 0x44c21241258cba))) (q (q (w 0xe24150411381aa 0x8a641285e7160e 0x1be037811310cd 0x35cc304863b1d15) (w 0x3ccc0f582428227 0x8e638d83b4846b 0xa86101879314f1 0x10b22a8c5170649)) (q (w 0x1bec0ab445f88be 0x154428c80f90df2 0x251c17683090ae2 0x1be06a806f09ce) (w 0xe3206acb070bcd 0x160617d8a8320f6 0x2b4a34fc71f1db5 0x390a3aec3171406))))) (q (q (q (q (w 0x75c54947678d82 0x276e33385e6904b 0x10b2504c6690d25 0x1c646b94a1988c2) (w 0x2d74549825a95fb 0x92c1478a031d06 0x1c7c36a4b07848e 0x2aba5c3c6131617)) (q (w 0x2047744bd794ee 0x2f7e237859897bb 0x21d2636c6530bcd 0x76c5834cb39ac6) (w 0x31840924b0797ba 0x355635e8e4297bb 0x96a6cec6ad0631 0xbf44bd4d9f8506))) (q (q (w 0x17724bdc317063a 0x3df232cc65903fa 0x9dc1de4dcf8c56 0x7aa6eac1ab1742) (w 0xa2c3884e018012 0x39564ef8f209c87 0x121634084850cf9 0x2c1e5e18609160d)) (q (w 0x11625e1c1db1f79 0x39de2aa8e6b8aba 0x2c92741c30d0b75 0x29de31283c714ee) (w 0x1082092c2af0249 0x2c96223844b091e 0x27fa743c6530bd1 0x1ce43ff49ff87f6)))) (q (q (q (w 0x3a3e07c89449d17 0x3a74ec6a90b95 0xa3c10f4ea99606 0x152c2a1898e9d57) (w 0x3b2e30686d29d87 0x362276bc77f0f41 0x133c2d14d898326 0x3bd626686969db7)) (q (w 0x1b5277dc1210665 0x31fc3db4f1b8c26 0x3a1e1f98e8698ff 0x1162792c1971799) (w 0x42442ce4f278c8e 0x25547804b1f963e 0x68c4ae837306d6 0xc044ed825a9e03))) (q (q (w 0x1b141c383370d6e 0x2bf467488269e87 0x1ede25487b6904f 0x270a674c2b71e55) (w 0x1af46b149c38382 0x3d2e35e86d09e8f 0x3d4633584990715 0x2d927b3c6c11b01)) (q (w 0x1ac5364f6f8962 0x3e7e1b888689efb 0x3ece1b8897d1b01 0x2c7a75ecebd1a5d) (w 0x333c43450158ee6 0xcbc5228db0a02f 0x40ce30586cca037 0x220213cc2790191)))))) (q (q (q (q (q (w 0x199434a50358356 0x40f60d19092a077 0x79e2e381e70b95 0x40fe1f181e50b95) (w 0x922824c04b0bd5 0x18ec48a504b9302 0x2c3614a8b0ca09b 0x41aa827c0d50bd5)) (q (w 0x190422c505189aa 0x416e01f8090a0af 0x345211ac2090469 0xf6c506505d9a22) (w 0x40ee260903a941b 0x96a832c66704b5 0x301c38690678c86 0x301e38486af0dca))) (q (q (w 0x21aa835c6690d19 0x7b4743506d9daa 0x41be29e8a3c9d0f 0x41c632981ed0bd1) (w 0x16626d2c5f11b49 0xa4c1745075897e 0x56a149c0cd018a 0x1cf4214507f824e)) (q (w 0x1c143578a56a10f 0x424673a886aa113 0x53a849c4610c71 0x11bc4d0509780b2) (w 0x1eac54950a18e0a 0x17453647ab8c92 0x428e15784289527 0x41ca854c1bd0621)))) (q (q (q (w 0x8ba839c5791602 0xa462c50ab80ba 0x3d3e23d8f4e98b3 0x329a856c6bf1ac5) (w 0xbec5b84ca78d86 0x3b4638c8ed0a15f 0x34a2828c71920a1 0x1b1c7ce4d298d86)) (q (w 0x2b600680ac9f3b 0x25424aec1a312b9 0x41446fb49518c0a 0x28460fe8a109bef) (w 0x3bca80ac5892029 0x1aac2854ef397d2 0x42c638a86d10ab6 0xcea056c4570159))) (q (q (w 0x6ac067433b8346 0x405638e9014819f 0x2542739c6bd1ce5 0x11624a8cdaf0d52) (w 0x6142ce4daf87b6 0x42e62aa8598a167 0x21ea4bcc71312f1 0x2b0c42050bd981a)) (q (w 0x424e849867ea17f 0x419a860c387065d 0x419e384870d0dca 0x430e26086690d29) (w 0x8a2862c3ed0b9d 0x19ba114c2110d8a 0x2ac22485e90926 0x2ae209821300a2))))) (q (q (q (q (w 0x124e32d86551e19 0x211a786c26b0cf9 0x6440a750c7832a 0x2e0c1ce50c980ce) (w 0x43361b68c02a197 0x20aa867c07d02a9 0x43460c281911bc2 0x21aa869c2f30f39)) (q (w 0x6946ad50d59ade 0xbec0939020a1af 0x6c45ac5021834a 0x4366811893896b3) (w 0x294a85cd0b908b1 0x9dc52b4a53886e 0x421a13bc5ab1b4a 0x280c5da4a5781e2))) (q (q (w 0x436e3578708976b 0x437612783531e51 0x167286fc06f10e1 0x1b8c4d050e18ab6) (w 0x43961ef8d70a1c7 0x17c431d82771cc9 0x439e263859a84ef 0xeac874c6670d29)) (q (w 0x261c2fd8c07174e 0x1c742ad86c509aa 0x301e10a825a930f 0x428e1cc90a30739) (w 0x1cd43c781c120a5 0x21da3bdc77b0ef2 0x602875c86f21ca 0x97c34040a7814e)))) (q (q (q (w 0x9ec0f550ed84ce 0x112a877c2431e66 0x1b1475f50f18996 0xd447144ebf8422) (w 0x43d62b888dea1e7 0x35b287bc55b10e1 0x43e6320855f0d62 0x2aa87dc73d2145)) (q (w 0x2ae301813700f6 0x3c2c3298f891f35 0x3e26085901f0216 0x2ba280fc71d163d) (w 0x42c443840d581aa 0x16243c4859c95d3 0x1eac84450fd8ab6 0xe5c0a68678a1ff))) (q (q (w 0x188c2de830f0732 0x10c233cc3bf1b82 0xe645f0814d07e6 0x1382880c86b0422) (w 0x440e235848f09a2 0xefc33c83512201 0x1ac436b850f0e22 0x2b6c2cf46798ab6)) (q (w 0x26841a8846f2203 0x156c33c87090e0a 0x19e6436887b0b5a 0xe624d0c21110d5) (w 0x3d742f450d1a1a2 0xf3c3448685048a 0x3b42122c5fd0b3e 0x179c33284590eda))))))) (q (q (q (q (q (q (w 0x1a9c35786e50dc6 0x3e449e51058bfa 0x21940d48f431056 0x9147a1c18510d6) (w 0xd4413f83110376 0x268488287090e0a 0x160c28986790bfa 0x2d2a33cc4230ab6)) (q (w 0x21b25a5c55b0d62 0x167c0c291078732 0x16b42ad8b4b2142 0x914700841c9697) (w 0x17f42cf8745079e 0x1c24382827f1e86 0x2d2c2fe89a1220a 0x19e4350830b061a))) (q (q (w 0x16b42ad85830a26 0x377443742458846 0x156c2d6824514ca 0x19e62478458848b) (w 0xbe64358f4505f1 0xd1c75f804d0451 0x1c22114c5f70b56 0x125422c42f985f2)) (q (w 0x29ac1f285eb0bce 0x1ac437286e30a1e 0xbe42fb85ab0d4e 0x21dc2d585f70f56) (w 0x209c43b42f98ab6 0x21d4122855b05f2 0xbe615f839e848b 0xd1e118830f072d)))) (q (q (q (w 0x29942d690eb00da 0x219c436887b0576 0x1eae0d48de08e8b 0x1b411882b91056) (w 0x219443b886f0386 0x8c2413c86710da 0x377441349a18572 0x156c2c1874504ee)) (q (w 0x209e1f284588e8b 0x3ac0a6805921f5 0x1d1443a405981ca 0x15c40378871048a) (w 0x1d160ca8398848b 0x43ea055c0ab1011 0x39407581090292 0x10cc1e189fe9697))) (q (q (w 0x3bbc21849ff886a 0x11443a083fb0a32 0x8a443b89ff0952 0x3ac2898185029a) (w 0x8a6437887b01ca 0x428c0a7805b0e79 0x15fc5a585790452 0x160c43280ab10de)) (q (w 0x394075886d10f6 0x1cbc435806f21ee 0x1641a340ab848a 0x21b4433887b0576) (w 0x21d202cd0df0156 0x15c412280590e32 0xd9c2c1819c80b3 0xaf45c440ab90d6))))) (q (q (q (q (w 0x1dec53c819f08ca 0x145c1fd814f0e72 0x167c24e8fff1462 0xe442bc8583033a) (w 0x21bc87b857f00da 0x1bc433887510f6 0x2992114c0ab0ba2 0x3ac114887521ca)) (q (w 0x27fa114c05901ca 0x160c2bf819d1cc6 0x1cd484142458af2 0x21dc0368244868f) (w 0x43dc4c3827710de 0x3ac037886710ea 0x16411480ab01ca 0x1bc438857110d6))) (q (q (w 0x2ac38e88748157 0x53421a405980b2 0x8a63e183d68157 0x166434857100b1) (w 0x3052122c109212d 0x38ec02c427783ea 0x36cc532405990d2 0x3f0c118477b8e2a)) (q (w 0x1643bd8874930f 0x3a02cc0591ce6 0x15c402c477b96ae 0x27fe1a88a3680b3) (w 0x166037805910e1 0x31251bc4f5104d 0x211a5a5c029004a 0x12cc02b4b8980b2)))) (q (q (q (w 0x1cc43ab80f480af 0x19fc317900c81eb 0x29e485284a90d02 0x3d400d83108eaf) (w 0x398e06880f49c03 0x116275fc1ef13dd 0x3fd43cf4eef88b6 0x13d4268859a9e87)) (q (w 0xafc4174fc38a16 0x2e0c456500d8576 0x3d0c43a500da01a 0x142841cb891e87) (w 0x14620c85ef0932 0x221a84bc6c51af1 0x43ae71390a58b06 0x2e240ab81a50f3d))) (q (q (w 0x44160d290a4a1f7 0x3d4c00751098362 0x35c42898145034a 0x442e5c48ba509ee) (w 0x4436235849108b1 0x166c887c5830df5 0x13402585ef221a 0x1aac35a84f52216)) (q (w 0x156c8418ba51ae2 0x31c2841d0fb1712 0x14542264c71822e 0x270c39e8b01064a) (w 0x21d24e1c2ed18e2 0x1c648705083a106 0x43ee0d88d74a1c3 0x2002885c5831109)))))) (q (q (q (q (q (w 0x2b5c4004bd997b2 0x443683c87c095af 0x21c2700c2ed1c01 0x2f52841c06f2106) (w 0xdcc844511185da 0x1aac3568f82a113 0x181c72d8df49f07 0x142272dc63b07be)) (q (w 0xc9a889c55709ea 0x445e176911583ee 0x1a9c84751198216 0x267477890db176a) (w 0x95c1c7508f86e2 0x9c434950db84aa 0x12d441f511b8c86 0x4540858848896b))) (q (q (w 0x447e30886cca23b 0x10ca890c6af16a1 0x1b8c413512387f2 0x4382089cd730226) (w 0xefc51451258362 0x1ac4311850f224f 0x1a847518d6ca253 0x156c5ec8bd50d62)) (q (w 0x44a43844bd98386 0x156c5ec83511b82 0x28c2751c87717b3 0x22fc5e48eed149a) (w 0x22dc45e889b0c3a 0x14263588508949b 0x2e9a751cea310cd 0x345426286930cd2)))) (q (q (q (w 0x7dc5c6512986d6 0xd962ad8364a257 0x3e5c6b8802b0631 0x2fcc18c4f9785f6) (w 0x35c435c86411726 0x2fce2ad8ba51286 0x96a833cba720cd 0x1b94412876d1c9a)) (q (w 0x1db6304863b0d5e 0x1b242fe820d0bd1 0x1694183841d0d76 0xfbc2db800b0012) (w 0x35b4311850f077e 0x156c22a86e309ea 0x133c349430784b2 0x1ebc18384590c82))) (q (q (w 0x1a0c877430785c2 0x1a0e2ad86e31ada 0x38ec42e8eed10a5 0x1a0c22c8ed10c2a) (w 0xc1c32986670536 0x419c89282e10a26 0x21a443b831f0ab6 0x2bac82d8b5a860f)) (q (w 0x8d410489b10c2a 0xb841288b4920f2 0xc1c435423584aa 0x44942ad9067046a) (w 0x415c4a142358a26 0xfba183c55b1276 0x142c6b886b9179e 0x190c1bb46838ab6))))) (q (q (q (q (w 0x14ec6b687090686 0x1b262ad86e309ea 0x3e3a089c76d0225 0xdc45e1476d8216) (w 0x2d6e0fb876c904b 0x1db60fb83f90ed9 0x19ac10b84190bdd 0x2f0e1288894842f)) (q (w 0x26740ed86b30629 0x156c7124bcf86e2 0x3e3e26585989c9b 0x1a4a82bc6b11749) (w 0x385c5d2505b8ce2 0x38d47344e178ab6 0x38d62ad88271e4e 0xf4a793cef11769))) (q (q (w 0xb3c5d343d388ca 0xd441758bd4a25b 0x44c6153839ca25f 0x21924d0c06b1341) (w 0x17ec81d5133831e 0x32413e8020a077 0x44de168825aa26b 0x21a289cc5831129)) (q (w 0x9c41744bef97de 0x14262848708a277 0x3cba89ec21708b1 0x15e47834f2f83ee) (w 0x3cba783c5a703e6 0x1c6c4364f2f8caa 0x306e12b8c1aa27f 0x450603283cb17d5)))) (q (q (q (w 0x25628a1c2b5131d 0x1f0232bc65707fe 0x187a60dc3831836 0x6ec2e685cf0b56) (w 0x1a0411883bf0c46 0x108c15e806b16ca 0x359e6b3844496cb 0x21a28a2c9dd02b1)) (q (w 0x183c2254de39bc6 0x23028a3c3df011a 0x231a8a4c8d31cf6 0x43c813514b9cf6) (w 0x10b400b83d6a04f 0x1ad450640178866 0x3ac0728740a29b 0x454630789f0a29f))) (q (q (w 0x454e237846b0b8d 0x123c22c914d0abd 0x2348a39113088e 0xb2c874455f87be) (w 0x2f6447050e99e4e 0x438489289b9113e 0x2f6442649b9a16a 0x42d44dc884b10b6)) (q (w 0x438489291049373 0x44141b28850a20b 0x44162b8826d1372 0x419c1678ea31499) (w 0x15c485a826d0ab6 0x22d2751d1050d96 0x3a8c44f88e117b2 0x3a8e2b890b504da))))))))) (q (q (q (q (q (q (q (q (w 0x415e2ad90571339 0x2314471876d11b1 0x44147519057113e 0x444e2b890b504da) (w 0x229c4668ed51175 0x15c48875125922e 0x44ac45b510fa1c2 0x226c45988bf117a)) (q (w 0x212c5ec885a917b 0x2f64478514d8e32 0x22728aac7191142 0x4464467489d9c76) (w 0x453444e8bd9123a 0x449438c88bd221e 0xfe462d489d8ae2 0x229c46688ef117b))) (q (q (w 0x27fa887c571122e 0x13143348e21030a 0x443c38c830721c2 0x443c2ad87191e4e) (w 0x3772183d113113a 0x27fe38c889d8ab6 0x4492887d14d1099 0x2332889c57113fe)) (q (w 0x15c448b88a71f46 0x449438c8bf2a24b 0x9b2183c3072226 0x1b2c183861d13fe) (w 0x6146108e20860f 0x209c28751138e32 0x25046b65125a252 0x9b42ad83070c76)))) (q (q (q (w 0x25061fc8a58860f 0x12f41eb82b91f6d 0x1ed453c87e50f8e 0x15e4218843308ba) (w 0x18ec4a14fb78afe 0x156c0a389b92253 0x1b8c892514d8e32 0x18ec7328afd0d62)) (q (w 0x156c2b889b910a2 0x1c6489249b98e32 0x1b8c3588e650c76 0x143a892c55b15fa) (w 0x23641fc806d1a2e 0x3a8c57e86b1224a 0x15c48a689b910ce 0x250a4dcc26d0ab6))) (q (q (w 0xc646b88bf30b8a 0x250e17d87190ab6 0xc1c4dc8ccf10d9 0x238c8928ea29373) (w 0x303a5f9c26d1372 0x419c1678bf306e2 0x156c18389b911c6 0x20fa4dcc26d0e32)) (q (w 0x2fce38c883117b2 0xae41cf83511c41 0x61438c886717e6 0x156c89490e1035e) (w 0x1b47db4bf38e32 0x1bc5ec915507f2 0x345e38c86730ae2 0x1b2c68b8f991499))))) (q (q (q (q (w 0x2fcc88788670e32 0x38861a8826d1372 0x1c6445f8bd91239 0x96c14790c0917f) (w 0x160c68b8a4d1106 0x190c35386b30dca 0x22fc7108dc10e12 0x1c642ad8867221e)) (q (w 0xc1c4dc8bf30d96 0x6a441748bf84da 0x209c21883cf00d2 0x22041fc850f077e) (w 0x1ac445588a11096 0x20be2ad8afd0dc6 0x209c1e781a913f9 0x212428783f91f6e))) (q (q (w 0x1bc426885310ba 0x1ac42d686730ae2 0x156c57e85830dc6 0xe7c15c88369097) (w 0x22241e781850352 0xd441df88271282 0x156c57e86e31cca 0x20bc425850f10f2)) (q (w 0x22fc57e86b10b06 0x26e4136855b17e6 0xc1e13683071286 0x3fcc1e58d4f1fd1) (w 0x227a417c45d0b4e 0x2274183484ba06a 0x43e2183c26d0e32 0x3f2c45448818ab6)))) (q (q (q (w 0x1c74726489d915a 0x127463990fe917f 0x212c4a1c59f0b4a 0x227432a85831dd6) (w 0x228444f88ad0e3a 0x1b2c183861f1156 0x216a425c26d0ab6 0x2276726885f1f96)) (q (w 0x22ae4728fcb11c1 0x3f2c2c18c2d0b3d 0x28c424e887b0966 0x156c1fc88ab113a) (w 0x9b4183887910de 0x1e244a1489d9096 0x217c32a85831dd6 0x22ae2ad85711c9a))) (q (q (w 0x156c4558e2510a5 0x11445bb81e69157 0x3bac2f085a503f2 0x28c41df845d0afe) (w 0x15e41fc89411dca 0x42246e049438caa 0x167c24e867b0c46 0x250c2c188890356)) (q (w 0x156c455887b0caa 0x156c6ed90ea9157 0x26e44a188509373 0x21e445588e511b2) (w 0x1b2c183861f113a 0x79a44ec84b04da 0x166c55b849d13f2 0x16944a18851034a)))))) (q (q (q (q (q (w 0x221c7e58eeb11c2 0x236432a83f90b06 0x227438e88e311ca 0x1b2c183861f1096) (w 0x9b20f3c26d0ab6 0x167a0f3c1e720ae 0x20d42c188870352 0x2144518849d0966)) (q (w 0x239446c83f91372 0xc1c0f3889f11c6 0x3baa0f3c26d0ab6 0x2364425c65520aa) (w 0x79c38e88e311ca 0xf5a0f3c26d060e 0x7c3a087cb1f96 0x1f2a44ec23103f2))) (q (q (w 0x25c445448ab9b72 0x42ec6504943915a 0xf0c78f85791816 0x70c5098eed1986) (w 0x37924dcc8c1123e 0x2244722885b034a 0x26e42c186551f96 0x29a2526c55b0dd6)) (q (w 0x26e422e82bb113a 0x3b9403689411462 0x1bac1fc8943149a 0x9b418381e700de) (w 0x195c80c8f06913b 0x23c415d8a210386 0x227445088f5116e 0x28c244ec1e7060e)))) (q (q (q (w 0x217c7728941105e 0x160c46988952042 0xfe44a1891f2256 0x3f2c7cb88ce905f) (w 0xfe44a1882f1f46 0x20be44e826d060e 0x189c4b890730bb9 0x169c32a89ad0c52)) (q (w 0x228447a88f1113b 0x22b2417c307105e 0x7c7f349439096 0x29a411884a903f2) (w 0x3b9403689411462 0x66c1cf49ad87f2 0x114431c878104d6 0x38f42bc8e4508c2))) (q (q (w 0x15fc32a8b1b135a 0x250c2c1887b0576 0x16b42b8806f0dd6 0xe7c05b82309287) (w 0x1f9413582670972 0x118424187b50c72 0xaec2bc8b1b1c8a 0x250c45088f50caa)) (q (w 0x15c4375882f0b5a 0x2de43c81e7060e 0x1ed43f290370971 0x79e33e867f0c4e) (w 0x12e647288bf10bd 0x219a417c58321f9 0xc1c43d8877113a 0x112c0218442860f))))) (q (q (q (q (w 0x250e09b8336913b 0x2dc13690e5060d 0xe8c6a940b790f2 0x142435c86ab174e) (w 0xe8e0ce859e860f 0x1b2c2c18235098a 0x8d6184855b0ae2 0x160c43480cf10c9)) (q (w 0x42d413680b7046a 0x2992067c86d0ae2 0x33e067826d0e3a 0x19ec4ef86270541) (w 0x33e067886c846b 0x3bb438785150d49 0x31545aa42a18b4e 0x142419082a08a13))) (q (q (w 0x145c78542a1971a 0x2d1a387c65512e2 0x444c87049ad83da 0x22547e588889373) (w 0xa8438788f4949b 0xe7415f889494cb 0x256c0c281a52102 0x2dc4dc8a650b06)) (q (w 0x2242532c26d019e 0x2dde87081a50b06 0x145e34c85170bb5 0x247c32a8f0b0e22) (w 0x247e1368a6516ee 0x220426a90752171 0x156c38c82a110a6 0x1c3c42f42a190b6)))) (q (q (q (w 0x9b448f885b0542 0x24ec84e85988543 0x1b22387c7190ab6 0x1c3c13646c98e32) (w 0x247e12f8b1a9103 0x15e42008de50469 0x25c432b81a515fe 0x299646988850caa)) (q (w 0x4512526cff51499 0x2994526808d1eae 0x21dc2ad82210b06 0xe6c7578b1a949b) (w 0x6140d48829057e 0x127449c86d70b36 0x15e42008849046a 0x25c432b8aff0b06))) (q (q (w 0x217c32a855b0442 0xa844408a4d10b6 0x8d613680cf016e 0xa860858a151f35) (w 0x6440348f23029d 0xd4c1878bc68737 0x169c1ce83991952 0x133c36484589103)) (q (w 0x22040c283cf0b3e 0x156c1c8857f0af2 0x2ed21e7c3090e32 0x231c4448bd107aa) (w 0x1b260318ca287ab 0x1a41cd801d0861 0x19843d588310737 0x22dc5e48eed171a))))))) (q (q (q (q (q (q (w 0xf52418c5a71106 0xf564638889070e 0x21943d5839b1055 0xfe47768b8d0cc2) (w 0x1c644188ef107aa 0x8841e785a70ab6 0x33c13685830542 0x156c6ee80b7046a)) (q (w 0xe6e43b826d0e32 0xf3e1fc8ee51f91 0x10040f38ca919d1 0x3f2c2bc8aff1602) (w 0x21ec32a865712e2 0x79e15082210ae2 0x426084840115b9 0x33c05b81e710ed))) (q (q (w 0x2bf2067c2350736 0x157a089c55b0226 0x212c48c41e78c1e 0x223c780871b046b) (w 0x21640f388ef0b06 0x33c05b857111be 0xf5685a81128737 0x100646c87551111)) (q (w 0x10022afc8bf11c9 0x1c442c186991dd6 0xf540f3855f0caa 0xf562b880b7019e) (w 0xf54428871d105d 0x1c64089439b8736 0x10b41e2873c8227 0x166c24e84291e1e)))) (q (q (q (w 0x40a41768d3d07f2 0x24e21eac359188a 0xf5447a86550a2e 0x311437d83d121ba) (w 0x251417685832052 0x2d5407c815a87ab 0x14c1df8e6909ca 0x166c24e8433085a)) (q (w 0x231a200c55b07f2 0x1bec20088891fea 0x8842b883d50b06 0xe6c2d681e70ab6) (w 0x2dc067826d0226 0x1ed43178b1a8737 0x80c7958791056e 0x439408c88528407))) (q (q (w 0x44c1cd885f0caa 0x46606780b704da 0x79c583823511dd 0x33c08c88591176) (w 0x44e211ac571016e 0x142407c884b1f4a 0x76c753850a8737 0x212c8a443d5916e)) (q (w 0x4640f383d50736 0x33c11a81130ab6 0x1c745e741e7816e 0x36ec35a91508737) (w 0x214c425885e87ab 0x79c42681db07aa 0x46411a855b0226 0x234a08cc0cf016e))))) (q (q (q (q (w 0x38ec42588e51786 0x79e13681130b06 0x222211ad015118d 0xc1c2ce440184a2) (w 0x8d420083df1b76 0x250a11ac55b0e3a 0x7740078387041e 0x1aac35c84f703ae)) (q (w 0x23144438dbb07aa 0x38ec2c1823511b2 0x79e136855b03ce 0xe6c45982511751) (w 0x22d473d88c4846b 0x156c1fc8f9b046a 0xf5211ac1e704da 0x94645a88d903b6))) (q (q (w 0x9441cd90e5116d 0x9b42ad81e7046a 0x79e05b80cf0232 0x436211ac2ef21b9) (w 0x80e32a82350406 0x93415790930249 0x394101c203046b 0x8842d68add07fe)) (q (w 0x19542bc81091c76 0x15e41ff8202849b 0x93407f8b1d0caa 0x38ec43d86550212) (w 0x44c2d682210dd6 0x79c05b80cf04da 0x452c45b41e78232 0xa8443d884b1c56)))) (q (q (q (w 0x9b4089855b03ce 0x2de08c80b7019e 0x33cc18d40cf90f2 0x144431186b9077e) (w 0x33a089c70b0a16 0x3b1208cc5712106 0x79e35a86ab0c06 0x2cdc41a91091f85)) (q (w 0x51c46c91050972 0x38c444f8d71077e 0x4642ad850b0d62 0x44f4404420384da) (w 0x44c501820307b2 0x1aac6b880cf11c2 0x1ac471884f50d6a 0x9b408c855b0a16))) (q (q (w 0x44c4dc826c8227 0xd4456d859a8407 0x34bc18d9103049b 0x1ae435580090056) (w 0x188428584f50d6a 0x11ac12642518d96 0x94467083ef0e16 0x1ac46b88f97019e)) (q (w 0x9b408c855b0a16 0x44e1018113049b 0x80e3858bf70635 0x80c404913d1405) (w 0x44c1ec89ff0407 0x1ac435c86b509ea 0x33c2858d710d56 0x44e13681190ab6)))))) (q (q (q (q (q (w 0x464136836510d9 0xd44868884684a3 0x1c64089855b17fa 0x44e128811904da) (w 0x1ac43268edf0a1d 0x1d64718870d04f6 0x21b42ad871d06e2 0x944089824c8543)) (q (w 0x13d41ec8202849b 0x1aac35886b90d6a 0x80e2ad8ba51ae2 0x93408c80cf0226) (w 0x44246cc411384da 0x17b46b883e7001e 0x44c08c826d0d06 0x9462c18788849b))) (q (q (w 0x15c4126885105ee 0x936089811904da 0x242183c2591e4d 0x423c0d98f330086) (w 0x21b417b82e12096 0x1c64778830714d6 0x9b42ad80cf0bfa 0x9340a381130232)) (q (w 0x93613681190542 0x180c38c84d521d1 0x156c067824d0406 0x80e089811904da) (w 0x3664126c35115b5 0x1ae41f3800f062e 0x142c34185ed1ae2 0x44c10188470ab6)))) (q (q (q (w 0x198a150c26d0232 0xe5c3cd8821056e 0x8141a887910f2e 0xbac179828b062e) (w 0xc94785857f007a 0x17440858f9b0652 0x44c1108119019e 0x3e82101c2a10406)) (q (w 0xe1c43242a18d8a 0xdb4535886b0542 0x80c831858306ea 0x80e0898119019e) (w 0x80c5d281e71011 0x44e13680cf0226 0x79e38585c50635 0x280a101c3eb0b99))) (q (q (w 0x209c0f3800f042e 0x1ae427b84f507d6 0x142c6b886ab0d62 0x9b408c855b0b56) (w 0x80a067c0cf0226 0x33c43e411383ca 0x79e65582c28233 0x80e1fc8b5b10d5)) (q (w 0x9b4150d0b10231 0xd960ca814e860f 0x2fac0e885b50461 0x20aa1cdc4af0576) (w 0xd4c18843d5832e 0x3c843c881cb0f36 0xc9408b87bf040a 0x45e17689ef188a))))) (q (q (q (q (w 0x25ba0e5c3c717d9 0x20c0ac43d9825e 0xffe279851a87cf 0x3a200c6651759) (w 0x5411544b99a62 0x157e0f790028a2f 0x171639c90a701e9 0x241c491880d11f1)) (q (w 0x119431a462f9236 0x1a0e6c6800e8caf 0x394075855f18f5 0x7f457f475585da) (w 0x1794027821a8eb3 0x2d9c5d047898bce 0x2ce23dfcbb31642 0xd0c0b34809852e))) (q (q (w 0x1c2406ec17701ba 0x428481f800e905f 0xddc26a89750876 0x147435487091e22) (w 0x20bc0b181651cb2 0x6ac37184551392 0x15542cc84d50b3a 0x213649d89049063)) (q (w 0x249c1e385a71af5 0x2bf436189210e0a 0x5dc47b84e11cb2 0x1bc48889c91062) (w 0x1b8c22a8457109a 0x15542ce81a90b32 0x1a1c54488729063 0x1c1422a845709c2)))) (q (q (q (w 0x20ea343c6e30aaa 0x1afc46e890f179a 0x1a1c26a90a12066 0x2402343c6e30aaa) (w 0x215441c80692246 0x138449d88eb1ce6 0x213624e845508ae 0x236c41c82f91205)) (q (w 0x1bc42684d51276 0x20c438483510d0e 0x6ac2cc81850dc6 0x15542ce81a9034a) (w 0x20c606788708d0f 0xbe4487484d80de 0x396475b8e9c85f3 0x25d428e84370876))) (q (q (w 0x237417c883a886f 0x213426a90a1086e 0x16640d481850d0e 0xddc0bb816306a2) (w 0x9fc2ce81ab02ca 0x1b8c2aa87090e0a 0x3f04151825a82c7 0x115c72c851d0d86)) (q (w 0x1384344868510e6 0x5dc0bd817902c6 0x213422a845702ca 0x16642ce81a90d0e) (w 0x1554382870904fe 0x272443941638dc6 0x58e343884d02c6 0xe442cc84d70369)))))))) (q (q (q (q (q (q (q (w 0x5960b185550b3a 0x20bc28e843d02b1 0x16742cc86e31392 0x1bc43941778aaa) (w 0x5960b2817702f3 0x16742c481771379 0x267437c41778aaa 0x166426b859d036a)) (q (w 0x58c371816502ee 0x107a0b2c55500de 0x3740b3851d001a 0x396206ec7090686) (w 0x272406e86c3105e 0x1b8c22b816502f2 0x3760b185550b3a 0x23720b1c93b10e1))) (q (q (w 0x58a0b2c8db019e 0x349421940dd81ba 0x20c44394163829e 0x6440c4882c82ef) (w 0x221c0c3883482f7 0x13c19b417b82f6 0x190c1b9870c836b 0xa86150887085f3)) (q (w 0x1b455882850461 0x3a9443943438386 0xa86150887106ef 0x10de247846f08b1) (w 0x2a32237c3c719a9 0x1c42342c2a1199e 0x12543494687a046 0x1a1634288468d13)))) (q (q (q (w 0x12e2417c1790541 0x12fc2048d471e62 0x220679b882a9063 0x220e2d58c070bdd) (w 0x407a459c0671eed 0x1a1245ac6850362 0x2d9448548b79c4e 0x12cc0358b35078e)) (q (w 0x2294487883b11da 0x43ec45a8d6f00de 0x6c438e83671692 0x421434248bb8d0a) (w 0x420c5bc89009277 0x240c4518b9b1072 0x23ea4a1c06f11d6 0x2d2449d89431176))) (q (q (w 0x156c87d871d06ce 0x1a140d888b5116e 0x1a140d88d770b12 0x1a16049815c86cf) (w 0x17ba404c809169d 0x22d6361851b0d6a 0x3a7445bc6b50a35 0x3eb446448bb8b96)) (q (w 0x228c5cd88b91202 0x284c43348b991fe 0x226c79788c09277 0x21dc43c83c71276) (w 0x22ec45c886b10de 0x22d430f815d0046 0x168424784911012 0x4b434284591646))))) (q (q (q (q (w 0x42b47aa815701f2 0x15740d883670e3a 0x4b400746858aaa 0x195415e867e9013) (w 0x6c4342859c9137 0x156c73b8df90e3a 0x1c742ce81b10e3a 0x1a1638e8b590362)) (q (w 0x22e60ab8d9913a5 0x1a140d88ecf0362 0x1a1638e81b1163e 0x43da45dc0dd08b1) (w 0x16fc38383710df2 0x3c0c222844907e2 0x116483a855b1c46 0x1a1465c800f1d32))) (q (q (w 0x21c2460c71d01ba 0x3b7c1b886f98df2 0x386c342803f088a 0x24ee208871d0996) (w 0x1c144a1c6a71831 0x38c434286f88e0b 0x10442ae8e1b1286 0x1be6460800f1276)) (q (w 0x4fa45dc71d1175 0x4c0a748c18012 0xac41ae839e9277 0xd741aa8f0e9287) (w 0x372c65b879c9373 0x27261b98954937b 0x39e24b6c38312d9 0x42a24e9c6e506d6)))) (q (q (q (w 0x1ac428f49ff86be 0x2d7c5534a158d4e 0xd42ef4a4d83ca 0x299665d814f0066) (w 0x13ec181813501c5 0x2ac663a839c94d7 0x53c17980331485 0x2ac419283291276)) (q (w 0x1ae428d4033988e 0x15fc79e4ab18d5a 0x232c03788c895b7 0x2bfe03788dc95fb) (w 0x12cc5b24b0782ca 0x12ae2558c16963f 0xc5a59cc71f1325 0x17cc2e54b4986a2))) (q (q (w 0x2d661808d14969f 0xe5a5adcdb10776 0x1c844c94b6786b6 0x53c07c8a1a96ef) (w 0x1bc06788fc9437 0x25ee53d897a971b 0xb844c08ebb0c31 0x22924c0c241048e)) (q (w 0x341c2014ba9806e 0x330c131822a975b 0x17cc06a4bb3837e 0x2ed631d8da481ab) (w 0x117a5e1c65312e5 0x119c79e445f88c6 0x1ff63fe8586978f 0x2f266a783f70859)))))) (q (q (q (q (q (w 0x30ba5e6c6470b99 0x2f3e17680e901e2 0x107a5ecc0e92061 0xd447504bed891e) (w 0x2fde65582c097e7 0x24b61e0862b1259 0x301e2ee8cf10bb5 0x352605c1ab0b41)) (q (w 0x11b42ce40d58d7a 0x30663118a24982f 0x153249bc6d9126d 0x30b63fc80ef0af2) (w 0x1b1c09d8383066d 0x3156094851c985f 0x1cf2496c54b1259 0x301a639c0e701da))) (q (q (w 0x31ee53c8c758fa2 0x3252651c7230da1 0x32561e385bd061e 0x1462654c1a50159) (w 0x14e422c4cab8d36 0x32ee2d584150d76 0x333e3a184f70695 0x3e1a670cec91401)) (q (w 0x1cd2674c72509b6 0x170c2864cf181ca 0x33ce18e85c39c06 0x2b4255acab517a9) (w 0x259c2824ad1832e 0x18c02d83ce9a0f 0x345e1fa87d6879f 0x129c692c5490b25)))) (q (q (q (w 0x100620a84009a8f 0x14426a9c1ab1ac1 0xf7c6f74d618056 0x372e3908da69b83) (w 0x35826e0cdc11be9 0x2d9a6edc023170a 0x288c83d4b678576 0x154c2ac86789447)) (q (w 0x14726f2c59d0b42 0x1b46734e21892a 0x16c01c814e99cf 0x389e8248d2e9c4b) (w 0x38c636184150a35 0x13cc71ec5530a15 0x39962ac8eda9c9b 0x39a61358263073d))) (q (q (w 0x208a54dc05b1535 0x13dc2864e798b56 0x3ac1ab855e9d3b 0x281c751c9ff01ca) (w 0x12ea757c2ed064e 0xf5a25dc5930906 0x12843db4eb788ba 0x131438f85988f6f)) (q (w 0x2d3e2d58b4e9d77 0x142a762c40f20bd 0xdc471f4ec989ee 0x18463088a889db7) (w 0x142c28685971ea5 0x37c2e183189dbf 0x36640ae800f0882 0x142c286859702ae))))) (q (q (q (q (w 0x365c2cb85108883 0x3c54183191b32 0x110622086b909ee 0x11046ed8ea71dbd) (w 0x365e0c68e048883 0x376e2a380610b25 0x148276fc6451de9 0xf947044eed8246)) (q (w 0x16742628d589c13 0x3bc673285a11ab3 0xa941de83510de5 0x3bd636c86251ee2) (w 0x3c0638f81a51de1 0x3b0a783c33f071d 0x320432d835506ba 0x377a788c2bb1aca))) (q (q (w 0x1f446144ddf835e 0x2e3c6648c7a9e3f 0x31d663a879c971f 0x352263dc2bb1f29) (w 0x15343784c439886 0x5d43fe4f219b9e 0x2c6c12f8cc29e47 0x18c21a4b1b8c52)) (q (w 0x3cce5e590a69e4f 0xed279bc2f30abd 0xaf47c54b5996b2 0x3d56257867a9ea7) (w 0x312a599c7211665 0x3c7c6034c4b8d82 0xad615a86809e3f 0x41721a5c34b143d)))) (q (q (q (w 0x1aea50fc2cf174e 0x142c29a8d4901be 0x37e2d586c309e6 0x1df2200c6c30801) (w 0x2c06f4f718c7a 0x4ec363852481bf 0x18c02d87389f0f 0x35f63638d7c9f17)) (q (w 0x6602f8019017d 0x5a05fc6bf07fd 0xafc6f44f978f8e 0x2c7632a8b1c9f43) (w 0x287a69fc7c51a7d 0xa6c2f54a1f8e36 0x1b0c20785ab0bea 0x111a7d2c66d0cde))) (q (q (w 0x15b45c74fb79556 0xb6616c87c0971f 0x100254bc3c1152d 0x101c21844018be2) (w 0x10d401a84069f83 0x3b461b4fc3885a 0x14bc06b8eb2986f 0x37b620d8dec9f93)) (q (w 0x1b1c18181350665 0x3fce30486909fd3 0xe722dec2650b79 0xcc3a2900384c2) (w 0x64c49e5015832a 0x407e1f58cda927b 0xfb2337c29f0cdd 0x33c223bc02908ee))))))) (q (q (q (q (q (w 0x103c7db4cf181d6 0x4a44ab4fb79c8e 0x40c627d813ea043 0x40d651a869d13fd) (w 0x24aa636c1ed18d9 0x40439c462f8c5e 0x104c83b40fb81f6 0x13f437344138d8a)) (q (w 0xcfe19f89a489fb 0xcfe19f80e116f5 0xcfc35d83451349 0xcfe17d85ab0d8a) (w 0x7842e4827f0635 0x16ac10a825b0dcf 0x96a5bdc33f05f6 0x2dec2f386e716e6))) (q (q (w 0xbec2d586c5067e 0x2dee03788fc867f 0x1b1410c8b031045 0xcfc00782fb0b56) (w 0x3a19fc2fb16e2 0x208e00781e5154e 0x4126362841b20ed 0x412e19f85f110f5)) (q (w 0x11541a486470dd1 0x13e627c8a268693 0x79422c83e91799 0x1ba67f4800e8c8f) (w 0xfa60f283e90b99 0x1b147f48b711d51 0x289e19f85e305f6 0x2c0c19983830281)))) (q (q (q (w 0x50617d86c51d0a 0x1ec46dc84ed0a31 0x12a425087c30f96 0x3efc518801f1d6e) (w 0x41e2581c2bb14b2 0x2c0c46d8e851506 0x23ec1f982fb10aa 0x42bc4ee8332979b)) (q (w 0x16b445188eb179a 0x17dc2fa82fb0d8a 0x2f36513833f0bc6 0xbec8578efb1d51) (w 0x215c7df88ec9b73 0x5e277dc06f114a 0x23b25e6cbcd144e 0x4156452885714b2))) (q (q (w 0x2f34481806f121d 0x289e19f85f1144e 0xe1c19b804d0919 0x123617d81e503c2) (w 0x5044ca8b6d1d09 0x2c0c423414185f6 0x13fc1f985ad10de 0x36e48258a2710ce)) (q (w 0x17dc2fa86c50bc6 0x1407b4b03867e 0x1d8433e828b040e 0x1f0c3e586230f1e) (w 0x6ec00f8eb70b9a 0xefc5348fbf1462 0x215c47690550576 0x16b418f8b03114a))))) (w 0x17d418485ab0ba2 0x289c27f83f30bee 0xcfc2f186c51b72 0x5a096)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,69823915655410327760576577),(3,220453289377796),(11,97926681115946059326627910),(12,2951623180726640427013),(16,62871669684270893737582734),(25,2398324451753150586902),(27,8412530502476195242009),(40,609136323133350497794323972231),(43,508946894765039623),(44,1139537711398051865),(48,68725181653069),(55,712789),(75,33853944789827131569438764),(81,539804728798110070748749037703),(83,7637807818416556523665),(85,360328106927726617),(86,932333094467477639),(88,510088726914237362483756187792),(89,65893504545896808691417230),(91,9335088446317437706327),(94,33853944789827131569438781),(95,136903627808966),(96,88521356869648),(103,139102516093015),(106,75264487748623469882228902),(108,1270064574955216919),(110,140754468741339),(111,8523427206779434082451),(122,378315564046663684),(125,1787946096174227460),(132,495452589698260999),(137,8707894651364685815941),(139,252570296601189078507450646568),(140,139104865656919),(142,247720521641435143),(146,62129655259183),(160,571992983023868506346188226712),(176,7748474781955536371859),(177,609131486839204220631032995848),(178,9335016377178527531072),(187,139102583201876),(188,1753173),(189,864777999537676313),(190,62870636590030026458628232),(191,563017029805056045),(206,106113677393950),(218,74356280566225577106915463),(229,4612194980717128228937),(232,508966136890007593),(243,33852062992223840661471248),(257,6715078761425551040537),(267,9076838540037728886919),(274,8265100717857529208985),(276,14315123807345938309124),(281,1080973868241920017),(282,307043285955912527111264935983),(283,418877101442629640),(284,9335137974922853712048),(290,391835709717291015),(294,12684894273),(296,869283245211705368),(297,106113677860894),(308,633901768398830479986183807017),(310,1835095),(315,25389471587965043948535812),(316,62870636653088118829883534),(324,30239925592079),(328,7047444454062500708488),(329,4868293345967529398097962876371080),(336,16980385876),(340,815220259279306789),(342,35737282273297),(345,9335137994714801275044),(346,508966136889843753),(364,571986635831251618216702820497),(370,8892371093253319286929),(379,9335065917328211648672),(380,9445872508950931841197),(387,16980287575),(406,104465886920854),(410,1107989974220185750),(413,7121267470700773630105),(415,1044962122512392373),(417,3726571094802340061209),(419,252556090025577527100190015492),(420,1130533813967495359),(421,9298267022916855414939),(422,563017031214342189),(434,436884899660742664),(435,139103321989303),(443,139103322153046),(451,105015642783903),(453,58035154740059337426911374),(454,1107991073731813526),(458,563000534983155748),(461,34155881083305463906639880),(465,77379554481075716663017502),(466,53198639737299335484866695),(487,255045269985431156331758428169),(488,247607655115492799819785846790),(489,11953981098307493601284),(490,79171347292193),(492,8523364151435908800665),(494,8560226111637156855941),(499,110511187476613),(500,8707894651364148945029),(511,135254360367302),(512,1085494519158989007),(521,8560329705973458854023),(530,10201243701),(531,1157557610485874752),(532,1819489987679658030),(539,130306759336135),(544,77682081106405299420725401),(550,14905478179344817471538),(552,224306412503116),(559,51132458672198),(564,2751774725),(567,486445391383535689),(571,116561655931021),(574,4787225613019065034864830428250252),(578,62129655373872),(580,62129655373895),(582,609135717674208432355775127711),(585,34156249905595844747378692),(593,33853944789827131770781740),(597,508967237811183693),(602,8412363878087015538769),(603,9298194932881452474438),(604,8560226109437932355718),(605,831929559901807477600748306448),(616,123709689569425),(625,594281344819589377503037358216),(632,14351972260597132320786),(636,9335160511064878801074),(638,9076816018189959184531),(644,463918595274366998),(651,216195324652363781),(654,14430027926),(657,118211393167510),(662,441403896880578610),(664,79169199546393),(679,2662693),(680,47833520988210),(687,17531453724441157293981700),(688,77380587570810235804811452),(689,138553499295956),(692,33853944789819433645621292),(704,135252212621462),(724,213861857525859),(728,4501496501875354517541),(734,486444289657118765),(736,9445872513349582291125),(737,1049455825260183717),(738,37782363308648837968609284),(756,1071984270166769830),(758,125358621393043),(767,7895918079571503816727),(776,1139547611097391305),(791,623962887852995544361357443144),(795,563017030409134125),(796,37480722248671019093557292),(803,76473007717344430653874309),(811,13429734148748914237484),(812,508963389318815791),(823,131957436039359),(828,119860794851527),(833,1121514514782666884),(834,1139534415212847257),(835,7382818854),(836,77380144848943670346965168),(847,1121528813467394217),(868,454903699236659205),(883,8560320698772861894829),(884,968374536339767428),(886,1080962876816883797),(891,68726725247036),(892,76472860093842898354847876),(893,88520954478622),(898,77380587570808036982833302),(903,139104395993301),(920,213856219611140),(921,14351814601070975533060),(922,216055242866692),(923,222855504085979434330626260996),(924,218254266122244),(925,213858904293420),(926,222652312633348),(927,3318039),(928,224851335888900),(929,959366236768223379),(930,53330676514841),(931,88521357598736),(932,88520953937936),(933,8388993063),(934,210467337800197694562903515161),(935,10219933115482406223945),(936,77380144848953015792959657),(938,119988027666791615414214681),(939,119687825511375798970826793),(940,495452590638030895),(941,3252501),(942,864796143963750574),(943,53199193144132843315757192),(946,3252503),(947,136904701305001),(948,1153060608666992819),(949,3350807),(950,3800421132487614603289),(951,3219739),(953,7121262956101197283358),(954,563003834994483255),(955,3350811),(957,74357498236005664011919492),(958,1085497268072390852),(959,3318049),(960,3350817),(962,3219749),(963,3252517),(964,609138438975003871658447847592),(966,8188207151),(969,3252519),(971,3350823),(972,123705863905344),(973,216057927548972),(974,217707194990636),(975,1294423),(976,222105241501740),(977,224854020571180),(981,9335137992517052784785),(983,77380144857960215047700649),(984,213861052039244),(985,490925348289396781),(986,216060075294796),(987,37480869804610860333277257),(991,77380144799395826363531423),(992,1040435979809554582),(994,56631425687559),(995,3252549),(996,3318085),(998,3187015),(1000,3252551),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,130300517253180),(1006,1801487135586017298),(1007,15052948535398095282194),(1008,218259904036963),(1011,123705863905296),(1012,3318097),(1013,9445818460806795624557),(1014,224307217989731),(1015,216060880781411),(1016,222108194734179),(1017,167681563672652),(1019,563017031214809165),(1020,3318109),(1021,508963388110798895),(1022,3542180233402932363294),(1024,454900949786730537),(1026,3285359),(1027,959377234770149510),(1028,968358042658816132),(1029,138542827675701),(1030,8892362091552025682056),(1032,1026920232789541001),(1037,8892362091551219982469),(1038,1040432131384615062),(1041,70126147164364877029589126),(1042,9335165016312028504233),(1043,1031444175731146949),(1047,16980386006),(1048,8560302678328783478967),(1061,62129319895113),(1062,16979533911),(1088,86871082541081),(1089,609138438938101360918879723692),(1099,136350046027863),(1101,508963388110741521),(1102,1044949476249731207),(1109,1463717709329129476),(1113,184664628830322705),(1114,1071983719337214118),(1115,135255165690054),(1116,118208238657668),(1117,1139534414608957633),(1118,463918595274367017),(1119,1139534415078629529),(1120,6715326495144419672197),(1121,62126769430560),(1167,508966138433347621),(1174,563012081533165641),(1175,905307647540011142),(1176,110511187443849),(1177,463909248217432086),(1178,30239925592105),(1179,68727060570172),(1180,8188207207),(1181,17593863946245),(1182,436889297707253777),(1183,8254840854),(1184,3800421132488487018521),(1185,562985690569449504),(1186,3691421718),(1187,47832447229983),(1188,8389361724),(1189,87421443301508),(1190,117112082866309),(1191,1157562001754161216),(1192,9335174030110769184968),(1193,9297884160865784561694),(1194,106115691282591),(1195,869282149525799048),(1196,60480052568134),(1197,110512261300377),(1198,9445602263832808644761),(1199,68727060570165),(1200,30829748429675369062522886),(1201,5645379301272462032926),(1202,140754200109225),(1203,454910297179234340),(1204,8707894651363880632489),(1205,74357498236005668642955430),(1206,7932969247040450322582),(1207,1040449725517078678),(1208,62129320009798),(1209,1024110),(1210,118210990170247),(1211,2875675),(1212,139104932995273),(1213,106115020210345),(1214,16577429685),(1215,212942311368808125136680042500),(1216,5030607094577097779253734966329480),(1217,120960574922953),(1218,110621214004751793209745468),(1219,2398315446753523138568),(1220,901171),(1221,9445872508951536042172),(1222,62129319837744),(1223,3320765255823988736044),(1224,17181909207),(1225,17181909175),(1226,12617949331),(1227,136905708085417),(1228,9445818439365111021737),(1229,968384434159108228),(1230,9445872513898734166197),(1231,14765711573),(1232,328798509677707281),(1233,67074571862063),(1234,12617965749),(1235,1044947826982305928),(1236,105015844151461),(1237,9445872508950931939516),(1238,109412614987874),(1239,100617327526020),(1240,855784546259771542),(1241,62129655570512),(1242,4612194981816908390473),(1243,9297843613625530097688),(1244,4612077873380773568558),(1245,7822144650911939199040),(1246,14610384306913283522592),(1247,8892375584755768656008),(1248,56631627382820),(1249,2292159899516661791140634542882820),(1250,77380587593335931865440464),(1251,116010759012502),(1252,1139516821416157343),(1253,1153060607928959181),(1254,131407076188334),(1255,72846562326919316090921136),(1256,119861063336142),(1257,76471679389624492671361171),(1258,118207768879236),(1259,689133764974657566),(1260,968374537145335958),(1261,74357830281905344559308966),(1262,100615582834820),(1263,62127776063527),(1264,1040445326731427912),(1265,905311496300576913),(1266,62126769381408),(1267,8389492796),(1268,15905824828),(1269,121508719468666),(1270,68725651284021),(1271,3691421734),(1272,8560320698775009566884),(1273,117112150016204),(1274,201766424133708),(1275,33854018585810625662386222),(1276,108307264643142),(1277,53330676416543),(1278,900803498021822473),(1279,562979093835259945),(1280,76171182117838041390874820),(1281,139100905971886),(1282,623994323909329235074650570885),(1283,32989040255012),(1284,77380144848943670346776751),(1285,12282405028),(1286,9335097462319832735945),(1287,9335097462319832735908),(1288,56628540219439),(1289,463926291520200745),(1290,16846086294),(1291,486444291267928132),(1292,490934695480574020),(1293,74355690229869617816477704),(1294,37782953708079925550268453),(1295,1139543212245393585),(1296,454892702644117542),(1297,9076667379610174193814),(1298,8389492828),(1299,8523427202930069397685),(1300,486444289657053225),(1301,68727060865116),(1302,8855464076159572877366),(1303,508960090381426720),(1304,360328107062009881),(1305,4169401049959085973529),(1306,563017031214440493),(1307,1031441426817859781),(1308,508942494772543496),(1309,131957436063918),(1310,454914145604223049),(1311,130300517498972),(1312,563003285440045109),(1313,2140029502323630850052),(1314,1153027620096827559),(1315,6678284360167790911561),(1316,633901471333153050184327233708),(1317,454910296508121096),(1318,1044961021927006341),(1319,14161510581),(1320,307043285955912527111399260236),(1321,954878033323925636),(1322,9076816018191838306482),(1323,25692072018289169619107846),(1324,328801260268757017),(1325,201764276387884),(1326,277332120254906584634660798468),(1327,563017029805252677),(1328,68725651152941),(1329,9076653868811292082326),(1330,3800484196624749502471),(1331,103366375415972),(1332,328789163828887577),(1333,118209782169747),(1334,508960089106333704),(1335,1031427681043259565),(1336,508960089106333764),(1337,68726725247027),(1338,8523296573793340145704),(1339,4612194980716322824252),(1340,217709342736460),(1341,106115557138606),(1342,125352715100269),(1343,563000536661000252),(1344,954875284611965093),(1345,12148162733),(1346,16712007911),(1347,136904701436071),(1348,1139547611097530583),(1349,105559626096665),(1350,12080291865),(1351,900799097895395409),(1352,4575080794195117875246),(1353,4169401049959085973511),(1354,30239120154649),(1355,436895898602676297),(1356,1753185),(1357,328793011515498503),(1358,30240126844950),(1359,116558836539476),(1360,14295908445),(1361,139103053717710),(1362,120960574341252),(1363,8560320698775009263749),(1364,47833453846550),(1365,108312969494662),(1366,328785314934104086),(1367,563017031214735452),(1368,14430027955),(1369,135254360342551),(1370,4612140932571314167849),(1371,125908847075461),(1372,3726571094801937383449),(1373,9224480046622218576019),(1374,131945757810729),(1375,4868332964281059952614886513688712),(1376,1294433),(1377,905310946544763025),(1378,15053002578593220976646),(1379,1108003719927292057),(1380,563017030140862524),(1381,33854018585804027250196524),(1382,116556621946973),(1383,135254360367254),(1384,436884902009708561),(1385,1135012672032907442),(1386,138551351550127),(1387,8117526714682196795433),(1388,14430150852),(1389,3542193746401441775692),(1390,495452589698629654),(1391,9445602264933125587089),(1392,1153060604975915181),(1393,30829748465705265861550086),(1394,1121528813937500375),(1395,136905372786913),(1396,139104932864084),(1397,963857191877664901),(1398,1076465326785740958),(1399,136904298913985),(1400,135254628819142),(1401,118210789040275),(1402,118209782145156),(1403,563009333827960868),(1404,68726255394893),(1405,900799093062967305),(1406,117661972742198),(1407,117660629770304),(1408,901179),(1410,12147204133),(1411,1139528366354800704),(1412,4095641104608263618604),(1413,136905372795105),(1414,8560329707621518287023),(1415,16711999689),(1416,8486452634044358377606),(1417,495452588557656105),(1418,62129320009766),(1419,815249399827603589),(1420,62129319985222),(1421,62129320009773),(1422,7584145478),(1423,614090803484090946724127121425),(1424,9445818439364976574623),(1425,1153054010859184288),(1426,70126184003803232857030790),(1427,9076870067985173766183),(1428,563012082606833700),(1429,138549069316183),(1430,4612194980716859793444),(1431,14295793757),(1432,16711999717),(1433,136905372786881),(1434,508946894630821896),(1435,508946894631018513),(1436,136905372737719),(1437,1153027619626934417),(1438,1153027620096696465),(1439,1819489987478298665),(1440,441397847553171511),(1441,9445818439364976763040),(1442,1040435979809603759),(1443,109408319979558),(1444,12148162621),(1445,7674732831760427630725),(1446,103366240837765),(1447,1121523316177797284),(1448,9445872513900143747260),(1449,1080990368634101844),(1450,463918595878494230),(1451,9076843046387410083975),(1452,77380144655278989490184371),(1453,42540285934636425535326247629790445728),(1454,124807187701924),(1455,15235195044),(1456,77380144857962415681773744),(1457,8892371100950437871782),(1458,5030631862141673035567899817091089),(1459,563012080190791721),(1460,1040432131183132807),(1461,8449514115399096279176),(1463,8892344059559316725920),(1464,125906229543045),(1465,1108016912255041711),(1466,1107986125795221654),(1467,136905372475575),(1468,508963387641036817),(1469,123159530176599),(1470,8560329696077853819015),(1471,963870386419851397),(1472,508942496047636512),(1473,1080943079768596521),(1474,1157548814124654728),(1475,136905372737705),(1476,1139537711398584407),(1477,56631627399206),(1478,1139533859148005463),(1479,2292184663154737395378114083225632),(1480,1139540462862303355),(1481,8117526769665899380904),(1482,959377233696587923),(1483,136904298733751),(1484,8301899624913335484446),(1485,8855391997672062066729),(1486,8892371098750474584199),(1487,563017029805154349),(1488,9445746381770133438623),(1489,8855337958878606925848),(1490,139103322153170),(1491,139101174472878),(1492,68916667739741308687400985),(1493,138551150149807),(1494,212949263467218826628199448582),(1495,117112082342021),(1496,1139511323186806948),(1497,463926289976598566),(1498,1139543212379906212),(1499,9298185943824139460677),(1500,7896021713497137275014),(1501,125355601207437),(1502,140754200363223),(1503,16712007895),(1504,136905372737737),(1505,1958013),(1506,8892344063958369771656),(1507,4021822604766240997454),(1508,463924642991120452),(1509,14647106647829904506884),(1511,25995041315934176456933382),(1512,100617462030469),(1513,1153054010859290831),(1514,454896551270432809),(1515,4612194984565687418948),(1516,218258762801158),(1517,4612194980714644938793),(1518,67077793480751),(1519,1153051811836035277),(1520,138004213055654),(1521,12012937238),(1522,4169401060404647960601),(1523,127008023158982),(1524,3136320334185749331972),(1525,508960089106317320),(1526,1035942826683719814),(1527,139100905013300),(1528,131945757745184),(1529,14832607357),(1530,436889300592959505),(1531,19344953156848290564997136),(1532,77380587620358628872519861),(1533,31131979875570177766735876),(1534,1153060607593250997),(1535,74355948493304303291072553),(1536,463924642386993193),(1537,12617998517),(1538,106115355779217),(1539,98531513046213137300832328),(1540,1787959290313760772),(1541,1153045213625196703),(1542,508963389520142377),(1543,9445602263833748308143),(1544,1837530776884428881),(1545,6936791013410990202905),(1546,378330957209452548),(1547,1153045213692403872),(1548,15905824860),(1549,69822587372734632657338513),(1550,563012082607071317),(1551,495452590638030889),(1552,12684107808),(1553,68726725025851),(1554,4575067281746565644332),(1555,5302198340),(1556,26575904844),(1557,9076766473646994022535),(1558,122407281429725955374882841),(1559,7932969247040450379935),(1560,25993897505195122300600324),(1561,968389382095954055),(1562,30239925477401),(1563,27808430148951558582378502),(1564,15089819488501457166344),(1565,118211795820677),(1566,15089819488502061203481),(1567,968361341193601156),(1568,2361457992901419450412),(1569,127008022716548),(1570,5838921747),(1571,3691192339),(1572,53332421550148),(1573,9187446928742395822239),(1574,968380035039142047),(1575,53331616145476),(1576,27203967239142594794635270),(1577,224855832338438),(1578,118210788843673),(1579,6107603012),(1580,13221855373),(1581,56629546901545),(1582,4575211414528975290444),(1583,558497486722416716),(1584,8187682863),(1585,8254840870),(1586,118210855485512),(1587,68725651243067),(1588,463926291318824992),(1589,15089684372816524361732),(1590,9076843046387409870887),(1591,3726625152843020312601),(1592,391843407506776071),(1593,222656809082886),(1594,2231320101671632306830276930420780),(1595,56631426146377),(1596,14430150749),(1597,508942494772486169),(1598,14647097623035846582297),(1599,2515268884362967553689804870402126),(1600,68727060865084),(1601,77380587593334830742864048),(1602,563012082741321796),(1603,30239925461017),(1604,127008023060630),(1605,1139540462862303419),(1606,4612194980717128228900),(1607,53330676416537),(1608,118211795673247),(1609,7583948848),(1610,4612172462718185971765),(1611,9298127404178158354486),(1612,9445818463005818880122),(1613,378330957544996868),(1614,33853465129440271045066768),(1615,135254360342599),(1616,37480832969667857997201452),(1617,136905708282049),(1618,3691388975),(1619,1071983720276877513),(1620,1013423726283399303),(1621,67625804152854),(1622,33852284393686771224117264),(1623,59380406231045),(1624,68726255427661),(1625,139104933036128),(1626,127008023134409),(1627,68725651284027),(1628,981902929958609095),(1629,4990044760015396988735327860834459),(1630,3959873574),(1631,3099395317541934088198),(1632,2662705),(1633,59380540940324),(1634,55531578957860),(1635,720663361822441604),(1636,6913015887),(1637,3579010654109580845060),(1638,106115557138556),(1639,74357276793990548076806291),(1640,18610672678221916912980718385530798089),(1641,626464460962995461239009255583),(1642,59380540940356),(1643,1139510223473852580),(1644,58035007166108944424239156),(1645,120960709206212),(1646,68723839295520),(1647,1769964133593341970),(1648,76171182117838041390915780),(1649,3579073716051450904620),(1650,1040449725718405270),(1651,3800358072196287201305),(1652,1085491220019945617),(1653,14429167700),(1654,968378385771700374),(1655,74356870862035935812698271),(1656,216057591832582),(1657,8597142120531425198261),(1658,135254360088726),(1659,12684599388),(1660,55531042119757),(1661,14429634631),(1662,14428987415),(1663,116004651442244),(1664,45633423810585),(1665,127008023158985),(1666,8560329699926614810760),(1667,3726656680789191196708),(1668,132505782591689),(1669,1026937827123331204),(1670,1837521980522930254),(1671,138553499295951),(1672,9445872508951535780027),(1673,563003284902903825),(1674,132504104681649),(1675,14942268071505056833607),(1676,27179884620),(1677,436895898267099168),(1678,126447528517671),(1679,7822068058931142991945),(1680,1108003719927685321),(1681,1108003719927218247),(1682,563003285104599072),(1683,6936790978778857381961),(1684,8560329699925943435414),(1685,70126110207819738898301060),(1686,968391031363092614),(1687,609136625549358428175966994566),(1688,1044949476249747589),(1689,463901000940642329),(1690,70126110207823587592184006),(1691,100066162122806),(1692,1026920232789540996),(1693,463901001410486308),(1694,56628540227631),(1695,463924641380319239),(1696,8389533799),(1697,138555311235258),(1698,2089231806845254059076751080964100),(1699,563003284903239712),(1700,127008022642820),(1701,126454441230433),(1702,125354929586273),(1703,56631426162767),(1704,7674638256168252850309),(1705,9445746389468392726687),(1706,16711999657),(1707,563017030878896181),(1708,77380144799406823359217824),(1709,87971601784964),(1710,136905372795073),(1711,136905372541121),(1712,120960574595205),(1713,139104933036257),(1714,563012083211083824),(1715,62871559102898836952203396),(1716,110511657263237),(1717,1139534413736353952),(1718,9335178533710866424028),(1719,139104932864183),(1720,139103322153156),(1721,9445872513900143747292),(1722,1139543209829392544),(1723,118209782218905),(1724,1107986125593714823),(1725,130298906689604),(1726,118211594346649),(1727,87971199066245),(1728,139104933036225),(1729,139104933036273),(1730,508966138030718993),(1731,136905708314825),(1732,508960090381033489),(1733,135254359851155),(1734,136903627292819),(1735,720663361822457991),(1736,87421443252359),(1737,508963389319012425),(1738,716156463525970052),(1739,35736879620113),(1740,10738671751),(1741,9482513769128321556613),(1742,16577372324),(1743,12483657775),(1744,10773389486384832880644),(1745,8892375604550803300525),(1746,1085497268072390820),(1747,1153058410315260133),(1748,1121526065091354820),(1749,100615985488004),(1750,1108003720128938134),(1751,1031444175261343941),(1752,74357424264358147099312296),(1753,140754200355045),(1754,139104932782273),(1755,37480832969667857997201445),(1756,74357387411402396527804569),(1757,1031445275242807497),(1758,508946894630887441),(1759,69520245214845237038596230),(1760,70126147105811484737077380),(1761,77380144848956865694474416),(1762,7010586994713040175239),(1763,110511657312409),(1764,968391031162069127),(1765,1121531563320582337),(1766,1153054010859135136),(1767,37783101318059662709833774),(1768,9224493560170953719986),(1769,4612194980714980483113),(1770,9445746381770133381279),(1771,108314513285254),(1772,8117526774614171492486),(1773,563003285440143392),(1774,1153054010859290825),(1775,9445818456959310045329),(1776,9335137992517052792977),(1777,125906699231284),(1778,1153045213960790176),(1779,8781695141208057897161),(1780,35737349382161),(1781,8043649699386536173714),(1782,1040449725516660871),(1783,70126147096801536703266948),(1784,106113543643286),(1785,110512261243030),(1786,125908377288905),(1787,626470506219336877185846263984),(1788,1153045213557817489),(1789,123708011389078),(1790,136903627808918),(1791,30240126787609),(1792,25389656068923175989297158),(1793,14295908557),(1794,35736879628305),(1795,136904768757953),(1796,125909182619853),(1797,135254360342663),(1798,118211392774279),(1799,118211392823431),(1800,136903627808903),(1801,9076838533990616129671),(1802,9335137996365948010660),(1803,9445872513349582594261),(1804,84023517550922874994491410),(1805,1139528917520589001),(1806,9076766473647597731975),(1807,7121289985950399848601),(1808,131406069620886),(1809,16846086279),(1810,328784215422476295),(1811,609136625549358428175966994583),(1812,35738154688537),(1813,125908847075529),(1814,968373436022988947),(1815,125908377215123),(1816,127008023134415),(1817,127008023158991),(1818,77380587539285588571758798),(1819,7674750867053080682629),(1820,1153045213625196697),(1821,47832447229977),(1822,123709756711122),(1823,1135039063399170237),(1824,135254628819079),(1825,8187666471),(1826,508967236401635369),(1827,1040449724912705683),(1828,8412620620654405951638),(1829,8892362086054467592393),(1830,123709756727509),(1831,118210788794503),(1832,9187514494833447780552),(1833,14429773959),(1834,279805279438555332391464910852),(1835,1031445275377049801),(1836,135254628819094),(1837,1139543212245557449),(1838,8892375602350102446216),(1839,905311496300576903),(1840,905324141154082951),(1841,378315564382208004),(1842,9445818456958840709280),(1843,7932955736241568268438),(1844,59927746158624),(1845,1139534415615705294),(1846,108312164221061),(1847,16712007863),(1848,118211795673241),(1849,139104932995303),(1850,136904567234743),(1851,139103322218702),(1852,8560329707622524969126),(1853,125906363785385),(1854,7859249834636969386117),(1855,71637415128354257066598598),(1856,131957436039345),(1857,454917442998018099),(1858,1040435979809603750),(1859,1044962114592628775),(1860,72241878047169870420320452),(1861,192965498683396),(1862,88255274414892394825711620),(1863,10133889077),(1864,563000534513369133),(1865,711647912471830561),(1866,224855832567814),(1867,563003285440069692),(1868,123709689569481),(1869,309521884936805635531355602950),(1870,14295793811),(1871,14462751817976295047214),(1872,14832083004),(1873,309503447969474758198539116569),(1874,139103322169557),(1875,14161453220),(1876,9076694401208206639236),(1877,1035927981732978822),(1878,125908511531209),(1879,37780961243518592415375382),(1880,490936345016475718),(1881,27204004159657838140555282),(1882,9445746381771072995481),(1883,11953940565911451246596),(1884,7859218305040390627481),(1885,1121528813467697359),(1886,40878608940755437874414784485063458950),(1887,30240126918697),(1888,761196308224721031),(1889,37782363340203724858834988),(1890,8892371098751414640836),(1891,8560081978854747472005),(1892,14765695123),(1893,136905708314793),(1894,563012082606809141),(1895,92919471218821),(1896,9335137996365679403184),(1897,1153054010858741905),(1898,56628540252201),(1899,158883322904620),(1900,463893304023654407),(1901,8855504620655411175605),(1902,1139547611433148585),(1903,77380144830927622167199917),(1904,995412079304810661),(1905,47833453633555),(1906,463918595274121235),(1907,33539064520742),(1908,761192459464155268),(1909,495452590436966473),(1910,9076766473646993776787),(1911,14631419981),(1912,1153054010859233440),(1913,2535548814156867580247910194921476),(1914,77378373619193386508279909),(1915,563017029335531597),(1916,234200375970807812),(1917,64684910803700450654027812),(1918,118208238657683),(1919,123708011389064),(1920,9187564039926906609817),(1921,14429528199),(1922,959376683940782227),(1923,860291444891828382),(1924,127008291610825),(1925,7382425622),(1926,508967235126427693),(1927,391854952915779628),(1928,309519165702410366387248021545),(1929,124809335447748),(1930,391848903789715464),(1931,136904567087273),(1932,139104932995287),(1933,140754200436905),(1934,9482747966750479745108),(1935,272377942098637472074218176584),(1936,473693826416114255563454326223652755292206),(1937,29017540472036821920129047),(1938,62128917061649),(1939,360328106927661061),(1940,247606143699950350403966746630),(1941,17531416839961858464342022),(1942,508967237542551600),(1943,508963386433019926),(1944,14429905043),(1945,2535531483601038758156160695681028),(1946,1153060608667254963),(1947,16624611785777595736539140),(1948,14227513369),(1949,968361891083763847),(1950,3542193746401240399948),(1951,8707908163811694452869),(1952,7584186447),(1953,100615582384215),(1954,105565801316527),(1955,139104932913377),(1956,234200376306352132),(1957,17181909223),(1958,13503521126143398363185),(1959,15905980557),(1960,591805161882311353947127013526),(1961,508929300431577105),(1962,508967238280945737),(1963,120960574890117),(1964,1022421581635739802),(1965,4990062091780815668180820811907206),(1966,963883583378350217),(1967,454892702644117512),(1968,117110606307462),(1969,959370086870941849),(1970,9076870068535266394247),(1971,139104932602039),(1972,9076766458802244731033),(1973,499956190131183666),(1974,508963389251854384),(1975,436889300593090577),(1976,1085494519158907076),(1977,4501469466532084285471),(1978,436899746758729745),(1979,139625333820366856),(1980,136904567349449),(1981,968356390639558694),(1982,4169401049959085973521),(1983,463901001410486280),(1984,109408991109221),(1985,9113718510239037694120),(1986,1013420430030217349),(1987,968389381894627487),(1988,1044962112981884953),(1989,1787969185918369801),(1990,103912238358629),(1991,1153045214430601417),(1992,549493036447842323),(1993,968374535937269896),(1994,35737349382169),(1995,119989577323913041765015622),(1996,11878801468),(1997,47833453879321),(1998,118209782268054),(1999,139101174472756),(2000,62126769299473),(2001,56630687752233),(2002,8855513641600037798089),(2003,55531914371117),(2004,968361891486441608),(2005,1842007985816510510),(2006,3800484172986658979881),(2007,436890946504802308),(2008,179771359150084),(2009,139104932602037),(2010,3800484189480675614761),(2011,574474001627504458328219648134),(2012,161082346160172),(2013,68726725238869),(2014,135802303979684),(2015,328789163828871193),(2016,807167736395659413863899660294),(2017,98531217821736868141146180),(2018,486445391383273513),(2019,4612194981816908029993),(2020,387355753012904012),(2021,508963389520404553),(2022,69521167678153010617573526),(2023,743134073912107033),(2024,118208238706841),(2025,123709487833241),(2026,1035941177416278159),(2027,255033179546553315131432206361),(2028,17531453733450004876681220),(2029,6678284360168126455881),(2030,88255311515560969450618884),(2031,27203708975707365537005572),(2032,68723436593188),(2033,277317913642401565425711497232),(2034,378340305340129286),(2035,30226244885681618611650564),(2036,118209782268051),(2037,68725584339012),(2038,563005484866117705),(2039,454899299512557576),(2040,454917444138770437),(2041,72846562344935913623519401),(2042,123707340349593),(2043,436891499951816712),(2044,3726683708984293662752),(2045,68727060930641),(2046,563017030879060045),(2047,360328106927792153),(2048,14646962515047495122948),(2049,35738221912096),(2050,62126769537065),(2051,8389492827),(2052,68726724976693),(2053,309517654139239919536151314476),(2054,1080956279209861169),(2055,62126769537069),(2056,68727060570157),(2057,62129789599789),(2058,436884901674033174),(2059,139101174423604),(2060,7584145467),(2061,5192905994554511962466671706652840),(2062,127008023158934),(2063,1031445275377049733),(2064,968380033428299912),(2065,67627347927078),(2066,4575080794195117850668),(2067,1787976884513071108),(2068,56630687752199),(2069,2398346975800010883113),(2070,508950742452011053),(2071,53330676359185),(2072,64987548150027427373047942),(2073,1153058410315161801),(2074,4612194960922965811241),(2075,62126769250321),(2076,319784162456428548),(2077,9445818460256972906672),(2078,9445602263833748168857),(2079,8560320698774204096645),(2080,37936372719621),(2081,47834259382294),(2082,67077122088999),(2083,123616465476733266517180420),(2084,8560329705974398378119),(2085,1040457420286369904),(2086,9335137999114390503520),(2087,74357793388417197140197542),(2088,9335137994716411928752),(2089,88859811120683203371794438),(2092,68725584339004),(2093,633898146602645627224366383278),(2095,8892371098750475092164),(2096,1819484489450373164),(2098,1085498917339480236),(2100,4501505510174121058354),(2101,77380144848956864553672879),(2102,100062470774825),(2103,995351048691007561),(2104,1044962120431427623),(2106,1153045214430617801),(2108,106115691372716),(2109,9076667379610442629270),(2110,3221561349),(2111,824246703410585736),(2112,1013398437112299536),(2113,1139537711398125655),(2115,19647295310230786880356356),(2117,490917101146767368),(2118,1040432130780553366),(2120,136904567234614),(2122,123314603001751481291939888),(2123,1040432131183157383),(2124,9335083949869669654692),(2125,59847953106111429574983815),(2126,132506252427473),(2127,3763586205431351590988),(2129,1819516376227160096),(2130,105563720179776),(2131,1783494178157273166),(2133,328789163828887559),(2134,139104932864215),(2135,125906363785349),(2136,139104932864213),(2137,140752589652001),(2138,1157564208629153856),(2139,37480722248671019093499948),(2142,1080920542196195369),(2143,69520650935115272243953680),(2145,77380144830928721678827695),(2146,584377824689800799288105926788),(2147,83569393803297),(2148,292756517445353489),(2149,1080943079768530976),(2150,16980074677),(2151,720660063086321797),(2153,1783455692431409196),(2154,139104932864054),(2155,123705729687684),(2156,62129789788198),(2157,105015575683230),(2159,1736791),(2161,77380587588826833874542796),(2163,1013430876330262673),(2166,62127776047141),(2167,71637415128336662732808358),(2168,8560302672830822645896),(2169,103908211154969),(2170,123158187925568),(2176,9445746396615687020604),(2179,12885393440),(2181,100066162040886),(2182,1040437629076996246),(2184,454896551404675113),(2186,463901001544704022),(2187,463901001746030614),(2188,3800421122591875735577),(2189,77380587593335930254500013),(2190,711652309847171095),(2191,1153058410315260105),(2192,9445872508951536099516),(2195,887268506998317097),(2197,3800484190580187258921),(2198,1139543209829441713),(2199,851278742642139177),(2200,35737282355232),(2201,86867928686625),(2202,62871669742819887916654734),(2203,1085469776657350801),(2205,8855301950424768430248),(2207,141304224686144),(2208,4169419077551936315397),(2209,279801652587471652243129090089),(2211,8449568166842304110745),(2215,224853684854790),(2217,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5c000801f20a5 0x1ed43d887910f86 0x221c24685cc8ec3 0x1d84803857b0c46) (w 0xefc51884a90942 0x2374474806d14b2 0x239c44f816511b2 0x504825800510a2)) (q (w 0x16ac2e885ad063e 0xfcc2fb85f30bea 0x1b1419f85e31b72 0x1162002ca2709fe) (w 0x407c089853508f2 0x1734246816a8283 0x32ec29c83e50692 0x4d43a18ccf1cce))) (q (q (w 0x13cc35d8141001e 0x289c002841b082a 0xbec2d586c50bc6 0x4d42924005867e) (w 0x50636284f3000a 0xc6c37f84791c7d 0x59680f81e50226 0x3a1a4c6c51855)) (q (w 0x1aec1a481650282 0xbec2d586c509e6 0x506002833f0be2 0x5960f083750635) (w 0x29ec1a4cb731105 0x1b144d28a8306d2 0x96a246c00505f6 0x265454183450692)))) (q (q (q (w 0x1b1455d800505f6 0x28e448743498b56 0x29ec5374535914a 0x25cc4744539a0f2) (w 0x15ee32988e7160e 0x14d22f1c97310fd 0x1b411a8793040e 0x2294476890f0eae)) (q (w 0x1c4436f85e3019e 0x11fc43e89731602 0xa7c29c857b0cde 0x17dc2e885ad063e) (w 0x17bc329802f0be2 0x142d586c50432 0xcfc2fa85f30282 0x8d60c48864840f))) (q (q (w 0x86417d8207065d 0x25cc43142078d8a 0x81c4308857019e 0x194c0a0833f0be6) (w 0x16ac00282190bde 0x50617d90970d8a 0xd240a090af001d 0x81e09e8b688283)) (q (w 0x21cc27d834b14d5 0x16ac03782fb0d8a 0x42bc84b800e853f 0x4f477d434985f6) (w 0xc645b881bb001e 0x412c15d85f505f6 0xa7c1a4833f0bee 0xc6c1a883968693))))) (q (q (q (q (w 0xcda1a5c2bb05f6 0x7b402885ef0cde 0x8c4115800f00a6 0x16ac36281bb03ca) (w 0x1419f85f105f6 0xaec14f83490696 0x17dc4334051a096 0x21c4028833f053f)) (q (w 0x123443640518282 0x8545d8405180a2 0x17bc3358cd6842b 0x3c0f28647042a) (w 0x16ac36284f9027a 0x146028800505f6 0x85642a806f10ad 0x229219bc17910e1))) (q (q (w 0xcda19fc8a300de 0xcda028c14100a2 0x1460a08051026a 0xcda1a4c1e12131) (w 0x140a080510a3a 0x146405886c800b 0x50641e818d111d 0x285a1a5c4f50a19)) (q (w 0x14a44fb448d878e 0x1c4414386770916 0x1b646ab8467072e 0x26a227cc35b1292) (w 0x160c44545358602 0x178e0d98df88af7 0x18ec3be8ee11769 0x261423389f48bef)))) (q (q (q (w 0x14a436c89490de6 0x25cc24586d90dea 0x18ec30385c88cdf 0x1bfe0a483988d77) (w 0x296a268ce5909a1 0x28623a1cf4d194a 0x117c39e8a25078a 0xf163308b090f42)) (q (w 0xd741cb82630de5 0xbcc7b587748ec3 0x14242bc83c50a2a 0xf1681483f9188a) (w 0x117c51284611d61 0x2de2e880b68a13 0x385a28ac5591f1d 0x4ec4b6478f8e2a))) (q (q (w 0xdfe1bf89d28f87 0x33ba41ec4fb1dd9 0xe0429c48838d8e 0x23b60d1907e8a73) (w 0x3524b6c1271835 0x1c943df40d58b56 0x26161e38d068f7f 0x2c7a1e7c06d079d)) (q (w 0xb8412149a98442 0x1c940d88dcc93a7 0x285e1ed8f7093eb 0x1a442f3828f0f11) (w 0x289e1ae80329433 0x126a4f4c35113d1 0x427c3524a39898a 0x279c1338a0694b7)))))) (q (q (q (q (q (w 0x1b647904a6b86be 0x36ba3fac7b10fea 0x29be76284011e12 0x1b3a4cbc6bf132d) (w 0x2c1e3098b038e42 0x2c7e36d85290de9 0x2db661c805b18a5 0x2ec61ce82b70065)) (q (w 0x236a5e6d079065d 0x51c1284c1b95fe 0xce619c832484a3 0x1b0c2d585f512d5) (w 0x76c5298a1892d7 0x16ac36185e503ca 0x28662f8877d1b4a 0x1682529c60515c9))) (q (q (w 0x3c445154ae5982e 0x1bc0678900982f 0x146c265841e9857 0x1a9c22985991c46) (w 0x2dc43f4cbb8d62 0x33c45140b790e2 0x3adc2184ccf9162 0x19e42d04cd78866)) (q (w 0x11cc69a4cef95ca 0x13948374d078886 0x13d42a98dba9b5f 0x36ee0428ec69b73) (w 0x29126e6c1dd0495 0x1ae458b4a459756 0x3a646984df9975e 0x38f2758cf091c2f)))) (q (q (q (w 0x8c7534e3d89ea 0x4b472f4eb7975e 0x276617d89d89cbf 0x3a762c4710135) (w 0x1cb44c84ec78046 0x3b8607590868e5b 0x1b8c5f089e108b1 0x164c29e845f0e12)) (q (w 0x3d343398c110e5e 0x1f4c410845b080e 0x1e443ca87970f6a 0x2c042ba81ed040a) (w 0x162443f8c251dce 0x15c41a883910d96 0x41c77082610ada 0x311c1ce8ca5202a))) (q (q (w 0x117e2e881950e8a 0x263c6e785490de1 0x25cc1aa85750e86 0x32942e8845f0db2) (w 0x6541ce82610ada 0x327222fc8790e8a 0x2b12384c5430a96 0x3044692474398a6)) (q (w 0x15ae2b7856b08a2 0x11ee140847b0ca1 0x15be3198fa713cd 0x3ff23cac1ad13c5) (w 0x61c63e47978c62 0xf0c57c84349043 0x278e554832493c3 0x44da554cb731b61))))) (q (q (q (q (w 0x31cc3d042dd85ba 0x2be676186f0958b 0x27c21eec08507b9 0x27c635a8def0046) (w 0x2dce88a86a11801 0x3eea5b6cb6d08a1 0x205640a84510c6a 0x8bc2c780bb0979)) (q (w 0x101c01d803d029e 0x29e43d887d10fc6 0x31bc7f68a590902 0x1f8e65883c700da) (w 0x30625f0c63f1fe5 0x2146e64c018a7a 0x37363d188149a4b 0x37be25383c11ffd))) (q (q (w 0x2a5a770c62d0569 0x15b46e74eed8d36 0x316c67e83289df7 0x22dc6f34cfd83ee) (w 0x40c0c48a26916f 0x10410f4a279c52 0x3dae0348f769e43 0x2fda7bbc1ed1169)) (q (w 0x19ee33d867f04c6 0x2ec25fbc10b0651 0x3f525d8c1030312 0x2b426e4f8f892e) (w 0x1c406580c308e2 0x3b1406540ad813e 0x30e12a82cd0522 0xb361b88717076d)))) (q (q (q (w 0x11c61b88c031a29 0x111a26ec7191389 0x10de3078969086e 0x297a4b4ca7b10d1) (w 0x318c38849c588c6 0xfe47cd4a5f83ee 0x3b16067887e9807 0x255453d81e10639)) (q (w 0x3f46a24fd5870a 0x3ff628980369fe7 0x305280ac7390ead 0x17c46d1501f88d2) (w 0xbcc19e4da38b56 0x103c45b504b8dc2 0x1c644e548b78d86 0x415e355838ca0ab))) (q (q (w 0x3a03fc07f001d 0x4b46f6505d9bda 0x5460a88df8a0c7 0x21ea6fcc2f51e6d) (w 0x363a79bc86f1abe 0x2fe203ccd9500f2 0x36041b887170b82 0xdc423883bc8b83)) (q (w 0x3afc0338cac86e3 0x3eb4773826b045a 0x7dc0e18fc52222 0x87e14b821e80cf) (w 0x319a5fccca50519 0x70c7574c6786ae 0x1bbc89385109b1f 0x103c6b34d958a7a))))))) (q (q (q (q (q (q (w 0x15644c14d679c8e 0x3bf472f800e9307 0x10342214e5f9ad2 0x3eb66eb8ad89d5f) (w 0x3e427e2c1231be5 0x36ec32842f185e2 0x18546e18d2507ba 0x1354392836705c2)) (q (w 0xcb45228a2287bb 0x288e83c86c719da 0x2eac1bd83411b61 0xdee5ac901a8683) (w 0xd02522c4790ca1 0x1a4c2fd8aa905f6 0x1c941b383ab1b86 0x103c6984aa989aa))) (q (q (w 0x19c434a4b598bf6 0x159a418c4d51062 0x114c22b907507fe 0x126a1ffc671139a) (w 0x10fc01645678812 0x159c22c8af10872 0x1a4c322847b04f6 0xe04057883107fe)) (q (w 0xdec0d983a720f2 0x302c36380091686 0x13545ac83670e4a 0xffc349443987ba) (w 0x41e41c083a104fe 0x1b1c26a872506ce 0xb3c1d58b5a8743 0x2aa412a83fe859f)))) (q (q (q (w 0x1b1c26a83670d26 0x37721ffc7250776 0xd9c392827f148a 0xe8416783fe939b) (w 0xd02167c6c70e4a 0xb3c13f89cd215e 0x2d64363836706f6 0xb3e39283dd09aa)) (q (w 0x345441886070871 0xb3c1be83810742 0xb3e26a8b590e4a 0xd063928515066e) (w 0xdee22c85531ead 0x36fa1bec40b20bd 0x9ec01643a1874e 0x2d8421f847b0ca2))) (q (q (w 0x2bac1d086950d26 0x12544fa85a10356 0xd9c00484d50e4a 0xf841bd837d07ba) (w 0xe86440814e86fb 0x211c0298865020a 0x11140418d5310e6 0xf841bd837d1cfa)) (q (w 0xd0419b84d50e4a 0x21a2167c87b059e 0x1c942d0434196de 0x22cc433437b89aa) (w 0x4160ce882b020a 0xfc196437d8c2a 0x6cc08243dd8082 0xcac07143ff8b12))))) (q (q (q (q (w 0x43bc0b583b50606 0x25ec12b827f001e 0x141c224865100f6 0x3a2424a8ddd07be) (w 0x1ebc3a890c32076 0x16241be83ff05c2 0x116426a872506ce 0xcdc1bd81b30356)) (q (w 0x16840d8884681c7 0x38e07184d50e4a 0x9ec338821113a5 0x1ebc3a8865104aa) (w 0x1c941b382e10c2a 0x1624082884684af 0x115c6dc82570b42 0x1c944fa855319d2))) (q (q (w 0x21cc19b80e309aa 0x1162071c2cf10f6 0x396465c41059cb2 0x95e363813515e6) (w 0x4f4720852308b1 0x95c007427b8d8e 0x38e16780e304f6 0x3b7c32285fb20b5)) (q (w 0xd9c511825505b6 0x2bd422984d50e4a 0x9ec28a833684f7 0x21ec39282cf01c6) (w 0x9ee2b7898e81c7 0x1a54349863d0c39 0x38e071886e859f 0x49c84682db0765)))) (q (q (q (w 0x313443942db8706 0x21a42bb857110ca 0x3b246b0800e8657 0x77e0ef831c86fb) (w 0xcae071832b10e9 0x24221ffcc2b1219 0x2134439440b971a 0x10fe2328cbe8873)) (q (w 0x2d3c2e483e50c9d 0x1b3a23dc5f30b56 0x3ac7ef45158e2e 0x44c421483988d9f) (w 0x13f627e84588ea3 0x28141f584791b51 0x11e62f985ab156e 0x3efa3d7c0e51e51))) (q (q (w 0x1c5406e48318576 0x22ce1ad886c9103 0x428a3b3c76710d5 0x38c422c497b9a32) (w 0x70c6ca8af6939b 0x281609c8dec93a7 0x1e8a522c76710cd 0x2cc443b4aa986ba)) (q (w 0x21ac5cb886c95d7 0x282c5698bfe95ef 0xaec1c882fb0dd6 0x219c43586bd15ee) (w 0x374c4364af78ece 0x2cc44338b9710ee 0x2bdc434876710d6 0x21fc85683368ecf)))))) (q (q (q (q (q (w 0x1d9c43f90b10ece 0x2bde6628f3c8ecf 0x2ad656b853d1569 0x2d123b3c76710f5) (w 0x2bd482e4ad78702 0x1b464f84329687 0x14825acc4af169f 0x2d6e19686b9150e)) (q (w 0x2d0c0078219138d 0x3e74543851c8433 0xaec4fd4a8790d6 0x2a1c09788469687) (w 0x1ac3a44a8790d6 0x312c1c18b5a96c3 0x22625adc13b0d7a 0x21dc2bb88890396))) (q (q (w 0x1af46c08b5b161e 0x21ac5ad8dfd153e 0x236a5adcb3110f6 0x1af4567806d0736) (w 0x2dbc56788ea96df 0x21a25b7cb0f0d7a 0x13cc5ac4bff806e 0x1af45b788ff11e2)) (q (w 0xdc5464b6f961e 0x144c43d8b6f151b 0x2d6c5228b31150e 0x2dbe2798b4e96b7) (w 0x12bc0e1883111b6 0x20c45b788fe9063 0x3ff4434886f095e 0x2c3c543887b0d7a)))) (q (q (q (w 0x144c5468a451662 0x20c65228b31150e 0xbec4d28ad714f5 0x3bc5b7890694f7) (w 0x2b8a5b7c8f9095e 0x2ae41188285007a 0x70c257806d0866 0xd5c1af85d110de)) (q (w 0x2c3c6da8b6f17b6 0x1af443d8a45150e 0x21ac4188a7b10d2 0x2cc45ad813b1a9a) (w 0xd4c5ea483190d6 0xc1c4394a4585de 0x20c64188a98860f 0x21d253dc06f11d5))) (q (q (w 0xd1a3b3c8310ece 0x1f5c3a843479c4a 0x199420a85e89063 0x1d9c2fc8e6e950f) (w 0x17e4542476790d6 0x2dbe57a896e96b7 0x1942030c061131d 0xbfc18d427f84fe)) (q (w 0x194671889d08637 0x18945eb49d18aa6 0x30ae6cd886897af 0x402a625c285022d) (w 0x2b9c43d4c4d869a 0x27bc01c8bce993f 0x44452b4bcf928a 0xbb45e789450622))))) (q (q (q (q (w 0x3e40f68d2894af 0x352265fc94513de 0x28ac43d4ce98246 0x21d43918f4a9a2b) (w 0x359432e8c169a4b 0x37e41944c178576 0x2cdc41a4d29864a 0xbb48154b3791ca)) (q (w 0x101e203842e9a63 0x3522217c35b1a61 0x327c43a4d539012 0x21c460b8876993f) (w 0x1b4c368844110ce 0x3d1c43f8c9f0d7a 0x211c43a8b311aaa 0x3b345b388a88883))) (q (q (w 0x327c598844110d2 0x355443a8f4710fe 0x21a2220cd2510da 0x33a46a94c9f9f5a) (w 0x34960d18fd099d3 0x222c4cf853d1455 0x349444a88890396 0x2cce2208b33161e)) (q (w 0x21dc59985770881 0x36d443f4b339662 0x36d4599887e9b03 0x21cc2b884409667) (w 0x211c4368b331b2b 0x366e20a80be9667 0x36a631289d317b5 0x331a5becb5716f9)))) (q (q (q (w 0x331e0d08d911afe 0x151c31282a91919 0x32362c4872c8553 0x1bac59983910882) (w 0x17e45df4dbb9b2a 0x365643f8d951b76 0x21ea5b0cb6102b9 0x2d826cacd951ce6)) (q (w 0xaec4fd839b00a6 0x36545998aeb0882 0xe6e4378d5510ce 0x211a220c9fb10c9) (w 0x431c4f2439b8736 0xe6a5b0c85f1667 0x42c2ff439b961e 0x3656806839c8bff))) (q (q (w 0x17a424d80a90435 0x229c52c88ee8937 0x142c6b08ea69b77 0x34e635c8d389b7f) (w 0xaf41184dc39a16 0x227c472883515f6 0x4322051c0a31b2a 0x2b5410d4afb8216)) (q (w 0x320448745ef8bde 0x35546e14d959216 0x2c3c4348b311b7e 0x37b62838cf29b7f) (w 0xd446f68a4f0a19 0x27426f6c6bd0da6 0x2469c49d189e6 0x34e66aa80091a16)))))))) (q (q (q (q (q (q (q (w 0xe5a59bcb3711b1 0x33ca59bcb371706 0x125c24d80a92276 0x2d2c6aa8767063e) (w 0x940148b37019a 0x17b4007850d077e 0x3d8456a913a8053 0x17b40078d551aa2)) (q (w 0x2a47ad40cd95ce 0xc7c35e80cd092e 0x33622c8d550ece 0xc7c35e85ef149d) (w 0x429224dc6b50ece 0x2b541c5817b0732 0x33424d84971ec2 0x50c5e180290d6a))) (q (q (w 0x34e422c89d11b2a 0xc7c2f688671bda 0x35541cd81470ece 0x16542ac855315ce) (w 0xa62ad887f0b2e 0x1e246e882591a85 0x1af40078ebd05fe 0x17cc2d58767063e)) (q (w 0x6ec0bd80a2819b 0xba423d809b0526 0x17cc2d58b570736 0x17fc19340a38d7a) (w 0x3d4405186e705d6 0x106406a8e2703da 0x38c406682171eca 0x11e45008507104e)))) (q (q (q (w 0x165c01485ab0be6 0x1d9c18f86bd0b2a 0x154c5738d550736 0x2392014c55b0ab2) (w 0x20fa051c8e11456 0x28c68a890b15f6 0x9cc04d40cd898e 0x28a062c0cb018a)) (q (w 0x1e7c43940a3a196 0x16840c280a30352 0xe6c3b38867019a 0x36cc43f8ae71aaa) (w 0x38cc014855b0a7a 0x328c2ac855308b2 0x2ea448440298d7a 0x33601488748147))) (q (q (w 0x33406ac03710cd 0x35541cd8b3104da 0x21a45878dbf0052 0x22c40e588ac8053) (w 0xdc45088a31152 0xf1c5eb40cd8a26 0x23f42f9891511de 0x3c420a1c91910fe)) (q (w 0xaec6b281430cba 0x246448a88df10fe 0xe6c06688fd114e 0x1eda0a1c5f31aaa) (w 0x246448a8c6f0a52 0x35447e88a711de 0x144c2f98d550736 0x22b206ac1430dd6))))) (q (q (q (q (w 0x229c44f88a117ca 0x30dc0fa8a688287 0xaec63784a90942 0x23bc48c88df078e) (w 0x21a40a1803711fa 0xdc45441438a26 0x3540a14037922a 0x144c01b8029161e)) (q (w 0x21a46aa87670be6 0xd9446d40378736 0x29ec085806d00de 0xdc051833f16f6) (w 0x21a46aa839b0ece 0xde2f98029161e 0x279206ac02921bd 0x38c20a1c59d030a))) (q (q (w 0x50c29e8e6b19fe 0x305c43f87151102 0x21cc43b887b078e 0x21b42f9887110de) (w 0xdc0148b0f01aa 0xde5428d5510ce 0x21d206ac6df0ff9 0x17046aa839b019a)) (q (w 0x1af436887231662 0x36ec7998a2a819b 0xf1c2bf80ed01ce 0x23bc48a88fd1232) (w 0x33443f80a30ae2 0x170459886d10e46 0x35541cd86bd006e 0x2d6c0148b0f10d2)))) (q (q (q (w 0x4740768a428053 0xde66e9131188e 0xf1c53b8b051651 0x225460e88988147) (w 0x50e60e887a819b 0x210a0bdc6251b09 0x18b453941cb8466 0x373a10bc3251a52)) (q (w 0x258419142338cb6 0xa4e1a9896084e7 0x13cc2858d9b1545 0xa4184805910e6) (w 0x413a02cc8710736 0x17440f689610506 0x164077802885d3 0xc1427e40598736))) (q (q (w 0xd9679b88d8867f 0x1e721c5ca2b10ed 0x334448441986be 0x2c3c43740cd90e2) (w 0x11ee6ff886488f3 0x8a224bc7550f39 0x180443342298f62 0x3a8c55c449b950a)) (q (w 0xbb4575849b17b6 0x11e401487670736 0x1bca014c05910fe 0x125a02cc35f0f66) (w 0x21ea1cdc2ed13fe 0xa60148a850bf2 0x1b5223ccd4110f1 0x350442e44978e2a)))))) (q (q (q (q (q (w 0x350443f449b8052 0x141e014887889fb 0x21bc30b849709fa 0x165e4cb8afe892f) (w 0x125e24b8b8710f5 0x170627d81330a3d 0x21ea2f7c7150d99 0x17e643c85f39a82)) (q (w 0x17fe4388f7902f1 0x21fa2cbc59711b5 0x180660e89650e2e 0x18040378bbf1211) (w 0x165c79b8617092e 0x1af67618a2a8c03 0x15d451585491e3d 0x125c47e87678b4e))) (q (q (w 0x241c2b880291202 0xa43008b5311fa 0x1c5c6af8f37092e 0x17fc43b859712ca) (w 0x17fe32a87668b2f 0x180631481c91985 0x3cfa3b3c6bf15e1 0x379405f427584ea)) (q (w 0x1ece22a90e28f13 0x20fe312862b002d 0x210e0f0836f0629 0x4084094807d0d05) (w 0x3d8c43446839b22 0x1ece2ab87b29143 0x21a2451c1751289 0x40c7b54317862e)))) (q (q (q (w 0x7f41008ac4914f 0x22a62048c5483fb 0xede1dd912d076d 0x166a456cf3d1455) (w 0x2f451249659d32 0x1b642a385091592 0x333a05ec5750ada 0x133c82a499780de)) (q (w 0x35f47e68f9c93a3 0x6848674a01825e 0xbfe17f88689487 0x293e32e8c610cfd) (w 0xd5c1778c810f5d 0xbe2539c6d9069a 0x7dc5fb42f98e36 0x1fd42578ee094ef))) (q (q (w 0x12a421a4a7b931e 0x1b643c64a85938a 0x28a43f682f0958b 0xad40e88c410f46) (w 0x27143fb84a90caa 0x279c3ab8a7b0e72 0x15fc36c8ac51b9e 0xad62bc806500ba)) (q (w 0x21a2146c2890519 0xc5443441d383a6 0xc5618c886885e3 0x21a218cc33510d1) (w 0xdbc434433586d2 0xc7618e886886d3 0x21a20ecc1d910d1 0xc4c43442fb85f6))))) (q (q (q (q (w 0xbf617e88688627 0x21a21b6c36d10d1 0x78443441db83b6 0x7960f2886883c3) (w 0x21a20f5c30903d5 0x299c434436f86ea 0x282e505886886eb 0x21a2514cb4d10d1)) (q (w 0x2a0c4344a6795c2 0x2a0e569886894f7 0x21a2501ca0310d1 0x2dd4434438d871a) (w 0x2b4e58b8868958b 0x21a2570cb7110d1 0x2d744344adf95be 0x2bae5af886895cf))) (q (q (w 0x21a2578c3091755 0x2ee44344afb9826 0x2046408886895ff 0x21a2582cced10d1) (w 0x2e5443449a5934a 0x2c5e6668868961f 0x21a2598cb3b10d1 0x2e4c4344b379bb2)) (q (w 0x2d2e6eb88689677 0x21a24cec99d10d1 0x39244344b4d9c5a 0x2d5e73d886896a7) (w 0x21a2112c22510d1 0x3c144344a47948e 0x2d7675c886896b7 0x21a25afcbd110d1)))) (q (q (q (w 0x42bc4344b719f7a 0x2dee1848f4496eb 0x21a25c1cfdb10d1 0xcec43445818b02) (w 0x2dae5b588688677 0x21a240ec81d10d1 0xc24376475d8eba 0xbde17b88688ddb)) (q (w 0x21a25c9cd6b10d1 0x3674434497d92fa 0x2ea68668868972b 0x21a25d5d03f10d1) (w 0x3ecc4344825904a 0x2f4618490829773 0x21a25ebcf8310d1 0x286c43441138226))) (q (q (w 0x2d265a488689437 0x21a2526ca4d10d1 0x1efc43449819302 0x2e261848b888f7f) (w 0x21a2609cedb10d1 0x14e44344995932a 0xfa61f488688a73 0x21a2411c82310d1)) (q (w 0x1b9c43446478c8e 0x5960b288688dcf 0x21a21a4c34910d1 0x28644344005800a) (w 0x27664ec88689433 0x21a24f8c30913e1 0x3adc4344c179d4e 0xdc61b88868983b))))))) (q (q (q (q (q (q (w 0x21a2651d05710d1 0xb344344ccd9faa 0xc6e18d8868859b 0x21a20efc1df10d1) (w 0x11c4434415182a2 0x2ff65fe886888e3 0x21a2184c3091b81 0x349c4344ccf9b46)) (q (w 0xaa6154886899db 0x21a2679cdc310d1 0x210c43440a38146 0x241401489009087) (w 0x169c32a8c0690d3 0x3eec5ee8c4c920b 0x32c436c86251e82 0x1c4424587fc9a2b))) (q (q (w 0x121c2194d278db2 0x1b2c4d44d398906 0x2c9c2194d438ce6 0x11ac2e74b27845e) (w 0x2232235c63d0d2e 0x2432446c88b00de 0x5aa6a8c86900de 0x1ad46fa416b8a6e)) (q (w 0x110c22580431046 0x2bac2e540439d3a 0x208e1aa8aa88a6f 0x2aa62078e371acd) (w 0x157e2af90ab0e79 0x18943168fb91b41 0x1ed43e789049aab 0x16142be8cd50c4e)))) (q (q (q (w 0x357e705800e920b 0x11ee435847b108d 0x359e17986d91ee5 0xc5c1a8894910fd) (w 0x32e4099847b1562 0x116429181230a7a 0x156c2ac82570aa6 0x28ac492447b933e)) (q (w 0x248a6b5c929123a 0x189443d4d8592e6 0x24144954d9599aa 0x144c6c28d951132) (w 0x14341df8ead0846 0x159c3298d6b09e6 0xf840078975008a 0x148c7188ead0a1a))) (q (q (w 0x14f427984591d32 0x267c2ac85530ab6 0x2f0c2b3490588f6 0x14341f0800f008a) (w 0x11ec4cf855b1252 0x38c4291890509aa 0x307c458456789e6 0x2f144358d8512e6)) (q (w 0x267c2ad813f007e 0x148c4828e4b08f6 0x13cc69086c70812 0x25d4696403f8ace) (w 0x34b201fc47b007e 0xfc3298a39008a 0x2414204852308f6 0xfc7068d2c807f))))) (q (q (q (q (w 0x154c2ac845908f6 0x157465c403f933e 0x1b2431a40458aaa 0x1e84803880f0e7a) (w 0xbcc2848b090e76 0xca419285d90402 0x4fe62389730cc2 0x11ee26a87251815)) (q (w 0xda47a783e90131 0xc740168aeb035a 0x7946b4808307c6 0x2d4435982f08107) (w 0x244a04ccf9f0e36 0xfa64838899192e 0xc522aacfa5194d 0x4bc65145679562))) (q (q (w 0x6bc6bf48b19afa 0x2f0e0e18984920b 0xc9a0b8c1710649 0x422a5e2c1f50222) (w 0x181c2e34c97837a 0x2b2a1edc3db0c7a 0x12b400c4d2d8b0a 0x30a43a082c3013a)) (q (w 0x1f643ef87a50ea6 0x1aac286401989e2 0x18d62338634813b 0x3bea3a9c2bb1ed9) (w 0x272459047df949e 0x1b421dbc71b076e 0xbac18a49c9972a 0x35ae29e90b29643)))) (q (q (q (w 0x27264e486ab0b85 0x164a6bec4f71a15 0x1c8478d4d85831e 0x366e14589ee9b2b) (w 0x46a6cec7030c9d 0xc8c194803b05ea 0x2b2c3b281f718b6 0x70c31a47658f3a)) (q (w 0x18d61278fe12012 0x16e44e080e5087d 0x1efa21fc5a701de 0xa0401647bf8356) (w 0x232a016c1e30b9a 0x78e06783ff16e6 0x22ba140c0cf10e5 0x22be49388d51daa))) (q (q (w 0x22bc06781e31149 0x3e45bf81a51a1e 0x38ac1f983e702ba 0x182c2fa840d001e) (w 0x451c1ef84450896 0x78e2798e2f1262 0x229444f89ed132d 0x24a43508b1887cf)) (q (w 0x6ec1ca83110c5e 0x33c2b8864f0b9a 0x23721cac4ff0b5a 0xe561ca890f200a) (w 0xe5443980cf00a1 0x21f429e83e70a7a 0x114c1f986070846 0x3c35a802d1c56)))))) (q (q (q (q (q (w 0x112c30585f5081a 0x24c48a383df088a 0x225a028c4f31c5e 0x21cc7c28d0f019e) (w 0x13cc0f1805111da 0x3c715844b0c16 0x38bc4988445081a 0x3674178405187be)) (q (w 0xb402881e50226 0x114c206800f1c56 0x181c22286b50d72 0xf7c71789310896) (w 0x10840268158805b 0x112c2fa84f3005a 0x38bc49883df088a 0x7dc08a8a9c805b))) (q (q (w 0x3a64236856480a3 0x1fea089c4f5005a 0x44c71541158556 0x1ad41ef84368227) (w 0xb4717893109ea 0x111c506867883c7 0x2a8c28843958d6a 0x243c44d883a87cf)) (q (w 0x21f406783ff114a 0x17d41f384c309e6 0x44c1ca860b0c0e 0xb424e893107be) (w 0x37d40f18e2f09ea 0x211c7ba882a805b 0x135424e802d10ea 0x181c1ef844309b2)))) (q (q (q (w 0x13d46fa41138a7a 0x108450b856503c7 0x44c28980cf1a1e 0x3ab443943958b12) (w 0x37d21cac875072a 0x38bc00743e793e2 0xf7c04283e6881b 0x181c1ca880d081a)) (q (w 0xf9e01f8874872b 0x447a1cac39510f9 0x2761ef871f013a 0x343c31d87130d19) (w 0x108421e8495013a 0x3ab41ca8029164a 0x27630383df0226 0x1ec1ed880d0ac9))) (q (q (w 0x37d472d83090d6a 0xf7c04e80090696 0x2761ef85110c0e 0x44e22c84c11d5d) (w 0x44e08984cd1139 0xc265d586b51299 0xc241ef81130819 0x2760f18607013a)) (q (w 0x173a089c04d0369 0x41ac50141b58fb6 0x2bd458241e38e02 0xd2e01a87408613) (w 0x15041318cdd19c5 0x6544d1839f0a92 0x1b641ad89491aae 0xe563508e8284c7))))) (q (q (q (q (w 0xadc33e826b072d 0x103612f8a0687b7 0x10862c289f712e5 0x3f0a21bc0ef179d) (w 0x390420f443d8f9e 0x408a221c6bf0ece 0x112e32a8a4f13be 0x13061e084a70859)) (q (w 0x19e2261d0030731 0x1ac428d85991976 0x15f42c2845089b3 0x3184142902289eb) (w 0xa422b84428acb 0xca40fd8c408887 0x25120fdc1070672 0x3ec2317c9ef0072))) (q (q (w 0x3f0c275803501e2 0xf0454b84c117d6 0x1afc2f7467d895e 0x19545c745ef8c16) (w 0x4947a086bc8d1b 0x1b643b3ca351846 0x1ed421e47db8c4a 0x1ede25787b6887b)) (q (w 0x1b5c34c8d7b0e15 0x16f613585bc8ff7 0x11bc3e7858b1f85 0x15d42a28ca10f6a) (w 0x10d42408a4a901b 0x226e2ae89aa8903 0x217244ec8bf066d 0x219c5dc889f9daa)))) (q (q (q (w 0x33c4308029092e 0x108c44e8857042a 0x1a9c358851a842b 0x1a14423489d8e0e) (w 0x132c4e54215842a 0x436c1da44cb8e3a 0x23c30a823f0c9a 0x1be41f8800d088a)) (q (w 0x41d43818c0b0bc6 0x12fc2048e7f0e3a 0x230211fc03f1176 0x3ce441243f18016) (w 0x11142df84488c9b 0x13ec690864d011e 0xfc437c823f001a 0x12fc29185e31816))) (q (q (w 0xc7c26588bb0812 0xfc10a81470e3a 0x8fe79c8f9e811f 0x85438e8409113a) (w 0x1c32204c08f007e 0x102445d855d047e 0x85438e803f011e 0x156c83a408f866e)) (q (w 0x38d210ac71d011e 0x3a642cc423f9b72 0x37742ad871d0f66 0x156c38e8215047e) (w 0x464439408f811e 0x156c28584f32162 0x46434283368233 0xa8211fc847042b))))))))) (q (q (q (q (q (q (q (q (w 0x215211fc23f01de 0x1362204cf39084a 0x12fe35886a71c62 0x1c743868bdf08b1) (w 0x267425f823f1f3e 0x12fe38e80dd047e 0x132e17f8f9f062d 0x2ac418b44d9847e)) (q (w 0x3e7c26c800f082e 0x12fc2ae8459047e 0xc7220bc71d01ba 0x87c4c044d983b2) (w 0x18744cc81d91452 0x11c434a86930c76 0xfc428e8e21082a 0x116426284170012))) (q (q (w 0x8547cf808f063e 0x1c7406e823f15de 0x116210fc4bf0aba 0x37410f81ab1646) (w 0x87e25f855d0e3a 0xbc463781e510ed 0xf1c42d43f190de 0x20a420bc4351352)) (q (w 0xfc42ccc85310be 0x1474099800f13fa 0x127424788671562 0x6ac6058e0f05ee) (w 0xa8411f8aef1f3e 0x11642f1808f042a 0x12fc2ae80dd043e 0xe842cc42f78e3a)))) (q (q (q (w 0x1274247851d01f2 0x2e8c20b43a193fa 0x27f4429885f1052 0x53c081886487e3) (w 0x16840c289fd07e2 0x85404788670742 0x11642f18aef0542 0x12fc2ae80dd043e)) (q (w 0x20aa10fc2f70e3a 0x219443781031ed6 0x33b46f1885a8743 0xbdc10f83a110a6) (w 0x14f42ae84590bc6 0x3e7c38e80dd097e 0x23c10a82a1047e 0x84054825a811f))) (q (q (w 0x157c3d0402188a6 0x85667388788153 0xa8427f808f066d 0x87e8588336811f) (w 0x142c6b089dd1945 0x390c4f742a19416 0xe8639e875085ef 0x1b2c5b243f181d6)) (q (w 0x32747cb44178442 0x195486c44bf94f2 0x157e2fd88b68abb 0x1bd22cccc2315f1) (w 0x4c1a545bf9542 0x3be21a5c435085a 0x10d42168013006a 0xc8c01c8f48806b))))) (q (q (q (q (w 0xe678587110d3a 0x21fa2f1c0fd0e65 0x6c4767461d959a 0x1a5601d8c308c9b) (w 0xeea1f8ced907e1 0x232a1ddcc05034e 0x25c237cc08f06ce 0x31841ce471d8806)) (q (w 0x15b422883991046 0x65e36c81971a26 0x3c4ea84111b59 0xb45eb8b0f129a) (w 0x2462399c4f316ba 0x1b645128c990c4a 0x2454687891b09be 0x3e7c13f81ad0756))) (q (q (w 0x30ac5a5815d1dfe 0x13cc6858009175e 0x267c56c84730a7a 0x2d3213fc8730e66) (w 0x2d2c007833502d6 0x5ae6928ad9133e 0x11ce0968f0302b1 0x11cc0b583eb04fd)) (q (w 0x111213fc87315b2 0x92c43344df9a12 0x7dc31684208497 0x21ac19489e71a52) (w 0x25242a5854310ca 0xa0c1a888670022 0x3e44388a2912d2 0x55c0ae887f1a4a)))) (q (q (q (w 0x19340d88b931aee 0x9fe13f887310ea 0x21d40d88efd001d 0xc2213fc87304fe) (w 0x3bdc6e643098a72 0x18b60ed88668843 0x4b443a81b11e75 0x5aa13fc87304fe)) (q (w 0x2b344a4416b983a 0x5ac0078a2906a2 0x94a0b5cefd1e06 0x5ae0b5864d8aee) (w 0x21ca399c5771059 0xc720b5c27f02d6 0xbfc18a47b399ee 0x21cc0978158904b))) (q (q (w 0x77e1b481de9053 0x48c2b38aab0889 0xfcc2c9849d025a 0x40846a581f71266) (w 0x219c6b4818501f2 0x23fa2b3cc3b159a 0x5ee41c8b9b02f6 0x5ec15484b50b25)) (q (w 0x21aa0bdc86710f6 0x21cc0b588290ace 0x4b4091800f04fe 0x3edc57542a990e6) (w 0x12d620786c31a5e 0x6b425a85fb02f5 0x20c6b48acd030a 0x4b4154800f1876)))))) (q (q (q (q (q (w 0x9fc0b588290246 0x266c28e408390e6 0x5ac041815882f7 0x327c5508cf68107) (w 0x164a154c4f308e6 0x12d60c281ad1a3e 0x12d40a98129153d 0x1bac15488eb0c3a)) (q (w 0x35340f287b28553 0x12d62a38b83001e 0x12d42b3c5771111 0x54c0948123025a) (w 0x2a3c0e544b58552 0x1ccc25885668397 0x6140d181ad0b26 0x20c1548547096a))) (q (q (w 0x20e13f887302d6 0x21bc1e38f6f1055 0x5ae13f886710ee 0x21bc415841710f5) (w 0x9fc0e5816b10ce 0x105e83c8b048553 0x17dc2368aed059d 0x15841da81a3202e)) (q (w 0x18ec1b88d1117fa 0x5ac154871b08e2 0x3e7c365827f0b12 0x5ae27f808310fe) (w 0xc72154c71b06e1 0x28406142cf83ca 0x2403880ad071e 0xa4412d40a1835a)))) (q (q (q (w 0x28a40ef831d004e 0xecc4d280a1001e 0x9fc2c48ba9180a 0x6b415484cb1f3e) (w 0x9e041887f02d6 0x3e7c4388473193d 0x20e041887f10e6 0x20c013864d1cbd)) (q (w 0x164a013c87304fe 0x266c69540838396 0x26fc5b581d90143 0x2b67e2808d0c2a) (w 0x1eca061ca4710ed 0x16240138225159a 0x30c54f416b84fe 0x25241a88e1f10de))) (q (q (w 0x5ac0e981db159a 0x162411280ad05c2 0x21fc13f802710e6 0x2b613f864d0552) (w 0x1364007812d1d81 0x1874061c4cb1f3e 0x37ca0b5c589044a 0x5aa0e5c4d91012)) (q (w 0x3e7c0e5416b8c9a 0x6b404141cb8996 0x30c0e5816b030a 0xd444ae8ac08107) (w 0x1624393816b1292 0x2b4041887f0d96 0x9e13f8873004e 0x23c401485ff11e5))))) (q (q (q (q (w 0x3494066408391ee 0x162411286eb0aee 0x3b2a056c87304fe 0x2b443e80c38d7e) (w 0x21f2056c873004e 0x9c056887f1b6a 0x1afc58340ad90e6 0x9c43980ad10fa)) (q (w 0x9e013887c815b 0xd3a066c12f1589 0x210c12d416b85fa 0x1ae40b580490546) (w 0x388c28e866d1bd6 0x38347208e0b1ca6 0xea41d880290d7e 0x1c844ca800f025a))) (q (q (w 0x186a024c991075e 0x3c096804902f6 0x2efc45c83af132a 0x1264c887210052) (w 0x59c558853b08f9 0xbf430d864b1776 0xb3c18e86b30d72 0x2c0148bbf062e)) (q (w 0x2b642b18d2503be 0x26443908db51856 0x114c20f8ab082cf 0x1adc18985cd0c9e) (w 0xebc72f8ad30c36 0x240ef8c2b02ce 0x26445df87210092 0x2b401380291b6a)))) (q (q (q (w 0x9e13f858910e6 0x3b2c43340498ae2 0x1260248874815b 0x36640ab8aff062d) (w 0x1240d880270a26 0x5ae86f802682cf 0x5ee6cc8ec702b9 0x5ea0e5c2bd16f1)) (q (w 0x59c0d1831705fe 0x2c3c0b54167863a 0x256c6cc8f85001e 0x131c89a416b8362) (w 0x7a42868e03104e 0x5ee4828e3d062a 0x5ec037857b004d 0x25a46028adf053a))) (q (q (w 0x144c0a28aff01c2 0x59c19a8369004e 0x331c0d881571b32 0x30746cc809281c3) (w 0x24e19b81b11dfe 0x9c289816b01c2 0x9c289809281c3 0x8422c409382d6)) (q (w 0x33cc5528e090b2a 0x3bfc71e807d00e2 0x24c663806f0af6 0xda401380e1075a) (w 0x5ac0d88167066a 0x2d6c60e8ee88043 0x9c28983371dfe 0x23ba010c02102d6))))))) (q (q (q (q (q (q (w 0x122049c8fd013a 0x54477f40218042 0x84090812b001e 0x84093857b0092) (w 0x54a070c02700de 0xbec07089b11022 0x12483c89690362 0x386010816706d2)) (q (w 0x222c77f83dd06f9 0x1bd429e85830676 0xd440708b571416 0x9c037836920f2) (w 0x21fc36c80490042 0x219a010c1671f3e 0x4454433402780ee 0x264c435404985da))) (q (q (w 0x21e477a887680ef 0x1dc391826c81c3 0xa4070887a80ef 0x2e1c391857104a2) (w 0x15c443a8e070c1a 0x12407c8dfa828b 0x514136802910f2 0x23ba024c02100ee)) (q (w 0x13fc36585970106 0x21cc1c880c3092e 0x21da03bcf370092 0x2222041c8791f8e) (w 0x51647785771a4a 0x219c0a28f790105 0x21cc014802100ee 0x21cc5778f370092)))) (q (q (q (w 0x3ed443c40778092 0x365443380210052 0x1afc6e5887700ee 0x50c0a2c04910e6) (w 0x59e0918d8c8287 0x3820a2c14510f5 0x16b401481b10e46 0x384642891681c3)) (q (w 0xf1c0148143028a 0x72c41640e180ee 0x219c0148df11126 0x221488b88928287) (w 0x28040a180f90252 0x50e014802110ce 0x30e0618d251121 0x30c0a1868310c9))) (q (q (w 0x514070804910e6 0x245a03bc57700ee 0x512061c02915de 0x21cc03b80c31a82) (w 0x360443940498092 0x21fa024c04900de 0x1244388d81060e 0xb443b40499a82)) (q (w 0x126024850680ef 0x1814435912b10ed 0x264436a886710e6 0x3cdc3908b771b2a) (w 0x12443d85070092 0x30e12388668093 0x3a070c1ed13dd 0x345c21841439c8e))))) (q (q (q (q (w 0x1e84032801d150a 0x38041ab893501ea 0x31c434d84ef09da 0x1f5a07ac2ed13fe) (w 0xfd425486a50db6 0x10c421a8b290fda 0x194234801d03ee 0x2abc8038af6828b)) (q (w 0x1b6435287ed0c4a 0x409c28c8b55090e 0x1e743d087a3028a 0xbb44ff89351fc2) (w 0x5ae62589ee828b 0x5ee8988fab0731 0x1c440e5c48b1595 0x3520efc69d03b7))) (q (q (w 0x1c446478f9508c2 0x3cac157812513be 0x26ca06ac487007a 0x6c73141e98c56) (w 0x36c2123c62f044b 0x94617d831715aa 0x21d211ac235108d 0x1f4415427fa18e)) (q (w 0x484432818d001e 0x6140ab8d9902ba 0x20ec03788388523 0xa467fa8290853b) (w 0x3c6bf8e930281 0x614093812b0242 0x5060c281570522 0x27c09b800d0165)))) (q (q (q (w 0x2dc413782788167 0x115406280410666 0x4dc00482fb0166 0x352059c09f070e) (w 0x2c742ae8b011c8a 0x21ec43786551096 0x35624e84db09ae 0x2cc138827d0191)) (q (w 0x14c443c809f01aa 0x97413f8185063e 0x4dc17d8b69070e 0x5044238141046a) (w 0x8d40c281371b8a 0x2b5459b40b38282 0x2c44363821d066e 0x21ba064c319065a))) (q (q (w 0x2cec1288b951f9e 0x14f4064813b066e 0xe4417d82211292 0x2d7c00740c98dd6) (w 0x5841bc41378262 0x2d7c53d897d001e 0xbec09b83190d56 0x87456a897c826f)) (q (w 0x3220b0c319065a 0xd4426d817d054a 0x9445ca88111776 0x3504570831710f6) (w 0x21e40b08131001e 0x1bac09b886705f6 0x320433740c98722 0x1443b831706a2)))))) (q (q (q (q (q (w 0x8d417d80c90ba2 0x14c4059814104fe 0x1b1c09d83188193 0x8d4064887f0872) (w 0x3cc400740c98282 0xbec50183168263 0x1f8c2af886e826f 0x1443b87db10f6)) (q (w 0x144c433821d0ba2 0x1ff47f6886e82c3 0x21dc3488cb10c2a 0x21ec2cc8be10c46) (w 0x21e406a8d410cc2 0x122c0b0881d05aa 0x21fc36c89730ca6 0x32444ec8871026e))) (q (q (w 0xe240b7831f0a26 0x2a0a06ac38704ba 0x4ec06a41378872 0xbec29880c9026e) (w 0x9fc11a90c70722 0x50442380b30282 0x94456a875c8193 0x3561c882fb062e)) (q (w 0xbec1998ac50439 0x1b0401480d4826f 0x25c4765887681ab 0x125c34f83f910f6) (w 0x1b04439821f01aa 0x21ea06ac02910f2 0x2e1c0f68877162a 0x4ec4ec81371e2e)))) (q (q (q (w 0xa4360887901aa 0x9fc05980c910fa 0x3faa059c141046a 0x3fec51240c9877e) (w 0x61424e859f0a7a 0x135430384dc81ab 0x50638c889a826f 0x58646580cf15f9)) (q (w 0x219a0becaa30a1d 0x3b7443342518c2a 0x9e6182837e84df 0x394213ec3ff1aa1) (w 0x8443642918052 0x2de03780b68547 0x87a154c1a921cd 0xbec5e6421fa15a))) (q (q (w 0xb560d182da859f 0x22c216dc6c11af1 0xfc6fb43058042 0xc4e1ad8b48860f) (w 0x159219dc6610eb1 0x1974119434f850e 0xa8601082a08467 0x8621b8c5470e11)) (q (w 0x1c0c0f1421995ea 0xdf62d38a6483c7 0x219a1bfc9d31569 0xb4c433438f8c26) (w 0xb5e16b886685a7 0x219a0eac1d510cd 0xb1c43341d383a6 0xb7e16f8866858f))))) (q (q (q (q (w 0x219a170c2e110cd 0x185c43343a98c1a 0xec63048866875f 0x219a1eec60f10cd) (w 0x180c43343f58bfa 0xb8e1718866883f 0x219a165c2cb10cd 0x8ec43342c98592)) (q (w 0x21e04388668477 0x219a045c08b10cd 0x204433408d811a 0x1ce03988668103) (w 0x219a03dc07b10cd 0x82443341d983b2 0x82e10588668413 0x219a106c20d10cd))) (q (q (w 0x84443342138426 0x75e0eb88668423 0x219a0eec1dd10cd 0x8f44334085810a) (w 0x83e1078866847b 0x219a121c24310cd 0x92443342418482 0x86e110821a8493)) (q (w 0xb9a10ec2210439 0x88431042e78442 0x1156110861e88a7 0x252236c2210c35) (w 0x19cc4d440958442 0xce13080328443 0x40c0c48f951c52 0xe74019839888e3)))) (q (q (q (w 0xc6629c83188067 0x11ce1af8c9713cd 0x92223ec62d0b95 0x8442f5449785c2) (w 0x111e0468446896b 0x238446c802d11b5 0x13661d8847c8997 0x35c079874f0069)) (q (w 0x26147f68a3d038a 0x35e6588547078e 0x2c2a0e2c6c50969 0x84419644b5871e) (w 0x13b60a48d8e89bb 0x77a0f3cc6103cd 0xc9419482f30516 0x31a439c89bc83bf))) (q (q (w 0x18dc0ef450f86fa 0x8ba0efc6d90e22 0x1ba213bd07d04ee 0x20437440238046) (w 0x14e626a8d048a33 0x30c74281d520f1 0x14ee3638f6883ab 0x15d42c58a4f131d)) (q (w 0x25622b1c6d90a92 0x12447145658cbe 0x96a2b3c02910ba 0x11222bdc2d70596) (w 0x1f022cac08d04a2 0x71483c841d009a 0x165e3e58cd6809b 0x29e43e584a1002d)))))))) (q (q (q (q (q (q (q (w 0x18c02d8f8b0e82 0x12860408efe802f 0x17322ccc12102ad 0x33c13e459f9e26) (w 0x21fc13ec5131712 0x574013800e8b9b 0x73a2f5c4a10b32 0x1e143cd8fe10036)) (q (w 0x180e0ee82428bfb 0x56a304c359201d 0x2df425c460d810e 0x17d42d58fa50922) (w 0x12e620786c3194e 0x3e409789451199 0x184e1ad8ab48c1f 0x2efa30ace530439))) (q (q (w 0x3ab447e46178752 0xb6c007461b81de 0x6da16dc6b909ee 0x6de0ac8157010e) (w 0xa7c2d581dd154d 0xebe1d786d289ef 0x361c02186a919c1 0x2b6230fc3df0c16)) (q (w 0x27ac18b462187d6 0x2624643464b8a16 0x2ddc2368bbe8c9b 0x2344b1466d8052) (w 0x3e740f68f7a8d07 0xc040ea469b8caa 0xb4c16381eb04b6 0x107c10882490186)))) (q (q (q (w 0xf6410889c683ab 0xc042bd41eb825e 0x2c721ecc53b0492 0x391c25c453b99f6) (w 0x1aae14589608d3f 0x1ace36889c90da9 0x39ba368c38f0da9 0x76418e46db8752)) (q (w 0x282c16d85c28dd3 0x372400742db9cde 0x9456c45c39d52 0x146610885188e13) (w 0x17b417f862d0629 0xcc414b821c8bdb 0xa5e18181351fd2 0x30a16dcb7505b5))) (q (q (w 0x922399c24b1d56 0x14d619683330a6a 0x32723a7c2d70495 0xf144b9475988ba) (w 0x1d763168a0a878b 0xf423c2c9370cdd 0xe5c6228d3d02d6 0x5ae1768d310c5e)) (q (w 0xf4610883f50491 0xaac6b2828b1441 0x3d607a81448f67 0x3a0a2c7c707ad) (w 0x20411e87db904a 0x5d41cc47e3804e 0x207665e8b3e9023 0x39e22b4c4670ad1))))) (q (q (q (q (w 0x66a414c211053e 0xe920cdc3551dae 0x14d406143a580e6 0x20ee33089728a6b) (w 0x212e36c8b090e21 0x219e31981c90b71 0xb3a247c48f0d11 0xb3e1b489690412)) (q (w 0x11bc4e08bc91b6d 0x74c12543698b4e 0x1a26105804104b6 0x9a60e1896704d1) (w 0x149244dcf9f0639 0x8344ed448f891e 0x3e7c383489d87ea 0x38547688a808e0f))) (q (q (w 0xd14357857b0b8e 0xec431d898b1ae6 0x22d414c80ae868b 0x28e47698e0d18aa) (w 0xb9c34940af882a 0x231a173c6712236 0x2322452c08f06ce 0x22be46d808f06ce)) (q (w 0x2862458d1211c29 0xef245ac63b000a 0x82c04843bd8362 0x1a2634482428123) (w 0x22de26786450d25 0x22e64948ed511ad 0x6c471c8e651ab1 0x22fe0d58ef09177)))) (q (q (q (w 0x36922f5c1b10bd5 0x3a62460c1d70c7e 0x154e2d0859d0aa6 0x75e32481d70b91) (w 0x19260138081001d 0x74c1ba48d58606 0x83c09e89d891db 0xdbe1b788ec841f)) (q (w 0x140e07485030695 0x164a476c2612059 0x14ac29648a39146 0x5240fe83288a57) (w 0x444100893283fb 0x18fc862452d87fa 0x740098bea8c7f 0x1d3e0e9874e8027))) (q (q (w 0x3eec24280610d01 0x121657385c880c3 0xefc0da48f78c46 0x13c39941b594fe) (w 0x22c125404f8186 0xd4447b493385be 0x18bc130829291ef 0x63c4fd82850732)) (q (w 0x146429a418f93de 0x16ac8248211025e 0xf8c0a14293853e 0x84c207841f088e) (w 0x12bc72a414392d6 0x47c32449358026 0x11d471f831c929b 0xa7c31685c90b96)))))) (q (q (q (q (q (w 0xbf418a49598b56 0x18b444e825b12b7 0xbc24aec5ab199e 0x2e41ce496385fa) (w 0x65425284511872 0x304c18e40b9895a 0x18b42e485cb08ea 0x426a252c5ab053e)) (q (w 0x106c10980730272 0x15e1fd80568427 0x42aa20dc4751c7d 0xff454944ad83f2) (w 0x218c238889892cf 0xa6410e497191d2 0xd5c36e8ac88533 0x1e743f687748dbb))) (q (q (w 0x14065ec8e950a02 0x7bc6cd82ab0519 0x319c3ce428d85da 0x2cb24bec0e90e72) (w 0xa344be85010386 0xbb44ff80f1178a 0x16ac2fa8a0c851b 0x260617e8a548a03)) (q (w 0x28c433f84531d0d 0xaf42598d4314d2 0x4a452144b38d96 0xbd427586a48cff) (w 0x52c3c18e8c930b 0x31322f1c4690bc6 0x12263d986250912 0x8ba023c0470531)))) (q (q (q (w 0x2cc5c042998a2e 0xe7228bd03506ba 0x1bda4c4cb670166 0x195e2a38e970cae) (w 0x1bde17a80d1064d 0x31424cbc01d1d2d 0xbb44ff499980ba 0x1bd413586f0933b)) (q (w 0x268e010885a84d7 0x164c25d849f1029 0x203c32b83931bb6 0x1e8439d87a30fd2) (w 0xae41538547196e 0x34a224fc54714c2 0xe4c4cb80f301a2 0x1fa454680d70976))) (q (q (w 0x1e842d68cb10eb6 0xa9c24f8cb70f3a 0x151c530806f0572 0x3ce4d188e081af) (w 0x334209cc1391c39 0x77412542b980d2 0x24d225dc08507ba 0x195e62389ef0c5e)) (q (w 0x164a40acf8b0861 0x25c804493598be 0x1b44c34997849e 0x47407e83a0930f) (w 0x3f60758195155a 0x21b21d0c4f31c05 0x140c68649a3a266 0x10cc1f98af29353))))) (q (q (q (q (w 0x164a4d5c0530c92 0x3fa432449b18a06 0x26f61fa821107b2 0x26fe66e819703cd) (w 0x11424e3c0d10e71 0x346c2b685751362 0x1d240438f929363 0x2f3c43588471056)) (q (w 0x26c425885770a26 0x26c6437887101de 0x21224d5c9ab1f25 0x195432b49c98276) (w 0x8245d349cb9602 0x6144d5842493a7 0x21bc4d8858f10d6 0x1b1c09d8cf49357))) (q (q (w 0x15dc21b47c38f86 0x21c428989ab1363 0x114428185049357 0x116c1fb806517d2) (w 0xfb4624842d086a 0x17242e3802b077e 0xf042b686388a07 0x364c2ee8227086a)) (q (w 0x404c31185030b4a 0x259c32a8f2d1eaa 0x1f7a113c4af0b5a 0x1bb21e0c6d9095e) (w 0x23944698895207a 0x15dc52085750782 0x25241a886dd144a 0x2c0481243c18a8e)))) (q (q (q (w 0x89e37582268a07 0x89c39383c110fd 0x115443c85890d96 0x26ac437887b0d96) (w 0x21bc7da8876844f 0x89e4d5822710f2 0x2c9a22ac78108a1 0x1de402e81990576)) (q (w 0x29443d88bd90ca6 0x164c33e856d1852 0x16ac2d685d10aea 0x3bc4244199895e) (w 0x26a40cc45c78276 0x41c411741998cb6 0x3df40358f2d07e6 0x66472245dd857a))) (q (q (w 0x6666a184af0aee 0xaec0cc8a8b130d 0x1b2c397886d0782 0x66628986c30b12) (w 0x15dc1b9896d10c9 0x1c9c1e0467d90fe 0xf062c486cb0dd6 0x19f6097867d2219)) (q (w 0x15dc51985c719f5 0x20ac0cc867d108e 0x89c1e0886b1a86 0x19f439741999356) (w 0x177442382691056 0x66422980ef10ee 0x1b2c43583c110fe 0x21ec11389ab0b12))))))) (q (q (q (q (q (q (w 0xc3c4d0419990de 0x5ec686422795a2 0x31420bdc5750b1a 0x14c21a843307fa) (w 0x20c2134c0e902a6 0x10d62b684a70b1e 0x114e21689990865 0x9a22e3cc5119fd)) (q (w 0x1d242ba856d086a 0x8b2113c2270aee 0x149202ec05d03f2 0x9a61f983fd0b8e) (w 0x17412f834f0589 0x12c43d68bd9095a 0x13042298d191852 0x3a42ba856d04d2))) (q (q (w 0x20342de880080bb 0x9a629f8547078e 0x1094363812f20f5 0x21b438d82f91e6a) (w 0x9a443b863b02f6 0x26ac29e861d10d6 0x5ee0cc86730a26 0x116c22884350695)) (q (w 0xefc0158c4907da 0x89c43c877d176a 0x2194423863b0276 0x3bc43f886b10ee) (w 0x2f0c07485771482 0x26ac0bd81990aea 0x21b41298d74844f 0xb5443c42538aee)))) (q (q (q (w 0x21b4432835100ba 0x94c43f85771292 0x21ac3638673025e 0x6640bd8227084a) (w 0x10da02ec86f1356 0x26c20bdc4af1146 0x21ea02ec05d0a26 0xaac796417b82f6)) (q (w 0x15d404b41998cba 0xbbc804835717aa 0x89e2a08549049e 0x1162127c12f1391) (w 0x1a3c357866922a6 0xa1c56542538d2e 0xa1e35f826e84d3 0x15dc43281290a75))) (q (q (w 0xa1c43d802910f2 0xaac13f897a8557 0xa1c2c4854510f6 0x14f44cf887d10e2) (w 0xaae14f85c8850f 0xa1c43e83911919 0xb561c78bbe850f 0x298a143c28710fa)) (q (w 0x141c43e42f9870e 0x18045fd8a20884b 0x391221ac2bb148a 0x28840f987a31822) (w 0xaec32a8a450c02 0x21bc848887688a7 0x21ec3a984531daa 0x21f41438ceb0a7e))))) (q (q (q (q (w 0x181454445c7884a 0x19f63028bbe8bbb 0x1874389899320d9 0x10942e38ceb09fe) (w 0x110a143c28710fa 0x14ea221c71f1bba 0x3414b45c79d1e 0x217a006c6bf0052)) (q (w 0xb7445b42979a82 0xb9c372825b0ce2 0x133c0a08d6d16f6 0xa475d84590c82) (w 0x21fa16ec8810e2a 0x133c88042e7a15a 0x110c16e84591016 0xe4429e8ebb0e3e))) (q (q (w 0x35bc83642dd90ea 0x110c2f9887e8887 0xa443c82dd10ea 0x42b42fc887e85bb) (w 0xa443a82dd096a 0x1832143c87d050e 0x187443a42dd835e 0x35cc31d8252899f)) (q (w 0xb26164875e84a7 0x19061438db510d9 0x240a36ec6bf2065 0x2152372c92b0a8e) (w 0x31e426746ed936e 0xff436744cf8c82 0x133c43e464187ee 0x94e3718252899f)))) (q (q (q (w 0x1b0c70984f7001d 0x3ac1eb471589e6 0x3c74086028ebf 0x41247f485e7082a) (w 0x1b1c2d58211038a 0x180e1e48f26838b 0x21aa0e2c29f0389 0x21aa3bcc367011e)) (q (w 0x6ac43289931bfe 0x14f442387230b3a 0xa1c43684cf10fa 0x1ec63928ef0899f) (w 0x21f4024828710d9 0x1244364287899e 0x96c0528abe899f 0x3c4aa8279014e))) (q (q (w 0xa7c2d584f703ae 0x277c5fc40a585be 0x196463a42798512 0xcb44e983b48513) (w 0x10621dac13b0706 0x1f7e604841986ae 0x399a400ccad045d 0x3e3c7c386b9008e)) (q (w 0x148e2918104808f 0x12ec2e782750c9d 0x2aac72e427587ba 0x94400780850496) (w 0x3b4465c83068b9f 0x341a183c71901ba 0x103c7584045808a 0x103c10885e88d73)))))) (q (q (q (q (w 0x60602381808bd3 0x2ba406c64902b1 0xb5c34840af8cca 0x82417c86710c8a) (w 0x4a4128808d07b2 0x3db21ecc6c71152 0x43439c42bd857a 0x24b44c741118222)) (q (w 0x2c0433d464598ce 0x60609d81808ccb 0x1a460f9834f045d 0x21da2f0c1f90bc1) (w 0x360435f80ad136a 0x20c643e850710f6 0x20c41438a8b145d 0x2d3a418c84710f6))) (q (q (w 0x3ce427984af0d7e 0x21f4418884710f6 0x42b443a483190de 0x16fa424c87d1062) (w 0x13cc436835b0db2 0x220651588e08b7f 0x2202451cc911121 0x28ac48e488193da)) (q (w 0x1afc056838a916f 0x21f4424828710fe 0x2e9443a40ad90f6 0x6743c4484989e6) (w 0x16fc43e8dff0e46 0x21ac3108af48e47 0x21fc43a8dfd0e46 0x1c8e43e88311092)))) (q (q (q (w 0x1afc391846d0da5 0x211c43e8029015a 0x562056c8471e72 0x15dc44387238252) (w 0x56c09488648f13 0x1e246c28f250e92 0x12bc0b386490092 0x56e43e80ad050e)) (q (w 0x56c2bb87231129 0x21f405681670c92 0x1c8e097869a82b7 0x245c48c85c7119a) (w 0x21f4056802902b6 0x124440887a82b7 0x1afc6b1887f0c2e 0x2b443e828702b6))) (w 0x15b90de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,127008962437172),(3,220453289377796),(6,1121514516997365801),(9,62128917127173),(11,18777373904276899189622926607334391817),(12,5624877830530173885526855480922579717995100754189778556174342),(16,12953264180),(17,7932924201697455186054),(19,84121834545192),(20,2040039),(22,125908377215129),(25,292764214496534550),(26,2951807851953211506706),(27,309510701893336331348498186265),(28,495426199070375940),(31,123709488275657),(33,70126147105815334437290036),(34,5132024102819174781986969403130057),(35,4665486583510078478751695834832937),(36,16711688345),(38,38552297673994586739378987887391768616),(39,70126183936238790938525736),(40,3800421122591875735583),(43,508954591547760647),(44,563017027187785773),(46,64987585124560023428177973),(48,309519165960628739777614954540),(51,277329702366310821784260517913),(55,712789),(57,79723788034088),(59,117111478493284),(60,7416311780993062330500),(61,110510113611816),(63,905303799182205062),(64,84121834528808),(65,8486529163348494688297),(66,110510113595432),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,139103321989175),(72,495228912380657396922425835560),(73,8892362090994417172552),(74,7379382251952721133609),(75,33853944789827131569438764),(76,9335137994714264141876),(78,132506520821961),(80,574473094933189306742979231876),(81,4612194980716322824244),(82,1551065097780458375227774211692213279460652163995700084776),(83,7637807818416556523665),(84,1480759518735630159382039777918980),(85,360328106927726617),(86,8855405539261833740341),(87,77380144826435018595885209),(88,510088726914237362483756187792),(89,100609676443681),(91,68177841938519),(92,240187571588616422325120868369),(94,37783064384042967404978246),(95,136903627808966),(96,88521356869648),(97,1044926384022028328),(98,62871669612198455084646532),(100,108310284689493),(102,9076766458802043297844),(103,139102516093015),(106,9445746344382509490209),(107,2535578528344846093086487763886121),(108,1270064574955216919),(110,140754468741339),(111,8523427206779434082451),(112,11207630901),(113,1013416031312281672),(121,1026875694917255192),(122,170159960753236442575923771126472715304984),(125,1787946096174227460),(126,29319144643053734987112473),(130,1108003719659225238),(132,495452589698260999),(136,1787959290716413956),(137,9076694405056833142919),(138,508963388110790697),(139,252570296601189078507450646568),(140,16980386005),(142,247720521641435143),(146,62129655259183),(152,118209782005892),(155,9335137999664482885833),(156,9076766473647597805703),(159,309518863544652350538161266710),(160,1139543211977056444),(161,8523427204579470811176),(162,14647165200672710238212),(168,7859002109165579575348),(173,8855405539259685707816),(176,1139528365683712054),(177,609131486839204220631032995848),(178,1139536611752910900),(179,136903627317395),(181,3210026235790281318447),(184,247725469510918171),(187,139102583201876),(188,1753173),(189,594240538702696452573721190453),(190,1139527817807642820),(191,563017029805056045),(192,569517405213632626800811302953),(199,30831187361287559513964575),(203,563003284970283025),(204,508960089106145321),(205,20771134706411903997629874393642631184),(206,106113677393950),(218,70126146885093315647807548),(219,8265006123022021738536),(226,8855477612803018645544),(229,4132570628148563394604),(232,508966136890007593),(233,95118829191208),(234,571997214338024133840117080104),(235,9335097462319832473640),(236,90718635196456),(237,4501510013222381797420),(238,125905155432488),(239,37783064393052364340650006),(240,125905692565556),(241,626470506219318860588716105780),(242,125905155432500),(243,36876369830154420143587344),(244,563012082741149773),(245,8523364146486898270248),(253,19345063864337629121290247),(254,31132976062808249782771737),(257,6715078761425551040537),(259,1040449723704950919),(260,100617059360808),(261,96218475716648),(262,127005338427432),(263,968374534258720808),(264,127005875298344),(265,8523364123394603802664),(266,8485831066918513311769),(267,37783101241479225107726340),(268,1040449723704688772),(269,819750800901324841),(270,1035923583015108649),(271,16980582625),(272,9150616447001911697425),(274,378322711275036678),(275,37783064370529967754616873),(276,30226466282644251840389124),(281,4612194986215491715130),(282,86871619674145),(283,418877101442629640),(284,9335137974922853712048),(285,97317853143080),(286,128104178720808),(287,139103321989173),(288,792724804889280552),(289,1044931881714614312),(290,391835709717291015),(291,3099300731502251409431),(292,1044931881714384936),(293,1044931881580167208),(294,12684894273),(295,968374535332282392),(296,132506789158952),(297,5192923332063693587372126399496367),(299,968386083561070739),(305,563003284097769497),(308,33854018585804027250221100),(309,68727664771117),(310,1835095),(311,1139547611433148456),(313,252557299467969041583594340358),(314,5111761500557608279217540900626472),(315,25389471587968892373450760),(316,4169459600601525927983),(317,309515538814257543411032080430),(318,9334737114967692730421),(319,123155503390753),(320,139102583955577),(323,118205553811509),(324,18777576760563608337073105003390361644),(326,309519165739267809244168396831),(328,1121514519011115208),(329,74357461333504272507281448),(331,1080947481842081816),(332,26391030841349),(334,117661972430864),(335,128108608659496),(336,990909028292042804),(337,10268180532),(340,1013430876330254481),(341,8707903660214080274472),(342,35737282273297),(345,9335137994714801275044),(346,309519165185860993329194672137),(348,2271810629665761341916591599796233),(350,4169428084751191056401),(355,106114751782952),(356,52896408282395678191190056),(357,132503030849576),(358,9335174003719872446516),(359,9076667382909312073768),(361,106114751766568),(362,136905372655656),(363,132503030833192),(364,571986635831251618216702820497),(365,75264081839173109174968372),(366,1013394038865403944),(367,106114751537192),(368,132504104607784),(369,132503030603816),(370,8892371093253319286929),(371,136904298913916),(372,40878629223165041525382561119007465478),(376,103366039732276),(379,67073900716079),(380,9076622338665963839638),(381,12282388532),(382,12550823988),(383,12013690932),(386,118209782161460),(387,76473450466227646342176944),(388,8449577165794013380660),(393,97864924012605),(394,11946721332),(395,12617924660),(396,9076829514694921470004),(397,103365100068916),(398,12617809972),(405,869295340913229876),(406,104465886920854),(410,106115557187636),(411,1753300),(412,33539064520726),(413,56631627276335),(415,9076816011044274528403),(416,8892344059559316553780),(417,3726571094802340061209),(418,5192923329040936284947638702899240),(419,138847336004556071919163742092154506379268),(420,9335083949869669654580),(421,1842016232959148050),(422,563017031214342189),(423,6912614447),(434,1121506265894813760),(435,139103321989303),(436,2515296120555173560501327949799492),(438,139100906020916),(439,1139511322648936488),(440,37783064352511172675223568),(442,103366375276596),(443,139103322153046),(445,1085491218744877216),(446,463926289104052231),(447,7858875984734096629801),(451,105015642783903),(453,125352715100252),(454,1107991073731559476),(455,136905372803112),(458,55529901039667),(461,37781071932996831668412441),(464,14430150861),(465,77379554481075716663017502),(466,53198639737299335484858408),(468,136904835899432),(471,136905708085288),(472,132506789388328),(474,633901772605174573083967873064),(475,1139543209829204127),(477,9445602264933461123217),(478,9445746381770938777753),(480,594249002253394450848999194677),(482,4612149937022662271020),(487,31133455808768451700531209),(488,8892371075659052679208),(489,11953981098307493601284),(490,79171347292193),(492,40047658859606519154828568844452438056),(493,62129789476909),(494,128108474212392),(499,118211795820640),(500,9297717506788045537310),(504,255035295092896613544600215570),(506,132506789404712),(511,1139537163924217958),(512,1085494519158989007),(515,6612318096553315727870111797805062),(516,14228324405),(517,1139533865389334624),(518,270246217769164845),(521,8560329705973458854023),(523,7932969247040047595572),(524,1783494176009527342),(525,1135039063399112893),(527,128108608430120),(528,20771662165439751099645084773223088172),(530,983142),(531,1157557610485874752),(532,1819489987679658030),(535,562985691240636457),(538,279805582444886084833369014276),(539,387356300889464862),(540,16980295801),(542,252566972018359216770139103300),(543,31133566421667903223046150),(544,86867928686640),(545,9335174021306219143209),(547,8560194582591139160104),(549,62129319837743),(550,14905478179344817471538),(552,224306412503116),(553,279805582445030220364020883497),(554,158885470650444),(559,36573769616018470957547545),(564,2751774725),(565,77380144830940816575168676),(566,8855486620552901754921),(567,486445391383535689),(568,35737819144217),(569,562979093499682824),(571,116561655931021),(572,15436062833),(573,1085491218744877215),(574,8560320698773867495464),(576,3726625152293264719880),(578,8707908163811157508148),(580,2535603291981925487562397982302249),(582,486444291267928137),(583,5192905997880644498999327881298070),(585,34156249905595844747378692),(587,8892375584755567099944),(589,1121479878488498200),(591,309518863434079988981044748329),(592,1013416029299187752),(593,33853944789827131770781740),(594,8855477612801541177384),(597,508967237811183693),(598,463910897015136263),(601,4868350293625306349178532969783313),(602,136905372737576),(603,9298194932881452474438),(604,8855477612803018793106),(605,1031434827398684712),(607,18611220419660878860834362446597111824),(608,436895898267099206),(609,4362444832),(613,7084238830028674629696),(615,16711360576),(616,9076811512392784724113),(620,8892362092100639424552),(622,1040435979809374248),(623,8892312538760978399368),(625,594281344819589377503037358216),(630,37782658352987170354241561),(632,14351972260597132320786),(634,27381039135),(635,1040457422299242536),(636,68726322372661),(638,16912359527),(640,1139537714687353033),(641,4575287961427445661740),(643,2039910),(644,68724644716614),(647,2535556246633323030260554492166148),(650,1139547611433074881),(651,6752071343057886617641),(652,69823399006939383589814312),(654,14430027926),(657,1108003719524982934),(661,53882311630898),(662,463910897484816391),(664,79169199546393),(666,74357498019799896817729576),(667,1044961020786016308),(668,72846340961486832418758792),(669,118207567241319),(679,2662693),(680,47833520988210),(681,1153045213960806560),(682,8855477612803018834121),(686,7584145446),(687,1085498367583903945),(688,77380587570810235804811452),(689,37783101264018117254135852),(690,56631627472966),(691,136896043286552),(692,33853944789828779494457388),(693,15053106176229332672544),(695,68726255534125),(701,132503634845736),(704,135252212367412),(714,8892267502764704342056),(715,123314123327849423301574660),(716,100616052613267),(719,8707894648066151055524),(724,213861857525859),(728,4501496501875354517541),(734,55529901105197),(735,968391030758940725),(736,135254359924883),(737,74356870965618727242055812),(738,37782363308648837968609284),(739,968336049204289589),(742,5608368711288796930101),(743,72846082571934868997980200),(750,1139547611097506007),(752,495452588557541383),(753,30225174866423560580309015),(756,71939646596770362039918632),(757,1013416031312617512),(758,959376681658122280),(759,9335174023513431007433),(761,16107151463),(763,76473450461726246140805320),(764,16108011645),(766,118781573913544846685339688),(767,37783101291044113534861384),(768,508963389520125997),(769,382849953690755077),(772,62126769479725),(774,720660063086321704),(775,8265109703064537530421),(776,1139547611097391305),(777,7858875980883390013481),(778,1035946123473510441),(779,136904567349288),(781,69219268282666969377185817),(782,138552692973661),(783,76171514195260164309327924),(784,125908511531141),(790,125905154768936),(791,3691421703),(794,110016861775403971802210345),(795,563017030409134125),(796,37480722248671019093557292),(799,4888635187877106499887900612919428),(800,31133160611323677587709977),(802,20771479574232694348629004531435683884),(803,76473007717344430653481012),(804,84122438541352),(805,7859258829186941272116),(806,60476830769177),(808,1040451375120163026),(811,279805280065893258483735003161),(812,508963389318815791),(818,34156213048132647935868944),(822,75264044954692161681940521),(823,563011532918104124),(828,119860794851527),(829,279807697290302658488111005712),(830,136905372770519),(831,968361341327908997),(833,60754167814914396110782494),(834,1139534415212847257),(835,7382818854),(836,70124560519167615516966952),(838,279805582334349753724082651168),(840,56628003282952),(842,25994524802583868108587012),(845,968374535265853543),(847,8855477612803018793113),(853,33551454891329966674599942),(857,1153058408100331572),(860,8560329705424642711685),(861,9335137994716479037604),(862,309519165702374333741468598316),(868,454903699236659205),(871,3320765255823653019654),(872,140754200436776),(877,136904567087144),(878,1153058409174196425),(882,9298239993615932465245),(883,8560320698772660527156),(884,103363018915880),(886,9298113859840010592280),(891,3691298835),(892,1139534415145738326),(893,88520954478622),(895,35738154639383),(898,77380587570808036982833302),(899,9445872513899807907892),(900,118211795296389),(903,139104395993301),(906,69823915659921622358442024),(910,807171061568956242539181572102),(913,968374535467180135),(918,9298280541413258748096),(920,213856219611140),(921,70126183859667699789512744),(922,216055242866692),(923,222855504085979434330626260996),(924,218254266122244),(925,213858904293420),(926,222652312633348),(927,3318039),(928,224851335888900),(929,30830781623002576042795014),(930,53330676514841),(931,88521357598736),(932,88520953937936),(933,8388993063),(934,210467337800197694562903515161),(935,8892375573758436868136),(936,1819489987142688800),(937,4169428084751191253033),(938,119988027666791615414214681),(939,119687825511375798970826793),(940,33853465129440271045009424),(941,3252501),(942,125906362728488),(943,97926681115943859833446425),(944,68727664549933),(946,152464945163502309430954273684747372970008),(947,37783433377477285139619905),(948,1153060608666992819),(949,3350807),(950,3800421132487614603289),(951,3219739),(953,7121262956101197283358),(954,563003834994483255),(955,3350811),(956,16980385985),(957,74357498236005664011919492),(958,1085497268072390852),(959,3318049),(960,3350817),(962,68726322372668),(963,3252517),(966,8188207151),(967,1139547610292166869),(969,3252519),(970,905329638242435217),(971,563017030409297997),(972,123705863905344),(973,216057927548972),(974,217707194990636),(975,1294423),(976,222105241501740),(977,224854020571180),(981,9335137992517052784785),(983,247606143699950350403966803974),(984,1085491219550183584),(985,4612194980714175127593),(986,216060075294796),(987,4575301488171192819785),(991,1085491218207727668),(992,1040435979809554582),(993,118210453495967),(994,56631425687559),(995,3252549),(996,3318085),(998,3187015),(1000,3252551),(1001,3318087),(1003,222657145061452),(1004,14647120165776485146642),(1005,90168947146804),(1006,1801487135586017298),(1007,309503447969474755998441988100),(1008,218259904036963),(1009,1049422835011190824),(1011,123705863905296),(1012,3318097),(1013,9445818460806795624557),(1014,224307217989731),(1015,216060880781411),(1016,222108194734179),(1017,167681563672652),(1018,2535581003922877761965156278419502),(1019,563017031214809165),(1020,3318109),(1021,9335043396577402855492),(1022,3542180233402932363294),(1024,2271788349465137299205109686861832),(1026,3285359),(1027,959377234770149510),(1028,968358042658816132),(1029,138542827675701),(1030,84122707050536),(1032,35738154688535),(1034,14647043595785652609042),(1037,8892362091551219982469),(1038,14905261975772955222054),(1040,14647097623035779424273),(1041,1842040971433844782),(1042,11007057972),(1043,1031444175731146949),(1044,1040457421293019176),(1047,16980386006),(1053,8389451823),(1054,1108003719121936531),(1055,802222928558244474498941788230),(1057,1031430429486719028),(1060,139102651064416),(1061,4612149938672131063852),(1062,16979533911),(1075,563005485335617581),(1076,116556286443604),(1089,7932955736241568268447),(1094,117661972545566),(1099,136350046027863),(1101,139101174267956),(1102,9076883578784056729640),(1103,8486186851289880928280),(1104,959370085461598260),(1105,8412683688641710293022),(1106,1139534414206214216),(1107,328793011448389649),(1108,968387732828315801),(1109,1463717709329129476),(1110,309519165702423879936184533068),(1111,1139534415010627648),(1112,77380587593332633128894628),(1113,105561505374261),(1114,626470506440724837014913581108),(1115,8486529163348495089756),(1116,9298194941127789289513),(1117,9445818456958840610969),(1118,463918595274367017),(1119,9445818456958840610975),(1120,1085494519158644776),(1121,62126769430560),(1130,824257148368265256),(1142,62127776178221),(1147,8560320664683168636980),(1154,123705326968965),(1167,508966138433347621),(1174,563012081533165641),(1175,905307647540011142),(1176,110511187443849),(1177,8560194579840212541480),(1178,37480279454750158468251680),(1179,68727060570172),(1180,8188207207),(1181,17593863946245),(1182,436889297707253777),(1183,8254840854),(1184,3800421132488487018521),(1185,562985690569449504),(1186,3691421718),(1187,47832447229983),(1188,8389361724),(1189,87421443301508),(1190,716156463525994536),(1191,1157562001754161216),(1192,9335174030110769184968),(1193,9297884160865784561694),(1194,106115691282591),(1195,869282149525799048),(1196,9298240004069144297512),(1197,12550701108),(1198,9076883578784257048616),(1199,68727060570165),(1200,30829748429675369062522886),(1201,103366643712052),(1202,1013430877068796064),(1204,106115557081140),(1205,1040457422434017446),(1207,1040449725517078678),(1208,9298023791149689307191),(1209,1024110),(1210,118210990170247),(1211,2875675),(1212,139104932995273),(1213,4169401051608017969184),(1214,309512818251381413798393987076),(1215,212942311368808125136680042500),(1216,9076816018191838306356),(1217,123709353992393),(1218,549493036313665555),(1219,22065294523413735961526297),(1220,6752071343057886642217),(1221,9445872508951536042172),(1222,62129319837744),(1223,3320765255823988736044),(1224,17181909207),(1225,17181909175),(1226,12617670708),(1227,309518863434048459936100737077),(1229,968384434159108228),(1230,562980193548214313),(1231,14765711573),(1233,105563720261665),(1234,12617965620),(1235,1044947826982305928),(1237,7933054824773782511656),(1238,109412614987874),(1239,100617327526020),(1241,62129655570512),(1244,4612077873380773568558),(1245,7822144650911939199040),(1246,8892371093251708624936),(1247,20771662165438844146949379631884861472),(1248,56631627382820),(1249,2292159899516661791140634542882820),(1250,68727664648261),(1251,218254601666564),(1253,279803768023111974264424955929),(1254,1040451375120138444),(1255,72846562326919316090921136),(1256,139104395993293),(1259,689133764974657566),(1262,100615582834820),(1263,62127776063527),(1264,563005483926495240),(1265,47833453879318),(1266,62126769381408),(1267,8389492796),(1268,15906349181),(1270,68725651284021),(1271,3691421734),(1273,117112150016204),(1274,1085491218744877209),(1275,33854018585810625662386222),(1276,108307264643142),(1277,53330676416543),(1281,139100905914420),(1282,1040449725516734599),(1283,32989040255012),(1284,77380144848943670346776751),(1287,9335097462319832735908),(1288,56628540219439),(1289,463926291520200745),(1290,16846086294),(1292,4888650045273899197649841059971124),(1293,74355690130731602142240776),(1294,37782953708079925550268453),(1295,1139543212245393585),(1296,454892702644117542),(1297,77380550582729451834278038),(1298,8389492828),(1299,562985691240456217),(1301,68727060865116),(1302,8855464076159572877366),(1303,508960090381426720),(1304,360328107062009881),(1305,4169401049959085973529),(1306,563017031214440493),(1307,1031441426817859781),(1309,131957436063918),(1310,454914145604223049),(1311,130300517498972),(1314,454899300452180009),(1315,4612140932572992053300),(1316,633901471333153050184327233708),(1317,454910296508121096),(1318,1044961021926613044),(1319,67077793251375),(1320,307043285955912527111399260236),(1321,1121528813736173783),(1323,1744497695367796120408100035559442),(1324,328801260268757017),(1325,302088200883787143912926838834),(1326,277332120254906584634660798468),(1327,60480052191273),(1331,1153060604707446836),(1332,328789163828887577),(1333,68723168157741),(1334,508960089106333704),(1335,8892371100951109099721),(1336,508960089106333764),(1337,37783101092859337825787910),(1338,8523296573793340145704),(1339,463918594066292761),(1340,217709342736460),(1342,125352715100269),(1346,4612235519709502054408),(1347,8892375605649576943782),(1349,105559626096665),(1351,900799097895395409),(1352,4575080794195117875246),(1354,30239120154649),(1356,1753185),(1357,328793011515498503),(1361,139103053717710),(1362,120960574341252),(1364,8523364150336397279385),(1366,328785314934104086),(1368,14430027955),(1369,135254360342551),(1370,7858875980883054469161),(1371,125908847075461),(1372,3726571094801937383449),(1373,9224480046622218576019),(1374,131945757810729),(1376,1294433),(1377,905310946544763025),(1379,1108003719927292057),(1380,563017030140862524),(1381,33854018585804027250196524),(1382,116556621946973),(1383,135254360367254),(1387,1040437629077045423),(1388,14430150852),(1389,3542193746401441775692),(1390,495452589698629654),(1392,125906027847732),(1393,30829748465705265861550086),(1394,140752589529248),(1396,139104932864084),(1397,15235055668),(1399,136904298913985),(1400,138551150108725),(1401,118210789040275),(1402,118209782145156),(1405,6936714392293739864089),(1406,117661972742198),(1408,901179),(1409,1121531563320606913),(1412,4095641104608263618604),(1414,8560329707621518287023),(1417,495452588557656105),(1419,106115556671540),(1421,62129320009773),(1423,8389353532),(1424,11006279731),(1425,1153054010859184288),(1427,4990062091780815136696132941717512),(1429,138549069316183),(1431,14295793757),(1432,1153027618150424628),(1433,684609272277377065),(1434,508946894630821896),(1436,136905372737719),(1438,1153027620096696465),(1439,1819489987478298665),(1440,441397847553171511),(1441,508960088569225247),(1442,1040435979809603759),(1443,109408319979558),(1448,9445872513900143747260),(1449,8412620619003460763700),(1450,463918595878494230),(1452,609131486839352852615627350041),(1456,8855121755854621450264),(1457,8892371100950437871782),(1462,222854899623069649558040739865),(1463,8523364151435908800644),(1464,135802303840308),(1472,508942496047636512),(1473,4612140935321771122740),(1474,1157548814124654728),(1477,56631627399206),(1478,1139533859148005463),(1480,1139540462862303355),(1482,16577232948),(1483,136904298733751),(1484,8301899624913335484446),(1486,8892371098750474584199),(1487,563017029805154349),(1488,9445746381770133438623),(1490,139103322153170),(1493,8560320698774203703348),(1494,212949263467218826628199448582),(1496,508942495712010265),(1497,463926289976598566),(1498,1139543212379906212),(1499,9298185943824139460677),(1502,140754200363223),(1503,16712007895),(1504,136905372737737),(1506,247725470047789063),(1507,4021822604766240997454),(1509,14647106647829904506884),(1511,3173222816886496149528),(1512,1139537705760907317),(1513,1153054010859290831),(1514,454896551270432809),(1516,218258762801158),(1517,4612194980714644938793),(1518,67077793480751),(1521,12012937238),(1522,4169401060404647960601),(1523,127008023158982),(1524,3136320334185749331972),(1525,508960089106317320),(1526,1035942826683719814),(1527,139100905013300),(1528,131945757745184),(1529,14832607357),(1530,436889300592959505),(1531,47832447107097),(1533,31131979875570177766735876),(1535,8412152194057900466201),(1536,15906611325),(1537,463918595274367001),(1539,98531513046213137300832328),(1540,1787959290313760772),(1542,508963389520142377),(1543,9445602263833748308143),(1544,1837530776884428881),(1546,378330957209452548),(1547,14161313844),(1548,15905824860),(1549,117661972824128),(1551,495452590638030889),(1552,12684107808),(1553,68726725025851),(1554,4575067281746565644332),(1555,5302198340),(1556,26575904844),(1558,122407281429725955374882841),(1559,7932969247040450379935),(1560,25993897505195122300600324),(1561,968389382095954055),(1562,30239925477401),(1563,27808430148951558582378502),(1564,15089819488501457166344),(1565,118211795820677),(1566,15089819488502061203481),(1567,968361341193601156),(1568,2361457992901419450412),(1569,127008022716548),(1570,5838921747),(1571,3691192339),(1574,2535603291982183741980529763196974),(1575,53331616145476),(1576,27203967239142594794635270),(1577,224855832338438),(1578,118210788843673),(1579,6107603012),(1580,13221855373),(1581,56629546901545),(1582,4575211414528975290444),(1584,8187682863),(1585,8254840870),(1586,118210855485512),(1587,68725651234869),(1589,15089684372816524361732),(1590,9076843046387409870887),(1591,3726625152843020312601),(1593,222656809082886),(1595,56631426146377),(1597,508942494772486169),(1598,14647097623035846582297),(1599,2515268884362967553689804870402126),(1600,68727060865084),(1601,77380587593334830742864048),(1603,30239925461017),(1604,127008023060630),(1605,1139540462862303419),(1607,53330676416537),(1608,118211795673247),(1609,7583948848),(1610,4612172462718185971765),(1611,490921499461754888),(1612,9445818463005818880122),(1613,378330957544996868),(1614,33853465129440271045066768),(1616,37480832969667857997201452),(1618,3691388975),(1619,1071983720276877513),(1620,1013423726283399303),(1621,67625804152854),(1623,59380406231045),(1624,68726255427661),(1625,139104933036128),(1626,127008023134409),(1627,68725651284027),(1628,981902929958609095),(1631,8560329699925942526005),(1632,2662705),(1633,59380540940324),(1634,55531578957860),(1636,6913015887),(1637,3579010654109580845060),(1638,1031430430359019572),(1639,1085494519158644788),(1641,626464460962995461239009255583),(1642,59380540940356),(1643,97926681115942210632744964),(1644,58035007166108944424239156),(1645,120960709206212),(1646,68723839295520),(1647,1769964133593341970),(1648,76171182117838041390915780),(1650,1040449725718405270),(1651,3800358072196287201305),(1652,127008022667396),(1654,6936430685860395556916),(1655,1153045214296334496),(1656,216057591832582),(1660,55531042119757),(1661,14429634631),(1662,118204412649513),(1664,45633423810585),(1665,127008023158985),(1666,8560329699926614810760),(1667,70126110248358183530209478),(1669,1026937827123331204),(1670,1837521980522930254),(1671,138553499295951),(1672,9445872508951535780027),(1674,563012082606972981),(1676,27179884620),(1677,436895898267099168),(1678,126447528517671),(1680,1108003719927685321),(1681,1108003719927218247),(1682,118210453299353),(1683,4612118413475410706462),(1684,247722171512832004),(1685,70126110207819738898301060),(1686,33854018585793031328595999),(1688,292766964819337257),(1689,463901000940642329),(1690,70126110207823587592184006),(1691,100066162122806),(1692,5302198280),(1693,463901001410486308),(1694,56628540227631),(1695,463924641380319239),(1696,8389533799),(1698,2089231806845254059076751080964100),(1699,563003284903239712),(1700,127008022642820),(1701,126454441230433),(1703,56631426162767),(1705,1040449721691422852),(1706,309519165997400627436425879556),(1707,563017030878896181),(1709,87971601784964),(1710,136905372795073),(1711,1108003719927185540),(1712,120960574595205),(1715,37782732234540157550034975),(1717,140752588611617),(1719,139104932864183),(1720,139103322153156),(1721,9445872513900143747292),(1723,118209782218905),(1726,1026937826451808388),(1727,87971199066245),(1729,139104933036273),(1732,508960090381033489),(1733,135254359851155),(1735,37782658352987170354176022),(1736,87421443252359),(1739,35736879620113),(1740,10738671751),(1741,61026586763311),(1743,12483657775),(1746,1085497268072390820),(1747,1153058410315260133),(1748,7858875987482875699241),(1749,100615985488004),(1750,1108003720128938134),(1751,995411522904301641),(1754,139104932782273),(1756,1031448024424554697),(1758,508946894630887441),(1763,110511657312409),(1767,37783101318059662709833774),(1769,4612194980714980483113),(1770,9445746381770133381279),(1774,1153054010859290825),(1775,9445818456959310045329),(1776,9335137992517052792977),(1779,8781695141208057897161),(1780,35737349382161),(1783,3579051198604076458009),(1789,123708011389078),(1791,30240126787609),(1794,35736879628305),(1796,125909182619853),(1797,135254360342663),(1798,118211392774279),(1800,136903627808903),(1802,9335137996365948010660),(1803,8560302679977648242821),(1804,84023517550922874994491410),(1805,1139528917520589001),(1812,35738154688537),(1813,125908847075529),(1821,47832447229977),(1822,15101288661),(1823,1135039063399170237),(1827,1040449724912705683),(1830,123709756727509),(1831,118210788794503),(1833,14429773959),(1835,1031445275377049801),(1836,135254628819094),(1838,8892375602350102446216),(1840,905324141154082951),(1844,59927746158624),(1846,108312164221061),(1847,16712007863),(1848,118211795673241),(1850,136904567234743),(1851,139103322218702),(1852,8560329707622524969126),(1855,71637415128354257066598598),(1856,131957436039345),(1861,192965498683396),(1862,88255274414892394825711620),(1863,10133889077),(1864,563000534513369133),(1868,123709689569481),(1869,309521884936805635531355602950),(1871,14462751817976295047214),(1872,14832083004),(1874,139103322169557),(1878,125908511531209),(1881,27204004159657838140555282),(1882,9445746381771072995481),(1887,30240126918697),(1889,37782363340203724858834988),(1890,117106310848599),(1896,9335137996365679403184),(1898,56628540252201),(1900,463893304023654407),(1903,77380144830927622167199917),(1905,47833453633555),(1906,463918595274121235),(1907,33539064520742),(1909,495452590436966473),(1910,553996086185402441),(1911,14631419981),(1912,1153054010859233440),(1913,2535548814156867580247910194921476),(1915,563017029335531597),(1918,118208238657683),(1920,9187564039926906609817),(1921,14429528199),(1923,860291444891828382),(1924,127008291610825),(1925,7382425622),(1926,508967235126427693),(1927,391854952915779628),(1930,391848903789715464),(1932,139104932995287),(1934,9482747966750479745108),(1936,1035927981531652233),(1937,29017540472036821920129047),(1938,62128917061649),(1943,508963386433019926),(1947,136902150586440),(1948,14227513369),(1950,3542193746401240399948),(1952,7584186447),(1953,100615582384215),(1956,234200376306352132),(1958,13503521126143398363185),(1961,508929300431577105),(1962,508967238280945737),(1964,1022421581635739802),(1966,963883583378350217),(1967,454892702644117512),(1970,9076870068535266394247),(1971,139104932602039),(1973,328779816906178577),(1976,1085494519158907076),(1979,1071983719337213991),(1980,136904567349449),(1983,463901001410486280),(1984,109408991109221),(1987,968389381894627487),(1988,1044962112981884953),(1989,1787969185918369801),(1990,103912238358629),(1991,126457260597391),(1993,968374535937269896),(1994,35737349382169),(1996,11878801468),(1997,47833453879321),(1999,139101174472756),(2000,62126769299473),(2001,56630687752233),(2003,55531914371117),(2004,968361891486441608),(2007,436890946504802308),(2013,68726725238869),(2015,328789163828871193),(2016,807167736395659413863899660294),(2017,98531217821736868141146180),(2020,387355753012904012),(2021,508963389520404553),(2025,123709487833241),(2027,255033179546553315131432206361),(2028,17531453733450004876681220),(2030,88255311515560969450618884),(2032,68723436593188),(2033,277317913642401565425711497232),(2034,378340305340129286),(2035,30226244885681618611650564),(2036,118209782268051),(2038,563005484866117705),(2039,454899299512557576),(2040,454917444138770437),(2041,2089231806845254059076751081005060),(2042,123707340349593),(2043,436891499951816712),(2044,3726683708984293662752),(2047,360328106927792153),(2048,14646962515047495122948),(2050,62126769537065),(2051,8389492827),(2052,68726724976693),(2056,68727060570157),(2057,62129789599789),(2058,2292135137996457094706871322853380),(2059,139101174423604),(2060,7584145467),(2062,127008023158934),(2063,3099287214106366590982),(2064,968380033428299912),(2065,67627347927078),(2066,4575080794195117850668),(2068,56630687752199),(2071,53330676359185),(2072,64987548150027427373047942),(2075,62126769250321),(2076,319784162456428548),(2080,37936372719621),(2081,47834259382294),(2082,67077122088999),(2083,123616465476733266517180420),(2084,8560329705974398378119),(2085,32989308706842),(2086,9335137999114390503520),(2087,74357793388417197140197542),(2088,9335137994716411928752),(2089,88859811120683203371794438),(2092,68725584339004),(2096,1819484489450373164),(2097,1040449725516685447),(2098,1085498917339480236),(2100,4501505510174121058354),(2102,100062470774825),(2109,9076667379610442629270),(2110,3221561349),(2112,1013398437112299536),(2115,19647295310230786880356356),(2122,123314603001751481291939888),(2126,132506252427473),(2129,1819516376227160096),(2131,1783494178157273166),(2134,139104932864215),(2136,139104932864213),(2138,1157564208629153856),(2139,37480722248671019093499948),(2142,1080920542196195369),(2143,69520650935115272243953680),(2148,292756517445353489),(2153,1783455692431409196),(2154,139104932864054),(2155,123705729687684),(2159,1736791),(2166,62127776047141),(2168,8560302672830822645896),(2169,103908211154969),(2170,123158187925568),(2179,12885393440),(2181,100066162040886),(2184,454896551404675113),(2186,463901001544704022),(2188,3800421122591875735577),(2190,711652309847171095),(2195,887268506998317097),(2197,3800484190580187258921),(2199,851278742642139177),(2200,35737282355232),(2201,86867928686625),(2207,141304224686144),(2208,4169419077551936315397),(2209,279801652587471652243129090089),(2215,224853684854790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e26007812d0a3d 0x2312418ced511c5 0xa447188310e46 0x3b5428348318092) (w 0x20c43a985069103 0x33bc62a496790ea 0x22040ad496d834a 0x27b443f488190fa)) (q (w 0x20c444090d51333 0x21f4056815b12ce 0x55a418c87b050e 0x15dc54788890342) (w 0x35bc4f688f88343 0x4bc4c681a111de 0xa44798ed5118e 0x23d402488d90576))) (q (q (w 0xa1c056815b1062 0x1afc1d740ad90fa 0x6862ff885a82b7 0x1afc6908aa3133d) (w 0x56c05643af89e6 0x3b5443c45ff90fa 0x307c07788fe9063 0xebc43d85070caa)) (q (w 0x21fc35f86d30c16 0x2b443e8029113e 0x3ab404148818bfe 0x21ec43e8f390052) (w 0x227c44085ff015a 0x20e2ff887d0052 0x3d9c4948f79116d 0x220601488e311a2)))) (q (q (q (w 0x248c4678f6711c1 0x2fe21d80be913f 0xf8405f8f810889 0x1b4c006800f0e12) (w 0x1afc1d788d71866 0x3de444f84f310f6 0x23247b388da817f 0x220405f80ef120e)) (q (w 0x3de41c540bf90f6 0x2fe05f83af90f6 0x3d9c4318f790341 0x144c2118851109e) (w 0x2fe43d8881017e 0x21fc46287791199 0xebc05f894f1326 0x2b443e82870106))) (q (q (w 0x113c38e40838bfe 0x7e43cd87cf08a6 0x29143008a2103e6 0x17fc599887a817f) (w 0x7421a41a18106 0x21e443b80e51426 0x17fc0418f790052 0x218a1d7c87d015a)) (q (w 0xa442e85ef052e 0xf865ec879c852f 0x180451081f303f2 0x215414b885b148a) (w 0xebc42e8859007e 0x17fc04180290576 0x21ec0d0887d015a 0x4bc34d887a8107))))) (q (q (q (q (w 0x3de447090bd118a 0x1240ad81470ace 0x141c73a906c8343 0x7e643e80ad02b6) (w 0xaec21180bf119d 0x1a6a05fced50a26 0x141c05f82978252 0x34da05fc1a102b6)) (q (w 0x141c76a80bf0e46 0x110c43f40bf82b6 0x3b5446788cd1ba6 0x2fc0ad81a10a0e) (w 0x21f4056808303f2 0xd6c659887e875f 0xebc6bb81851702 0x6840ad86bf017e))) (q (q (w 0x21f4056808303f2 0x21f416a808390f6 0x90c790824a815b 0x211c3398066817f) (w 0x141c056808310ee 0x19e041887d0c0a 0x1814056866d10d5 0x19e033808310fa)) (q (w 0x20c03387211779 0x20a033c86d10fa 0x2662056c87d1e32 0x3b6439e41a1850e) (w 0x19c05681a083f3 0x108c79b886c80cf 0x21f40418673015b 0x184443f41a180ce)))) (q (q (q (w 0xa1c0d089ed075f 0x19e43e808300ce 0x26620d0c42f1251 0x10be26786bf1b06) (w 0x19a21ac1a111a1 0xa1c43e8083085e 0x954335804c80cf 0x1b14108904f0bce)) (q (w 0x26ba026c5ab053e 0xe041638b450976 0x107c2d58413209e 0xaaa041c6c50422) (w 0xa7c2f342878b56 0x36aa155c5ab0422 0x2f1c3794381810a 0x96a209c6d91292))) (q (q (w 0x23b4812442f85a6 0xccc46a85348877 0x110e36283f50422 0x9d2090c1210c91) (w 0xf741f181dd21e2 0x9d6235863e83bb 0x2c2222c9f30a15 0x193a058c1270706)) (q (w 0x113e12585c905a6 0x21d4229c0671531 0x2394024885e88d7 0x6bc043815c8977) (w 0x133e1b3886a835f 0x11ac43e821f10fd 0x21f40148478843f 0x20fa10fc87b043e)))))) (q (q (q (q (q (w 0x30a432089b30f8e 0x7a625781e90ada 0x1ee042807b001d 0x2342042c06710e5) (w 0x141e01488e3172e 0x14488e8049110d 0x213a028c2ed222a 0x87a024c049172e)) (q (w 0x3852285c87d0da2 0x35ca29acd730d5e 0x1c7c235425384a6 0x11ae43e821f0a16) (w 0xa4042820310f1 0x2312101c46b10fa 0x80c79b88e32232 0x87c339887d0052))) (q (q (w 0x23ca285c46b010a 0x21f4014843512f2 0x3941f84435843e 0x3b5446643f18386) (w 0x2f0471d88c68bdf 0x80c22984350bde 0x87c042846b0a16 0x2e5c43a420390fa)) (q (w 0x21b443e84530406 0x80c3608da6886b 0x21dc10f887d0e26 0x10d4212846b07e2) (w 0x61477888748407 0x21f410f87130406 0x104a101c0850ae2 0xfc61ad85790afe)))) (q (q (q (w 0x15c427f820310fe 0x3bc2101c085086a 0x80c43844258352 0x245a042c08500de) (w 0x3a101c0290a0e 0xa40d044359afa 0x87a0d0ced510fa 0x11ae43e8875096a)) (q (w 0x19c43a882f10fd 0x6940d588508a0f 0x21cc2b380511de2 0x21f438f8067010a) (w 0x14637581a1043e 0x216a0d0c9931189 0x1b043668605156a 0x1240d0835b109e))) (q (q (w 0x21f4042821f0e3e 0x264c780910a8093 0x21cc28380510092 0x11ac43e821f0e3e) (w 0x21c4033845310ea 0x126033887300de 0x20ac02981330149 0x2fac38a8a050182)) (q (w 0x21942e583bf17ea 0x21e42bb829f0b56 0x13cc211887b10da 0x21d432b887a80a3) (w 0x1f743524067908e 0x29601e8cd6810b 0x6861768d9b04f1 0x15242a08f410fad))))) (q (q (q (q (w 0xd5c51586250f42 0x19548098d44843f 0x6c69e84af1396 0x9e617680e5140e) (w 0x25140af8c090ee1 0x15dc370833d0ada 0xbb40728a070036 0x9e613c887a88a7)) (q (w 0x7a425789cb0875 0x34620f4c2ed1a7a 0x3fdc614443b8a12 0x7a443d446b9812) (w 0x23ea0f4c27909fe 0x300c0f489ab02f2 0x10a43a241e98846 0x3ac0728a9b0e7a))) (q (q (w 0xbb40f48d3d032a 0x3514133891e83d3 0xbb4503801b01ca 0x9e61308f0c84cf) (w 0x211c03381e910e9 0x64c160909480cf 0x3947c58ff717d6 0x1e942b685750fae)) (q (w 0x1e743d087a30e76 0x24f4160868083d3 0x12bc7e18c310b6a 0x1ebc39a87cf0f4e) (w 0x141e07283110036 0x16a4352852f09e1 0x1fca0e7c1cf0f06 0x1a0435282c10a5e)))) (q (q (q (w 0x24f41e185b50b66 0x16c5f584330076 0x3940e785770a0e 0xbbc07783110036) (w 0x15c425781e90dc2 0x12ac22841cf8aea 0xc4400d87410f5e 0x16d485b44ab81ca)) (q (w 0xc44255805b17d6 0x15b42ba869d0db2 0x73c32e8a4f1eaa 0x1b1415541cf895e) (w 0x21e443b886b0557 0x13c431485b889e3 0x194c87683110d42 0x73e25781cf2026))) (q (q (w 0x18e031801f17d5 0x3e2c34087a90581 0x24d47fb846700d2 0x1a02283c4af145e) (w 0x1eb435282c10b5e 0x2fac1e187d71f92 0x141c0a6819309e2 0x15c481286e10ada)) (q (w 0x39407784af11da 0x197432981cf0616 0x2a144c742c18cb6 0xd5c20c8f8b0ada) (w 0x197432d82c10db2 0x39425781cf11da 0x1f342328fc28583 0x1ee43de85751a32))))))) (q (q (q (q (q (q (w 0x12bc476857106c6 0xb047aa8b0112e6 0x19e033887b039e 0x3f0a026c1c50099) (w 0x25ec2ba87d308c6 0x12bc5f285712146 0x19e033887b032a 0x7161fe805b0865)) (q (w 0xbbc2ba856d0955 0x1954809844b03d2 0x40920e7c4af038a 0x404c0e78b011a82) (w 0x21ec25786550896 0x3d54233897a839f 0x21ec0ca865517ca 0x211c43a8067039e))) (q (q (w 0x1b42358aac80cf 0xdcc4aa83ba839f 0xc920f4cb3d06d6 0x21c4279852501f2) (w 0x28cc1f9858d02f6 0x1b0c00981cf05da 0x21cc024884d10f2 0x19c43f8049109a)) (q (w 0xb06229839a82f7 0xb0420c80ef0289 0x5ec36c8a8509da 0x1b45f58013039e) (w 0x4e43580670332 0x3bc2b6857518b9 0x5160368a2f1fee 0x12402ec05d10e1)))) (q (q (q (w 0x1f041b982d882f7 0x219441583830276 0x64c0c2857710f2 0x12413e8873028a) (w 0x516009806710fe 0x15b424480eb0451 0x1b641e08a85090e 0x28cc009831f028a)) (q (w 0x124033806d17d6 0x3ac0e7401390da 0x4e009887a828b 0x4c0ca8abd130d) (w 0x2c044c7401380ce 0x404c232856d04fb 0x4545f586551eaa 0x28cc1fb806d095e))) (q (q (w 0x21d443d80670026 0x1cf4052822c8027 0x1bd43d0830f0f92 0x4c423406798ce) (w 0x3f0c1a587d48027 0x4561ff8928814b 0x319a16cc28110fd 0x3a9443f430b965e)) (q (w 0x241a1b5c01306c7 0xdac79c437381de 0xe6e267887e86d7 0xdac43943bb90da) (w 0xf0637c88dc86d7 0x21921bbc3771e71 0x21e21fbc86b1922 0x39344cf8559139a))))) (q (q (q (q (w 0x112e79c83ff89e6 0x4a231c2ed1869 0xc34295444b8896 0x335c01e854d045a) (w 0x1f1c3f087390ff2 0x394036879d0f42 0xbbc0b9833c88d7 0x19a0b9c6d906ae)) (q (w 0x1b4542834d08d6 0x112c439446b81ca 0x12261b18f388897 0x21c2255c8af120d) (w 0xf0448944cf9d4a 0x112c6a0836a8783 0x112e1fe85e086d7 0x13b61e08ea50955))) (q (q (w 0x13c602485cd06d5 0xecc18082c7085d 0x67a180c383065e 0x52c2cb432f88aa) (w 0x3f2c0848add229e 0x1bc27883f90caa 0x10c2217c0eb06d6 0x2a141148a791796)) (q (w 0x18ac5ee445580de 0x3e2c5398a790f3a 0x16e36c834d00b6 0x16c54288ad08a9) (w 0x15fc36c806f0af2 0xbbc3f8852a80b7 0x19c22a846b185a 0x15fc07280eb00de)))) (q (q (q (w 0x1b4542878d069a 0x401c626446b8db2 0x1e34542846b0c4a 0x394075805b00da) (w 0x4c2c4857f0db2 0x1152009c36b085e 0x3f2c2bc8509002e 0xfe403786d90afe)) (q (w 0x16e4558cd6802f 0x39421780170025 0x16a009c36b01d6 0x4c43d40178296) (w 0x16e502800e8027 0x3a6a0a5c1cb12e5 0x8bc187830d03e2 0x1b4630857f1f7e))) (q (q (w 0x204a0f8c6d901ca 0x402431a8467185a 0x3ac03680670296 0x19e0f886d901ca) (w 0x70c4f08fe11e1d 0x1b40f8847300ce 0x319c748884a80cf 0x3ac8238f3d0d46)) (q (w 0x15fc2bc850908a2 0x211a0f8cee507f2 0x12a479140138026 0x6844618c930dbe) (w 0x337a0d0cca50f1a 0xe640b880d30a66 0x8141a9904b0f22 0x182431781a112c2)))))) (q (q (q (q (q (w 0x34e1768323064a 0x161c254834b1005 0x5c66138c570ffa 0x270c277857914b5) (w 0x279c503862b0382 0x3d20d0c6d905da 0x2f6c0d040f5861e 0x3c3a07ac57f01ea)) (q (w 0xd3415a8a850f1a 0x12c40b141a18db2 0x13cc36181638326 0x706034887310ea) (w 0x21fc432871b03d1 0x21e46ff81c11056 0x117c43a41c18026 0x70602481c110da))) (q (q (w 0x3bc47e89ab11f5 0x70643584230382 0x1c9411f88bf1131 0xad61b1887283d3) (w 0x81a0e0c4090382 0x90c01190490d6e 0x8441fa82e1092e 0x10c2103c86d0047)) (q (w 0x30a2186c14f0d2a 0x294253830d1f16 0x3940be83bf189e 0x21d418f819501d6) (w 0x84454384f3040e 0x15dc43a40a587ea 0x21fc43c80a502fb 0x21d2052c1c10026)))) (q (q (q (w 0x21cc21180a51356 0xd12052c8730912 0x1220e0c7190bee 0x1734052434585b2) (w 0xfcc5b140a58092 0xefc1168a5903da 0x18ec5da877d0376 0xedc432434b80da)) (q (w 0x52419c8a9086c7 0xd8c47091111ebe 0x1b40a280fd030a 0x21d44358dff1d7e) (w 0xd1a07ec0a50026 0x39455c806d01d6 0x44bc59e41458386 0x1c6c432882b185e))) (q (q (w 0x5140c581931516 0xd2c43b8ab903da 0x3f443a831f0026 0x21e405280130696) (w 0x173443f837710e6 0x198c4b940a58092 0x33c440b40fd8aea 0x1b6417b80fd1536)) (q (w 0x19cc052887508c6 0x3acc50e40fd8026 0xd7c31989e6828b 0x3f607e886a8317) (w 0x98c43c820710e5 0x8c27c88de840f 0x3f410389171212 0x52a011c0a50026))))) (q (q (q (q (w 0x11cc0e183431fc2 0x1d2c11740fd80da 0x319a103c6d918c2 0x81c239814b044e) (w 0x188c6d2422780da 0x24547f090090376 0x81c23980fd0296 0x19cc113891700da)) (q (w 0x8c113887481fb 0x8e05280130ce6 0x8c43983ff0811 0x8c71d886a8047) (w 0x89e1368022840f 0x8441218dd510c9 0x1c94170887907ea 0x319a1a1c58310da))) (q (q (w 0x89a1a3d009178e 0x4c01182070686 0x16240378066840f 0x8c052820701fa) (w 0xfc2011c0130ce6 0x13e4011406780de 0x1a40b14023814a 0x2a8c129867080d3)) (q (w 0x18ec34786970922 0x3947d740a58762 0x169c69f80eb1ff2 0x29443b846305da) (w 0xb842e8887f0e36 0x4c21189ab10da 0x29643a88730046 0xb8438d83b510d5)))) (q (q (q (w 0x4c432887310fe 0x58e1d888b081fb 0x5f405280fd10d9 0x8fc0f48372814b) (w 0x294009839b1bfe 0xd5c22940a590da 0x7a61768fd681fb 0x1e8439e83fd0875)) (q (w 0x351c4e280aa840f 0x5144cb40ab894e 0x3f848048c670a82 0x8a440a414585de) (w 0x5fc2a0864114f2 0x3ac07785750316 0x81c36c80ab01ca 0x3bc2ba883b028a))) (q (q (w 0x1b6405580e501d6 0x19cc01180a50157 0x120c25e41458026 0xff40e28f6b0a12) (w 0x1e743f4873d01f6 0xd1a0bfc83b0f42 0x81e1ab8b1f0b0a 0x349a0a2c14510e9)) (q (w 0x319c82584670a66 0x3946a283572012 0x34f45358dff01d6 0x288a113c58905da) (w 0x5fc7b5825d01f2 0x6cc43582071056 0x3944388ef1033a 0x1c9411380ef01d6)))))))) (q (q (q (q (q (q (q (w 0x19cc0a2858910e6 0x29437580230026 0xd3c64740a590da 0x8d43d5887e828b) (w 0xdf466b417f8a62 0x1f2439e8f8b07fa 0xd4c21482278f3a 0x39407580ef0e8a)) (q (w 0x6542618145032a 0x18bc84386fe828b 0x3ac1768d3d064a 0xff466b422981ca) (w 0x94e3e4873d047f 0x1b8419e853302bd 0x1e9c3b7879b05de 0x12f212ec3970586))) (q (q (w 0x10c466b83c30aca 0x1fa439e83fd038a 0xd3c12e41c58f92 0x3941cc8191072e) (w 0x89e11387a084bb 0xd0e113834f0739 0x31dc0ff8e8b0b0d 0x1c4434c86df2046)) (q (w 0x5340e284290cc2 0x9741a983430322 0x51407280eb01de 0x7161a98342828b) (w 0x3bc0a281891c52 0x21c20a2c0e501d6 0xd64714887307ee 0x2940778229028a)))) (q (q (q (w 0x29600986730046 0x3fca0a2c3f70811 0x246a0ffc2ed1a7a 0x3b14255425d971a) (w 0x15c40f8804904ba 0x58446b425d80de 0x7160e2839882c3 0x330c351801716a9)) (q (w 0x39a41cf825f0622 0x3ac77281c506b2 0x1d620e2c3f900de 0x53421884330afe) (w 0x9742b881c50322 0x2941fc86730af2 0x28c2052c0230026 0x3304162414d8b1e))) (q (q (w 0x12c4256837d0ebe 0x15dc49a8c31061a 0x1b43488aad1fee 0x20020e2c5751daa) (w 0x175c042425d97f6 0x1c3d382c5045e 0xbbc07783fd19e2 0x394348825d0dc2)) (q (w 0x53412ec06d01d6 0x3bc05581c50326 0x41a2055c0e501d6 0xff40038b010fba) (w 0x1a4a003c6e105de 0x13b41528653209a 0x12b4225837d216a 0x1b40a78c3107d2))))) (q (q (q (q (w 0x4048a784f4829b 0x296424e845d029a 0x53c11380071462 0x1a4407280eb01de) (w 0x19cc0558ed500da 0x1e8455c8252800f 0x3ac077806d17f6 0x13b443a414d81ca)) (q (w 0x1d6452c41c587d2 0x9742be85851462 0x3bc00381c5030e 0x1e76a86730156) (w 0x204c39887c9047d 0x319c5ea8635101e 0x534177800706ae 0x39407580ef0ce6))) (q (q (w 0x335a003c06d0d22 0xc443e5869d208a 0x8b46618261229e 0x6f464b8fbf1db2) (w 0x1b407580ef000e 0x161c4bb815e800f 0x1d1419e865f0a66 0xbbc3708b011c52)) (q (w 0xac47df40ab86a6 0x1c055814d037a 0x4c072806d0d22 0x2da003c0a50046) (w 0x124037857103e2 0x1e4238023000e 0x4e4a28811086d 0x8e1ac840d072d)))) (q (q (q (w 0xbb47f082470649 0x18bc0098224814b 0x4e1ad8945140e 0x1b1c09a830320f5) (w 0x4d62d388668157 0x1a642e2848b1dd5 0x43c7488059038e 0xd7c1769029140e)) (q (w 0x43c6558058821f 0x288202cc3f905da 0x43e36c8c610e96 0x265c0358691131d) (w 0x212a0a6c509097e 0x15c40a681c31fc2 0x1bc2bc857f0a12 0x1ac25f414d87f2))) (q (q (w 0x53409a84730ae2 0x1bc2bc857f0a12 0x16c4188406b87f2 0x5361e08908826b) (w 0x34120c3c4ab11f9 0x107c78481bd9d32 0x21cc681886e838b 0x71e2048879000e)) (q (w 0x240a0f8c0ef030d 0x2322113c8f5007e 0x3fa403d423f9052 0x8fc47f424783aa) (w 0x1242e681c6847f 0x9761c3888284a7 0xb160c491310e99 0x2c0413382790a05)))))) (q (q (q (q (q (w 0x99e1768d3d0caa 0x7240f4830f08a5 0x34f42d38d3f087e 0x21ec04e887705da) (w 0x2b020e4c86f04ce 0x724133c86b1922 0x21cc204800704a6 0x7fa0e4c049109a)) (q (w 0x2514011839906a6 0x724133819501d6 0x1220e4c40904a6 0x7260e483370502) (w 0x7fe46c88a511dd 0x12aa0f8c1f107ce 0x102c0a6806f019e 0x7c602481f1029b))) (q (q (w 0x7ce33081f30d0d 0x2452114c22903e1 0x133c133c8ef0c36 0x27041e985b884f3) (w 0x169c214830f0f92 0xa0471481448503 0x7c4114827901d6 0x51600382530392)) (q (w 0x301c2c387d10ffd 0x1a6436f85db090e 0x19841a787111f2a 0x8a407781448453) (w 0x1c0e481f10a26 0x5dc024414584a6 0x21c20a2c14501de 0x51443f4177807e)))) (q (q (q (w 0x8cc2b18a24828b 0x71a0e4c9730ada 0x34f40f441c78ae2 0x7a607e8a6b05da) (w 0x169c19689ad1b59 0x21dc09d86c70706 0x21cc435886510da 0x7a46a0887b013a)) (q (w 0x1c0a281c710de 0x51413184090aee 0x6ac2a941c78ae2 0x7c670b8c4283d3) (w 0x8a646580831215 0x94e46d847b1115 0x245c4848d0311f9 0x103c0f8888a84c7))) (q (q (w 0x107c439803f1e12 0x1c437826310f2 0x94a131c0ef038e 0x9e643a886f007e) (w 0x512133c03f04cd 0x21ca131c2631a82 0x3bc131887b04f2 0x752131c1c7000e)) (q (w 0xe0c26e80830702 0x237c44788cd0107 0x23c20eac91711de 0x1b1402683011f1a) (w 0x1e7c53a88c70356 0x13633988f311b2 0x9e646c80e3118d 0xa06071877306f5))))) (q (q (q (q (w 0x23bc0ea841f1f11 0x21aa0eac673122e 0x21b443c88650106 0x98c0ea8e3b009a) (w 0x19cc0038145038e 0x21ec140886c809b 0x38ec041c87504f2 0x98c0e38007009a)) (q (w 0x1fdc08486ce809b 0x15fc36c85790caa 0x27143188cd48213 0x38ec084808283ab) (w 0x5140038263009a 0x39e4123404d838e 0x233420f840f0422 0x245c47788df1212))) (q (q (w 0x426114890c8107 0x17a2114c03f10e5 0x240447d88c9083e 0x91e4b986530452) (w 0x103c70b8af30431 0x21e420f82199e12 0x21b4339810910d6 0x20c43782471a2a)) (q (w 0x1340e381451bfe 0xb844e74109800e 0x232c01f88c8848f 0x21b4071886a84c7) (w 0x1c0848dff0106 0x9e2041c04d038e 0xfc46d41099bfe 0xa0613180e311ba)))) (q (q (q (w 0x21d40848dff01de 0x51400380831a82 0x1342c1804d038e 0x169c1ca852a809b) (w 0x14441df88770826 0x20e29e835b1c56 0x51402681c700cd 0x4261148870809b)) (q (w 0x1c437804d01de 0x21ba026c1c710ea 0x1062077c0070452 0x3bc79c41c78eaa) (w 0x1e840fc814a81df 0x70c087818b1fc2 0x18c468c41f99216 0x43c1bf8fe10f42))) (q (q (w 0x324444882298386 0xc060c5887685df 0x8a61778229119d 0x2740fc88750602) (w 0x39607280eb10f6 0xd345ed87b3043d 0x188c2cf41f98db2 0x3f84804853d0376)) (q (w 0xf7c0e4821f98ce 0xd3448481f91216 0x8a443a41f98db2 0x3941a681f91d5a) (w 0x1f7c88840e58db2 0x71a075c0eb1b1e 0x242207ec2c101fa 0x3afc07580fd04ce))))))) (q (q (q (q (q (q (w 0x3ce40be80e514d6 0x3bc0a28007009a 0x212a072c00710de 0x3f840a585790c62) (w 0x70c087818b06fe 0x233c07188e081d7 0x20a077c87b013a 0xd6c4a484f90afe)) (q (w 0x1bc2c480eb01de 0x28943c68dce8107 0x116429e857908fe 0xf7c6dc8e2b043e) (w 0x20c6d4898310ee 0x21bc86f8e3b0db2 0x1c0a2804d01ca 0x1e42380e504da))) (q (q (w 0x1362798cd3133d 0x20e09d86c70a45 0x396784840f03e1 0x2e7440340eb883e) (w 0x3be128807b1cba 0x155425c84fb1a41 0x206c20e40fd8d86 0x43e22189dd0256)) (q (w 0xa4c24a8875121e 0x1c36282ab1052 0x23474082488257 0x3c704833e828b) (w 0x2304279825b20c6 0x16ac44e840109ee 0x3c1c1de414b8d86 0x3f4c17087251d6a)))) (q (q (q (w 0x17f42c28e9e8317 0x13e443641c392e6 0x1c361889d0316 0x7c627b8ce8838f) (w 0x1c0a581c110fd 0x179c3298b008297 0x27bc31781ed05d2 0x1a1447281c18046)) (q (w 0x1c0a588d31256 0x22ea0a5c6c30b56 0x23429c41f98e4a 0x26f4435421f87ea) (w 0xd447cc4229800e 0x21fc133c1411da2 0x3e420a8e5908b2 0x13e41148945197e))) (q (q (w 0xef2114c3f50d86 0xb84392818b15e2 0x25120c5c007137a 0x1bbc09a42939566) (w 0x13cc46d8a3d192a 0x2364176829309ca 0x1b640c588e1118a 0x87c4de86c30dd6)) (q (w 0x1a144624135800e 0x62c474429391ae 0xb04342886c8583 0x4d61148135000e) (w 0x6f6046841f0379 0x21e4439813510f5 0x3fa4406413590ea 0x1c114c211025e))))) (q (q (q (q (w 0x6f678481bc8583 0x21e4174c2c110d5 0x34c43742ef90e6 0x4d443c81bd05de) (w 0x442069c873000e 0x10644a282ef8022 0x21dc4328c8119d2 0x1b6417b80071fa6)) (q (w 0x3e40ab430185d2 0xa4c43681b1128a 0xb0400380d30602 0x21d443c813510e6) (w 0x4d6307800681a7 0x71e2d581c711c9 0x29ac36c82f70385 0x62c7e988d3112a))) (q (q (w 0x52c37584f9038e 0x1c14f812b0286 0x21e443980d30b5a 0xa7c0e082e88257) (w 0x19120a5c5ab0d86 0x18bc07480f10b8a 0x2194438857d0b0a 0x29ac17b8fd310de)) (q (w 0x21ac00381470db2 0x52c43640e98582 0x34c095867310e6 0x62e342887e8297) (w 0x50c0f880e90296 0x1c439812b01a6 0x2caa069c87510f2 0x21d427c88d71fea)))) (q (q (q (w 0x12406980cf000e 0xb8c6f4829c81d3 0x20444583d1054a 0x2bf422189dd024e) (w 0x1bc28980e91206 0x3a82074c0d3000e 0x2040618d611166 0x110c2f589dd11d2)) (q (w 0x21d402480cf0422 0x2312093c3f5000e 0x1c43a812703f2 0x234c2f588e4824f) (w 0x49e0038875024e 0x8442218121092d 0x240c57e8c1b07ea 0x1bc28980e9024e))) (q (q (w 0x55a074c0d3000e 0x1c0d280ef023e 0x45c405816a81df 0x12406784f91246) (w 0x3bc443411f81a6 0x1422077c00713ea 0xbdc1768f0f0aa2 0x23640528a6b0db2)) (q (w 0x34c003806f028e 0x7e400340a581d2 0x160c07780a48243 0x21d408f812111d2) (w 0x12406980cf01d2 0x2f4443f40a590f6 0x90a077c0d309f2 0x1c944458dd501c2)))))) (q (q (q (q (q (w 0x3bc60d858305c2 0x3a4052890307ea 0x34c43a806f0a26 0x21147d08898814b) (w 0x13e446b81af1fea 0x1c0698875019e 0x6942d040e18092 0x27bc4ef8899093a)) (q (w 0x13e449181170b06 0x1b2c1c8872901c2 0x21d402480cf0ce6 0x2e62070c00701a6) (w 0x356a074c0070bd6 0x22140d881178942 0x3a600380e9118a 0x3a6074816f0f3d))) (q (q (w 0x1e4341411f90ea 0x69408b886c80f3 0x2194070800710ea 0x34c070811f128e) (w 0x34c2898337014a 0x3d745868248814b 0xaac414904f092a 0x16ac14f86c50422)) (q (w 0x13dc86b879e81c3 0x1c0698875014a 0x47e0ab8006822f 0xaac24a810f000d) (w 0x43c0a280e0821f 0x8fc10882ab092a 0xa7c2d6800715fa 0x27d40ee807881c3)))) (q (q (q (w 0x2041254079811a 0x1c946ea8ba104ea 0x747f3410f85c2 0x2a1414e8b3500ae) (w 0x144c0038053010e 0x54a02bc06f0db2 0x43c48180571d1e 0x222c03c88eb188a)) (q (w 0x61c4dd8c1b0b06 0x45c07080ef115e 0x144c05285ad053e 0x34c003887500de) (w 0x14640ac405790f2 0x2b1c4424079825e 0x13cc83180790aee 0x15c00388730d86))) (q (q (w 0x15c402b40798ba2 0x1e603c80878ba2 0xc42052c18f00ad 0x3860038147044a) (w 0x251407c901d0689 0x21b42e884f900f2 0x3be692886480f3 0x174402b857710e6)) (q (w 0x1e60038079010e 0x572087c28b13ed 0x21c43941178346 0x15c45e788fa810f) (w 0x1c0a38c1b014a 0x29603c85d100ae 0x26ac20f840f197d 0x1e42e88057014a))))) (q (q (q (q (w 0x115c0b48f58814b 0x28ec271825b1bce 0xe9c17082d30756 0x6b4061824b041a) (w 0x111c695815d0056 0x103c81089a71a6a 0x50c046841f1c8e 0x1c05280871356)) (q (w 0x1e42e880570b12 0x4a44548104814b 0x26ac0f5886a820b 0x15c03c80a5010e) (w 0xc9203cc0070ba2 0xbb40038147044a 0x3b140244087940e 0x16602c83c4814b))) (q (q (w 0x1c0a388c511b2 0x19e2b8805700ce 0x27bc100880b010d 0x19c08a816111d2) (w 0x12406784ff00f2 0x160c02c888880cf 0x252c0748007028e 0x21d40d884a1023e)) (q (w 0x19c1c8857100ae 0x252c08f4057800e 0x68c2b888750942 0x1c03380571656) (w 0x21b202bc049019e 0x15c402cc4ff07e2 0x19c08b879e80cf 0x2940038057011a)))) (q (q (q (w 0x15c2b88f4280af 0x21fa02bc873000e 0x15c19b4067909a 0x5cc3b087a280af) (w 0xd6c36c839909ea 0x386400189c6810f 0x34f4214879d0e7e 0x18bc070835310f2)) (q (w 0x13fc1768023128a 0x21b400381470aee 0x21ac02b851300f2 0x16fc75288e88007) (w 0x27e466d40a591be 0x6942cd83f3093a 0x21c44240e198aa 0x14f423388c701c2))) (q (q (w 0x355c466894904c6 0x1b64009883b06b6 0x34c27f8007028e 0x21ea043c0570a26) (w 0x171c43a887f0e1e 0x21ac02b851301a6 0x15c00180a5010e 0x21e21b88708007)) (q (w 0xc2bb80570a26 0xc3c1cc40a590d6 0x4344388a5702ea 0x25140018007028e) (w 0x29406982ed1a7a 0xc04380570a26 0x21b443580570a26 0x152c2a18d268007))))))))) (q (q (q (q (q (q (q (q (w 0x15c6928ac0814b 0x21d2070c0070006 0x15c074c0070316 0x44407887d8822f) (w 0x4343528e9b0832 0x18bc2c2857d0baa 0x144c4b989ef064a 0x15c36c82ed1a7a)) (q (w 0x1c0778056821b 0x144c0698117021a 0x21ac00180e100ae 0x21ec26683d88007) (w 0x219443c8297020a 0xc00386c700f2 0x21ea03cc57700ae 0xe6415f83510282))) (q (q (w 0x21fc3f38523073a 0x4bc363887510da 0x1e40468f93030a 0x1e600380570006) (w 0x61403c88b3220d 0x1c001808d1f26 0x39c44d5407980ae 0x15c003800301c3)) (q (w 0x147c6d7887681df 0x11644388b5117a6 0x202c0a08ea50e32 0x6341cc8a1506a2) (w 0x1b1c72c886f1056 0xc02b812f05ba 0x362c324410d800e 0x1c001812f0d8e)))) (q (q (q (w 0x434436411780ae 0x43603c80ef10ea 0xe7441582bf10f5 0x47c34d88e4823f) (w 0x45c7c98185021a 0x1c001812f05ba 0x21d402b851301a6 0x3e4a069c07901de)) (q (w 0x1c00181170df6 0x34c03c80ef00ae 0x34e046815880f3 0x1c02b8003025e) (w 0xc02b800701c2 0x45c7c940e190ea 0xc02b80070362 0x21aa001c0e100f2))) (q (q (w 0x322402bc0031062 0x4a44a28d3680f3 0x1c03c80e181f2 0xd4c1f088fc80f3) (w 0x7d448b8d3119ca 0x27bc75f8ed5026a 0x1e446688df0046 0x38480e40238006)) (q (w 0x12402e8057000e 0x1a011c8750046 0x1d4203cc0231ce2 0x4bc56183d51a32) (w 0x1b1c082845b0006 0x21b40118ac1000e 0x8e43a807902f6 0x1c6cb87e702ad))))) (q (q (q (q (w 0x3a3c43540798006 0x4c203cc86500f2 0x4bc0aa807d00e2 0x365c3f3882b000e) (w 0x8c00380790006 0x1c0118fd310ca 0x3a3c28e402390da 0x10dc4454071881e)) (q (w 0x322203cc5130aee 0x21ac6818079026a 0x8c4fa807980ae 0x171c43c407d800e) (w 0x2342070c07d10f6 0x1f443d80e11a82 0x1e434280031172 0x1c4070c023000e))) (q (q (w 0x233c516912680e3 0xa4c03e869f1552 0x1c011839100e2 0x3847848e990006) (w 0x5f4432407180f2 0x1c0d88d7680f3 0x1c603880790046 0x8a026ce1b0099)) (q (w 0x391c094893112ae 0x1f602b800700e2 0x22a403e87950161 0x1c03881290346) (w 0x1f60bd80718046 0x2c6747901d00ad 0x1f2070c41518a9 0x8c074807d8162)))) (q (q (q (w 0x161408890a681d3 0x2f14077c94512fa 0x23f44478ebf01e2 0x436001899d05da) (w 0x22545e28ebf01dd 0xc078899d05da 0x167429e897c81df 0x1c944328ebf178a)) (q (w 0xbb443880f101de 0x8c0d88003133a 0x2c403e80e9021a 0xbbc3ab40ef800e) (w 0x15f4103894519d2 0x1c4475888b0b0a 0x1f407480570006 0x1f607780070162))) (q (q (w 0x1744289828d086d 0xc03e80ef00ae 0x5bc043405781d2 0x21ac28980b100ae) (w 0x1c738805c80af 0x21d402b80710092 0x15c09780231bf6 0x12416c8023800e)) (q (w 0x176011887280af 0x1c0a3801311b9 0x15c2b880138046 0x1c42b888ca80e3) (w 0x16400940718046 0x4e435807100ae 0x21ea02cc57100b9 0x21d4003807183f2)))))) (q (q (q (q (q (w 0x1dc437407d80b2 0x1dc1e280f480ef 0x36a44ce84ff028e 0x16403e80070006) (w 0x21ac009805700ba 0xf9415484448027 0x684633830b0a7a 0x8c009833680b3)) (q (w 0x35c451b8ba48027 0x1f6136805c80ef 0x174001806b0cdd 0xb4437805706b6) (w 0xc3098877000e 0x15e02b895f00ae 0x16640ae8e61125d 0x1f4038886c80d7))) (q (q (w 0x20aa038c00700ae 0x21dc110879f00b2 0x1ac43780711b52 0x15c03e879905b2) (w 0x4c01180070d96 0x124001805d00de 0xe02e806f10e2 0x18b41d88aeb1c29)) (q (w 0x33f443c40078006 0x1e22011c86b0027 0xb431685ed172a 0x126001862109e6) (w 0x418c20a883d001d 0x195452f40578d86 0x15c011804880b3 0x188443f899f1546)))) (q (q (q (w 0x8e001830509e6 0x21bc43d875310f1 0xac414c873480bb 0x36c08d87650ec6) (w 0xc8c19483fd05e6 0x197c0fb8c5b0cc2 0x8c16c406b94be 0xc01682da80e3)) (q (w 0x2a946548896805b 0x156c3c78077156e 0x1c44398a9910ea 0x2602011c87f0046) (w 0x209c12d80718006 0x333c200889d09b2 0x1de00186c30b56 0x1d1422f90191849))) (q (q (w 0x4054249407d8006 0xca432d8339007a 0xe5c2bc8f9b188e 0xaec83e810b1e16) (w 0x17d46708042807b 0x21e00185ab07be 0xfe40a7801d002d 0x1dea00bc06d1282)) (q (w 0x11d471f844f132a 0xa7c14384f708fa 0xc31686c30b56 0x395c68785548163) (w 0x3e429d40db807e 0x211a074c6551e16 0x3ab443740ef8046 0x3d600182f081e3))))) (q (q (q (q (w 0x1c3c5f7827f0731 0x385435b80f506a2 0x436001862d0762 0x130c508807d10f5) (w 0x45e0ca845f191e 0x212208fc0e910f1 0x8c0868117822e 0x1992090c0ef10fe)) (q (w 0x21ec32a8d3d095e 0x2dc4175806900a2 0x16244368f9f05e2 0x14600184f30c5a) (w 0x237c001862d1135 0x49c047886c824f 0x21fc011810d00a2 0x14609080ef01e2))) (q (q (w 0x21ac086c0030eb9 0x21fc067887300a2 0x33e04e886e80a3 0x16a090cccb1e5d) (w 0x30fa02dc4f307d6 0x6e2093c0a7140a 0x8741478c59018e 0x11c0898bed012a)) (q (w 0x13cc1f58f870302 0x9741c3813b0d8e 0x2aea023c00305f6 0x16940b6848f0dfa) (w 0x177c0c18259051e 0x4e41f98f8f043a 0x336c2ab8aa31f0e 0xe1c12e81ed008e)))) (q (q (q (w 0xbec36384f302ca 0x2194001813b0c76 0x1ae2bb806a808f 0x6545568d1d0bc5) (w 0x6ec10a40958006 0x1c6c7cf876905e2 0x18ec2d6809510da 0x8c02340c78006)) (q (w 0x21fc1a585890846 0x14407880ef0722 0x31c2bb886b10f2 0x14407880ef0696) (w 0x1324419404790fe 0x96c3348c0f0d26 0x2a8c03482f103c2 0x2d443b4870d0d4e))) (q (q (w 0x1c6c50f8f9f1a22 0x44e001863b09e6 0x31c089804710d9 0x3c402880ef0696) (w 0x6545f8404790fe 0x3d542328120818f 0x21ec32a8beb00c6 0xbc2089c06d19ce)) (q (w 0x29c0f280f917c6 0x13cc66d8aa3024e 0xefc1a489550006 0x21944158beb034e) (w 0x1b0c2d5806910f6 0x21b45f7811310f2 0x1b42798577018e 0x2d6443d40698006))))))) (q (q (q (q (q (q (w 0x13cc43586c7014f 0x3bc43f804700d2 0x348a023c05101e2 0xefc02d8a590266) (w 0x21fa028c6c309e6 0x11e16c80471092 0x170a034c0031135 0x185c43e400d801a)) (q (w 0x1d4c42e40c7808e 0x3a9442c40ef8052 0x214c2ee885f01de 0x8c43088511d5a) (w 0x3be063887f008e 0x23d2023c04710f9 0x177475688d913ca 0x13cc35f8a8b014e))) (q (q (w 0x279448c40a78bba 0x29c75288df04fe 0x8c07780470bba 0x11a011c0c710fe) (w 0x8e43f80231b6a 0x18b438c83b10a69 0xdb468840a78006 0x42c413640c78006)) (q (w 0x21fc023802310e6 0x3e7c5b885148047 0x6cc04840478006 0x293412180bf0496) (w 0xec417087251de2 0x124756862d00ee 0x12c0ac40498006 0x9c400780270482)))) (q (q (q (w 0x143417e837907d6 0xc7460b8315104a 0xc31680230dd6 0x3a64021404b908e) (w 0xc1ef83dd1b72 0x24601088468087 0x209a025c0030096 0x418c00780df00ae)) (q (w 0x4c3108ad909e6 0xbc202bc04b10e6 0xc8c11582eb0376 0xd541348acb03de) (w 0x3e8c337876106a2 0x37e00186d912e6 0x38f422c847f0ce6 0x1a02077c0231c12))) (q (q (w 0xe5c06a83551b9e 0x15e432e82bb073a 0x3bc394897301be 0x38f422c847f0dd6) (w 0x8c2b888751c12 0x25241a888a081bf 0x8c262859b0a7a 0x11642c18887034a)) (q (w 0x3be0018e091c7a 0x168411084c71069 0x694077872911ca 0x37c2658583110e) (w 0x21d471e8e0908b2 0x13fc2d680570ae2 0x211c02580230dd6 0x15e00180908097))))) (q (q (q (q (w 0x106c2e5404b8096 0x8c375829f050e 0x25a2048c0030c5a 0x394c5b88241058e) (w 0x37e0018e0b1e06 0xca419281ef20c1 0x6543b089be81df 0x8a089c6d9191e)) (q (w 0xc6c02d41279a82 0x8c089886c8257 0x82c3ed41138096 0xb845268243017e) (w 0x18b418f83b10226 0x17442ba887b0006 0x1dc43c411390ea 0x2c447241318226))) (q (q (w 0x1bac098892508be 0x4c6089804b0046 0x4c448b80771231 0x323a03bc8730226) (w 0x6543b08575137e 0x3f9449e41138db2 0x221a098c00317ea 0xa7c048847d0256)) (q (w 0x117c43c85ab0162 0x18b437585771a82 0x21d400186730046 0x1de025807710e6) (w 0x24c6018f89122d 0x13fc2b889190762 0x7b459083268123 0x18b41d882e10486)))) (q (q (q (w 0x12a049c0030216 0xe62048c0770122 0x654461856b1046 0xf7c1ee85368257) (w 0x4d6001862d10de 0x219441587271661 0x4d449e857321ea 0x42c01186eb0256)) (q (w 0x244339804b00ee 0x243a03bc8750006 0x24627f80cf044e 0x142431190071a4d) (w 0x147435483f30b92 0x4fc07c8873159e 0x18b436c84710ec2 0xec401180910b12))) (q (q (w 0xbac178412b8006 0xd54565828b0646 0x18b4095866f06a2 0x1b64388848b0ec2) (w 0x4ae43d80030046 0x15f42ec8509097d 0x193454a88a70b0a 0x1dc095886c826b)) (q (w 0x2e54567412b8096 0x188400741398006 0x225406f81390266 0x1240588925026a) (w 0x244095887309e6 0x8c37584ff0b5a 0x1624316804b063e 0x23ca024c00300ee)))))) (q (q (q (q (q (w 0x3e244f183290bb2 0x24608586d90e22 0x37e011809d0762 0x37e06f804311e9) (w 0xca417983fb0d55 0x1c4419289e30ec2 0x37c08586d91806 0x21ec049886d0046)) (q (w 0x12603b804b0092 0x401c311828710f1 0x208c32d88030b0e 0x1c445d88d410f1a) (w 0x8c31686d9126e 0x21ca049c5890006 0x1bac43688790162 0x24c33981270046))) (q (q (w 0x2c614f8f888127 0x8c0218d4111e6 0x2c443c40438126 0x12404980431806) (w 0x10e43e804b00ee 0x2eb2024c0031049 0x316c8988cdd090e 0x34e4565407791e6)) (q (w 0x7dc0f7897319ba 0x1dc036814f0bc6 0x1de001811d1286 0x1b648988cdd03b5) (w 0x1dc2e889430127 0x21ec01185ad013a 0x1bd42b486f280ef 0xe4c191869d05e6)))) (q (q (q (w 0x339c7bf825f054e 0x21bc43c806d03ee 0x2b2c0f78a688163 0x34e43b083550726) (w 0x1b436c87850e22 0x27405885d110de 0x1dc43d80230b5a 0x2c623c802280ef)) (q (w 0x37e01186eb010d 0x21cc432805b15b1 0x21bc7df81bb0092 0xaec63d80b101be) (w 0x12c02180770ce6 0x2442f888f280b7 0x1de011809d14ee 0x1de03b803d10f5))) (q (q (w 0x3e22048c76d10f1 0x21ec03b80910be2 0x10c025805b007a 0x16e067887a807b) (w 0x205c40287ef0109 0x1b6469c89730cc6 0xc840fb81ef00ef 0x1b40a780d10bc6)) (q (w 0x97c7f140858006 0x7dc6738f7f0d22 0x153c1eb40b180da 0x3ffc00f89c51d1a) (w 0x339c7bf80b10176 0xc36c806d03ee 0x8c02d808510f2 0x1da00fc5ad09fe))))) (q (q (q (q (w 0x3442f181ef0642 0x8c27f85ad029e 0x7c2e8805b00da 0x300466d40778006) (w 0x8c43280510efa 0x21d2028c57710e6 0x614028886d0f62 0x21ec02d801f00ee)) (q (w 0x3c46a0890c803f 0x21ba028c023003e 0x14400f867301b6 0x310a028c0230dd6) (w 0x14443940778c42 0x1460258043007a 0x18e67380630241 0xf40118479003d))) (q (q (w 0x450a042c04b0086 0x311c13b82f30afa 0xc36c878d190e 0x2c403b88648163) (w 0x1b645428d3909fe 0x21cc011801f00da 0x10c01e8051010a 0x271411b401f8096)) (q (w 0x27147ff40519e7a 0x2894135809708c2 0x34e42b880510db2 0x13fc2d6805b00da) (w 0x1de01185790db2 0x1bac43c808710dd 0x8c53b80770ce6 0x2a142b8832e810b)))) (q (q (q (w 0x2140368221029e 0x160c2bc80770afe 0x42c01e80430db2 0x7e011804b003e) (w 0x3ba01ec003203d 0x4f400740438fae 0x1de73888468097 0x21aa042cdcf03a1)) (q (w 0x2fcc1504087803e 0x21c4238003134a 0x17644b940bb8046 0x6c2348a5920a6) (w 0x1e4c07b8001003a 0x53c3ce80d10eb6 0x2cc4a1913119ba 0x262200dc00300da))) (q (q (w 0x76011887b0576 0x21bc4368c3b0611 0x33c00e800310e6 0x2b84025401d821a) (w 0x21b442184170156 0x6c00182fb10e6 0x43401184ff003a 0x7600f80bb010e)) (q (w 0x8c002847900b5 0x2b8a025c0870006 0xf483e828519ba 0x3fc00180b3182a) (w 0x9144a1814f002e 0x16e001806d0166 0xd02067c5710039 0x21b443d8017030a)))))))) (q (q (q (q (q (q (w 0x16b4001887910ea 0x5e001800509fe 0x5c001800508f1 0x16b427f805b019e) (w 0x7c086801d0096 0x1601180bb010e 0x5e7088c3f0a3d 0x217a00ec67d0009)) (q (w 0x357a00fc85d1272 0x1b6400e801f02ce 0x13cc31080290046 0x7643980050d7e) (w 0x21ac437809510e9 0x185c75680290b5a 0x8d45f8401f800a 0x294c708800f0b82))) (q (q (w 0x185c35f8147003e 0x7443980050c42 0xeb419a8688803f 0xc36986d516e2) (w 0x12446e8a4d001e 0x1431686170752 0x5c432404b8006 0x188435f84f3152a)) (q (w 0xa443c81f7000a 0x7c025801d000a 0x1aca00bc87310d6 0xc2b888750e3e) (w 0x7e3b6886e803b 0x1404e801d002d 0x5c2f98022802f 0x5e002802910f2)))) (q (q (q (w 0x1401186eb0c3d 0x1814737401d8006 0x1b6a025c017000a 0x2b843608873001a) (w 0x5c001800505f6 0x225202dc571001b 0x23d40368f151436 0xc05986c110be)) (q (w 0xa46a088f2810f 0x160c50d8864812b 0x1b0404a849b00da 0x7400680870166) (w 0x8c002802d0096 0x360018017021a 0x7648c8b9711c9 0x12c00e81270405))) (q (q (w 0x5c18f805b001a 0x23dc5124005800a 0x15ea00bc1b5001b 0x18b4013824b12b6) (w 0x1cca00ec0030762 0x74011c00f0102 0x18b44128b9512ba 0x5a00ec0030762)) (q (w 0x1400e88550dda 0x1c43f83b10c5a 0x13c72740078006 0x50c1ee808d0046) (w 0x76001862d104a 0x82c501896304b5 0x9c12580c314ce 0x834501402d8006))))) (q (q (q (q (w 0x8c04086e90186 0xc412802d001e 0x24e47768a50805b 0x21e425785750caa) (w 0x21c42b6886f10f6 0xb414f80050b5a 0x21cc316887f003a 0x16241c880070e5e)) (q (w 0xc00b401d8006 0x252449b86e4802f 0x25642fc402d8dd6 0xc003801d0dd6) (w 0x2eac6a94007908e 0xc30385ab1c8e 0x12e3038016803b 0x12c0dd8d3b10f1))) (q (q (w 0x23ac03589008097 0x2e7c2ba876480b7 0x32dc36c8a5f1076 0x16c06b89fb0a8e) (w 0xc002867310fe 0x2f481c8d288103 0x1e1483e835d010f 0x16c06b808111e6)) (q (w 0x1443f86730b5a 0x163460c405b8006 0x1d8432980931432 0x19cc00286d90e22) (w 0x21fc02d80030ba2 0x1474094888a80b7 0x240462d83f30aee 0x46c3b587d48103)))) (q (q (q (w 0x174c17a87c50806 0x316c19183290cbe 0x1ae0fb8a5f00d6 0x2562bb867310f2) (w 0x12a04ecc8b04b5 0x16b443f8547093e 0x1400e80810ce6 0x266c09685208097)) (q (w 0x1aa435a83e3001e 0xc41286bb0566 0x224c4eb90be8103 0x79467e8577205e) (w 0xc00e804b0102 0x12e02d801d90d6 0x25202dc57700d5 0x21e2035c63b1b4a))) (q (q (w 0x280c04e408180b6 0x2042fb88b50cce 0x12c31d806b03c2 0xc00e80050ce6) (w 0x211c439800710d6 0x2d8434f8012803b 0x8ca025c01d000e 0x151c5128973196e)) (q (w 0x12e025887280d7 0x127c47a907d010d 0x1d841aa81c91206 0x21fc2d686d9005a) (w 0x21c2016c003000a 0x41f481c4081800a 0x18e461284c10672 0x12bc0cc81d111da)))))) (q (q (q (w 0x21e00182bb0dd6 0x21bc43d90050aea 0x15b401685ad0102 0x21ac00e80070096) (w 0x360068ac8800f 0x1c00ec0030545 0x162c5284007908e 0x1cd2016c6550aea)) (q (w 0x100c3e784690dee 0x3cbc58985750076 0x437a01dc65503ee 0x1e003804b800a) (w 0x2c040fb85751e99 0x6541ce8b3f103a 0x19541614095903e 0x1eb461c820500be))) (q (q (w 0x346468687930e72 0x2c0477385751852 0x9842a38545184a 0x1eb4161405f8006) (w 0x2e46298c731822 0x984083805f0b26 0xcc1cc8c47194a 0x17e0ca839d0ada)) (w 0x9d8102 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,1876181),(3,1117018613883871256),(6,4706086054155751082232376675967028),(9,126458266050601),(11,8560320664684242632789),(12,5624877830530173885526855480922579717995100754189778556174342),(13,453123836409693940668543868953),(14,1253440),(15,7379161548077886939161),(16,12953264180),(17,574473698178397806022343311400),(19,84121834545192),(20,2040039),(22,307043285697658113928628748364),(25,292764214496534550),(26,2951807851953211506706),(27,309510701893336331348498186265),(28,495426199070375940),(29,34155954870288906040303657),(30,378324911237775366),(31,123709488275657),(33,27203708975708466323988502),(34,5132024102819174781986969403130057),(35,1139547610493231268),(36,1343635),(37,1876055),(38,1139528917520556191),(39,70126183936238790938525736),(40,2535603286843695606299443153412104),(43,1581080),(44,62129319632937),(45,277329702218835953884078612504),(46,8855473093252552859689),(47,3579051192005798723609),(48,309519165960628739777614954540),(49,279805582297361682835649667097),(51,8322490455),(52,16980123812),(53,4612194978517635211329),(55,712789),(56,1108009767845683387),(57,79723788034088),(59,118211795673112),(60,1835166),(61,110510717607976),(62,20605488386032005610076356789907292185),(63,905303799182205062),(64,1876052),(65,968386083561070751),(66,2535581002109120070632992527466537),(67,23111254768527684857754878387793284203578248208408),(69,110510650499112),(70,110511187370024),(71,139103321989175),(72,8485894127209840713753),(73,37783064393032571721949216),(74,122105640288634959259050009),(75,33853944789827131569438764),(76,9335137994714264141876),(78,8449045670660648796185),(80,574473094933189306742979231876),(81,4612194980716322824244),(82,4612118415124678221854),(83,9335137994716412084264),(84,1480759518735630159382039777918980),(85,968380035039068307),(86,136902687457344),(87,77380144826435018595885209),(88,20771479554422026610459082533661515784),(89,100609676443681),(91,68177841938519),(95,70126183859674299409661992),(96,88521356869648),(98,62871669612198455084646532),(99,1153060609002873019),(100,108310284689493),(102,9076766458802043297844),(105,110511187476520),(106,9445746344382509490209),(107,2535578528344846093086487763886121),(108,1270064574955216919),(110,140754468741339),(112,1040449725315408025),(113,1013416031312281672),(114,8560329705424642711711),(116,118205084131383),(117,8523409190180961378344),(121,1026875694917255192),(122,12617924772),(125,1787946096174227460),(126,1080990919531618505),(130,9076766470348660269209),(132,123708547711060),(135,33854018585810625662386215),(136,1787959290716413956),(137,4612190474916329750553),(138,1035945570361876582),(139,42041703677381437649430144404550909977),(140,16980386005),(142,247720521641435143),(143,126458266525751),(146,62129655259183),(152,3579046692802204409862),(155,9335137999664482885833),(159,309518863544652350538161266710),(160,1139543211977056444),(166,9335016339795132284992),(168,7859002109165579575348),(173,136903627710504),(176,963870384137904182),(177,77380587593330981109792808),(179,136903627317395),(184,279803466271389520010502455314),(187,123709488177236),(188,1753173),(191,596755109130158623142101393433),(195,954831297166606400),(203,563003284970283025),(205,20771134706411903997629874393642631184),(206,106113677393950),(219,8265006123022021738536),(222,8523409190180961329192),(226,8523409190180961189928),(229,4132570628148563394604),(231,29319144598010040722595844),(232,508966136890007593),(233,95118829191208),(234,563017030543646797),(235,9335097462319832473640),(236,90718635196456),(239,37783064393052364340650006),(240,125905692565556),(241,626470506219318860588716105780),(243,36876369830154420143587344),(244,9445746392766927610015),(249,6912598057),(253,19345063864337629121290247),(254,31132976062808249782771737),(255,1139520663330553920),(260,100617059360808),(262,127005338427432),(263,968374534258720808),(264,127005875298344),(265,8523364123394603802664),(267,37783101241479225107726340),(268,8560329705424642711735),(269,819750800901324841),(271,72846304040971588737376296),(272,9150616447001911697425),(276,1040449723704746024),(281,4612194986215491715130),(284,9335137974922853712048),(285,97317853143080),(286,128104178720808),(289,1044931881714614312),(290,391835709717291015),(291,72846562326919316090921000),(293,1044931881580167208),(294,12684894273),(295,968374535332282392),(296,132506789158952),(297,72846082621488204633079838),(299,968386083561070739),(302,7932924208294994952351),(307,9335137996365679403073),(309,68727664771117),(311,1139547611433148456),(313,252557299467969041583594340358),(316,8301935614672255844406),(317,309515538814257543411032080430),(318,4058689063068618833964),(320,557133770333314787083849039926),(324,18777576760563608337073105003390361644),(328,1121514519011115208),(335,128108608659496),(336,990909028292042804),(342,35737282273297),(346,123709353328726),(348,2271810629665761341916591599796233),(350,4169428084751191056401),(354,25692072004773422599233561),(356,52896408282395678191190056),(357,132503030849576),(358,9335174003719872446516),(359,9076667382909312073768),(362,136905372655656),(363,132503030833192),(366,1013394038865403944),(367,106114751537192),(368,132504104607784),(369,132503030603816),(370,8892371093253319286929),(371,136904298913916),(380,9076622338665963839638),(381,12282388532),(382,12550823988),(383,12013690932),(387,76473450466227646342176944),(390,14290681738965079227760131378832801796),(393,97864924012605),(394,11946721332),(395,12617924660),(396,9076829514694921470004),(398,12617809972),(405,869295340913229876),(406,104465886920854),(411,1753300),(412,33539064520726),(413,56631627276335),(416,8892344059559316553780),(421,626470506182461405077612863513),(434,1121506265894813760),(435,139103321989303),(436,2515296120555173560501327949799492),(439,1139511322648936488),(440,37783064352511172675223568),(442,103366375276596),(446,463926289104052231),(451,105015642783903),(453,125352715100252),(454,1107991073731559476),(455,136905372803112),(464,14430150861),(465,77379554481075716663017502),(466,53198639737299335484858408),(468,136904835899432),(471,1121528812796452988),(472,132506789388328),(477,123703380148278),(487,31133455808768451700531209),(488,8892371075659052679208),(490,79171347292193),(493,62129789476909),(500,9297717506788045537310),(506,132506789404712),(507,118211794616350),(512,1085494519158989007),(515,6612318096553315727870111797805062),(521,4612118413475276505148),(527,128108608430120),(528,20771662165439751099645084773223088172),(530,9445818456958840332433),(531,1157557610485874752),(538,1026937826451701892),(540,16980295801),(542,252566972018359216770139103300),(544,86867928686640),(550,14905478179344817471538),(552,224306412503116),(559,36573769616018470957547545),(566,8855486620552901754921),(567,486445391383535689),(568,35737819144217),(571,116561655931021),(572,15436062833),(573,1085491218744877215),(574,8560320698773867495464),(576,3726625152293264719880),(578,8707908163811157508148),(582,486444291267928137),(593,33853944789827131770781740),(594,8855477612801541177384),(597,1013426472713093184),(601,4868350293625306349178532969783313),(602,136905372737576),(603,9298194932881452474438),(605,1121528256127303704),(609,4362444832),(616,9076811512392784724113),(623,8892312538760978399368),(634,27381039135),(638,16912359527),(640,1139537714687353033),(647,2535556246633323030260554492166148),(651,6752071343057886617641),(654,14430027926),(662,463910897484816391),(664,79169199546393),(682,8855477612803018834121),(686,7584145446),(687,1085498367583903945),(688,77380587570810235804811452),(695,68726255534125),(701,132503634845736),(704,135252212367412),(714,8892267502764704342056),(734,55529901105197),(736,135254359924883),(743,72846082571934868997980200),(753,30225174866423560580309015),(763,76473450461726246140805320),(769,382849953690755077),(774,720660063086321704),(778,1035946123473510441),(779,136904567349288),(782,138552692973661),(790,125905154768936),(795,563017030409134125),(803,76473007717344430653481012),(805,7859258829186941272116),(806,60476830769177),(808,1040451375120163026),(812,508963389318815791),(823,563011532918104124),(828,119860794851527),(829,279807697290302658488111005712),(831,968361341327908997),(838,279805582334349753724082651168),(857,1153058408100331572),(860,8560329705424642711685),(862,309519165702374333741468598316),(868,454903699236659205),(878,1153058409174196425),(883,8560320698772660527156),(884,103363018915880),(898,77380587570808036982833302),(899,9445872513899807907892),(903,139104395993301),(918,9298280541413258748096),(923,222855504085979434330626260996),(924,218254266122244),(925,213858904293420),(926,222652312633348),(928,224851335888900),(929,30830781623002576042795014),(930,53330676514841),(931,88521357598736),(932,88520953937936),(935,8892375573758436868136),(937,4169428084751191253033),(944,68727664549933),(947,37783433377477285139619905),(950,3800421132487614603289),(953,7121262956101197283358),(954,563003834994483255),(955,3350811),(959,3318049),(960,3350817),(962,68726322372668),(963,3252517),(966,8188207151),(971,563017030409297997),(975,1294423),(976,222105241501740),(977,224854020571180),(986,216060075294796),(987,4575301488171192819785),(991,1085491218207727668),(993,118210453495967),(1000,3252551),(1008,218259904036963),(1009,1049422835011190824),(1011,123705863905296),(1013,9445818460806795624557),(1014,224307217989731),(1018,2535581003922877761965156278419502),(1021,9335043396577402855492),(1022,3542180233402932363294),(1028,968358042658816132),(1040,14647097623035779424273),(1041,1842040971433844782),(1047,16980386006),(1053,8389451823),(1057,1031430429486719028),(1060,139102651064416),(1076,116556286443604),(1094,117661972545566),(1105,8412683688641710293022),(1107,328793011448389649),(1114,626470506440724837014913581108),(1118,463918595274367017),(1119,9445818456958840610975),(1142,62127776178221),(1154,123705326968965),(1174,563012081533165641),(1177,8560194579840212541480),(1179,68727060570172),(1180,8188207207),(1181,17593863946245),(1183,8254840854),(1188,8389361724),(1190,716156463525994536),(1192,9335174030110769184968),(1193,9297884160865784561694),(1194,106115691282591),(1196,9298240004069144297512),(1198,9076883578784257048616),(1202,1013430877068796064),(1204,106115557081140),(1205,1040457422434017446),(1206,9445746395516645925017),(1207,1040449725517078678),(1208,9298023791149689307191),(1209,1024110),(1210,118210990170247),(1215,212942311368808125136680042500),(1218,549493036313665555),(1221,9445872508951536042172),(1223,3320765255823988736044),(1224,17181909207),(1226,12617670708),(1231,14765711573),(1233,105563720261665),(1234,12617965620),(1235,1044947826982305928),(1244,4612077873380773568558),(1250,68727664648261),(1256,139104395993293),(1264,563005483926495240),(1266,62126769381408),(1267,8389492796),(1268,15906349181),(1275,33854018585810625662386222),(1277,53330676416543),(1281,139100905914420),(1284,77380144848943670346776751),(1287,9335097462319832735908),(1292,4888650045273899197649841059971124),(1295,1139543212245393585),(1298,8389492828),(1299,562985691240456217),(1301,68727060865116),(1303,508960090381426720),(1306,563017031214440493),(1310,454914145604223049),(1311,130300517498972),(1315,4612140932572992053300),(1316,633901471333153050184327233708),(1317,454910296508121096),(1320,307043285955912527111399260236),(1321,1121528813736173783),(1324,328801260268757017),(1326,277332120254906584634660798468),(1331,1153060604707446836),(1334,508960089106333704),(1335,8892371100951109099721),(1336,508960089106333764),(1340,217709342736460),(1342,125352715100269),(1346,4612235519709502054408),(1354,30239120154649),(1356,1753185),(1357,328793011515498503),(1368,14430027955),(1376,1294433),(1380,563017030140862524),(1381,33854018585804027250196524),(1382,116556621946973),(1383,135254360367254),(1387,1040437629077045423),(1388,14430150852),(1389,3542193746401441775692),(1392,125906027847732),(1393,30829748465705265861550086),(1394,140752589529248),(1396,139104932864084),(1399,136904298913985),(1401,118210789040275),(1402,118209782145156),(1405,6936714392293739864089),(1408,901179),(1409,1121531563320606913),(1412,4095641104608263618604),(1419,106115556671540),(1421,62129320009773),(1425,1153054010859184288),(1427,4990062091780815136696132941717512),(1432,1153027618150424628),(1436,136905372737719),(1438,1153027620096696465),(1440,441397847553171511),(1441,508960088569225247),(1443,109408319979558),(1449,8412620619003460763700),(1462,222854899623069649558040739865),(1463,8523364151435908800644),(1473,4612140935321771122740),(1474,1157548814124654728),(1477,56631627399206),(1480,1139540462862303355),(1482,16577232948),(1493,8560320698774203703348),(1497,463926289976598566),(1499,9298185943824139460677),(1503,16712007895),(1504,136905372737737),(1518,67077793480751),(1523,127008023158982),(1524,3136320334185749331972),(1527,139100905013300),(1531,47832447107097),(1535,8412152194057900466201),(1540,1787959290313760772),(1542,508963389520142377),(1544,1837530776884428881),(1552,12684107808),(1553,68726725025851),(1554,4575067281746565644332),(1555,5302198340),(1556,26575904844),(1563,27808430148951558582378502),(1564,15089819488501457166344),(1565,118211795820677),(1566,15089819488502061203481),(1568,2361457992901419450412),(1569,127008022716548),(1571,3691192339),(1575,53331616145476),(1576,27203967239142594794635270),(1577,224855832338438),(1579,6107603012),(1581,56629546901545),(1584,8187682863),(1585,8254840870),(1586,118210855485512),(1589,15089684372816524361732),(1590,9076843046387409870887),(1591,3726625152843020312601),(1593,222656809082886),(1597,508942494772486169),(1598,14647097623035846582297),(1599,2515268884362967553689804870402126),(1601,77380587593334830742864048),(1603,30239925461017),(1607,53330676416537),(1608,118211795673247),(1609,7583948848),(1612,9445818463005818880122),(1613,378330957544996868),(1614,33853465129440271045066768),(1616,37480832969667857997201452),(1618,3691388975),(1619,1071983720276877513),(1623,59380406231045),(1624,68726255427661),(1626,127008023134409),(1628,981902929958609095),(1634,55531578957860),(1636,6913015887),(1638,1031430430359019572),(1639,1085494519158644788),(1642,59380540940356),(1644,58035007166108944424239156),(1646,68723839295520),(1652,127008022667396),(1654,6936430685860395556916),(1660,55531042119757),(1661,14429634631),(1662,118204412649513),(1664,45633423810585),(1667,70126110248358183530209478),(1669,1026937827123331204),(1670,1837521980522930254),(1671,138553499295951),(1677,436895898267099168),(1683,4612118413475410706462),(1684,247722171512832004),(1686,33854018585793031328595999),(1689,463901000940642329),(1690,70126110207823587592184006),(1691,100066162122806),(1692,5302198280),(1696,8389533799),(1700,127008022642820),(1701,126454441230433),(1703,56631426162767),(1706,309519165997400627436425879556),(1710,136905372795073),(1715,37782732234540157550034975),(1717,140752588611617),(1727,87971199066245),(1732,508960090381033489),(1736,87421443252359),(1739,35736879620113),(1740,10738671751),(1743,12483657775),(1754,139104932782273),(1758,508946894630887441),(1763,110511657312409),(1774,1153054010859290825),(1775,9445818456959310045329),(1776,9335137992517052792977),(1783,3579051198604076458009),(1794,35736879628305),(1798,118211392774279),(1800,136903627808903),(1812,35738154688537),(1822,15101288661),(1836,135254628819094),(1846,108312164221061),(1848,118211795673241),(1851,139103322218702),(1855,71637415128354257066598598),(1862,88255274414892394825711620),(1868,123709689569481),(1872,14832083004),(1874,139103322169557),(1881,27204004159657838140555282),(1889,37782363340203724858834988),(1903,77380144830927622167199917),(1905,47833453633555),(1907,33539064520742),(1911,14631419981),(1912,1153054010859233440),(1913,2535548814156867580247910194921476),(1915,563017029335531597),(1918,118208238657683),(1921,14429528199),(1924,127008291610825),(1925,7382425622),(1927,391854952915779628),(1932,139104932995287),(1934,9482747966750479745108),(1938,62128917061649),(1952,7584186447),(1956,234200376306352132),(1961,508929300431577105),(1970,9076870068535266394247),(1973,328779816906178577),(1976,1085494519158907076),(1979,1071983719337213991),(1980,136904567349449),(1988,1044962112981884953),(1994,35737349382169),(1997,47833453879321),(1999,139101174472756),(2000,62126769299473),(2003,55531914371117),(2004,968361891486441608),(2013,68726725238869),(2015,328789163828871193),(2016,807167736395659413863899660294),(2020,387355753012904012),(2025,123709487833241),(2028,17531453733450004876681220),(2030,88255311515560969450618884),(2036,118209782268051),(2038,563005484866117705),(2039,454899299512557576),(2040,454917444138770437),(2043,436891499951816712),(2044,3726683708984293662752),(2047,360328106927792153),(2048,14646962515047495122948),(2050,62126769537065),(2051,8389492827),(2056,68727060570157),(2058,2292135137996457094706871322853380),(2059,139101174423604),(2062,127008023158934),(2071,53330676359185),(2072,64987548150027427373047942),(2075,62126769250321),(2080,37936372719621),(2081,47834259382294),(2085,32989308706842),(2087,74357793388417197140197542),(2088,9335137994716411928752),(2092,68725584339004),(2098,1085498917339480236),(2110,3221561349),(2112,1013398437112299536),(2126,132506252427473),(2131,1783494178157273166),(2134,139104932864215),(2148,292756517445353489),(2153,1783455692431409196),(2159,1736791),(2169,103908211154969),(2197,3800484190580187258921),(2200,35737282355232),(2201,86867928686625),(2207,141304224686144),(2208,4169419077551936315397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6541ce82bb0129 0x20404e811d18e6 0x256003886b032a 0x128a04ec0050c39) (w 0x2e62ba85930ada 0x2ee43f809910d9 0x18b404a80810a8e 0x1b6400640bd8006)) (q (w 0xec405e80bb0006 0xc04a80810c5a 0x2fbc89f898a801b 0xc04a853d013a) (w 0x25c6808ef6813b 0x289405c856d0aea 0x16b443f86d904d6 0x27400380810ce6))) (q (q (w 0x2e604a886c812f 0x314c3348eef08a1 0x4742ba849d0d26 0x146a05dc56d0b26) (w 0x223441684d30cf2 0x64c1dc83851932 0x1ac43538f9f030a 0x1c6c38386e30dae)) (q (w 0x96c37180bb0006 0x1c6c0f080c70e0e 0x18ec05c8099143e 0x15dc006809d012e) (w 0xc00280070102 0xc316831c801b 0x36006886a812f 0x1b645648351012d)))) (q (q (q (w 0x1ce204cc08110fe 0x19dc53c8c372082 0x15d40fd887b0c56 0x9ac623856d12e6) (w 0x2b3436c8949144a 0x204006809510fe 0xc04c8005000e 0x18b45f7831c8133)) (q (w 0x11fc528409d8006 0x16b465385550ca6 0x180c2c681ce8173 0x30f460840bb895e) (w 0xb443c80b90b22 0x21ec43980bb10de 0x1bac2d6853f0a8a 0x15b45b6402d80de))) (q (q (w 0x314020821a8173 0x1264248866b1756 0x15544b585010bea 0x21bc43c85ab194e) (w 0xc03788730076 0x194c7bb8e8c8077 0x18c528878710f2 0x180c2b68c2907e6)) (q (w 0x12bc53685751bde 0x20ac060803b00da 0x1bc37585ad10e6 0x21ec6c4857710ca) (w 0x20404c809d005a 0xc0038095001a 0x28fc242400790d6 0xe64006c3510006))))) (q (q (q (q (w 0xc36c862d032a 0xe641ae8036805b 0x1bc78e4037832a 0x147bc88730daa) (w 0x2efc0bc403b8752 0xec4a889030083 0xee43f80050752 0x182c0208f1d0da9)) (q (w 0x25444814041800a 0x18e020887f000a 0xa478c805d0975 0x21cc020803b10fe) (w 0xee003806300de 0x21ca020cf791531 0x18145df804b8096 0x1cb44394063800e))) (q (q (w 0x12ec1c88571012b 0x162401d86eb00c6 0x1b7454c403b800e 0x21ca031c0051e3a) (w 0x1c031806f075e 0x144a8887e80c7 0xb2031c00700c6 0xdc04086050a8e)) (q (w 0x3574031886d0102 0x21ac003803b0c0a 0xc18e402d90f6 0x1bc30b8872806f) (w 0x19cc0148f7900ba 0x2040378873005a 0x211c00e803b800e 0x18e03a807e80bb)))) (q (q (q (w 0x252403ac003162d 0xd4443680470c3a 0x141d4862d012e 0x11e003803b0006) (w 0x20aa03fc15f2095 0x219415e8717167a 0x151c437861d162e 0x30416640978006)) (q (w 0x36244328ccd10fe 0x144368577012e 0x25cc00180810082 0x11c01488790caa) (w 0xec02e802d000e 0x199c45a8438800f 0x21fc38c80c704b6 0xb60018ccf000a))) (q (q (w 0xbfa01dc0030629 0xc1b040418006 0x17600181cc808f 0xbf204bc00305f5) (w 0xc7cf40998006 0x2ee0018374813b 0x299a05ec00312d1 0xc50140c38006)) (q (w 0x33e0018ae0818b 0x405a06dc00315f5 0xc4d240df8006 0x3c60018c2481df) (w 0x2ffa07bc0031935 0xc18b410d8006 0x4760018b528237 0x3d22090c003148d)))))) (q (q (q (q (q (w 0xc5c141278006 0x4ce0018cd88257 0xd0209ac0030b01 0xc62041398006) (w 0x5160018b948287 0xe320a5c0031329 0xc32341598006 0x5960018fdc82bf)) (q (w 0x28620b4c0030dcd 0xc195416b8006 0x546001815082db 0x33b20b9c003199d) (w 0xc42141798006 0x5f60018b3082f7 0x1efa051c0030145 0xc6aa41818006))) (q (q (w 0x62e00181e28307 0x11f20c7c00303f5 0xc31641998006 0x8600180208343) (w 0xd20d1c0030631 0xc01c40358006 0x69e00181d88073 0xa82059c0030165)) (q (w 0xc0e941ad8006 0x6c600186b2835f 0x1f8a066c0030199 0xc45a41b58006) (w 0x70600186e88373 0x1d3a0e1c00306dd 0xc32541c78006 0x736001820e8393)))) (q (q (q (w 0x25620e7c003059d 0xc25241d38006 0x3ce00180f283b3 0x178a0edc00312b9) (w 0xc06b41dd8006 0x15ec04c803a8007 0x12401180270496 0x8e1d881a10ba2)) (q (w 0x152c156882309e9 0x8e0118846804f 0x12a024c00710e9 0x1082011c02319fa) (w 0x121c3b086a305e6 0x7dc62d83231076 0x8c43d40d78db2 0x1c440628b908047))) (q (q (w 0x6e42fb86530cce 0x367a0dcc0050c76 0xb443c41e180e2 0x5cc832816a805b) (w 0xb449341e3800a 0x21cc0638a5303c6 0x21fc037863b0e32 0x5140ed8878805b)) (q (w 0xd740e541458342 0x72e337897306aa 0x3d940e582830435 0x1b0c4b986530bce) (w 0x51443c85ab0be2 0x2040118049005a 0xca407c8e58828b 0x179c31e81ed08b2))))) (q (q (q (q (w 0x1b0c4b9865302d6 0x238c2d585f10802 0x8c0168005028a 0x21cc02480810042) (w 0x263a011c08100de 0x308c22c854b03c2 0x18f42458a251f76 0x194c0b587610c46)) (q (w 0x5cc2d5800512e6 0xb636184010db2 0x8e43d8023108d 0x50a0a2c1dd0651) (w 0x8b41418ee704ca 0x188c0f6821b13ce 0x140b58f650bce 0x5ae36185f10b56))) (q (q (w 0x58c73b84c50315 0xec40d08719014e 0x58e024887f014f 0x21c423880a5002d) (w 0x2c22052c007000a 0x62e36c8f0b0ec2 0x68428980a50045 0x512052c1630762)) (q (w 0x96a0a2c1f70b5a 0x4dc82880c3052a 0x29bc4948719018e 0x21e40dc887e8187) (w 0x21e2061c1450186 0x16b4438802d01ae 0x12405280c3000a 0x90a016c04b0046)))) (q (q (q (w 0xb8412380bf0536 0x68453784d510da 0xdc421640a58762 0x4fc62885d904d6) (w 0x229c2be8a950a5a 0x1b6446c88870206 0x30e4b9865f188e 0xb8401b89e90d1d)) (q (w 0x25cc32980c30e4a 0x30e04083b10342 0x362a1800d20b1 0x30c063c18110d9) (w 0xb405380a510fe 0x2a52052c0230092 0x25cc693848b021e 0x3400b854b014a))) (q (q (w 0x68428980070db2 0x29c43f80810762 0x221a006c0230092 0xe8a00bc899011e) (w 0x29bc00940a58a7a 0x8a009c00d0092 0x161452e40a7828a 0x3c2c62381f503de)) (q (w 0x30e0818a9501da 0x238c474834b11b1 0x23e047887e81af 0xb402480a701ae) (w 0x29e0118013001a 0x35e01181450019 0x116c7b880c90ff9 0x199c12d807108b2))))))) (q (q (q (q (q (q (w 0x4c437407182d6 0x144c00380708027 0x1b0c20081730b56 0x21e4009806d1a72) (w 0x29c06b80810186 0x12c011802d001a 0xce2006c86b10f6 0xbcc80a401382ea)) (q (w 0x3b462381f50916 0x2a54643864d0afa 0x21e4074800c8047 0x31417580f4805b) (w 0x179c0f6820d0646 0xfb400880390ca6 0x3f414f8199141e 0x1401685ab0d86))) (q (q (w 0x21fc0d0800d0ce6 0x1c6067800e8073 0x74c01c84790019 0x3433980390dd6) (w 0x124047886c8073 0x1ddc06c83248103 0x114417983552096 0x26407a40a7931e)) (q (w 0x6a416480c504b6 0x40dc23888371112 0x3446c88f903ae 0xfb401284770092) (w 0x6640d085c908ea 0x31b454a40c9800a 0x149c3fe40d78c9a 0x105421684590952)))) (q (q (q (w 0x194c32d85e507e6 0x3f6206cc6c30a26 0x3641ed8f0b1602 0x26409940d9824a) (w 0x6a40eb82c904b6 0x36400b88e9106a 0x1c0648dbd01ae 0x188c0ec86c30072)) (q (w 0x940088477077e 0x6842e4847507da 0x19cc02480fd000a 0x16ac14f8199001a) (w 0x7b41914039805a 0x9540b4904f05d6 0x11d401c86eb0c9e 0x1b0c14f85c90332))) (q (q (w 0x19cc0d0802d0b56 0x39640af4039801a 0x16ac09480e11886 0x3f443740998d86) (w 0x35e00686730193 0x2fa428285290f6d 0x3c447684a90856 0x3c2a06cc65d0cb6)) (q (w 0x36443840e982ea 0x8ac11881f500ca 0x3a432e80f104ca 0x14802839d0026) (w 0x35c01c800d0576 0x26443240d9805a 0x21fc06c8847005a 0x7bc631878c8133))))) (q (q (q (q (w 0x3efc0dd80da81b3 0x40141ce835101ae 0xb404c800d0576 0x7fc47c40998072) (w 0xca44c2900081af 0x36e3f08111127e 0x31ca040c0990101 0x2663bf819f1536)) (q (w 0x3433980c910f1 0x194820840681d3 0xbd407480a90002 0x744119852f0d4a) (w 0x208c06a87d50fda 0x4014808839d06aa 0x25cc3948c930cba 0x144c33985ad0d96))) (q (q (w 0xaec1c886eb0092 0x20436c80391272 0x14f437840a9801a 0x25cc2be859d0466) (w 0xa443e40e98db2 0x2a605480fd805a 0x85c226832103b9 0x3b42a1852f0132)) (q (w 0x26649689731a4e 0x1a8c0fa8ef71de5 0x2a54623858501da 0xb2087c6d9190e) (w 0x32600686730192 0x401c33a8677164d 0x2a144b98d270ca6 0x34e405881118db2)))) (q (q (q (w 0x8442a806d150a 0x144c003800511b6 0xe404080a90db2 0x3401686c30b56) (w 0xf247e040b18192 0x1f4406d800100ca 0x1962c2857d14f2 0x20d42d0812909a1)) (q (w 0x848408729110e 0x17444968065108e 0x1bac36586c30a26 0x1b408840db8ce6) (w 0x884496806501b6 0x16ac36180c90162 0x16b4365802d0ba2 0x12401c8513000e))) (q (q (w 0x1e054800d0102 0x364718aef124d 0x21ac025800701f9 0xb609d82f8800f) (w 0x33c01ccaf502b1 0xe4400386c7012e 0x4f403840498096 0x25c0bd80ab0346)) (q (w 0x1b1c024886d000e 0xd9c43f4007800e 0x1400383368093 0x15dc67e8884800b) (w 0x25bc43c40079a96 0x12e437812909e6 0x1ab41ea8c2101e9 0xfbc28f802b0cfe)))))) (q (q (q (q (q (w 0x2b641d08129009a 0x472015c00509e6 0x39b468581050d5a 0x13cc56c83a10252) (w 0x1c64238065800a 0x103c2fd8089134d 0x21c2040c6c3020a 0x21fa044c87300e2)) (q (w 0x134002810d0226 0x33247e48b408153 0x117c0788ff70b4e 0x44c49188f90572) (w 0xe646238ca504c2 0x140ca810d191e 0x15d47598b408157 0x21bc07885a71ff2))) (q (q (w 0x32942b6845f10ee 0x1d141ce84c3188e 0x1bac0028195021a 0x21f443580a90156) (w 0x62054c0790112 0x660028195021a 0x645a085a708bd 0x41c13080f10aea)) (q (w 0xe646238ca50ada 0x21c200ccc8f0066 0x44c00c40338152 0xcc46589111216) (w 0x2240b7810d032a 0x21d4436800500f2 0xce36381588033 0xea03ccac10276)))) (q (q (q (w 0x6201cc039034e 0xe200cc87300f2 0x328201cc6c7012e 0x121c7ff84610afa) (w 0x3dc36483cb195e 0x53c18f81010036 0xee0368fef0166 0x214200cc01910e9)) (q (w 0x30ec4374079821a 0x6dc0968123001e 0x1944d18a2f00ca 0x1a032c99f0a7a) (w 0x644238065203a 0x21fc6a0804a800f 0x27ec444402b8056 0x4b4091800f1876))) (q (q (w 0x19415d802b000e 0x224a003c019108e 0x1d4c09483f317ce 0x940c2815514e2) (w 0x12bc1f78b430b26 0x14f41df80070846 0x267c56c83a100ca 0x1e0028019108e)) (q (w 0x21ac03e8d4108bd 0x6541ce82b7055e 0x1400c8007021a 0x21d4439887110fa) (w 0x2cc1ce400790da 0x6400380390576 0x9403c88de804b 0x140038e710072))))) (q (q (q (q (w 0x240415d8228804b 0x7b4059855d073a 0x1b1c04b812f0666 0x8442ae89008057) (w 0x222c09d833303da 0xac42a810d0aee 0x1b1c01288db11fa 0x1400380970032)) (q (w 0x2cc61080ee8033 0x1c00c88dd004b 0x7040a580a0800f 0x661288005011a) (w 0xae07889f71601 0x28f4275858f0069 0x19600288768097 0x666e3824d0031))) (q (q (w 0x313c65283690055 0xe741cc84c31a36 0xf52015c3c70ada 0x21bc01581850c1a) (w 0x4a427f80650032 0x8ec11e8a488033 0x1d1c01b8153035e 0x15d41a88653032e)) (q (w 0x151c4a489730e56 0x2b0409480190dd6 0x211c43d8005000e 0xc4093401990d6) (w 0x7bc83e8329045e 0xe02d80030396 0x1e6415808110f1 0xf1c015858d0095)))) (q (q (q (w 0x40bc03c806510de 0x16c001884710f6 0x21ac00c80071582 0x337401381e68007) (w 0x6636c839d0732 0xc940ef82f30315 0x32c4090801902ea 0x6636c8fed0c6e)) (q (w 0x9e7f68cb11a4d 0x20aa001c00310e9 0x2b0409487470c1a 0xaec220402b9e4a) (w 0x108c632851c8097 0x21c478405b8252 0x34401a4079800a 0x45041e388ed1a52))) (q (q (w 0x16c03c886f095e 0x164035887f0096 0xc2ba802b200a 0x21ac42380070ada) (w 0x17c435400390ea 0xc43a8005021a 0x17643a14003800e 0x292c2408ee71602)) (q (w 0x2a6c65282b901e2 0x311c1ce83990986 0xc4364007878e 0x30a40c787388007) (w 0x1b644a48cb104d6 0x2e2015cc4701da 0xd62ba85450b1a 0xce2bb824f0065)))))))) (q (q (q (q (q (q (q (w 0xe640d78351006d 0x2b0409d8331070e 0x1b1c04b8033021a 0xe00280030166) (w 0x2e2a019c4c30589 0x1d0411187d50806 0x169c1be85bb18de 0x2c0433183cd19f2)) (q (w 0x16142be881914f2 0x3e540738c7d0066 0xce89880ed18f6 0x21cc436800310e9) (w 0x27417082388007 0x12e0d78954806f 0x3a02dc069006e 0x73c08d405f8382))) (q (q (w 0x21fa034c0970d8e 0x6bc05f404d809a 0x1864035c38512aa 0x20ac16f82130766) (w 0xe4401781310182 0x16c02f800510de 0x1a403a814b10fe 0xc02b8ac1009a)) (q (w 0x1040e4404d90e2 0x1b6461d8975001e 0x71c04d404189e6 0x1c9c065868b09a6) (w 0xb7c04f8073074a 0x4c4060882b02fa 0x261c88009005e 0x17a017c1a7001d)))) (q (q (q (w 0x311c03f405b8296 0x15d4228898f0eee 0xa0c2a085490c66 0xd4405e86f513ce) (w 0x104437800900b6 0x1a436c887710d6 0x143758ac102de 0xc02b804d10e2)) (q (w 0x43402b400990ea 0x211a026c0030083 0x134004405f821a 0x1aa004c875000a) (w 0x136170803704a2 0x1ae1448d4f0cf5 0xb7c499804b0765 0x1ce02b80028097))) (q (q (w 0x1aa015c5470055 0x196458d8b010326 0x21da035c6550d1a 0x141c8887f0056) (w 0x21e42d3806a8057 0xe44026887b00ca 0x1582026c423063e 0xdc4aa86431dbe)) (q (w 0xde04e82e10e36 0x343461c805518a5 0x1560c98d890aea 0x15441580c10095) (w 0x107c01b887b0722 0x2b04015809d009a 0x2427f80730006 0x21bc01a8178806f))))) (q (q (q (q (w 0xdc015809d00ca 0xae001800900e6 0x226201ac16d1a6d 0x142bb88911456) (w 0xd627f861d006a 0x14448812b1131 0x21aa01ac0350aee 0x21aa01ac03501be)) (q (w 0x2401580350f86 0x32c413d40098006 0x161464382f30d42 0x40c785828b0afa) (w 0x2443a402b952a 0xd600280408013 0x16bc3dd8775008d 0x34a42978c571812))) (q (q (w 0x3b4378826b1a4e 0x32c401586d91292 0xd601a8874806f 0x31aa020cd330185) (w 0x30f40cf8f5301ce 0xa023c4510f02 0xe4398009006a 0xa004c3c70ff5)) (q (w 0xc04a887305aa 0x267c380805a806b 0xd443989911c22 0x1b5c49c404b8006) (w 0x24388404d8e16 0x2632a8a2f0a7a 0x21cc02ac15b10dd 0x15d413e405b8006)))) (q (q (q (w 0x3ea4899406b8caa 0xa0c0624073830a 0x188c29e804d00d6 0x15b423786290c4e) (w 0x6d40398871145e 0x1afc137887b177e 0x12c032805b108e 0x21e4001803510e6)) (q (w 0x22026c0030052 0x21c40ca839906a2 0x9bc032887b00aa 0x13443c88730d7e) (w 0xc01a804b0052 0x2c0a004c87510da 0x343c1484035871e 0xd443d404b933e))) (q (q (w 0x56c02540358d7e 0xe2c43f404b8006 0x2401a804b0c3a 0x36d443a80050006) (w 0x2643980090006 0x3a01ac12f0269 0x20ac3a48d911afe 0x59c2bb902f10ca)) (q (w 0x1402f404b90da 0x15c00180090096 0x21d40028009021a 0xcb2001c57110e6) (w 0x21aa004c2090712 0x21d2025c42302da 0x1b420240038006 0x13bc771814f2086)))))) (q (q (q (q (q (w 0x3772026c24501fe 0x1c6426a8251008a 0x502022c0050e1e 0x116484e85a3049a) (w 0x1b1c01a40559cee 0x341c57a870480af 0x103c2fd86b91cfe 0x16e002871909aa)) (q (w 0x10440278123005d 0x1654128808d01a6 0x38f4328402f89aa 0x524194404f89e6) (w 0x1c44652828b073a 0x3b407d405f8db2 0x55c4a6815c80d7 0x13d4411841280e7))) (q (q (w 0x1d600185890afa 0x1d4432807110e5 0xcec4b9865f03aa 0x21ca038c6d909fe) (w 0x21fc0388879009e 0x1c600180650232 0x215c0d683131d41 0xad4435809700ee)) (q (w 0x3a038c00300e2 0x7040a584591c1a 0x3e38c80dd0282 0x20ac03ace771bc1) (w 0xe640c2818d1646 0x21ec38c800f06a2 0x25b4432400f8006 0x2254001871901ba)))) (q (q (q (w 0x211c0018fd3001e 0x377c415400f90fe 0x365c43c80af1cee 0x25b444940778e32) (w 0x1e4057805480f3 0x21ec38c80dd00ee 0x1d202ac00319fa 0x211a03ac1a905ca)) (q (w 0x21cc43f800f00aa 0x15602b886a801f 0x15e00187191905 0x21cc0078055108d) (w 0xbe10f802e801f 0x194438801910dd 0xbc0018fd310ca 0x1c402a8003063e))) (q (q (w 0x7544c74019801e 0x122c2be81cb005f 0x33741ce897318c2 0x15603286d90c6e) (w 0x6643d801910e5 0xc8c00a803112fd 0x7bc0ba822f0456 0x72c04981df054e)) (q (w 0x3c36c863719fa 0x174430a401580ca 0x44c406683330396 0x25c05986c7025e) (w 0x64007801510d6 0x7546b3400f90e6 0x1540ba81df064a 0x5603286d90c6e))))) (q (q (q (q (w 0x2822007c00f108d 0x1c6473b8703098a 0x6606282d1018a 0x91a007c00f0039) (w 0x211a018c4d504a2 0x114483400f801e 0x11443f4071807e 0x21fa03cc00300ef)) (q (w 0x15a03ec0030232 0x136c171848d0c46 0x5fc298853d0032 0x21c443f886f000e) (w 0x51c001807900fa 0x34b2003c065001e 0x38a489882b10672 0x6240818f950c9a))) (q (q (w 0x24a42fd80e48033 0x99c69a407992e2 0x135401f85fb081e 0x1e443c80050006) (w 0xe44007814719fa 0x6203cc003000e 0x1c3c43f40199a66 0x3024869407d8006)) (q (w 0x3fc419183291766 0x1fe2d381f703e6 0x3272040c1911c09 0x21e2408cf918ae) (w 0x23e45db806d18de 0x1403280030b12 0x222403a88368113 0x31bc1e3808680eb)))) (q (q (q (w 0x204044807500da 0x1f4438807f10f2 0x162400380790032 0x1e032800f0006) (w 0x3b43ba81fd0a1d 0x72c27485290b4e 0x122c02f8cb1014e 0x1b643b08973002a)) (q (w 0x660078065188e 0x1a9428e8321168d 0x29c09f852f01f2 0x169c41d81d510de) (w 0x1d844b980150916 0x21c401f80650db2 0x56001800f0032 0x77c43c80f92039))) (q (q (w 0x19400c8871002a 0x1c40014007800e 0x18c1df84de802b 0x188c12b8cb919aa) (w 0x20e41a880570282 0x3e546cb8e29054a 0xfc02d890109aa 0x66001871901ba)) (q (w 0x6443289d10105 0xfc4648907002a 0xfcc25b40158006 0x13ec5798fe916de) (w 0x235c0e685cf0016 0xb2005c251060e 0x11446b88990d8e 0xa9416b82cb1f2a))))))) (q (q (q (q (q (q (w 0xca005c0030016 0x20c43240198312 0x6443f89d110d6 0x2e00180150016) (w 0x38a41a880ef10d5 0xb638788c8802b 0x3bc12e82090189 0xce04b81c310ca)) (q (w 0x1c00a887f10d6 0x6401d4015801e 0x19400788d711f2 0x232401d88ea808b) (w 0xc0228ea50032 0x19400780070016 0x39c1864019802a 0x2edc076806d0077))) (q (q (w 0x235c1f488f90166 0x32444384045800a 0xb6022802d10ca 0x21bc03683c70075) (w 0xb443580b301da 0xc00580150032 0x2e0038065001e 0xa00ac18900a9)) (q (w 0x71c17c401982ee 0x4ec2e0800900f6 0x94443586c710ca 0xb61fb88c88013) (w 0xee1c88039002a 0xc2c48027118d 0xec013886e808b 0x19400185890012)))) (q (q (q (w 0x3c003800b002a 0xee1be8c728013 0x224a02ac5fb0431 0xec63240578076) (w 0x15402b813b0a3a 0x2cc66e91310f42 0xc211801910d6 0x23aa02ac6d90c6e)) (q (w 0xb44328c910036 0x72a016c00f002a 0x337489887a10076 0x15401680450166) (w 0x3c31b80150012 0x2c36c800700ca 0xc0208076800f 0x2e23d886c8013))) (q (q (w 0x3c2558009002e 0x26001803f000e 0xc42af8cfd1201 0x94c46d864d0ca6) (w 0x289200ac003007e 0x1c9405282e10fd6 0x94443680030b12 0xda016c00309aa)) (q (w 0x16244438725014a 0xac016800309aa 0x2c0014015802a 0x1c0078009002a) (w 0xefc0b2400980ca 0x1b439e8ad90f16 0x24ec0a78c470d42 0x2e54d8103190e))))) (q (q (q (q (w 0x614005870f12a5 0x109c2c481871de2 0x31fc51e400b8006 0x1a8435185850afa) (w 0x560018589190e 0x2c00a80c7002d 0x3c001858901ae 0x2e0048065000e)) (q (w 0xbcc2b7802f1595 0x16142be828b0d42 0x1943268a95190e 0x22fc43840158db2) (w 0x54432886d0e4a 0xc00780070016 0x23640c08888802f 0x540018589004e))) (q (q (w 0x2c00b8065001e 0x61a004c0070012 0x2e2c480d7007e 0x235a00ac0391189) (w 0x5e00a80691d4a 0x3a9446b86c70269 0x5c036814f01f2 0x61c0058ef1030a)) (q (w 0x2e0018589084e 0x2b3a00bc4230501 0x3dac07c81c90d5a 0x1a40d987731066) (w 0x1b642c484f31de2 0x2322013c0030e4a 0x2c00a802700d2 0xefc67d8a588017)))) (q (q (q (w 0x6140a780f915b2 0x1c94438806d1de2 0x5c13c800b10da 0x24003800f0006) (w 0x1c1dd80028017 0x169c0b240158012 0x21b200bc603087a 0x240254027800e)) (q (w 0x1ac7b5402d804e 0x1f9400b84bd10ca 0x309c85387b50f0e 0x9e41e38fed0242) (w 0xc2c48181005a 0x546588009000e 0x2c0138065001e 0x67409c886a802f))) (q (q (w 0x309c53c8c9d1042 0x9e41e38fed18de 0x32c401380170096 0xc2c4800b002a) (w 0x240038065001e 0xa941e8400790e6 0x2cc0a7839d00a6 0x1b14108833301f2)) (q (w 0x1c43d4009812e 0x35247819030800f 0x2e144cf400b996a 0x563cf8006801f) (w 0xc00a81a500e5 0x17647cd4017908e 0x9e7858bf703be 0x176408a83f51f11)))))) (q (q (q (q (q (w 0x42c78583291f36 0x9a016c51302c2 0x9e03280070216 0x2dc08a402f90d6) (w 0x1c289802d0012 0x75441d8f0e805b 0x1c66e86d90c6e 0x2cc004887900ca)) (q (w 0x21fa004c02d005e 0xb62898589029a 0x15e40c286c90e6d 0x38c09c83cf07f2) (w 0x1c0018583110e 0x15fc03285a7063e 0x1c03286d903aa 0xc62c18006805f))) (q (q (w 0x2400180c70029 0x1a004c87d002e 0x54421a401780ce 0x5746cc8dc702ae) (w 0x544238005034a 0x1c28983370006 0x1940ea8f0e806f 0xf201dc0070db2)) (q (w 0x1f5401d804d15c6 0x1c122806f0f46 0x18dc059913119ba 0x21ac01380650db2) (w 0x2400b8037004e 0x1c0168002802f 0x744234027802e 0x10a016c017003b)))) (q (q (q (w 0x21bc03689e11a72 0xc436872503d2 0x1940858579002a 0x331456d4015800e) (w 0x162400a81bf04d6 0x15e436c800300de 0x56435800700ca 0x224c56b80bd01dd)) (q (w 0x25c0178031110e 0xcdc00180c7002a 0x144c00b8027005a 0x2643e8009000e) (w 0x2200ac003096a 0x6c400bc0031782 0x9e00180090e3e 0x194003912b10d1))) (q (q (w 0x167429e8504805b 0x22f442e8893034a 0xb427383c70b06 0x21bc38f8029000e) (w 0x243658003002e 0x9c4358065002a 0xa400f88f2804f 0x21042128892803f)) (q (w 0x7c3b690c90b06 0xc38f80290216 0x24003801710d6 0x1a00bc027002a) (w 0x2b400bc01721be 0xa4048401f8012 0x1c00f836510d6 0x5c01380150012))))) (q (q (q (q (w 0x2459c8002800f 0x164003c87b000e 0x1a840ba83248013 0x401400980f11f4e) (w 0x1c15d839d01b2 0xb72009c86b00ca 0x20ac77e89051012 0x1c4178fa10fce)) (q (w 0x21fc42380130006 0x3f4c001401390ca 0x21fc001882f108e 0x6f443c40138026) (w 0x3a642938586802b 0xe740c285a101d2 0x208c40180150576 0x197432d893706aa))) (q (q (w 0x1c2c48d4112e6 0x19cc37587290006 0xe6200ac391000e 0x5e00189491ad6) (w 0x56009801510e5 0xfc312876710a9 0xc00a885710b6 0x1400986d9000e)) (q (w 0x7046748878802b 0x384270401f86a2 0x189405a8891123a 0x2b9407481d10336) (w 0xe740c280d50b42 0xd541ae801f0576 0x35044b980170cba 0xc00386730b12)))) (q (q (q (w 0x19cc3758729000a 0x4c4398391000e 0x4e0128847002a 0x56c435800910f1) (w 0x5600988730052 0x1894438846f10f1 0x6d40078065000e 0x2efc00a886f08da)) (q (w 0x19cc856887f1322 0x4c4398029000e 0x13f2007c0050006 0x1c007885d215a) (w 0xc00988730052 0x211c35f8034801f 0x3e0098873001e 0x22c207841f0891))) (q (q (w 0x1c001811f09ae 0x3ac238882c8027 0x40dc001811f0026 0x19cc08b4013800e) (w 0x11c40b84015800e 0x3c00380030b12 0x21c44378017878e 0x311c43f8013002a)) (q (w 0x4e435800f00ca 0x562078ab10235 0x21bc424801710e1 0x311c1a88879002a) (w 0x2443f8065200a 0x4c00380030b12 0x2643e886b001e 0x289c2c38a7d200d))))))))) (q (q (q (q (q (w 0x196c3c288231006 0x16246a089730cba 0x2400780070006 0xca004c86b000a) (w 0x3c43f80ef21e6 0x24059800713ca 0x49476181088027 0x1943128a2b1e82)) (q (w 0x1c0018cdd146a 0x2400986d90166 0x241c88038802b 0x3b40c18fbe802f) (w 0x228c47f88f100c2 0x21ba00fc005000e 0x5400f86bd0036 0xe7c28b83552262))) (q (q (w 0x5c15d8f951926 0xc7c059800f000e 0xa004c0130012 0x3504003400f85ce) (w 0x3c01488790027 0x21b4004c8730012 0x1cec3c1805c801f 0xc047800e802b)) (q (w 0x124436401790d6 0x5e0048003002e 0x1ae4005401b8026 0xc20f80eb038a) (w 0x21c2005c02110f2 0x6c43c8003009e 0x7c051886e803f 0x3c03280070016)))) (q (q (q (w 0x85a005c0170036 0x3e44b280110a7a 0x224428e81ab1886 0x3c2420788ff021e) (w 0x5c0038423007e 0xc00480f311c2 0x3e0028cfd123a 0x14001804f11fd)) (q (w 0x4401180988023 0x247400788f10966 0x162407988cf19fa 0x2400386730006) (w 0x3e002800b002e 0x11a008c0090039 0x1e5c0158fbb01da 0x3d0400480030b12))) (q (q (w 0x1c00b86d90c4a 0x1b480380508037 0x162400d801910de 0x1b643128f410006) (w 0x2c00780111456 0x3e4358007002e 0x144908aef11c1 0x46577887c800b)) (q (w 0x23140148c0d0019 0x1c001800511ce 0x3c00580030022 0xd4407740058012) (w 0x1c032862513ce 0x21cc00280170013 0x9ca005c067000b 0x16dc00a86a10002))))) (q (q (q (w 0x197478789c5198a 0x279c4b9835506ba 0x1b640028625144a 0x19400580071a82) (w 0xd5406a80848003 0x19742bc9005073a 0x415d89731926 0xe4439480050006)) (q (w 0x2c37580070ce6 0x26e2000c86b0d96 0x189436c8bdd198a 0x3600380050016) (w 0xd4400681bb0175 0x1943128a2513ce 0x6000800b000e 0x1fd40a189c50b79))) (q (q (w 0x3d04001806f0b12 0x2c31286d917ba 0x15e419c8007000a 0x18944f380010216) (w 0x74002800b000e 0x6435800100ca 0x21f400080090015 0x1bc574887e8003)) (q (w 0x4c00080050006 0x802910f2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h31 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,Z1785,Z2682⟩,⟨⟨Z181,Z3963,Z181,Z181⟩,(R u85 Z1112 85),(R u37 Z1959 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,(R u121 Z1274 121),(R u10 Z2124 10),Z3200⟩,⟨(R Z775 u111 111),Z1584,(R u47 Z2400 47),Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R Z1817 u97 97),Z2699⟩,⟨⟨Z332,Z4022,Z332,Z332⟩,(R u85 Z1171 85),Z2017,(R u57 Z2927 57)⟩,⟨⟨Z541,Z4145,Z541,Z541⟩,Z1355,(R Z2220 u108 108),Z3308⟩,⟨Z808,Z1634,(R (R Z2486 u108 108) u111 111),Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3911,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),Z1860,Z2793⟩,⟨⟨(R Z377 u136 136),Z4046,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1203,Z2043,(R u121 Z3029 121)⟩,⟨Z560,(R u85 Z1478 85),Z2332,Z3327⟩,⟨Z897,Z1723,Z2580,Z3613⟩⟩,⟨⟨⟨Z155,Z3937,Z155,Z155⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1226,Z2060,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z656,(R Z1521 u14 14),(R Z2377 u78 78),Z3420⟩,⟨Z927,Z1753,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z1796,Z2686⟩,⟨⟨Z185,Z3969,Z185,Z185⟩,(R u21 Z1141 21),(R u37 Z1970 37),Z2901⟩,⟨⟨Z521,Z4124,Z521,Z521⟩,Z1288,(R (R Z2164 u108 108) u122 122),(R Z3207 u122 122)⟩,⟨Z783,Z1596,Z2435,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,Z1825,Z2766⟩,⟨⟨Z336,Z4026,Z336,Z336⟩,Z1188,Z2023,(R u121 Z2936 121)⟩,⟨⟨Z545,Z4152,Z545,Z545⟩,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u47 (R u37 Z2278 37) 47),(R Z3312 u127 127)⟩,⟨Z812,Z1642,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3919,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u92 92),(R Z1869 u108 108),Z2797⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,Z1214,Z2047,(R Z3050 u127 127)⟩,⟨(R u10 Z566 10),(R u85 Z1488 85),Z2343,Z3353⟩,⟨Z901,Z1727,(R Z2589 u122 122),Z3639⟩⟩,⟨⟨⟨Z159,(R (R Z3944 u14 14) u78 78),Z159,Z159⟩,(R u21 Z1084 21),(R u37 Z1914 37),Z2842⟩,⟨⟨(R u10 Z469 10),Z4077,(R u10 Z469 10),(R u10 Z469 10)⟩,Z1230,(R u57 Z2070 57),(R (R Z3155 u117 117) u127 127)⟩,⟨(R (R Z666 u69 69) u78 78),Z1527,(R Z2381 u78 78),Z3428⟩,⟨(R Z932 u81 81),Z1757,Z2643,Z3694⟩⟩⟩,⟨⟨⟨⟨Z35,Z3811,Z35,Z35⟩,Z971,Z1800,Z2690⟩,⟨⟨Z189,Z3973,Z189,Z189⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2908⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2169 u74 74) u108 108) u122 122),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z794,Z1606,Z2450,Z3500⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3901,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2770⟩,⟨⟨(R Z348 u69 69),Z4032,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1193,Z2029,(R u121 Z2940 121)⟩,⟨Z550,(R Z1390 u92 92),(R u47 (R u37 Z2290 37) 47),Z3317⟩,⟨Z822,Z1652,Z2548,Z3553⟩⟩,⟨⟨⟨Z139,Z3925,Z139,Z139⟩,(R u21 Z1050 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4058,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1218,Z2052,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z596,Z1500,(R Z2354 u14 14),Z3384⟩,⟨(R Z908 u17 17),Z1732,Z2594,Z3645⟩⟩,⟨⟨⟨Z172,(R (R Z3950 u14 14) u78 78),Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1935 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u10 Z479 10),Z4106,(R u10 Z479 10),(R u10 Z479 10)⟩,(R u57 Z1245 57),(R Z2086 u33 33),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z725,Z1539,(R u63 (R u47 Z2388 47) 63),Z3445⟩,⟨Z942,(R Z1763 u97 97),Z2674,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3821,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z982,Z1810,Z2694⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3979,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R u57 Z2923 57)⟩,⟨⟨Z533,Z4137,Z533,Z533⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3304⟩,⟨(R Z798 u14 14),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R (R Z2482 u108 108) u111 111),Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z1847,(R Z2778 u53 53)⟩,⟨⟨Z372,Z4039,Z372,Z372⟩,Z1199,Z2033,(R u121 Z2944 121)⟩,⟨Z556,(R u21 Z1452 21),(R u101 Z2322 101),Z3322⟩,⟨(R Z829 u78 78),Z1656,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3598⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,(R u85 Z1066 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2813⟩,⟨⟨(R u1 Z417 1),Z4067,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2056,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z1511,Z2366,Z3413⟩,⟨Z923,Z1749,Z2613,Z3663⟩⟩,⟨⟨⟨Z176,(R (R Z3954 u14 14) u78 78),Z176,Z176⟩,(R u85 Z1108 85),(R u101 Z1939 101),Z2869⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R Z1256 u17 17),(R u121 Z2102 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z752,(R Z1550 u78 78),(R u63 (R u47 Z2394 47) 63),Z3469⟩,⟨Z946,Z1773,Z2678,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u17 17),(R Z1787 u33 33),Z2683⟩,⟨⟨Z182,Z3964,Z182,Z182⟩,Z1129,(R u47 (R u37 Z1960 37) 47),Z2886⟩,⟨⟨Z518,Z4120,Z518,Z518⟩,(R u121 Z1277 121),(R u10 Z2135 10),Z3204⟩,⟨(R Z776 u111 111),Z1585,(R u63 (R u47 Z2401 47) 63),Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z990,Z1818,Z2753⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,Z1180,Z2019,(R u57 Z2928 57)⟩,⟨⟨Z542,Z4146,Z542,Z542⟩,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R Z2221 u108 108) u111 111),Z3309⟩,⟨Z809,Z1635,(R Z2487 u108 108),Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3914,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R Z1865 u108 108),Z2794⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,Z1205,Z2044,(R u121 Z3039 121)⟩,⟨Z562,(R u85 Z1481 85),Z2335,Z3328⟩,⟨Z898,Z1724,Z2583,Z3632⟩⟩,⟨⟨⟨Z156,Z3938,Z156,Z156⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R Z2829 u53 53)⟩,⟨⟨(R Z455 u74 74),Z4072,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1227,Z2061,(R u121 Z3137 121)⟩,⟨Z657,(R Z1524 u14 14),(R Z2378 u78 78),Z3424⟩,⟨Z928,Z1754,Z2630,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1797,Z2687⟩,⟨⟨Z186,Z3970,Z186,Z186⟩,(R u21 Z1142 21),(R u47 (R u37 Z1972 37) 47),Z2902⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,(R u10 Z1294 10),(R (R (R Z2166 u74 74) u108 108) u122 122),(R Z3209 u122 122)⟩,⟨Z784,(R Z1601 u127 127),(R u47 Z2437 47),Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3896 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1831,Z2767⟩,⟨⟨Z343,Z4027,Z343,Z343⟩,Z1189,Z2025,(R u121 Z2937 121)⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1384,(R u37 Z2281 37),(R Z3313 u127 127)⟩,⟨Z813,Z1646,(R u121 Z2516 121),Z3548⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u92 92),(R Z1870 u108 108),(R Z2801 u117 117)⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,Z1215,Z2048,Z3052⟩,⟨(R u10 Z567 10),(R u85 Z1490 85),Z2346,Z3357⟩,⟨Z903,Z1728,(R Z2591 u122 122),Z3641⟩⟩,⟨⟨⟨Z160,(R (R Z3945 u14 14) u78 78),Z160,Z160⟩,(R u21 Z1085 21),(R u101 Z1932 101),Z2851⟩,⟨⟨(R u10 Z473 10),Z4103,(R u10 Z473 10),(R u10 Z473 10)⟩,Z1235,(R u57 Z2074 57),Z3158⟩,⟨(R (R Z668 u69 69) u78 78),Z1530,(R u47 Z2383 47),Z3430⟩,⟨(R Z934 u81 81),Z1758,Z2644,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3816,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z972,Z1801,Z2691⟩,⟨⟨Z190,Z3974,Z190,Z190⟩,(R u85 Z1158 85),(R u101 Z1988 101),Z2909⟩,⟨⟨Z530,Z4131,Z530,Z530⟩,Z1319,Z2170,Z3301⟩,⟨Z795,Z1620,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3902,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2771⟩,⟨⟨(R Z349 u69 69),Z4034,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1194,Z2030,(R u121 Z2941 121)⟩,⟨Z551,(R Z1391 u92 92),(R u47 (R u37 Z2291 37) 47),Z3318⟩,⟨Z823,(R Z1653 u92 92),Z2551,Z3555⟩⟩,⟨⟨⟨Z141,Z3928,Z141,Z141⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1889 101),Z2806⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4061,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1219,Z2053,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R (R Z612 u74 74) u92 92),Z1501,Z2356,Z3385⟩,⟨Z920,(R Z1734 u33 33),Z2606,Z3649⟩⟩,⟨⟨⟨Z173,(R (R Z3951 u14 14) u78 78),Z173,Z173⟩,(R u85 Z1105 85),(R u101 Z1936 101),Z2859⟩,⟨⟨(R (R u10 Z480 10) u14 14),Z4107,(R (R u10 Z480 10) u14 14),(R (R u10 Z480 10) u14 14)⟩,(R u57 Z1248 57),(R u121 Z2093 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u47 Z728 47),Z1541,(R u47 Z2389 47),Z3446⟩,⟨Z943,Z1765,Z2675,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3822,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z983 u81 81),Z1811,Z2696⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4017,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u85 Z1168 85),(R Z2009 u111 111),(R u57 Z2924 57)⟩,⟨⟨Z534,Z4139,Z534,Z534⟩,(R (R Z1339 u74 74) u122 122),(R (R Z2217 u108 108) u111 111),Z3305⟩,⟨(R Z799 u14 14),(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R Z2483 u108 108) u111 111),Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,Z1850,Z2790⟩,⟨⟨Z373,Z4041,Z373,Z373⟩,Z1200,Z2034,(R (R u121 Z2945 121) u122 122)⟩,⟨Z557,(R u21 Z1456 21),(R Z2325 u111 111),Z3323⟩,⟨Z883,(R Z1657 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3601⟩⟩,⟨⟨⟨Z150,Z3932,Z150,Z150⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1905,(R u63 Z2814 63)⟩,⟨⟨(R u1 Z420 1),Z4068,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1223,Z2057,(R u57 Z3111 57)⟩,⟨(R (R Z616 u92 92) u108 108),Z1513,Z2367,Z3415⟩,⟨Z924,Z1750,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3665⟩⟩,⟨⟨⟨Z177,(R (R Z3957 u14 14) u78 78),Z177,Z177⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,(R u121 Z1265 121),(R u121 Z2106 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z753,(R Z1551 u78 78),(R u47 Z2395 47),Z3470⟩,⟨Z953,Z1774,Z2679,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z959 u17 17),(R Z1788 u33 33),Z2684⟩,⟨⟨Z183,Z3965,Z183,Z183⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2888⟩,⟨⟨Z519,Z4121,Z519,Z519⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨Z777,Z1587,(R u63 (R u47 Z2402 47) 63),Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z992,Z1819,Z2764⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,Z1182,Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R Z2222 u111 111),Z3310⟩,⟨Z810,Z1636,Z2488,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R Z1866 u108 108),Z2795⟩,⟨⟨Z401,Z4050,Z401,Z401⟩,Z1206,Z2045,(R u121 Z3040 121)⟩,⟨Z564,(R u85 Z1482 85),Z2340,Z3351⟩,⟨Z899,Z1725,Z2586,Z3633⟩⟩,⟨⟨⟨Z157,(R (R Z3940 u14 14) u78 78),Z157,Z157⟩,(R u21 Z1081 21),(R u37 Z1911 37),Z2838⟩,⟨⟨(R u10 Z462 10),Z4075,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1228,Z2064,(R u121 Z3138 121)⟩,⟨Z660,(R Z1525 u14 14),(R Z2379 u78 78),Z3425⟩,⟨Z929,Z1755,Z2641,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1798,Z2688⟩,⟨⟨Z187,Z3971,Z187,Z187⟩,(R (R Z1154 u31 31) u151 151),(R u47 (R u37 Z1973 37) 47),Z2906⟩,⟨⟨Z524,Z4126,Z524,Z524⟩,(R u10 Z1296 10),(R (R (R Z2167 u74 74) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨Z785,(R Z1603 u127 127),(R u47 Z2439 47),Z3496⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3897,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2768⟩,⟨⟨Z344,Z4030,Z344,Z344⟩,Z1190,Z2026,(R u121 Z2938 121)⟩,⟨Z547,(R Z1388 u92 92),(R u37 Z2284 37),(R Z3314 u127 127)⟩,⟨Z820,Z1647,Z2541,Z3550⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u37 Z1873 37),(R Z2802 u117 117)⟩,⟨⟨Z405,Z4056,Z405,Z405⟩,Z1216,Z2049,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u10 Z576 10),(R u85 Z1493 85),(R Z2351 u14 14),Z3372⟩,⟨(R Z904 u17 17),Z1729,(R Z2592 u122 122),Z3642⟩⟩,⟨⟨⟨Z161,(R (R Z3946 u14 14) u78 78),Z161,Z161⟩,(R u21 Z1086 21),(R u101 Z1933 101),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u10 Z474 10),Z4104,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u57 Z1239 57),(R u57 Z2076 57),Z3166⟩,⟨(R (R Z669 u69 69) u78 78),Z1533,(R u63 (R u47 Z2385 47) 63),Z3441⟩,⟨Z936,(R Z1760 u97 97),Z2645,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,Z1808,Z2692⟩,⟨⟨Z191,Z3977,Z191,Z191⟩,(R u85 Z1159 85),(R u101 Z1996 101),Z2910⟩,⟨⟨Z531,Z4133,Z531,Z531⟩,(R (R Z1336 u92 92) u122 122),(R u47 Z2183 47),Z3302⟩,⟨Z796,(R (R (R Z1627 u28 28) u31 31) u160 160),Z2475,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1018,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2776 u53 53)⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1195,Z2031,(R u121 Z2942 121)⟩,⟨Z554,(R Z1392 u92 92),(R u101 Z2310 101),Z3319⟩,⟨(R Z824 u78 78),(R Z1654 u92 92),Z2560,Z3559⟩⟩,⟨⟨⟨Z146,Z3929,Z146,Z146⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R u63 Z2811 63)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4062,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1220,Z2054,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨(R (R Z613 u74 74) u108 108),Z1504,Z2358,Z3390⟩,⟨Z921,(R Z1735 u33 33),Z2607,Z3651⟩⟩,⟨⟨⟨Z174,(R (R Z3952 u14 14) u78 78),Z174,Z174⟩,(R u85 Z1106 85),(R u101 Z1937 101),Z2862⟩,⟨⟨(R (R u10 Z481 10) u14 14),Z4110,(R (R u10 Z481 10) u14 14),(R (R u10 Z481 10) u14 14)⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u47 Z731 47),Z1544,(R u63 (R u47 Z2390 47) 63),Z3447⟩,⟨Z944,Z1770,Z2676,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3823,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z985 u81 81),(R Z1813 u97 97),Z2697⟩,⟨⟨(R Z326 u5 5),Z4018,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1169 85),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R Z2218 u108 108) u111 111),Z3306⟩,⟨(R Z800 u14 14),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R Z2484 u108 108) u111 111),Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1031,Z1851,Z2791⟩,⟨⟨(R Z374 u136 136),Z4042,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1201,Z2035,(R u121 Z3027 121)⟩,⟨Z558,(R (R Z1470 u31 31) u157 157),Z2329,Z3325⟩,⟨Z894,(R Z1658 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3603⟩⟩,⟨⟨⟨Z151,Z3933,Z151,Z151⟩,Z1076,(R u37 Z1906 37),(R u63 Z2815 63)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1224,Z2058,(R u57 Z3112 57)⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1515,Z2369,Z3417⟩,⟨Z925,Z1751,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨Z178,(R (R Z3958 u14 14) u78 78),Z178,Z178⟩,(R u85 Z1110 85),Z1957,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u121 Z1268 121),(R u121 Z2109 121),Z3187⟩,⟨Z755,Z1580,(R u63 (R u47 Z2398 47) 63),Z3472⟩,⟨Z954,Z1775,Z2680,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3767,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z962 u17 17),(R Z1791 u33 33),Z2685⟩,⟨⟨Z184,Z3966,Z184,Z184⟩,(R u21 Z1133 21),(R u47 (R u37 Z1969 37) 47),Z2897⟩,⟨⟨Z520,Z4122,Z520,Z520⟩,(R Z1282 u81 81),Z2148,(R Z3206 u122 122)⟩,⟨Z782,Z1591,(R u47 Z2404 47),Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,Z1822,Z2765⟩,⟨⟨Z335,Z4025,Z335,Z335⟩,Z1187,Z2022,(R u121 Z2935 121)⟩,⟨⟨Z544,Z4151,Z544,Z544⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,(R Z3311 u127 127)⟩,⟨Z811,Z1640,(R u57 Z2490 57),Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3918 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u92 92),(R Z1868 u108 108),Z2796⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,Z1213,Z2046,(R u121 Z3041 121)⟩,⟨Z565,(R u85 Z1487 85),Z2341,Z3352⟩,⟨Z900,Z1726,(R Z2588 u122 122),Z3635⟩⟩,⟨⟨⟨Z158,(R (R Z3943 u14 14) u78 78),Z158,Z158⟩,(R u21 Z1083 21),(R u37 Z1913 37),Z2839⟩,⟨⟨(R u10 Z463 10),Z4076,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1229,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨(R (R Z665 u69 69) u78 78),(R Z1526 u14 14),(R Z2380 u78 78),Z3427⟩,⟨(R Z930 u81 81),Z1756,Z2642,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3810,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z970,Z1799,Z2689⟩,⟨⟨Z188,Z3972,Z188,Z188⟩,(R u85 Z1156 85),(R u101 Z1985 101),Z2907⟩,⟨⟨Z528,Z4129,Z528,Z528⟩,(R u10 Z1305 10),(R (R Z2168 u74 74) u122 122),(R u63 (R u47 Z3225 47) 63)⟩,⟨Z787,(R Z1605 u127 127),(R u47 Z2444 47),Z3498⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z1841 u52 52) u164 164),Z2769⟩,⟨⟨(R Z347 u69 69),Z4031,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1191,Z2028,(R u121 Z2939 121)⟩,⟨Z548,(R Z1389 u92 92),(R u47 (R u37 Z2287 37) 47),(R Z3315 u127 127)⟩,⟨Z821,Z1648,Z2547,Z3551⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u37 Z1879 37),(R Z2803 u117 117)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,Z1217,Z2051,(R (R Z3100 u92 92) u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1496,(R Z2353 u14 14),Z3376⟩,⟨(R Z906 u17 17),Z1730,(R Z2593 u122 122),Z3644⟩⟩,⟨⟨⟨Z163,(R (R Z3949 u14 14) u78 78),Z163,Z163⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u10 Z475 10),Z4105,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3178⟩,⟨Z724,Z1537,(R u47 Z2387 47),Z3443⟩,⟨Z941,(R Z1761 u97 97),Z2646,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,Z1809,Z2693⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3978,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1166 85),(R u101 Z1997 101),Z2911⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u47 Z2188 47),Z3303⟩,⟨Z797,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2477,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1019,Z1845,(R Z2777 u53 53)⟩,⟨⟨Z371,Z4038,Z371,Z371⟩,Z1197,Z2032,(R u121 Z2943 121)⟩,⟨Z555,Z1393,(R u101 Z2311 101),Z3321⟩,⟨(R Z827 u78 78),(R Z1655 u92 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3560⟩⟩,⟨⟨⟨Z148,Z3930,Z148,Z148⟩,(R u85 Z1062 85),(R u101 Z1895 101),Z2812⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4063,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,Z1221,Z2055,Z3105⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1507,Z2361,Z3412⟩,⟨Z922,(R Z1737 u33 33),Z2610,Z3661⟩⟩,⟨⟨⟨Z175,(R (R Z3953 u14 14) u78 78),Z175,Z175⟩,(R u85 Z1107 85),(R u101 Z1938 101),Z2863⟩,⟨⟨(R (R u10 Z484 10) u14 14),Z4111,(R (R u10 Z484 10) u14 14),(R (R u10 Z484 10) u14 14)⟩,(R u57 Z1254 57),(R u121 Z2100 121),(R (R Z3182 u64 64) u190 190)⟩,⟨Z751,(R Z1547 u78 78),(R u63 (R u47 Z2392 47) 63),Z3449⟩,⟨Z945,Z1771,Z2677,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z988 u81 81),(R Z1814 u97 97),Z2698⟩,⟨⟨Z331,Z4019,Z331,Z331⟩,(R u85 Z1170 85),Z2016,(R u57 Z2926 57)⟩,⟨⟨Z539,Z4144,Z539,Z539⟩,Z1341,(R (R Z2219 u108 108) u111 111),Z3307⟩,⟨(R Z801 u14 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2485 u111 111),Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3910,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1034,Z1854,Z2792⟩,⟨⟨(R Z375 u136 136),Z4043,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1202,Z2042,(R u121 Z3028 121)⟩,⟨Z559,(R u85 Z1475 85),Z2330,Z3326⟩,⟨Z896,Z1712,Z2579,Z3604⟩⟩,⟨⟨⟨Z152,Z3936,Z152,Z152⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u63 Z2823 63)⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1225,Z2059,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z640 u5 5) u14 14),Z1518,Z2372,Z3418⟩,⟨Z926,Z1752,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨Z180,(R (R Z3959 u14 14) u78 78),Z180,Z180⟩,(R u85 Z1111 85),Z1958,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,(R u121 Z1271 121),Z2117,Z3192⟩,⟨(R Z772 u111 111),Z1582,(R u63 (R u47 Z2399 47) 63),Z3473⟩,⟨Z955,Z1782,Z2681,Z3753⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
