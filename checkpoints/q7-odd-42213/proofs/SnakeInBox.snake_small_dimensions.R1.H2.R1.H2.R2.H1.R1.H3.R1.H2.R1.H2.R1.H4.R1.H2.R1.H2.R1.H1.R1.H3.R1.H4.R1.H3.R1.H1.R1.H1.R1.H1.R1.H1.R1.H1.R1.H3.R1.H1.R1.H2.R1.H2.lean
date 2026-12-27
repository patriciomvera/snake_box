import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2715249 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 20804059158) (lf 843817) (lf 126455917625396)) (node (lf 7748434236364146507923) (lf 745549) (lf 1711436586065690716) (lf 7748434236364146507923)) (node (lf 7969822190145161560200) (lf 1761367) (lf 3309861) (lf 7969822190145161560200)) (node (lf 3288703013) (lf 139103053652125) (lf 3539313) (lf 3288703013))) (node (node (lf 13221601413) (lf 1548349) (lf 138554371571884) (lf 136353669906516)) (node (lf 46732801187861) (lf 13758931085) (lf 2089087) (lf 46732801187861)) (node (lf 157236471218190) (lf 119311441764505) (lf 3424567) (lf 157236471218190)) (node (lf 11142328842871013425166) (lf 8523604055) (lf 3539325) (lf 11142328842871013425166))) (node (node (lf 13355835527) (lf 139100905971869) (lf 1007667) (lf 138553901154406)) (node (lf 117110136348821) (lf 16040714383) (lf 141304224751841) (lf 117110136348821)) (node (lf 125906229502117) (lf 16846119067) (lf 3342663) (lf 125906229502117)) (node (lf 401425) (lf 141302345490593) (lf 123155503644696) (lf 401425))) (node (node (lf 95118293082253) (lf 125908377247941) (lf 16711876792) (lf 95118293082253)) (node (lf 5838659591) (lf 14430134419) (lf 3514795) (lf 5838659591)) (node (lf 126455515504774) (lf 105181121531399715726983196) (lf 3539287) (lf 126455515504774)) (node (lf 1387141674136125460) (lf 1062975421309026468) (lf 139648446742556) (lf 1387141674136125460)))) (node (node (node (lf 9798992004) (lf 136901614182553) (lf 991273) (lf 1736788)) (node (lf 46730922074131) (lf 1794255) (lf 141304224768237) (lf 46730922074131)) (node (lf 119859250946194) (lf 1540282755446259734) (lf 3195179) (lf 119859250946194)) (node (lf 12685025453) (lf 69825498701915) (lf 3408249) (lf 12685025453))) (node (node (lf 1105927) (lf 4094074925) (lf 8523735087) (lf 125358687682646)) (node (lf 99516071190675) (lf 5436465223) (lf 210015244632158) (lf 99516071190675)) (node (lf 123705863905425) (lf 136904298930389) (lf 3391803) (lf 123705863905425)) (node (lf 12819226791) (lf 123710025162959) (lf 3441023) (lf 12819226791))) (node (node (lf 7305658333200028598407) (lf 1135011022429847708) (lf 2056403) (lf 139654889193596)) (node (lf 1677910035) (lf 53331750395921) (lf 3162371) (lf 1677910035)) (node (lf 1368103) (lf 68725987057755) (lf 3293515) (lf 1368103)) (node (lf 1466419) (lf 141302345441441) (lf 138548666662936) (lf 1466419))) (node (node (lf 113261375774854) (lf 116561924366468) (lf 8389615707) (lf 113261375774854)) (node (lf 117657878806662) (lf 1531274456545771588) (lf 3178761) (lf 117657878806662)) (node (lf 10920688686960707141640) (lf 139103322218715) (lf 3318163) (lf 10920688686960707141640)) (node (lf 101716973740181) (lf 6912794663) (lf 117659019165736) (lf 101716973740181)))) (node (node (node (lf 2483200005) (lf 1531963) (lf 8389500973) (lf 1884262)) (node (lf 15944596496389) (lf 6241755205) (lf 141304224653533) (lf 15944596496389)) (node (lf 121506840682637) (lf 118211661586583) (lf 3457327) (lf 121506840682637)) (node (lf 15906218149) (lf 6510338135) (lf 3539321) (lf 15906218149))) (node (node (lf 1543626759) (lf 8389107757) (lf 131407076245678) (lf 125359358771296)) (node (lf 117110136283283) (lf 7449862223) (lf 1153061709118554334) (lf 117110136283283)) (node (lf 55528894308389) (lf 1008925627905638552) (lf 3440961) (lf 55528894308389)) (node (lf 1450033) (lf 140202699579599) (lf 1179664) (lf 1450033))) (node (node (lf 22541666230281) (lf 2621500) (lf 1728691) (lf 22541666230281)) (node (lf 5838675991) (lf 6107603027) (lf 3260675) (lf 5838675991)) (node (lf 3154436103) (lf 53332555767885) (lf 3424597) (lf 3154436103)) (node (lf 417811) (lf 9445746396616225063072) (lf 1277980) (lf 417811))) (node (node (lf 7674638256168252850312) (lf 56630687883271) (lf 17114833147) (lf 7674638256168252850312)) (node (lf 153933305790472) (lf 121510330785989) (lf 3375385) (lf 153933305790472)) (node (lf 828755251310133384) (lf 123709890928845) (lf 3473761) (lf 828755251310133384)) (node (lf 846777897163571364) (lf 130857387704518) (lf 136350717116456) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 16845873339) (lf 139104127590573) (lf 117661971955796)) (node (lf 46730922074117) (lf 14027432133) (lf 1153060609606910140) (lf 46730922074117)) (node (lf 1812127759) (lf 999917878962077846) (lf 3506485) (lf 1812127759)) (node (lf 1433647) (lf 69825364451415) (lf 3391869) (lf 1433647))) (node (node (lf 10134560903) (lf 139100906021045) (lf 7449747505) (lf 139653010145376)) (node (lf 99516071190661) (lf 16040730831) (lf 1148555359906676926) (lf 99516071190661)) (node (lf 125905692598437) (lf 14967087323) (lf 3547567) (lf 125905692598437)) (node (lf 3288703017) (lf 193520556818524) (lf 98966247473176) (lf 3288703017))) (node (node (lf 92918464454789) (lf 1613893) (lf 141303956054201) (lf 92918464454789)) (node (lf 188435) (lf 14430150867) (lf 3350935) (lf 188435)) (node (lf 127005338443943) (lf 53332555702301) (lf 3359063) (lf 127005338443943)) (node (lf 102266662445202) (lf 130307497435301) (lf 125354795368476) (lf 102266662445202))) (node (node (lf 10134659219) (lf 127008023044231) (lf 17114816699) (lf 10134659219)) (node (lf 7969714099905612644488) (lf 990910679573217428) (lf 3522841) (lf 7969714099905612644488)) (node (lf 1433773) (lf 139103322218653) (lf 3342691) (lf 1433773)) (node (lf 846777897163456660) (lf 1071983720075411622) (lf 116560312827956) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 101716973658265) (lf 8121016361) (lf 136351522422836)) (node (lf 1220629) (lf 181425459019852) (lf 1711436586065690684) (lf 1220629)) (node (lf 3959660571) (lf 1540282755446358086) (lf 3211559) (lf 3959660571)) (node (lf 4094042157) (lf 9298167940976811278492) (lf 3539315) (lf 4094042157))) (node (node (lf 11074183301) (lf 4094124085) (lf 1957999) (lf 138552693194836)) (node (lf 46732801122309) (lf 15906611405) (lf 1720444884832075870) (lf 46732801122309)) (node (lf 88521223381137) (lf 136904298930391) (lf 3506487) (lf 88521223381137)) (node (lf 11879702695) (lf 8523604047) (lf 3359103) (lf 11879702695))) (node (node (lf 11208417415) (lf 139100905906333) (lf 679987) (lf 139653412798566)) (node (lf 117110136283269) (lf 1712209) (lf 141304291885280) (lf 117110136283269)) (node (lf 125906229436549) (lf 9224371956933029675162) (lf 3162443) (lf 125906229436549)) (node (lf 97318390276241) (lf 141302345474265) (lf 125354526933016) (lf 97318390276241))) (node (node (lf 918828892453707908) (lf 117111747289221) (lf 140754200232120) (lf 918828892453707908)) (node (lf 118207768879251) (lf 981902380739747986) (lf 3547567) (lf 118207768879251)) (node (lf 1384489) (lf 105181121517887267174711324) (lf 3178845) (lf 1384489)) (node (lf 1387137825643986964) (lf 129757741613220) (lf 98967321215016) (lf 1387137825643986964)))) (node (node (node (lf 1409359877) (lf 101716906541208) (lf 1941613) (lf 1753174)) (node (lf 29139004465171) (lf 14631420108) (lf 141304224768221) (lf 29139004465171)) (node (lf 1286173) (lf 119311441748167) (lf 3244331) (lf 1286173)) (node (lf 15906250925) (lf 6510338139) (lf 3424633) (lf 15906250925))) (node (node (lf 1543577607) (lf 4094074909) (lf 140203773452495) (lf 136353804124246)) (node (lf 117108257235091) (lf 6376005711) (lf 141304358985967) (lf 117108257235091)) (node (lf 1351717) (lf 123709622493337) (lf 3350935) (lf 1351717)) (node (lf 11745419407) (lf 140202833862871) (lf 3506559) (lf 11745419407))) (node (node (lf 1122313) (lf 12819316910) (lf 2056371) (lf 1122313)) (node (lf 1677910035) (lf 6510223377) (lf 3187075) (lf 1677910035)) (node (lf 3154452519) (lf 53332555816989) (lf 3342667) (lf 3154452519)) (node (lf 434227) (lf 9445746397716005191888) (lf 139648178307096) (lf 434227))) (node (node (lf 44533509398537) (lf 125358017388676) (lf 8389615675) (lf 44533509398537)) (node (lf 1253401) (lf 1531274456545771540) (lf 3293453) (lf 1253401)) (node (lf 101716168335525) (lf 139103053766869) (lf 3375457) (lf 101716168335525)) (node (lf 99517816152213) (lf 61029808136231) (lf 123156577386536) (lf 99517816152213)))) (node (node (node (lf 4630683653) (lf 11585104750433446281242) (lf 68726792429645) (lf 2031736)) (node (lf 29139004497941) (lf 7315497029) (lf 141304224653501) (lf 29139004497941)) (node (lf 8117288054694580748428) (lf 999917878962176198) (lf 3375413) (lf 8117288054694580748428)) (node (lf 15906349229) (lf 69825498701903) (lf 3187075) (lf 15906349229))) (node (node (lf 2617434119) (lf 8389107741) (lf 139654017433774) (lf 126458870415456)) (node (lf 86321931657349) (lf 6375989263) (lf 1153061709118554302) (lf 86321931657349)) (node (lf 55528894275589) (lf 1117015867454554264) (lf 3473729) (lf 55528894275589)) (node (lf 3288719401) (lf 1008928926708973774) (lf 136349106503696) (lf 3288719401))) (node (node (lf 9740061023700435124228) (lf 21475328048) (lf 137454121795762) (lf 9740061023700435124228)) (node (lf 1677910023) (lf 5704933395) (lf 3293443) (lf 1677910023)) (node (lf 6912532487) (lf 68725987057749) (lf 3473749) (lf 6912532487)) (node (lf 12550840499) (lf 194620404039779) (lf 116558702215196) (lf 12550840499))) (node (node (lf 7674638256168252833928) (lf 1468229558850871302) (lf 16980599003) (lf 7674638256168252833928)) (node (lf 153933305774088) (lf 117112149942421) (lf 3408153) (lf 153933305774088)) (node (lf 828759099802173576) (lf 139103322218709) (lf 3490145) (lf 828759099802173576)) (node (lf 846777897163571348) (lf 130857387704486) (lf 138549740404776) (lf 846777897163571348)))) (node (node (node (lf 11074084997) (lf 12819325107) (lf 130307497500845) (lf 123159530176596)) (node (lf 46732801155093) (lf 15906513101) (lf 1153060609606779068) (lf 46732801155093)) (node (lf 6375563287) (lf 999917328870719638) (lf 3522869) (lf 6375563287)) (node (lf 3288719399) (lf 6376087639) (lf 3416479) (lf 3288719399))) (node (node (lf 11208302727) (lf 139100906021021) (lf 663601) (lf 126459138850916)) (node (lf 117110136316053) (lf 14966972615) (lf 141304359002361) (lf 117110136316053)) (node (lf 99517145063557) (lf 14832853203) (lf 3178821) (lf 99517145063557)) (node (lf 401453) (lf 1585320401457348688) (lf 1245208) (lf 401453))) (node (node (lf 92919001325701) (lf 55531042086981) (lf 17181909208) (lf 92919001325701)) (node (lf 5838659603) (lf 14698586323) (lf 3416479) (lf 5838659603)) (node (lf 127004935774343) (lf 68725987057693) (lf 3408215) (lf 127004935774343)) (node (lf 1482805) (lf 129757741859012) (lf 126454307012636) (lf 1482805))) (node (node (lf 12013707411) (lf 117661570228358) (lf 16846119099) (lf 12013707411)) (node (lf 7969822190145161576596) (lf 972894631594852500) (lf 3326235) (lf 7969822190145161576596)) (node (lf 1532077) (lf 139103053717709) (lf 3285391) (lf 1532077)) (node (lf 20804157478) (lf 843877) (lf 117659824472116) (lf 20804157478))))) (node (node (node (node (lf 1204357) (lf 136901614280873) (lf 991333) (lf 138550545711156)) (node (lf 15944596496403) (lf 1695949) (lf 1711436586065559612) (lf 15944596496403)) (node (lf 10404369013426366930962) (lf 1540282755446358038) (lf 3309863) (lf 10404369013426366930962)) (node (lf 7315267629) (lf 1826911) (lf 3252619) (lf 7315267629))) (node (node (lf 13221666949) (lf 4094124061) (lf 8523735143) (lf 139652204838996)) (node (lf 83418980732527781374738436) (lf 15906480269) (lf 210015244730478) (lf 83418980732527781374738436)) (node (lf 123705863938201) (lf 123709622509721) (lf 3522871) (lf 123705863938201)) (node (lf 11879702671) (lf 123710025195735) (lf 3383707) (lf 11879702671))) (node (node (lf 13355901063) (lf 851282596235411612) (lf 1666398938913718322) (lf 138555109113976)) (node (lf 6641530511650192507012) (lf 6510223439) (lf 141304291852512) (lf 6641530511650192507012)) (node (lf 810742502202318980) (lf 1810525) (lf 3244363) (lf 810742502202318980)) (node (lf 97318457409704) (lf 141302345474257) (lf 126454038577176) (lf 97318457409704))) (node (node (lf 5301985295) (lf 125907840311429) (lf 2056315) (lf 5301985295)) (node (lf 118207768879239) (lf 1744981) (lf 3358983) (lf 118207768879239)) (node (lf 26940786663461) (lf 105181121531399715324264476) (lf 3277149) (lf 26940786663461)) (node (lf 1387141674136010772) (lf 1892455) (lf 1376296) (lf 1387141674136010772)))) (node (node (node (lf 2483101701) (lf 136351858458792) (lf 8389501029) (lf 1835104)) (node (lf 46731190509587) (lf 6241787981) (lf 141304224768189) (lf 46731190509587)) (node (lf 51129237069845) (lf 122610110881991) (lf 3309867) (lf 51129237069845)) (node (lf 12684992677) (lf 53332690001999) (lf 3449251) (lf 12684992677))) (node (node (lf 2617319431) (lf 8389107765) (lf 140203773452463) (lf 138552827412566)) (node (lf 99516339626131) (lf 7449747535) (lf 141304358887647) (lf 99516339626131)) (node (lf 29140078370853) (lf 136903762026649) (lf 3375425) (lf 29140078370853)) (node (lf 16040452263) (lf 140202833862863) (lf 3539327) (lf 16040452263))) (node (node (lf 22541666164743) (lf 21475328048) (lf 1859795) (lf 22541666164743)) (node (lf 1677910023) (lf 123159329751244) (lf 3227907) (lf 1677910023)) (node (lf 2751782919) (lf 68725718605909) (lf 3375445) (lf 2751782919)) (node (lf 3959857203) (lf 8302034753247350751392) (lf 92369446043676) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 1630279) (lf 8523833435) (lf 7674566190327676371080)) (node (lf 153933305790484) (lf 1531270608053633044) (lf 3178773) (lf 153933305790484)) (node (lf 828759099802173604) (lf 121510733455517) (lf 3408225) (lf 828759099802173604)) (node (lf 103916265447589) (lf 127008828350631) (lf 125355600674856) (lf 103916265447589)))) (node (node (node (lf 4630814725) (lf 12819341499) (lf 68726792429613) (lf 2064508)) (node (lf 46731190542357) (lf 5167947789) (lf 141304224522429) (lf 46731190542357)) (node (lf 8117414155484147122316) (lf 999917878962176150) (lf 3391797) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 6510338127) (lf 3219847) (lf 15906218125))) (node (node (lf 4765048839) (lf 68723570810909) (lf 7449976881) (lf 136354475212896)) (node (lf 99516339658901) (lf 14027448519) (lf 1153061709118423230) (lf 99516339658901)) (node (lf 10773348923201055662084) (lf 6376104027) (lf 3506497) (lf 10773348923201055662084)) (node (lf 3288719377) (lf 1144037465621479630) (lf 85772107743256) (lf 3288719377))) (node (node (lf 84122371432583) (lf 2621488) (lf 2039929) (lf 84122371432583)) (node (lf 47830433718279) (lf 6107619411) (lf 3318163) (lf 47830433718279)) (node (lf 10847144907794660253702) (lf 53332555767837) (lf 3490133) (lf 10847144907794660253702)) (node (lf 12148170899) (lf 15504023779) (lf 117658213859356) (lf 12148170899))) (node (node (lf 1543675923) (lf 127008023109831) (lf 16980598971) (lf 1543675923)) (node (lf 119307817394325) (lf 119311307415701) (lf 3424537) (lf 119307817394325)) (node (lf 828759099802157192) (lf 123709890928797) (lf 3514795) (lf 828759099802157192)) (node (lf 828761849185206420) (lf 127008761233574) (lf 139649252048936) (lf 828761849185206420)))) (node (node (node (lf 13221568645) (lf 16845889723) (lf 139104127393965) (lf 125358553464916)) (node (lf 29139004465157) (lf 14832738501) (lf 1139548160517701820) (lf 29139004465157)) (node (lf 6375530511) (lf 123709622509781) (lf 3359031) (lf 6375530511)) (node (lf 7449485359) (lf 8523604059) (lf 3441021) (lf 7449485359))) (node (node (lf 13355786375) (lf 103915996946589) (lf 1657385143260282928) (lf 138553766936676)) (node (lf 99516339626117) (lf 16040714439) (lf 141304359002337) (lf 99516339626117)) (node (lf 125906229469349) (lf 16846135515) (lf 3227973) (lf 125906229469349)) (node (lf 3288670225) (lf 193520556818512) (lf 116558433779736) (lf 3288670225))) (node (node (lf 756688309476966532) (lf 55531042021381) (lf 17181909176) (lf 756688309476966532)) (node (lf 188423) (lf 14295916691) (lf 3449251) (lf 188423)) (node (lf 127005338427527) (lf 68725718556749) (lf 3424599) (lf 127005338427527)) (node (lf 33538661834773) (lf 129757741858980) (lf 136349911810076) (lf 33538661834773))) (node (node (lf 12013723795) (lf 126457663250566) (lf 1144052860663316666) (lf 12013723795)) (node (lf 7969822186296669536392) (lf 990909030104334484) (lf 3490077) (lf 7969822186296669536392)) (node (lf 1532079) (lf 121510330736797) (lf 3457393) (lf 1532079)) (node (lf 20804157462) (lf 6913040425) (lf 123157382692916) (lf 20804157462))))) (node (node (node (node (lf 1204359) (lf 136901614280857) (lf 827433) (lf 139650057355316)) (node (lf 29138736029715) (lf 1794253) (lf 1711436585126035516) (lf 29138736029715)) (node (lf 102814874558611) (lf 1540278906820018198) (lf 3424553) (lf 102814874558611)) (node (lf 11879686309) (lf 53332690034775) (lf 3375481) (lf 11879686309))) (node (node (lf 13221798021) (lf 8389107771) (lf 8523735119) (lf 123159664394326)) (node (lf 83418980840616371454885892) (lf 1695823) (lf 210015244730462) (lf 83418980840616371454885892)) (node (lf 123705863938193) (lf 136903762043033) (lf 3359035) (lf 123705863938193)) (node (lf 16040468655) (lf 140202833862875) (lf 3408255) (lf 16040468655))) (node (node (lf 13356032135) (lf 1135011022429913260) (lf 2056419) (lf 139654620758136)) (node (lf 1237015) (lf 6510223437) (lf 141304157634784) (lf 1237015)) (node (lf 1026915284316102788) (lf 53332555817045) (lf 3260747) (lf 1026915284316102788)) (node (lf 97318457409680) (lf 141302345474209) (lf 136349643374616) (lf 97318457409680))) (node (node (lf 113809185431687) (lf 125908377182341) (lf 8523849851) (lf 113809185431687)) (node (lf 83573018345606) (lf 51132995624981) (lf 3383707) (lf 83573018345606)) (node (lf 2751782921) (lf 123709890978005) (lf 3293533) (lf 2751782921)) (node (lf 101716973740197) (lf 7449927719) (lf 116559507521576) (lf 101716973740197)))) (node (node (node (lf 4630585349) (lf 136351858458776) (lf 8389501005) (lf 1867876)) (node (lf 46732801122323) (lf 7315529805) (lf 139105067180253) (lf 46732801122323)) (node (lf 10478164998020038557708) (lf 119311441649815) (lf 3326251) (lf 10478164998020038557708)) (node (lf 11611185293) (lf 69825498701911) (lf 3506553) (lf 11611185293))) (node (node (lf 4764803079) (lf 4094009373) (lf 131407143362735) (lf 139652339056726)) (node (lf 117108525670547) (lf 6375989319) (lf 140204578824383) (lf 117108525670547)) (node (lf 29139809902597) (lf 136904298930329) (lf 3408193) (lf 29139809902597)) (node (lf 16040583343) (lf 140202699612375) (lf 92368640737296) (lf 16040583343))) (node (node (lf 22541666164741) (lf 21475328048) (lf 1859763) (lf 22541666164741)) (node (lf 204823) (lf 5839167571) (lf 3252619) (lf 204823)) (node (lf 6912548903) (lf 68725718605853) (lf 3391829) (lf 6912548903)) (node (lf 483379) (lf 9445746397716005191840) (lf 98966515908636) (lf 483379))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 8523833403) (lf 7674638247921714299016)) (node (lf 1261021641035644936) (lf 1531274456545656852) (lf 3277077) (lf 1261021641035644936)) (node (lf 792726454291169416) (lf 139103053766813) (lf 3440993) (lf 792726454291169416)) (node (lf 101716973625493) (lf 131407143297191) (lf 126455112319016) (lf 101716973625493)))) (node (node (node (lf 78582687194285503361908741) (lf 12685107355) (lf 139104127590605) (lf 2080894)) (node (lf 29138736029701) (lf 7315628109) (lf 1153060609606910172) (lf 29138736029701)) (node (lf 8117414157133615890572) (lf 972895731106496662) (lf 3424565) (lf 8117414157133615890572)) (node (lf 8707709976289488437388) (lf 8523620447) (lf 3375485) (lf 8707709976289488437388))) (node (node (lf 79187223900077411688054791) (lf 103916399665309) (lf 909361) (lf 138553498501216)) (node (lf 117108525703317) (lf 14966989007) (lf 1153061708313116862) (lf 117108525703317)) (node (lf 99517413531813) (lf 6376087635) (lf 3522881) (lf 99517413531813)) (node (lf 401455) (lf 1843297) (lf 92369177608216) (lf 401455))) (node (node (lf 92919001325703) (lf 21475328048) (lf 3080313) (lf 92919001325703)) (node (lf 5838675991) (lf 5839151123) (lf 3326211) (lf 5838675991)) (node (lf 96218610196615) (lf 68725987057741) (lf 3539285) (lf 96218610196615)) (node (lf 12550824083) (lf 1876069) (lf 123155772080156) (lf 12550824083))) (node (node (lf 5570224147) (lf 127007486173319) (lf 17114816731) (lf 5570224147)) (node (lf 119307280490633) (lf 990910679573217476) (lf 3490073) (lf 119307280490633)) (node (lf 163831125229612) (lf 139103322218701) (lf 3539297) (lf 163831125229612)) (node (lf 846776247694688404) (lf 130857387475110) (lf 1474612) (lf 846776247694688404)))) (node (node (node (lf 11074117765) (lf 12550824091) (lf 130307430383788) (lf 126458065109076)) (node (lf 46731190509573) (lf 15906480325) (lf 1153060608667254972) (lf 46731190509573)) (node (lf 157236471218198) (lf 136903762043093) (lf 3408183) (lf 157236471218198)) (node (lf 7449468967) (lf 69825364418639) (lf 3506557) (lf 7449468967))) (node (node (lf 11208351879) (lf 139100905971885) (lf 1007699) (lf 139653278580836)) (node (lf 117108525670533) (lf 16040845519) (lf 141304358969569) (lf 117108525670533)) (node (lf 125905424130181) (lf 16846151899) (lf 3227975) (lf 125905424130181)) (node (lf 401449) (lf 193520556802128) (lf 117657945423896) (lf 401449))) (node (node (lf 9887797121271134814221) (lf 1459221259950268420) (lf 140754200232120) (lf 9887797121271134814221)) (node (lf 712727) (lf 14698602707) (lf 3457285) (lf 712727)) (node (lf 95668787273862) (lf 68725718556701) (lf 3490135) (lf 95668787273862)) (node (lf 1387141674136125476) (lf 125909249589412) (lf 138548935098396) (lf 1387141674136125476))) (node (node (lf 12013756563) (lf 647245) (lf 2072701) (lf 12013756563)) (node (lf 7969822190145161576584) (lf 990910679573102740) (lf 3359007) (lf 7969822190145161576584)) (node (lf 12483674284) (lf 139103053717661) (lf 3482023) (lf 12483674284)) (node (lf 170427658059798) (lf 991335) (lf 125356405981236) (lf 170427658059798))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e2325c58d0add 0x129a326c0bd0276 0xb3c182464f88ce 0x120421f82e88ca3) (w 0x195621f84a68ca7 0x78232bc3910611 0x196e0e586598136 0x156232ec3b10625)) (q (w 0x169428e465f8b4a 0x7f4331c4f10cc3 0x26c332c1cb01da 0x19a62cd85988ccf) (w 0x13c000466b8ada 0x35c076466d809a 0x19c621284a48cdf 0x7dc09e8137083d))) (q (q (w 0x19ce22882f3053e 0xa2c031806700dd 0x19d622484b080cf 0x44c08b82170211) (w 0x19e632f84f08cef 0x19ee253844103f9 0x137427085a90a46 0x17c233ec55d0abe)) (q (w 0x15402b85b3037a 0x6f6221830480ab 0xbe401280af0011 0x72c0fe467f85ee) (w 0x125a341c0df0d03 0xb3c175468588e2 0x2a405c80088d0f 0x1a2e2d285a28d13)))) (q (q (q (w 0x37c1d0867d0609 0x34432b468d859e 0x1a3e10284608caf 0x1a46309832d0c11) (w 0xcbc30646938b76 0x1a5e2dd86958c26 0x115c2d185a50b0d 0x1a6e05d82f88d33)) (q (w 0x153234ec20708c5 0x14ba34fc5590b4a 0x11c424d46a18b36 0x1a962d2856a8d47) (w 0x1aa61de86a78b46 0x116a355c4bf08c5 0x163428b46ad8976 0x1834192860a8d5f))) (q (q (w 0x1ac63308512864b 0x15b4359c59b0a9d 0x1a9635285588d6b 0x14d435bc5750ae5) (w 0x1aee35085148d73 0x16342a846bd849a 0x1b0621f84a28d7f 0x14b2361c4710931)) (q (w 0x12f435146c58b4a 0x1b26330852c8d8f 0x1b3612a86cb83f6 0x1b3e2ee82090b99) (w 0x78a368c13702fd 0x12ec30b46d38396 0x95236bc6150dab 0x138427e46d98d92))))) (q (q (q (q (w 0x14342b4854889fb 0x7ca36dc1770506 0x2c400446dd83aa 0x5dc26c850e8dbf) (w 0x14542cd85888a1f 0xb6417c46e188ae 0x1b9632a83028dc7 0xbe2373c2410935)) (q (w 0xdf414546e986fe 0x1ae412a46eb86da 0x1bbe2cd85148ddb 0x1bc62f282090c25) (w 0x184c379c3270c15 0x1bde12081f28deb 0x1552362c6c50b45 0x12ec22e46f98aea))) (q (q (w 0x1bf6102845c8df7 0x162e298858d0b15 0xd0a236c46d094d 0xdbc14546ff88e6) (w 0x1c0e28681768e03 0xa2a382c3790dcd 0xc12383c339053a 0x9d430547098caa)) (q (w 0x1c3636482508e17 0x1c3e273851d03fd 0x1abe0f086af0b39 0x7ea375c6eb0cfd) (w 0x1c4628984e70a3a 0x121a36fc0c30dbd 0x6fc12b4713881a 0x1c5e0d882568e2b)))) (q (q (q (w 0x1c1e17d870705f1 0x110418a8385094d 0x168c10081fb018e 0x95429684e70a3a) (w 0x1c6e38681fa8e33 0x94438ec6a10b31 0x1c8614f84208e3f 0x1c6a391c47b08a5)) (q (w 0x101c2e147258456 0x139c29687148e4f 0x1cae25c84c28e53 0x13842d4855f0dc9) (w 0x7ec290852309ba 0x8cc12b46e5871e 0x15762c6855c8e5b 0x129c397c3030b52))) (q (q (w 0xe3c37284410886 0x1cc623884b08dcb 0x14862d4858d0a41 0x1332399c4a703f6) (w 0x64421047358b0a 0x5d239bc3db07be 0x1ce6210818b0322 0x5fa083c1070229)) (q (w 0x9b4372473b847e 0x8e439d473d8292 0x439a85448e77 0x1b440fa47358506) (w 0x1d0613387368e7f 0x15123a1c1cb03bd 0xe3c18147458b0a 0x1d260e9817e8e8f)))))) (q (q (q (q (q (w 0x114a3a5c41707b9 0x5fc0eb874d88ea 0xf7413281390012 0x7ea3a7c41707b6) (w 0x90c0bf47518396 0xe04380423b8476 0x135e26c84d68487 0x5d41ef818b0e41)) (q (w 0x1366102813d07ba 0xba4380c44303f5 0x1d5612c83da8ea7 0x15b41dc475785d2) (w 0x1d6e2ba855e8eb3 0x15ac1dc475d8a46 0xc0a3b0c3530ebf 0xb3c3b084e70ab2))) (q (q (w 0x1d8e0f3820a8ec3 0x2436ec0ad0db9 0x139c3af47658c9a 0x6fc38c475f8ab2) (w 0x1d9e23984528e33 0x11d4145841d02fd 0x8ec24f849b08e6 0xcc422d42438486)) (q (w 0x19ae33583be8ed3 0x1ae61dc86b904a1 0xc0a3b5c30d08b5 0x1c7c2424303859e) (w 0x1aee35d82508edb 0x72c116876f83c2 0x1dce2ff809b0ee3 0x1dd6273851d0ea1)))) (q (q (q (w 0x1dca3bbc5f70b2e 0x1204205840d07ba 0x92a3b9c3530eee 0x12c425b84790352) (w 0x1dde023827b0576 0x12c23bcc76b096d 0x92c10e876b8ed6 0x8763bb87790352)) (q (w 0x14b23bbc31f08b5 0x1dd611682510eea 0x1d74184477b8bee 0x1dfe0df82548efb) (w 0x5fa10ec3ef0439 0x1c74241478188f2 0x1d763ae81fe8f07 0x1e1606b81cb0612))) (q (q (w 0x182a3c3c4110905 0x1e2e30b87898e7a 0x1b9430383910f09 0x13e627184f88f0b) (w 0x1e2c3c6c7770c11 0xb2c1de478b843a 0x1e4604a85ce8f1f 0xb0e2b682c3077d)) (q (w 0x119c22e816b0ee5 0x1dce1f681490c0e 0xbbc3c9c6bf0b39 0xf7c20582590902) (w 0x10fc175479587ba 0x16742aa8797890a 0x145c28c84dd09c2 0xd4c116865b0a2f))))) (q (q (q (q (w 0x146637e87730136 0x133c2aac4cd0001 0x4c43ca863e8ee7 0x7840f284410256) (w 0x18fe1a9822d0a2e 0x110c26e855105d5 0x145c24281e10b3a 0xfb431f85f48f2b)) (q (w 0x16ec04d821d0a32 0xf6c314463f8f16 0x1e523ccc40b081a 0x26c1a98795845a) (w 0x18fc233878b0b76 0x11f41a080808c7f 0x7bc0a184530012 0x82c040c17d03ce))) (q (q (w 0xf7422e847f02be 0xd0623384810816 0xf7c20582590ca5 0x181c0af808107ba) (w 0x11fc2a785990682 0x1d7c3a3479b86a6 0xe3c3b0475f871e 0xb941db83308f3b)) (q (w 0x1e86206860e8f3f 0x17a23d1c77f0bc9 0x1e8a3d2c6e50efe 0x12042cc84db0a5e) (w 0x14641a984670f42 0x1e9e2dd821d0f16 0x1ea6240844103fd 0x1e9e10e87a70c2d)))) (q (q (q (w 0x147c12c85510ea5 0x167426d83df09ba 0xc2c1a0879b0102 0x17dc0af879f061e) (w 0x116c22e87a70c2e 0x1e2c1a985190c7e 0xfb40238149043a 0x1c8a040c47f0b76)) (q (w 0x9c0a2421d85be 0xd0604d8794861f 0x141a149c2930901 0x1492283c3bf0c96) (w 0x754004451989c6 0x18fe0f9864d0a4b 0x130a325c15902fd 0x20423f8723876e))) (q (q (w 0x26c36947538942 0x138e271851a8da7 0x9a228dc25d0c1d 0xf7c00e878b853e) (w 0x1e5609e84d907ba 0x114c23e817d02bd 0x9a417081d5050e 0xf6c1ee80270012)) (q (w 0x141c0b4479b808e 0x16c40df80510596 0x68c03785e500a3 0x11e40bf81698356) (w 0xa6415084530f36 0x9a402e82e103aa 0x4ac09e81410012 0x5241ed83dd004e))))))) (q (q (q (q (q (q (w 0xa6c0b44507808e 0x11e4210817f054a 0x75422986170292 0x50c004805d05c2) (w 0x11fc023812b0282 0x57c0bc842082d3 0x1e540b483df053e 0x5a623f80470a0e)) (q (w 0x1104283c51703c1 0xd061a0822d0136 0x1d4c0b483530bee 0xd4c17285bb07da) (w 0xd4c1a085ba82d3 0x145e28581768683 0x1674240844103f5 0x154427384dd0a3a))) (q (q (w 0x1e4c17545518a9a 0x10fc24047538902 0x1e562a6859705d6 0x1d4e22084430ea5) (w 0x1cd22a8c1490aa1 0x3b41df802b058a 0x136c279856d01e6 0xb4416984810b32)) (q (w 0xbac28d825b087e 0x10341a9855105de 0x1514141451b8c1e 0x5a428d85ba8aa3) (w 0x8f411b817e8a37 0x8f6102863f046f 0x7e40f9813b0a49 0x18fe38e84868a4b)))) (q (q (q (w 0x1cfa3cdc2370ba1 0x149210cc44b0432 0x11c0ac82050f36 0x1e6e21f84848e7f) (w 0x136c2a7859905d2 0x15f62bf857c8f3f 0x17923d3c3850971 0x1eb630787ab880e)) (q (w 0x17dc04a80830e7e 0x16ec0b483410a36 0x146e238876a82d3 0xfbc36b86170c2a) (w 0x1cfe20d83dc8daf 0x11e40b5828b02fe 0x6a4258815f08ee 0x116c22e8779061a))) (q (q (w 0x166c279476b808e 0x6340a245158a2a 0x9a414e849f03da 0x1d8a3d7c3db004e) (w 0x105c3d7476382d6 0x1ec6203860e8f5f 0x114c239828b0f5e 0x11740b585e50ec6)) (q (w 0xb941f6845b0616 0x1c642f247af84ea 0x5ac22c81690dae 0x174236bc1490f5e) (w 0xf6c3d64719812a 0x1b5c1708009004e 0x1b5e0b583ed008e 0xb7c14584170f59))))) (q (q (q (q (w 0x1d8c36b848908a6 0x1ebc13a83ed02d6 0x1b5e36587a282d7 0x122422987638392) (w 0x5243b147b38292 0xbb43aa81468ec7 0x153c0f980830046 0x110c0e584db0bee)) (q (w 0x1e8c36b81790a5e 0x1d8c229848d02be 0x17236bc1490f66 0xc2c36b405d8036) (w 0xfb43d7816b08c2 0x1d340bf46d7808e 0x1b4a3a6c13703aa 0x5242fb81cb0e22))) (q (q (w 0x11c004874d0e23 0x1d360ac812b07da 0x1b5c3a6813b0e21 0x4ac0b584610616) (w 0x26c0f1416b8b76 0x1c4606786668daf 0x12360f8848d08a5 0x1d360a482210e35)) (q (w 0x5d23aac1490d99 0x1d5429281b10032 0x75400480470e9a 0x66023848d0392) (w 0x139c28e87510bed 0x26c3c8448d89e2 0x1d3424680f28e9b 0x1fe03f81d8891b)))) (q (q (q (w 0x123411d8061032d 0x1860e181750096 0x5d40cbc1b10d99 0x7240eb800900b2) (w 0x1840bf847508a6 0x1640cb806e80c3 0x107c00482a50536 0x7240a4817b03ae)) (q (w 0x10741a1828a80b3 0x114c02c817f00fe 0x52403084910912 0x11c0ac806907da) (w 0x114c10f817e80b3 0x124424484190686 0x1863a783dd0516 0x11c03080590b61))) (q (q (w 0x1661f681590032 0x70436681cb0bed 0xc34185801900b2 0x9d41f6814908c2) (w 0x16633385f68033 0x132426584e900a5 0x33c02c40618002 0x1a622084a680b3)) (q (w 0x65e28e85a303f6 0x1620e1c2cb0b61 0x16ec0b58019040a 0x72c39285d08033) (w 0x1bf40a485f70486 0x6613a81590032 0xf720b5c53104a9 0x33c10042438832)))))) (q (q (q (q (q (w 0x14b4273851d0617 0x10760df8255061b 0x642dd81490bca 0x1d4433180f28033) (w 0x1acc279448d8136 0x132c26480008b63 0x1c9610287648993 0x660b480190c29)) (q (w 0x5a626d854f05d5 0x157c27085230401 0x1d3606b83070abf 0x1d3e167814904da) (w 0x16ea3aac33108c1 0x1d8e00c862d0e9e 0xc1a3b2c65f0a25 0xb3c06b866f0cf2))) (q (q (w 0x1ebe1aa83b88f23 0x72c3d9c75d060d 0xb3c3a647b581ae 0xee423287a68e9b) (w 0x13842cc8573090a 0x95c297853509b6 0xbac2d880ec89c3 0xedc10287548ae7)) (q (w 0x1d3c1a085fb05ca 0x16c62dd80190ec6 0x3b407980cb0cd9 0x120412c87988f4f) (w 0x136c2a7859905de 0x133c26687a709e6 0x8c411381770a16 0xd4c39181bf09c2)))) (q (q (q (w 0x136c1c2875889c3 0xbac317854f0972 0x138421f846508ce 0x17a40cc81a906a6) (w 0xfbc02385b102be 0x1d8c040874f07da 0x57a040c5bb0032 0x964174423d847a)) (q (w 0x102c21f875689c3 0x1c4c24384850c52 0x13822d8c5990a9e 0xa3c141879905a2) (w 0xee41df82b30f52 0x139428e856f006e 0x13c427a84e709ba 0x19b400080d301e2))) (q (q (w 0x133c26a84cd0a92 0x89c0bb850b0a1a 0x153c2cc85b10462 0x34c078403786a6) (w 0x13343368001051f 0x89c0bb850b099e 0x13cc29787150462 0x5642f4803709b6)) (q (w 0x2542ea823d0332 0x20404180890132 0x9b43a783410bf6 0x16ec1f680470292) (w 0x155201bc7630032 0x142c36984cf001a 0x6dc27381770a26 0x32c06982230452))))) (q (q (q (q (w 0x199c38d86cd0a3a 0x2060e581fb091a 0x14c4159c58d09e9 0x954246c0ed0683) (w 0x13760a4808089ab 0x17ec272c6e50c0d 0x157a27ac14904da 0x524136865701a2)) (q (w 0x5a4297450b8b76 0x10e41df416984aa 0x136c297856d04aa 0x110417584a50a9e) (w 0x12ec317814903f6 0xd5401b80190a16 0x168c28e85bb012a 0x143628e81490e02))) (q (q (w 0x14a2aac44303fd 0x133c27484cd0f4e 0xa0c2a185450996 0xe4c1c482c70596) (w 0xee41df802b001e 0x15ac07680f305de 0x143427384f10a9a 0x18bc2dd8355012a)) (q (w 0xdc00c850b0976 0x1c9418687a480a7 0x18bc02985d50482 0x12ec26e84f50a16) (w 0xdc023814904da 0x12ca01bc5bb0032 0x1a842a7405388e2 0x6401b8768861b)))) (q (q (q (w 0x1da200cc3b705ca 0x1e3413d403785ca 0x12ce00c80470e16 0x12cc265c73d0c2d) (w 0x57c1f781a900a6 0x1cc43c24053808e 0xc04136827b0576 0x11c0a48053040a)) (q (w 0x14e22e85bb07de 0x9ea259c31f0c15 0x14c304831f0e16 0x14e22d8019008e) (w 0xa2a266c0190c11 0xbe414e84cf86d6 0xdec26744dd85f6 0x13a621c83bc899f))) (q (q (w 0x14b4128822b0bed 0xe5c2e8819709ce 0xb6430541978292 0x11c0cb837f0cfe) (w 0x13340a4826d0dca 0x139e372860a832f 0x5240cb831f04da 0xe443174197899a)) (q (w 0x14c0cb86d489eb 0xc7c16c84dc832f 0x9d427344dd84f6 0x1b7c0a4826d09ba) (w 0x13340cb86d5008e 0x74004405380a6 0x5d422881d505fa 0x149409b818903ea)))))))) (q (q (q (q (q (q (q (w 0xb7400441978dbe 0x7d4229813b099b 0xe0c0cb87490dbe 0x9ec1428289047a) (w 0x14942308219063e 0x1b7c1f68159040a 0x11c0af4197808e 0x13762aa8306847b)) (q (w 0xedc02981970bc9 0x142e13383de89cf 0xc1a286c44b0e55 0x156426e45458886) (w 0x182c06b87290a3a 0x139c2dd814904da 0x1bac12444dd8442 0x137413a831f05b2))) (q (q (w 0x5f40bc8053008e 0x14760ea80e689bb 0xa74145833d08a6 0x1c1c17c82fb062a) (w 0xfb413a831f05b2 0x1c2a2a7c0470dbe 0xfbc22c84b70996 0x132e023827b0576)) (q (w 0x7dc2aac0270011 0xbe417f845105ba 0x155417e45598dbe 0x7cc0fc845103aa) (w 0x11c36f85590996 0x15662a784dd0352 0x157e22e850d03e5 0x144038811100dd)))) (q (q (q (w 0x14340fb812b00ba 0xe0c2af84cb08b6 0xfbc0a48559068a 0x14c0cb86df0b76) (w 0x6a40d584e7076e 0xa2414284dd0346 0x153c13d82bb056a 0xd040784051808e)) (q (w 0x57a038c25700bb 0x11c1db819700a2 0x6600c860900a6 0x14626d85990901) (w 0x120a088c4a10985 0x5243ba4197845a 0x6ac02986148357 0x17a41c785f480a7))) (q (q (w 0x6402985f68683 0x14e10385f68033 0x1b9430b44cb8032 0x52425d84550dea) (w 0x185400c846104da 0x1cc427244db8996 0x9ec30285fb0576 0x116c22e8327040e)) (q (w 0x11c136814909b6 0x118226dc01907de 0xc3c1ed44dd865a 0x1d440df86d8861f) (w 0xc9c23086f10292 0x136e26d801908aa 0x1cc430b44e58f12 0x9ec15d84e50daa))))) (q (q (q (q (w 0x18541f7804709b6 0x139606f87b289b7 0x139e11a80a10a0d 0x8b4283c6bb03bd) (w 0x9b40a484e48a9f 0x72c312862f059e 0x91e10b824689cb 0x136a2acc05b0011)) (q (w 0xaec13d41ab8356 0x163610484608adf 0x17dc2d1c20708c1 0x6ac00c83270b63) (w 0x19b61c887608c5f 0x19b2265c1ab0995 0x13742fc84db04da 0x18bc2fd80190996))) (q (q (w 0x7542ac41ab8356 0x18222acc1f502ea 0x17ee00c84cb09ba 0x14940af81a90abd) (w 0x143623f850c8a4b 0x156c37a83910605 0x119424285990b36 0x137422a82e308a6)) (q (w 0x51a181c3530b46 0xc0c00282690e6e 0x6a40ac850d03ea 0x13741f6826d02f2) (w 0x14942fd82210512 0x18bc13d82850576 0x132c0d580190d12 0x11c1f783b708fe)))) (q (q (q (w 0x6242ac430389b6 0x12e410a817f031a 0xc0c0af82190986 0x1a2413d82bb0a4a) (w 0x11c31784cb0356 0x11fc00c83b707de 0x82422e41ab89b6 0x11c181c15f0433)) (q (w 0x193a25cc1ab0032 0xcb422d44cb871e 0x1864193845a8a1b 0x12da292c50d0e7a) (w 0x18922acc7790ade 0x1bd2292c50d0a4a 0x116c13684550f3a 0x11c0d485590a4a))) (q (q (w 0xfbc00c81ab0972 0x139430344db89b6 0x116c193845d040e 0x6a4286855909b6) (w 0x11c00c81ab0972 0xcbc22d401987de 0x6a418141ab8c72 0x6ae02381ab0ab2)) (q (w 0x11c0af81a90ab1 0x1ed416786228353 0x18dc302862d0652 0x11c422d877b0b92) (w 0x952181c26d0292 0x1ac40f0430d861a 0x95436482008973 0xc0c2b784b089b7)))))) (q (q (q (q (q (w 0xfbc00c81a90dfa 0x198c0764303808e 0x20430d44e58402 0x120a040c3ab0bfa) (w 0x72c04d822d0d5e 0x186c31b8631081a 0x1dac22d83230bfa 0x52404084b108ca)) (q (w 0x116a040c51b0eee 0x9d404085c10646 0xfb40d486fd0606 0x6ac30b801907de) (w 0xf72040c3ef0032 0x6430641a9853e 0x2060408617097e 0x18c20d5c48d04ad))) (q (q (w 0xb6417d4303880e 0xfbe1af84e687db 0x7c2246c31f08c1 0x62c24c844b030e) (w 0x128e21284a28933 0xfd2273c35f05d5 0xea4189451b87aa 0x194434f82ea8a4b)) (q (w 0x157e15e84328ab3 0x7e22b7c40d0905 0x197c2c34599816a 0x100e20186108bf7) (w 0xbea30cc03d07e9 0x113c0f8462f8176 0x19b622781f48cc7 0x2317c2d90c5d)))) (q (q (q (w 0xeac18c44d789ae 0x1a260be82488cff 0x94c34fc6c50951 0x14da350c1bf084a) (w 0x94e12985378a72 0xdcc17c45398b5a 0x1ac61ea83f08d5f 0x9522acc2cf0ab1)) (q (w 0x17422c5c4570b16 0x14f2366c6150466 0x14f612f82830e8a 0x1b4e00f818f028d) (w 0x18ba03fc21f00fd 0x37c100421f8642 0x8fe11f84988c5f 0x224cc4d30001))) (q (q (w 0x137c00b400189a2 0x5de2848176802f 0x84a0d0c5110341 0x14a410944d18a4e) (w 0x134e2a182828427 0xa0a26fc5470505 0x152c14145098a92 0xf4e2bc83d28507)) (q (w 0x13fa222c5830889 0x169426844ff8b4a 0x84e2cd821289a3 0x68200bc57f002d) (w 0x15d427b41a18afe 0x134e2c984d289ef 0x14fa0bbc59502ed 0x15ec00045118b0a))))) (q (q (q (q (w 0x137e2bd84de8003 0x159a275c56909d5 0x15a424c45278ad2 0x14262b485088933) (w 0x19a27dc52b09f5 0x1b2412640678006 0x8b42ef424d8d06 0x37c0fe45298456)) (q (w 0x16b428c81fc8a57 0x107c0c9849a8a7f 0x12d40d7824a8a87 0x183a125c4710e62) (w 0x150c24b4405880a 0x936115824c8a87 0x129a25cc4b90d05 0xb4439a454788de))) (q (q (w 0x11c425a454985a6 0x159e06587728a97 0xa0a236c38908d9 0x3ca2b4c2c5058e) (w 0xe2c1dc40918122 0x11b435383b88aeb 0x7f22bcc3470712 0x15fe065857b83a2)) (q (w 0xee22c1c34705d1 0x15d22c2c3470712 0x3240764575868e 0xbaa2c9c0890193) (w 0x15ac359868b0caa 0x7f22cac3b90ada 0x1984175859b8886 0x3b427984f10d66)))) (q (q (q (w 0x11d424d45a5819e 0x600084ee8d4f 0x1cc2277c2a100c5 0xe5c25446d9870a) (w 0x1b96151849a8dbf 0xefa375c0c305f1 0x34c2b346f1858e 0x1c0606781fc8acf)) (q (w 0xefa33dc68b0cf5 0x119c2b7470786a6 0x1c4e23584848e17 0x1cea0cec19d0951) (w 0x66c100471b835a 0x1c4e11387128e47 0x3ca000c001014d 0xd8a053c04f0132))) (q (q (w 0x1dcc2b28089010a 0x126a042c55109be 0xbf2225c1f70896 0x13414742fd85b2) (w 0x22403b82ea851f 0x1c9623784a480ef 0x1ca60d981b90e05 0x12a2395c53704a1)) (q (w 0x1a7c12a473d8d16 0x19ee330867a8d3f 0x9aa3a2c2550a5a 0x1d3e17c82fb053a) (w 0x1db23abc0050162 0x9423acc35b0466 0xe2428447618f06 0xe242a847638726))))))) (q (q (q (q (q (q (w 0xb442c143898726 0xb6418f82f88b07 0x1b0e25d86c28ed3 0xfd2164c2c9077d) (w 0x7f23b5c31b089a 0x11043b6c52d0cc2 0x18fc12b477584a2 0x57a31fc2310822)) (q (w 0x57e1fa83f1035a 0x136a0b5c2b302d5 0x1ad41754779829e 0x10c23bdc3b90d6b) (w 0x1b943614431835e 0x1b9619e847c8d87 0x1a7a3c1c2e10011 0x6d412a4785872e))) (q (q (w 0x1e3614f826a8f13 0x1acc209825b0ca5 0xe541de44138cd2 0x1e7620584868f33) (w 0x97612e809905dd 0x2061f8808107e5 0xc9c22f47a58942 0x1ea605a81f28f4f)) (q (w 0xcbc3d9c4c108bd 0x1ede1b982fe8f6b 0x1ee63ad85ab0949 0x1aaa30cc03b0c31) (w 0x10fc18246ab865e 0xee435283048f77 0x9f23dec3910d4b 0xc5c3dfc3150576)))) (q (q (q (w 0x39407f47c185c2 0x3ec01c81008f87 0x132429d825e8f8b 0x14ee335848684bf) (w 0x661f8801907e5 0xf72335c3910779 0xf541ed47c787aa 0xc5a3e5c40b0f93)) (q (w 0xf5400c47cd85b2 0xe1c16a86a48f9f 0xcdc17547d18692 0x35c1834337866a) (w 0x17ee2fd84568fa7 0x115c3eac6610b0d 0x1f660e587d783fa 0x7823edc3d508a5))) (q (q (w 0x9417c47dd8396 0x1acc17447df85ee 0x7cc0ea85548fc3 0xd54177455583f2) (w 0xe3c33e47e3812a 0x1f9e1c787ae8fcb 0x115a3dec0df0f79 0xcac34d47e98b0e)) (q (w 0x1fae2fd83068d37 0x16223f6c22d04a1 0x7823f0c4570fc2 0x6440a247ef8142) (w 0x1fce1bf849c8fe3 0x1c123fac4e303c1 0xaec18b47058982 0xc7c18a47f7862a))))) (q (q (q (q (w 0x1fee0e587008ff3 0x1f8a3fec4bb0a95 0xbea3f1c52f0d66 0x19723ffc2f9053a) (w 0x1db4128480184ea 0x20160e5822d1007 0x1182403c4bf08b5 0x11418a4809865e)) (q (w 0xb6418f880b8626 0x57415f8432901b 0x146a407c3f507e2 0x203c18c481182b6) (w 0xfd402183230cfe 0x10c18b467f84f2 0x205620d81449027 0x12d240bc20708b9))) (q (q (w 0x7ea218c4b10862 0x8ac0f044b18a32 0x11043eb48198396 0x206e05b86e88faf) (w 0x202a40ec2d90642 0x9e4408481f8892 0x20862c784569023 0xf7a411c1950841)) (q (w 0x11dc1a1482587aa 0xae425b4343874e 0x8c43c34827856e 0x20a60c984208f0f) (w 0x202a073c00501cd 0x130422d482b85be 0x20be1168486905b 0x7e22bec57d0879)))) (q (q (q (w 0x1d2c1348493004a 0x4f424683df07ba 0x1aa4254448d840a 0x20c605b87688d53) (w 0xc4a419c3910771 0xc84371427d84fa 0xb7c18a46e38176 0xf7c3f883da906b)) (q (w 0x6fc212869e8fe3 0x20e625d845e906f 0x1a1222fc32d08bd 0x3f2342c373097a) (w 0xed241dc01d004a 0x2a40fa43b5850e 0x63c0a2483d827a 0xbd617a83de831f))) (q (q (w 0x1e0a41fc1bd03fd 0x1e0e18c831504f2 0x7c2420c1a70865 0x1faa421c13d03a6) (w 0xcd414147eb859e 0xca422d4297852e 0x23c05184d6908b 0x21260de81fc908f)) (q (w 0x212e32f866101ae 0x125c0c9821502fd 0x135c14b484d8936 0x12140f084830022) (w 0x106c1f0429783be 0x213e1c7870887c3 0x2146291875b0ca1 0x1e3a429c68301be)))))) (q (q (q (q (q (w 0x1952376c1c10dda 0xe842fd83050d32 0x1a6627b88208bf7 0xc122fdc0d10bf5) (w 0x50412146c18d82 0x1e9e10387a68f1f 0x1172410c5210949 0xd4c3434855897e)) (q (w 0x215e15e827a8d0f 0xcbc231485987e6 0xa940ca841e90b7 0x1bc61a886f090bb) (w 0x126a422c4c11089 0x1b840ef485f86fe 0xade15b83d08dc3 0xf3a1b1c28d06c5))) (q (q (w 0xc7435743d18756 0xa94411486185b2 0x1fe616c87f89047 0x137241ec2031079) (w 0xd742094863840e 0x1f0600387c08827 0x18fa361c4710d85 0x75441e463f8376)) (q (w 0x1d5e16e8756907b 0xa0a361c4bb0d85 0x45a432c34706a2 0x4cc0f1485d90ba) (w 0x219e25e87308267 0x51c08a80050211 0xdbc37341098da6 0x197c41f411588e6)))) (q (q (q (w 0x19e4328436f8cc2 0x1e4c273467981da 0x139e2208443090a 0xba2369c2030f51) (w 0x135c12f8283069a 0x36c0e881fe8f27 0xd7414982e88f53 0x13d2149c6690d66)) (q (w 0x12ac22944f5872e 0x1c261d087088957 0xadc1e7483f81be 0xf3e25d8730856f) (w 0x1db60e5876d049d 0xe6e068839b0609 0x9ca3ebc7d70949 0xe7c36d45418a82))) (q (q (w 0x94c2d048698732 0x19660e6865884a7 0x21ae1de828d0771 0x21b61cb80690edd) (w 0x141624c850502a9 0x137e1b184df0ac9 0x47c090803109ad 0x159604e810d0116)) (q (w 0x41408f80310241 0x15941b1808f108e 0xa0c26984fb0ac6 0xee41de886b055a) (w 0x14d435b852d09fe 0x41624c87028063 0x11bc436803104a1 0x12a4327846d094e))))) (q (q (q (q (w 0x26c3b74031872e 0xd8e39585ac823f 0x126428040318062 0xc8c3d94135826a) (w 0x13ee06b867889a7 0x6c0b64501812a 0x4409a401b82e6 0xfd209ac1df03c2)) (q (w 0x15960ad856384f2 0x7f233cc22b0fdd 0x1ece0e5872b81ae 0xfc23f7c03d04f5) (w 0x9ca436c3f3008e 0x1d42139c5510a22 0x119c3384511829e 0x21c620886da90df))) (q (q (w 0xc22439c26d07ed 0x135c2a0487581ae 0x21de09583dc8a83 0x21e60ff84430fa5) (w 0x1d12187c30f07b9 0x1d1243dc38f01be 0xc223a2c38f01ae 0x1f4a43ec38f0fca)) (q (w 0x164428c80d70b36 0x9ea43fc5870cbe 0xb643ef48818646 0xd34240488386e6) (w 0x11c409488588d2 0x1c3638687b29027 0x1f940de853f0951 0x1b6a443c38f01ae)))) (q (q (q (w 0x1d409a48898376 0x72c28881e103fa 0x1d443c3856f02a6 0x138c28c8467045a) (w 0x21bc2d386690b5a 0x6f41f5873282a7 0x221c1c787e510fa 0x7240fd43eb81ae)) (q (w 0x19f40de853e8f0f 0x128a0dec0d70c9e 0x4c40ef44a38e5e 0x94e129856e8a7f) (w 0x21d229cc53910dd 0x159c076467d871e 0x145c0a687728e5f 0xef41a4856890eb))) (q (q (w 0xb443c43498772 0x140a43cc0d7005e 0xa4a0aac15502ee 0x5241004177859e) (w 0xab615686da8527 0x140e1c880df1091 0x1d42164c3570591 0x9a20b2c24f02ca)) (q (w 0x1340784849803a 0x1054241487d81aa 0x222e2358482882b 0x3bc157800f0a79) (w 0xa443288337060e 0xc1e16782eb05da 0x222a19bc2310829 0xd342a84415844e))))))))) (q (q (q (q (q (q (q (q (w 0xa4412f488b86ba 0x63a148c2eb05da 0x10b4433401f803e 0x15ee06d857a831f) (w 0x512433c1bf0b15 0x74c125488d8832 0x6060c0824e911f 0x224611182290e05)) (q (w 0x7d2449c2330b99 0x4f4412488f911e 0x225e39d849a912b 0x2266044809909ad) (w 0x129244dc23703ed 0x15c004489d8852 0x216642c83f4913f 0x172a450c55f07e5))) (q (q (w 0x1ad2451c5e1012a 0x1ad616787e706aa 0x90a351c4bb0d45 0x1f9432848a58272) (w 0x1d6c18348a7871e 0x147c29186b309ee 0x16661208598860f 0x5fa454c41902fd)) (q (w 0x1cec42186630486 0x90e0b881750346 0x1b4a421c05b113d 0x22ae11b817f03a6) (w 0x7e2456c78b07b9 0x5ca457c0b5046e 0xfcc42c81a700ae 0x22ac3698159089e)))) (q (q (q (w 0xfca369c1370482 0xf72455c4a50846 0x22c60fc866d0926 0x1c82121c13d0485) (w 0x943c547218326 0x5b2012c3df07ba 0x6439d871b034e 0x1bf23c5c66d03f2)) (q (w 0x74c36848b38976 0x8dc368c1f303f2 0x22de43c80f0916b 0x21c245cc0d7114d) (w 0x6dc12a4871881e 0x22f613487369177 0x65a45fc42307ed 0x8244044435886a))) (q (q (w 0x211c1e984449013 0x11160d1816087a7 0x214a423c2e30fb5 0x109c36d48538722) (w 0x1f2e12c87ca9183 0x22fa165c2cb077d 0x1a3432348c384da 0xa4400a82ec918b)) (q (w 0x5637786b303c6 0x1a7a0f1c8510a55 0xe8427d42918852 0x199e06b866690a3) (w 0x116a463c2090f69 0x8642e548c98d2e 0x232e09583de8433 0xc123aec75d0609))))) (q (q (q (q (w 0x215c0af48cd81be 0x9b40a4851a90af 0x78e1d081e2919f 0x78a042c2c50109) (w 0x5343ae41e381be 0x72c0f143a181c2 0xf6c44683de83c7 0x10e02183f48ebb)) (q (w 0xfca446c4090bc9 0x22841fa48d1885a 0x5fc32588d09143 0x1a636280688c97) (w 0x61e187818707b9 0x1b1a461c1491185 0xe3c3bd48d186f2 0x1004321477b859e))) (q (q (w 0x1b40d281c491a7 0x10a446041a580e6 0x22a623a88a89183 0x1b5442986671191) (w 0x105c1c084968dab 0x10943e785c48703 0xd143bd48d58846 0x129c23282210936)) (q (w 0x5429785a7049e 0x72c45380e101b6 0x17940df838f059e 0x2144464401587ae) (w 0x563d686d5002a 0x52c25485210ea1 0xe8424c88910852 0x23c05182cf03ba)))) (q (q (q (w 0x23e2f28031071e 0x2322051c4010c21 0x1b5400a809b011e 0x1f3c2118784802b) (w 0x6fc1c788370c22 0x54260860d0bca 0x562fb87ad0daa 0x127a047c00310ad)) (q (w 0x77611d849b1152 0x9121d0c32f100d 0x9a43ae4215842a 0x1dee0db88908dab) (w 0x184a0eec37903b9 0x1a43b74851802a 0x72c35e81e080d3 0x22a613b83f49123))) (q (q (w 0x220a010c02109dd 0xb541cd44ef863a 0x139e1af84e68737 0x1e2a441c4551191) (w 0x15243c9478b840a 0x232612086dc8f27 0x15ca46bc6fb0c2d 0xb3c3de48d9868a)) (q (w 0x10ac36c855891b7 0x236c2e0828b01ae 0x45437386c3068a 0x81c25d84710482) (w 0x6fc16781688ab3 0x12ec238849b068a 0x88406b81aa82d3 0x16d41aa87bc8357)))))) (q (q (q (q (q (w 0xf3a0d5c2cf0356 0x140439d8385085a 0x5a40d585d70b82 0x11740df82070ab2) (w 0x63c42641698976 0x15cc1c283450a96 0x11c416780d70a02 0x16ec10386aa831f)) (q (w 0x5a438285d1031e 0x5a630b84710976 0x17920c7c8d91099 0xc0401b416982d2) (w 0x5a60b48014806f 0xf3c2a581af031d 0x11c416784fb070a 0x13920c7c0d70976))) (q (q (w 0x197c28141ab81ae 0x155c2a68519079f 0xd5437385b489cb 0x13941754501868a) (w 0x11c425d8501059e 0x170434b880689cb 0x5430b818f09ca 0x155c28c862e831f)) (q (w 0x1b9c2e844e5829e 0xbaa280c34506aa 0x140430882cf09ca 0x81c41c86950bca) (w 0x185c25d8471031e 0x15020b4c01502d2 0x1ad42e8418f8552 0x5a6346816889cb)))) (q (q (q (w 0x1d52280c20710b5 0x9ca281c30105ca 0xe343c881ab006a 0x15dc37884fb070e) (w 0x35c1f280ed09f2 0x13ec38885fc89f7 0x16e442985c089f7 0x5a410484fb0a97)) (q (w 0x18041f481aa89f7 0x13ec2a587910cce 0x220a0d5c1690412 0x6ac1db84c100b2) (w 0x1662fb81e311ae 0x5a402c88b30c2d 0x13ee26086fc8357 0x152e06b88a70c1a))) (q (q (w 0x166436983fb0c21 0x81418084e50c1e 0x90c41e884289cb 0x139610285bb09ca) (w 0x1a5c23184c10c19 0x8140d5854b09ca 0xcc202cc16900b2 0x22c423080f70982)) (q (w 0x814121813d0dfa 0x5a614e849681ef 0x6ae21384250a81 0x2254121874b1091) (w 0x184a231c3d5027a 0x1c3c278405980b2 0x1a6034825089cb 0x185a2a5c68d0b95))))) (q (q (q (q (w 0x12ec01b454d8d1a 0x12ec42888170a9a 0x1e9201bc6130a9a 0x4222a6c3d50856) (w 0x127c22584750322 0xde43828241022a 0x81c3da41098982 0x156638c85ba8897)) (q (w 0x20c084844b8896 0x42600a803700b2 0x1a34145842f0101 0x19c429082008103) (w 0x20430b8611029e 0x1194223811501ae 0x17d2040c4c10e0a 0x7742a580810d1a))) (q (q (w 0xde4120849f082e 0x1a3445140818982 0x5401b80590102 0xdc26085010212) (w 0x1c142254081802a 0x16400a808108e2 0x2842ed4015806e 0x5600a8612806f)) (q (w 0x20612a884b0a59 0x198432f82b3116d 0x17da084c52d0a62 0x4562dd80590136) (w 0x82437d80eb0431 0x12ec429863883bb 0x78c00a811503ba 0x5408a88c70bee)))) (q (q (q (w 0x3840d584a8822b 0x15ac352875f0d16 0x140a0d5c7e706aa 0x77600a8115040a) (w 0x174404f808d0355 0xfec308878b0da6 0x235c07b838f0c1e 0xb3c17283010c1a)) (q (w 0x1640418015040a 0x45427d81dd022a 0x6dc2874015802a 0x5430940598376) (w 0x23620485ea802b 0x14641fa81490c5d 0x115c3f5859104da 0x26c076409f81be))) (q (q (w 0x1cec353817e81ef 0x6ae2028014822b 0x1a0a0eec3ff0c21 0x115c2c881e38a32) (w 0x6ac1ea809e8433 0x5600a81dd002a 0x88c11482910e05 0xb74374409f8ef6)) (q (w 0x8c17f40af815e 0x6ae133850b0047 0x952148c85f0b69 0x142a1bcc2510ef6) (w 0x1c0a1ffc3d5027e 0x1f62112c225045e 0x21cc43f422f81ae 0x1a2c3eb84570846))))))) (q (q (q (q (q (q (w 0x35c330829301ae 0x230c36042938fd2 0x7921b7c67d06de 0x1eca0c0c2290302) (w 0x79633784f10cc2 0x35c32f868b06dd 0x7942fb436f871e 0x112e28c852a83cb)) (q (w 0x224227dc2190b8d 0x16e2280c2290376 0x16f227dc1e509f6 0x1d1a281c015108a) (w 0x141413681330eca 0x3840a4819f07ee 0xf9434087510af6 0xa420cfc4230396))) (q (q (w 0x1262148c2210456 0x4cc42780e101b6 0x147c29186ef0eb6 0x140438185c3033e) (w 0x12a4237842911aa 0xe3c0e584a70caa 0x112c2d6413382c6 0x4ce2e081cb0266)) (q (w 0x4cc2db81bf10f5 0x13ec28185c10b72 0xa4425c413383ca 0x12ec23885b90396) (w 0x4cc2e580150b7a 0x22aa099c1e509f6 0xa2a0cfc44708ca 0x223430941e584c2)))) (q (q (q (w 0x148c3ad87088523 0x35c34085190b5a 0x221c21b87448853 0x10a41498602886f) (w 0x112e2d6883e8527 0xe3c44384e90e89 0x21142fe836f0ad6 0x10a414980150bf2)) (q (w 0x8be11786128527 0xef4435802f0109 0x195c1cd883301e2 0x1adc18084f501a2) (w 0x14aa042c4f70eb6 0x18e40e580850a46 0x211404b829308fe 0xeca042c133045e))) (q (q (w 0x1c321b7c285050e 0xdfc24d83b38442 0x21423884bb0ba2 0x21611781330126) (w 0x63a117c3b311a1 0x3c432b83bd005e 0x148c27b875b0d6e 0x8bc30d83910d06)) (q (w 0x21431285d301a2 0x24c14983e5002a 0xbe0998087012e 0x85c12240858bee) (w 0x6fc0db850481a3 0x1a04127875101c2 0x292070c5190a6e 0x16ea052c4c909da))))) (q (q (q (q (w 0xdbc1254085810a 0x6fc0e085ae8267 0xfe41608048831f 0x1a2c41f404984ee) (w 0x85e22b85870cbe 0x138c10b88190bc1 0x1fd2117c4570b22 0x158422542458396)) (q (w 0x1b3c122c22b048a 0x20c05b822f0c8e 0x92e1068163010a 0x1012149c2670809) (w 0x56c02b804903ca 0x11343db82930012 0xcac35782db05ba 0x7041264049810a))) (q (q (w 0x4a409285b30d9e 0x4a442180f88253 0x92c35782dd0092 0x214195820d02c6) (w 0x191c12285dc8093 0x3e604180b7045e 0x242ee80550499 0xb7441d81250432)) (q (w 0x1abc3db80fb01fa 0x214195804901f2 0x15633d87e88093 0x3e630182170c0d) (w 0x8ac40140498092 0x8bc2ee80fb8396 0x4a60638083016e 0x1abc16e830101d1)))) (q (q (q (w 0x3a6042832b0252 0x113407480450085 0x21419581290d5e 0x382022c0f90092) (w 0x138c11587dd013a 0x12628c868101b6 0x1f740ef801101c1 0x1a0406d84e30396)) (q (w 0x67c24d40db8a32 0x175c1bf80db0442 0x1d4426281490092 0x1a2c31c851907ca) (w 0x18d422b85910b0e 0x1a0a022c0450bfa 0x6fc12a852d0cc2 0x21142fe858d0bd6))) (q (q (w 0x1160428045065a 0x20b2024c6bd0a7d 0x14543ee40db865e 0x1df429540e181da) (w 0xf3a074c1cb01be 0xb6c22940f98cc2 0x1f7c3c682f68253 0xcb434e419f892e)) (q (w 0x38606b80e08383 0xd0c34d881b01a1 0xcac1b986c705b6 0x19d434d821481a3) (w 0xf2c09282b9104e 0x8361d6832b056e 0x10bc0ae827707f1 0x85e03c80c4842b)))))) (q (q (q (q (q (w 0x1792117c3fd0bc9 0xd641df42458146 0x6ce0d982548497 0x93607c856b1065) (w 0x1fca125c2c70495 0x242149c37f10ba 0xd2c1dc4091809e 0x22ec11242b7870e)) (q (w 0x2332112c50904a2 0x21ac16284df05aa 0x5423f83bd0772 0xd0e016877285ab) (w 0xb5415b824b0449 0x197c2c88537058a 0x163c35b83bd0b0e 0xa641ed424b88ae))) (q (q (w 0x92a14dc2cd0536 0x19cc229424b8722 0x11c4325823903a6 0x3541388308856f) (w 0x834068828a81ab 0x105c1b986c7097a 0x18e2068c6850832 0xa7c24e420d8bf6)) (q (w 0xb561ec81f6859b 0x17f2046c24b0119 0x90a10cc24b0432 0x90e101883d113e) (w 0x90c2e082b70419 0x86409e889507ba 0x92c04683ff114a 0x2360ee840507aa)))) (q (q (q (w 0x92c04280d10089 0x185a022c40503ba 0x11404640d18bf6 0x7940ad88a8808b) (w 0x1edc16e82db0012 0x2ec1ff83d50d5e 0xadc068420d8656 0x22541ee820d0b76)) (q (w 0x22344528045027a 0x77420283d5011a 0x1844117860e808b 0xfac3f287ba811b) (w 0x184a068c38f01ae 0x8e4099420d808a 0x4ce23885430936 0x10ac39883850101))) (q (q (w 0x4cc1b5837b0516 0x17942dd8617037e 0x20604680850602 0x206040850d0419) (w 0x234106850d0109 0x1c9c0df8744811b 0x2340e085e50267 0x17aa040c20d0102)) (q (w 0x206040808d8606 0x12ec2f281330c2d 0x17d411580308267 0x48c37685ae8383) (w 0x88401842198b9a 0x206c22482190526 0xd040e085cd016e 0xc043d885e30bea))))) (q (q (q (q (w 0x4cc431832d0976 0x21141068081011a 0x8b43b04031841a 0x4ce19188068103) (w 0x20b20e0c3271071 0x21c4241420d8646 0xfcc0a481fb039e 0x180421185ff07aa)) (q (w 0x22742b783a3073a 0x119c3278671094a 0xeea10cc4bf0c0e 0x143c4388569072a) (w 0x110423481fb0296 0x1d6424387130c7e 0x14bc334852d0cc2 0x8cc12885350d6e))) (q (q (w 0x19a410c85fd06b6 0x14b429786610d16 0x18142f1823304a2 0x86610382090b9e) (w 0x1d440a5c14b10e9 0x108c34f422f88d6 0x5243fc83f3070a 0x19243408751018e)) (q (w 0xf5433c84bf0c46 0x177c31b86410c5a 0x14bc37781cb0c7a 0x93c29686610d06) (w 0xe8c14b42438a52 0x1a0432780dd01b2 0x145a125c1cb08ce 0x1344158814b0342)))) (q (q (q (w 0x4bc3b9812d052e 0x47408d81cb03be 0x4bc06c822f01ba 0x19840e581df025a) (w 0x222c1a780a48237 0x1c0a08ec7730aa2 0x196032811909a2 0x4662eb84bf0bc1)) (q (w 0x474032810d0241 0x65c242840f0236 0x37406c8499045e 0x14b433084ff0a66) (w 0x4bc09681e10cd2 0x14bc37781cb03be 0x84a032c1bf049e 0x804117814b0206))) (q (q (w 0x92c08c80650116 0x77c0f0812d025e 0x1bbc33485110486 0x14b429786610d16) (w 0x3ac0df824f0092 0x12610c81cb0a52 0x1a2c2d084350949 0x784448851309c6)) (q (w 0x21da032c4670396 0x102c2f6850707aa 0x36623381970ade 0x1d4444e80330a09) (w 0x165c28c868b0d02 0x22c04e80d90b42 0x119c0a985ef00ca 0x17342f584bf0bea)))))))) (q (q (q (q (q (q (q (w 0x14a410480490be6 0xfc2024c2190396 0x182a045c3f3047a 0xad4145409d802a) (w 0xe4c21384a881b3 0x10ac13a83f08207 0x10442068134821b 0x3c400580ec8233)) (q (w 0x8c411388688237 0x15fc08d84d6823b 0x14b429886610566 0x3c403583bc8243) (w 0x35c42584f10ad6 0x46c1a180f080d7 0x146427c857f0402 0xe3414182c90aee))) (q (q (w 0x6d428b850f00d6 0x94412a8231044e 0x1cd2035c0d70fa2 0x46c07882c9005a) (w 0x1adc2bf8201071a 0x14d4330884b0566 0x1f44035852d0a62 0x3c2a4406b81ae)) (q (w 0x3cc17782eb0056 0x1f54391402b81da 0x41209ac58b08ae 0x46c07881cf005a) (w 0x13e409a81fd0402 0x115c2c885190afe 0x4162338252805b 0x1ce209ac22d049d)))) (q (q (q (w 0x8b437041a1803a 0x7863d885e8836b 0xcc03a80110a09 0x4160df81048427) (w 0x157a10cc37505fd 0x8be28d83f3100e 0x29211ec4bb0eed 0x33c01640a586a6)) (q (w 0x14dc121c2550376 0x26424c424b8b22 0x6b421942538112 0xbda0d6c3f507e2) (w 0xcac10c4293863a 0x4a623b81288433 0xb3215bc72904a9 0x1c5214ec447053a))) (q (q (w 0x8cc164c4870e3a 0xc0e19385a2859b 0x8a184c357077d 0x4ac3a14023804e) (w 0xd060df8134804f 0xc5c19c82bb03c9 0xc4a15dc2d90f06 0x57a15fc3f1057e)) (q (w 0x9d429240438086 0xabe15782728673 0x45a0dac1cb0369 0x862089c113048e) (w 0x2c417c4219816e 0xa5412f424785ba 0x43c1778077009a 0x1be4076809101e6))))) (q (q (q (q (w 0x1de04a84f709fa 0x2460e580930edd 0x40417c801d0999 0x4941ba82190f8a) (w 0x8415283e2821f 0x1d8c381402180c6 0x38c18b40638366 0xa1414483828367)) (q (w 0x1aa421d869e8433 0xd0e3ba8760852b 0x3121a5c3270b19 0xa7c0d040c58006) (w 0x68609f83dd07be 0xa3c069814d09c9 0xcfc229434f8886 0x1ee03c807b062a))) (q (q (w 0xcf415d807d08a5 0xb6403d82f905f6 0x16002807b87aa 0x197203ec275057d) (w 0xad615c82b50cea 0xaee18f82d90625 0x14f202ac0cf00a9 0xe5c02a40138026)) (q (w 0xafe14283b480ab 0xc5a17dc7250db5 0x1e4004433d84f2 0x31203cc80d0ff2) (w 0x11dc21840c5800e 0x21340d78730867f 0x1da20d7c471096a 0xb6418f87df00f2)))) (q (q (q (w 0xd661ea88a480f3 0xd861b2828106c1 0x5041ee819303ed 0xdae285800886cb) (w 0xdae1b581430011 0x1c5216fc2df0ecd 0x5041f0405d80ba 0x10ac094828a86df)) (q (w 0x2b405e80088253 0x16f400a85be815b 0xfbc05084e6817b 0xe0e0f283da8143) (w 0x7941c188151049 0xa843e443ad87aa 0x5f423e42a5854a 0x227408e43b38abe))) (q (q (w 0x14dc0bb85ab049e 0x119c2b0855b0eb6 0x93c0c28482823b 0xb840d941858462) (w 0xad61d882b48367 0x8ba050c2350141 0xa3426f422f87aa 0x44c0c68116846b)) (q (w 0x4c175401f803e 0x8c4016401385d2 0x44e3cf8588805b 0x17dc35984e11129) (w 0xa4422b80a10b12 0xd7c0ee840508aa 0x45e00188bc8143 0x63613680df0fd5)))))) (q (q (q (q (q (w 0x17dc09e80ad1135 0x115414881c90396 0x37c0ff428d880a 0x5240ad8159051a) (w 0x174428c818d07ea 0x185422b80a10b22 0xa4420281dd07aa 0x2861678455002a)) (q (w 0xf5444a813d1159 0x7fe0bc8688831b 0xa3623483350909 0x3cc07880d31131) (w 0xa4619785b081a7 0x202a170c3fb0c1d 0xd8c25243358756 0x1f4c157830486c7))) (q (q (w 0x1ee43e942af81ae 0x2222182c3e907ce 0x156c08e81770e46 0x6f41cc839f01ae) (w 0xd7404c8752823b 0xd41398541081e 0xe64182811d0fa6 0x185c0de8201073e)) (q (w 0x1854167820510aa 0x73c22080d7002a 0x28430985f703a2 0xada01ac72b0396) (w 0x14dc43e866f04a6 0x264077411d89f2 0x6140a540ef809e 0x6160e881cf0882)))) (q (q (q (w 0x1124142881f04f9 0x7f40c28200837b 0x7462168780830b 0x59628c853702c9) (w 0x6b40af8285022d 0x6840c6411787aa 0x3ac19841a187aa 0xa0c2b4830884e7)) (q (w 0x9f61a4838d070e 0x73e11381cf1005 0x54435b812104f9 0x6dc12a84db0a6a) (w 0x35c084412181ae 0x197c2a281fc8213 0x98c17f41518cc2 0xc161a988da84c7))) (q (q (w 0xb612880cf0059 0xcfa01dc03b02c1 0x60c15641618512 0x11b42a3886b077a) (w 0x1adc12886df033a 0x161c2c785370d16 0xa2a0cec58b0b22 0xb2156c36906ee)) (q (w 0xb622b85910a6e 0x7e2184c4770969 0x188a17ac66305ea 0x227436d433f86aa) (w 0xac632784a50562 0x59627181650e85 0xcf2131c37104c5 0xd4c175434981ca))))) (q (q (q (q (w 0xe362b38388870f 0x166a1dac3af1069 0xaac1df43b98a32 0xeee2aa83ec8557) (w 0xef61a9835b0ba5 0x20941ee82610841 0xf660a283cf87aa 0x97a03bc0770a69)) (q (w 0x21f405386f10112 0xacc35b868705d2 0x14bc29885350d66 0x65a1edc353059e) (w 0xc3a09ac1350e3a 0x108413483dd0286 0x57413d82850e6e 0x22c1f983f102f2))) (q (q (w 0x88c32c430f87aa 0x99c15187c887c3 0x6ae1ea81ab0e82 0x189a132c2650515) (w 0x11f2042c0850982 0x22021f3c7db02f6 0x5431343e9857a 0x206233808087d7)) (q (w 0xcee23d833b0fb5 0x2324120864d0011 0x8c428743ed840a 0xfee26b827c87df) (w 0xb32214c37f0ed1 0x9a43f842cd86b6 0x123400e84d8886b 0xf5437e818d112a)))) (q (q (q (w 0xb6418f82f6831b 0x1106116870c8877 0x2094130882905e9 0x8d2225c3d507ba) (w 0x3a4335839b0552 0x1d6c35b824d0722 0x110404d87b30a46 0x3e427840938126)) (q (w 0x24c074c0d701da 0x9f4090850e8127 0x9f42bd84d681f3 0x42400586610d6e) (w 0x95c038852d0a6a 0x2e06b82310376 0x46c035857b00c1 0x146427c80f110f2))) (q (q (w 0x3e42b5865f0aee 0x58c035c0d7039e 0x22cc30a80e90016 0x2e30b80930bee) (w 0x10a405780bf0011 0x24e10485ba80e3 0x24c23084550d25 0x2fe06f88028127)) (q (w 0x3a622a869708c1 0x16fa084c5c10412 0x72c11680bf1012 0x1a3a05fc1090bee) (w 0x2fe22a80bf0d2e 0x5405e88090c4d 0x24c17280bf0c2a 0x2fc1828092817f))))))) (q (q (q (q (q (q (w 0x4262c684550dea 0x1bd208dc2291181 0x16340848615002a 0x1722084c09308aa) (w 0x24c17280bd060a 0x24e08485bf017e 0x1ff205ec1330c2d 0x2fe1d782df0436)) (q (w 0x42623a81d70fb5 0x24e049834b0b75 0x186a090c0e50011 0x1f2c243413387d6) (w 0x93a0b1c6690f3e 0x4843c1421b831e 0x8a620687608243 0x1d44213814d052d))) (q (q (w 0x1984377864f094a 0x14bc2d085ad00ea 0xd040b2876d0a5a 0x1940e58467037e) (w 0x49400f4235845a 0xf5422d83dd0092 0x1c2c20583450bda 0x119c1978197090a)) (q (w 0x185410385f7045a 0x77c44e8212803f 0x138c34586810ea2 0x7c2d085970a32) (w 0x8b40328083046a 0x3a410385f70396 0x36c30a83e508ce 0x7e04985bb0c1a)))) (q (q (q (w 0x1d440fe80750295 0x185a024c1cb08d6 0x16ec306801f0742 0x1961dd85f6803f) (w 0x1e0a06dc17b03b1 0x61a074c12101c6 0x1ce0d280730836 0x4a2090c1410e7d)) (q (w 0x143426183d901b6 0x24c412826910c6 0x7c3e783d5076e 0x1a2c26540db800e) (w 0x8b40ef86170a26 0x17dc21a81290396 0x24c0bd814103b2 0x1c00f87cf07aa))) (q (q (w 0x137445e417b8256 0x36c0bd8145040e 0x36e1ea847f0126 0x51621687490955) (w 0x1e920bdc1a91049 0x1bbc013418790ae 0x95c205852f07ba 0x16040c781c3087a)) (q (w 0xef4126402783c6 0x8b401380730246 0x108c04985f7075a 0xa6c15282870f9e) (w 0xf5400f83b7050a 0xb8c0908144804f 0x81c22e84dd0986 0x186406d8287004e))))) (q (q (q (q (w 0x24c42b80070006 0xf542dd847f076e 0x9e307801f0f9e 0x168c01386f30b75) (w 0x102c09a40738b76 0x4b433083dd0092 0x1dbc296812b025e 0x8b40df83410a9e)) (q (w 0xf5403985f70396 0x24c01385e90c52 0x462013c0930f56 0x18fc41784850092) (w 0x72c3b7854f0022 0x19a4377852d0cc2 0x12611682510a5e 0x374024835b0149))) (q (q (w 0x1dbc2a7801100ea 0x17dc40281cb045a 0xc0c0134011803e 0x1852008c0110b76) (w 0x4419380278d5a 0x9e00880268093 0x1b543ae841702d1 0x11c425d86fb040e)) (q (w 0xcb40c386150006 0x4404983d5004e 0x54018861c804f 0x124013863d0c52) (w 0xa2a013c0110126 0x5fc36181d30676 0x82c3c7873b112e 0x11c425d86fb085a)))) (q (q (q (w 0x17241ea87cf0a9a 0x7c04980270b86 0x6fc3c240118022 0x108c00f80110c2e) (w 0x183a008c0930bca 0x4600f80110f9e 0x1eb200fc4bb035d 0x4600883d70126)) (q (w 0x14b41ab865f055d 0x135c38a82c905ae 0x3e413e82310822 0x13c06b87d1039e) (w 0x59c3d44027809a 0x13e439680ed0002 0x9c2bb85370a32 0x6fc06b804f009a))) (q (q (w 0x9e2bb80f88003 0x3c402e84f90462 0x612000c1cf0002 0x165c278851901de) (w 0x1f4c0a885610a5a 0x136a018c2cf01ae 0x1360678049831e 0x17ca02ec23306c5)) (q (w 0x6404640739126 0xbfc13d8267057a 0x1bac061844d05b2 0x1d6123868f0012) (w 0x1a3c375844d02bd 0x1d6123800900ea 0x1ae2f4806b0be5 0xfe413584ad057d)))))) (q (q (q (q (q (w 0xb6415d88130876 0x1a3c3d6408d8006 0xf7424484c28127 0x7a40f784ab0fb6) (w 0xf54230845b05f2 0x114417982d4814b 0xbfc0f7882481b7 0x8e406d849c81bb)) (q (w 0xd94094817f0986 0x114406e82f304c2 0x146c0ae80a50892 0x116c04983d50d62) (w 0x37206dc07508c2 0xb6c049846103ca 0x3be06d807504ee 0x24c1ea80a507e5))) (q (q (w 0x1d406d804701de 0xbe40f783ce80eb 0x79411782db02f2 0xf541b58277008e) (w 0x20b423080dd048e 0x7a41f383ce814b 0x36e23082f903de 0x176233805d0ba9)) (q (w 0x19c02e80d70091 0x124093804c8093 0x11441798365038a 0x108c0a483cd01b6) (w 0x203c14482150572 0x2940d686b10a36 0x20b440386150c2e 0x374130867f0c32)))) (q (q (q (w 0x441ea836b08c2 0x19e03a868f048e 0x12942d685370435 0x1bc0a381f70442) (w 0x2284211884102f2 0x6b4020804707e6 0xa8400186170c32 0x113413582850532)) (q (w 0x3043a782ff08a2 0x185430b846700ce 0xc03a868f108a 0x11e13c83f68083) (w 0x14bc334856f0c1d 0x1744233823304a2 0x211430a806700df 0x17dc020861700ea))) (q (q (w 0x1d8414688708083 0x14b4297867b0cd2 0x6642338251039e 0x1bc1538221046e) (w 0x1be30a801101ae 0x1bc2f481050c51 0x88430b86150d1e 0xb6413181f70516)) (q (w 0x30c011845105b6 0x91c02080090dd6 0x17dc03a884500ce 0x8c40380748047) (w 0x8a42f640238bee 0x185c23387b100e6 0xdcc1ba8615097e 0x5f437240418d1e))))) (q (q (q (q (w 0x215c0ea808b0fb6 0x122033c3d50012 0x108c30c8011038a 0x132024c3d510da) (w 0x5041ee819500da 0x8bc16081490092 0x19c10a886d0c32 0x1cdc17881e50672)) (q (w 0x185c02083d50356 0x4425f83c5078e 0xdd41b883670d1e 0x10622d83730c2a) (w 0x79c3ed40498c1a 0x12443e483dd05e2 0xe0a026c3d50916 0x51409482db0546))) (q (q (w 0x19e1ea814103ce 0x102c30a82cd0ba1 0x1341ea806707ba 0x130c10c80490f9e) (w 0x24c22d804d0082 0x8c230868f0bca 0x15340f240498bee 0xf5422d87370986)) (q (w 0x784126860c809b 0x10ac3d2844d1002 0xa2c347845b0986 0xdfc1b6837d009a) (w 0x8c1a280410092 0x47401340238bee 0xc3c04788bc804f 0xf6c12a404187aa)))) (q (w 0x18243d881bf07ae 0x4430a860d0c16 0x17dc34780230bca 0x182c45c86088093) (w 0x12409986ad0c2e 0x24c0230022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2535553769544134258024027533811734),(2,69823915677937673894011027),(5,9187239726320125141017),(8,16711999512),(9,841829453254155232924540715084),(10,16979255381),(11,128450877253388956818538501),(12,1121527164602957921),(13,828759099802173573),(15,1148557009912316124),(16,8449383495065305981060),(17,1121523315305521204),(18,1031448573710205077),(19,309514329482587030164846485529),(21,841883854916015369390571855892),(22,8389599257),(23,76473081297118850762317849),(24,4612077878328911274009),(26,11437994728530652078105),(27,8486204891529061244949),(29,126455515504777),(32,76170850062925668460101800),(33,1040455772025454743),(34,139102516093015),(35,1071983719336951943),(36,9187519003381078868020),(40,1878069772278399068),(41,136901614051380),(42,69827109330969),(44,27448000561),(46,7895909094916935762006),(48,1475820599486753849348),(49,792320012116512374461324165161),(50,534855084593248318369779728436),(52,572008833749524500),(53,76170222598843252359888921),(56,76473745542069733964357766),(59,794787731761288250733589930009),(60,1121518367771648213),(61,571997517233665424539738333316),(62,8523413694331284504783),(63,12081062043),(64,69827377856565),(66,636377653938295084474554318944),(70,2865984717634721655692633450528996985243484295),(72,32988905840665),(73,136904500248757),(78,16980295765),(79,1819524074754777141),(80,8120885333),(81,1884201),(83,1261054627659587589),(86,99516339626118),(87,1139529467276009619),(94,136904298913918),(95,77078356174454473648431291),(98,810733705035423879),(100,153933305774099),(104,572013784035155993),(105,1842126184926879752),(106,12618036868861837647879),(108,119860794851527),(112,391846156487041044),(115,83573018247301),(116,8523395679932774555780),(123,1261054628464893974),(125,3557007382),(129,210015244525647),(131,66497856896835771314626700),(132,9335092958719131476115),(134,1148544913740849359),(135,68010047306130619840536724),(136,141304157438079),(137,13909408032113662918716),(138,9445872497403442348204),(139,76776087744999524440522920),(141,38387490355314591816695861),(143,382838957232504857),(165,2140020493476518051844),(169,69827377815605),(170,30829748429675369062522886),(176,1153061707776245979),(177,126039040121980185595256892),(178,238048294379561),(181,2302000),(187,15385147574503235821645),(189,1040457423172247716),(192,1441321209106374676),(198,75264155698215246334697641),(206,1697926886628008030),(207,633901773896604304574244364498),(208,76170850062924567069237417),(214,1144041314113405126),(215,1153061709319749852),(217,972895730300821651),(218,68727597342756),(222,9261301474976778084557),(224,9408979025201223631001),(231,8389091350),(232,1148555909729673388),(238,1884281),(242,1031444175731146949),(255,138551150108828),(262,139104932864215),(267,6641530511650326749316),(270,1017933926738911410),(271,968391031027835033),(274,1441201364016922653),(283,103915996954781),(285,139100905914525),(286,1148557009912258773),(287,9445872477612233072813),(289,21475827737),(290,1884328),(293,25301032985),(294,6510313559),(297,1824004580007124998),(302,12544240884268098854917),(303,3689691126247949647876),(306,1031444175261311109),(313,1008925627905638425),(321,224306412503116),(327,153934379556871),(328,136904298405940),(329,8302025743299115630788),(330,69826371133534),(334,1139535514053419196),(338,127008962617485),(341,1585320401524457551),(342,139103322218702),(344,945824578021038801564278931500),(345,3449113),(346,9445881502405955821775),(347,222122824122409),(353,228712445124700),(357,193520556802065),(368,1867879),(378,69219010019235597269770404),(381,945824577467492357567846662188),(382,990910129817288852),(387,93997672215712058747043860),(388,1153061707239350462),(389,20804059161),(390,2793520),(391,76171108326358146120057000),(402,119307280056406),(410,9408852906269715611783),(411,1711436586065633325),(412,8523409190731657134287),(414,8523368657784918950023),(415,9298113844446847803421),(416,175930249486377),(417,68726724984854),(420,8523368657784918974599),(423,45632484220935),(428,1139537714687090857),(432,12839492374438441811996),(434,8449626698792509481108),(439,8449626711987857039533),(444,27114602549),(448,9445872513899338244253),(449,8707894651365021622478),(451,12544348973407935283220),(452,1783495277937418316),(454,38386973868998523669897220),(464,140204444491929),(473,9372081034555299676359),(474,1148538315999994006),(476,29058818070),(478,954848891298914397),(488,77380661308244735987212448),(489,71780786478927096936621061469066403846),(496,1387155418434150425),(500,9187555032727920631942),(502,9335173997121393369222),(503,1842040971165384750),(509,106390084249002788580802564),(511,1040457422299537541),(513,15436029993),(514,1867897),(521,1878069770868924493),(522,208915598770235),(526,2751774745),(532,9335174015816043831444),(536,9445881521098660233422),(539,69825498636313),(541,1121517267924459716),(546,126455716831366),(549,623991603715500587372449800356),(559,1153058408100200601),(561,76473081517828224362913961),(588,222652312633348),(593,38387896242240905932324934),(597,9482775003198496850098),(600,29058547750),(601,136903762026582),(615,139103053717710),(617,1139547610023649464),(618,26389956968468),(622,136903493353625),(625,3547445),(629,3318029),(631,1139534415213011077),(635,3514649),(636,3547417),(642,30829305680793252013326340),(643,32988906012708),(644,222657145061452),(645,1031448573777313925),(651,217707194990636),(652,3547447),(654,815249949046530182),(659,3318109),(667,3547457),(668,572025879065493552),(669,4612172460519632535612),(676,3136320334185749331972),(678,1148554809681158351),(680,217709342736460),(684,85772108210197),(686,3449175),(689,1040455773166289031),(690,1040455773166313607),(691,218254736023556),(698,193520556793941),(700,69825498669141),(702,1914090322020401200),(703,20803952659),(705,1531277205727518788),(706,1585336894333083733),(713,153937332346899),(714,4685909895569302265876),(716,9334881263145278742681),(722,50583239335956),(799,8389361709),(806,6936804533563372576901),(808,1540282755446382614),(809,114860497212369227316109380),(813,1387155418501259289),(816,3383607),(817,1022420481855627428),(818,29138736037908),(820,3416445),(822,1022418282630906004),(827,66498963579883003948712076),(832,20804182038),(837,3383679),(839,136903694655657),(840,119307280253012),(841,119305065365528),(843,119305065463832),(844,2302073),(847,69826371108912),(848,572013783833608233),(849,1148557009912299708),(852,572017632325910608),(854,140204713124056),(857,3416405),(859,3514721),(860,53332622934076),(861,2531388),(863,3449173),(865,1148557009912176828),(866,3137857),(868,2629943),(869,21542354982),(870,16912711741),(872,6936804533563708219540),(875,11363577184513824161817),(877,3320765255823988736044),(878,846777897163399315),(879,210015244632161),(881,990910129817165977),(887,3416373),(888,193520556744781),(891,9334881263146218266772),(892,3514709),(893,140204713124024),(894,140754199945385),(895,9335052421375286984858),(896,20804157465),(899,1585335794821406800),(904,5704687641),(907,21476286524),(909,1139542110049312935),(911,3121212),(912,138554371514557),(914,210015244632123),(918,175930249445405),(919,1788082985371860996),(920,1153061709319880926),(921,572024229193990182),(922,3320765255821304053764),(923,1135033015347019972),(925,139100905971886),(926,227057674862686),(927,1031448573240516772),(933,1139536614974398628),(934,391859901523345433),(936,20804182054),(937,4612172457770383466516),(939,1026939476591943827),(948,1121517267924459668),(949,8523395679381877997718),(951,32988906012692),(952,8389042196),(956,56628070391830),(959,2621481),(961,8523395679932774531204),(963,20805214246),(964,21475221521),(967,1139536614974202029),(969,6896328780477671077391603794493444),(970,15200680126069894455316),(971,114860497212360430753120276),(972,193520556703823),(973,1711436584052219964),(974,1711498158918041660),(976,15301845101),(977,2621608),(978,1148554810150936802),(979,1153058408234393753),(981,1376357),(982,1867944),(983,1585320401457291293),(984,1867817),(991,69521204589670402033369222),(992,1035946675980648595),(993,65289927187891973176492167),(995,129757876101284),(996,129757876101316),(997,127008961830981),(998,972895731307823254),(999,1121527164602982497),(1001,1540278906820018201),(1005,1126026915805282482),(1007,990910679573217413),(1008,544986138151632964),(1009,11843246591219194896409),(1014,21475860533),(1015,117661570228361),(1019,972895731106570390),(1021,20804182041),(1023,972894631594926228),(1025,4026941462),(1026,8389042198),(1027,140204444491992),(1029,999917878962176135),(1032,1040457422433755271),(1033,972895731106242695),(1038,1139528917520195737),(1040,170982581944430),(1041,16913375373),(1042,127008962543780),(1044,138554371571901),(1045,999919528296767623),(1046,139104932864216),(1048,9187469458837173674137),(1050,999919528296767638),(1051,69825901346857),(1052,1148557009912266936),(1056,139654017433777),(1058,139104932864213),(1059,619039843558363570424115511442),(1065,53332153114677),(1066,140204444491960),(1067,8818584123006264868998),(1068,1040455773099180166),(1072,1139534415213011092),(1073,136903493329049),(1074,1837521980522930254),(1075,991273),(1078,130857387704455),(1079,210015244755047),(1080,4612176960270029504558),(1090,1711436585126027349),(1094,1376377),(1095,633902378470167534939766292628),(1096,32988905996308),(1099,9445872513898734067886),(1100,1842018978516606982),(1102,210015244730415),(1104,1144041314113142950),(1111,6789217066326187810969),(1113,1148557009911980201),(1114,6789217066326523355284),(1119,127006881923183),(1122,1144050652847726677),(1124,1139511872942481555),(1125,125909249589285),(1127,127008961519655),(1129,139653412798505),(1131,139104932528254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715249,get4 s2715249 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715249 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xc413681170f61 0x201c30a860b0c12 0x8c2f28049105a 0xc62fb868f0022) (w 0x12aa021c0430631 0x4407583110a3a 0x12613c83d50f4a 0x1e0c0a182651049)) (q (w 0x12b40218049076a 0x116c261854d0f4a 0xc2a021c3d50d1e 0x129421183f30292) (w 0x1dfc29686610d16 0x10c403861708ce 0x24c1ea85e50c2a 0xc42fb868f0022))) (q (q (w 0x10e04985f68063 0x29c14786f10e69 0xacc35b83930afe 0x14c429a869f0cc2) (w 0x15e412a84230a5a 0x182430681bf0f9e 0x18a024c0110bca 0x1c9425482550372)) (q (w 0x13c427b868b0a6a 0x185c0248042809b 0x116c01884c10d5a 0x8e2fb868f0046) (w 0x157410088cf0fa5 0x12942d685a90a32 0x16b2018c01101ae 0x35c25280310772)))) (q (q (q (w 0x5ea018c05d0022 0xecc08b404387aa 0x5040f387db03a2 0x10414382e30086) (w 0xf541028857000e 0xddc0f6849e80bb 0xa2a031c74b082e 0x45424d842f08e6)) (q (w 0xda4247884680cf 0x1f240f381ed00ce 0x1e3c0318269104a 0x215c003800300ba) (w 0x182202ec20507aa 0x116402e830f013a 0x3ac19885f7040a 0xc202ec0230022))) (q (q (w 0xb8c3ed81eb0cee 0xa9402180070766 0x1041f48423050e 0x6842338117061e) (w 0xf241e186170c2a 0x17422e88550982 0x17dc00880eb0662 0xc8c30640318046)) (q (w 0xc601880418046 0x110c21f882103f9 0x8c13980108087 0xd43d5405d8082) (w 0x35c32885610a32 0x227419b86da80c7 0x119c1cf8399082a 0x185c33484130b5a))))) (q (q (q (q (w 0xd442a851f0a32 0x1e8420385e5040a 0x182c00880630bee 0x18e04e8614806b) (w 0xc402e860f006a 0x1cc2018c6090082 0x183201ac42b0762 0xc601180310652)) (q (w 0x2e37e81110015 0x106004815b008d 0x1dac27883850e79 0x5cc025803901e6) (w 0xcc201cc15b04f2 0x11e06080ad0aca 0x130c13c88c90011 0x6c1fa81730fde))) (q (q (w 0x5640d3842f085a 0x68200dc047116a 0x814011813d0896 0x9c03540478bee) (w 0x11fc1a981cf0c7e 0x4406b83010062 0x9c00085e6804f 0x4406b803107ca)) (q (w 0xb9400085e4804f 0x35c01883e5004e 0x17dc008800b0022 0x6018847f076e) (w 0xedc2fb81110df9 0x1c02005c47f0062 0x20c3ca87530cc2 0x1b74020842d0da2)))) (q (q (q (w 0x3ac19882050c9a 0x11fc02387a1076e 0x442fb800b0c2e 0x4259860906a6) (w 0x121a005c0310046 0xd4c00582210e3e 0x12cc01887a10c12 0x11fc02380230002)) (q (w 0x13e435f802a8017 0x16842ce82c7058a 0x1b3404a84870a76 0xef42e887a10c12) (w 0x11fc00880470016 0x8c00084b30062 0x1b3403b872c8017 0x17942e88609037e))) (q (q (w 0x1eb41eb801108fe 0x425983bd0016 0x1522013c0310046 0xacc009828f014e) (w 0x15c2009c2550a62 0x1bc4163840f0afa 0xac18680128057 0xf5c00885e5037e)) (q (w 0x2c3d687cf0846 0x226439740138062 0x1792015c28f014e 0x44279800b051e) (w 0x22404c8792808f 0x126202ec3870097 0x185a033c2b70192 0x844392817f085a)))))) (q (q (q (q (q (w 0x13c00b406b8846 0xadc275805f00ce 0x94c09582810596 0x9640a0806b056e) (w 0x102c20887c907ba 0x154c37c859f110a 0x15b42d3804700ba 0x442fb852f09e6)) (q (w 0x1eb43e783d507ae 0x1794013810b0062 0x4c16882810016 0x160c3e58884802f) (w 0x4c00b86b30cd2 0x4e00587ad0062 0x5e0a586cb056d 0x1ac2d685190e01))) (q (q (w 0x2641a78253002e 0xba4177844305a6 0x1f241ee82590282 0x442fb840b0822) (w 0x1acc2f287cf07aa 0x5e018800b0f5a 0x208c15181070011 0xdbc0bf80290286)) (q (w 0x97c41287c90e6e 0x22404c8259085a 0xe1c17486170106 0x5c240843f08ce) (w 0x1acc33481630442 0xf5c23f85f70022 0x2c3d687cf07aa 0x4c13f80270062)))) (q (q (q (w 0x2c2b687068017 0x2e0188013058a 0x2a009c4b30c11 0x8c000801306a6) (w 0x22cc3d140018062 0x14bc00086150bee 0x6dc21c82fa8017 0xefc12a81030376)) (q (w 0x15b429785850de2 0xc400586170b4e 0x1b0c05f828a8017 0x1534216873b02fe) (w 0x1f3c3c780490c2e 0xedc2fb87ad07aa 0x417286150062 0x96c1c68042802f))) (q (q (w 0x156417782eb0b2a 0x3ac00c84230036 0xc437e8205076e 0x9742fb88b30c2e) (w 0x185400586b30022 0x1562005c0230002 0x169400cc0830dee 0x634307800b089e)) (q (w 0x440758017040a 0x417286150bee 0x430a80150c16 0x4c12680308017) (w 0x2192005c0230016 0x1a7c1c983890056 0x1f3c21181bf009a 0x4c3d685e506a2))))) (q (q (q (q (w 0x2c0118011086e 0xa1442040178062 0x6409b8039083e 0x111c2278663093a) (w 0xfb432685650082 0xcc42e882411192 0xd141db801101d6 0xc400983550942)) (q (w 0x81425984630016 0x662fb8023002e 0x232432684230081 0xcc42e880190482) (w 0x3ac259801306aa 0xc41db80230022 0x17dc00b82050016 0x5e0188011086e))) (q (q (w 0x225c21687cf0f59 0x185c25d84710dfa 0x2c1a28615002e 0x62fb80310002) (w 0x76c01787110025 0x2e000801101d6 0x1f6a009c22b0121 0xa2a00bc2db08e6)) (q (w 0x5c00cc383082e 0xb74084401783b2 0x8e11181548037 0x12a44098279117d) (w 0x1e43ef83850012 0x9e30b800b05b2 0x7ec28c85ad0c16 0x76c01781cb0976)))) (q (q (q (w 0x2bc00880eb0002 0x116a015c37f0016 0xae01580318016 0x76c017843b0c15) (w 0xe6000801101d6 0x1dba020c2790119 0x10430540438446 0x2401c826b053a)) (q (w 0x4407581db005e 0x2c05783b70002 0xe61eb803106fe 0x1f7c22682d910b1) (w 0x1412020c00b0006 0x141c06580970262 0x6640e588030ede 0xe401482210476))) (q (q (w 0x41f280410012 0xdfc00580af0022 0xa6304802b0292 0x401480130ba1) (w 0x14643fd40298022 0xdfc013802b8b5a 0x21400985d7015e 0x182401884c10976)) (q (w 0x76c00880eb0052 0x792013c00b0002 0xa621d800900f6 0x82c267881107fe) (w 0xb641ea846100fa 0xc426080850c62 0x40ed801101d6 0x4c00040398016))))))) (q (q (q (q (q (q (w 0x31c33240138022 0x10a40388083067a 0xb6400580130bb2 0x40ed802f0c52) (w 0x5a009c01101d6 0x10cc13d817d000e 0x22003c3d5035a 0x22840bf815b0036)) (q (w 0x40ed8007085e 0x1e1ff835907aa 0x1f440884cf0051 0x82c1ff800705b2) (w 0x4c1ea84610f9e 0x3ac01c80310976 0x2c00081db0022 0x2003c0270c12))) (q (q (w 0x185400880070e22 0x43fd8010800f 0x43f6852d0cc2 0x1aec32d4001800e) (w 0x2e0678804800f 0x21ba008c2050bed 0x912009c2510d8a 0x79417b40178002)) (q (w 0x41d381608037 0xa601586de804f 0x17c2015c3970339 0x3042fb4017802e) (w 0xc605a85f6805f 0x1e5a01cc1d50bed 0x17da020c5570b42 0x7c42fb4047826e)))) (q (q (q (w 0x1360fa85f68093 0x17da027c1f30bed 0x7dc2fb405d8176 0x19e0fc85f680bf) (w 0x17da035c0a90bed 0x2e42fb406f8162 0x1ce10185f680e3 0x17da03ac13b0bed)) (q (w 0x4f42fb407783a6 0x1f60ed820e80f7 0x17da042c2410bed 0x76c03f4089846e) (w 0x22e10f85f680ff 0x17da046c23f0bed 0x198c2fb408f8e76 0x24e33685f68123))) (q (q (w 0x17da04ac7570bed 0x1e9c2fb409d8e36 0x29e37185f6814b 0x17da054c8630bed) (w 0x223c2fb40ad915e 0x2c62cc85f6815f 0x85a05ac8c90bed 0xd942fb40b983b6)) (q (w 0x2fe0ed80c48177 0x1b5a060c2f50bed 0x3c00682ed0886 0x1884000861e801b) (w 0x30e0df8778801f 0x6e18e82d90035 0x43a062c09307bd 0x89c1f740c98656))))) (q (q (q (q (w 0x5600a86148197 0x13a06dc0010145 0x115a06ec0850062 0x1e741f1402b8056) (w 0x223400b40eb8cd2 0x37e06f80fa802f 0xc4c1e581bd01b1 0xe8c14140d98892)) (q (w 0xcc34040ef873a 0x1f8c12840338ea2 0x32e06580ee81e3 0x3be1de833f0bbd) (w 0x115c21f80510b11 0x19a432940518fc2 0x44c22b40f98d66 0x40e0ba801681f7))) (q (q (w 0x5a082c44f009d 0x1144027407b80f6 0x1ac01c804c809f 0x18241aa85d080d7) (w 0xf40278316820f 0x5a01ec0e501fa 0x38c3e0404f80ae 0x32202bc3270002)) (q (w 0x5c400b40b7816e 0x24277860c8193 0xa2a071c2d91016 0x9a07ec3af0762) (w 0x42184027897e 0x43e0bb80148213 0x5a006c0990019 0x11c00b40998412)))) (q (q (q (w 0x16e02d8016808f 0x5a03ac075002d 0x56400b411182ae 0x4560ad80168227) (w 0x5a08bc139002d 0x1cc00b4119827e 0x46008801680e7 0x5a08ec16d002d)) (q (w 0x1ec1ef401782de 0x48e04c84608243 0x5ac0694127864e 0x182c16c829281a7) (w 0x1882094c37104c2 0x1822095c62b118a 0x1b241a0412d808a 0x1efc3e6412f8ea2))) (q (q (w 0xf5408c850a8263 0x4d600884608267 0x19a045c2670115 0x4c2038c07100ea) (w 0x1ec026407585b2 0x25603980950072 0x4c608184450191 0xd601a82ad035d)) (q (w 0x10b40bf81170e7d 0xc2425b84790516 0xf7209bc3d5096a 0x2209cc419022e) (w 0x40a09dc04f00b6 0xa0a09ec18b0322 0x52408e405980b2 0x5061628798827f)))))) (q (q (q (q (q (w 0x1bc40a0850906f1 0x1adc2ba85910a6e 0x1e2428b41418b1e 0x164c066856700c2) (w 0x26c0c083e1001a 0x3361d7828a80c3 0x1acc334879b070d 0x964075414386a6)) (q (w 0x3ae22b80fb0b12 0x8a07dc14108ad 0x66c12880330306 0x1832011c75104aa) (w 0x9941ef403381f6 0x31c34040fb876a 0x3a428c811901f6 0x115c2dd83250b22))) (q (q (w 0xcc1d580a1076e 0x10140ee83d5021a 0xce050860b0e22 0xf74012849300cd) (w 0x21b2074c3d500f6 0x11c004817f085a 0x2c4038810500ee 0x21401880dd016a)) (q (w 0x20a4033403180e6 0xf741ef8025053e 0x142023c3d500f6 0xf741ef840b04b2) (w 0x2ba028c3d500f6 0x434012874b019a 0x2be1ea807b01d2 0x1012024c0770091)))) (q (q (q (w 0x7740398615015e 0x39c41a40af8066 0xa2c13483af1056 0x1ec1ef810d0e96) (w 0x1154199840507aa 0x18540ee8033015e 0x1ebc1558224815f 0x1012058c6f106aa)) (q (w 0xcc0ee805180a2 0x96407c40b586a6 0x2d405740cd8816 0x15d405840af8c1a) (w 0x164429b80310baa 0xc622b858f0d6e 0x14dc01882430b7d 0x5430a84570b22))) (q (q (w 0xc6057803303ba 0x774018835300a1 0x92c22b40318066 0xc6018860c80a3) (w 0xd61d584bd0069 0x52422b84b10b21 0x7402f80170392 0x10840c5819304d2)) (q (w 0xf741ef8025053e 0x10140ee83d500f6 0xc401981dd006a 0xce050860a8063) (w 0xc620486090062 0x87201ac0910049 0xf403240af80ee 0xc84053805d092a))))) (q (q (q (q (w 0x1960168614807b 0x1f6c03f86ff0031 0x661ea8471099e 0x45c1ee818b0239) (w 0x243ed81d702fe 0x9e421684af00fa 0xc5418d83f30642 0x1a043a880c70292)) (q (w 0xb6422a85910a32 0x115c1ea80310266 0x43400c84c7026e 0xb6422a840507aa) (w 0x2200cc03103ba 0x4a4099828b000a 0xc7419a8339080a 0x77416c83010032))) (q (q (w 0x4542b140058062 0x11dc3ed80390012 0xf5408683df03ca 0x14202813300f6) (w 0x102401882d903ba 0xbdc1308404800b 0xbf200cc03106f6 0x3b4041840503ca)) (q (w 0xa2c1bd80cf0d32 0xc400283b1075e 0xc8402e87fe8073 0x20742eb407d85b2) (w 0x1fe116822b0c6e 0xc416c80190c29 0x141d883af0516 0x6601885bb0642)))) (q (q (q (w 0x7941ea88cb0369 0xebc1d88031080a 0x6600281dd0032 0xc400c807d0b75) (w 0x141d883af0516 0x1401c8064800b 0x73402140058c2e 0xacc00680f28033)) (q (w 0x14c42b386ef0d66 0x1641bc84d50a5e 0x26c00c85090aa2 0x1a7c16280588073) (w 0x64034811b0d52 0x19604c81c08087 0x159c37786b30019 0xde426a80d30a5e))) (q (q (w 0x2194284855100b2 0x26c00c8351068e 0x185c03285ba801b 0x341c9804280b3) (w 0x3604d8351068e 0x1a8c110811f00b1 0x16ea021c6170396 0x10c0068059824e)) (q (w 0xa2006c613068a 0x16ec014c611084a 0x182411e8617103a 0x3600686130002) (w 0x2fc03a4043820e 0x1f7c09380658172 0x10c16c831f0ed2 0xd1400686130002)))))))) (q (q (q (q (q (q (q (w 0x10e0678802801b 0xd143b480830ee1 0x14dc3f640758c2a 0x1d41a9860880fb) (w 0x10a03ac00d0c26 0x1d430a40438396 0xe0407e400d801a 0x7e238801f0976)) (q (w 0x184c03ac0010c21 0x12ec00f819e8163 0x7e18f82d908e2 0x3605884010019) (w 0x19201cc2c50071 0xb6418f87690fbe 0x27c02140658002 0xc7c41686390b82))) (q (q (w 0x7e03c801f070a 0x7c04fc20d0c35 0x20c4269861a803f 0x149c06d801f0132) (w 0x341a2847f06c2 0x8b4034401f8216 0x18341d58617070a 0x185403c87690106)) (q (w 0xad406c810880d3 0x12fc01383ab0796 0xc8c0a98625004f 0x4034800f0c36) (w 0x12fc1e840698c2a 0xd1400f8068816b 0x34306401f801a 0x1c442e04069841a)))) (q (q (q (w 0x4ba05cc00d003e 0x431980bf829e 0x1a430a80b9024e 0x1a2c15840b9801a) (w 0x6600c852d0822 0x26c0df82550102 0x119c00084010b8a 0x18541ae834d017a)) (q (w 0x2f605c801f00d2 0x31e11681bf0a71 0x22440a682e707a5 0x6fc0e5812f02ca) (w 0x8b423380c7080e 0x2d619180b4818f 0x31c05a80bf0c85 0x41a280bd024a))) (q (q (w 0x2e40348615003e 0x20400c8250816b 0x119c0a985c50136 0x9a00cc22d0002) (w 0x172a013c3230002 0x8b400c8027000e 0x3940598008800f 0x15c09d80ff0202)) (q (w 0x2d400381250132 0xd341ae80b90646 0xd1400f80690c2a 0x1854032809e800f) (w 0x9c00986248033 0x64007861b045a 0x20b430a401380ca 0x176a00cc60d0646))))) (q (q (q (q (w 0x17841af800102a6 0x1834013801906be 0x341a28013068a 0x1a8431c4013800e) (w 0xff4318826101fa 0xe1403f80010c66 0x7e04c84dc8033 0x186c03c843b0032)) (q (w 0xe940f2863a8033 0x1e421d84070752 0x6400084010c3e 0xf0409d87c280af) (w 0x1f7c22f80ab0012 0xc9c16c80790ed2 0x54c31240658132 0x134c30a8065001e))) (q (q (w 0x6401380570132 0x6fc1158890801f 0x420085db006e 0x1c009800f024e) (w 0x1e309800d068a 0x361d283a90035 0x1bc41df85750071 0x3dc03080f2801f)) (q (w 0x14dc27c84e30d66 0x3e00785770ada 0x3a009c38b10e1 0xc7c304809b000e) (w 0x186a003c5bb0c26 0xc8c18f85c10e22 0x40518613000e 0x401440078c26)))) (q (q (q (w 0x3e30b85bb0c26 0x185411680430b75 0x184c003800f0d5a 0x20b40a98614801f) (w 0x201c30b80010c22 0x3c00386130c1a 0x3e0938612800f 0xb843084007800e)) (q (w 0x2407287f68033 0x184c06d80068037 0x47401d8102800f 0x9bc1cf84a2804f) (w 0xde003860a8053 0xe600380df0c15 0x174201dc0db0c25 0x109414a40398072))) (q (q (w 0x15e03a860d071e 0x185c35182210085 0x182c01c805706fe 0x10e30a80070c26) (w 0x10c309801f0b75 0x54304401f8076 0x7e00f80070c16 0x184c00f88450c29)) (q (w 0x1c30580150c12 0x10e1c88036803f 0x25c04380d507f5 0x1f407085610aee) (w 0xdc02180b1045a 0x16ea01bc60d003e 0xb9434940438246 0x10c3094057806e)))))) (q (q (q (q (q (w 0x40518057006e 0x2c00f40378c26 0x16ec04c80b68017 0xdc01c86130016) (w 0x7e30980010146 0x183400f88530c11 0x10a003c0070c16 0xedc309800b0d2e)) (q (w 0x1024003c03b000e 0x7e096860a8017 0x1892002c0050c15 0x146401140378062) (w 0xf9422b85910a6e 0x2c00381dd000e 0x17404a801a800f 0x1c04582d90642))) (q (q (w 0x9d40d980088017 0x100c005401b8692 0x185405384cf0036 0x1c19082d90116) (w 0x294029803c8017 0x18540058613000e 0x6e172801e8017 0x184a00fc00b0c2a)) (q (w 0x1c039869108c2 0xe600380a88047 0x1842011c2e50045 0x184c000838f106e) (w 0x20e430b40238046 0x8c309832d00a6 0x184a011c0070c16 0x7c011860d108a)))) (q (q (q (w 0x2ba005c6150016 0x16ea00fc17f000e 0x154306400b8016 0x38a011c045000a) (w 0xdcc18e806f001a 0x1c01183b710c2 0x185400d800b0c2a 0x6e0038134801b)) (q (w 0x343098023863e 0x360068612807b 0x183201ec03d01b6 0x2c000861101a2) (w 0x34422803d0c16 0x4446b40438c2a 0x35c0614045800e 0x10c0008611008a))) (q (q (w 0x3430586150016 0x2441ee400b807a 0x1f1c39083de801b 0x1c03d800b08fe) (w 0x1ec049806703ba 0x184c003807300ba 0xf62dd86130812 0x184c01e802d0015)) (q (w 0xf406d8022807b 0xf7413088288047 0x11600d803c8087 0x10a011c0230c15) (w 0x2c23f80c50126 0xe42dd4043800e 0x14d438b4039807a 0x3b40ff84f7004e))))) (q (q (q (q (w 0x35c0218083005e 0x8c000800b08fe 0x1ec06080390442 0x1c01e8011008a) (w 0x2c06d803c8017 0x184c36680ea8017 0x4c2011c00b0c12 0x172a017c00900b6)) (q (w 0xae2e380310056 0xe6003800b00e6 0x444047804902fd 0x13c08180c9011a) (w 0x44c047403d800e 0xbc02d80710192 0x1c035803d0012 0xe403d86150013))) (q (q (w 0xf600383b7098a 0x44405683bd0045 0x1ac017804f0192 0x2c23f804700f6) (w 0x8e01c803d000e 0x2c01180310c25 0x184c204800b0056 0xae08880c88047)) (q (w 0x40c0c4813d0019 0x8a006c00700f6 0x3341ee402380a2 0x8c309403187be) (w 0x17c28f87868047 0x2c01280070062 0xd601a80668063 0xd201cc00b0c11)))) (q (q (q (w 0x182a01ac0070016 0x4051801500b2 0x1b200ac0230072 0x20c07a81430586) (w 0x71c0108077009a 0x68c01f80ad02fe 0x13c081800d0192 0x4035802f0006)) (q (w 0x8c008807b06a6 0x6c11085bb000e 0x8c03d8011006a 0x8c00a80db000e) (w 0x4401a40038072 0x1742006c00700f6 0x2141f1825901e2 0xedc25084c30926))) (q (q (w 0x185200ac0070442 0x86003800d010a 0x1ae40e783950025 0x841a980cf0686) (w 0x88400180890332 0x1c01c8023001a 0x20c02086148027 0x92429b8077009a)) (q (w 0x9c0d8818904ae 0x185c37d80ef03fe 0x88401c80150026 0x1ec008800d08ba) (w 0x2c00180230002 0x8c00080a3000e 0x4e003805e8007 0xa4200ac00700ed))))))) (q (q (q (q (q (w 0x1c0474021800e 0x9e003809c8047 0x48201ec0070175 0x1c008403f800e) (w 0x106003807a8023 0x1aa021c00700e5 0x1c0234045800e 0x8c027802a800f)) (q (w 0x10c0228035005e 0x124c01a40238082 0x10402187c70012 0x2c02180068013) (w 0x1acc087804a800f 0x804138851f060e 0x4aa015c0d70e9a 0xc8c00d402f8942))) (q (q (w 0xd6001860c8037 0x18540ee80090b75 0x11600884d28087 0x2402280230b8d) (w 0x185402180450b8e 0x3c2e34009806a 0x3e01a801b03ba 0x11fc00780070b75)) (q (w 0x77430940078012 0x4a004c0350036 0x1a007c17f002a 0x7c145401380a2) (w 0xfc41f982750226 0x9c089800e802b 0x22840d38016801f 0x191409c8015001e)))) (q (q (q (w 0x74012801b0026 0x1041ee829f04d2 0xfc01a84a10016 0x32a007c00907aa) (w 0x19a42d68483113a 0x1ccc28f851906ba 0xb431081fb0062 0xf445081c90292)) (q (w 0x119c210882902f2 0x102c14f800f08fe 0xf5401283dd007e 0x10400d80070012) (w 0x1e01a84a10016 0x84309400990ce 0x28c003400f8b76 0x40048612800f))) (q (q (w 0xcc01c4007800e 0xd40078009800e 0x2c003802e801f 0x6c409f40138012) (w 0x88401485390056 0x182c0068611059e 0x119c00980010022 0x10401c800f00c6)) (q (w 0x2401d800707ae 0x2601b8620800f 0x1600380050c25 0x2400280a10c25) (w 0x185a002c00b000e 0x14008803510aa 0x53c20e4009800e 0x400388d28017))))) (q (w 0x16ea003c009000a 0xc30680070742 0x2c3084003800a 0x1400080090006) (w 0x1630984050007 0x1400080030031 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3969 u36 36) u79 79) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have good : Claims4 f s2715249 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u56 (R u52 Z2654 52) 56),Z4043⟩,⟨Z455,(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64),Z455⟩,⟨Z617,Z2170,Z3495,Z617⟩,⟨(R u21 Z1077 21),Z2375,Z3832,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1500,(R (R Z2803 u117 117) u120 120),Z4121⟩,⟨Z478,(R u101 Z1938 101),Z3211,Z478⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z2253,Z3575,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R Z1154 u31 31),(R u15 Z2401 15),Z3879,(R Z1154 u31 31)⟩⟩,⟨⟨(R u65 Z127 65),Z1545,(R u57 Z2925 57),Z4152⟩,⟨Z504,(R u101 Z2000 101),Z3302,Z504⟩,⟨Z927,(R u101 Z2322 101),Z3651,Z927⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2471,Z3931,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z287,Z1755,(R (R (R Z3102 u116 116) u122 122) u123 123),Z287⟩,⟨(R u27 Z532 27),(R u121 Z2106 121),Z3337,(R u27 Z532 27)⟩,⟨(R (R Z988 u81 81) u91 91),Z2352,Z3724,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2592 u122 122),Z3960,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1440,(R u56 (R u52 Z2665 52) 56),(R (R Z4103 u36 36) u100 100)⟩,⟨Z463,(R u101 Z1895 101),Z3186,Z463⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z2195 u44 44) u59 59),Z3519,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),Z2385,Z3859,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u32 Z1511 32),(R u56 Z2815 56),Z4125⟩,⟨Z488,(R u37 Z1959 37),(R (R (R Z3236 u31 31) u59 59) u64 64),Z488⟩,⟨Z821,Z2261,Z3591,Z821⟩,⟨(R u85 Z1166 85),Z2413,Z3883,(R u85 Z1166 85)⟩⟩,⟨⟨Z139,(R Z1550 u96 96),(R u121 Z2940 121),Z4167⟩,⟨(R u15 Z513 15),Z2026,Z3317,(R u15 Z513 15)⟩,⟨Z936,Z2332,Z3668,Z936⟩,⟨Z1235,Z2480,Z3938,Z1235⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R Z1760 u97 97) u100 100),(R u57 Z3111 57),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z2138 u44 44) u58 58),Z3351,(R (R Z564 u79 79) u91 91)⟩,⟨(R Z1010 u28 28),Z2358,Z3756,(R Z1010 u28 28)⟩,⟨Z1317,(R u52 Z2604 52),Z4024,Z1317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1447,(R u56 Z2768 56),(R (R Z4107 u36 36) u100 100)⟩,⟨Z470,(R u37 Z1910 37),Z3198,Z470⟩,⟨Z712,Z2211,Z3540,Z712⟩,⟨(R u85 Z1109 85),(R u15 Z2389 15),Z3864,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1515 32),(R (R Z2855 u117 117) u120 120),Z4133⟩,⟨Z495,(R u37 Z1972 37),(R Z3258 u123 123),Z495⟩,⟨Z898,(R Z2271 u100 100),Z3616,Z898⟩,⟨Z1182,Z2425,(R (R Z3906 u36 36) u100 100),Z1182⟩⟩,⟨⟨Z158,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u121 Z2944 121),Z158⟩,⟨(R u15 Z519 15),(R u57 Z2070 57),Z3323,(R u15 Z519 15)⟩,⟨(R u27 Z953 27),Z2340,Z3710,(R u27 Z953 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2487,(R (R Z3949 u36 36) u100 100),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z404,Z1785,(R u121 Z3132 121),Z404⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2148,Z3432,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R Z1039 u116 116),Z2366,Z3761,(R Z1039 u116 116)⟩,⟨(R Z1336 u122 122),(R (R Z2641 u116 116) u123 123),Z4031,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1482 85),Z2797,Z4114⟩,⟨Z474,(R u101 Z1932 101),(R Z3206 u122 122),Z474⟩,⟨(R u15 Z735 15),(R Z2221 u123 123),Z3569,(R u15 Z735 15)⟩,⟨Z1129,Z2394,Z3874,Z1129⟩⟩,⟨⟨(R u65 Z116 65),Z1533,(R u56 Z2869 56),Z4140⟩,⟨Z499,(R u101 Z1987 101),(R Z3263 u123 123),Z499⟩,⟨Z922,(R u101 Z2304 101),Z3620,Z922⟩,⟨(R u32 Z1193 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3923,(R u32 Z1193 32)⟩⟩,⟨⟨Z179,Z1712,Z3097,Z179⟩,⟨(R u27 (R u15 Z524 15) 27),(R u121 Z2093 121),Z3328,(R u27 (R u15 Z524 15) 27)⟩,⟨Z969,Z2344,Z3716,Z969⟩,⟨(R (R Z1282 u81 81) u91 91),Z2586,Z3953,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z434 65),Z1811,(R u121 Z3144 121),(R u65 Z434 65)⟩,⟨Z613,(R Z2166 u122 122),Z3439,Z613⟩,⟨(R u85 Z1060 85),Z2371,Z3774,(R u85 Z1060 85)⟩,⟨(R Z1340 u122 122),(R Z2646 u123 123),Z4039,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1434,(R u52 Z2656 52),Z4047⟩,⟨Z459,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3180 u58 58) u64 64),Z459⟩,⟨(R u15 Z621 15),(R (R Z2191 u44 44) u59 59),Z3500,(R u15 Z621 15)⟩,⟨(R u21 Z1078 21),Z2379,Z3841,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1501 32),Z2806,Z4122⟩,⟨Z479,(R u101 Z1939 101),(R (R Z3232 u59 59) u64 64),Z479⟩,⟨Z814,Z2255,Z3578,Z814⟩,⟨(R u85 Z1156 85),(R u15 Z2402 15),Z3880,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1546,(R u57 Z2928 57),Z4153⟩,⟨Z505,Z2011,(R (R Z3314 u96 96) u120 120),Z505⟩,⟨Z929,Z2325,Z3661,Z929⟩,⟨Z1220,Z2473,Z3932,Z1220⟩⟩,⟨⟨(R Z298 u69 69),Z1756,(R (R Z3104 u116 116) u122 122),(R Z298 u69 69)⟩,⟨Z542,(R Z2112 u97 97),Z3339,Z542⟩,⟨Z989,Z2354,Z3742,Z989⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),Z4017,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1441 u91 91) u96 96),Z2753,(R (R Z4104 u36 36) u100 100)⟩,⟨Z465,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3187,Z465⟩,⟨Z671,Z2198,Z3521,Z671⟩,⟨(R u85 Z1106 85),(R u15 Z2386 15),Z3860,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1512 32),Z2849,Z4130⟩,⟨Z489,(R u37 Z1960 37),Z3239,Z489⟩,⟨Z883,Z2262,Z3613,Z883⟩,⟨(R u85 Z1167 85),Z2414,Z3885,(R u85 Z1167 85)⟩⟩,⟨⟨Z141,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 Z2941 121),Z141⟩,⟨(R u27 Z515 27),(R u56 Z2031 56),Z3318,(R u27 Z515 27)⟩,⟨(R u27 Z941 27),Z2333,Z3670,(R u27 Z941 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2482,Z3939,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z372,(R (R Z1761 u97 97) u100 100),(R u57 Z3112 57),Z372⟩,⟨Z565,(R (R Z2140 u44 44) u58 58),Z3378,Z565⟩,⟨Z1017,Z2361,Z3758,Z1017⟩,⟨Z1322,Z2613,Z4025,Z1322⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1470 u31 31),Z2770,(R (R Z4111 u36 36) u100 100)⟩,⟨Z471,(R u37 Z1911 37),Z3199,Z471⟩,⟨Z719,(R Z2217 u123 123),Z3563,Z719⟩,⟨(R u85 Z1111 85),Z2390,Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1516 32),(R (R Z2856 u117 117) u120 120),Z4134⟩,⟨Z496,(R u37 Z1973 37),(R Z3259 u123 123),Z496⟩,⟨Z903,(R Z2275 u100 100),Z3617,Z903⟩,⟨(R u32 Z1187 32),(R Z2430 u79 79),Z3915,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z164 u36 36),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z164 u36 36)⟩,⟨(R u27 Z520 27),(R u57 Z2074 57),Z3325,(R u27 Z520 27)⟩,⟨(R u27 Z956 27),Z2341,Z3712,(R u27 Z956 27)⟩,⟨(R u121 Z1268 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3950,(R u121 Z1268 121)⟩⟩,⟨⟨Z405,(R (R Z1788 u33 33) u36 36),(R u121 Z3137 121),Z405⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2152,Z3433,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R Z1040 u116 116),Z2367,Z3762,(R Z1040 u116 116)⟩,⟨(R Z1337 u122 122),(R (R Z2642 u116 116) u123 123),Z4032,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1484 85),Z2798,Z4115⟩,⟨Z475,(R u101 Z1934 101),(R Z3207 u122 122),Z475⟩,⟨(R u15 Z737 15),(R Z2222 u123 123),Z3570,(R u15 Z737 15)⟩,⟨(R u21 Z1130 21),(R u15 Z2395 15),Z3875,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1536,(R u56 (R u52 Z2878 52) 56),Z4141⟩,⟨Z501,(R u101 Z1995 101),Z3291,Z501⟩,⟨Z923,(R u101 Z2307 101),Z3632,Z923⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2459 u16 16) u64 64),(R (R Z3928 u36 36) u100 100),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z181,Z1729,(R (R (R Z3099 u116 116) u122 122) u123 123),Z181⟩,⟨(R u27 Z528 27),(R u121 Z2096 121),Z3331,(R u27 Z528 27)⟩,⟨Z972,Z2345,Z3718,Z972⟩,⟨Z1288,(R (R Z2588 u116 116) u122 122),Z3954,Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1813 u97 97) u100 100),(R u121 Z3150 121),(R u65 Z440 65)⟩,⟨Z614,(R Z2167 u122 122),Z3449,Z614⟩,⟨(R u85 Z1062 85),Z2372,Z3823,(R u85 Z1062 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u56 (R u52 Z2648 52) 56),Z4040,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1435,(R u56 (R u52 Z2658 52) 56),Z4048⟩,⟨Z460,(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64),Z460⟩,⟨(R Z643 u5 5),(R (R Z2193 u44 44) u59 59),Z3505,(R Z643 u5 5)⟩,⟨(R u21 Z1080 21),Z2382,Z3854,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1503 32),(R u56 Z2811 56),Z4123⟩,⟨Z481,(R u101 Z1941 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z481⟩,⟨Z816,Z2256,Z3579,Z816⟩,⟨(R u85 Z1158 85),Z2409,Z3881,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1547 u96 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4165⟩,⟨Z506,(R u56 Z2019 56),(R (R Z3315 u96 96) u120 120),Z506⟩,⟨(R Z930 u81 81),Z2329,Z3665,(R Z930 u81 81)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2475,Z3933,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z1757,Z3105,(R u15 Z320 15)⟩,⟨Z547,Z2117,Z3340,Z547⟩,⟨Z990,Z2355,Z3746,Z990⟩,⟨(R (R Z1314 u28 28) u58 58),Z2594,(R (R Z4022 u36 36) u100 100),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1442 u91 91) u96 96),(R u56 Z2764 56),(R (R Z4105 u36 36) u100 100)⟩,⟨Z466,(R u37 Z1907 37),Z3188,Z466⟩,⟨Z678,Z2201,Z3524,Z678⟩,⟨(R u85 Z1107 85),Z2387,Z3861,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1513 32),Z2850,Z4131⟩,⟨Z491,(R u37 Z1961 37),Z3245,Z491⟩,⟨Z894,Z2265,Z3614,Z894⟩,⟨(R u85 Z1168 85),Z2416,Z3886,(R u85 Z1168 85)⟩⟩,⟨⟨Z149,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R u121 Z2942 121),Z149⟩,⟨(R u15 Z517 15),(R (R Z2058 u100 100) u120 120),Z3321,(R u15 Z517 15)⟩,⟨(R u27 Z944 27),Z2335,Z3707,(R u27 Z944 27)⟩,⟨(R u57 Z1242 57),Z2483,Z3943,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,Z1765,(R u57 Z3117 57),Z401⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3412,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z1037 u116 116),Z2362,Z3759,(R Z1037 u116 116)⟩,⟨Z1325,Z2636,Z4026,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1475 85),Z2771,(R (R Z4112 u36 36) u100 100)⟩,⟨Z472,(R u37 Z1912 37),Z3200,Z472⟩,⟨Z722,(R Z2219 u123 123),Z3564,Z722⟩,⟨(R u85 Z1112 85),(R u15 Z2391 15),Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1519,(R u56 Z2863 56),Z4138⟩,⟨Z497,(R u101 Z1985 101),(R Z3260 u123 123),Z497⟩,⟨(R Z906 u17 17),(R u37 Z2278 37),Z3618,(R Z906 u17 17)⟩,⟨(R u32 Z1190 32),(R Z2432 u79 79),Z3918,(R u32 Z1190 32)⟩⟩,⟨⟨Z172,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),Z3052,Z172⟩,⟨Z521,(R u57 Z2076 57),Z3326,Z521⟩,⟨(R Z959 u17 17),Z2342,Z3713,(R Z959 u17 17)⟩,⟨(R u121 Z1271 121),(R u121 Z2516 121),Z3951,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1808,(R u121 Z3138 121),(R u1 Z408 1)⟩,⟨Z604,Z2158,Z3434,Z604⟩,⟨(R Z1041 u116 116),Z2368,Z3763,(R Z1041 u116 116)⟩,⟨(R Z1338 u122 122),(R (R Z2644 u116 116) u123 123),Z4033,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1488 85),Z2799,Z4116⟩,⟨Z476,(R u101 Z1936 101),(R Z3209 u122 122),Z476⟩,⟨(R u15 Z742 15),Z2250,Z3572,(R u15 Z742 15)⟩,⟨(R u21 Z1133 21),(R u15 Z2398 15),Z3876,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1543,(R (R u56 Z2883 56) u64 64),Z4146⟩,⟨Z502,(R u101 Z1996 101),Z3293,Z502⟩,⟨Z924,(R u101 Z2310 101),Z3635,Z924⟩,⟨(R u32 Z1199 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3929,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z191 u100 100),Z1732,(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z191 u100 100)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u121 Z2100 121),Z3333,(R u27 (R u15 Z529 15) 27)⟩,⟨Z981,Z2346,Z3719,Z981⟩,⟨Z1294,(R (R Z2589 u116 116) u122 122),Z3958,Z1294⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1814 u97 97) u100 100),(R Z3155 u117 117),(R u65 Z446 65)⟩,⟨Z615,(R Z2168 u122 122),Z3456,Z615⟩,⟨(R u85 Z1066 85),Z2373,Z3829,(R u85 Z1066 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R u52 Z2651 52),Z4041,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1436,(R u56 (R u52 Z2660 52) 56),Z4049⟩,⟨Z462,(R u101 Z1891 101),(R (R Z3184 u58 58) u64 64),Z462⟩,⟨Z650,(R (R Z2194 u44 44) u59 59),Z3510,Z650⟩,⟨(R u85 Z1103 85),Z2383,Z3858,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1504 32),(R u56 Z2814 56),Z4124⟩,⟨Z484,Z1958,(R (R (R Z3234 u31 31) u59 59) u64 64),Z484⟩,⟨Z818,Z2259,Z3589,Z818⟩,⟨(R u85 Z1159 85),Z2411,Z3882,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1548 u96 96),(R u121 Z2939 121),Z4166⟩,⟨Z512,(R u56 Z2025 56),(R (R Z3316 u96 96) u120 120),Z512⟩,⟨(R Z932 u81 81),Z2330,Z3666,(R Z932 u81 81)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2477,Z3937,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z333,Z1758,(R u57 Z3106 57),Z333⟩,⟨(R (R Z559 u79 79) u91 91),Z2124,Z3341,(R (R Z559 u79 79) u91 91)⟩,⟨(R u52 Z999 52),Z2356,Z3747,(R u52 Z999 52)⟩,⟨Z1316,(R u52 Z2601 52),Z4023,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1443 u91 91) u96 96),(R u56 Z2767 56),(R (R Z4106 u36 36) u100 100)⟩,⟨Z469,(R u37 Z1908 37),Z3192,Z469⟩,⟨(R Z697 u16 16),Z2205,Z3525,(R Z697 u16 16)⟩,⟨(R u85 Z1108 85),Z2388,Z3863,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1514 32),Z2851,Z4132⟩,⟨Z492,(R u37 Z1969 37),Z3252,Z492⟩,⟨Z897,Z2268,Z3615,Z897⟩,⟨(R u85 Z1170 85),Z2420,Z3900,(R u85 Z1170 85)⟩⟩,⟨⟨Z155,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z2943 121),Z155⟩,⟨(R u27 (R u15 Z518 15) 27),(R u57 Z2067 57),Z3322,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u27 Z945 27),Z2339,Z3708,(R u27 Z945 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2484,Z3944,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z402,Z1782,(R u57 Z3118 57),Z402⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3417,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1038 u116 116),Z2365,Z3760,(R Z1038 u116 116)⟩,⟨Z1328,Z2639,Z4027,Z1328⟩⟩⟩,⟨⟨⟨Z61,(R u85 Z1481 85),Z2796,(R (R Z4113 u36 36) u100 100)⟩,⟨Z473,(R u37 Z1913 37),(R Z3205 u122 122),Z473⟩,⟨Z723,(R Z2220 u123 123),Z3566,Z723⟩,⟨Z1128,(R u15 Z2392 15),Z3873,Z1128⟩⟩,⟨⟨Z113,Z1532,(R u56 (R u52 Z2866 52) 56),Z4139⟩,⟨Z498,(R u101 Z1986 101),(R Z3262 u123 123),Z498⟩,⟨Z920,(R u37 Z2287 37),Z3619,Z920⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2435,Z3922,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z175,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z175⟩,⟨(R u27 Z522 27),(R u57 Z2080 57),Z3327,(R u27 Z522 27)⟩,⟨Z968,Z2343,Z3715,Z968⟩,⟨(R u121 Z1280 121),Z2541,Z3952,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z421 1),Z1810,(R u121 Z3143 121),(R u1 Z421 1)⟩,⟨Z606,(R Z2164 u122 122),Z3437,Z606⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2369,Z3764,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),(R (R Z2645 u116 116) u123 123),(R (R Z4038 u36 36) u100 100),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1490 85),(R (R Z2802 u117 117) u120 120),Z4117⟩,⟨Z477,(R u101 Z1937 101),(R Z3210 u122 122),Z477⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2252,Z3574,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u21 Z1142 21),Z2399,Z3878,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1544,(R u57 Z2924 57),Z4147⟩,⟨Z503,(R u101 Z1998 101),Z3296,Z503⟩,⟨Z925,(R u101 Z2316 101),Z3645,Z925⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3930,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z1735 u33 33) u36 36),(R (R Z3101 u122 122) u123 123),(R Z271 u5 5)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u121 Z2102 121),Z3334,(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z983 u81 81) u91 91),Z2348,Z3722,(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2591 u116 116) u122 122),Z3959,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1873 37),Z3158,(R u65 Z449 65)⟩,⟨Z616,(R Z2169 u122 122),Z3460,Z616⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2374,Z3830,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u56 (R u52 Z2652 52) 56),Z4042,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
