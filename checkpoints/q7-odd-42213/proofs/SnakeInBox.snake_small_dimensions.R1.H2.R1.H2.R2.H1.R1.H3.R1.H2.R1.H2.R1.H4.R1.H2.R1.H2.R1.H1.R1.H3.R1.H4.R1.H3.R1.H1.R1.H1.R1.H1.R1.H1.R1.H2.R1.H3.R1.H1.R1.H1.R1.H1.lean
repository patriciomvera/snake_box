import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2752872 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 34638307680295) (lf 14967087323) (lf 1720444884026638398)) (node (node (lf 14429905047) (lf 17047249022) (lf 14429905047) (lf 14429905047)) (lf 140200551866551) (lf 1144036915530088654) (lf 3522857)) (node (lf 125906229436549) (lf 1477224663142154248) (lf 8855486620552901755048) (lf 3228003))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (lf 3288719401) (lf 132505178546321) (lf 1666398938913718322)) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 119859250946194) (lf 16644735060) (lf 119859250946194) (lf 119859250946194)) (lf 46734412161093) (lf 15504023779) (lf 3473719)) (node (lf 127005338427527) (lf 1794255) (lf 68727060930637) (lf 3375473))) (node (node (node (lf 4765048839) (lf 1925150) (lf 4765048839) (lf 4765048839)) (lf 132503030800529) (lf 1744981) (lf 8389615675)) (node (node (lf 46731190509573) (lf 117659958689846) (lf 46731190509573) (lf 46731190509573)) (lf 4094074925) (lf 139103322218653) (lf 3326211)) (node (node (lf 6509813777) (lf 16644833376) (lf 6509813777) (lf 6509813777)) (lf 125908377182341) (lf 1062975421309026468) (lf 3490121)) (node (lf 128104447385737) (lf 15906611405) (lf 139104127393965) (lf 3375485))) (node (node (node (lf 9731907719) (lf 15301640227) (lf 9731907719) (lf 9731907719)) (lf 33538661834789) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 99516339626117) (lf 15033172035) (lf 99516339626117) (lf 99516339626117)) (lf 1135011022429847708) (lf 69825364451415) (lf 3244321)) (node (node (lf 55528357437477) (lf 16107044971) (lf 55528357437477) (lf 55528357437477)) (lf 127007083520135) (lf 132506789404873) (lf 3408215)) (node (lf 1417261) (lf 16040730831) (lf 140203773452495) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 62128917192721) (lf 9445818464107210014928)) (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396149973036711974) (lf 16846151899) (lf 141304358756543)) (node (node (lf 10134659209) (lf 125357748158536) (lf 10134659209) (lf 10134659209)) (lf 516157) (lf 1585320401457348688) (lf 3309867)) (node (lf 1368103) (lf 128106595147913) (lf 893035) (lf 3391845))) (node (node (node (lf 10000375941) (lf 11274616862) (lf 10000375941) (lf 10000375941)) (lf 62125695672361) (lf 5839167571) (lf 1859795)) (node (node (lf 10403094675) (lf 125356405981236) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 105181121531399715726917660) (lf 141303956250849)) (node (node (lf 6241624093) (lf 125358687682646) (lf 6241624093) (lf 6241624093)) (lf 46734143692805) (lf 59930162520101) (lf 3350935)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 110016382146554406048989228) (lf 3482023))) (node (node (node (lf 13355786375) (lf 17046683678) (lf 13355786375) (lf 13355786375)) (lf 3691421747) (lf 1531274456545771540) (lf 17114833147)) (node (node (lf 10537312403) (lf 12214689846) (lf 10537312403) (lf 10537312403)) (lf 8389107741) (lf 139103053652125) (lf 3482023)) (node (node (lf 794653) (lf 15301697636) (lf 794653) (lf 794653)) (lf 8412670170696942895236) (lf 128108608413863) (lf 3244363)) (node (lf 1044931881915941000) (lf 1695823) (lf 1957999) (lf 3473789))) (node (node (node (lf 13490004103) (lf 1335403) (lf 13490004103) (lf 13490004103)) (lf 1387141674136125460) (lf 1540278906820018198) (lf 141304224653533)) (node (node (lf 1237015) (lf 1884227) (lf 1237015) (lf 1237015)) (lf 8523341883) (lf 52232641437727) (lf 3227941)) (node (node (lf 55528894341157) (lf 16912449643) (lf 55528894341157) (lf 55528894341157)) (lf 127008023044231) (lf 128108608430249) (lf 3539287)) (node (lf 7315234853) (lf 13893165199) (lf 8855513644349823500462) (lf 9664225296)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 11879702671) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 1140973577) (lf 15771959336) (lf 1140973577) (lf 1140973577)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (node (lf 10067542152) (lf 138551887888456) (lf 10067542152) (lf 10067542152)) (lf 581699) (lf 1153045214564942032) (lf 3391797)) (node (lf 10846928735012479320070) (lf 1044945627757707400) (lf 1941739) (lf 3539301))) (node (node (node (lf 13221666949) (lf 1597470) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 5839151123) (lf 17181909224)) (node (node (lf 12013723795) (lf 131953475846196) (lf 12013723795) (lf 12013723795)) (lf 16845889723) (lf 139103053766869) (lf 1157564758855909600)) (node (node (lf 990895282651873428) (lf 16644751446) (lf 990895282651873428) (lf 990895282651873428)) (lf 125907840344261) (lf 1603340847750594596) (lf 3473729)) (node (lf 1333091880732508196) (lf 7315497029) (lf 132507057823949) (lf 3391859))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (lf 3691405331) (lf 121510330785989) (lf 17114816699)) (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021045) (lf 1826911) (lf 3326217)) (node (node (lf 319523) (lf 138553766936676) (lf 319523) (lf 319523)) (lf 47833655336967) (lf 1044962122311188646) (lf 3359055)) (node (lf 1433773) (lf 6375989319) (lf 69826438094895) (lf 3383707))) (node (node (node (lf 11342520453) (lf 2031651) (lf 11342520453) (lf 11342520453)) (lf 103915996995749) (lf 122060220809414) (lf 1153060609606910140)) (node (node (lf 47830836371463) (lf 1925315) (lf 47830836371463) (lf 47830836371463)) (lf 4228243487) (lf 140202833862875) (lf 3227943)) (node (node (lf 88255274414894044026257412) (lf 16644964464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1646665) (lf 136904835899593) (lf 3211615)) (node (lf 11879686285) (lf 8781650092566125265038) (lf 62129856946225) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 10469859356) (lf 1409359877) (lf 1409359877)) (lf 16040452263) (lf 132506252353741) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 139649252048936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465887019158) (lf 51133398294557) (lf 141304359002353)) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1630403) (lf 140752589668560) (lf 3522869)) (node (lf 100616656707719) (lf 1695949) (lf 1941613) (lf 3211631))) (node (node (node (lf 1543577607) (lf 15033171998) (lf 1543577607) (lf 1543577607)) (lf 132503030849681) (lf 14698602707) (lf 17181909224)) (node (node (lf 7748434236364146507923) (lf 12214362166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 139103322218709) (lf 3195139)) (node (node (lf 2080612369) (lf 15436873824) (lf 2080612369) (lf 2080612369)) (lf 125907571875973) (lf 128108474179749) (lf 3375433)) (node (lf 1333091880732491784) (lf 15906513101) (lf 132507057627309) (lf 3449251))) (node (node (node (lf 40134925950983) (lf 14228414548) (lf 40134925950983) (lf 40134925950983)) (lf 12550856883) (lf 120960574963860) (lf 68727732019261)) (node (node (lf 14295474325) (lf 14227767363) (lf 14295474325) (lf 14295474325)) (lf 139100905971869) (lf 69825498701911) (lf 3211543)) (node (node (lf 1466531) (lf 16108011632) (lf 1466531) (lf 1466531)) (lf 127007486189767) (lf 136904835916005) (lf 3473749)) (node (lf 1433763) (lf 7449731087) (lf 132507192058063) (lf 3506559))) (node (node (node (lf 13490266249) (lf 17046986878) (lf 13490266249) (lf 13490266249)) (lf 99517749035156) (lf 1794139) (lf 2089087)) (node (node (lf 12282159251) (lf 2031811) (lf 12282159251) (lf 12282159251)) (lf 69823216705591) (lf 140202699612375) (lf 3408169)) (node (node (lf 99517145063557) (lf 17047683198) (lf 99517145063557) (lf 99517145063557)) (lf 1477224663142154308) (lf 136905372803241) (lf 3440993)) (node (lf 15906218149) (lf 62128917192783) (lf 1657386792661942320) (lf 16644177936))))) (node (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 4228259887) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 112710479093893) (lf 109962437656616) (lf 112710479093893) (lf 112710479093893)) (lf 34638307680279) (lf 16846135515) (lf 14093884496544365527102)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833775) (lf 1843297) (lf 3162411)) (node (lf 6641602578041397330052) (lf 1477224663142137864) (lf 9150634525732254580904) (lf 3309923))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 62125695688745) (lf 132506252353681) (lf 2056419)) (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 55530505183301) (lf 8634112179769926238370) (lf 3506487)) (node (lf 127005875298439) (lf 1794243) (lf 68727060930605) (lf 3408241))) (node (node (node (lf 9597689991) (lf 16107044894) (lf 9597689991) (lf 9597689991)) (lf 797232803100295312) (lf 51132995624981) (lf 8523833435)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 4094074909) (lf 139103053717709) (lf 3350935)) (node (node (lf 794655) (lf 138553498501216) (lf 794655) (lf 794655)) (lf 8412670172896167502018) (lf 1062977070777794724) (lf 3539273)) (node (lf 792726454291169416) (lf 14832738445) (lf 8855504637150434525356) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 15302156388) (lf 92918464454791) (lf 92918464454791)) (lf 33538661834773) (lf 52232641372183) (lf 1711436585126035516)) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (lf 1564735) (lf 52232909938719) (lf 3293473)) (node (node (lf 29139809902597) (lf 16108052592) (lf 29139809902597) (lf 29139809902597)) (lf 127008023109831) (lf 132506789404841) (lf 3424599)) (node (lf 3288703013) (lf 14027448463) (lf 140203773452463) (lf 92368640737296)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 91277957943850287122137102) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 9961593097067841052678) (lf 125355600674856) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 1396149973036711958) (lf 14967070875) (lf 140204578824383)) (node (node (lf 10067542152) (lf 15436677192) (lf 10067542152) (lf 10067542152)) (lf 175926021685296) (lf 141302345490653) (lf 3326251)) (node (lf 30239724216359) (lf 128106595131529) (lf 909419) (lf 3424613))) (node (node (node (lf 11074117765) (lf 12080021534) (lf 11074117765) (lf 11074117765)) (lf 7583703085) (lf 6107603027) (lf 1859763)) (node (node (lf 12013707411) (lf 15436513332) (lf 12013707411) (lf 12013707411)) (lf 12685107355) (lf 123709890978005) (lf 1157564759124410608)) (node (node (lf 121506572181645) (lf 15436791894) (lf 121506572181645) (lf 121506572181645)) (lf 55531042086981) (lf 55531981545509) (lf 3375425)) (node (lf 1384489) (lf 6241787981) (lf 110016824881924623630434348) (lf 3506545))) (node (node (node (lf 10134610055) (lf 11274616867) (lf 10134610055) (lf 10134610055)) (lf 3959857203) (lf 1531270608053633044) (lf 16980599003)) (node (node (lf 12147925139) (lf 15772074038) (lf 12147925139) (lf 12147925139)) (lf 68723570810925) (lf 9298167940976811344076) (lf 3514795)) (node (node (lf 794641) (lf 15772450916) (lf 794641) (lf 794641)) (lf 8412670172895966150788) (lf 131407143297191) (lf 3260747)) (node (lf 385069) (lf 5436465223) (lf 69826572574799) (lf 3506557))) (node (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 141304224653501)) (node (node (lf 47830836371475) (lf 1884355) (lf 47830836371475) (lf 47830836371475)) (lf 4228309039) (lf 69825364418591) (lf 3309861)) (node (node (lf 55528894275589) (lf 16913358972) (lf 55528894275589) (lf 55528894275589)) (lf 7896134315035445444742) (lf 136905372803301) (lf 3440987)) (node (lf 7315365933) (lf 16040845519) (lf 9372026984762365821102) (lf 13087408144)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 3288473609) (lf 131952670539816) (lf 3288473609) (lf 3288473609)) (lf 105015642841255) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 1228936) (lf 139651399532616) (lf 1228936) (lf 1228936)) (lf 680003) (lf 123709958095056) (lf 3424565)) (node (lf 100617059377319) (lf 1044949476249747592) (lf 1958123) (lf 3178861))) (node (node (node (lf 13221798021) (lf 13422362654) (lf 13221798021) (lf 13221798021)) (lf 7583703057) (lf 14430150867) (lf 17181909224)) (node (node (lf 14161207443) (lf 16644472884) (lf 14161207443) (lf 14161207443)) (lf 12550824091) (lf 121510733455517) (lf 1157563659344281824)) (node (node (lf 990895282651873420) (lf 138552827412566) (lf 990895282651873420) (lf 990895282651873420)) (lf 112713432342661) (lf 1603336999258325028) (lf 3522881)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 132507057823917) (lf 3506547))) (node (node (node (lf 13356032135) (lf 1335363) (lf 13356032135) (lf 13356032135)) (lf 12282405043) (lf 117112149942421) (lf 16846119099)) (node (node (lf 117110136283283) (lf 139650191573046) (lf 117110136283283) (lf 117110136283283)) (lf 139100906021021) (lf 53332690034775) (lf 3244303)) (node (node (lf 811043) (lf 139653278580836) (lf 811043) (lf 811043)) (lf 47834057990151) (lf 1071984270166769830) (lf 3375445)) (node (lf 1417379) (lf 7449731143) (lf 13503521126143666798638) (lf 3408255))) (node (node (node (lf 13490004101) (lf 2031779) (lf 13490004101) (lf 13490004101)) (lf 103915996881045) (lf 122060220809366) (lf 1153060609606779068)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 8523341871) (lf 123710025162959) (lf 3309863)) (node (node (lf 99517413531813) (lf 138554572243056) (lf 99517413531813) (lf 99517413531813)) (lf 40136939708425) (lf 136904835899561) (lf 3318163)) (node (lf 15906250925) (lf 1712209) (lf 1657386792662171728) (lf 15436218384)))) (node (node (node (node (lf 2483101701) (lf 15771861020) (lf 2483101701) (lf 2483101701)) (lf 16040583343) (lf 123709085556881) (lf 811091)) (node (node (lf 936845489248256140) (lf 100067638165556) (lf 936845489248256140) (lf 936845489248256140)) (lf 100617260679318) (lf 53332555767885) (lf 141304359002337)) (node (node (lf 120407060603027) (lf 15436775508) (lf 120407060603027) (lf 120407060603027)) (lf 1728707) (lf 140752589652176) (lf 3359031)) (node (lf 127005875314855) (lf 1679555) (lf 68727060930661) (lf 3244399))) (node (node (node (lf 4764803079) (lf 15301640222) (lf 4764803079) (lf 4764803079)) (lf 97318390276241) (lf 14430134419) (lf 2056315)) (node (node (lf 1220629) (lf 13087719478) (lf 1220629) (lf 1220629)) (lf 4094124085) (lf 123709890928797) (lf 3227907)) (node (node (lf 253981) (lf 15033262176) (lf 253981) (lf 253981)) (lf 125908377247941) (lf 1062977070778040516) (lf 3408201)) (node (lf 97318121824421) (lf 14832738501) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 40134925950981) (lf 14362632278) (lf 40134925950981) (lf 40134925950981)) (lf 12282388627) (lf 117112082825364) (lf 1711436586065690716)) (node (node (lf 12147925125) (lf 14228676692) (lf 12147925125) (lf 12147925125)) (lf 139100905906333) (lf 53332690001951) (lf 3293467)) (node (node (lf 1859747) (lf 2031846) (lf 1859747) (lf 1859747)) (lf 113812943986823) (lf 128108608659657) (lf 3490133)) (node (lf 1532079) (lf 100949364644900102929432590) (lf 132507192058031) (lf 3539327))) (node (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 846776247694688404) (lf 6376104027) (lf 1720444884832075870)) (node (node (lf 14429642899) (lf 16912449603) (lf 14429642899) (lf 14429642899)) (lf 69823216705567) (lf 140202699579599) (lf 3424553)) (node (node (lf 125906229469349) (lf 139654889193596) (lf 125906229469349) (lf 125906229469349)) (lf 12101424440460528091144) (lf 132506789159081) (lf 3490145)) (node (lf 15906349229) (lf 53331750395977) (lf 1657386792527724592) (lf 138548129792016))))) (node (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 7449485359) (lf 53331750363153) (lf 141303419347153)) (node (node (lf 112711552966797) (lf 116559507521576) (lf 112711552966797) (lf 112711552966797)) (lf 30239992635415) (lf 14832853147) (lf 141304358887647)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 105015844192430) (lf 6510338141) (lf 3195179)) (node (lf 8412490009117514285188) (lf 114912455614661) (lf 9150666052579047833768) (lf 3342691))) (node (node (node (lf 11074084997) (lf 286750) (lf 11074084997) (lf 11074084997)) (lf 7583703087) (lf 8855378520966094717072) (lf 2056403)) (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 8254890043) (lf 51132995575837) (lf 141304224751841)) (node (node (lf 33537051025429) (lf 139652204838996) (lf 33537051025429) (lf 33537051025429)) (lf 42336097181701) (lf 1876069) (lf 3522871)) (node (lf 6715398561535624495238) (lf 1925339) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 10134560903) (lf 2031646) (lf 10134560903) (lf 10134560903)) (lf 1080961229026328744) (lf 51132995510293) (lf 8523833403)) (node (node (lf 46732801122309) (lf 125356540198966) (lf 46732801122309) (lf 46732801122309)) (lf 8389107765) (lf 121510330736797) (lf 3416479)) (node (node (lf 237585) (lf 139653010145376) (lf 237585) (lf 237585)) (lf 7822338331541218279556) (lf 131407277777095) (lf 3162443)) (node (lf 1044928033423917192) (lf 15906480269) (lf 9298240007368015970476) (lf 3416479))) (node (node (node (lf 110510650499207) (lf 1884195) (lf 110510650499207) (lf 110510650499207)) (lf 33538661720085) (lf 1540282755446358086) (lf 139105067180221)) (node (node (lf 117110136348821) (lf 15301640259) (lf 117110136348821) (lf 117110136348821)) (lf 4228341815) (lf 69825364451359) (lf 3326241)) (node (node (lf 55528894308389) (lf 2031723) (lf 55528894308389) (lf 55528894308389)) (lf 118211393151111) (lf 136904835915977) (lf 3473751)) (node (lf 7315267629) (lf 14966972615) (lf 131407143362735) (lf 98965710602256)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 113809185431687) (lf 15436415016) (lf 113809185431687) (lf 113809185431687)) (lf 1396146124410372118) (lf 14698569883) (lf 1153061709118554334)) (node (node (lf 10067542152) (lf 131954818023496) (lf 10067542152) (lf 10067542152)) (lf 1597507) (lf 141302345490641) (lf 3457327)) (node (lf 30239321546759) (lf 1044949476249747652) (lf 876643) (lf 3457381))) (node (node (node (lf 13221601413) (lf 12214255646) (lf 13221601413) (lf 13221601413)) (lf 3288670225) (lf 5704933395) (lf 1728691)) (node (node (lf 14161191059) (lf 12080472116) (lf 14161191059) (lf 14161191059)) (lf 16845873339) (lf 139103322218715) (lf 1157564759124410592)) (node (node (lf 846763051944411276) (lf 15772336214) (lf 846763051944411276) (lf 846763051944411276)) (lf 55531042021381) (lf 59930162274341) (lf 3408193)) (node (lf 26940786663461) (lf 7315529805) (lf 110016824868412175078228012) (lf 3539313))) (node (node (node (lf 11208351879) (lf 11275624488) (lf 11208351879) (lf 11208351879)) (lf 3557187603) (lf 12544200348022960848916) (lf 16980598971)) (node (node (lf 14295408787) (lf 131953610063926) (lf 14295408787) (lf 14295408787)) (lf 68723570810909) (lf 9298167940976811278492) (lf 3547567)) (node (node (lf 1297089471254331408) (lf 131956697071716) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 1630279) (lf 1071984270166999238) (lf 3293515)) (node (lf 483373) (lf 6376005711) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 92918464454789) (lf 16107044899) (lf 92918464454789) (lf 92918464454789)) (lf 11363464594523139899412) (lf 12617996332616565440534) (lf 141304224522429)) (node (node (lf 47832446984211) (lf 1925187) (lf 47832446984211) (lf 47832446984211)) (lf 4228309023) (lf 105785658228184424664121374) (lf 3326245)) (node (node (lf 88253503491431971867082756) (lf 17046683755) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8486430125394151096454) (lf 132506789388489) (lf 3490139)) (node (lf 11879686309) (lf 14966972559) (lf 9372022478413690945710) (lf 109960827043856)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 123709085556937) (lf 1007715)) (node (node (lf 792713258540826760) (lf 16644374568) (lf 792713258540826760) (lf 792713258540826760)) (lf 105015642742935) (lf 53332555817045) (lf 1148555359906676926)) (node (node (lf 1212552) (lf 117661971955796) (lf 1212552) (lf 1212552)) (lf 811075) (lf 140752589668572) (lf 3473717)) (node (lf 96218610196615) (lf 1044949476249731208) (lf 1925347) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 14227767326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318524493969) (lf 14698586323) (lf 2097401)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 16845856923) (lf 139103053766813) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 139652339056726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125908377215173) (lf 1603340847750348836) (lf 3547567)) (node (lf 1333088032240467976) (lf 14027432133) (lf 139104396091597) (lf 3539315))) (node (node (node (lf 7305658333200028598407) (lf 1597603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550840499) (lf 121510330671253) (lf 9372081034554964132026)) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (lf 103915996946589) (lf 69825498701915) (lf 3178773)) (node (node (lf 1351843) (lf 1884267) (lf 1351843) (lf 1351843)) (lf 12027628456416746422278) (lf 1071983720075411622) (lf 3391829)) (node (lf 1532077) (lf 5302181903) (lf 13503584176538449985582) (lf 3441023))) (node (node (node (lf 11342585993) (lf 16912449571) (lf 11342585993) (lf 11342585993)) (lf 103366241173668) (lf 118211594469526) (lf 1139548160517701820)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 8523341855) (lf 140202833862871) (lf 3326247)) (node (node (lf 95119098552453) (lf 139654083887216) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453641) (lf 128108474212521) (lf 3375457)) (node (lf 12684992677) (lf 53331750412361) (lf 1657386792662171696) (lf 15771762704)))) (node (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 16040452239) (lf 132506252353737) (lf 811059)) (node (node (lf 936845489248256136) (lf 12080144436) (lf 936845489248256136) (lf 936845489248256136)) (lf 104465886920854) (lf 68725987057749) (lf 141304358969585)) (node (node (lf 120409073885339) (lf 15772319828) (lf 120409073885339) (lf 120409073885339)) (lf 1859779) (lf 1859683) (lf 3408183)) (node (lf 127004935774343) (lf 1794253) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 2617434119) (lf 1884190) (lf 2617434119) (lf 2617434119)) (lf 132503030833321) (lf 14698569875) (lf 8523849851)) (node (node (lf 46731190509587) (lf 109963377180726) (lf 46731190509587) (lf 46731190509587)) (lf 4094124061) (lf 139103322218701) (lf 3252619)) (node (node (lf 6509813789) (lf 15772418144) (lf 6509813789) (lf 6509813789)) (lf 117111747289221) (lf 1062977070778040484) (lf 3424585)) (node (lf 128104447402149) (lf 15906480325) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 6863008549520194945170) (lf 990909030104334484) (lf 1711436586065690684)) (node (node (lf 14295408773) (lf 14362001475) (lf 14295408773) (lf 14295408773)) (lf 851282596235411612) (lf 69825498701903) (lf 3326235)) (node (node (lf 1351717) (lf 16913318012) (lf 1351717) (lf 1351717)) (lf 127008023060679) (lf 128108608659625) (lf 3539285)) (node (lf 1532067) (lf 14027448519) (lf 140203907735759) (lf 85771570872336))) (node (node (node (lf 86321394720901) (lf 100066832859176) (lf 86321394720901) (lf 86321394720901)) (lf 103366241058964) (lf 8255152219) (lf 1720444884832075838)) (node (node (lf 12282159239) (lf 16913031292) (lf 12282159239) (lf 12282159239)) (lf 69823216672815) (lf 1008928926708973774) (lf 3457321)) (node (lf 125905424130181) (lf 12101424440460528091144) (lf 136904835670185) (lf 3514795)) (node (lf 15906218125) (lf 62127843418185) (lf 132507192107241) (lf 139647641436176))))) (node (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 62127843385361) (lf 141303419314353)) (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307581975) (lf 14967070931) (lf 141304358887615)) (node (node (lf 963870385950048390) (lf 123158724870216) (lf 963870385950048390) (lf 963870385950048390)) (lf 139650796044462) (lf 6510338129) (lf 3244331)) (node (lf 8412526037914533249156) (lf 110514274869385) (lf 9150666052578913616040) (lf 3375461))) (node (node (node (lf 13221568645) (lf 1335326) (lf 13221568645) (lf 13221568645)) (lf 3288703017) (lf 1728595) (lf 2056371)) (node (node (lf 10134659219) (lf 123157382692916) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665754) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 6241361941) (lf 123159664394326) (lf 6241361941) (lf 6241361941)) (lf 55531042054213) (lf 59930162520133) (lf 3391803)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 11208302727) (lf 16912449566) (lf 11208302727) (lf 11208302727)) (lf 1466419) (lf 1531274456545771588) (lf 114248139091603012690067514)) (node (node (lf 10182836931262867980292) (lf 15436529718) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8389107757) (lf 139103053717661) (lf 3449251)) (node (node (lf 6509797393) (lf 15436906596) (lf 6509797393) (lf 6509797393)) (lf 8412634141899923931268) (lf 131407277777063) (lf 3195211)) (node (lf 1044931881915957384) (lf 8707854109071898083468) (lf 9298226494919463764140) (lf 3441021))) (node (node (node (lf 11342520455) (lf 1884323) (lf 11342520455) (lf 11342520455)) (lf 1387141674136125476) (lf 1540282755446358038) (lf 139105067049149)) (node (node (lf 7822230220957683957892) (lf 15302418532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228341791) (lf 69825364418639) (lf 3178789)) (node (node (lf 55528088969221) (lf 2031851) (lf 55528088969221) (lf 55528088969221)) (lf 127007486173319) (lf 136904835915945) (lf 3490135)) (node (lf 4094009381) (lf 16040714439) (lf 9372026984762366017742) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 12819243183) (lf 114912858284177) (lf 9445818464107209818288)) (node (node (lf 113261375774854) (lf 11275165736) (lf 113261375774854) (lf 113261375774854)) (lf 1396149973036613654) (lf 16846119067) (lf 1153061709118554302)) (node (node (lf 1228948) (lf 16644636744) (lf 1228948) (lf 1228948)) (lf 565315) (lf 141302345474257) (lf 3375413)) (node (lf 10846892702916925472774) (lf 936859236700815496) (lf 1007723) (lf 3506533))) (node (node (node (lf 11074183301) (lf 548894) (lf 11074183301) (lf 11074183301)) (lf 7583703081) (lf 6107619411) (lf 137454121795762)) (node (node (lf 10403111059) (lf 15772057652) (lf 10403111059) (lf 10403111059)) (lf 12819325083) (lf 123709890977949) (lf 1157564759124345056)) (node (node (lf 990878240020267148) (lf 131955757547606) (lf 990878240020267148) (lf 990878240020267148)) (lf 117111747322053) (lf 1603340847750594628) (lf 3440961)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 139104396091621) (lf 3359091))) (node (node (node (lf 11208417415) (lf 12080930868) (lf 11208417415) (lf 11208417415)) (lf 3959873587) (lf 1531274456545656852) (lf 17114816731)) (node (node (lf 99516339626131) (lf 16644489270) (lf 99516339626131) (lf 99516339626131)) (lf 103916399665309) (lf 9298154428528259072156) (lf 3383707)) (node (node (lf 303139) (lf 16644866148) (lf 303139) (lf 303139)) (lf 47834058006599) (lf 1071984270166999206) (lf 3342667)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 62129856700463) (lf 3359103))) (node (node (node (lf 110510650499205) (lf 16107462768) (lf 110510650499205) (lf 110510650499205)) (lf 1387141674136010772) (lf 122609976533143) (lf 1153060609606910172)) (node (node (lf 30238650327047) (lf 1597547) (lf 30238650327047) (lf 30238650327047)) (lf 8523341879) (lf 123710025195735) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 17047576702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8486466157489704943750) (lf 132506789388457) (lf 3277149)) (node (lf 12685025453) (lf 16040714383) (lf 1974385) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 15436316700) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 132505178579145) (lf 1007699)) (node (node (lf 936828446616682632) (lf 138549740404776) (lf 936828446616682632) (lf 936828446616682632)) (lf 104465887019174) (lf 68725718605909) (lf 141304359002361)) (node (node (lf 10404224882845128286226) (lf 123159530176596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1614019) (lf 1153045214564942032) (lf 3506485)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 2056427) (lf 3342701))) (node (node (node (lf 1105927) (lf 14362001438) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 14295916691) (lf 2040040)) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (lf 9224227824150620029082) (lf 123709890928845) (lf 3187075)) (node (node (lf 990895282651824268) (lf 125359358771296) (lf 990895282651824268) (lf 990895282651824268)) (lf 117111478853765) (lf 130307766132933) (lf 3342663)) (node (lf 1333091880732508168) (lf 14832771277) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 1122313) (lf 13423108168) (lf 1122313) (lf 1122313)) (lf 12148170899) (lf 120960574963908) (lf 2072701)) (node (node (lf 12147990677) (lf 13423370312) (lf 12147990677) (lf 12147990677)) (lf 139100905971885) (lf 53332690001999) (lf 3227925)) (node (node (lf 1368227) (lf 1925350) (lf 1368227) (lf 1368227)) (lf 118211393167559) (lf 132506789404901) (lf 3424597)) (node (lf 1925293) (lf 7449862223) (lf 140203907735783) (lf 3473791))) (node (node (node (lf 13490069641) (lf 16912769148) (lf 13490069641) (lf 13490069641)) (lf 103366241173652) (lf 122060220711062) (lf 1153060608667254972)) (node (node (lf 10256632915856606773254) (lf 2031683) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 34638576148511) (lf 140202833862863) (lf 3375401)) (node (node (lf 125905692598437) (lf 16913465468) (lf 125905692598437) (lf 125905692598437)) (lf 44535120437257) (lf 136905372803273) (lf 3408225)) (node (lf 11611185293) (lf 62127843434569) (lf 13577312605488510795824) (lf 131951059927056)))) (node (node (node (node (lf 4630683653) (lf 16644276252) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 123709085524113) (lf 679987)) (node (node (lf 936845489248239752) (lf 13087703092) (lf 936845489248239752) (lf 936845489248239752)) (lf 855784546461073558) (lf 53332555767837) (lf 141304358969569)) (node (node (lf 119857237680274) (lf 131955623329876) (lf 119857237680274) (lf 119857237680274)) (lf 1613893) (lf 13060772240729089523746) (lf 3424567)) (node (lf 127005875364007) (lf 1695939) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 4764917767) (lf 876574) (lf 4764917767) (lf 4764917767)) (lf 132503030833297) (lf 8043744303020015894674) (lf 8389615707)) (node (node (lf 46732801122323) (lf 116560447045686) (lf 46732801122323) (lf 46732801122323)) (lf 8389107771) (lf 123709890863261) (lf 3293443)) (node (node (lf 253969) (lf 131956428636256) (lf 253969) (lf 253969)) (lf 125907840311429) (lf 1044961022799544484) (lf 3457353)) (node (lf 128104447402121) (lf 13758931085) (lf 130307497500845) (lf 3309947))) (node (node (node (lf 9740061023700435124228) (lf 15033720928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482805) (lf 120960574849172) (lf 1711436586065559612)) (node (node (lf 14295670933) (lf 14362894422) (lf 14295670933) (lf 14295670933)) (lf 1135011022429913260) (lf 69825498701855) (lf 3211553)) (node (node (lf 29140078370853) (lf 17047535742) (lf 29140078370853) (lf 29140078370853)) (lf 118210990497927) (lf 136905372803303) (lf 3359063)) (node (lf 1053944579064430754) (lf 14966989007) (lf 140203907735727) (lf 9663922192))) (node (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (node (lf 14429642887) (lf 17046683715) (lf 14429642887) (lf 14429642887)) (lf 69823216672799) (lf 1144037465621479630) (lf 3506473)) (node (lf 125906229502117) (lf 1477220814650114056) (lf 9150666052579048063176) (lf 3195235)) (node (lf 1433647) (lf 44535388905489) (lf 141303419363565) (lf 10469228572))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa62323c58f0c8d 0x5e413e497d84a6 0x18f433f497f81c2 0x119a4c1c2ff1303) (w 0x185c22349858852 0x1f1c3ac89878cb6 0x1e2c3c686c70d92 0x1b262cd83270a6a)) (q (w 0x1e224c4c6170cfd 0x26363d1898b8f8a 0x11c24c7c3bf010d 0x1f443af499189f6) (w 0x1c6a4cac7391327 0x1f143e149978fa2 0xbf40c582889333 0x1b9c383816f039e))) (q (q (w 0x1ad435d86b70d7a 0x18ac2a7499b8002 0x267e312868c933b 0x11642d78031068d) (w 0x10d4325866f08ae 0x268e15581209343 0xa2a4d2c12f026e 0x1c8c4d3c67f0c32)) (q (w 0x1d9c36386cb0faa 0x8b444a49a98ec6 0x26ae03080670ff2 0x11624d6c61f08cd) (w 0x26c633789af8c4a 0x26ce07982490515 0x11224dac6490cdd 0x1f443e749b78852)))) (q (q (q (w 0x19fc4ddc7c11373 0x26f631e84eb0cbe 0x26fe21480f308d1 0x3cc27589a908cd) (w 0xd5c23b49c18852 0x26643d149c389e6 0x271e2f9865b138b 0x11624e4c6971369)) (q (w 0x15f431c49cb81be 0x273e3e88752939b 0x1f1439649d18ebe 0x27563de874693a7) (w 0x19ca4ebc41d0a21 0x1f443ba49d98c92 0x1b3c3d7862093b7 0x277634b86308f5f))) (q (q (w 0x250c4a089df8aca 0x278649c8945120e 0x1524f1c7b90e25 0x265c38749e586be) (w 0x27a630d853293cf 0x1ddc4f5c7c50ea9 0x27be2ba853a93db 0x15424edc9db0ebd)) (q (w 0x1df43bd49f186ba 0x27ce4e987108ef7 0x1d5a4fac35d08e9 0x185c33d49f78f72) (w 0xcbc22b49f988ca 0x27f6324867093f7 0x19fa4ffc35f08ed 0x1f443954a0185de))))) (q (q (q (q (w 0x281634d89d89407 0x1caa07bc6d901ed 0x37c40746d9932e 0x35c0854a07900a) (w 0x282e197845e9413 0x1e82506c41d0a35 0x37c45f4a0f8fa2 0x16bc33b4a119136)) (q (w 0x248c06f88b49427 0x22dc06f8924942b 0x28663e287a2942f 0xe5c38487730e99) (w 0x95c13b4a1b839e 0xf541ec89f8943b 0xf662be863687ab 0x1c2a4fcc17304f9))) (q (q (w 0x1162385c1cf0d86 0x18742994a1f8866 0x288e16c86729443 0x281c06b80d91145) (w 0x28962638458940f 0xe4a513c25304ed 0x77a514c391076a 0x1f143884a2b83da)) (q (w 0x21cc47c8014945b 0x28be2da867691f3 0x1df438b4a318992 0x112c1358a338eb6) (w 0x1d6251bc249146b 0x112c51cc78d0f52 0xb6413b4a3b8a66 0x28fe18081de947b)))) (q (q (q (w 0x1132501ca030f9d 0x1d6a136c26d0c3e 0x55c0e24a418efa 0x190c33f4a4382aa) (w 0x291e316829a948b 0x19ca524c64b0921 0x187c2254a4b8926 0x1c2638481ce949b)) (q (w 0x1f3a527c4930a35 0x294633e8a0f941e 0xe9a529c4c11445 0x146c1f284810776) (w 0x46c2484a558a32 0x2624233411b887a 0x209c4188014887b 0x20c607f80fb104f))) (q (q (w 0xa6c4284a57906e 0x28f252cc15702b2 0x3e400a4a3d84a6 0x296e48088d301fa) (w 0x1f1a52ec9e30f8d 0x297432f4a5f8f72 0x13162628a0a94bb 0x452530c0770219)) (q (w 0x1e8c2fd4a6380ae 0x299e0a1883694cb 0x29a631e89bb1401 0x197c14489970f81) (w 0x2802535c63d05de 0xbbc1444a6d89a2 0x274e4e987c294df 0x1c4638887c50df1)))))) (q (q (q (q (q (w 0x59411782670362 0x29ce05d811094e3 0x1cba53ac0d50229 0x14fa37dc6fb0f72) (w 0x194c3174a77866a 0xe5c4ea87988ca7 0x1ee43b149d58ba6 0x1cf253dc7d514f3)) (q (w 0x1de63bc8a7d8f72 0x1c7a53fc6490d19 0xa2438fc7d50f72 0x1edc35d4a818cfe) (w 0x2a1600087071507 0x14ec29f81f90b89 0xb4416b81de950f 0x454187489513))) (q (q (w 0x9241334a83872e 0x2a3630a85309517 0x1192547c25304f1 0x1f1439d4a9189b2) (w 0x16ec29d4a938eaa 0x2a5e2dd853c952b 0x77a144c2490511 0x23a54cc2d305b6)) (q (w 0x5942994a9b842e 0x1b0636186c0953b 0x111c361c61b0a5d 0x1e2636287550f12) (w 0x142254fc2590c5d 0x264c3e04aa18ef6 0x1d9e3be87669547 0x33c50e4aa58e46)))) (q (q (q (w 0x2a9e05b8130943b 0x77a554c1650361 0x38451e4aab84b2 0x197c1848980955b) (w 0x1b3c36387c10faa 0x10a4232875f0ec6 0xa22367c49d0c7a 0x192c317475f85de)) (q (w 0x2abe3e0865e8ec7 0x2332558c2c504d1 0x1192559c8c50b36 0x7cc3044ab58852) (w 0x18242e38ab78c22 0x2aee32881de9573 0x197255ecaa50519 0x1df43a04abf8b46))) (q (q (w 0x1972560c6ff0e83 0xc9c2234ac38be2 0x2b1e4fb87c6958b 0x1d6c32f86170891) (w 0x1c5c36386cb0f8e 0x1aec00046cb8e26 0x1d5c22446bb8d7a 0x1f1c30f86bd8d8e)) (q (w 0x1b1e365865f04d2 0x10a422489d11521 0x18441dc85c68e27 0x136436745c78c16) (w 0x24242cd890c8d9f 0x194e21c86528eaf 0x2b2645083271151 0x22f2565c70b0f3d))))) (q (q (q (q (w 0x196a566c8c5064e 0x94c13a4acf8762 0x2b4e20287e495a3 0x1c0256ac253115d) (w 0x1b3439247018d9a 0x2b5e0cb81de8e4b 0xe0256cc3271219 0x1b3438c43818806)) (q (w 0x2a1654281ce95b7 0x1864365c6cb04d1 0x2b7e201837895bb 0x1122383c707039d) (w 0x2b8e32d8ae1958e 0xe5a572c6150a5d 0xb3c0ef47498e92 0x185c32f4ae785aa))) (q (q (w 0x1d543e18ae9888e 0x1ea43d346c58d8a 0x1f0e19383788f4f 0x2bae4a8869712a5) (w 0x2bb634b869d12e5 0x2bb44bd86a312e9 0x2bbe313827a95db 0x1cea578c1d50609)) (q (w 0x8bc5544af39316 0x2bde4c586f895eb 0x1ccc2fd86cd0f59 0x2be601782768d9b) (w 0x1cfa57dc1f504ed 0x2d412e473f8f52 0x2bf6549844a816b 0x14f257fc07d026d)))) (q (q (q (w 0xc7c2254b018b7a 0x186433f4b038a7e 0x2c1e24d8446960b 0x1ad635b86b50001) (w 0x1bf235bc0b30c5d 0x2af423446fd8f52 0x2c2e26d882a9613 0xa3a55dc5971575)) (q (w 0x19243474b0d85da 0x174c1748aca961f 0x2b2e33d867f0412 0x2122588c2f51065) (w 0xd0429f4b138286 0x2c5e30f8468962b 0x26a58cc2c50cb9 0x186432f4b1b80fe))) (q (q (w 0x117a58fc269163b 0x4ec4154b218682 0x1f2c38b8b1e9647 0x2c960a48820963f) (w 0x1c4a593c5490c6d 0x1f0a389c0c3093e 0x1e3c29a4b298e72 0x50c4234b2b8efa)) (q (w 0x2cbe0358096965b 0x20ca598c1431051 0x50c4214b338286 0x1c6c3e886f6966b) (w 0x20b259bcaf50e37 0xbfc4e04b398286 0xb3406186ca9677 0x2cf617682888d97))))))) (q (q (q (q (q (q (w 0x196a59fc2f50cfd 0x10cc2394b418b36 0xad4159862e9687 0x2d1e0798848968b) (w 0x3a45a4c0570215 0x2d3653c84649697 0x4525a7c2170129 0x1f45974b5180ee)) (q (w 0x2d5615582de96a7 0x20d25abc0790229 0x2ec0874b598286 0x2d760a1882a96b7) (w 0x2d024c4c989088d 0x7d41704b5f8f96 0x2d8e0a4880e96c3 0x208a5b2c0b3087d))) (q (q (w 0x283c2fa4b678292 0x2da62e682230cf6 0x13645b5c63d1401 0x279e4f3826896db) (w 0x2dbe29f83bd0a79 0x14bc5b8c31f08bd 0x111a5b9c6150926 0xc9c3318b75958e)) (q (w 0x2de6176883896ef 0x1b2a5bdc43308b5 0x3cc41c46cb894e 0x204c09d883896fb) (w 0x2e063e8878696ff 0x14c259fc4eb167d 0x1e2c1358b838c3a 0x1f1c39a87b90e32)))) (q (q (q (w 0x2b1c32f47198f9a 0xb3406184a7136e 0x18441dc860a970b 0x294652885f48c17) (w 0x16544788b650c5d 0x9d21d2c597074a 0x7cc338862703da 0x2e1e253844896cb)) (q (w 0x17e25c0cb810f9d 0x1aa43194b89941e 0xc1a5c6c55f1717 0x15425c7c1d103aa) (w 0x2e4e2ac8b918a42 0xe0a5cac5e303bd 0x297c3c54a939526 0x2e5e29a865d14bf))) (q (q (w 0x11c25ccc2a905c1 0x2be45684b9b89e6 0x13bc2384af984a6 0x27442244b9d8872) (w 0xc7c2a04b9f930a 0x129c570865e9743 0x9d25d1c63d15c3 0x2e960ea8255030a)) (q (w 0x2e9e02880530535 0x17aa5d4c15d04f9 0x2bcc1bf4bab87ce 0x2ebe0fb8136975b) (w 0x18da5d8c5210a9d 0x1ee43d24bb38aca 0x2ede10a81a6976b 0x2ee63168a470532))))) (q (q (q (q (w 0x44a5ddc7a10bf1 0x2e9c5db4bbd808e 0x40423a829b0532 0x4540128278976f) (w 0x13ac4c14bbf81b6 0x2f0e4c685f49783 0x30c16684a704d9 0x12f420a851a84db)) (q (w 0x19865638660978b 0xcac2d28bc7889a 0x1e2e3dc878a9793 0x19c23dcca390a5d) (w 0x273c3e74bcb8b32 0x273e3b284648f9f 0x29625e6c4110a31 0x2ede5db8a598202))) (q (q (w 0x2f3e20884f30a31 0x10645e8c4bf0a35 0x2f56257851497a7 0x3f40d34bd789de) (w 0xa5c14c8157041a 0x2f6e0398a7497b3 0x15525eec59b0cb9 0x6242e48bdf869a)) (q (w 0xc9c2cd8b9697c3 0x25ec2758846972f 0x2cac3ad4be39266 0x1d6438a826c8eb7) (w 0x11d42a4829a84db 0x1ea43c64b2b8202 0x44c011810e8f1b 0x2f9e2ac863697cb)))) (q (q (q (w 0x9e413b82a916c1 0x2fa606b827c96c3 0x17ec39ecbb50e79 0x2ed602e84070706) (w 0x2ec339862704ed 0x2fae223844b0926 0x5743138bcb0a69 0xa5a5e5c27d04ee)) (q (w 0x29ec4c24bed833e 0x8c012827c97df 0x2fc605d8ba88047 0x85414a804f0349) (w 0x2fce2d78670852b 0x2f02515c20f1455 0x2fd607984eb17de 0x116a5fbc0490aa1))) (q (q (w 0x27142fd4bf981be 0x2b1c32d4bfb8cb6 0x18ac13a4bfd888e 0x3006203838297ff) (w 0x2fe2601c62b04f1 0xee428d4c058866 0x1b063608000980f 0x2fea604c4ef08ed)) (q (w 0x13d423b4c0b8c7a 0x303e0f98540981b 0xa6a608c05d0705 0x8c43fe4c138346) (w 0x3cc4214c1592ea 0xaa41834c17919a 0x26f617a89bc9833 0x9e251fc303147d)))))) (q (q (q (q (q (w 0x86414b4c1b8302 0x1924181868f183b 0x25f410a829a983f 0x25f460c8c2184a6) (w 0x1d5650c87549833 0x9e250cc3610725 0x13d42394afb95f6 0x1400181069847)) (q (w 0x1f643b3846c984b 0x30a657e837e984f 0x2ea2615c2e30539 0x172434a4ba98572) (w 0x8bc11687f6985b 0x30c6156862e985f 0x30ce16484a71379 0x17ea399c7350e65))) (q (q (w 0x28fc4be4735880e 0x30de211809e986b 0x119a61cc02b026d 0x18f42758b3f14f6) (w 0x94c60c82769877 0x30fe31e865e987b 0x307e1298c1f1511 0x310620e85610725)) (q (w 0x2962621c04f052d 0x12e422c4c4584fe 0x2e1e0618b86988f 0x2e7a624c5210a99) (w 0x17242aa4b9f8852 0x454013845a9897 0x2d32627c0dd189b 0x2e5a5a6c7d509d6)))) (q (q (q (w 0x1d6c2234c518c7a 0x314e31e867c8eb7 0x2cfa620c3611881 0x177c55d4c558c7a) (w 0x205a62bc6930d22 0x203262cc95d0592 0x234262dc9110592 0x150262ec84701e6)) (q (w 0xc9c4a84c5f8c46 0x95c0834c619222 0x13ac4c04c6384a6 0xac0fb818498cb) (w 0x263e016898e98cf 0xa52026c04d1535 0x554633429582ae 0x9760ac825c9537))) (q (q (w 0x17b22cbc5970ca9 0x164c2f345ed8b26 0xdbe18c836e8bcf 0xdb22f4c5930bd1) (w 0xc74291436d8632 0xdae18c836a8a47 0x10fa1a1c3170685 0xc5c1a5443f8636)) (q (w 0xd1618b83448697 0xd221a3c317068d 0x55c0d24349862e 0x6a60ab81a8834b) (w 0x17aa0d3c157034d 0x16442e145eb8b26 0x16462c885c48b87 0x60a0c2c1550309))))) (q (q (q (q (w 0x5540c3418382aa 0x2d615980b4830f 0x2eaa159c1551455 0x16242d645c58b26) (w 0x16ae2c485aa8b5b 0x6422d4c5890b51 0x5440c7419182a2 0xd561888354831f)) (q (w 0x17520b6c14f02d9 0x162c2e945d58b16 0x147e2c6851e8ba7 0x5c20b7c14f02dd) (w 0x21e452d4171829e 0x28ae0798b0c8cab 0x295252dc2d716c9 0x7745d24a55862e))) (q (q (w 0x2d962518bc8961b 0xf524d0c3a31341 0x8c45da43d589ce 0x2eae13f8bb6974b) (w 0x24cdc14f1335 0x1ae400046bf8d7e 0x1ae638181ce8003 0x82a0e7c705039d)) (q (w 0x1c9c153420b8e1a 0x1c0e3a28396854f 0xe5a382c747072d 0x1d341cb470d8e96) (w 0xe5e3a783968e4f 0x11fa1edc75107b5 0x1dac23f47458eda 0x1d1e3c0851e88ff)))) (q (q (q (w 0x147a3a5c7850a3d 0x1e0c28f474d8efe 0x1d3e3d886208a3f 0x18823a8c7b50c41) (w 0x1efc32346218f66 0xf6e3e883da8c8f 0x1d3a153c7c5054d 0x1ea4105474f8f8a)) (q (w 0x1d163be87448417 0x1c0a35cc7bb0d71 0x1ef400047038f76 0x73e3de81ce8003) (w 0x1d32382c7bd0e09 0x1edc36b474d8f7a 0x1ba63db86e88daf 0x1d1a378c7b70de1))) (q (q (w 0x1e7438647478f6e 0x1b6e3b986da8e1b 0x1afa371c7730dc5 0x1dcc39346bf8ee6) (w 0x1bb639486ec8e4f 0x1bd236ec7290db9 0x1ca436846f58e52 0x1b9639486e48da3)) (q (w 0x52394c8f10029 0xc6c00a439f873e 0xc5e18b80148637 0x523b5c8ef0029) (w 0xc6400a430d861a 0xc7618e80148633 0x521cdc39b0029 0x220400a43a38746)))))))) (q (q (q (q (q (q (q (w 0x1dce47380148edb 0x523bec8d70029 0x23f400a477f91b6 0x1e0e48080148f03) (w 0x523c2c8f50029 0x22ec00a479d91be 0x1ec647580148f53 0x523d9c8e30029)) (q (w 0x1fac00a47b5913e 0x5640580148f6f 0xe9a009c013074d 0x241d347bb90aa) (w 0x3e00783a68013 0x1ca21d3c86b0f75 0x56c291472990d6 0x2d60ac80b48a47))) (q (q (w 0xc323b5c8690ed5 0x56c18e430d90a6 0x1d2e0a9874a863b 0x1d3228fc1530a3d) (w 0x54c3a3474d82a6 0x1db6426876c8e8f 0x1df23b9c8630ee5 0x21643bf477d90ae)) (q (w 0x1e0643b87808eff 0x1e123c1c8790f05 0x216c3ce478590de 0x1ea642887a88f3b) (w 0x1eca3d8c8670f61 0x213c3da47b390be 0x1ede3f087b68f6b 0x268200ac8010029)))) (q (q (q (w 0x59429a47bb873a 0x59451082668f7b 0x1f160348c408f7f 0x117c21b83370635) (w 0x20823e8c4b908b2 0x2a123f0c2c3058a 0x58c3f5c24d0496 0x612405c26f04d2)) (q (w 0x215613c8afb004a 0x1efe516898b0f7d 0x24007801311f1 0x3e418b485792ce) (w 0x3e447c486b81fa 0x2e0c133488181fa 0x1f343e38adb0f16 0x227e0b2859b0cba))) (q (q (w 0x22ee17680f30515 0xa2a46bc19b0aa1 0x237e3ed88db8e4a 0x3cc12482ff1782) (w 0x239e5b0829691c7 0x23ae2d884190c11 0x23be27884f7001d 0x23c62e181fb0ce5)) (q (w 0x117c47ac3bd0c4a 0x23f625c89b108b2 0x194457d82e104ed 0x28fc14c46518c4e) (w 0x33406e876c9203 0x8cc2cd87349343 0x1a4410d83048e6b 0x1aea510c64914fe))))) (q (q (q (q (w 0x119c235843106a2 0x13a427187268863 0x254c1938912950b 0xbd417688d29707) (w 0x2ede12488ba976b 0x94c5e4c17904f1 0xb1416488049883 0x23c6478866e98cf)) (q (w 0x31a627b84110a21 0xaca635c437062d 0x71c0e282970602 0x66c2eb8563133a) (w 0x198c5b98bdc98db 0x166c3d1898b1332 0x279c4d94b738e6a 0x1db24f3c2ed0492))) (q (q (w 0x2612637c0fd01f2 0x3e43da4c719352 0x1e342984c7381fa 0x185463bc71518eb) (w 0x166c0b2889f04ce 0x280244fc89f0c32 0xbc13a4c798c8a 0x31f6586825518f7)) (q (w 0x31fe13e8a9b026d 0x266429886150cb5 0x10ac5414c819316 0x100c1c1442d885a) (w 0x320e38081b89507 0x186c13e815d0a65 0x321622784470176 0x3212643c1f90b85)))) (q (q (q (w 0x9a2642c9eb1316 0x293651689eb149a 0x1a42363cadd0d8d 0x31f413b4add8c92) (w 0x13545224c7d84aa 0xfe42008396948b 0x296052811887f3 0x4662c4858b0be9)) (q (w 0x5460a8814f0361 0x16b2200c495072d 0x11222d6c7270f2a 0x9441454c898a0a) (w 0x149e293874e9917 0x215a646c3c10b85 0xbb44224c8f89f2 0x324e17a88449923))) (q (q (w 0xe3a64ac033068d 0x39422c435b86b6 0x19ca64cc4c7192f 0x1cf41c14c9b8782) (w 0x6e429685fa8e7b 0x191424d8a1a8a5b 0x1a0433f85090b96 0x6341464c9d948a)) (q (w 0x240078782993f 0x1bc04f4ca192de 0x16642f9406f80fa 0xbee17d867e9947) (w 0x53c0a9853110c1 0x54e4dc89a6829f 0x239447d859b0a5d 0x25a24d3c30f062a)))))) (q (q (q (q (q (w 0x25a62c4858f0cba 0x2464652c63d17b9 0x12746404ca79246 0xb41a34ca98b36) (w 0x39409b845d077e 0x32b62c7865a9957 0x19f2657c6410cbd 0x111a101c203040a)) (q (w 0x29fa102c313061e 0x16342984cb18d32 0x164c10c8a888b1b 0x16246564cb382ae) (w 0x32be15f8cae995b 0x14d265ac5d70c21 0x19ca65bc3af0766 0x19ea65cc27b0c4e))) (q (q (w 0x14ba2c7c58f0b16 0xecc2974cbb8c3a 0x32fe1ae854c997b 0x1632660c5990cdd) (w 0x10cc64b458d8b12 0x330e572865c992f 0x1dca662c033062d 0x331e0048013001e)) (q (w 0x1a4434a85d70d65 0x33160aa8cc49993 0x332e1d483ad0f11 0x261a666c0130631) (w 0x1c221d4c3a9075a 0x153a667c221044e 0x1e72668c5db033e 0x24b40098009001e)))) (q (q (q (w 0x1de63bc838299a7 0x335639589b90cfd 0x1a5237dc6fb036d 0x10ac2234cd78c46) (w 0x54e4cb81528857 0x14ba66cc64b10ad 0xbf43844a5f94be 0x33762e4867a99b7)) (q (w 0x1036206841710ad 0xd1a66fc2ad18f9 0x338622c845b0776 0x19c2671c00501a6) (w 0x2be40c24ce58c9a 0x30645c78ce795a2 0x241a34c1992fa 0x116422d83bb19d3))) (q (q (w 0x137426a872699d7 0x25bc0098ca089ab 0x33b634e86309943 0x33be4dc85c90d01) (w 0x9d2678c69713f9 0x1422679c15902aa 0xae436247798ef2 0x166c3c44c85990a)) (q (w 0x262c2974cf5893a 0xd5c1af8ccc99ef 0x4c0078784999b 0x265c1454cf992c6) (w 0x8640d24cfb8e56 0x148a67ec5510a9a 0x9c1c645238b2a 0x31ec13b45958726))))) (q (q (q (q (w 0x33fe10d85e898f7 0x33c2680cadd14fe 0x41423b4c9b9936 0x10ec18d4d0386be) (w 0xd2e1a5838e9a0b 0x4da683c63d0cf5 0x130c4da4d098102 0x307c6734d0b8b6a)) (q (w 0x39457382769a1b 0x344635786349a1f 0x7e45684d138aee 0x192460f8d0d0ce2) (w 0xf842f54c1f8d2e 0x345624e86c89a1b 0x345e19185a50a5d 0x111a68cc20511b1))) (q (q (w 0x211268dc78f1482 0xd341bc4d1d8276 0x348619388329a3f 0xc44187837911a9) (w 0x349627c84709a47 0x349e2a68b270a9d 0x1514694c3e706d9 0xf94237836a8a8b)) (q (w 0x2bc090446f80a2 0x34b606b82769a57 0x18d2697c40b0a31 0x26645ee4d318d4a) (w 0x1a7c31a4d338fa6 0xf0c09580889a6b 0x25c04e81f10052 0x166c31e8a508113)))) (q (q (q (w 0x1cc06d81148257 0x34de353866e94a3 0x19ba69cc4b908bd 0x14dc4784d3b8b5e) (w 0x34fe42a81149a7b 0x11326a0c7a70bf1 0x1f1c4fb878b0d86 0x1cd26a2c6631a87)) (q (w 0x2f1a39ec4070e7a 0x11325e3c6150c36 0xf741b54d479482 0x352e03584249a93) (w 0x150a5fbc04717ed 0x312c3404d4d8b62 0xa6c02381109897 0x354630b84669a9f))) (q (q (w 0xb142cd8a5f0cc5 0x354e080847294bf 0x3546aac06b0229 0x35660358c6e9aaf) (w 0x11d26adc6a30c69 0x17ea6aec101148e 0x1a418d44098812 0x35862b886369abf)) (q (w 0x11d423983e506d9 0x3fc0894d638876 0x3cc4c24d6580c2 0xcc29c81849acf) (w 0x43c02281149ad3 0x35b657d81849ad7 0x191450d4d6f84f2 0x1a0433f83d30b9a))))))) (q (q (q (q (q (q (w 0x35c64c989b908ca 0x35ce2d9817f0a79 0x1d6a6bac9931309 0x148429e475b864e) (w 0x35e62b586329aef 0x1ac0854d7b8d3a 0x148429d4d7d81aa 0x86c60e4d7f8ab2)) (q (w 0x36060d18b92983b 0x310e1298c4312f9 0x69a6c1c6a31af1 0x14846934d85809e) (w 0xf541ed4d878ab2 0x26e44c985cb069e 0xf6e50785f287ab 0x2aea6c4c43308ad))) (q (q (w 0x28fc3498691183a 0x363619a84569b17 0x14626c7c7b90895 0x14843174d91883a) (w 0x365612482689b27 0x227a6cbc143105d 0xc422c4d99858a 0x4ec4174d9b88ae)) (q (w 0x1ac35484249b3b 0x4545ed85150a26 0xe846ce880901aa 0x3676242848b073a) (w 0x23826cfc9eb088d 0xc344178d9d0286 0x122c2468473015e 0x36861238bbe9b3b)))) (q (q (q (w 0xdb253ac07114e9 0x8126d1c57d0ace 0x95c6624205893a 0x11b26d2c27d04ee) (w 0xc326d3c4eb1352 0xbbc4d44da98152 0x157c4744dab89b2 0xc441bc840311e6)) (q (w 0x20ba6d6c73f061e 0xc446d7c46901e6 0x264c6d74db18626 0xc4c18882050ea6) (w 0x11646cd8da89b5f 0x23ea6d4c485091a 0x1c4c6d788ff0d2e 0x1c4e6d488d90622))) (q (q (w 0x319c2538d47163d 0x1c4c47086a511f6 0x2274404830f0626 0x35431a8da911b2) (w 0x367446e80bb01b6 0x2b0c33e47139172 0x1cb43e987c10616 0x924162874f0f5e)) (q (w 0xbbc31e83150626 0x144c6a581149587 0x30cc4044b1f94a2 0x2c7c44e4d4b905e) (w 0x23fc47988fb1586 0x2c7e34f86a90d4a 0x2c7c6d7cd9711c1 0xe741d087130c6a))))) (q (q (q (q (w 0x1c4e45c84850916 0x202258fc5c91b0d 0xc3408d8db38292 0x1214245848f0e26) (w 0x23fc6a588fa9b6b 0xc3434f86a50236 0x237424787130c6a 0x36d44708da911b2)) (q (w 0x1c4e24584851b3a 0x3cc62a84eb184d 0x309e41783130622 0x2b7a6a5c0db0619) (w 0x145a56fc30f0622 0x23da6cec6a70846 0x264c6d847138e26 0x17841ac854c9b53))) (q (q (w 0x36d60bd827c9b63 0x2aba6dbc5d70d19 0xc4c12482c50f5e 0x20c4d24aaf862a) (w 0x36e609f87e88107 0x36ee279840b0a25 0x3cc18983111b4d 0xc4c18884689b4f)) (q (w 0x36fe27b86929b7b 0x241864dc18bba 0x37162088dc38026 0x9a26e3c339071d) (w 0xc3c54e4dc98186 0x7e40c14dcb862a 0x373e03c81109b9b 0x37126e8c5e10aa9)))) (q (q (q (w 0x2a46a54dc58832 0x375619a845a9ba7 0x1da26ebc4c70ce9 0x2b6c1344dd991b6) (w 0x37762b288e89bb7 0x2354691840311e5 0x372c47285710ad6 0x111c3ac873f0f1a)) (q (w 0x1eba6efc30f0626 0x378618a83130c76 0x35409b80210219 0x19cc32681209bc7) (w 0x47c4d186a50982 0x23dc3898d9711c2 0x365e20985189347 0x9ac6f2cadb0f21))) (q (q (w 0x11cc1f284749bcf 0x369e6d3882e9bd3 0x37ae3d7870f04d1 0x42a6d3c2ef1b4d) (w 0x2b144724ded80ea 0x37c634b8adc9bdf 0x43a6f9c5650c61 0x268e4d180af0152)) (q (w 0x37d622c83bb08b5 0x37126fbc9a711e5 0xabc3484dc591da 0x1f645b542b5856a) (w 0x37142894df98ece 0x2b0c55788f30926 0x34d46d74aaf8c7a 0xae413b4ac391ee)))))) (q (q (q (q (q (w 0x1ccc3d7830b048e 0x269c11787910f0e 0x2f9c31b856710fe 0x18d435488f311d2) (w 0xbbc557889d1ba6 0xc4c56188ff0c7a 0x268c47d8daf062a 0x1c4e45c871311ee)) (q (w 0x2abe4748be7134d 0x1f4c561c98b11ee 0x18f438984d11402 0x1c4e45c89a311f6) (w 0x1c4c4798b8d11d1 0x23fa389c8f71b5e 0x23dc6d787131a6a 0x268e2af86308e27))) (q (q (w 0x18c26e9c2ef0cf9 0x124c2894dfb8ab2 0x1f242fd865b07e6 0x269c4c5878d0f46) (w 0x37f647d88e50b36 0x379a6ffc4b708bd 0x11ca6f3cdcb02ca 0x482700c47100a2)) (q (w 0x2d240dc4e038916 0x1e4405d8701045e 0x92454e81651bce 0xaac07f8b0d113a) (w 0x22e418a830f0242 0x23cc38980030016 0x23942b3887f0abe 0x122c7004b0d8ab2)))) (q (q (q (w 0x2c363898b0d091a 0x23a21b2c36508ed 0x10cc7004b0d961a 0x379e03381129693) (w 0x15340d083eb0bd5 0x10e400741a18aa2 0x28a423a847707be 0x28a6023804f0726)) (q (w 0xda431480ff08e9 0x11dc5c581a09c0b 0xda42a8804f181a 0x8143e78b6a981b) (w 0x18c446c86a311f6 0x11d423b843309a2 0x1f3e2a685d711fe 0x2a5c703c3450a7d))) (q (q (w 0x6843428630952f 0x303447087cf08ee 0x38142a8854d009e 0x22e458688e906d2) (w 0x178c18241a18e26 0x484247868d0d22 0x1a7c389800b056a 0x146c20d8db8856b)) (q (w 0x23bc417811f097e 0x1a7c00588ed0916 0x299208fc713056a 0x23544c5822f0806) (w 0x159c2b2852f10fe 0xad62cd8315061e 0x273a08fc11f1b5d 0xc442b288d51b5a))))) (q (q (q (q (w 0x122e26c86370626 0x8bc4dc8a6d1bf9 0x159c557887f0f0e 0x23cc31e863717ce) (w 0x238435286a911f6 0x47c31a88ff0916 0x47e0d088dd1172 0x9240d0c2ef0515)) (q (w 0x2b7c5798a9c8917 0x1564479887f11ca 0xc54187855f0ace 0xde457989a68e27) (w 0x18c23e7c30f0622 0x14de4d88d390a6e 0x273e3468cff0d21 0x23a2532cda90e71))) (q (q (w 0x364512411f823e 0x1162606c433161b 0x23fa67fc48d090a 0x18947004da79b4e) (w 0x36b626085149b53 0x1d3a6dccc070ced 0x47c47b4e058492 0x382620a8512823f)) (q (w 0x117a6e2c00f1b89 0x383606f8e0b866a 0x32c12b843b0171 0x10dc22c40b981f6) (w 0x370e0078dc29c1f 0x3712672c5af19c9 0x370a6e2c41111da 0x3fc1b24dc391da)))) (q (q (q (w 0x1642708c4f306cb 0x10dc6ea4e1383fa 0x29262778a489c2b 0x385e27784f31b85) (w 0x3866278864f0921 0x19ba70dc3b50a35 0xed41dc84570c4a 0x387e039838e9c3b)) (q (w 0x30fc3e3878b134d 0x23cc47482c917ce 0x34d447f88fb0d52 0x202428984930c6a) (w 0x388628984bd097e 0x2aba711c50b0c69 0x23ec5b587d31316 0x18d435488f309a2))) (q (q (w 0x1a9469a88ff1c42 0xb1c55f4aaf8c6a 0x22e455788f6957f 0x388631a88f6955f) (w 0x389611984070bf1 0x309e70b8c2711b9 0x37f2713c1fb0b21 0x15642b3887f045e)) (q (w 0x23cc31e8e298c6e 0x23ec61386a911d2 0x388434f88ff0d4a 0x2abe45c8aaf11ee) (w 0xc32613c4391c01 0x143c31a4e21819a 0x23cc71488e89c57 0x124431d85150d52))))))))) (q (q (q (q (q (q (q (q (w 0x38a647b8657023e 0x10e446e8a651a45 0x23dc45c8e2b1c52 0x18da532caaf07e6) (w 0x23dc5328e299bba 0x6242aa88e894cb 0xdf43a18701036e 0x23543f4823100ba)) (q (w 0x104c1f083dd11e6 0x29946e18dc50816 0x2abc1f9830f0622 0x23a45c989a694cb) (w 0x1c044c581b70312 0x1741be87430e76 0x23cc46a87e90462 0x3714205841307ba))) (q (q (w 0xfcc18783111b86 0x38ac2484e2d8cae 0x47c53286230c52 0x47e47b8aaf1c5a) (w 0x6244748b931bdd 0x1cec38089eb036e 0x8c402e837d0e86 0xf7447988d50fd2)) (q (w 0x370c6e2840b0826 0x124c25c84ad11b2 0xfcc18783130622 0x23ec3528aaf0a2a) (w 0x369a08fc8f7023e 0xf7c46e8dc309e2 0x2abc45c811f1c2e 0x12462bc88f2823f)))) (q (q (q (w 0x23a4532c5670c6d 0x47e08f887f11ee 0x18e469885730f9d 0x105446a83f311ee) (w 0x2abc08f841911e6 0xa0414281528f9f 0x19bc32488ff1bc2 0x35fc4d383b9076e)) (q (w 0x1c044c581b711d2 0xdf43a1873b0e72 0x1f3c43f805d0462 0x22e4187831109a2) (w 0xee41da83f311ee 0x1064479841511aa 0x2abc08f841b0fd2 0x2abc08f83b70a2a))) (q (q (w 0x23a46bf8dfc82a7 0x23fc47d863d0466 0x54c34f86a50a1a 0xee420d88f30fd2) (w 0x2abc08f83b50832 0x8bc2fc411f91ee 0xa06162866282a7 0xa02142c9951a45)) (q (w 0x10ec4fa437d8f96 0x33f451485508f9f 0x38823f4c56506ba 0x36450f48b981ba) (w 0x2abe040809e9453 0xe4a691c1ab0b05 0x47c6d74da786b2 0x36be034810c823f))))) (q (q (q (q (w 0x7126e1c36d08e1 0x37c50f4dc5833a 0x37be0c481b69bc3 0xa6a6fec43908e5) (w 0x96c14d4e1784a6 0x14fc6e6853a9c43 0x10741ca4dcd8c52 0x38b60cd81c49c57)) (q (w 0x33470a4e2f82fa 0x38c603481129c2b 0x3f46a74e3381fa 0x38d602481129a9f) (w 0x11d423983e506da 0x23a271bc11f0202 0x3a40874e3997ce 0x23da71ec0bb1c77))) (q (q (w 0x1a5c31a4e3f9c72 0x23ec15a88e89c83 0x119215ac8e51c82 0x159446a8403050a) (w 0xad447f84d911d2 0x38fc18983110c6e 0x124c660428591ee 0x1a7431a42b58a5e)) (q (w 0x390e2af86369983 0x1a8c3194e4591d2 0x23cc72288f69c8f 0x4040874285850a) (w 0x391614288dd023e 0x11d47228e351171 0x237408f81010866 0x2a644044e45850a)))) (q (q (q (w 0x127c47d85990cea 0x3464102852f0926 0x23b442989eb1316 0x23b646c8315061e) (w 0x377c06a849f1011 0xc341c4887f0222 0x1524029836d1b46 0x18dc239847507ca)) (q (w 0x25f4316825b113a 0x47c080829d0532 0x1a241ef84fe8713 0x1a4681835f071e) (w 0xf645d581a70872 0x18d410a82930aca 0x127447d45498c6e 0x21fc2c08ddf1ab6))) (q (q (w 0x44a681c8d50e26 0x18dc2a48d03037e 0xe2408f81010a06 0xa1446e8e3f11ee) (w 0x358c6a58a8e9a07 0x4040cd8199037a 0x1a7460c4d19823e 0x1cea6a5c1010b02)) (q (w 0x23cc3128adf11da 0x34646a5855f1656 0x152468188d5113a 0xa4c10a86350c6e) (w 0x23641c4811f0a06 0x237471f88e511ee 0x1c4c4744293850a 0x18dc44e8ddd11aa)))))) (q (q (q (q (q (w 0x404149829b04a6 0xa1446e88f7023e 0x35c61e42859c8a 0xb14164889d1012) (w 0x269c3c687c917ba 0x1aa447f88f30c7a 0x239408086351a6a 0x238469888fb1c7e)) (q (w 0x20ba149c11f050a 0x269c3c389b918aa 0x34d435488ff11e6 0x34c447d8e3f0c6a) (w 0xa4c46e828511c2 0x269c248887e850b 0x115a149c8e51b96 0xa1447b43898972))) (q (q (w 0x12460cd829a850b 0x4422a4c0df04f1 0x3572389c0270062 0x1cea404c0470092) (w 0xc4402b837f1586 0x235432b8113061e 0x2b0e404811291db 0x23b6142833511d9)) (q (w 0xc3445c84371be9 0x23a42b281a3068e 0x1192595c285023e 0x340e189831109b6) (w 0x340c344847311b9 0x23fc69a88e1105e 0xa6c12387af0c7a 0x264c5958a47053a)))) (q (q (q (w 0x18dc31a89a70f0e 0xc54189871311ee 0x23b432b8285023e 0x15c539826e8d13) (w 0x1e4439d837f15b6 0x15dc14987bf11aa 0xc440b288f70c6e 0x1a244798657061e)) (q (w 0x15e431b42938a4a 0xb8c10f830a905f 0x23fe41788f691db 0x1a24479829310fe) (w 0xcc47f81848527 0x94c06f854915f6 0xa1408f8293113a 0xa4e292868911e6))) (q (q (w 0xb2444e8a07144d 0xae4220811f058a 0x15ac31b42938526 0xa4c47288f711ff) (w 0x2caa149c68911e6 0xa1438986371c72 0x2c346d9468991ee 0x34c44708689148e)) (q (w 0xa4c47d811f11ee 0x1a2601381148527 0xa4c07e886b1172 0xa4e142811f10a6) (w 0xa143898e390691 0x22e66de80e90526 0x34c45f38b8d1bed 0x2cae2af8e46934f))))) (q (q (q (q (w 0x81456f88fb11e6 0xa4c46c89a711c2 0x1cfc3b0898b13d6 0x235445c88e90eca) (w 0x291c5de8bb89173 0x2f9c31b85731c6e 0x237408087130692 0xa4c14288531172)) (q (w 0x9e2142ce29023e 0x44a149c17b0196 0xa1447b48b980f2 0x23560fb8182850b) (w 0x1dfa46cc17b151d 0x247400780090026 0x32c06d877e91bb 0x11cc1b48d0491d3))) (q (q (w 0x20409748f388ee 0x1414540491d897e 0x269e177863d14d6 0x29ae0bd825504e9) (w 0x2b7e0cb8237038d 0x2ee61d9847b072d 0x340e17c82fd1435 0x235a682c0330305)) (q (w 0x50c3ef4d198a42 0x3143604d4b8296 0x12743624d5d817e 0x12b421c8a489b47) (w 0x102c20a800e9493 0x36f651f8b0e9b67 0x19bc0fd82a903bd 0x2467c4dcb8ce6)))) (q (q (q (w 0x1b045dc4cf992c6 0x197c134865d003a 0x1fac1344bb984ce 0x349621c8d248fd7) (w 0x11da6eec0db15f5 0x157468c4ddf8202 0x27ee25b89fa9a33 0x1ba407a8c9f02dd)) (q (w 0x1ba638487070d7e 0xb2c13381e90cc5 0xb7a0f4c999145a 0x2612165c1d103b6) (w 0x3cc64fc7230ece 0x50c4124df79366 0x1a940a1885c9c53 0x124c5cf4825904a))) (q (q (w 0x209641286349c6f 0x21767148d3510b9 0x166c0a88af7029d 0x15644258861045e) (w 0x1aa443688650ace 0x209443a86370c6a 0x18dc2af8d10829f 0x21740a7886502a3)) (q (w 0x40423a414f904a 0x212e27a8dde904b 0x310242ec3270a65 0x53c438486181b6) (w 0x21962688466829f 0x11c2436c19f1761 0x272438c42709a2 0x12e46f048758846))))))) (q (q (q (q (q (q (w 0x2ec6316827895ef 0x19d2620c17f1601 0x32fa714c5990572 0x1c7c33e4cbf8a42) (w 0x15e4676471f85de 0x38fe1de83449c73 0x2802722c69f0c65 0x12744db4e498fa6)) (q (w 0x153c1f3836a9c97 0x3f4033810a9c9b 0x39462eb8d269c9f 0x394e1e281fd0b85) (w 0x2dc272ac4c10ce5 0xf7c28d4b718176 0x395e321874e87bf 0x112272cc69d1345))) (q (q (w 0x157c7284e5b9466 0x18f43e6865e9ca3 0x397e1a683909cbb 0x398637e871504cd) (w 0x1f3a731c4f50a29 0x12f46dc47cf81f6 0x399621185189b73 0xd1a733c4190a35)) (q (w 0x20241cd4e69877e 0x39b625d84589cd7 0x147a539c05714e5 0xc543a3451f862a) (w 0x1d2e18a874a8e8f 0x384a18ac3150e99 0x37c474474d878a 0x31a63508c6891d3)))) (q (q (q (w 0x2b7a709c3b71c39 0x12c43dd4adf8ac6 0x194632486508f77 0x326a6b1c00b1ac5) (w 0x16242d64c9b8c92 0xf5627383d48b5b 0x338a149c2570525 0x1a5c64d4ce3886e)) (q (w 0x332e1d58cca9937 0xf521d4c4a30751 0x100422343d587ee 0xfd402c842d1aba) (w 0x3141bc837f07f6 0x126c1cb4401829e 0x26bc5114e1d892a 0x4da737c4c701ca))) (q (q (w 0x39c633b8e539ca6 0x82415187470e0d 0x196c4c0867b03d6 0x26643a787d9195a) (w 0x3b44c287610ece 0x39ce0a7842904a2 0x7ac10482a30e0d 0x32b432d89810cf6)) (q (w 0x1d843b389990fb2 0x1ad41a880f508d2 0x9fc08f86d50dae 0xa8c66d4209829e) (w 0x32b432d898103d6 0x1d843b389990fb2 0x7ac38346d7829e 0x1f4c3e0858f0cb6))))) (q (q (q (q (w 0xa8c17e874f0f5e 0x1d1266dc14f0506 0x98c1cb80c7024a 0x1f644cc874f195a) (w 0x1d2c66d867f0fa6 0x1b0436b8465069e 0x47c07a86bb0d7e 0x8260a7820904fe)) (q (w 0x1c9c23f8125022d 0x1ae43c985a90b96 0x19ec0f582a305fa 0x1b6c656865b1302) (w 0x29e436b89990fb2 0x8244c287610ece 0x10a413f811f1ce6 0xc84194832717ea))) (q (q (w 0x1d2c3d74117829e 0xd4407682830d82 0x26e423284671302 0x53c13f811f1326) (w 0x197c08b8448824b 0xca409287c10ea6 0x174a08bc429064e 0x1c2c3cf874b0b36)) (q (w 0xa8c17e81eb0c42 0x196c32f834f0506 0x119c4c0867b0b1e 0x264c4dc87cb08ca) (w 0x45c22387531482 0x9aa08bc14f0852 0x2a4c223412582d6 0xa0e21483270413)))) (q (q (q (w 0x185430d852b17f9 0xbf634d8a7e8547 0xae42248a3304dd 0x11fe33786710926) (w 0x61409a80050241 0x12d451141359536 0x15e4723452b8c96 0x112c6ae8e1c8c43)) (q (w 0x18ca35cc14f158a 0x379429946d78af2 0x14e41a346db84d6 0x252c66345398066) (w 0x2a4e324862e8e8b 0x2ff62db82d70ced 0x32b625684bd0e89 0x1e0a663c4c11ce1))) (q (q (w 0x39a66dc0ff01f6 0x13b2073c00b0006 0x14ba276c7050ee2 0x1dc630d83230b3a) (w 0x27ac2518acf088d 0x81c2ea4acf9332 0x1ad436a80c69bcb 0x36c6aa40c7829e)) (q (w 0x3ec065810e8d6b 0x37c6b685488dab 0x137c26d89349aab 0x20dc26c884889bf) (w 0x178c2a944df89be 0x13ac17f843c9adb 0x2a345ee4e7381e6 0x1f7c0a387fe951b)))))) (q (q (q (q (q (w 0x4f40a087dc828f 0x164c5ca4141828e 0xb144d341478aaa 0x4c3db45938492) (w 0x269e3fa800f0012 0x29fa1efc3df0a29 0x3d40634b958d2e 0x130433a4e7581da)) (q (w 0x80410385f89cef 0x102c27b8516840f 0x17e40f285ac9cf3 0x33ec1854e7b8be6) (w 0x39f6177824919f7 0x39fe027805308ed 0x116022804908ed 0x286a5c4cb890d01))) (q (q (w 0x14cc29883b10b3e 0xd745ce4e81829e 0xc032834a9d07 0x190c270867a80cb) (w 0x3a1e39b83549d0b 0x53c27084e71435 0x1f34399830a9d13 0x106c20980089d17)) (q (w 0x2b2e0a78aca9d1b 0x202a64ec14f1939 0x53c000480b829e 0x10b60a7842c8003) (w 0x1aea360c14f0d81 0x53c35f46bb829e 0x1c260a787088d7f 0x1c1a385c14f0e15)))) (q (q (q (w 0x53c0e74707829e 0x10c60a78430839f 0x333a50dc14f1435 0x53c6b84ccf829e) (w 0x340e0a78d029ae3 0x2ee23f5c14f0fd5 0x53c6ae4bb9829e 0x53e0a786e89abb)) (q (w 0x251a374c48109f9 0x14ba747c5670ae6 0x23e2191ca1b0646 0x63a748c0c901aa) (w 0x13fa749c6bf0de6 0x156c65f44ff8902 0x174c35d879a997f 0x1e6e54883d306a2))) (q (q (w 0x256274ac0f108cd 0x3a662bc8e978ace 0x153a74dc99d0535 0x3a76290819b0aba) (w 0xe5a74fc0750385 0x64c0ef4ea19aba 0x3a8e313864d0536 0x5be0b786bf0dd5)) (q (w 0x17e2375c4031711 0x15cc31b4ea58806 0x22046f388f89d4f 0x3c3d94de794ea) (w 0x3aa649e80130012 0xde2755c6c1072d 0x11ca1fac3f5069e 0x9aa756c43b0206))))) (q (q (q (q (w 0x169450d4eaf82ca 0x2e1430c86ca9d63 0x7f40fd81369d67 0x2b5e0ab8ad683fb) (w 0x2eb42974eb58aa6 0x3fc022810c975b 0x39fc02289e49d6f 0xdb423b49e581fe)) (q (w 0x740b74e7f91e6 0x1d2a0b7c26704d2 0x3da75cc3511aba 0x76c16e40f78002) (w 0x28c0634ebb83a2 0x24040c98aaa818f 0x36c60d4aab853a 0x3afe51f86949d7b))) (q (q (w 0x3aaa6e4c2c31b91 0x37422f4ec18642 0x59468a4ec3866e 0x3b1e024836a9d8b) (w 0x6e2764c5570a9d 0x2d2c1454ecb82ca 0x18b45fc4ecd8372 0x37c6b582771b4a)) (q (w 0x18f426c81169d9f 0x44c0538114822f 0x3b4e129862e9da3 0x370e5a484331b85) (w 0xa6276ac5a31435 0x45214cc2971b0a 0x2b5414b4d8581ba 0x6dc0dc818902ca)))) (q (q (q (w 0x92473081b895ab 0x1b047434e6182ca 0x14f4682853a9d0f 0x3b5e06a810a9a0b) (w 0x9ea5dec04f1779 0x4040894ed98572 0x111c00f8e749db7 0x3b7e0a188409dbb)) (q (w 0xa5a770c2531aa9 0x7ac2984ee384a6 0xc44d241e783ce 0x27cc18541eb805a) (w 0x9e406b82e093e7 0x1dc1c94ee584ea 0x18fc24b865a9dcf 0x3bae27588409dd3))) (q (q (w 0x452776c70b0f3d 0x1afc3794eef8176 0x3bce3c6852e9de3 0x142226ac4d51501) (w 0x24f2540c40309b2 0x2bcc1bc4ef59a6a 0x116c06c84cc95e7 0x159c4ab4ef788ae)) (q (w 0x255a448c6371122 0x258e4b186370abe 0xae41628ce7115d 0x75e44881ab03ae) (w 0x273a77cc0d9021d 0x167450d44fd89fa 0x26b446f4efb8b3e 0x3bf65b589a911bf)))))))) (q (q (q (q (q (q (q (w 0x1c0418582e315a9 0x75c5ee87cd0e66 0x252c4488963045e 0x1e2c151852e95ab) (w 0x2b1c56242a38d92 0x3bd277fc65b158f 0x35c63f4ef59dbe 0xb14249881b115e)) (q (w 0xc2c32d81290572 0x1f6c3e987331332 0x3c0631e82ef16d6 0x44c12980df0749) (w 0x227c02b88af022a 0x22444b181d715aa 0x34c44b5863d1296 0x3bd44b78edf127a))) (q (q (w 0x232c7758f0083af 0x3bd44b7822f03ae 0x252c698896b0b36 0x258c0d58edf127a) (w 0x30620ebc4611122 0x36644578ef50202 0x22444b181ab1296 0x227e1fe85fa874b)) (q (w 0x35c35a8eb70e51 0x4fc36a881b0fea 0x3c0426888410276 0x166c11783a51196) (w 0x36644578ef512de 0x22444b181ab1296 0x34c44b581d7125a 0xc2a0ebcedf127a)))) (q (q (q (w 0x15644ab43a58572 0x99a0ebc63703ae 0x3a2c5ee472982ca 0x206e193844a8feb) (w 0xc9c215c4970855 0x59c19685329083 0x167466585fa9123 0x232e20f8512915f)) (q (w 0x24b6383818d0d75 0xc2a49ec22f0bf5 0x8ac185494b845e 0x1bba4b1c2c712af) (w 0x1c224b5c18f039e 0xe924b7c2f305d2 0x10a456743a5845e 0x1bbe377818e95ab))) (q (q (w 0x2c820ebc1d712cd 0x1c476b496781c6 0x3cc4d688ba9643 0x3d435d49ad89b6) (w 0xc2c0d682889833 0x27a619389e89997 0x31435d4eb7958a 0x3b7e34d8adc9daf)) (q (w 0x32f61958cbd088d 0x139c23283d31a0d 0x1c343b784a89a0f 0xe5c42083549dd7) (w 0x1cde36083558e6e 0x64277ac5a70cb9 0x3c060da81b90402 0x32264f584291911))))) (q (q (q (q (w 0x1972781c0410369 0x8cc2fd4f058c82 0x2c1e1958b069e0f 0x3c26160816904dd) (w 0x30d277ac2c71de9 0x75c129829b02ae 0x12a609d84a89e17 0x2bec0d180cb0f65)) (q (w 0x94c785829b1bba 0x1c22786c939128a 0x35c51e4f0f849e 0xca41a78eaa9e23) (w 0xa9615287ae9e27 0x3aaa78ac1a30aa1 0x3060608499094a 0x126600c801d0371))) (q (q (w 0xf2e1e583d30be5 0x12960af82c104dd 0xbea78bcd671055 0x190c1cb42fb8c8a) (w 0xf4e340867f07a6 0x3c4c75c86430f5d 0x2fc21483270642 0x3c662e686809d73)) (q (w 0x594124815f1335 0x1b0439b874a9337 0x155c2eb8c489e37 0xd3c393851e9e3b) (w 0x8a411187068a3f 0x128c24b87489e3f 0xb9c17887069e43 0xa1e143830a85cf)))) (q (q (q (w 0x12a2178c6190cb5 0x3c4a254c70d0ede 0x3572383c32106a2 0x1c1c1cb846901e2) (w 0x1c3605f84290642 0x28323b7c4df1289 0xec7814f238982 0xf401c81b48077)) (q (w 0x1eba01dc03b08d2 0x55c14b4f0384c2 0x175c7644f2582b2 0x1641bf4ec98a42) (w 0x1b8c0a64f2786a2 0x3f43c04f298e12 0x2f605e80c09e57 0x14ea796c5e305f9))) (q (q (w 0x3b46454f2f8aae 0x3cc62de81829917 0x77a797c5211e5d 0x75c52a41df83ae) (w 0x171e0eb85c694ab 0x2b9a54cc1d71531 0x75c5434ae783ae 0x2ae60eb8ab8950f)) (q (w 0x28fa159c1d70565 0x75c5444a3f83ae 0x30d60eb8c349513 0x31b2480c1d71201) (w 0x75c0044c6d83ae 0x3e0eb800e8013 0x23ba009c1d70025 0x75c67548ef83ae)))))) (q (q (q (q (q (w 0x33a60eb8ce899d7 0x307a687c1d71a1d 0x75c6664c1f83ae 0x362e0eb8d8a999b) (w 0x1fa26e5c1d71b95 0x75c6de47e983ae 0x36ce0eb8db29b7b 0x3afa746c1d71d19)) (q (w 0x75c75a4ebf83ae 0x2b5e0eb8ad69d6b 0x3a8a555c1d71555 0x93c15241d783ae) (w 0xa1405180f6854b 0x3a8e00487b481ef 0x1c22799c7471e41 0x307475f4f3585d6))) (q (q (w 0x286c17b84ec9e6f 0x57413a42f79a06 0x4c3d44d03848e 0x4ec4094f398012) (w 0x3cf641c8f111e77 0x1e0279fc69b0a29 0x3c3d84f418026 0x1a327a1c0090026)) (q (w 0xf341bc468d8c46 0x15ec71543cd87a2 0x3c7514f4580f2 0x55413c4f478026) (w 0x26cc4614f4982b2 0xd603e80349e97 0x17ea7a6c5d71571 0x3d027a7c22b0b3e)))) (q (q (q (w 0xc2a7a0c009001e 0x5be133816f03c6 0x78e15d82c10e11 0x201a7a8c35108d1) (w 0x2d5c4194f538292 0x3d5e09d883a9eab 0x22ec4244f59902a 0x3cde3248f369eb7)) (q (w 0x36b272fce5f08d1 0x3d47a84f5d8d36 0x3d6e1248f5a9ebf 0x2a227b0ca9913b1) (w 0x289c7a48afb1e6e 0x166c29a4f3784a6 0x28fc57389f89ec7 0x66414d49f98606))) (q (q (w 0x3d9e09f87e49ecb 0x229a7b4c0f31055 0x1a6c7b04b0b9616 0x8dc11e81de9ec3) (w 0x3d460788f509ed7 0x25fc0e1820f15cd 0xa5c32a807102f2 0x94c43c819b0922)) (q (w 0x1954089497f91a6 0x3db64898a7500f2 0x3da7b7c46109bd 0x28fc55540f7818a) (w 0x3dc6064810e9557 0x21f44018f1110f5 0x4c00780149ee7 0x52c3f64f758012))))) (q (q (q (q (w 0x3d961298f648fdb 0x1c43f882930f6d 0x20ea7bbc06700ea 0x18427bcc833158a) (w 0x23427bdc41d0af6 0x5a41334f2b9e56 0x7f44da41698582 0x3d827bec4c10d36)) (q (w 0x4fc3fd4f7f9e5a 0x379417582889f03 0x13047bf4de58baa 0x3ce60078f389eff) (w 0x3aaa7c1c8b91225 0x94c2484f85865a 0x2d1e5a388d29f0f 0x235e248862b11ad))) (q (q (w 0x3b0215bc2b703bd 0x1bd40c74ec18652 0x3e2e27588389f13 0x7127c6c5cd0cf9) (w 0x395a7c7c19d0aba 0x171474e4e578e96 0x80c1854d199a32 0x3e462e685f48407)) (q (w 0x2fc06286bb1e41 0x235a7c9c44b088e 0x1d2c3a748d78ac6 0x3e5e1e58e869f2b) (w 0xc9c76086c11cad 0x1b047ca4e578652 0x3e6606b8b569f2b 0x19827becf7d1555)))) (q (q (q (w 0x19865c384a7059a 0x6f4473c25311cd 0x554547884e9f37 0x159c72685509f3b) (w 0x3e7e2e2854e9c9b 0x314441e8b8d1085 0x57441d82b91066 0x94c46c827707b2)) (q (w 0x3e86422882b151e 0x136441c80bb09d6 0x34c445a4fa389d6 0x211a7d3c8b31f4b) (w 0x3e8c41c88451a62 0x289a7d1c4d909d6 0x27e414b819315ce 0x2eb27d4c25312f2))) (q (q (w 0x14741a680570b36 0x153c75a81c712ea 0x244c4af8567171a 0xc0c1078b8312a6) (w 0xb3c0c98c1d052e 0x9dc57d83d915ce 0x2eb612988d91f52 0x22aa7d5ca7518e5)) (q (w 0x22cc7228fad8ace 0x3ec62b98e449f5f 0x3e745d68faf116d 0x25ec34f8d8a975b) (w 0x94c51e8fa915f6 0x13041818dca9f53 0x22d46f8869b0c92 0x2eb47d488b3116e))))))) (q (q (q (q (q (q (w 0xc0c3b74bad9f3a 0x9dc5738193052e 0xe842f4476f84a6 0x3ea63178695087e) (w 0x11845d6876f1615 0x28fa3b7c4d11f3a 0x2eb614b81c303de 0x2f261298bc91101)) (q (w 0x2f247d7cf8712b5 0x2cc3c14bc98176 0xab42918e450c5e 0x25f4621819b037a) (w 0x23645b088e705c2 0x5e41298afb04ee 0x2ec5e48d31151e 0x3ed626d88449f67))) (q (q (w 0x195461e4fb79282 0x3ea27dcc0bb04fe 0x30740cd85230d6e 0x362c75f88e70d3a) (w 0x194479b8c35147e 0x2a3c57d81791f72 0x94c46c8fb31f6e 0x134405d84610882)) (q (w 0x2c2c69a88b28d6f 0x3e8c3b786b7116e 0x220235bc0bb1f3a 0xf64630476f90c2) (w 0x19fc4a886150a66 0x64c14b82e31302 0x23647ce8a3d15ce 0x2a3c0ae825304ee)))) (q (q (q (w 0x30ec7d048618176 0x30f4473c0e90852 0x34c43c04a3d8cf2 0x14ca585c0fd01f2) (w 0x2c2a6c5c95118c2 0x30f45478179147a 0x5251ec0bb0cf2 0x3cde3d98ebf8292)) (q (w 0x218451e80fd01f2 0x1d843b3898b0fb2 0x30f40bc80e9130a 0x1adc05d8bc9151e) (w 0x239c08746b78cf2 0x3eb431948618176 0x22d451ec6a511cf 0x218635b88b310c2))) (q (q (w 0x21845e4cb5d114d 0x52445346b78d6e 0xa5c181865490c3 0x5e457381931842) (w 0x94c13f8a8f04ee 0x1054199838e9f43 0x207c0a489409f47 0x18bc059831a9f53)) (q (w 0x310c14b819b0a46 0x3ee43288c35147e 0x3e845478afb02f2 0x236605d825311b2) (w 0x236405d8fab021d 0x3e8605d8f9d0d6e 0x2ddc7d5c59b1161 0x273431c88a10af2))))) (q (q (q (q (w 0x1a7c63384a71152 0x20144598fa71f62 0x22dc7d0880510c2 0x3e7421486b711b2) (w 0x3e6c31b46b78176 0x2112430ca8f1a62 0xebc77548d989d6 0x1dbe3b78fae875f)) (q (w 0x2b827cdc8b9121d 0x207a570c63d0592 0x30ec3c14fa19a3a 0x3f41818f2b104e) (w 0x308414b80e901f2 0x2a3c57381790326 0x35c7888d2d1f3a 0x3a027d3c25304fe))) (q (q (w 0x185432185cd0b96 0x3e9e2148fa69f5f 0x3e407e88611e6d 0x2cfa430ca8f02f2) (w 0x21825f7c4eb17de 0x3d02430c76f1f4e 0x5245708ea90d4a 0xe8c1cd839f0c6a)) (q (w 0x3f406d8ae1802a 0x1adc43080a70852 0x3c92430cfa70ede 0x7640ee8f37860e) (w 0x2b82430c67910c2 0x30f421480db0196 0x218414d81570332 0x1dbc12986b70cf2)))) (q (q (q (w 0xc6c31746b79f4e 0x3e407e8651063a 0x5e4129827f0caa 0x1e0a430cf9d151e) (w 0x94c06d8109175a 0x28fa084c273014e 0x2be4568878302e6 0x29c12982970212)) (q (w 0x29c06d87b08213 0x1adc43081090336 0x390417041099f4e 0x74c0ee887919e6) (w 0x3e9c3b780fd0212 0x2a245b041098d6e 0x6643d846b784ee 0x3e1c06580db0536))) (q (q (w 0x308414d81570d6e 0x3e9c084825312fa 0x1dbe34b89d88213 0x71a430c6a51ca9) (w 0x2d3462a49d99d8e 0x22cc53288aa95c3 0x159c31941098212 0x27164e28bdc969b)) (q (w 0x8dc3fc89710e6a 0x65c4ad4b61846a 0x39565638c3e975b 0x21127c3c2c9094e) (w 0x26127cec8cf17ea 0x4247ce4df99bf2 0x3e9e2ed854e9f3b 0x215a7d8c4af10ad)))))) (q (q (q (q (q (w 0x256a7d9c4130836 0x8dc2e38fb78ac6 0x3ee629286a10bbe 0x3eee39a80750ff1) (w 0x1f240ae87a70386 0x2d865ee8b61172e 0x63c1e886f506a9 0xa4423489851ebe)) (q (w 0x1e3c39289931482 0x185429787910f0e 0x3ef619384290c32 0x128c7de8bad16c1) (w 0x3ee44b8859b16ee 0xae457382d503fe 0x195c43981ab0852 0x6ec237855296c3))) (q (q (w 0x158c55d85c71b6e 0x21cc3508fb90bae 0x30b20ddc95b0a4a 0x77c55d85f5055e) (w 0x28aa2e3c1ff044a 0x134437a85c7031e 0x26147af83d106aa 0x29043d1813108d2)) (q (w 0x124c25187251326 0x1e443c3878f1316 0x25c42cd8f630d92 0x9f40ae81730376) (w 0x211406b82ed16c2 0x233c08f81ab0852 0x3a44bc865710e6 0x4247cc890f064e)))) (q (q (q (w 0x2d8469641bb9f3a 0x23e407982ed04ae 0x42c0388067108a 0x12fc42b435581ae) (w 0x243a2e3c4f709e2 0x6ec7cc897906aa 0x3e7408488cf023e 0xd5611b81c88377)) (q (w 0x250437ac1431089 0x6ee7d081bb16c3 0x146a5d6c149103d 0x3e763538c2d8846) (w 0x184256fcadf12b5 0x256c2ed8eb51a92 0x95c06582790382 0x2b7c038806711f2))) (q (q (w 0x118454482d1046e 0x36ac4c24adf90e6 0x32cc0e34d4989b2 0x8dc03c857b1ef6) (w 0x1a9c4398a8915be 0x25e431d8bee95bf 0x2ff456f8a050ce6 0x4ec40f4adf8d4e)) (q (w 0x3cc56f84c117df 0x211416c8bee95bf 0x172c65e84a897fb 0x2cfc340861508fa) (w 0x1d9c4f5898b0fb2 0x25e427589850ec2 0x25dc2148493140a 0x5747d7447d9282))))) (q (q (q (q (w 0x9f459f82fb0d02 0x1d9c05d898b0fb2 0x13ac4c28b9f0ec2 0x13dc0ea8a208953) (w 0x12b425e88570b86 0x25e434d8a0513fa 0x149408f847d0952 0x211417680f312ee)) (q (w 0x2ff44b88941119e 0x21144bb894115be 0x11f64228143119e 0x17341488f891c39) (w 0x12a63408b050b96 0x6ee08481bb08f9 0x63c3a7871d0521 0x11f67af84690a3e))) (q (q (w 0x11f43b087470e9d 0x37e223ec63d0de2 0xbbc23e8f2109ce 0x11f624b84a30852) (w 0xd344ad8197028d 0x70a28fc873137e 0x5ec3fc8f77046a 0xa440c4813f129e)) (q (w 0x147c3b4872505da 0x11f428fc979108a 0xb3c16a824703fe 0x9f413c8c0315ce) (w 0x6ac7cc80d7121e 0x207c4a7817b10e6 0x11f6467811f094e 0xa447af83150ddd)))) (q (q (q (w 0x1f0439289930f5e 0x18f41778c3f0f9a 0x300c0ff82470a3e 0xb3c16a890f04f2) (w 0x10a47cc80d715ce 0x253c0bd88730356 0xc564678fa10572 0x23e40338f8f12b5)) (q (w 0xa4c18a8db501b6 0xc5623e894f02f6 0xc5423ec0f31089 0xc560dd8109119e) (w 0x34ea28fc2d917d1 0x147c7d046ef8d4e 0x1ebe4bb894f02f6 0x27f62d7856f0a79))) (q (q (w 0x77a510c5bd03bd 0xeec1a24adf9602 0x6ec18a87ae973f 0xc561ce85008377) (w 0x2a245358bff15bd 0x1ebe0e281c9041a 0x318a535cac70cbd 0x43c13c8ac79ad6)) (q (w 0x3e1c4034adf81ae 0x10a42308adf17d3 0x18da56fcd3511a6 0x35c5fec1150382) (w 0x22f456f8be918c7 0x34d421488d311a2 0xc9c39e878495bf 0x1df41d189a70af2)))))))))) (q (q (q (q (q (q (w 0xe7c1cd86370f02 0x35ac12b805700ea 0x29d47a48279022a 0x3e1c3ff49a781ae) (w 0x32ce2148bf517d3 0x34d45a0882f12e9 0x20be5628a410f96 0x3bca6d5c5791715)) (q (w 0x2b1441787590c2a 0x208c4ba84a70b36 0x34d421483271966 0x2fd4419482f9b56) (w 0x20be69a882f1226 0x264c4dc8e73108d 0x36d62b3895c9967 0x269c4178df98c6e))) (q (q (w 0x2fd45f48832905f 0x129c36449a78852 0x269c489882312ea 0x4ec42349a79b56) (w 0x318c4d38be99042 0x34d456f882f02ba 0x3ac2417c1bb0212 0x7fc31f86410b4e)) (q (w 0xae45738a6b16ee 0x3e1a4d3c0d704fa 0x2b945a04adf8852 0x14944668ab315cb) (w 0x25fc26c8aca9567 0x18542d388c71cb2 0x269c0ae85330a6a 0x1f4c42881bb023e)))) (q (q (q (w 0x17bc642873b07ea 0x1e3452087cb1566 0x12742148ac50eb2 0x38e446948518212) (w 0x2acc428880715be 0x1d64520878d0f96 0x2b34461849d158a 0x42421488d1117a)) (q (w 0x214641785250376 0x45a1aac57906a9 0x2fd441c8117893a 0x21444178bf51066) (w 0x159c2f18d2692ff 0x2b7e4a289391567 0x368c4d3873b07e9 0x10a41938adf093a))) (q (q (w 0x9f457382b91806 0x241a4d3c0d71e92 0x47c4d38c639666 0x71a4d3c1bb0212) (w 0x159c0cb8075046a 0x2b7c39a85230fde 0x35c7a4852515ce 0x148e4a28e39127e)) (q (w 0x18ac12a8adf03bd 0x262c3d1852304ee 0x251471c893f1ec6 0x148e19380d71e92) (w 0x257c2bc85db1a4d 0x2acc4ac4adf92ea 0x9540ef8adf1c72 0x147453582b904ee))))) (q (q (q (q (w 0x1d643c685330c2a 0x148c24e8d15158a 0x35c7a48429064e 0x261426d88328a47) (w 0x2b7e223832d1cea 0x2d0457187c713ee 0x1d8424e81230852 0x2b7c2244e759952)) (q (w 0x1854298878f1482 0x1d5c65487611cea 0x241c71c849d121a 0x5740b985231226) (w 0x10a4091897f134e 0x14940dd8109023e 0x204a291c851105e 0x14c621481171f0e))) (q (q (w 0x25fe4068149120d 0x1f2c57245318a62 0x166c3ac8a410f1a 0x38e4253893f158a) (w 0x269e19389451026 0x72403380750f6d 0x6c14184051d32 0x77c0b681ef002e)) (q (w 0x286c1cb81ff0dda 0x166c2d385a50a66 0x2ddc30a863f0c82 0xae412a825714d6) (w 0x6ac7a4827d04f2 0x1e340dd8109023e 0xfd42148ac50eb2 0xc9c24e8c850e76)))) (q (q (q (w 0x72403387828037 0x5b62bc8e391ed6 0x256403385671b89 0x9d412a816d0f0a) (w 0x29ac5a082b919e6 0x5b65628a410f96 0x14bc2cd8e990c6d 0x32c06d816d0c2a)) (q (w 0x1d643c681bb0036 0xc9c24e8429158a 0x38e416488228037 0x5b4164881c82db) (w 0x1b24299861514d6 0x1d643c6801b02ba 0xc9c4d3849d158a 0x14c44bf81bb0852))) (q (q (w 0x6e428882f0a46 0x5b603880670f01 0x1abc202cdb50c65 0x2b9c12b816d06aa) (w 0x35c43b827d04f2 0x31744c2416d8cf2 0x136450087d514f2 0x362c659878686ab)) (q (w 0x57429283550c2a 0x2b9a0b6c94302da 0xd5613e8c031566 0x2b9c0ef82551a59) (w 0x362c1a68af28a47 0x2acc0cb851d1ada 0xd540ae81730a46 0x25cc201895d0ace)))))) (q (q (q (q (w 0x35c0b6897b1c72 0x1494630891110ee 0x6c4a18b251286 0x6ec084882f10a2) (w 0x14f41de85908037 0x52c3f8416d8a7e 0x14c60a1883a86ab 0x6ec00d8e8f0c6d)) (q (w 0x169e5fa883a8037 0x1b2606b8ae704f9 0x6e0dd83d90035 0x1bb640381491185) (w 0x2032417c149102d 0x20bc49c48518292 0xee42808510934f 0x23c43378399073a))) (q (q (w 0x147c53289a69567 0x19c0e34adf9a62 0x153c7268af38426 0x148c69681970c56) (w 0x159c376852385b2 0x1bb66988461118e 0x28e65e58a3917d5 0x34b412b8d6b0f61)) (q (w 0x6c0bc89a705b2 0x326c2e18cf0964b 0x2f2e68d85328b87 0x6c56f8d311649) (w 0x5542914b258376 0x302291c56702e6 0x1e1c4c983d51ebe 0x14740508a3b0a66)))) (w 0x10a42308e4d0f66 0xa1864e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(13,76169005118242937845227572),(17,103366240837765),(26,59243416400319521383055493),(29,103374078441400680801665031),(34,122060220211335),(38,13825794191),(50,564564738657337360201624461447),(55,7674750854955835465861),(65,66498963782544987180384389),(68,8154397711225463095432),(80,461367931840117884757292202193466945284498330680691113474270838809484515875258397),(82,10404368998033204142103),(90,100067639189659),(92,118209647952019),(94,262471398990104467994314973190),(99,19949194611138482535448580),(115,954862087519248519),(123,25691666153878105062809606),(132,824251646380515380),(139,38388006895679902000422967),(140,202317723689008),(141,9224371956933029240979),(143,1491011),(146,11363649242107861958661),(149,38388006967750141495722032),(154,37887460549781589250162963966414004372),(160,10470162529),(163,631419243840446821342454792354),(167,28317776298909169624835092882556359134184931999748),(168,1144052860529205472),(169,1657386792661942313),(180,1387164214124494893),(182,76171182117838041390612644),(183,435612606965043339685143058709363996901382),(184,10773348927599370608644),(193,810742502202318980),(194,1026915284316102788),(195,1026919682362613892),(199,1324083581899038726),(200,1324087980348203014),(208,1396185707164614678),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(221,74960079298628308670521396),(231,1769972931565568044),(235,76473819180403598646591638),(239,102266259734690),(241,1819512527668027438),(243,1603336999258267693),(244,15385147558008279416877),(245,8117549285463402102917),(254,1067474069576982676),(257,115464222261428487344062511),(258,1531292599292960835),(259,1657386790648406055),(260,27808430166968156451012616),(261,128452426897000134244352014),(302,837769598330101906),(310,128150748948012475185659933),(320,1711436585126035509),(321,30528771538038851413549064),(322,67),(323,11806186453391546572823),(324,1396149973036736550),(329,125906229469331),(330,105014636109975),(332,8486358058452854882472),(337,8539203962303313949297858625216580),(338,15237452002731642806327),(339,126035017979635242799349786),(345,105015844151461),(346,881490688558824548731148017732),(347,619027450555899340452879679642),(357,138551150149807),(371,1783483730783207455),(376,1711436585126035507),(379,144295676237479092629783422816950273032236),(381,1720444882952609823),(382,1148557009174143198),(390,80273342496835),(394,1144036915261587661),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(401,3969679664935280474793129573946818688950059052),(417,1026937276964864197),(418,954875284611965060),(419,1026932878649892996),(420,1026937276696404100),(421,564564738657337360201624387716),(426,125353990062177),(429,7674777890300112208007),(434,122060220784775),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(446,1927609367239819317),(448,12101573072442572193800),(452,1139534415078768836),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(465,986377388634980484),(466,1441255792191193129),(467,119860593524899),(468,14021056788617746849869),(471,2515281263158786803703399991230492),(485,1657386792527716423),(486,1477232909882040388),(489,8276168942867201469388755357417534),(490,15237582624165011775561),(492,16711753897),(493,1724940787072729168),(495,140752589652175),(506,12101501009351378804804),(508,123314603042287727034376258),(512,3791573151829844753678697739414803464728158229),(514,1153060059783438460),(516,13577312604388260708369),(518,1117025213370474697),(533,1531292598890307652),(534,262468981064678267941168398340),(536,983027757818548728225922727940),(542,115465033918152339079282710),(543,981902380739747986),(567,122608969900183),(574,136345280765975),(575,5192923331761277002917761473871892),(581,1396185707164639254),(584,1040432131183288470),(588,1333091880732368901),(594,1387137825308483604),(596,2341885167584884719196332810495152184881023345118071144454),(610,959379434061930644),(618,551278538381069840603236832342015021039654),(623,139652338819167),(630,2555846082366163931527589801771038),(638,5192928283521582371491473115496654),(639,1144037465621504206),(655,139100368961693),(657,5132066193686798926663379485761693),(659,126035018191326966817792050),(661,1153060607526084765),(662,7464659628802952667877398832029704),(664,15301640289),(667,633901773859715322775500136596),(668,1049450876786745509),(674,1076488417469587590),(676,117110136520868),(710,195720251220004),(711,210015244607582),(712,1135039063399170220),(713,4686035998005652791334),(714,1044949476249747589),(715,1144052860663316666),(723,68913457754033520026230839),(724,13429734148748914294828),(725,13429788193594314162220),(726,307042076661112988414421516332),(737,77078356174462170833584300),(738,1144046262788087982),(739,9408956494009484419229),(745,1648379043718479918),(746,1648386740299874350),(755,1144046262788341966),(756,1080995317645164718),(757,1144046262788145326),(758,1144045712428351662),(773,9445818464106941358256),(784,139104932995241),(803,14905536733288342437946),(808,1148555905836744852),(809,1017933926738911410),(810,1143997327339405366),(816,37783433354946641343717405),(836,13221658757),(838,1153061708313157854),(858,12147892357),(859,57732886409689628006383764),(860,3791270980257251462960290220463081835398078470),(861,1787965337157812228),(862,1896066026362781716),(863,1823994134176776196),(864,1842008532686258180),(865,1603340847750471748),(866,15385147558010427047996),(867,4612100396326377136148),(868,815247201072857245),(869,562996686222671901),(870,1445717610041311280),(871,4686035998007800537158),(872,3350793),(874,14429888659),(875,140754200436905),(876,2629943),(877,30528992813381748808515604),(878,3350811),(881,3318049),(882,3350817),(884,1008928926910300366),(885,314470926191611300160465256496),(886,42041886181920302263959103472405241910),(887,9335178533710396661980),(888,3252519),(890,2031713),(893,1445681871416770568),(894,3481897),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,2150158273491421285300415744196626),(900,1819512527466643500),(901,1842030525603495980),(902,3813571723627890767800320986483685151341797397),(904,2531625),(905,13221675141),(908,14056905428455328612372),(909,2548009),(911,1400689311288770615),(914,3547447),(915,14942340130748496445506),(916,11363649245956354228265),(921,3547457),(922,13577366650332836864017),(923,3791296842547986081286291464564222625461616644),(926,37783101282021519170609160),(927,3481929),(928,3514697),(930,1026940575633997924),(931,26643038307),(932,14610298737421724516418),(933,27381235811),(934,138554573168781),(935,1878068121400131634),(936,1945622115810689074),(938,3023189),(939,8855464086055177527368),(941,32644723786275777512284196),(943,1396185707164639270),(945,1139534965237235890),(947,3514711),(949,80273342496875),(950,756685010740740136),(951,1148557009912299708),(952,13134590742770001485897),(953,1026900988382969956),(956,29319919527915765965029384),(957,3514721),(958,900800198816596040),(959,954843394345042004),(960,1134987379439861884),(961,1143994578694602878),(962,1080944183911415920),(964,15385071001765033975876),(965,3449189),(966,3481957),(973,3813600311002575922583539558529020807706984452),(974,963850593599782998),(979,3481969),(980,819735405523927094),(983,626467786025364097802358243464),(984,126453636186244),(985,1008886589873487968),(986,810728206269186100),(987,657604719426961424),(988,1535786853340037188),(989,9445872508950864896200),(990,13134568224770857803817),(991,15385039458423552778281),(993,12101519022650443767878),(994,1085494518890438791),(999,127008023060627),(1000,76472860084835697019748486),(1008,138548934582325),(1012,75264155684704446714396840),(1013,51177427936563469212387987540404125700),(1014,109960827248712),(1018,37783433377473434231472176),(1028,118209782030471),(1029,51177427936563469212387987541813526534),(1037,12544240880419607224340),(1042,118211594469559),(1043,80273342496798),(1047,15436316769),(1048,118207634505758),(1056,12544348975607361216585),(1061,1148541614467629239),(1064,109961632555080),(1066,8412530547011919970441),(1067,136354073264332),(1070,13134536697925339783204),(1072,9335178538108174434461),(1074,1540353673946349590),(1077,887309742778802308),(1078,8781695141208258961583),(1080,118210788319315),(1082,8892344050210917433480),(1088,136351724003460),(1096,13134536697925339521029),(1103,13577312604386918735920),(1111,126044094007425630628061232),(1116,13490266262),(1117,1396163716932059167),(1125,1013431976714641553),(1130,810740302977540228),(1131,8892371083905859920022),(1132,136347965448279),(1133,1950092727203282966),(1134,981901280825409620),(1135,115767265224433358701256726),(1137,4686035992508094652447),(1139,1153058405885485108),(1140,99515802632276),(1141,77380144857964065217847501),(1142,175934679687228),(1143,1148541615004549255),(1144,77380587633869427754893516),(1145,8523395679379461947524),(1146,633901773527709959895014596805),(1148,136349240836228),(1150,77380587588826834210037908),(1151,16712081637),(1152,9408663734191759048854),(1166,8301958157414907936913),(1174,17613609726801645310645872814238875652),(1182,1657386792527724585),(1189,1441214007326769193),(1195,1441214007326769197),(1201,1441220607819104301),(1203,1031445275242373253),(1204,208924121587772),(1205,32038674249289998237229062),(1207,1819524075560099884),(1214,104465887043734),(1215,123158725361736),(1216,1720444885033271358),(1217,14093884498192558907423),(1218,1540282755446382614),(1219,114860497212369227316109380),(1220,945888953394594157173219557438),(1221,3416421),(1222,3023205),(1223,108313439240333),(1224,1148536116574019782),(1225,3383639),(1226,2810185),(1227,3383607),(1228,3416445),(1229,3456788386828252150479121295447848218536230916),(1230,1071984270166614182),(1231,1153061708313116883),(1232,959359089606967336),(1233,140754200436967),(1234,8117549263472565567628),(1235,15436873884),(1236,12655038443398636167190),(1237,136348636864561),(1238,12618969115633971027999),(1239,138003474981012),(1240,9445872506202152935572),(1241,11437373172956055117855),(1242,1153061709319864540),(1243,1531274456680013844),(1244,3383679),(1245,3137917),(1246,4686035995259021262879),(1247,12617964806318856790047),(1248,4685864854623212724255),(1249,1013428127551529110),(1250,13614260143428863828028),(1251,37783433377478385121067088),(1252,1148557009912430812),(1253,120960574963893),(1254,140754200109225),(1255,77380661420845722727334094),(1256,2810197),(1257,3121473),(1258,277332120402534598015944507438),(1259,9445818456959444811977),(1260,574468863360725217921069293734),(1261,2892119),(1262,140204713124072),(1263,1148557009912389833),(1264,1008875594085826632),(1265,3449141),(1266,999917328266281095),(1267,3210003715043230998548),(1268,13134536690778379984932),(1269,3416405),(1270,2892117),(1271,8707894651363880632489),(1272,8560329705974398525606),(1273,169878707732528),(1274,1040449725517078678),(1275,3449173),(1276,631407152995754114171500994708),(1277,1013427028241260745),(1278,9335137994716478775460),(1279,999917328266346631),(1280,1720444884831944759),(1281,3137857),(1282,1148557008301686972),(1283,81919253839900),(1284,99516339634312),(1285,990909029768831124),(1286,1153054010859290825),(1287,3137905),(1288,819737051435286580),(1289,9445872508951536042172),(1290,1134989028035821620),(1291,1143996227424780340),(1292,8560329696077853819015),(1293,262470492037476332793191841836),(1294,103366241001619),(1295,120960709206164),(1296,9335119980315284979874),(1297,9445872513898734067869),(1298,1139527817807241364),(1299,103366375415956),(1300,120960709206173),(1301,1396163716931960863),(1302,3416373),(1303,9445872508950931939516),(1304,9445872508949925167261),(1305,2793781),(1306,25692699239112873404039188),(1307,25692699239113973116993556),(1308,5192923313020897940780125247914052),(1309,30528992889958886600376340),(1310,9335174021311387476020),(1311,1148522920622260386),(1312,3514709),(1313,127554691555464),(1314,1720444883154198590),(1315,116010759012502),(1316,1139534415481462938),(1317,1153060609606516829),(1318,15384967400829514850324),(1319,140752589553757),(1320,13490364549),(1321,9445872513899069612189),(1322,1153045213625245893),(1323,83021986971678),(1324,118209782243382),(1325,1153060604975915181),(1326,1391681012522254396),(1327,37783101282035264676986933),(1328,110510986133649),(1329,1212425),(1330,16711999657),(1331,14362091606),(1332,1715941285405900855),(1333,309521885785499995704404811836),(1334,1720497661725851703),(1335,1396185707164614694),(1336,34155880916661281571020838),(1337,10066501641),(1338,11342684293),(1339,8560320698775009566884),(1340,3449175),(1341,3137879),(1342,3449161),(1343,1153061709319880926),(1344,106390158108042179981795401),(1345,12101573072442572177416),(1346,122407650373614628820762655),(1347,76171182117838041390874820),(1348,1139514621721690274),(1349,1387141674270367780),(1350,940942028867029695485570416676),(1351,100617461989524),(1352,12618144956902162448454),(1353,1148557008368713906),(1354,9335097462319832735940),(1355,626467786025566783427505848452),(1356,1139514621251829917),(1357,125355601207437),(1358,13134536697924198768681),(1359,1126024165750956215),(1360,1932097572764876880),(1361,3121495),(1362,2810167),(1363,8117517755318208200851),(1364,10920927384338698674214),(1365,9408663730893022838934),(1366,1139511323186667653),(1367,7674768869354344947848),(1368,1387177408264028180),(1369,5192925808548567145361565156081878),(1370,1540282755446382662),(1371,9445818464106941382829),(1372,633901471333153050184327495884),(1373,1148555905367113890),(1374,1544764912113598486),(1375,1711436586065731629),(1376,2695465),(1377,118209782136967),(1378,12544240884268099321929),(1379,963869838073323668),(1380,8412616116498780954676),(1381,945824577910313309923049062444),(1382,8412616117598292582454),(1383,15385147574503101579341),(1384,103366375415972),(1385,6641476438213530296372),(1386,15385147574503235821645),(1387,1040433780048076967),(1388,8855337936885488721989),(1389,3547445),(1390,1153061709319749822),(1391,1139547607070482596),(1392,4686035992509906731039),(1393,37783433354950489835978772),(1394,940942028867029695485570678852),(1395,851279847053607069),(1396,114860497212360430753185852),(1397,9482747975546707083364),(1398,1157562001888608368),(1399,1130506872711053460),(1400,105015575691437),(1401,8818588598565325815943),(1402,10920981453922841731110),(1403,1139534415213011125),(1404,103366375415941),(1405,99517749108884),(1406,1481731012152557588),(1407,8117414155483744444549),(1408,9335097462319832473764),(1409,841869352861222924863956205588),(1410,1720444882952634419),(1411,12544240887016878391373),(1412,26297162157928486757777430),(1413,9187491959238963527804),(1414,139102516822173),(1415,1153061709319880894),(1416,109959686193215),(1417,17046683745),(1418,8560320698775009263749),(1419,1540278906014556182),(1420,1711436586065690677),(1421,7674638263315883761806),(1422,1711436584052031539),(1423,136904701681775),(1424,92919269867653),(1425,12080021533),(1426,569507128200278576362387316788),(1427,136904701436071),(1428,15200572027033648439366),(1429,139104932995303),(1430,16912449633),(1431,936828446616682629),(1432,11275083816),(1433,13422567496),(1434,16107044961),(1435,11474383776134128279590),(1436,12214607926),(1437,572004987136565279),(1438,1396146124611698719),(1439,1720444884831887391),(1440,14020088513050473963612),(1441,122060220833942),(1442,124258908332187),(1443,1144014369366663191),(1444,122060220833927),(1445,9932300297),(1446,140754200354985),(1447,6494042135699504857224),(1448,13490094225),(1449,936835043887792261),(1450,1135011022027194523),(1451,13490266260),(1452,14227873876),(1453,1228821),(1454,12080390196),(1455,15790975944126590918748),(1456,2031840),(1457,116558702321748),(1458,309521885785468468857410125844),(1459,139648446742625),(1460,38387896287284599256899625),(1461,1720444885033271351),(1462,14093884498192760496183),(1463,1044961022799618212),(1464,120960573808661),(1465,527407191603092719102008459281),(1466,1715922041267961924),(1467,309517654545131344502293340220),(1468,123151745278007),(1469,118211795779732),(1470,1008859098928046103),(1471,15033663584),(1472,3137893),(1473,9371972920119111884869),(1474,4612235505416387600413),(1475,12544348966810663952413),(1476,38387564232372776082063408),(1477,136905372795105),(1478,136905372786913),(1479,17047216301),(1480,1044962122512515238),(1481,1121523316177813670),(1482,1148557009912447198),(1483,309521886228262385869476298788),(1484,1135012122142802076),(1485,1013428127752904902),(1486,123709756727494),(1487,995412079304810628),(1488,1062975421308764229),(1489,38388006841633956014825492),(1490,4169450589554852831249),(1491,109413689344135),(1492,99515734925349),(1493,8486470663287281696936),(1494,16644276321),(1495,8117414164280978415764),(1496,116010624778388),(1497,16711999689),(1498,139650191056927),(1499,1396163716932083743),(1500,34714098371530974360876913147404806476809793323014),(1501,1855545176266244144),(1502,1368199),(1503,12148162693),(1504,14093884498192089145375),(1505,1607847196761096240),(1506,1153060607928934601),(1507,309517654471344368206515503124),(1508,15033860148),(1509,30528992921485734199197732),(1510,1153054010859307215),(1511,1153054010859249871),(1512,1153045213625295005),(1513,1153054010859167901),(1514,1153045214564933789),(1515,1153045214363574429),(1516,8486358058452854907048),(1517,13490167941),(1518,14020088513050473963580),(1519,1071983720075149383),(1520,1040455766186188839),(1521,1144052858179518559),(1522,1228933),(1523,16711999717),(1524,16912711804),(1526,1040435979809603759),(1527,16644276255),(1528,103366240018453),(1529,9445872513900143747260),(1530,4686035992510107934751),(1531,1044962122310688903),(1532,117112082825397),(1533,37783433377477284535599152),(1534,136900540407956),(1535,124807187701924),(1536,12101573059248096681992),(1537,124806717800596),(1538,118211795779765),(1539,1153051811836035277),(1540,1013430327111630998),(1541,38388006967749041380261936),(1542,139102651064477),(1543,8449626707038779580580),(1544,12101424440460393652241),(1545,1040432131183132807),(1546,9372026932528314458153),(1547,1080963973643952151),(1548,119989097627488584571437060),(1549,1031423832416747653),(1550,131403921899695),(1551,631425893781140035533712720034),(1552,100617462079638),(1553,1148541614467727510),(1554,117659959222405),(1555,122060489285767),(1556,25692699261640218597556232),(1557,100616455241791),(1558,1153054010859290769),(1559,131951059410985),(1560,1017928977191755954),(1561,4686035992510107738141),(1562,9408663735841026490518),(1563,8892344050210917417096),(1564,8117414159882394960005),(1565,4686035992509906411542),(1566,1144014922813980820),(1567,1711437685778513980),(1568,9335097462319832539309),(1569,104465887043719),(1570,14429905059),(1571,1139534415078768788),(1572,1071984270167023814),(1573,945856013818933400168695578686),(1574,117112082432133),(1575,14295908485),(1576,314474553079768617940953825316),(1577,1720444885033402430),(1578,1720444885033213983),(1579,77380661380303427791585442),(1580,138553901416509),(1581,1135017067729715261),(1582,1135007169977704471),(1583,1130533264211607716),(1584,9298185943824139460677),(1585,15034024008),(1586,14093884498192089202719),(1587,98966516506685),(1588,1148550411231920335),(1589,7859263343234412232836),(1590,9408924972107942928520),(1591,824251100920053800),(1592,38386863152510234679238678),(1593,824257697989820468),(1594,1914089222039158820),(1595,1391671665264181284),(1596,1720444882952609847),(1597,103366241173637),(1598,1026924081684324520),(1599,68916889132202542184505492),(1600,15385147566807594008612),(1601,1950085029682249736),(1603,1080994217999302821),(1604,15385021458870262472724),(1605,1396163717401862163),(1606,1080994217999442092),(1607,9408956492909435797708),(1608,16643514423),(1609,16644038719),(1610,1026932878649893029),(1611,990910129817165981),(1612,1139527817807437981),(1614,34897276695312468453238693811207806528288683573292),(1615,1400671166997897238),(1616,1144034165945630846),(1617,1657454962584436816),(1618,14020097521898996146236),(1619,940910600596194861120471334972),(1621,564567156693471051244407005341),(1622,9335079445721964462180),(1623,208915598639163),(1624,1148557009375576286),(1626,77380661380308928101482672),(1627,1603336998922854436),(1628,77380587498732848476881044),(1629,1603340847750348851),(1630,107606942186589563183054925),(1631,1071983720276877513),(1632,17114800369),(1633,114861087508179586625601596),(1634,108312969494662),(1635,633901773527669425846952894612),(1636,631425591586668718407550746814),(1637,792375319181330021054232731685),(1638,65894390187793823386845316),(1639,1819512527466668073),(1640,8892375605650314944687),(1641,981902380337037398),(1642,1445725307562344510),(1643,1148548762098712766),(1644,1139548711078707404),(1645,1144032512986611838),(1646,1720506457818873950),(1647,1130528863346401448),(1648,8412674679794329354372),(1649,1026937826452086931),(1650,9445872508951535780027),(1651,8412562074958963245224),(1652,8412697195593711812805),(1653,68916815457832183499653268),(1654,140204444623080),(1655,1860118046267129918),(1656,1148557009912430780),(1657,12617949347),(1658,126035128889805808591347780),(1659,1878060425020194884),(1660,1080983771162443888),(1661,2287666511357552230422),(1662,70126220951332925597876358),(1663,120410818699412),(1664,77380661434356521609445582),(1665,103366240133157),(1666,71335183677961894102401192),(1667,115465033918169381509677135),(1668,8117490733720443977873),(1669,9445881522748665798861),(1670,1144046262788169902),(1671,7859128224801036189853),(1672,1144052860529279200),(1673,9372081033455385444553),(1674,37783101282034714451451940),(1675,13134644785966536564809),(1676,76775645023141753464930473),(1678,2031645),(1679,1477290084553793604),(1680,900775456516120606),(1681,9150634525732254580777),(1682,140202431144134),(1683,1121527164670107874),(1684,1076486768202145926),(1685,119859250946199),(1687,1153045214564835529),(1688,16980582625),(1689,14130768977492731273276),(1690,17114800353),(1691,9335178533710866424028),(1692,1139534415078654100),(1693,9445872513900143747292),(1694,5192923331761425261500518847054021),(1695,1026920232789541012),(1696,1914091971422060592),(1697,115154169269927495758020628),(1698,309517654545131344501353709588),(1699,15827720793143261036564),(1700,4685909891720541560854),(1701,1179745),(1702,8892375604549394137252),(1703,100617260531847),(1704,1540298698834763798),(1705,122060220809399),(1706,8412674663849934520452),(1707,10537279621),(1708,6752265018737953939496),(1709,16980582641),(1710,15089819494550180372486),(1711,7785431311700773118084),(1712,16711983305),(1713,1035946125218201747),(1714,14429593735),(1715,12617996332616766644255),(1716,1049447026616762533),(1717,1212551),(1718,9408884439712303276198),(1719,8412530547011919970436),(1720,4605276765716465124106420426129301742576713772),(1721,8892375604550803300525),(1722,1860038328989687830),(1723,1062977070912282788),(1724,140754200436965),(1725,140204444623077),(1726,86321730297989),(1727,1121526065091354820),(1728,9187519006128649724039),(1729,139104932995301),(1730,14295302277),(1731,136905171460325),(1732,120960709206212),(1734,1031445275242807497),(1735,32644723813297375276466196),(1736,1153054010859307209),(1737,1126026915805282482),(1738,1387141674270367764),(1739,1153045214564835473),(1740,563012082606710825),(1741,120960574963845),(1742,9335137992517187502225),(1743,1878051627853299780),(1744,12147793971),(1745,15385147560759206117436),(1746,887312492832915590),(1747,8560329696078257004680),(1748,138003609215111),(1749,136905372737705),(1750,1153060607929073821),(1751,110510986133639),(1752,9408884439714182586569),(1753,1013429776953188487),(1755,9445881521099398504670),(1756,1153060607928934588),(1757,1013430876867518665),(1758,77380661434355418943291554),(1759,9445881514501254799550),(1760,9445881516150522241214),(1761,8486502191235465855176),(1763,8449545644995674964101),(1764,1387155418031472669),(1765,77380587633858430155210914),(1766,70126147096801536703266948),(1767,110512261218452),(1768,9408879933364501004454),(1769,1720444884832075831),(1770,1031441426750709908),(1771,9335178530960543547549),(1772,1544768760739938326),(1773,1950091627557437460),(1774,99517749108869),(1775,122060220711095),(1776,120960709206197),(1777,990895282651840645),(1778,110628150043578850586583093),(1779,1116993324244508818),(1780,118211594543254),(1781,36875853429412795251048468),(1782,92918800089233),(1783,1333157302144147464),(1784,1148557009912316094),(1785,140754200355017),(1786,117112082899092),(1787,28412966877252667945951263),(1788,138555176591484),(1789,140754200355045),(1790,122060489285782),(1791,1013427027905642644),(1792,122060220809351),(1793,122608030015634),(1794,15385134050509878386741),(1795,574473397570472581674774593668),(1796,1013431976714674377),(1797,1031445275242733716),(1798,1031445275242733749),(1799,120960574455955),(1800,123709488226439),(1801,1153060607123661005),(1802,125908377215123),(1803,100617462005910),(1804,9408852908469007302810),(1805,1153045214430601413),(1806,123314344747336099095494722),(1807,936859236700815493),(1808,100616455241875),(1809,136904298979549),(1810,1657386792661884945),(1811,1135039063399170237),(1812,1139548159443050557),(1813,8892375602350102446216),(1814,8560329682331811217544),(1815,70126220964835477270102149),(1816,13490110599),(1817,13490380935),(1818,13355892871),(1819,8153884266779054882836),(1820,140204444623017),(1821,1212439),(1822,188437),(1823,1067469673342738564),(1824,17114833145),(1825,16712081639),(1826,140204444549345),(1827,139104932995304),(1828,1873567272162541623),(1829,12544348973408069525524),(1830,616563963369094323334083297414),(1831,100616656552071),(1832,1148554810352263394),(1833,72544293960510362747117716),(1834,314474552637006227775882338364),(1835,4649878254950025913761825551929507552807763974),(1836,140204444623079),(1837,1391662868097286164),(1838,1945624866401779772),(1839,846821111985211654453968125974),(1840,30527590802285351592599560),(1841,1153061707440685271),(1842,1153054010859307153),(1843,1153054010859290829),(1844,1026930679424852100),(1845,64987326793604341106286724),(1846,1013427028240867476),(1847,1153060607123431581),(1848,633901773527669423098173825172),(1849,14094852773211485429791),(1851,9335178530961348853917),(1852,9445881507354093674697),(1853,61147003104704680988997221355635703874),(1854,4685743240939995267094),(1855,549710364806472495737670254724),(1856,484580867991042345405566264820243863289892),(1857,1040455223679312073),(1858,1720444884026613847),(1859,23576710133423741717233668),(1860,2576128491667288936085707345477676),(1861,209461126332464),(1862,1013429776952729733),(1863,136904835407972),(1864,136349979156614),(1865,19948973304261589440970756),(1866,12617996332616565121031),(1867,1121528264248336496),(1869,8781695141205171814550),(1870,1071983720276615337),(1871,792726454291169425),(1872,2150158272886700134584118252052486),(1873,65894058146388948185825332),(1874,13577312605487772540976),(1875,16711983273),(1876,1008926177124515936),(1877,262470492037476332790507159556),(1878,122060220588179),(1879,11363649242107862130708),(1881,562997787881807901),(1883,107606942186586264648097828),(1884,37726427255218218923819748748294928732881879736326),(1885,103915929854108),(1886,125906229543045),(1887,702641815212294241),(1888,2150158272886700121074969509773318),(1889,120960574890117),(1890,309519165702428380786294431785),(1891,963883583378350217),(1892,1148550411634647206),(1893,10920927384338698674184),(1894,6288279882367817746278278146367524),(1895,14295728309),(1896,1204360),(1897,1126024165750923445),(1898,20771479616327491572077834781940203566),(1899,119989023840511190087385094),(1900,815249400095998013),(1901,14429905032),(1902,462799306899207946952516221462738133770261),(1903,1148557008301703358),(1904,8412674664949647474820),(1905,104465887043750),(1906,9297996782198054027428),(1907,1044949476249747601),(1908,1711436585126027349),(1909,2515281263158786803703400460992540),(1910,1652879341253935148),(1911,1114133),(1912,1328598175166021636),(1914,1711436586065633325),(1915,76170591758968490735272132),(1916,14295474326),(1917,2292182188181463838263381710028846),(1918,38388006882169101574660118),(1919,309521886043794948981476966473),(1920,89471357580214822426968070),(1921,124826092322162294972129317),(1922,1711436585125773371),(1923,1657386792527724561),(1924,1387164214124453908),(1925,1148518522441531542),(1926,8264965603269557600352),(1927,14905446623357811671084),(1928,139100503318685),(1929,144294679154210597108698960016868626284550),(1930,8560329705973257527431),(1931,103369798828303529309298740),(1932,14093884491595489198127),(1933,3791296842547945516467084161223374730959044612),(1934,1148550411634647238),(1935,14610330271413866733609),(1936,119688268305299409180672066),(1937,9445872508951267451037),(1938,12752183459),(1939,12101455965657785245703),(1940,262472304688200871703243620368),(1941,9297839136966555172918),(1942,9408979015306290380975),(1943,1085497268072390852),(1944,76473302878739515617616004),(1945,309517050045359578635926356034),(1946,14905446627756328017964),(1947,1144016572215836835),(1948,981897982156128310),(1949,123155772080159),(1950,1139533863309451360),(1951,1148557008301703388),(1952,1135026966690889852),(1953,126458468614348),(1954,1085491218744901801),(1955,981897982156111924),(1956,12148039828),(1957,767590530917881425898661912607),(1958,5192928284126082183797983338430668),(1959,1657386792057962541),(1960,12617964804669790478343),(1961,100066027905078),(1962,92918665248798),(1963,15301640221),(1964,15302099044),(1965,11438125309280345579573),(1966,1148557008301703325),(1967,12617964804669790674951),(1968,77078356066364781036322973),(1969,13134644792563807584292),(1970,824258248953741447),(1971,98965710602271),(1972,810695765373911063),(1973,1085469776657326242),(1974,9371707184101596921910),(1975,139644487065687),(1976,10537320595),(1977,9334809135724735299612),(1978,981897982155915292),(1980,102767107283311600119463966),(1982,5172640914599883983376924812689556),(1983,77078356093389130800840861),(1984,138548129792031),(1985,1144007224152014920),(1986,17614319690375003757757909580850020358),(1989,1008876141962584151),(1990,14093884496544566591535),(1992,13577375657532561162287),(1993,56494725384528362084999568864028565510),(1994,8458066892318503253231961311854596),(1995,7464206541236346992488176202858500),(1997,136350784471112),(1998,1139543211977179281),(1999,628946084066479763372562038950),(2000,2031772),(2001,8301958181607116439685),(2002,1121520014353989684),(2003,8892375605650314879142),(2004,16644833436),(2005,8855247872040303894580),(2006,1121524412400869428),(2008,9150598491985956929693),(2009,1117016417277452433),(2010,136345952182359),(2011,136355616989353),(2013,911198828550472548124426281033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752872,get4 s2752872 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752872 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d4060c1450fdd 0x159c0508067038e 0x19f42e4854e8143 0x185428e89b9046b) (w 0x2845628bcb0ea6 0x10a41688a8915ae 0x5e40b9815d02aa 0x204c310893f064e)) (q (w 0x251417784610a46 0x34c42b386330d2e 0x1ecc579899c8143 0x95412b81df15ae) (w 0x5cc0aa80a104ee 0x2862b38d3102f2 0x3d3a579c1491039 0x1e1c4c58d710f46))) (q (q (w 0x154439c8d1e9797 0x14cc2cf851d1ae2 0x12541778bcb0a6a 0x136419384290936) (w 0x27b45404bcb8806 0x2f2c5f5cac513db 0xb4456b842915e6 0x15425e5c17302ba)) (q (w 0x2b5c10985e513b2 0x18ac12a8d2703be 0x2845b38bcb04ee 0x1a5c310817302aa) (w 0x118429185670c66 0x1bb4592852312fe 0x55408f84611a62 0x6ec00d8adf02e6)))) (q (q (q (w 0x127c54040a18212 0x257c40b893912b2 0xbbc0ce8234893f 0x337211ac9450f66) (w 0x8d45b38d2709b2 0x26e43bb849f0ace 0x185428e875313d6 0x10a41938a3b0896)) (q (w 0x1bb42e1897f0c42 0x32c1398d310c42 0x55405080bb01ae 0x2b7c0bc817302ba) (w 0x28608481bb0036 0x8d62308523128d 0x9ce54089db1521 0x205209ec13d1075))) (q (q (w 0x34c449b813d046a 0x6c0dd8adf0142 0x5ec52187ae8143 0x19c18e8a96827b) (w 0x5ec149813d00e2 0x6ec22080a10ae6 0x6e0dd83d90036 0x2863ae861d11b5)) (q (w 0x28e209ec0411d0d 0xc471f41bb85b2 0x20e211ac53f0a7a 0x3b52149c2ef1382) (w 0x2fd4415449f8b42 0x18e434f8523916e 0x22cc45388ab0ace 0x1ebe7d688b28ddb))))) (q (q (q (q (w 0x39442e48ea51161 0x87c10681a91a4e 0x22c246dc1c50392 0x22cc68a88ab1ca2) (w 0x236c0ce88aa92ff 0x2b4c141419d838a 0x67246dc05700ea 0x22dc459897f02ba)) (q (w 0x1d643d787a7022e 0x42444d8429158a 0x67600d849d11b6 0x147471c8fab0a5d) (w 0x22dc3ac878d033a 0x1bb424e8117158a 0x42444d88b30852 0x6c56488a91142))) (q (q (w 0x12bc25f8012833b 0x6c0ce88b48ddb 0x148e69a8522833b 0x3a942f98225093d) (w 0x22ac2698d870b92 0x1f2c1fa8509195e 0x290439f87a70eee 0x10a4223875913d6)) (q (w 0x1ebe201849d1166 0x2ec15c813718cd 0x27ac4cc89b70cc6 0x1d341e085f30f46) (w 0x35fc2e48a870b32 0xc7c4558d870a42 0x35ec45884030f5e 0x229c24e8117116e)))) (q (q (q (w 0x42444d811f0a46 0x6742b988a1116a 0x111a0cec01b1166 0x18545af43c18f72) (w 0x166c22383c11482 0x6c1ec88b28a47 0x22cc51e819d833a 0xd4425447af8036)) (q (w 0x22c420182ef0f86 0x1cfc3ec8ac50c42 0x1d943b3872513d6 0x10a44c287690ec2) (w 0x42444d811f0356 0x228445488b3033a 0x6c3d788a709b2 0x42400d889b1ed2))) (q (q (w 0xf5439c83f48953 0x22dc34b88e68c43 0x6c459819d0952 0x1ee65d988aa8953) (w 0x12a600d88b30952 0x39ea46dcd831161 0x126c24a8d870b92 0x1e9c3ba8a811156)) (q (w 0x149445987651326 0x239e45086210806 0x22dc26c8f171135 0x35fc2e48ca292ff) (w 0x1e9c18f88ab1b0e 0x22dc4bf876511ce 0x236c2018657023e 0x27743dc88a11166)))))) (q (q (q (q (q (w 0x42445984a90ae6 0x6c3d788a7033a 0x42615a84468037 0x6765ed8ed10f69) (w 0xad617789c11089 0xf3c2fa44a9919e 0x27447af43cf8bf6 0x14ca3d7c429158a)) (q (w 0x196a050c4470142 0xf0452086150f96 0x16962d2832b088e 0x10a446dcc3b1089) (w 0x25fe1a28a8691cf 0x3ec24e8cc250e25 0x13dc42b49db897e 0x35c0dd4a3d89e2))) (q (q (w 0x24fc69a89748377 0xf0619383c0952f 0x2b4e35088e712f1 0x26741f38f6b13b1) (w 0x66c24888d704b2 0x27660b58a3691af 0x3c841cb86bb1aba 0x2ad251bc4970946)) (q (w 0x139c1a78b6b14f6 0x3b407a8a3714f7 0x3a446b88cf15af 0xc9c535895b15a6) (w 0x23dc2148461121e 0x25e431e8fb710e6 0x235e00d82c50d42 0x239c569c0e91171)))) (q (q (q (w 0x1a844a788d712f2 0xc9c2148ad691af 0x1fac179820291cf 0x2b6c1378f0902d6) (w 0x293439687d30eba 0x2fc78d42038896 0x112c29783cb06a2 0x27dc3c587a708d2)) (q (w 0x1f043e387c91326 0xc9c5cb8bdd02d6 0x10a42cd8b770946 0xf2c1a8873695af) (w 0x264c52087a308d2 0x3143c3878f1316 0x18546c7852f017e 0xc9c5bb84a315ae))) (q (q (w 0x233a39bc59b0852 0x220405d884513ce 0x1e453a8113022a 0x29041be4ad7921e) (w 0x2b5a1becb87094e 0x207c16288f70e6e 0x10a400d859b06fa 0x1fe405d8dec95bf)) (q (w 0x2b5c19387350896 0x1f1c4fb82c50852 0x2c9607487c90f4e 0x2ec3d18fbb0215) (w 0xc9c2978d8f1316 0x166c162842915ae 0x3a45928b190c2a 0x10a41be881f15be))))) (q (q (q (q (w 0x2b7e4b8859b0036 0x10405f80c51f2d 0x1e9c146826908d2 0x1f243928adb1326) (w 0x10a45ee87cd0f82 0xbda020c2490b36 0x11a44c282eb0796 0x1e8c592c28b02d2)) (q (w 0x262c3928adb1326 0x14bc25187910f0e 0x9242cd842914be 0x1cdc020863f0c2a) (w 0x1e9c5924b5f858a 0x1f243928adb1326 0x92421487cd0f82 0x26141e584ec964b))) (q (q (w 0x1c544c987a708d2 0x11144f382690e1e 0x2d7c1958b250502 0x10a439b80410c7e) (w 0x106124859b058a 0xfdc1a787410f85 0x2ddc2978a370f1e 0x166c1628429064e)) (q (w 0x253c46b8ade964b 0x3a461d48d792ee 0x10a405d8843021e 0x22e456c844a96bf) (w 0x30ec3e980e913d6 0x10a45af8843167e 0x3db44114ad992ea 0x3a439b8f5496bf)))) (q (q (q (w 0x2d9e142801b021e 0x2d5c07487371225 0xa145b38b3f021e 0xb145ee87c11372) (w 0x8947c84b678036 0x286c1a98464972f 0x92c5cb87eb1d12 0x5ac1938b5f04d2)) (q (w 0x112c78484970492 0x1b1c5b282690e32 0x27dc3d38b670176 0x1f1c3e48adb1326) (w 0x2f741be87cd0f82 0xb142148ad90b36 0x363a1a9c2850036 0x1954193810f0176))) (q (q (w 0x3e0a56cca751eda 0x3a407680f5164a 0xdf44118ad90082 0x185431e89750b36) (w 0x6c214828506a6 0x1aa434f83538a06 0xbbc4e0884695b3 0x2d7e1a684649383)) (q (w 0xe441ca83dd06dd 0x235c56c8df886df 0x2d962e4855295b3 0x112c51d8f030ea5) (w 0x35ac07c877296cf 0x30c40a8a75021e 0x3c4c4844bcb8176 0x29e445c844b08ca))))))) (q (q (q (q (q (q (w 0x3a4251849713d6 0x3ac07887d30faa 0x2cfc61d89bd09d6 0x10a431e88e51076) (w 0xb1434f89531796 0x17c458c48e58036 0x23942d388c49797 0x2b644a8869f12a6)) (q (w 0x4fc3fc45a791ae 0x6fc71088f891af 0x6fe0858e4f00e2 0x1504090839d0689) (w 0x7bc0f8862b0266 0x6640e1829b03e6 0x5dc0ea80c911f2 0x15744ad41f181aa))) (q (q (w 0x256c0388e2e83e7 0x42a0f9c1f31102 0x1d446b41f183e2 0x7cc422811311cb) (w 0x32162f0836a95b3 0x215a56ccad90b4d 0x3d440b74c9b882a 0x265c51687670e56)) (q (w 0xbb405f871d0e46 0x92421489e71176 0x1ccc56d816e9947 0x278e4f187a482df) (w 0x6ac4878ca31089 0x233c16288f70a4a 0xb1456b4ca38036 0x233c12486cb103e)))) (q (q (q (w 0x2b6465183710036 0x257a365c5a712ee 0x1d2c3a84ad997ce 0x3a9c2d34ca39aba) (w 0x38b41b745a78d96 0x220407e817d0672 0xe5a0bec0790aea 0x18fc6ae873b07ea)) (q (w 0xc9c53587af1b46 0xdbe214849d0b4a 0x4f22d2c19b12b5 0x11a44c2828d07a2) (w 0x169c5b0413d8852 0x251461d88388d97 0x30fc55189848f5f 0x137c0a188491547))) (q (q (w 0x10a423087af093a 0x231472a88d289bf 0x1b1c1b789528f5f 0xb1421487af022e) (w 0x1364551436f893a 0x1a7426f47af893a 0x2a8e074801b058a 0xb1439b8b57120d)) (q (w 0x204c06a801b050a 0x1ecc49f859b06fa 0xdf600d8429126e 0x1f042be89931cbd) (w 0x1c4140831f1066 0x209c2cd85230e6e 0x10a40a1883b1086 0x1274142801b058a))))) (q (q (q (q (w 0x3a407e80f906fa 0x10449f437d9546 0x4f2020c8c3126e 0x112405f882d0492) (w 0x1f1c392899313ee 0xa0419687cd0f82 0x210c2cd87370a46 0xb1424e8143050a)) (q (w 0x50c41d84290036 0x19e41be804101d2 0x169c0748aa30d5e 0x4f6142801b0d96) (w 0x24e21bec2c509bd 0x29944af44df94ca 0x1274535863d0e6f 0x3dc35e4aa38852))) (q (q (w 0x50c61f803f0f8e 0x127416284290d9e 0x2a8c1ec8912807f 0xdf426f803f12a6) (w 0xdf600d82c504fe 0x1d3c13385290cb9 0x29aa35eca2d1332 0x71c03c890711ce)) (q (w 0x29bc145821f0312 0x1af4396871d0616 0x2514124863d05de 0xb1421488c3126e) (w 0x2ec36346cf850a 0xb1448980790222 0x30fc534803e8e9f 0xdbc3a784d90f5e)))) (q (q (q (w 0x1274142801b058a 0x1abc2bc837d0d9e 0x4f436585a70036 0xdbe2b38938807f) (w 0x124414e86871339 0xdbc49c837d8336 0x1a1e2be883286df 0x148c74b837d12b1)) (q (w 0x10a424e869d064e 0x1a1e0a186868d9f 0xdf43a7c1431079 0x14c41b786cf0d0e) (w 0x1cec3e1436f86de 0x1af41fb834f06fb 0xc9c5bb8615146e 0x9241628429164a))) (q (q (w 0x22e448346878b36 0x10407680f50d0e 0x6c4618937127e 0x373c7bc4041850a) (w 0x1f1c4fb84490176 0x10a4421859b0502 0x14c40a1849d0036 0x19e434e836f0082)) (q (w 0x1b2c2d3813d007e 0x1065d38318807f 0x169c09ecb2d1285 0x28cc6e4403f807e) (w 0x1b2c753803e86df 0x6a610681a8807f 0x136c2d3c2ed1bed 0x1a762e58a1a8d0f)))))) (q (q (q (q (q (w 0x286a35ec3e9071d 0x148a365c4a3092e 0x96c47c4523864e 0x1ebe2e58e868d9f) (w 0x3e4a46dc0e911b5 0x29e4232834f0e0e 0x1f4c3ea849713d6 0x13ac4de80eb01e2)) (q (w 0x2114078cc3b18aa 0x10a446d88b9121e 0x6c4bb82c511ee 0x4ec53a881e91b7) (w 0x256a473c881108a 0x12444ad4a3398da 0x1c403388f904b6 0x18ac6074a339466))) (q (q (w 0xd140cc829b0386 0x7c406484bf11f2 0x4ec40f8b210216 0x5dc1b888450882) (w 0x2aac56f894f11ca 0x25dc519884510e6 0x3e6c4a088db12f2 0x3d447c9419991ce)) (q (w 0x138c4f587670e1a 0x37dc38e872309d2 0x10a44f382ed1366 0x6c0f8c845058a) (w 0x1c36467897711ee 0x9241b7c36f170d 0xb143868ad691b7 0x66446788db103e)))) (q (q (q (w 0x666214801b12ee 0x2db20f8c8f703e1 0x662386cc3f1376 0x13c442b41998dea) (w 0x23960ae8e2c91b7 0x18ca473cdab0331 0xd4c74749b38ae6 0xd4e0cc803f0c72)) (q (w 0x239c1a98d350331 0x26fc55288ba86a7 0xfc1a9840491cf 0x1d3c49c43538332) (w 0xfc36b8198880b 0x28ce24e85228daf 0x210a51bc93912b2 0x10a451b4a6989b6))) (q (q (w 0x66401f8b4d18c6 0x66401f89cd0dae 0x1b5c5a689468daf 0xd4c01f81991366) (w 0xfc1a9813c807f 0x172c65e8eea807f 0x2cfc34086150c86 0x27ac4c587d9158a)) (q (w 0xbd44c287610ece 0x6fc074884509d6 0x6c21480bb0186 0x66647b803f0cae) (w 0x12440dfc62b0aa9 0x1a04074834d0b92 0x13ac17a898508ca 0x1d4c4c989b9108a))))) (q (q (q (q (w 0x15fc0cd81990896 0x243c19385250852 0x1a9c4b8869b12f2 0x12420ccc03f1282) (w 0x379a1a9cb210d9e 0x207c727835301f2 0x2d922bfc0bb0186 0x26e42328681069a)) (q (w 0x15fc22587531326 0x13ac17a895b0336 0x1a6c4bc8199108a 0xfc00d84291282) (w 0x66637a890f064e 0x1a6c15ac2b512f1 0x21122bfc941007e 0x2bf454146878d0e))) (q (q (w 0x233c343857e8d9f 0xa720ccc01b0332 0x66c74e8d190436 0x1a9c0f9857f92b6) (w 0x50c4a046d78d36 0x1b5e36b8b609367 0x66401f894f0952 0x1a1e3438940939b)) (q (w 0x233c4e689790d36 0x6c0cc894f0dae 0x23947404199807e 0x190c2e585cd0ad2) (w 0xbec340895b0c2a 0x1d9c4c587d9167e 0xbd427588f70ec2 0x1b5c56989848daf)))) (q (q (q (w 0x25c403c884509d6 0xfc35384a90daf 0x5f425448e596c2 0x23944a788b908c2) (w 0x239664f88ba82fb 0x191c29349cd89b6 0xaec39385fb088e 0xc2c45785070a0a)) (q (w 0x265c3d3872b13d6 0x141e124828b0e42 0xb941758b071435 0x28b44f581690a0e) (w 0x1a6c5b045078492 0x5f60be803f12f2 0x1c74293c8bb1089 0x5f60be81988c8f))) (q (q (w 0x3e120ccc6cd0615 0x37942f946cd8656 0xcac3c4871d0f46 0x38741fc83970b3a) (w 0xcb44ec48af8f3e 0x28de6ec898493b3 0x187430c8b670405 0x1122101c24d0d9a)) (q (w 0x25ba1d7c44b075e 0x36b440f46cd8d7e 0x29d601f801b0186 0x211409d8f5d103d) (w 0xfc46c89791547 0x215a552c94109a2 0x233a569c4ad097a 0x3ed45524ad788fa)))))))) (q (q (q (q (q (q (q (w 0x2bf609f884495bf 0x29d60be8a751281 0x4221a9c35312b5 0xfc59f863b0c2a) (w 0x10a4487832702fa 0x262c3ec8b57108a 0x26143b0876713d6 0x2202084c0bb12f2)) (q (w 0x21cc7be80f90106 0x9244724b078982 0x211442b8b07119e 0x29d408484f709e2) (w 0x6c05d80c3103e 0x4264a08adf007e 0xc9c4878f450dad 0x122c22588cf063e))) (q (q (w 0x1da43b0872513d6 0x6c2148979130a 0x1b5c551803e8daf 0x23964a08adf0212) (w 0x29d64a08bc5121d 0xc9c2258d750ea5 0x13c442b8a750852 0x5f401f88e509ee)) (q (w 0x2b7c4a081090dae 0x9246488a368213 0x2b5c72783528daf 0x3a4061881f0176) (w 0x312a1a9c01b0212 0x256c17184910c56 0x11942d2834d053a 0x112c3a989931372)))) (q (q (q (w 0x3e6c4bc8429064e 0x42456f8ad701d2 0x170442b435386a6 0x3cfc4da84f709e2) (w 0x12464398aab0982 0x25040be884517de 0xfc1a9810901d2 0x3872084c10915ae)) (q (w 0x8cc20443539aba 0x42637a81088813 0x3d82172c2e51e69 0x188c4fe45a58982) (w 0x7cc46746ef8dde 0x1a042e48e9c83e7 0x26143b387d912b6 0x38da472c8cf05ea))) (q (q (w 0x16f440f866f0186 0x25e43248aab0922 0x21cc0f9884511ca 0x75a0f9c8cf1282) (w 0x16bc69b86ef02ee 0x124633c857e83af 0x104430485d912b5 0x75c25684bd10ae)) (q (w 0x21cc248856f0b5e 0xbf42f0895a83af 0x12f442b849189ee 0x2aac2de866f095a) (w 0x3a40eb89790c92 0x250443988cf03e6 0x7ce15c813683af 0x207c0618e5b1b91))))) (q (q (q (q (w 0x1b5a2b7c4930982 0x6c55281d708fa 0xfc084894f02fa 0x1a9426f41098dea) (w 0xde201fc109007e 0x299441e417d86a2 0xfe01f81090286 0x24e20ebc7250915)) (q (w 0xff4775447d9a62 0x1d4c39c8379088e 0x15fe5a6847c89bf 0x182601f86350211) (w 0x27ac39f817d0d71 0xc9c21487610eca 0x1b5e360874a82fb 0x208a377cb4d0e9d))) (q (q (w 0x57458148e58186 0x266e0b1899a936b 0x22224fecabd08cd 0xc9c51a4aa39a62) (w 0xa944cd4aa582ca 0x1b5c3ae87530e4a 0x2b6c134826b02c6 0x205a152c2490eba)) (q (w 0x1ef236bc80d1766 0x124c22286770b32 0x6341a88b089337 0x38743bb8a809557) (w 0xd4435c8d5d13d6 0x100c310817d1522 0x300255ec3270852 0x27b42244ad780ba)))) (q (q (q (w 0x15ac4a349ed8852 0xfac56e456b8abe 0x2faa56ec6490d1e 0xc9c51c4adf8852) (w 0x15ae2af856b1156 0x2a9451cc61d1475 0xd340c48b92954b 0x264c37e8465036a)) (q (w 0x3c7a0dac70f0e2a 0x2c0e78081b90de2 0x2a960b283271549 0x28da187c30f1d81) (w 0x18c251bc4eb05fe 0x2a6c5774b078ae2 0x2c261938d8e95df 0x4da590c1f50305))) (q (q (w 0x14fc29d802b0cd2 0x28de0798a368cd3 0x27f607a818d13f9 0x286a51bc249146d) (w 0x3543344b258b9a 0x3cc429f46698672 0x1a447c4b658a76 0xce40c0853e96cf)) (q (w 0x2f160278550970f 0x1422521c0791485 0x3e7c2a84beb8eee 0x24007877c9803) (w 0xcc454a4c0f8026 0x25047918fa0952b 0x77a625cdf30dea 0x193466886770b6e)))))) (q (q (q (q (q (w 0x243a636c6730c46 0x243a625cc4b0c62 0x312e625855f0ac2 0x324635186a716c1) (w 0x312a5b3c07316cd 0x177c6de4c4b9922 0x256a2efca9905b6 0x14f2625cc4b1ab6)) (q (w 0x1d6a0f6cd0503da 0x1304502475b82ca 0x193466881de9923 0x124c3ad4c9f8c46) (w 0x192467886730b32 0xfd479386b89953 0xc9c21487411482 0x6245ef83788d73))) (q (q (w 0x333c2d58aa907f6 0xec6ae86bf0f2e 0x215c4c9873f0bb2 0x2b1425a87530eb2) (w 0x195c518899b0cee 0x207c05f80c50bde 0x1bfc2148aa50186 0x14d42cc895b0a3a)) (q (w 0x99c15d82b902d2 0xc9c3c78a9d0c3a 0x259447b86b90e2e 0x26541fa43fb82ca) (w 0x19ec56585d10f36 0xfec34c897909b2 0x2a7430e861502d2 0x1ae43ec87170f1e)))) (q (q (q (w 0xc9c47b89650bde 0x10a455280bf018a 0x154c2758b5e82d3 0x176c4bc88450ec2) (w 0x2a642ef87bf033e 0x31b435388730572 0xfee26086a710e6 0x77c1f2819f0aa9)) (q (w 0x192c326851710ae 0x16dc30185fd0c46 0x21cc51886770ce6 0x174a28bc4c10d4e) (w 0x13443418465069e 0x333c6ce896f0c8a 0x17455487f9044e 0x1e7c3798f010322))) (q (q (w 0x1f4c7938d5d0d7e 0x25e437c873b0ec2 0x2a642ef87bf03fe 0x23dc4b285ef0572) (w 0x314193816510e6 0x250426086a7017e 0x2a94061881f02d2 0xfec28b827f0852)) (q (w 0x207c0b48941064e 0x89e2148aa50186 0xc9c15c87bf0c8d 0x1c9429343fb8492) (w 0x19dc2cc87bd0f22 0x89c467824907f6 0x250426086a7064e 0x2a94061881f02d2))))) (q (q (q (q (w 0x29320b4c95b0852 0x1cfc3b089eb0802 0x356c5b042278eca 0x4dc6f188d487f7) (w 0x145e2ab895a8803 0x2b6c137815d0a7a 0x30c16184490eba 0x188c24984c1103e)) (q (w 0x16bc2148bf31426 0x14763538169129e 0x34ec31185171a09 0x253c2d784c105b6) (w 0xfec28e86a702d2 0x312c6ad88b3112a 0x16ae2ab8d768a2f 0x11fc0ae85d192b6))) (q (q (w 0x253c2d784290cce 0x11fe28e86a702d2 0x193416e81f50ba1 0x253c2d7847f1a76) (w 0x30c28e86a702d2 0xfec28b88b3103e 0x5a66258d5b112a 0x254c6de85e31531)) (q (w 0x9240b288c510c6 0xae416d826904de 0x1c044c9803a87f7 0xbbc07b447f9aba) (w 0x14760a488148a2f 0x23c22e8c5e9161d 0x19242e9c66f180e 0x25c10882448bbf)))) (q (q (q (w 0x19547b845e9813e 0x234c5ed8e330f06 0x180e58989448bfb 0x1632323c6970d4a) (w 0x20ca333c58f1702 0x50c41e81431766 0x62c35f81e28d07 0x1d7c645803b0616)) (q (w 0x265c4c986fd0e5a 0x9ac3878715145a 0x10a412489d905de 0x2ecc49c426b82ca) (w 0x18d43528683120e 0x2bd438d82888d07 0x2612175c2eb0316 0x28b44c9872d050e))) (q (q (w 0x78c1338a710e1e 0x8bc21489fd0d7e 0xa1e175824902ca 0x63428386f915e9) (w 0x134c4578d5d01ea 0x195c214828709ae 0x8bc14280bf018a 0x1bce59a893e8a0f)) (q (w 0x35043b2471b8d4a 0x38741fc84670b96 0xa142148d5d01ee 0xea1fcc49509b2) (w 0xea3cbc6f90ec2 0x1f6c3ea870114f2 0x19ec2e6869c8077 0xb0415d86150076))))))) (q (q (q (q (q (q (w 0x1e5c4c587bf0a66 0x126c24a814307f2 0xa1c1178429088a 0xa1426c81650cce) (w 0xc2a1fcc0c5017e 0xcac3df85338e5a 0x357435f839703c6 0x199e14280bf018a)) (q (w 0x3d40c68b370915 0x8bc17782eb0cce 0x19ee3268a208ccf 0x1a762dd84c90cdd) (w 0x54c2fa83ad0b59 0x6bc048808a875b 0x1d7c39086fd0416 0x78c36985cd0316))) (q (q (w 0xbbc11786bf0d76 0x25346fd89588117 0x26da048c429154a 0x2b6c4f583fb1496) (w 0x1c5a0d7c7ad0f46 0x19bc1fd84931542 0x6bc2fd859919e2 0x2a944a988150c92)) (q (w 0x100c0a4822f0852 0x246048874f1bf6 0x81c02c8ef10321 0x1bfc3d58af50372) (w 0x25b40b285070d72 0xa1405f80c512a6 0xd4a0c8c22f0806 0x3c9c1fa85090232)))) (q (q (q (w 0x1efc39d87770f46 0x10a41938ca90572 0x14c41178403050a 0x2cd43a78dfb0322) (w 0x32243d140918122 0x6465ca85c902a6 0x6e402c883f1d81 0xc2c2828265088e)) (q (w 0x1e8c399870113d6 0x172417181530f5a 0x3dba0d7cb951be2 0x64620184d10322) (w 0x2fc14281af1edd 0x29a4201822f0322 0x134426b84d309b6 0x24659884290122))) (q (q (w 0x10a45528dfb1299 0x6be1dc88f08323 0x20742608dfb0ba5 0x24fc32481910186) (w 0x254a0c8c09112ea 0x82e2148aa51bf6 0x106c39d8ad70ff9 0x192c15c8ca10f7e)) (q (w 0x146c73889531706 0x13041ef8dfb1566 0x82c05d80c31046 0x2441b88461128a) (w 0x279c462420b8322 0x178c15c883b1b7a 0x19242d2886103a2 0x2a947ab435390c6))))) (q (q (q (q (w 0x24dc1a988150852 0xd4e6fd8429154a 0x36f441c82e31e95 0x1efc2f1871d161e) (w 0x32a415c8a9905b6 0x10a449b885f064e 0xfec26085d287f7 0x2d2c4c243fb8c92)) (q (w 0x136e37c87610372 0xc9c65482b90f7e 0x10a41fd881502ca 0xd4c6fd80c30176) (w 0x82c0c8822f0122 0x218c6568dca8323 0x12f47ba4353926e 0x204c4008dcb095a))) (q (q (w 0xd4c55280c307f6 0x178c6fd86490852 0x13445ca8df10bc2 0x646048820b0322) (w 0x2a64339867b0ced 0x208c09d88488417 0xfee56e85d086a7 0x11f216ec2a905b9)) (q (w 0x2a8a0c8c0910322 0x19ba048c1910122 0x2a942984191835e 0x14166fd81af8852) (w 0x2b6c1ea84a51435 0x1416282874e8ba3 0xeb22e9cdfb126d 0x1d6456d87a7094a)))) (q (q (q (w 0x24e21d6c22f0eba 0x10a455285050ba6 0x174e1a28b648a0b 0x34c4282467b8006) (w 0x13841d683ae8a0b 0xfe456f46b989ce 0x3ae412480f687f3 0x264c0a18447130a)) (q (w 0x1ddc3ba835113d6 0xa142148a8104e6 0x2654548427389b2 0xe5c6ae83511e4e) (w 0x111424d84950c42 0x10a41fc894904e6 0xb9c1e946d3850a 0x1aec07b859f0b3a))) (q (q (w 0x11944c287bd1aba 0x264c4dc878d0f2e 0x10a43a9875913d6 0x314143832702ca) (w 0x2ca2173c0bf050a 0xf4e1a783f707aa 0x262c3df82b91335 0x10a41738ac509b6)) (q (w 0x59449d822f0176 0x3e2c3698937064e 0x14146fd86f30da6 0x89c54844db8122) (w 0x7fc6ae81e306a2 0x82c31083970e4e 0x124c222849b092a 0x1b4c1398867102e)))))) (q (q (q (q (q (w 0x255414280c30852 0x24426d86f31272 0x1384333420b8a0a 0x82e698820a844f) (w 0x80c56d812500bd 0x261401c875d0da2 0x1b3c225814b1c3a 0x10a419383d302fa)) (q (w 0x27b424a840309b2 0x17e6fd888a8073 0x21fc44788890072 0x2441058d311126) (w 0x17a01cc20b111a 0x21fc4478889157a 0xe44468d311126 0x3a8201cc0910416))) (q (q (w 0x126c24a8f2707ea 0x1641c0405f888a 0x135c2698ec10e0e 0x1dec02f84470a12) (w 0x1e943d589eb14fa 0x2fc20184290f46 0x49638d80388123 0x1e8417482f30ba1)) (q (w 0x8bc7528b890f5a 0x163a0bec40309b2 0x3a940be87a11372 0x6ba0bec4d9045e) (w 0x12540be85c91b0e 0x20f414289ed0936 0x3a141d7417d8286 0x1e844f589b907aa)))) (q (q (q (w 0x1d720d7c4290f46 0x27c22580571906 0x7b403f831f02ba 0x1fbc6bf853d1a0a) (w 0x17d471283f30b32 0x10a409181af02a6 0x24ec470822f0cae 0x286a0d7c5210ab2)) (q (w 0xf5425283211d0a 0xbcc56d8a4d1372 0x1eb43d187a105d2 0x7b611785f91712) (w 0x14fc0ae81b504dd 0x14842ac831f06ee 0xeb43e98e84836b 0xfdc0da844b149a))) (q (q (w 0x10a4552865703da 0x17d44f1826e836b 0x35fc29f859902ba 0x13841d6844b063e) (w 0x204c16181b509ce 0x23841178657035e 0x24dc29085591276 0x6be2148aa502fa)) (q (w 0x1c044f589b50361 0x11920dac7690ec2 0xd340c481b51f16 0x6bc2e4854d0a9e) (w 0x24dc11785590a42 0x2a94352864702fa 0x1a940be89390852 0x57c23f417d8c8e))))) (q (q (q (q (w 0x16b41cb87430e72 0x126c24a805f0b96 0x24413981530bf6 0xa1411786570852) (w 0x46202fc3f90806 0x136402f858f141e 0x2f0c65b405f845e 0xdd40a940918b3a)) (q (w 0x29e43d381b908ca 0x1f6c3ea87d70e02 0x8bc0488eeb1d0a 0x32dc4c6893c8123) (w 0x20e208cc59d07fa 0x1afc01d81af967e 0x6d60b2893b03c6 0x1cb43cb86cd0615))) (q (q (w 0x8bc2cf81b50f7e 0x3da0dac1651276 0x26e43cb8985167e 0x1ef43c3898b1326) (w 0x4647758643036a 0xb9c56280910b9a 0x31432b8429050e 0x59449d8285017e)) (q (w 0x30c02f83d3064e 0x3de352805f1f16 0xfdc1ea85cb1775 0x16b40f08d04836b) (w 0x54c2fa83fd0b32 0xbd428b41ed845e 0x11944c2868106a2 0x7b43d089931372)))) (q (q (q (w 0x6d414286570852 0x16476041ed845e 0x264c38084df036e 0xd340c484650ed2) (w 0x7b42e4854d0a9e 0x2fc06186570852 0x8bc0da805f050a 0x37bc5c941ed8a42)) (q (w 0x11940a9834d06ea 0x1f5c3808a790f4e 0x8bc74287db0faa 0x1d9c3ec81ae8407) (w 0x17242a6834d08ca 0x14840f686430406 0x24ec21489390ab2 0x3dc7c5805f126e))) (q (q (w 0x191c092817d00be 0x222207bc0390d4a 0x3dc01c86a51662 0x3de34b8dfa8073) (w 0x1264092cac11505 0x1c0424c40198032 0xe0c05e8743018e 0x229a05ec3270506)) (q (w 0x1a0c01c8b5d1a62 0x5f637a803982d2 0x145453a8e7911b5 0x250434d890f0982) (w 0x5f44228bef12f2 0x236c28a41af8072 0x194046831483db 0x3a441b081a300aa))))))))) (q (q (q (q (q (q (q (q (w 0x2bfa02ac077021a 0x154440806581aa 0x4fc3fc841f1196 0x19e423084410572) (w 0x15642288cf0a4a 0x152101c9f304dd 0x80c161881f0982 0x594135884505ea)) (q (w 0x243c11788f712ca 0x6bc37a894112e2 0xe40b488b3112a 0xe1c748810c8417) (w 0xf7c66c426b86c2 0x25042608a750ce6 0x1534677875284e7 0x220418f826b0896))) (q (q (w 0x9ae2ad852116ca 0x57401581f30405 0x9ac19c80d50a7e 0x156c29088b30982) (w 0x28dc17a88cf17de 0x82c4a7884509d6 0x25c4487822f0852 0x22540d786f51282)) (q (w 0x7ce01c81691166 0x80e32b84290d71 0x7ce01c81f312b5 0x15414384e7044d) (w 0x2fc06288f712ca 0x263a02ac0c3103e 0x43420080771602 0x35ac083420b826e)))) (q (q (q (w 0x2d941058881015e 0x14842ad82730cd2 0xae40988055129e 0x5a44b8889508c2) (w 0x130405d81af121e 0x30c40f817d1282 0x15601c88b303e6 0x3a5423287af0d01)) (q (w 0xc2c39589931372 0x15442284eb05ea 0x225411788f70852 0x3140b48971035e) (w 0xe445981f3017e 0x250202ac03912b6 0xb0c40f817d1922 0xe44bc88b30572))) (q (q (w 0x36f44f38f38820f 0x178c42284f709e2 0x169434e81d11e5a 0x6be34d864910e6) (w 0x372c3488add11b5 0x28143378ebb0b76 0x7ce34d864910e6 0x13dc105c5e1133d)) (q (w 0x12f412388570c5e 0x6bc0f9856f095a 0x41c0be89410d36 0x2254552894f0a42) (w 0x192421480551166 0xe44ad803912f2 0x125459286ea82fb 0x13644f683090936))))) (q (q (q (q (w 0x6be15d82c1036a 0x121c21f80c9154d 0x2dc08e843e83e7 0xebc3aa893c844f) (w 0x10fc289847907e6 0x2a7c11381310192 0x195c21484610882 0x166426088f712ca)) (q (w 0x89e40f89411cee 0x2de05b848d087d 0x1d641fe87a71279 0x2d7a135c3af1436) (w 0x17943ea855514f2 0x11e43218857167e 0x10a40ff819f04d6 0x6d447b89650cae))) (q (q (w 0x7cc113426b845e 0x16ec13581df153e 0x110473b85990b7a 0x8bc0da887308c2) (w 0x207c4a085210982 0x395c1308b0283e7 0x119474a80eb06e6 0x27ac53c844b130a)) (q (w 0x1f6c3e987d50e02 0x21140f9863b167e 0xb0c15c81b5129e 0x5f40d782bb0582) (w 0x8bc02a8429154a 0x22cc0b48971112a 0x9fc01c896511ee 0xff4608814c81d7)))) (q (q (q (w 0x3a2439f86e30642 0xebc2e6875903c6 0x195c27584e10406 0xaec16082c3036a) (w 0x8bc2148aa5035e 0x395c3218e4883e7 0x3b4152844b075e 0x92417789fd18e2)) (q (w 0x6d432b80eb119e 0x10a455281af0586 0x1540be81f3045e 0x22cc44a816912e2) (w 0x256c01c896511ee 0x2c1413440eb8072 0x1cac39689b9145a 0x8bc64981af8616))) (q (q (w 0x22540be80eb12e2 0x236401c81691166 0x9a2075c03902fa 0x5f612482ef13e6) (w 0x50c4a0869b198d 0x207c05d8525108a 0x32444d941f38186 0x13447bf4203908a)) (q (w 0x259428382871282 0x2fc062887311ee 0x89e4bc80c3103e 0x78c59f803b0d7d) (w 0x24477585cd0c86 0x13ac1738ac50232 0x195c214894f108a 0x2fc06288f712ca)))))) (q (q (q (q (q (w 0x17c11781b504ca 0x246061889512e2 0x137a08cc06111f1 0xc841a88f511326) (w 0x11e40f18a1b0d7e 0x96c0ef812103fe 0x10a433a862f0b7a 0xaec16082b90cae)) (q (w 0x110423080b7168a 0x1f4c01d8f9484c3 0x2114130863b167e 0x10a404885250a42) (w 0x31443988f712ca 0x6d41328263017e 0x130415c8131045e 0x22544b8805f1282))) (q (q (w 0xee061881f0176 0x22c048c0f51555 0x8bc0da8429146e 0x233c01d895a8117) (w 0x98c13281070116 0x225402a88f712ca 0x2fc062816912e2 0xee01c88b301d6)) (q (w 0x1a544ce846f053d 0x28fc2f1819f1ada 0x253c0f982db1532 0x30c40f88730b0e) (w 0x3b1c086408b8c92 0x1a540a383e508de 0x2a6451f85e3033e 0x80c32482db05a6)))) (q (q (q (w 0x21cc230808b0a42 0x30c40f80bb06e2 0x13c434e88568117 0x1a1c34d8f7f09ee) (w 0x22544398227129e 0x1924061881f12e2 0x3ac4bc808b119e 0xe40b488b300aa)) (q (w 0x1c22045c03912b6 0x1afc2e6826702be 0x3a5417d8681160a 0x1cb44c989b9145a) (w 0x13ac17a830b0e56 0x31405f8845045e 0x259447b889512e2 0x22c0b4803b0852))) (q (q (w 0xee01c88b301d6 0x10b2045c2531d79 0xa1406341078626 0x7ce2c4849e818f) (w 0x1ada101c5891df5 0x163474042279e92 0x98e16c8a1c84c3 0x131c13b862d08b1)) (q (w 0x2432135c2d901ca 0x9ce595897513be 0x1e0c0e883071885 0x2ab463e8c1f19ce) (w 0xa1e16c8cf304c6 0x27743c18ba71b01 0x2ab413182870ab2 0x39041a9428784a6))))) (q (q (q (q (w 0x37ca143c039050e 0x2ecc48942a58d4a 0x33c40fc85c285a7 0x241c42882d90a3e) (w 0x17bc34b86330aca 0x9ce16982731a6a 0x3de13980f705a5 0x34c44a289ad1091)) (q (w 0x1d743a987251326 0xdc42148b830896 0x39045f388d301ee 0x9ce0a4880281ef) (w 0x3de01c828701ed 0x3de07b8e4112bd 0xa1e78881490dad 0xe41438d311e79))) (q (q (w 0xb4e5d988bc850f 0xb9e0a58b510fcd 0x20ea17dc2d3118d 0x2cec41e43079676) (w 0xa1c17d8bb30613 0x2cec419431581ee 0x3dc14382fb06e7 0x2cec4144287862a)) (q (w 0xc56579893e85f7 0xdde0a481430ffd 0xe067888b7f1e22 0xe041d6cb391185) (w 0x15ac72343af9a62 0x97c21482d901ae 0x2cac4d383d38d46 0x387402d86c087ab)))) (q (q (q (w 0xfd61938adf0d9e 0x35221fccb3b1085 0x1c0476644019c76 0x24dc40d875d0e4a) (w 0x91c1fc822f0802 0x35c28f827702ba 0xf54177842905b2 0x10a41fa442d875e)) (q (w 0x3d4076858b0a3a 0xbbc26c8d490dd6 0x2c221fac22f036a 0x173430a86430406) (w 0x1d4c4dc86810cfe 0x16c75544459036 0x1f0c614846f87fa 0x206c3ac873f064e))) (q (q (w 0x284681828a88ff 0x1114270847f08c6 0x3d7c15c82bd0252 0x264c3c6830b1916) (w 0x1d4c3ac87330e4a 0x204c193881b0eba 0x6d41fa893b126e 0x10a42168315045e)) (q (w 0xebc1ea82ef050a 0x136458f86ea8143 0x4a6421822f1072 0xf5459d82ef0142) (w 0x34c41d78309075e 0x22240a48f728143 0xaf42818aa2857b 0x28417d80a104be))))))) (q (q (q (q (q (q (w 0x28601c80f7050e 0xfe34b896d007d 0x182207bc6a50c65 0x29944aa428792da) (w 0x5f2050c0a10c12 0x42407542bd8586 0x2eb2075c0a112ca 0x1a41c943af9e22)) (q (w 0x233c7888fa087ab 0xad21fac0eb0142 0x2215ac3f50142 0x8221fac4150816) (w 0xdfa104c3fd00b6 0x1bd21bfc37908de 0x3bb42ea442d8142 0x19245298fa0888b))) (q (q (w 0xad421689410d36 0x43a050c0a101d6 0xf7c0f640eb9d22 0xad627b8d2e83db) (w 0x243c53a81ed15a6 0x21220f6c9410d36 0xa4c461442d939a 0x94c69f4293928a)) (q (w 0x358405080bb0072 0x11fe5d9895e88df 0x2ec23f840105cd 0xb9e23780a10526) (w 0xe2200c7bf0df1 0x91c21643818702 0x52441182d904ee 0x10b605d88d3168e)))) (q (q (q (w 0x31c484832d0375 0x97c214812307a6 0x20bc07a8d830d46 0x231a0ddcb2b118e) (w 0x6ee59581bb1a92 0x124c3bc8403182d 0x189c0c281f90cea 0x9dc00b832900b6)) (q (w 0x48c16c851f018e 0xcb607a825f0176 0x52405e805b018d 0x14741178403050a) (w 0x8bc5c481b50b16 0x97c19683150806 0x13641778c7101ea 0x2f60dd8b3906e6))) (q (q (w 0x2f4063c2fb10f9 0x20cc0948308817b 0x31c59c82ef1676 0xa4c21681bb017a) (w 0x28417380390702 0x5a402f89708073 0x225405088b300aa 0x1541d784a880ab)) (q (w 0xe601c894112f2 0x4940dc40559c82 0x15602a86f480bf 0xe402a8e411281) (w 0x19340fc81348073 0x15629586771972 0x22da05ecd310071 0x30c40b40c791ca))))) (q (q (q (q (w 0x4a61548304824b 0xb6426080551445 0x4dc5778e7680ab 0x1a9c16c84c11ca6) (w 0x2154088405580aa 0x5a6101852e826b 0xe43248a5317dd 0x6ee05e803b108a)) (q (w 0x2cec4678f1117dd 0x2f442281bb12f2 0x3c4425441bb8076 0xe40dd869b12f2) (w 0x2f47d0803b017a 0x23bc0098ea28073 0x2d5c01c403b89e2 0x15fa050c0a10176))) (q (q (w 0x182201fc03f0dde 0xe205ecb4d12aa 0x2f401c403f807e 0x2860508c62817b) (w 0x136420183db0b1d 0x16242c5893b12c2 0xfc01c80a10c12 0xfe69880bd0d46)) (q (w 0x28611582250e15 0xfc4b281090071 0xe141da83448073 0x2f6074848a807f) (w 0x21ca084c2470341 0x1faa0ddc5611c8e 0x5ae784826f02d6 0xa4e06884371449)))) (q (q (q (w 0x3542017c02f08bd 0x77a173cb3f09d6 0x1dc43a4420f841e 0xbee2338431085e) (w 0x5f2184c2490a4d 0x26c2115c2c10456 0x131c512845f11ea 0x3c0098316862b)) (q (w 0xcb61a0833b074e 0x33a4009831b08b9 0xdce1d3800f0012 0xc46188831308c9) (w 0x1cb44c9898b05f5 0x57c0a742fb8e56 0x37ec47e414f82ca 0xe9c18c415f8d4a))) (q (q (w 0xcdc1978437086a 0xe5422c835906c2 0xc6a189c5650726 0x10dc2a88bf702ae) (w 0x117c01383870c52 0xc4e2b2831308b2 0xcb20afcb2b02bd 0x9240a74381886a)) (q (w 0x119a0a7c27f023e 0x621c2c4e1085e 0x3647d04019803e 0x2cbc1f68512803f) (w 0xb41a08e8d06e6 0x116421a845f067a 0xcb41f5851286e7 0xe0c2c3855507e6)))))) (q (q (q (q (q (w 0x43402b8bf70092 0xc7c1b880fd0346 0xb44d2438788be 0x17243d58152875f) (w 0x1fe42aa8741080e 0x68c0308049070e 0x220447c8895021a 0x207c1d78de70c52)) (q (w 0x117c22c8437086a 0x209a1e9c9710972 0x353c09d811500e2 0xfae09d882687b7) (w 0xfb611782330fc5 0xc2c3978a7d070d 0x23e40d1829f05c6 0x25c444a822f1102))) (q (q (w 0xf4c16183db0d12 0x18b43148437086a 0xe1e25c845908be 0x25021e9c0590d7d) (w 0x36ba1c3c01f070e 0x21cc48787d101fa 0xc521edc387003e 0x241c5bf84c71c16)) (q (w 0x7c1c383db0d62 0x9246ed401f9166 0x1f6c7398844862b 0xc5616183150ed2) (w 0x207a1c3c4250a25 0x3644bc88cf062a 0x7c08783158176 0x1d9c23343db9166)))) (q (q (q (w 0xc24422872309d6 0x311c2138979119e 0xf6c074801f062a 0xe2200fc9411166) (w 0x4c1d3831b062e 0x1eec20c800f0012 0x12e4506851b07be 0x7e00f83098d4e)) (q (w 0xc563df8b7104dd 0xe2200fc01f1281 0x384c31283db868e 0x3742ac851b1566) (w 0x3dc25c86a5054a 0x21aa0afcb2b02be 0x117c0878cff075e 0x36426381310526))) (q (q (w 0x217c15c82c31026 0x6e4388826e875f 0x44c08780570176 0x5c17d830a885b) (w 0x20e43d982f509d6 0x10b407480fd01f2 0x8bc0b281b5075e 0x15644838aa3126e)) (q (w 0xa1431b8bb30ace 0xbee595893f1276 0x184027c04f0219 0x394c1b380871726) (w 0x375c3d98ea903fa 0x33fc312802d077e 0x4dc586829308be 0x204c06c84c70262))))) (q (q (q (q (w 0x21e59582b90586 0xbec4618b7d1cf9 0x2994444822f010e 0x229c4a28b2b127e) (w 0x7e230801f02be 0x532043c0371015 0x7c49042938dca 0x16645d042fb8072)) (q (w 0x10be4f98728875f 0x7c48b8d3105f5 0x92439442fb8072 0x1196066878488bb) (w 0x11be4598e6f1759 0x11fe2db81ef0c1d 0x219a243c1d115e1 0x36da246c15b1ca2))) (q (q (w 0x366c1ed449589e2 0xf842a643db8972 0x12e42ef815e8937 0x384c31283da82bf) (w 0x14da1edc4b90322 0xe9c18d449f8972 0x11ae268846a874f 0x3cc4d488df0879)) (q (w 0x87c04e44a585fe 0x8e611c81de89af 0x286a26dc077071d 0x1612111c2230452) (w 0x5742a085430a42 0x17ec0dc831f0b32 0xdc4118805d1822 0x119606e846489bf)))) (q (q (q (w 0x5540ab8e9f0f6d 0x14160088007001a 0x29da283c0ed1831 0x2418d45098aea) (w 0x12e41ed851a8a2f 0x147606e8dcc87b7 0x205c293c13b1079 0x14de1fe8a848a57)) (q (w 0x150e3df8e290f79 0x9ea2b5cbf70219 0x3b8a2b7c675190e 0x18dc5b0457f8336) (w 0x160c6ad85808b0f 0xc242c045838b0e 0x3de2c1895b01ee 0x3da2c1c6a512b5))) (q (q (w 0x161e5b086a31346 0x100c117852d1505 0x14b63d3873f0dfa 0x32522c4c63516c1) (w 0x9dc3168bf91bea 0x15222c7c0df04fa 0x272c22f862d1ad2 0x37c2c782d70cda)) (q (w 0x1a5c07b8637003e 0x21f216bcb610b12 0x15ba2c7c89905de 0x18943168dd7077a) (w 0x39416c8c9908be 0x298c296456f898e 0x38ec26c84670eca 0x2c3459a84270a62)))))))) (q (q (q (q (q (q (w 0x2f84752459f81b2 0x1cec3d18aa906f2 0x150a2d2c4030df2 0x22dc11785a51316) (w 0xc7c2cf8aed15d6 0x2c3422f86250c52 0x195c26380d90ade 0x3dc59883770d2e)) (q (w 0x2d842c4858705ae 0x57a16bc2d71666 0x3dc23086a51346 0xf6c16b415f85ae) (w 0x150c18482d68a87 0x129627584a48a87 0x57c06f80551f41 0x150c34d801f05ae))) (q (q (w 0x7e07b82d70a06 0x11c202ac32719e9 0x187c51d40f789ea 0xb5e0b283270db6) (w 0x31222a1c43308e1 0x2c8c40245878bb2 0x167e0c5892c8b13 0x16b64a186a912e5)) (q (w 0x26e43e68bcb0cf9 0x9a40be870f15b6 0x99a2dec63d0492 0x9243928adb029e) (w 0x117c28e8456829f 0x170e09d881c8a3b 0x329a1d8c3b10b51 0x174632b8c551376)))) (q (q (q (w 0x6922efc59b0be9 0x17e62a7854d00a6 0x28d2310c4eb1acd 0x34020b1c1630652) (w 0x12b428a43298d36 0x228c01c88a48c8f 0x19a61ab84708ccf 0x19a2337cc771d5d)) (q (w 0x13cc697466989e6 0x334c01c88dc8cef 0x1a1e31485548d07 0x13cc6cb469d88e2) (w 0x1ae627786468d6f 0x137626e85cb0d01 0x1aee2f083630a99 0x1b0616382bf1d11))) (q (q (w 0x3b7a172c2e519f5 0x15642a646cd89ea 0x1dc45046cf8a42 0x14c76446d18fca) (w 0xc6c23840539e3a 0x19f43c146d38632 0x1fd236bc5c90bae 0xa02371c2ef0c7a)) (q (w 0xfcc4cc85110926 0x1b9618581990e5a 0x18c4238857d0a89 0xb8c34886930c4a) (w 0x1e0c27a869f0dca 0x209a2a2c59b0dc6 0x101c26f46e58286 0x17342e5820289bf))))) (q (q (q (q (w 0xbd432186450d02 0x18d2377cb3f09d6 0x281c13b46ff8d52 0x1c1e12f82b90592) (w 0x24945f385d11069 0x1c1c37f891f1a6a 0x246c1298d311246 0xa6c5de88e88ba3)) (q (w 0x174448a8101187a 0x245a2e8c2531a6a 0x17462e8870796b2 0x1c1a388c5590a7d) (w 0x2994442471b9a6a 0x248c5f389191b32 0x228c5ac89171a62 0x2e3438345d18ba2))) (q (q (w 0x69a2e8c5d1123e 0x18fc0f941a7977a 0xb1418541f38c82 0x17462e8891a8c83) (w 0x1c1e0ab815b0aa1 0x30944d28e6908bd 0x2cc21984350976 0x1d0609d88048e5f)) (q (w 0x3b923a1c3310b21 0x7740aa815903a6 0x445d987b08eab 0x217a3b8c00d000e) (w 0x4411985450296 0x1516162800d000e 0xc2c1768a570225 0x87c2fa87ad0e66)))) (q (q (q (w 0x15143db850500ea 0x31143d484610b36 0xb14008800d000e 0x141475388628a0b) (w 0x15165f387b08a0b 0x1db43bacd9910c6 0x4400680070a0a 0x1e12282ce4110ee)) (q (w 0x340038505091a 0x443ba45058022 0x153a3bac00d000e 0x1dd442688670ace) (w 0x14142e48cc110de 0x39043aa88770f6a 0x34003815b02ae 0x15640b645058022))) (q (q (w 0x74c32b8d9910c6 0x5b6437815b02aa 0x217c4338b8d1801 0x56c0ab88270286) (w 0x1c008850503b2 0x7474941d3801a 0x6b4100803d0146 0xc2c2458a8b04d2)) (q (w 0x1f6c399872515b6 0xbbc12485930dae 0x214c00680070022 0x217c43382c50c7a) (w 0x4452c87a8803b 0x1db201ec00d000e 0x219c2af856702da 0x6b600680070022)))))) (q (q (q (w 0x74c0d68755109d 0x52442f41ad8cae 0x4428f8d31002a 0x74e0aa800d000e) (w 0x3400380110a89 0x16742cf84d48403 0x14d400c80bf0c2a 0x28b44c58eaf153a)) (q (w 0x303442c83270b4a 0xb040f182bb1002 0x594175842f0292 0x219c2b3876d045e) (w 0x217c43782010ee6 0x56c6988d5b0c6e 0x21e4177886910a6 0x1df40e987b50492))) (q (q (w 0xf40088007001a 0x1dc428281ad10ee 0x4479b87a88033 0x7740ec800d000e) (w 0x1d5401c88e8807b 0x554006815904f2 0x720acc01910b6 0x21e40dd8877171a)) (q (w 0x21cc2af854f091a 0xdac433815702b6 0xf42a8854f0bb2 0x55c433848d0abe) (w 0x5643da801902b6 0x44003800d10e6 0x3b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16711868579),(13,761166616981053492),(14,1974435),(15,9335079439123485098071),(17,103366240837765),(23,990909029164556421),(26,59243416400319521383055493),(28,16979255381),(29,77077323039681759478710324),(31,954878033323925636),(32,7342628397935618048132),(34,122060220211335),(38,13825794191),(39,91819154145415),(41,1148550411634647175),(42,126035128889805808591347785),(47,279803768023152502811975254024),(50,990895282651799685),(55,7674750854955835465861),(65,66498963782544987180384389),(67,51178016225478991900676069276831260692),(68,8154397711225463095432),(69,125906363785349),(72,26297162171439285639913479),(80,1842034377115516977),(82,10404368998033204142103),(90,100067639189659),(91,117661972979867),(92,118209647952019),(94,1396198906136027189),(96,123154966773789),(99,9371756723147742289941),(115,954862087519248519),(117,136349979164806),(120,172884213733421723996520405304915253436447),(123,1148541614467727558),(131,32039670540121858879045636),(132,1396214299298816022),(139,38388006895679902000422967),(140,1116972981668618372),(141,9224371956933029240979),(143,1491011),(146,1035913681906868245),(148,105016045519022),(149,38388006967750141495722032),(154,8412530547011919986836),(158,16913268860),(160,10470162529),(163,631419243840446821342454792354),(167,589386673542727774707744133008072867201028),(168,1144052860529205472),(169,1657386792661942313),(172,16711590051),(175,76473745596111829108850775),(177,210474592351280099663320088581),(180,59152937974807478921969945592753242158),(181,6247244631740855176926266120110086),(182,75264487748587179219525673),(183,71946493676245762537683182017566621702),(184,10773348927599370608644),(190,4685743240939995267092),(193,810742502202318980),(194,1026915284316102788),(195,1026919682362613892),(199,1324083581899038726),(200,77380587633869427754893521),(204,4169450593402741030960),(206,7416401851884957122612),(208,1396185707164614678),(210,819750800968704134),(211,126455515512999),(212,1035927981732978822),(215,38386863039906499495591956),(218,4685981949314176983088),(223,1071983718196207782),(231,1769972931565568044),(235,1950128461331210262),(239,102266259734690),(241,1819512527668027438),(243,1603336999258267693),(244,15385147558008279416877),(245,8117549285463402102917),(246,1148557009844174920),(248,614056042328513177039824937013),(249,37783470270965980770877486),(254,1067474069576982676),(257,279807395833728110513388732462),(258,1531292599292960835),(259,1657386790648406055),(260,2292140091872566547532887208828933),(261,9445881510652762808527),(263,860289795288826018),(273,2292174755704676234238832587186217),(275,7047471485557815869588),(277,4685981931720245878804),(282,70126147164364328548991125),(284,8892168410377017901201),(302,837769598330101906),(304,59152937974807478921969944492704645156),(305,139100368904339),(309,139102516584605),(310,128150748948012475185659933),(313,92369446510632),(320,1711436585126035509),(321,30528771538038851413549064),(322,67),(323,1144007222541082709),(324,1396149973036736550),(329,1842025026166161424),(330,105014636109975),(332,8486358058452854882472),(337,8539203962303313949297858625216580),(338,1139547610426384585),(339,126035017979635242799349786),(345,105015844151461),(346,1153061707440578761),(347,619027450555899340452879679642),(350,4685720721842011086868),(357,138551150149807),(361,1121523313022664758),(363,30528992889953937791459348),(366,860291444757594268),(370,1000287590490664064107285938198),(371,14094852773211485233174),(373,4169419054460850004009),(376,1711436585126035507),(379,144295676237479092629783422816950273032236),(381,9372085527155850346583),(382,1148557009174143198),(387,8412287309745652146231),(388,139104395993301),(390,80273342496835),(391,262470492295739760873408970758),(392,188022797295683),(393,75264155657681749908463764),(394,8458527442285725207711897794977828),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(401,3969679664935280474793129573946818688950059052),(404,77078356133924276428062926),(406,1031444175731146949),(417,1026937276964864197),(418,954875284611965060),(419,1026932878649892996),(420,1026937276696404100),(421,564564738657337360201624387716),(425,17046929534),(426,125353990062177),(429,7674777890300112208007),(434,122060220784775),(437,963883583378350214),(438,1035941177416278150),(439,4612068869479248314397),(441,68010194880092005005926533),(443,1278049),(446,15348145979623324852294),(447,3657476037802967013552518815928230494878187526),(448,1031441426817859781),(450,1540300897656692758),(451,594279229125681128751108784272),(452,1139534415078768836),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(465,986377388634980484),(466,1441255792191193129),(467,65894242622850078675615876),(468,14021056788617746849869),(470,15033876534),(471,1031448570488528965),(472,13429734148748914237484),(480,32644723813301223768604745),(485,1657386792527716423),(486,1477232909882040388),(487,1657386792527716400),(489,122406432757876082136391684),(490,1044949476249747591),(492,16711753897),(493,77380587588826834210037960),(495,140752589652175),(501,80273342496797),(502,92368641335345),(506,1013429776953188485),(508,8855009174111751151671),(509,77380661434356521609183406),(512,10957820880733260390441),(514,1884384),(516,1657386792527863825),(518,1117025213370474697),(533,1531292598890307652),(534,5534293467230787412004),(535,30527664611779644701933609),(536,983027757818548728225922727940),(542,115465033918152339079282710),(543,981902380739747986),(546,38085258972469627871150124),(558,11363649245956488470569),(562,1080981018557595760),(565,1540353673946251286),(567,9445872512798751989812),(574,139104932905056),(575,77380587593335930254500013),(579,12819284141),(581,1396185707164639254),(584,1148557009845231823),(586,77380661420846272550281435),(588,1333091880732368901),(589,8560329705973995921606),(591,77380587629359780612186260),(594,69824827285535),(596,1116992771669549141),(610,959379434061930644),(619,936828446616649777),(621,936859236700815505),(622,14093884491595690663998),(623,500950148459655933253255014664144809173009),(630,2555846082366163931527589801771038),(638,5192928283521582371491473115496654),(639,1144037465621504206),(643,14647106643980540108804),(644,8449626716386238996644),(651,65894242622850079749456006),(654,70126147137343280272277672),(655,139100368961693),(657,37783101282031965672456265),(659,1884189),(661,1884316),(662,128452537753131901748846600),(664,15301640289),(665,228702579818544),(667,8214655695967844510660144619077663),(668,1049450876786745509),(673,122060220833990),(676,117110136520868),(693,8560329705970036015239),(695,9335133490566223274141),(703,1040435979809628329),(705,141304224596193),(707,8892375605650516467910),(708,12080873524),(710,195720251220004),(711,1144014372185038888),(712,1135039063399170220),(714,1044949476249747589),(715,1144052860663316666),(719,2150098843603716459575852614696964),(723,3468379745757912539167),(724,13429734148748914294828),(725,1085497268072390820),(726,9482761497890326970464),(734,314474553079592963810383011860),(737,131951865233439),(738,1144046262788087982),(739,9408956494009484419229),(744,136903426236500),(745,42041541452770861791971978035911262340),(746,1648386740299874350),(751,13577366650333441073200),(755,1144046262788341966),(756,72543223797123918272233608),(757,1144046262788145326),(758,1144045712428351662),(764,71939646596776408078729384),(766,1144024816807821366),(769,17047486590),(772,92915846799445),(773,9445818464106941358256),(784,12618144951404469870623),(800,1441220604396478512),(803,1153060607929073883),(808,1148555905836744852),(809,1017933926738911410),(810,1143997327339405366),(816,37783433354946641343717405),(819,1139528367697461300),(820,1013428127752904905),(823,267425577478387965482737369108),(827,1153045214095073481),(829,42041541452770861791971978035911262343),(833,9335034403677772824780),(835,1071983719068778662),(836,13221658757),(838,1153061708313157854),(846,8781690632659889864870),(858,12147892357),(859,1153045214095073425),(860,1153060607929049303),(861,9408884439714182652111),(862,7674777890300112265352),(863,1823994134176776196),(864,2576175536713622981926657091674158),(865,1603340847750471748),(866,15385147558010427047996),(867,4612100396326377136148),(868,815247201072857245),(869,2535563671855448907461402672087084),(870,1148557008301646014),(871,1121527164602982598),(872,810723254305456144),(873,8191322731717166416004),(874,14429888659),(876,2629943),(877,30528992813381748808515604),(878,3350811),(881,38388006967745190941876272),(882,80273342496865),(884,1008928926910300366),(885,314470926191611300160465256496),(886,1013431426018943123),(887,945824577578258403048146092063),(888,3252519),(889,16107962480),(890,2031713),(893,1445681871416770568),(894,3481897),(895,16712081633),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,127558852591779),(900,1819512527466643500),(901,1842030525603495980),(902,38388006895682650913603639),(904,9187519006130528878756),(905,13221675141),(908,14056905428455328612372),(909,140204444385364),(911,1400689311288770615),(914,3547447),(915,14942340130748496445506),(916,11363649245956354228265),(919,4624946527033344599081778452553876),(921,3547457),(922,13577366650332836864017),(923,139654688219262),(926,37783101282021519170609160),(927,3481929),(928,98966515908639),(929,76171182140356037849948332),(930,1026940575633997924),(931,26643038307),(932,14610298737421724516418),(933,27381235811),(934,138554573168781),(935,1884257),(936,1945622115810689074),(939,8855464086055177527368),(941,267425577257171169380632272937),(943,1396185707164639270),(945,1139534965237235890),(947,3514711),(949,80273342496875),(950,756685010740740136),(951,1148557009912299708),(953,1026900988382969956),(959,954843394345042004),(960,1134987379439861884),(961,1143994578694602878),(962,1080944183911415920),(964,15385071001765033975876),(965,3449189),(966,3481957),(974,963850593599782998),(979,3481969),(980,819735405523927094),(984,126453636186244),(985,1008886589873487968),(986,810728206269186100),(987,657604719426961424),(988,136902688014388),(989,9445872508950864896200),(991,15385039458423552778281),(994,1085494518890438791),(999,127008023060627),(1008,138548934582325),(1012,75264155684704446714396840),(1014,109960827248712),(1028,118209782030471),(1029,51177427936563469212387987541813526534),(1037,12544240880419607224340),(1042,118211594469559),(1043,80273342496798),(1047,15436316769),(1048,118207634505758),(1056,12544348975607361216585),(1061,1148541614467629239),(1064,109961632555080),(1067,136354073264332),(1070,13134536697925339783204),(1074,1540353673946349590),(1077,887309742778802308),(1078,8781695141208258961583),(1080,118210788319315),(1082,8892344050210917433480),(1088,136351724003460),(1096,13134536697925339521029),(1103,13577312604386918735920),(1116,13490266262),(1117,1396163716932059167),(1125,1013431976714641553),(1131,16644177951),(1137,4686035992508094652447),(1139,3210116313280386842655),(1141,77380144857964065217847501),(1142,175934679687228),(1145,8523395679379461947524),(1148,136349240836228),(1151,16712081637),(1152,9408663734191759048854),(1166,8301958157414907936913),(1182,1657386792527724585),(1189,1441214007326769193),(1195,1441214007326769197),(1201,1441220607819104301),(1203,1031445275242373253),(1204,208924121587772),(1205,32038674249289998237229062),(1214,104465887043734),(1215,5111761501465225093730987721425028),(1216,1720444885033271358),(1217,14093884498192558907423),(1218,1540282755446382614),(1219,114860497212369227316109380),(1220,945888953394594157173219557438),(1221,3416421),(1223,108313439240333),(1224,1148536116574019782),(1225,3383639),(1227,3383607),(1228,3416445),(1230,1071984270166614182),(1231,1153061708313116883),(1232,959359089606967336),(1233,140754200436967),(1234,8117549263472565567628),(1236,12655038443398636167190),(1237,136348636864561),(1239,138003474981012),(1240,9445872506202152935572),(1243,1531274456680013844),(1244,3383679),(1245,3137917),(1246,4686035995259021262879),(1247,12617964806318856790047),(1248,9297731038477850157111),(1249,1013428127551529110),(1250,13614260143428863828028),(1251,37783433377478385121067088),(1252,1148557009912430812),(1253,120960574963893),(1255,77380661420845722727334094),(1256,117660966109317),(1257,3121473),(1258,277332120402534598015944507438),(1259,9445818456959444811977),(1261,1117016417478754461),(1262,140204713124072),(1264,1008875594085826632),(1265,3023157),(1266,999917328266281095),(1267,3210003715043230998548),(1268,13134536690778379984932),(1269,3416405),(1271,8707894651363880632489),(1272,8560329705974398525606),(1274,1040449725517078678),(1275,3449173),(1276,631407152995754114171500994708),(1277,1013427028241260745),(1279,999917328266346631),(1280,1720444884831944759),(1281,3137857),(1283,81919253839900),(1284,99516339634312),(1285,990909029768831124),(1286,1153054010859290825),(1288,819737051435286580),(1290,1134989028035821620),(1291,1143996227424780340),(1292,8560329696077853819015),(1293,262470492037476332793191841836),(1294,103366241001619),(1295,120960709206164),(1299,103366375415956),(1300,120960709206173),(1301,1396163716931960863),(1302,3416373),(1303,9445872508950931939516),(1305,37783101282034714451525705),(1306,25692699239112873404039188),(1308,30528513261094473547677716),(1310,1148554259522642124),(1311,1148522920622260386),(1312,3514709),(1313,127556839088291),(1314,1720444883154198590),(1315,116010759012502),(1316,1139534415481462938),(1318,15384967400829514850324),(1319,140752589553757),(1320,13490364549),(1322,1153045213625245893),(1323,83021986971678),(1325,1153060604975915181),(1326,1391681012522254396),(1327,37783101282035264676986933),(1328,110510986133649),(1329,1212425),(1330,16711999657),(1331,14362091606),(1333,309521885785499995704404811836),(1334,1720497661725851703),(1335,1396185707164614694),(1337,10066501641),(1340,3449175),(1341,38388006850642805812437047),(1343,1153061709319880926),(1347,76171182117838041390874820),(1348,1139514621721690274),(1349,1387141674270367780),(1350,940942028867029695485570416676),(1351,100617461989524),(1353,1148557008368713906),(1354,9335097462319832735945),(1355,1121528257067221088),(1357,125355601207437),(1358,13134536697924198768681),(1367,7674768869354344947848),(1368,1387177408264028180),(1370,1540282755446382662),(1371,9445818464106941382829),(1372,633901471333153050184327495884),(1373,1148555905367113890),(1375,1711436586065731629),(1377,118209782136967),(1378,12544240884268099321929),(1379,963869838073323668),(1380,8412616116498780954676),(1382,8412616117598292582454),(1383,15385147574503101579341),(1384,103366375415972),(1385,1139547060267884750),(1386,15385147574503235821645),(1388,139654688710782),(1389,3547445),(1392,4686035992509906731039),(1393,37783433354950489835978772),(1394,940942028867029695485570678852),(1395,851279847053607069),(1396,114860497212360430753185852),(1401,131951865233505),(1402,10920981453922841731110),(1403,1139534415213011125),(1404,103366375415941),(1405,99517749108884),(1406,2031633),(1411,140754200338633),(1413,9187491959238963527804),(1414,139102516822173),(1416,109959686193215),(1417,17046683745),(1418,8560320698775009263749),(1419,1540278906014556182),(1420,1711436586065690677),(1421,7674638263315883761806),(1422,1711436584052031539),(1424,851279296895164548),(1427,136904701436071),(1429,139104932995303),(1430,16912449633),(1431,936828446616682629),(1432,11275083816),(1433,13422567496),(1434,16107044961),(1437,572004987136565279),(1438,1396146124611698719),(1440,14020088513050473963612),(1441,122060220833942),(1442,124258908332187),(1444,122060220833927),(1447,6494042135699504857224),(1449,936835043887792261),(1450,1135011022027194523),(1452,14227873876),(1453,1228821),(1456,2031840),(1457,116558702321748),(1458,626467786025566774630070681732),(1459,136352931922057),(1460,38387896287284599256899625),(1461,1720444885033271351),(1462,14093884498192760496183),(1463,1044961022799618212),(1465,527407191603092719102008459281),(1466,1715922041267961924),(1467,309517654545131344502293340220),(1468,123151745278007),(1469,118211795779732),(1471,15033663584),(1473,9371972920119111884869),(1474,4612235505416387600413),(1475,8560320698774204096645),(1476,38387564232372776082063408),(1477,136905372795105),(1478,136905372786913),(1479,17047216301),(1480,1044962122512515238),(1481,1121523316177813670),(1483,1657394489444892719),(1484,1135012122142802076),(1485,1013428127752904902),(1486,123709756727494),(1487,995412079304810628),(1489,38388006841633956014825492),(1490,4169450589554852831249),(1491,109413689344135),(1492,99515734925349),(1493,8486470663287281696936),(1494,16644276321),(1495,8117414164280978415764),(1496,116010624778388),(1497,16711999689),(1498,139650191056927),(1499,1396163716932083743),(1500,34714098371530974360876913147404806476809793323014),(1502,1368199),(1503,12148162693),(1504,14093884498192089145375),(1506,8560329705973257265287),(1507,309517654471344368206515503124),(1508,15033860148),(1510,1153054010859307215),(1511,1153054010859249871),(1512,1153045213625295005),(1513,1153054010859167901),(1514,1153045214564933789),(1515,1153045214363574429),(1516,8486358058452854907048),(1517,13490167941),(1518,14020088513050473963580),(1521,1144052858179518559),(1522,1228933),(1523,16711999717),(1524,16912711804),(1525,1873550777609060432),(1526,1040435979809603759),(1527,16644276255),(1528,103366240018453),(1530,4686035992510107934751),(1531,1044962122310688903),(1532,117112082825397),(1533,37783433377477284535599152),(1534,136900540407956),(1535,124807187701924),(1536,76775645027646455489609894),(1537,124806717800596),(1538,118211795779765),(1540,1013430327111630998),(1541,38388006967749041380261936),(1542,139102651064477),(1543,981897982156275784),(1545,1040432131183132807),(1546,9372026932528314458153),(1547,1080963973643952151),(1549,1031423832416747653),(1550,131403921899695),(1551,631425893781140035533712720034),(1552,100617462079638),(1553,1148541614467727510),(1554,117659959222405),(1555,122060489285767),(1557,100616455241791),(1558,1153054010859290769),(1559,131951059410985),(1560,1017928977191755954),(1561,4686035992510107738141),(1562,9408663735841026490518),(1563,8892344050210917417096),(1564,8117414159882394960005),(1565,4686035992509906411542),(1566,1144014922813980820),(1567,1711437685778513980),(1568,9335097462319832539309),(1569,104465887043719),(1571,1139534415078768788),(1574,117112082432133),(1575,14295908485),(1576,314474553079768617940953825316),(1577,1720444885033402430),(1578,1720444885033213983),(1579,77380661380303427791585442),(1580,138553901416509),(1581,1135017067729715261),(1582,1135007169977704471),(1583,1130533264211607716),(1584,9298185943824139460677),(1586,14093884498192089202719),(1587,98966516506685),(1588,1148550411231920335),(1589,7859263343234412232836),(1591,824251100920053800),(1592,38386863152510234679238678),(1593,824257697989820468),(1594,1914089222039158820),(1596,1720444882952609847),(1597,103366241173637),(1599,68916889132202542184505492),(1600,15385147566807594008612),(1602,77077839584549018143350918),(1606,1080994217999442092),(1607,9408956492909435797708),(1611,990910129817165981),(1612,1139527817807437981),(1613,9150598490336890831049),(1614,34897276695312468453238693811207806528288683573292),(1615,626473528865958842727098843298),(1616,1144034165945630846),(1617,71780786473970803196903463473769521158),(1618,14020097521898996146236),(1621,564567156693471051244407005341),(1623,208915598639163),(1624,1148557009375576286),(1626,77380661380308928101482672),(1629,1603340847750348851),(1631,1071983720276877513),(1632,17114800369),(1633,114861087508179586625601596),(1634,108312969494662),(1636,631425591586668718407550746814),(1637,792375319181330021054232731685),(1638,65894390187793823386845316),(1640,8892375605650314944687),(1641,981902380337037398),(1642,1445725307562344510),(1643,1148548762098712766),(1645,1144032512986611838),(1647,1130528863346401448),(1648,8412674679794329354372),(1649,1026937826452086931),(1650,9445872508951535780027),(1651,8412562074958963245224),(1653,68916815457832183499653268),(1654,140204444623080),(1659,1878060425020194884),(1660,1080983771162443888),(1662,70126220951332925597876358),(1666,71335183677961894102401192),(1667,115465033918169381509677135),(1668,8117490733720443977873),(1669,9445881522748665798861),(1670,1144046262788169902),(1671,7859128224801036189853),(1672,1144052860529279200),(1673,9372081033455385444553),(1675,13134644785966536564809),(1678,2031645),(1680,900775456516120606),(1681,9150634525732254580777),(1682,140202431144134),(1684,1076486768202145926),(1685,119859250946199),(1688,16980582625),(1689,14130768977492731273276),(1690,17114800353),(1691,9335178533710866424028),(1692,1139534415078654100),(1694,5192923331761425261500518847054021),(1695,1026920232789541012),(1697,115154169269927495758020628),(1698,309517654545131344501353709588),(1699,15827720793143261036564),(1700,4685909891720541560854),(1701,1179745),(1702,8892375604549394137252),(1703,100617260531847),(1705,122060220809399),(1706,8412674663849934520452),(1707,10537279621),(1708,6752265018737953939496),(1709,16980582641),(1711,7785431311700773118084),(1712,16711983305),(1713,1035946125218201747),(1714,14429593735),(1717,1212551),(1719,8412530547011919970436),(1721,8892375604550803300525),(1724,140754200436965),(1726,86321730297989),(1727,1121526065091354820),(1728,9187519006128649724039),(1729,139104932995301),(1730,14295302277),(1731,136905171460325),(1732,120960709206212),(1734,1031445275242807497),(1736,1153054010859307209),(1737,1126026915805282482),(1738,1387141674270367764),(1740,563012082606710825),(1741,120960574963845),(1743,1878051627853299780),(1744,12147793971),(1746,887312492832915590),(1747,8560329696078257004680),(1748,138003609215111),(1749,136905372737705),(1751,110510986133639),(1752,9408884439714182586569),(1753,1013429776953188487),(1755,9445881521099398504670),(1756,1153060607928934588),(1757,1013430876867518665),(1759,9445881514501254799550),(1760,9445881516150522241214),(1761,8486502191235465855176),(1763,8449545644995674964101),(1764,1387155418031472669),(1765,77380587633858430155210914),(1766,70126147096801536703266948),(1768,9408879933364501004454),(1769,1720444884832075831),(1770,1031441426750709908),(1771,9335178530960543547549),(1774,99517749108869),(1775,122060220711095),(1776,120960709206197),(1780,118211594543254),(1781,36875853429412795251048468),(1785,140754200355017),(1786,117112082899092),(1788,138555176591484),(1789,140754200355045),(1790,122060489285782),(1791,1013427027905642644),(1792,122060220809351),(1793,122608030015634),(1794,15385134050509878386741),(1795,574473397570472581674774593668),(1796,1013431976714674377),(1798,1031445275242733749),(1799,120960574455955),(1800,123709488226439),(1801,1153060607123661005),(1802,125908377215123),(1803,100617462005910),(1804,9408852908469007302810),(1805,1153045214430601413),(1807,936859236700815493),(1809,136904298979549),(1811,1135039063399170237),(1813,8892375602350102446216),(1816,13490110599),(1817,13490380935),(1818,13355892871),(1821,1212439),(1822,188437),(1824,17114833145),(1825,16712081639),(1826,140204444549345),(1827,139104932995304),(1829,12544348973408069525524),(1830,616563963369094323334083297414),(1836,140204444623079),(1838,1945624866401779772),(1840,30527590802285351592599560),(1841,1153061707440685271),(1842,1153054010859307153),(1843,1153054010859290829),(1844,1026930679424852100),(1845,64987326793604341106286724),(1846,1013427028240867476),(1851,9335178530961348853917),(1854,4685743240939995267094),(1855,549710364806472495737670254724),(1857,1040455223679312073),(1860,2576128491667288936085707345477676),(1861,209461126332464),(1862,1013429776952729733),(1864,136349979156614),(1869,8781695141205171814550),(1872,2150158272886700134584118252052486),(1876,1008926177124515936),(1878,122060220588179),(1879,11363649242107862130708),(1881,562997787881807901),(1883,107606942186586264648097828),(1885,103915929854108),(1887,702641815212294241),(1889,120960574890117),(1890,309519165702428380786294431785),(1891,963883583378350217),(1892,1148550411634647206),(1893,10920927384338698674184),(1895,14295728309),(1896,1204360),(1897,1126024165750923445),(1899,119989023840511190087385094),(1900,815249400095998013),(1901,14429905032),(1902,462799306899207946952516221462738133770261),(1904,8412674664949647474820),(1907,1044949476249747601),(1908,1711436585126027349),(1911,1114133),(1914,1711436586065633325),(1915,76170591758968490735272132),(1916,14295474326),(1918,38388006882169101574660118),(1919,309521886043794948981476966473),(1922,1711436585125773371),(1923,1657386792527724561),(1925,1148518522441531542),(1926,8264965603269557600352),(1927,14905446623357811671084),(1928,139100503318685),(1930,8560329705973257527431),(1932,14093884491595489198127),(1934,1148550411634647238),(1936,119688268305299409180672066),(1938,12752183459),(1940,262472304688200871703243620368),(1941,9297839136966555172918),(1943,1085497268072390852),(1945,309517050045359578635926356034),(1949,123155772080159),(1951,1148557008301703388),(1952,1135026966690889852),(1953,126458468614348),(1955,981897982156111924),(1956,12148039828),(1958,5192928284126082183797983338430668),(1961,100066027905078),(1964,15302099044),(1965,11438125309280345579573),(1967,12617964804669790674951),(1969,13134644792563807584292),(1970,824258248953741447),(1971,98965710602271),(1976,10537320595),(1978,981897982155915292),(1984,138548129792031),(1990,14093884496544566591535),(1998,1139543211977179281),(1999,628946084066479763372562038950),(2000,2031772),(2001,8301958181607116439685),(2002,1121520014353989684),(2003,8892375605650314879142),(2004,16644833436),(2006,1121524412400869428),(2009,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752872 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3472685671485 0x300201ec15b02ae 0x55c6f985650d2e 0x3e7a0d6c1d902b6) (w 0x57c2ac8b9313ba 0x21dc01c877f035a 0x219c01e876d02da 0x216c0ac87b5003a)) (q (w 0x56c0ab88730032 0x34003801103b2 0x6627a82fc801b 0xd1a00ec2f5104d) (w 0x4fc3db403d9bea 0xd347734159904e 0x5b625f8e0882bf 0x2d020d6c0bf1dad))) (q (q (w 0x5545b741bb8926 0x1545f5415b82b6 0x261a0e9c403093a 0x31d20ecc3210b42) (w 0x12ec22f41dd8c2a 0x153c72285c48403 0x146a17ec5591726 0x12ec64b448d8836)) (q (w 0x141600686d289ab 0xe7c1d18d3110ad 0x1b4a29ac00d0736 0x57476c454589ea) (w 0xa2c18581b9048e 0x15c03a876d045e 0x122c3da80d7022a 0x1f6c39987250e02)))) (q (q (q (w 0x3a408087a916d6 0x4fc7ba87b708ea 0x13d43c188270276 0x14d43c0850509a2) (w 0xe6c1cf83190746 0x3aa2282c00d0636 0xe7c1d185050dca 0x1e0a282c00d0736)) (q (w 0x197a00ec505003a 0x15147544505892e 0xe7c1d1801d0dca 0x76200ec00d0736) (w 0x8642f541d98946 0x33f229ac5510a9a 0x15c454345458aca 0x215c6cc87450acf))) (q (q (w 0xc5c1d1831d0bde 0x195c006839b073e 0x167625d84568b27 0x1a0a2d0cd990ee5) (w 0xc5c2c987810712 0xe6c1cf801d0636 0x1d621c4c00d0746 0x7762248ae303ba)) (q (w 0x1a0c3c085670b41 0x7418b831d0bde 0x341d1839b073e 0xbc430a866e8b27) (w 0x166c0b287191682 0x17bc32b85670ee6 0x116c05d839b063a 0xc5c18d84570926))))) (q (q (q (q (w 0x3afa178c593001a 0x115c1788781098e 0x3aa418d83170b26 0xe8c1cd839f0712) (w 0xe8c60788f9001a 0xbc6006839b073e 0x215c2be80790721 0xc6418b82f10eda)) (q (w 0xe6c1cf83a3181e 0x2fe43bf42f1801a 0xc5c1c4c76b0036 0xe8c00e8cd30636) (w 0x1ed4006839b073e 0xc5c5fc459385e2 0x15143d845a18636 0x164c18c827f0a8b))) (q (q (w 0xe7c1d18c0f10ae 0x169618e800d0736 0x24f43db83f309b5 0x34d4754876d0812) (w 0xc5c2b38cdf0b2e 0x94c31785930bde 0xe8c60782f10f6a 0xc6418d839b073e)) (q (w 0x1f243d3831d001a 0x94c317863b1682 0x1dcc2cd85a50f52 0xc742f788570ace) (w 0xe8c607831b062e 0x1ed4006839b073e 0x165a204c65705e2 0xbc43da8cdf1a6a)))) (q (q (q (w 0x17bc18e86570ace 0xe8c6078593062e 0x159e006839b073e 0x164c18c831d0a89) (w 0xe8c1cd839f181e 0x3aa42b38ed3001a 0xc7422b877f093a 0xe7c1d1831b062e)) (q (w 0xbc43da800d0736 0x102647c84090926 0x10243c08bf90d05 0xe8c00e831b062e) (w 0x1ed4006839b073e 0x97c1c442f185e2 0x7466983170636 0x341d1839b073e))) (q (q (w 0x102600685a08713 0x16642cd8d7f0e89 0x2bec6c381848a8b 0x271c05d85c9151e) (w 0x94c24e840315c6 0x165c2ac8cde8acf 0x159c7548d350a6a 0x18bc31d87b10a8a)) (q (w 0xc5c18e85ef04a6 0x10a41c4831b0632 0x1e041788cd30efe 0xe8c00e84090d06) (w 0x159e006839f0736 0xa34145818b05ed 0x10a4790850708ce 0xa3624b84a3093a)))))) (q (q (q (q (q (w 0xf361a783cd1569 0x59c0b0861d051a 0x1cfc3c68f630a5e 0x1d4c3ac87251326) (w 0x4220b3c3270eba 0x43c6b7878301d2 0x42605d89971a6a 0x1f045ee82b918fd)) (q (w 0x59c22580bb0212 0x12742538ea91eea 0xc343b58eff0926 0x1dcc19387a90852) (w 0xc6418e8cfd0ab2 0x15141c4876d0ace 0x1dfc18b86830f02 0xe7c00e8cd30812))) (q (q (w 0xbc400683a30736 0x12740848ea8851b 0x1e3c52084470896 0xa3430a852f0f0e) (w 0x33f42ac8773064e 0xc6418b831d0a8a 0xbc466984290712 0xe8c00e86830f02)) (q (w 0x1dfc006839f0736 0x1ec42b387a90812 0xa36304876c8213 0x7f42a081f5175d) (w 0x100c02a837c83eb 0x1dac6cc828c80ab 0x7466980390f02 0x341d1839b073e)))) (q (q (q (w 0x2a1a146c1090f6a 0x1ec414687450ab2 0xe418b831d0bde 0xe6c1cf801d19a6) (w 0x1ec2146c00d0746 0xfac00a430d94ca 0xa343bf859d06fb 0xe2600683170636)) (q (w 0x1dcc00f8d990f01 0x17bc3d885350ab2 0x1ed41b88319063a 0x1db4146877f0212) (w 0xe7c00e8cd3061a 0xbc400683a30736 0xc5c32b8ef687d7 0xa343bf83890636))) (q (q (w 0x102600683a30736 0x1a5c5b2855909f9 0x10243c0801f0c92 0x1dfc186838907d6) (w 0xc742f78109051a 0xe7c00e8cd3062e 0xdc400683a30736 0xbc647c828d85e2)) (q (w 0x191a186c4ef1c01 0x18541e0431d8d36 0x37422d43898c2e 0xfae1c4865a8783) (w 0x1e72204c0fd1ec9 0x9da27ec0f901fa 0x24146454581be 0x10546d9801319f2))))) (q (q (q (q (w 0x14541ef851b09e2 0x14e422d428d8d3e 0x159e13e85399bea 0x28b44cc8b1d0e51) (w 0x104c20d8ca08b27 0xef469e86308b3b 0x116422f89b10c4a 0x262c4f484468b43)) (q (w 0x9c469f45a593d6 0x2fe2138cad91d9e 0x2ff4138403d807a 0x9c645b8925142e) (w 0x25e22c3c3630b0d 0xcc017427184e2 0xf8e1f18094805f 0x16c429d4609813e))) (q (q (w 0x19be01281148c8f 0x37ec4af468381ba 0x25ea0c3c25f030e 0xbc0c346d39b32) (w 0x2c4c4a286a50972 0x1a0c32a842c830f 0x1aa41628975045e 0x574698863512f6)) (q (w 0x10b658989451132 0x25d432ac22f0c81 0x2ed4396895f171a 0xb145458849145a) (w 0x10b413f818712f6 0x57444c8b13128a 0x1cdc4bc418792f2 0x61e4928271030e)))) (q (q (q (w 0x11d424083e50659 0x33f2138c43311e6 0xd8c5cd43e5978a 0x120625b8e66885b) (w 0x1b5e05380af0259 0x4da242c4850241 0x35e2097c12f16aa 0x15e41ed47198d52)) (q (w 0x1d562778dfc8e6f 0x1dae20886a90a21 0xf02388c5210e21 0x12cc22c4337866e) (w 0x80606c82008783 0x1162259c4bb0a25 0x391a069c43701a6 0x34d44a147718aee))) (q (q (w 0x34c44bd47759c82 0x11623bac775128a 0x12ec06c810f0e5e 0x25745f3813b1042) (w 0x3e02397cd3104fe 0x1dee08a877980d6 0x353c18d477d9a62 0x1df4670862d086e)) (q (w 0x1f840d7477d801a 0x1df405d8a1501b2 0x29945f38897045e 0x16b44ae8d3105ea) (w 0x13ac39788d10c6a 0x38cc4238d310eea 0x2b0c49984410a06 0x37406687811616))))))) (q (q (q (q (q (q (w 0x2f9c4ae472f9a62 0x3645f4477d92a2 0x268c4ae47879a62 0x34c428189730b5a) (w 0x8bc217877c8f1f 0x34c46fc477d8492 0x11640138c6a8f2f 0x12ec1008d6b022a)) (q (w 0x225c3f0877c8f37 0xbbc3cb879b0f1e 0x21dc28187750f0e 0x1e6c5f447759a62) (w 0x21dc3ba88d10e5e 0x14e42a4472f9a62 0x45418b838b0162 0xe2e5fc810f1ad6))) (q (q (w 0xe2c21b8d6b0635 0x1a0c5d88c4c8717 0x285431b838b8716 0x21dc220872f116a) (w 0x30c0d746839a62 0x32d2397c8210fc2 0x3ec23a47758d42 0xe641d084cc8efb)) (q (w 0x33341ab80088f0f 0x1e3e06c874086af 0x12dc3c78e1b08bd 0x1a7c27b882b1e8e) (w 0xdcc734478f886a 0x1f945038201026e 0x1cd415c82c918ce 0x1f5c4cc87a70cba)))) (q (q (q (w 0x166c45084410fa6 0x315441543739152 0xdcc4cc81ba8f2f 0x22dc31e87970fa6) (w 0x10cc45288a90f1e 0xcee19d8dfe8377 0x1e3e20d84131e8d 0x20a3cec13f1055)) (q (w 0x22aa041c39d097e 0x39947b3479f97ce 0x1eae10e808e8f4b 0x27a3cec79d0fc9) (w 0x1ac21181150052 0x36ac43d822d0fca 0x3eb443d4029843e 0xa4458822f0f5f))) (q (q (w 0x2b246a240298c6e 0x37406a88a318ce 0x22da3d8c8a90176 0x101c60587b79a6a) (w 0xa408a806b0fca 0x22a42cd87b11142 0x1ec63cf8fa50926 0x1e9635487a51055)) (q (w 0xc2c3f28d5718cd 0x19fc3ed8733027e 0x18f417a87a509a2 0x22c43db882b1f4a) (w 0x2d02014c0290f62 0x1e9631e89831376 0x1cc001819d0b11 0x27142fd40298052))))) (q (q (q (q (w 0x4dc11884070572 0x166c03580210fca 0x22a408a863d01aa 0x22840148fa50f3e) (w 0xea0cec0d50f72 0x1a7c28a83df0106 0x1406a819d116e 0x1a7c105403b8052)) (q (w 0x18f41b98796833b 0x22947a3819d116e 0x10cc21a81bb067a 0x3e946cd80dd08be) (w 0x1e7c0d585810052 0x6762f787b90c6e 0x1e2c297861b1dfd 0x228431e8b410f8e))) (q (q (w 0x22a42cd87b91592 0x67445184a70f3e 0x82e01d88051f4a 0x22943f2805d0505) (w 0x13c427a83f31d1a 0x22dc34f85150a36 0x67445184a70416 0x2284014803b100a)) (q (w 0x3e943cf88a90f72 0x22aa014c6370f5e 0x18dc01488b10abe 0xee7338f468053) (w 0x3d9c0cec78f0a35 0x1d02105c8b70d3e 0x20ac7a3820b097e 0x82e45b84f109ee)))) (q (q (q (w 0x17445282831145 0xd1c3f284ef0402 0xfcc20c84231e8e 0x21ec28d83df1142) (w 0x22a46d586a9141a 0x8c671180290f3e 0x2d043e089b914d9 0x18f42c482311162)) (q (w 0xa0e3cf88a90416 0x1ed440489b71149 0x44c05d80c9140e 0xa0c44d8c73021e) (w 0x22c45a087c713ee 0xa42c481230462 0x82c31e879f1152 0x2b245d2887a8463))) (q (q (w 0x38cc03387e51142 0x32450387b500c2 0x1e7c091810f0226 0xa0e014889b18e6) (w 0x26e45de8c2b1301 0x2f7406687c10f6a 0x129c4518c67021e 0x226c6398283100a)) (q (w 0x8c431e84d10052 0x82c3cf88a90b36 0x2dac6338d32867b 0x13443cf88a90c7a) (w 0x22aa1a3c33d0416 0x6ec3da8db30626 0x36422c8437086a 0xd1c71180290f3e)))))) (q (q (q (q (q (w 0xafc16386ca8377 0xc4e09586e30b96 0x14be1178b6905de 0xc4e177822f0625) (w 0x228c2cd863d0a5d 0x82c118833d0376 0x22b43cf88a909a2 0x1b44557452f913a)) (q (w 0x8cc1f983f70fca 0x172c2fa85f3043e 0x2afc5cb82bf0d96 0x1f5c4cc87a717ba) (w 0x20ac7a389830fa6 0x6c45284f309de 0x18f426888ad113a 0x228c297887b0b36))) (q (q (w 0x22a419e83470376 0x6ee118820b0f3e 0x22c43548c2d0f39 0xea0ddce230376) (w 0x1a9433386b909e6 0xc2471181bb116a 0x3d1a01dc1bb116a 0xf7c0c88e130c96)) (q (w 0x1a94711879f0a36 0xee01d81bb116a 0x199c35c819d0f39 0x6ec45a86a50076) (w 0x3ec3da403b9c46 0x23cc455419181fe 0x228a0c8c84f0322 0x124c5d9862106e6)))) (q (q (q (w 0x13ac3ea87a514f2 0x31cc44d882b1782 0x22d40c888a50c7a 0x22c434f88b70d4a) (w 0xa401d86350d52 0x676455879f1152 0xa0c0878bf5140d 0x26645ee8c670592)) (q (w 0x166c17a8c650fa6 0x22d40c888a50c7a 0x22c434f88b70d4a 0xa401d86350d52) (w 0x20ac0ce879f1152 0x185467b40299792 0x166c2f989c70f46 0x64634685548077))) (q (q (w 0x1cc20786bd16a5 0x6ee10d81de833b 0x6ea105c6a507b5 0xaa4309861103f6) (w 0x8c6127859e8377 0x165a114c2290bf5 0xa0e5a2862f091e 0x2ac23984890c5d)) (q (w 0x2c431740ab814e 0x116422d848304e2 0x2ae29084330156 0x2c619685b11e5d) (w 0xdb2055c0050155 0x1eaa138cd25184e 0x14c1b5433d87de 0x267c4c843479e3a))))) (q (q (q (q (w 0x2521b9c3e107ba 0x17fc339448380d6 0x8642a844898cea 0x17ac1ae85210ab6) (w 0x1a41c742198bce 0xca627a8328871f 0x32c2039c0731abd 0x161a247c5dd09f6)) (q (w 0xda423a452f8aae 0x96c081829a8b0f 0x16c606c810c8b13 0x2d245a180a70631) (w 0x1a6468545438a86 0x372c10d8a7e8bcf 0x287a309c6490d22 0x150e2198d9b0a86))) (q (q (w 0x18864c589991985 0x20e00280d50105 0x3c2c065817f151d 0xb41df83448c97) (w 0x228406b880c805b 0x166c361881a8ccf 0x1a364c589eb064e 0x1a6607e80f90efd)) (q (w 0x83e15481ef041d 0xa7a35ec3611e29 0x1b0e0cf886d0436 0x25f2368c2a9144d) (w 0x2b605686d10166 0xac451380a712f9 0x1484056862f055a 0xb2440740ad84a6)))) (q (q (q (w 0x7ec065827a8167 0x67c0ef817f0a7a 0x2b400882530a42 0x94c053829a855b) (w 0x7ec13d40a7855a 0x77a0fdc17f0a7a 0x153c05381fb183a 0x148400880ad055a)) (q (w 0x8d460d401184a6 0xe7a053c181170e 0x1042a885350346 0x441298521014e) (w 0x77c21f8c308083 0x8d42d983a104f6 0x6045c3853d06d6 0x2e7c29d40ad8006))) (q (q (w 0x2a242d78c9f0912 0x1441b386c30bd6 0x1af40d185510a9e 0xab62908c4104a6) (w 0xab42d783170a75 0x148400680a70082 0x77a020c01104a6 0x7ec13d859105a2)) (q (w 0x14fc29e8235067e 0xc640c08b87015a 0x153443681570346 0x4412985210a9e) (w 0x2dc54482b6814f 0x2a4c32485e3147e 0x94c2908c410082 0x1af41a24041814e)))))))) (q (q (q (q (q (q (q (w 0x2a1c29e8181198a 0x18bc21f839d0b22 0x4412985211576 0x10605385d70082) (w 0xc411a86bd062d 0x14840bf81fb0a7e 0x1542056c01104a6 0x94c29081a3174e)) (q (w 0x17fc31988f8816f 0xc5c29a853b02af 0x148405b8319073e 0x2b402080a70022) (w 0x2e1c1b540418116 0x1b0c2a880510632 0x1484020819f0bca 0x34053801104a6))) (q (q (w 0xcb4323800e8083 0xa7c158862f086a 0x94c2a5836b00a2 0x14846688d7303be) (w 0x29e2ec8041001a 0x2de29f8b15062d 0x68c05b818102ad 0x148400880a70aa2)) (q (w 0x331429d8041001a 0x29c2a881a3016e 0x10400680110a42 0xc640c080b6814f) (w 0x14842a7854d0346 0xab6020800d0022 0x604158c2f10f09 0x114c29f42b7816e)))) (q (q (q (w 0x28fc317817f03f6 0x1b0c14f85c50d16 0xadc0d1855100a2 0x3400882530a42) (w 0xe320fdc2ad0082 0xcd418c853b0c02 0x7ec05386bd170e 0x1484020800d055a)) (q (w 0x331460240418022 0x14840208011016e 0xda478a40a7801a 0xb442ec8590816f) (w 0xcfc13d853d0012 0x148418b8031198a 0x740ab87848063 0xc429f853b0302))) (q (q (w 0x67c05681df0ca6 0x94c2a8854d0e0e 0x10405b80a70022 0x19942c840318a42) (w 0x77c317819f1f4e 0x9ec00486530872 0x14fc29e8235067e 0x94c05683190302)) (q (w 0x148405b80a70022 0x104018836306ba 0x5540ad8e068023 0xc41ae8011000e) (w 0x148402080b7014e 0x4621c8762800f 0x196a018ce270a81 0x10644b8803094e))))) (q (q (q (q (w 0x304a053c4c30ce9 0x2de12980ad81fa 0x155c05b808b0561 0x192c61e4007800e) (w 0x30f205bc00701f2 0x5561298afb1202 0x1e05b80cb000d 0x2de06780e10561)) (q (w 0x33e3f7813f1071 0x10a41b741578282 0x247c4b9881d125e 0x67e46b884482b7) (w 0x7ee49080391261 0xab615880511c69 0xade0d183671ba1 0xd161e283bf1afd))) (q (q (w 0xd9e06680dd073d 0xe5212cc2590565 0x37ea159c32f082e 0x95c178432f8d52) (w 0xdbe13e818104ee 0xb1c18581e50cb9 0x12ac25b885683cb 0xc2c4e98c3e873b)) (q (w 0x13f21e2c2ef0592 0x13c418e44178202 0x10fe352849e863b 0x1df2186c4390619) (w 0x13ec1b944898876 0x6ee10781ba86e7 0xf2107c52105f9 0xc9c2d2403d81be)))) (q (q (q (w 0x5567a4815485fb 0x58a188c3110861 0x6ac26f4163818a 0x25c108808e8863) (w 0x7f4097449f813e 0x263c09741fd8e9a 0x153c10685f889bf 0x193c24a44fd8c1a)) (q (w 0x28fc62b44958d42 0x3451f453b801a 0x2aec106854e8a97 0x4fc3f9420d8c46) (w 0xfc620883f08b4b 0x1ea2300c0090561 0x183618c831b104a 0x1eca317c63d1681))) (q (q (w 0x27c2319c0fb01fe 0x242a323c5210ab6 0x94084464b94ca 0x194e13e8d6b022a) (w 0xb2462d8a1d0cce 0x1a9448888a10572 0xc2a32dc6a9121a 0x19743e687331622)) (q (w 0x242c31e8be70eae 0x192c441822f0cb6 0x1a943548911121a 0x192e31a8d351226) (w 0x383a32dc4f51e7d 0xfc27e466581a2 0x14842a6818102f6 0xfe2ab8f2f0b56)))))) (q (q (q (q (q (w 0x3d0a189c3130c5d 0x1adc28d84fd8836 0x36448d466797ae 0x1a94333892b0072) (w 0x160c5eb46678982 0x13f2345c0391256 0x160c28d44fd8826 0x13f6260868b09fa)) (q (w 0x160e20984f30a25 0x1a947ce86670b41 0x130427e891b12b6 0x1fcc09f883c89fb) (w 0xbd40d744fd89fa 0x7540ed82448b43 0x1a2e2bb8b8a8ccf 0x146235ec3730a31))) (q (q (w 0x206a361c515076e 0x37e444b46d18852 0x1a0c4e089228e0f 0x34d44e0897a8e83) (w 0x248a3a6c6831246 0x186c6a346838d06 0x1d8e5f287808eaf 0x234462e82ff18e1)) (q (w 0x106c7c042ff908e 0x104c7c0477d9e82 0x1fec09f88468eff 0x1947c047858826) (w 0x39f43c082b90fc2 0x1e3e07480ff01f6 0x8bc3c787550ef9 0x25ec3c2850f0b5a)))) (q (q (q (w 0x1c1c31a85030d3e 0x1cc0228e7e8a1f 0x4046a9811317ca 0x211c28788d11d5a) (w 0x18d428688770f0a 0x11c0df8c128a1f 0x257476387810b92 0x44c7b88be51712)) (q (w 0x8bc34f897b05fe 0xfcc38385030b5a 0x3e020dfc9330c6a 0x13ac0df877d883e) (w 0x24cc31a869f12f6 0x24cc275872f0efe 0x8bc34f897b0a1e 0x1c1c28186350b5a))) (q (q (w 0x24f43778950837f 0x1e9c3ec836b0d9e 0x1d9c07e895d0b92 0x261417f8b890eca) (w 0x24cc275822f11f6 0x6fc3bf877d01d2 0xfcc38385030b5a 0x18d434f897b0a1e)) (q (w 0xbfe7198762837f 0x211a0dfc1bf108d 0x1a7c4bd850f85ea 0x385c46846cf8c6a) (w 0x11402389330e82 0x43c5f280cb0f02 0x18d434f897b0226 0x1d0449940458052))))) (q (q (q (q (w 0x2c00180ff1e56 0x2e31a869f12f6 0x1e0442386b51f01 0x2c3a689330daa) (w 0x2c2c1298bbe8017 0x11400588d10ddf 0x143436781bf0052 0x1bbc01440458c6a)) (q (w 0x6fc00588d0837f 0x3543bd400b8052 0x211c5f182f50e5e 0x1a7c4bd81011616) (w 0x140c31a85ad045e 0x24ca0dfc00b0e0e 0x6fc46886cf8e9a 0x4b40ea81208ddf))) (q (q (w 0x12bc035807d0bd2 0x4fc3c780d50ff6 0x3fc07d88470f02 0x39f415c87e10dde) (w 0x3a400581bf11a2 0x1a7c4bd86a90356 0x140c31a85ad045e 0x364a005c0450e0e)) (q (w 0xaac05a83490b2e 0x20448e8137078e 0x3244fa81fd00f6 0x1344285872f12ba) (w 0x10ec6f484731e82 0x8bc35481ab0f02 0x97c02284410e0e 0x1a7c4bd82ef04fe)))) (q (q (q (w 0x1d5428186350b5a 0x1847c040458016 0x4843bc80448243 0x2c0894045908e) (w 0xbfa022c6cf008a 0xbfa0dfc29b04b6 0x8bc18587e11ee2 0x62457a86fd0e62)) (q (w 0x35844a88707037e 0x143c28186350b5a 0x6fe31a869f12f6 0x254463081651469) (w 0x91c214895d1b02 0x124404829b1266 0x43c05d8113008e 0x62437d830a8557))) (q (q (w 0x96c064829b0fc2 0x2f9402b82ab0f02 0x143c1178113021e 0x25ec02288d1037e) (w 0x140c31a85ad0d3e 0x211a022c00b0e0e 0x2f9406587810242 0x1140148113021e)) (q (w 0xc3a005c6830016 0x14d2022c4e109ce 0x2954715412186d6 0xaae51c8a34837f) (w 0x363217fc34116f5 0x332a1b5c4350956 0x25da273c7250e66 0xc4bf450f8016))))))) (q (q (q (q (q (q (w 0x148429a8cfd0732 0x78e17581e28a6b 0x355209ec50f0279 0x2ecc5f3803d0c5a) (w 0x10d425589ca807b 0x143e28789428b2f 0x21722d6c0ff1c61 0x10ec611416182c2)) (q (w 0x2244083468381f6 0x2b12083c61b1a2e 0x1b3e68b84a30c36 0xafc1748e8b1e09) (w 0x264c58b828a8ddf 0x8fc11c46fb932e 0x1c1e1f38ab88473 0x132a1e2c4a70789))) (q (q (w 0x377a265c3990742 0x8a2397c36309e6 0xa445942298b46 0x1d0627b8bcc8053) (w 0x1d3629085571ae5 0x191412782f9054d 0x2b6c2738a8a854f 0x139e27d8c8e85f3)) (q (w 0x161a322c5870561 0x1944014476381fe 0x8c612882308ecb 0xac2128c2530a91) (w 0xac23bccd6f0196 0xac2068c0e301a2 0x38e3e7835d071e 0x37c1c7c4b71415)))) (q (q (q (w 0x1b542d682b08ef7 0x36945bd477d94a2 0x1f3c21d8baa8eff 0x22e45f282b104b6) (w 0xac23c0c1010b5a 0x275a081c1050206 0xbc18d410589de 0x14d2069c45901a6)) (q (w 0x171468681a507aa 0x156429085f9041e 0x83e6fd869f0d52 0x341212ec25d0021) (w 0xe453343d58b22 0xe6400181208bf3 0x1c4454381f90306 0x4862ac85211afe))) (q (q (w 0x220fcc6a50d71 0x7442e2433f867e 0x1e1600589428d73 0x1e3e68283bd07a9) (w 0x21244198c511069 0x30ea3cbc8431076 0x240c48289130852 0x148c1a688708f3b)) (q (w 0x15624e805503a6 0xf923cfc41b17a1 0x13cc21684770c52 0x366401443e586c6) (w 0x127429182d28f4b 0x231401c813d0852 0x1e9409e42d397ce 0x1eae5f388c50072))))) (q (q (q (q (w 0x35ac3d482571add 0x2b345d287e70d6a 0x2ec3d58bb3117a 0x231401c813d0b36) (w 0x2334532887d17ce 0x1bbc77a86ca8f53 0x8bc5cb8d070f96 0x1d843d187d31482)) (q (w 0x1a34368863d0a46 0x2ecc69a88bd11a6 0x166c21488c9023e 0x2f9c4628039027a) (w 0x21f43d482d31186 0x1f9a169c8cd14ca 0x35ac00e806b027e 0x201c06b86d5022a))) (q (q (w 0x350c31747a9894e 0xa469a88d30f52 0x23442cd887d1b32 0x3d8a3d5c8c51a62) (w 0x1ccc3c5830b1752 0x1ea431787cd0f8e 0x34d44698bb5045e 0x34c446888c510fa)) (q (w 0x20b43d287ab0176 0x23344628d3111a2 0x23045d98acd10fa 0xeb45f38a6505a6) (w 0x3ec627860c85a7 0x22fc219800d01fe 0x33430643ad85a6 0x2dea306c43319c2)))) (q (q (q (w 0x161c306871301ba 0x18362198bb317ce 0xb4c45f800d075a 0x116c4e88ce0875b) (w 0x1c4e6cc8a108c5f 0x36640148bbf0079 0x2344389862f0c5a 0x23141d688c1003e)) (q (w 0x2334532887d17ce 0xb4e16988bf1766 0x18dc1c5c0df0715 0x3643cd43ad801a) (w 0x43c6ac81148c5f 0x268401b816a8e27 0x2e5c3f187130176 0x1f2456d87a70e6a))) (q (q (w 0x220c44c8ca50f9a 0xb144478bb31a6a 0xb4c1d680291b32 0x5ae2cd828514ca) (w 0x2b6c3c58cbb04d1 0x329419387cd0f8e 0x34d45d988991106 0x1f2c66143ad8b36)) (q (w 0x1b443ac8a410f1a 0x366453283ac8e27 0xc9c39e43ad858a 0x2f6c03588830fc6) (w 0x43c08a8c6f00ae 0xeb405d80c31006 0x5ac2e88a651b32 0x2efc014416b85a6)))))) (q (q (q (q (q (w 0xa41298d6f075b 0x105c60982f08e7b 0x105e12980db0196 0xbc2385c2c70e15) (w 0x1cf406d80cb015a 0x2f9c0b5802904a6 0xbc20b5c2d314ca 0x1cf66098be51ee2)) (q (w 0x1e6e0748c3b1075 0x91c3638f331bd5 0x1e6c087873d0176 0xb144a4863d036a) (w 0x6d675988150852 0x6d60da8d3512a5 0x20c08988090ee5 0x1d1409d88151ee2))) (q (q (w 0x1cbc080883b0eaa 0x24a40da89088e7b 0x6d65d9822f0e7a 0x343178be71eb1) (w 0x1d1606b8d3e8e7b 0x6d401482531eb2 0x5ac445873d0ba2 0xa1453282d317ce)) (q (w 0x2e3c5cc8ce682d7 0x34c400541b59886 0x3dc4735416b82d6 0x30bc40e8d7d0226) (w 0x1efc396830b0276 0x40400682c505ea 0x33e44498d3512ea 0x1cbc08088430eaa)))) (q (q (q (w 0xb142008eca8e7b 0xac403587f7045a 0x35ac08a80f900ae 0x10a415580bb021e) (w 0x2434193873d125e 0x2c4a6802902ca 0x247c5d988931a62 0x5945168314845b)) (q (w 0x100662a8842862b 0x10cc4978503152e 0xb1418a87738fa6 0x124c2c987728f37) (w 0x24ba3b9c2c50f36 0x142c6a984018802 0xc7c39e84008f37 0x224c3b9879b08ae))) (q (q (w 0x100631a8503152e 0xc5618a84930b25 0x224c18a87d30801 0x34c4005822d058a) (w 0x1de2116c94d0052 0x20740a287f70d6a 0x34c469a8745036a 0x2f9c0b5822d04a6)) (q (w 0x2fb20b5c2d314ca 0x2ecc00f41b58606 0xc0e0b586f2845b 0x1c543c6849d1d6d) (w 0x191218ac7171482 0x40430641038206 0x2442200c2d3001a 0x16222c9c9091b32))))) (q (q (q (q (w 0x291a2c4c489164e 0x2f9408182f10346 0x105c0aa45898b12 0x4042c4460d8202) (w 0x191616983030b13 0x156489805512f5 0x1cf601c801f0ba1 0x10ba2c9c9050b26)) (q (w 0x92e12582bb05d2 0xaee2e8801f14cd 0x191415d8d991659 0xb4c1818be714ca) (w 0x3e403582f08577 0xba608781151ad6 0x52440a835501b2 0x2f9c16985d10576))) (q (q (w 0x17e409e42bb8606 0x164c15d85311d8a 0x299416983030c8a 0x186c15542bb97ce) (w 0x2ecc15d42ab85ae 0x54215dca651662 0x5244018ae7036a 0x2b43bc873d15f2)) (q (w 0x221c129800d1766 0xbc600f815085af 0x19b406943559766 0x9442a2863502a2) (w 0xd541298417015a 0x148c4a940d3801a 0x3a43cb879d137a 0xae4547815502ba)))) (q (q (q (w 0x4f457c80db093a 0x174439e87790852 0x299c1298bb3015a 0x772069c02901a6) (w 0x2b4413b815d0176 0x88c2ef41dd84a6 0x134426986950b92 0x163423489850796)) (q (w 0x5740ef80e90542 0x2bec0aa82270ca2 0x111c05d832b151e 0x1e2c3d382051c96) (w 0x1f1c3e4899313ee 0xae457386630f82 0x10a4129859b03ba 0x6d40068531093a))) (q (q (w 0x1a520eec13d04a6 0xa5c3c386e90a8e 0x18dc1138651005e 0x343c12880df1dc2) (w 0x77412981b50ba2 0x77616b800d183e 0x24f42508c810f45 0x57457384031022)) (q (w 0x2ecc5478277120a 0x24a4499859b082e 0x34c60f81b503ba 0xaec014825305ae) (w 0x29940068be70c8a 0x34e181816b05a6 0x166c4c589991519 0xdd4235869483bb))))))))) (q (q (q (q (q (q (q (q (w 0x6cc2ef893d0b92 0x77437c87610f46 0x2a3c14b815d0312 0x36c15c8a3f1576) (w 0x1de40748af91bba 0x166c00680ad1e1a 0x94c0da8679126e 0x241a0d9c889045e)) (q (w 0x6ce49381b31766 0x5460d9865702a1 0x250c01c822d122d 0x18320a8c92702a2) (w 0x1e940a8c15108c2 0x249a0d9c889126e 0x6cc4a180390b12 0x7c6cc87848367))) (q (q (w 0xa44448401124e 0x245c5d9893702a2 0x299416983030366 0x34e069816b17ce) (w 0x34a0a8c4850259 0x1d5c54e40d39c86 0x9b4137878d0e2e 0x129c0b282cd0186)) (q (w 0x6ce20e81be82d7 0x1e341c18059020d 0x1f9a02cc3270e7e 0x59415541078296) (w 0xa1c49a41bf864e 0x1d14563810e83bb 0x208c0b386d10176 0x244c2cd8523094e)))) (q (q (q (w 0x254c2af856512ea 0x9fc08f8be70c6e 0xe409e896d01a6 0x77444c89350852) (w 0x8161d48a1a82cf 0x34c111c2491561 0x1c3c4cb8f5a844f 0xe409e8227045b)) (q (w 0x34c0b38029126a 0x7443c78120844f 0x34c13f820f065e 0x1d0a090c5590a42) (w 0xcbc388853d03a2 0x254c0ae8521041e 0x226413f872904ce 0x8b42b280d30492))) (q (q (w 0x34c0148935058a 0x8b61628728841f 0x1d22136c0d30492 0x29043678841079a) (w 0x1c5c4c9873f0f1a 0x6b4136870f0e2a 0x48404889531706 0x2c4c4a2820f1226)) (q (w 0x59c0148249044e 0x4f421481dd1132 0x9fc08f89350072 0x486220896d01a6) (w 0xf945eb8bd31941 0x3d8c4ba855f0d52 0x1c5418a878d128a 0x48419380d304fe))))) (q (q (q (q (w 0x5940b58823045a 0x6ac1248913064e 0x1ae42c8416781a6 0x14f41de85ff0a6a) (w 0xb14133815d0e22 0x924220827f1bf6 0x148432b80d30356 0x59c4a98d870ab2)) (q (w 0xb1418f8ae882d7 0x361c6fd85ff1afe 0x254c38c8945093a 0x1f3438b8a4102ce) (w 0x17da0d6c16b15b6 0x26460a87fd080e 0xee43888183004a 0x34141a28599077a))) (q (q (w 0x744109821d07aa 0x6b44ba85350b8a 0x17240b587150f4e 0x254c29085591b0e) (w 0x34c13f865702ce 0x6ac12f89130882 0x3284002825c8133 0x179468285bb0ba6)) (q (w 0x59e29081d103b6 0x17ac67e83990cf5 0x59c6c185210b8a 0x34c13f85591b0e) (w 0x39820b3c1210882 0x36e43fe82b900ba 0xf7c28d8ca10b3a 0x5ae35281f90982)))) (q (q (q (w 0x1ff4226859d149d 0x1c5c30d805d1482 0xb0c6e486db1cc2 0x1a940b58823018e) (w 0x8bc589894503f2 0x2e0c0b28b2b12ea 0x2644bd816712a6 0x97c48981210356)) (q (w 0x226202ec0d30492 0x17602e809994ca 0xae43fe84070331 0x45466d80230d6a) (w 0x208a063c0d7021e 0x166c17680c70276 0x2f9c4bd89531092 0x299444c822f1a62))) (q (q (w 0x4840698b8d12ea 0x31e02e80291226 0x35c0ae8a6300bd 0x8bc0a488230a3e) (w 0x254c5c1897500aa 0x29945f3855f1132 0x17401481210c6e 0x15648980c7128a)) (q (w 0x1594286859519b5 0x18a423889f51be6 0x34c13f8a650fd2 0x180c090805506ba) (w 0x35f4030831a80ab 0x2ec422c405d821a 0x285c02a8925030e 0x25ea063c05504be)))))) (q (q (q (q (q (w 0xcb44a98d990416 0x21e42a1842d09de 0x180c5c689751766 0x249422980c70052) (w 0x7c369412180aa 0x2f9c0b3c1ab12a6 0x2ecc090893502d7 0x24943018b8d12ea)) (q (w 0x264063802900aa 0x29940b588988133 0xa404c8a1f126a 0x180c5c68975018e) (w 0x2665d98055124a 0x2b92063c42d19d5 0x4862cd898b1332 0x11445d9868919c1))) (q (q (w 0x154492809908aa 0x161c3c1409997ce 0x2dec06680dd19b6 0x15449280990866) (w 0x29940b3889882d7 0x24d45d9845b142e 0x24945c6897502d6 0x1540c380990e22)) (q (w 0x15240b38028835b 0x1c445d98a651132 0x5ac49a81870132 0x1544928b8d12ea) (w 0x24d20b3c1ad0c5a 0x59c4928a6505e2 0x2640c3871102d6 0x198202ac0551766)))) (q (q (q (w 0x2662cd84a70712 0x138c27483511d41 0x47c2d388e713ce 0x16f20b3c24904fe) (w 0xe441b416b85de 0x352476e8e4a835b 0x1c343e982c513d6 0x10a413f811f16da)) (q (w 0x186c52f41dd893a 0x83e07f82b08417 0xc4a109c4e50299 0x47c177812b0b9a) (w 0xa3a10ec22f04fe 0x9fc08f828b0462 0x17342e58168844f 0x1a0463c86150c86))) (q (q (w 0x26e413f811f1402 0x5a6396898b0e56 0x8b606982ef00a9 0x20d212ec5e11b7d) (w 0xa94133c039003e 0x210c41b8d990f0a 0x9b627a883b1052 0x9be00f8039122d)) (q (w 0x95c3bc4287924e 0x34d45bc42a18f66 0x3cea116c0d3045a 0x1ad41508d6b01ae) (w 0xa441c813f0fde 0x1e145f389371b32 0x222472c893f1c82 0x128c1908d9e8543))))) (q (q (q (q (w 0x10a45db81670e3a 0x166c193862082cf 0xa8653282a0854b 0x195c15085ef1a21) (w 0x88421785a88557 0x1c9c4ea87950396 0x19f423d83b307ae 0x24fa15dc65d16d6)) (q (w 0x29ca155c2ab1c86 0x122c7658eaf01d2 0x18406042cd8492 0x2f9406b81091026) (w 0xa2a060c113021e 0x30407486331b42 0x8bc16680290daa 0x156449b82870183))) (q (q (w 0x1c0456d86370aca 0x222406987db0e4a 0x15942ac801e850f 0xb3601c89170c6e) (w 0x75433383e30bd1 0x13240968ea9090a 0x1fbc032807d096a 0x18cc07d8839027e)) (q (w 0x286c101889e85a7 0x190c2e685cb03ce 0x31e433f86810c2a 0x23ca16bc27f023e) (w 0x35416942f197ca 0x4ec3f7881300d6 0xbc43198839027e 0x241c49b82d709a2)))) (q (q (q (w 0x1e9c31b85650ab2 0x24ec38e87211316 0x249c14382b901a6 0x2cac49f822f059a) (w 0x31ea169c0551112 0x122c1458029048e 0xc8a16bc0e90c66 0x2b6c06041e783ce)) (q (w 0x80c0f387910e02 0x185432185cd0b96 0x134463c867f0d02 0x1564483893705e2) (w 0x24ec13f811f0aca 0x18dc06982b905ae 0xa1c166892705a6 0x2224595893f00aa))) (q (q (w 0x37c33685668183 0x79e31a8de10866 0x4d647980db0269 0x5c30e81610461) (w 0x3a4319828f0516 0x5e49d827f023e 0x5c239862d0269 0x245c193816909a2)) (q (w 0x18dc137892703ce 0x11740148bb3120e 0x28b44c58be7126e 0xc2c395872d132e) (w 0x8bc06980550182 0x1e144448b2b127e 0x3453282a10556 0x2edc4974017845a))))))) (q (q (q (q (q (q (w 0x265c28a84f504da 0x39644a6845d0e1e 0xaea060c0d30d3e 0x1f343ed8c3f12d2) (w 0x9fc08f863d05f2 0x64209ac2c50492 0x56a0b0c5e107ba 0x33e45ea84ab0eaa)) (q (w 0x56e28c86c302c2 0x56c27a8c17125d 0xa24145818901d2 0x253422e870f132e) (w 0xb14124827f0182 0x4d402a8e590d3e 0x8b45328d310f0a 0x1a7c6fd801701a6))) (q (q (w 0x1e14069813500aa 0x30611680171a62 0x5c0608b8d1125 0x38f436840c194ca) (w 0x35941584135930a 0x210c09f87f70d6a 0x29e409a892f0daa 0x2dac3e987d513d6)) (q (w 0x83c479413589a2 0x1ad409f87f682b7 0x58636a884302b6 0x4d40b083f9125d) (w 0xe2c4a6864b123e 0x2e345f38bb3152e 0x34c06080290c6e 0x3400b8d310f0a)))) (q (q (q (w 0x2dac1098a1a8183 0x2fec4dc83fd080e 0x87436586df0f82 0x162c2e685cb039e) (w 0x1b8c09586ef058e 0x18f413f811f0b36 0x1fc209ac22f078a 0x424035883b027e)) (q (w 0x1d146b5811504ae 0xf1409a881501ae 0x281c3294135845e 0xae416480b3143a) (w 0x8bc09a89190dc6 0xae437140b384be 0x424035802307da 0x1d146b5811504ae))) (q (q (w 0xa8c3e3402381ae 0x8c4018041094e 0x222c442859b064e 0x2ecc1c5864b0166) (w 0x304069825f0c6e 0x8b469887850c7a 0x5c5f38a65001a 0x1c9405e810e8047)) (q (w 0x2ec31e8bdd0f9a 0x2ee2020c2c50b7a 0x374c3af85cb031a 0x28c4cb8a2d16d6) (w 0x1cac39687cd0fb6 0x8bc32a82f91cfa 0x16f402089491116 0x8c0148249058a))))) (q (q (q (q (w 0x30413f811f17ce 0x34c43c2863d01a6 0x8e532822d002e 0x5c0118d3500a9) (w 0x8e3bf8028802f 0x1060ad80fb11e5 0xda42c380470d0d 0x295c36a81130562)) (q (w 0x1643e4404788c2 0x28cc01d83eb07ae 0x12742cd832703a6 0x10a4519403b8806) (w 0x28e21a83c080b3 0xf2059cbf71431 0x2f9c298403d8d6a 0x50c00b40bd802e))) (q (q (w 0x2cd46cc8b308183 0xf401d88348213 0x352c41f88291066 0x4240148bb30286) (w 0x17bc5328017017a 0x50c72188428077 0x7201dc0170076 0x1b5406b86b51ad6)) (q (w 0xec5968016803b 0x3141e981e28077 0x6fc217805f017e 0x9fc08f824902ca) (w 0x19bc418403d85de 0x42601d810f0a3e 0xf409ace4100a9 0x20cc084802902b7)))) (q (q (q (w 0x304414883f106a 0x2f40698a65002e 0x8bc59841098076 0x42653280170212) (w 0x58644183271109 0xa20b4c6970c25 0x348441a401d803a 0x42605e81090182)) (q (w 0x2cac08480c11085 0x2bcc00b40c18076 0x9f2084c03b1656 0x14b40ae8731074a) (w 0x8bc1938a6300be 0x1a5c02a8b6305de 0x5c06980290c6a 0xc9c0ad405f817a))) (q (q (w 0x17c0a48819101e 0x5c01d80d3045e 0x9cc05e80c10212 0x214400b80c114ca) (w 0xdda02fc0170182 0x5c02f8433161a 0x1d8c232405f8076 0x35c57940c18866)) (q (w 0x30448f81bf0052 0x299400b8893121a 0x2ec01d8b2b017a 0x1ad402340c180be) (w 0xc9c2e4803d0052 0x203440c880f0dd6 0x5c0a481430282 0x8bc01d8b2b017a)))))) (q (q (q (q (q (w 0x11e06982ef0182 0x206440783270079 0x36c0148149101a 0x3402384d10082) (w 0x2f400b805f01a6 0x304117803b1656 0x280430a8260807b 0x26e43c68a4509ba)) (q (w 0x3abc268870f0e2a 0x9240b2824b05d6 0x35c06a80290082 0x9fc08f82ef007a) (w 0x17c05d80d3001a 0xec59580bd002e 0xec09a80c1045e 0x1d7c1038c9c807b))) (q (q (w 0x1c944dc87a70eee 0x1d743a9875913d6 0x3fc2c384270896 0x1043b6822b09a2) (w 0x35c06480d50052 0x1542c781491006 0x22140b084031c82 0x47c01e888f1106)) (q (w 0x3453280d304fe 0x2ec01d8b2b017a 0xf600b80c100be 0x37406687630561) (w 0x2cac02f803d0866 0x50c133403d8076 0xec05e8525002e 0xf400b8a6714ca)))) (q (q (q (w 0xfd42ca40179766 0xf6164894a8077 0x10542058db30a2d 0xd845fb8390808f) (w 0x17e00483a680ab 0x12bc05ec00f0c01 0x2f2060c4bf0dda 0x2f5c35b80bd8026)) (q (w 0xf2c1bc40d3891a 0x4263d1873b07ee 0x187c30b871f0515 0x2dd45a0413585de) (w 0x2fc20a0c4a30656 0xa943468f630572 0x29fa0adc3271316 0x17a0b0c5e109f6))) (q (q (w 0x130c05e405f801e 0x105405e41918962 0x5ae162816a839f 0x14541ef84f10179) (w 0xad406041d3891a 0x242a0f1c69f051a 0x5c4af41e7802e 0x30fc09382688407)) (q (w 0x1992093c2c90492 0x5c44642078976 0x84e2198668841f 0x29fa10ec32d1b11) (w 0x8ae27d899107ce 0x1472116c0d90989 0x1354014424b866a 0x396072802884c3))))) (q (q (q (q (w 0xa2133c4f30ed5 0xb1436340d781ae 0xe8427c827084db 0x95e12b802884df) (w 0xa2138c293072d 0x5cc014427385aa 0x9d613a802882e7 0xa213cc2790051)) (q (w 0x37c014427784ee 0x9ee13d802881bf 0xa213ec27d0051 0x32c01440e181c2) (w 0x36e06d80288197 0xa20bcc1790051 0x954014425384a6 0xa1e167802884ab))) (q (q (w 0xa2144c2d10051 0x5fc014417b82f6 0x6060c0802882ff 0xb7a0c1c25f0305) (w 0xb64014428d84be 0xa864e580288527 0xa2151cae70051 0x97c05a42ab951e)) (q (w 0xad65fc8028816b 0xa215dcc050051 0x2a2401442cd94b6 0xb4661e8028859f) (w 0xa2169cc350051 0x300c01442d597fe 0xb6664c802885af 0xa216fccab0051)))) (q (q (q (w 0x343c01442eb99c6 0xc0e63f802885e3 0xa2189ce0d0051 0x2bdc01440b98172) (w 0xc6e2a48028862b 0x3732165c25f0595 0x3784014432184be 0xcbe35a80288647)) (q (w 0xa2073c25f01cd 0x22c01443459842 0xd4612f8eba8117 0xa21aacf110051) (w 0x27e401443619c2e 0xde6364802886d3 0xa21c1c51f0051 0x98c014426b84d6))) (q (q (w 0xb7612f82dc84c7 0xa217dc25f05f5 0x15bc01443898afe 0xe9650480288717) (w 0x4ba1d3c5450051 0x97c590412f84be 0xece20480288753 0xa21e0c25f09bd)) (q (w 0xdbc01440b7816e 0x1e003802886df 0xa20fec25f03f9 0xfc01443cb8b2e) (w 0xf365d88028807f 0xa2128c2510051 0x55401443d38efa 0xf563bd802882ab)))))))) (q (q (q (q (q (q (w 0xa21ebc74d0051 0x97c125402982b6 0x92e00b891a82b7 0x12a44bc425f9242) (w 0xd606a803487c7 0x24aa0d6c1ad1069 0x73a1f2c25f0072 0xcac09041cf8816)) (q (w 0x266477486cb1436 0xda41c441218b36 0x954143827a8657 0x2f5c64d851a850f) (w 0x1c2a1f3c67713b6 0x387c07143eb857e 0xa5434a40e386ba 0x36c42f085690d3a))) (q (q (w 0x11c4314862508ee 0xea42a0429586ba 0x115c22f862901ba 0xfb621989fa8753) (w 0xd7c4e18c09001d 0x3422b831701fe 0xfb42198ec3019a 0x270a007c43308b2)) (q (w 0x84c05e431781f6 0xd7e00784b70956 0xd7c34582130739 0x12f41ab400f801e) (w 0xe409e4213895a 0xd7e10c8cbe86af 0x4da1cec4f50d79 0x133c1ef415182a2)))) (q (q (q (w 0x146a1f6c3990742 0x4321facbcf15a6 0x24aa1fcc06901fe 0x9da1fec931002e) (w 0x35c08a440184ae 0x102606b810e8807 0x2112205c0d91ba9 0x156c4ad4415937a)) (q (w 0x1cc19a83950ae2 0x133220bce15001a 0x15c47d4442f876e 0x11c217815b089b) (w 0x3470a8435082e 0x10341dc859082b7 0x14241ec89ef02ee 0x105c21a8629066a))) (q (q (w 0x103c0a587f882ef 0x358402f83d99282 0x56c06c84c5081f 0x10d40068417008e) (w 0x220adc1771c2a 0xf7402f417787ba 0x15d44f783910772 0x1cc21a8629066a)) (q (w 0x10be20b8e15001a 0xe441908a9502ed 0xea405341778c52 0x189402f81910772) (w 0x15c42b683d9086a 0x1cc19a815b02ee 0x10d40068417008e 0x103a053c42f1c2a))))) (q (q (q (q (w 0x11c0538313076e 0x38540068435082e 0x36cc1ad80bc808f 0x363419a836b096e) (w 0xcdc70a82b100d2 0x2c1c7d440a7808e 0xf740c88d610d66 0x11c6c6840b014e)) (q (w 0x56c226839082b7 0x385415880a700d2 0xcd4023840b066e 0x56c226839482b7) (w 0x38541588069014e 0x11c19b840b066a 0xe340348318814f 0x102c0ab4069872a))) (q (q (w 0xcdc0348421083a 0x15b4023800d1c2a 0x1a3a023c335014e 0x1a846e04069947e) (w 0x55e0bf827a814f 0x22520adc1cf0a21 0xbcc78c4177841e 0x2e74186836c82ff)) (q (w 0x83e61983568323 0x642179ceb306ad 0xd5a0c8c0170742 0x13c428841dd83ba) (w 0x1a6c18e815a8627 0x12f4517415b89ea 0x292405a80108633 0x215c00b8f428023)))) (q (q (q (w 0xc8618481fa816b 0x7ea19ac4ef10ad 0x189415043379a62 0xcde19b84b90ce6) (w 0x7ea0d6c4a50359 0xa8219bc3370d4a 0x21121adc3a70c5a 0xdb64bc836b894a)) (q (w 0xcde19b84b906b5 0x207a1adcd311089 0x4ec1ad438d9a62 0xcde19b8293071a) (w 0xd6e35287370c61 0x31a442b438d86e2 0x1eec1b684b90bce 0x256a1b6c3710d4e))) (q (q (w 0xdb41ed869b05f6 0xdb61c683710a06 0xdc41b6835b1261 0x6b44924337866e) (w 0x7ec1fe80391a6a 0x7c12f41ad866e 0x6b41b883fd0072 0x117c4358154803f)) (q (w 0xbe12880df005e 0x19241fd83510ce5 0x3fc4ff890e82ab 0x19c46468672835b) (w 0x32944dd8c54866f 0xdb631f850486b7 0xe362a78c850aa1 0x26004833f1a99)))))) (q (q (q (q (q (w 0x3c207bc35d01ed 0x1d1a078c429058a 0x2c641b687490a52 0x266456a8e051516) (w 0x10a4162863d145a 0xffc049837a867f 0x1b843a4830f029a 0x280428384e108c6)) (q (w 0x1f4c185848b1ebe 0x1cb438e873b0ec2 0xb1406280bf067e 0x3c431e8b850852) (w 0xec2049ca7b022e 0x206c2258b1903ca 0x290439687cd0f26 0x1c5c5168adb0e06))) (q (q (w 0x36542de84970946 0x18f453d809304da 0x3c1a049c429058a 0x7240bb4117880e) (w 0xcfe31582768393 0x9da0bdc17b02ed 0x95c13c437b8c5a 0x32c20043918196)) (q (w 0xec619787f88753 0xede07d80ff11f1 0x11d21dcc599078d 0x3fc088804906f6) (w 0xf66313827686f7 0x35ac08a80250561 0x19e0338176804b 0x3ee00b80fb1ac5)))) (q (q (q (w 0x5da1eec5b30c1d 0x64c15141c5838a 0x64e1298f25052e 0x85c413807d0905) (w 0x2f6414b80fd01f2 0xa8c2a582d30326 0x94c13b825304e6 0x343ff80d70fbe)) (q (w 0x64e0a481430296 0x9cc03f86d702a1 0x3b6c408415183aa 0x9de40788190036) (w 0x20d400d8edb106d 0xde413b813b107e 0x94c0e881730636 0xcbc413401b80ea))) (q (q (w 0x7460bc82aa82e7 0xe7c120804d10e9 0x13603a82b10f66 0x1340e8c0db03a1) (w 0x28fc169829701f2 0x64c00682530036 0x32c087401b8766 0xecc0e8815901f2)) (q (w 0x69c1b0401b8036 0x3e40b9404d868a 0x4ec3ef804d01fa 0x21120acc01b028a) (w 0x23e20b9c8391a6a 0x80434c41a78762 0x3e407e801510d6 0x3f469a81a683a3))))) (q (q (w 0x5cc13bc13f01f2 0x2d3c14c42ab8326 0x1ac51f8bd9052e 0x1ecc06b807d02a2) (w 0x3e415588130fde 0x4fc006825301fa 0x64c00d815902e6 0xde200dc01b009a)) (q (w 0x3406b81b5004a 0x1a2026c01b04a6 0x4b41ec8d2b03aa 0x6d41bc82a31536) (w 0x1c129800d01ae 0x1342eb84950d42 0x4d8036 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(3,127008962437172),(4,72846340952475784269037701),(5,138555177050236),(6,163),(7,123709488275657),(8,76472897032376939128995893),(9,119860593524883),(10,702641815212294172),(11,2040039),(12,1148557009174143191),(13,140203169079348),(14,968360241279148084),(15,9335079445721493610551),(17,7933059321779763331124),(18,131952469508242),(20,126035128889805807785943092),(22,116561655931021),(23,990909028292116532),(24,623994323798635247737742270628),(26,7231862353554427674757),(28,16979255381),(29,8560302679977648242821),(30,11806479219254102401053),(31,596759038729724023150413791284),(32,8855477608954727776388),(34,2576128491667288976621953020477446),(35,15369674953),(38,631417428865162285126522126388),(39,91819154145415),(41,1148550411634647175),(42,8560329705973458960519),(44,37783101282034714585768009),(46,63776814436899185663033489),(47,981900731069595794),(50,990895282651799685),(51,9195020328),(55,7674750854955835465861),(57,950370033166598281),(65,123708816728197),(67,51178016225478991900676069276831260692),(68,8154397711225463095432),(69,125906363392052),(72,26297162171439285639913479),(73,21104029996755581542503458542992154677),(76,309519165702374335941498544157),(80,1842034377115516977),(81,120410818715796),(82,10404368998033204142103),(83,1148550411231813822),(85,69823915677937124003561619),(86,127005875388551),(88,72846304058987637320040653),(89,8560329705973928763527),(90,14631420108),(91,1080950232232017972),(92,118207835955252),(94,131956026753228),(96,1080987620459790493),(99,4685801187111571103467229456957588),(101,10000425012),(103,15033565280),(104,1080981019094589574),(105,77380107905922524633079953),(107,10537312308),(109,10000310324),(111,14295408692),(112,86321663090740),(113,8855477605105967636676),(114,117108525670452),(115,954848892909838389),(117,136349979164806),(120,2576175536713327825012629216600095),(123,9408879932815282159817),(125,136903627702419),(129,72544072541029185182908548),(130,77380144799410672321093833),(131,100065222598710),(132,15348200035463169908804),(139,1657386792527667217),(140,1116972981668618372),(141,9224371956933029240979),(143,1491011),(144,567611759503734255396903468784800263159852),(146,1035913681906868245),(147,114859316629765052525092893),(148,105016045519022),(149,38388006967750141495722032),(151,76170443977819527712964661),(154,572017631386066966),(158,2064508),(160,37783433377473435775156301),(163,631419243840446821342454792354),(167,589386673542727774707744133008072867201028),(169,1657386792661942313),(170,5192928284428276736200244093747253),(171,8449455560357066211380),(173,77078356133921527313391817),(175,1044949476249313351),(176,9445881522747994726607),(177,25692699261630871540932613),(179,2535563670042060155518162037022751),(180,9408979025201693687970),(181,4686036006801745813524),(182,1013431975708008605),(183,71946493676245762537683182017566621702),(184,10773348927599370608644),(187,1376296),(188,92919806599220),(189,125905154768936),(190,4685743240939995267092),(191,1720444884227964975),(192,125905155432500),(193,774711505958502453),(194,1026915284316102788),(195,139649050722388),(199,1324083581899038726),(200,1121520016971981000),(204,4169450593402741030960),(206,7637857377803532640389),(207,2031760),(208,1396185707164614678),(210,819750800968704134),(211,1116972980929724432),(212,1035927981732978822),(214,1117014767808077896),(215,38386863039906499495591956),(217,77380144830938617283666056),(218,1148544910854865071),(221,77380144830929270763659426),(223,3726625148993387438100),(226,1044926384022028328),(228,1044931881580167208),(231,1080987620258488521),(232,68008829591320030394089500),(233,9445881515600766533777),(235,1950128461331210262),(236,114860497212371975625351241),(238,4685909891720541560860),(239,102266259734690),(241,9408961005855583051933),(242,14020966716627682312237),(243,16711745608),(244,15385147558008279416877),(245,8117549285463402102917),(246,1148557009844174920),(248,614056042328513177039824937013),(249,37783470270965980770877486),(250,69219342092158518741409940),(252,1139547610023682263),(253,139104865665236),(254,76171182140351087094431797),(256,123709353918621),(257,17047691390),(258,4237604392511168465614293986215336967884095532),(259,123709353599123),(260,2292140091872566547532887208828933),(261,37783101282031965538123829),(262,631425288912419899384035377314),(263,572004987136368669),(265,76472860120872193237770402),(268,76775645059170552631640265),(270,8449599697538193727694),(273,1387177408398270484),(275,767554863178799545422083964932),(276,13577366650331427348521),(277,9445881522746920943823),(278,117111747322013),(280,262463237633895815541051154436),(282,70126147164364328548991125),(284,1085469776657268881),(293,16711843924),(296,117110270623796),(297,12282388532),(298,12550823988),(299,12013690932),(300,860288146155643045),(302,9445881510652964102334),(303,1736788),(304,1013428127953821748),(305,139098758209588),(307,9187564039927376830671),(309,139102516387892),(310,563000536660877332),(311,1148544363515273416),(312,2150173129678328833665701966479376),(313,103915459944500),(314,103366039732276),(315,9408852888123477491743),(316,97867541938228),(317,846774597487591476),(318,103365100077108),(320,1711436585126035509),(321,9372081020809457844379),(322,67),(323,842263300809064500),(324,139100906020916),(326,1135011022429847605),(329,139100905775156),(330,9408879931166014693577),(336,120960574963764),(337,851275997957562420),(338,126035128889805807785943100),(339,15385156547615750807578),(342,131954751193220),(344,131951194325124),(345,8892375595753301155976),(346,117112082825268),(347,9408879933364500881543),(349,118211795779636),(350,4685720721842011086868),(357,138551150108725),(358,1153060604707446836),(359,1139514621251829812),(360,1144014920733589556),(362,124807187562548),(363,124805576818740),(364,1139527817807241268),(366,860291444220592181),(367,564567156693471051244406808628),(370,1000287590490664064107285938198),(371,14094852773211485233174),(372,100615247241329),(373,1026937826451808308),(376,7859114711802325475380),(377,47834460495901),(379,144295676237479092629783422816950273032236),(380,15975159623998408925225),(381,9372085527150213128245),(382,15385039471619370197028),(383,1031442526463230085),(385,68916889132195394620653620),(387,8412287309745652146231),(388,139104395993301),(390,123709756727431),(391,262470492295739760873408970758),(392,119998505593084561550655492),(393,9445881507354093773008),(394,1139534415213010996),(395,1013428127551529107),(396,9445872508951267483836),(398,140204712927451),(400,1139547061341659350),(401,120960709206068),(404,77078356133924276428005582),(405,631419242253896213419093295156),(406,1031444175731146949),(407,9731874868),(410,9150598493086072553676),(411,77380587633869427754631340),(413,1031448024021835924),(414,16040190086),(415,124807187431476),(417,1026937276964864197),(419,77077913371533560258347208),(420,1026937276696404100),(421,564564738657337360201624387716),(424,103915594154037),(425,17046929534),(426,139100503121972),(427,8322211925),(429,38388006967745192753856543),(431,76775645023141755612676297),(434,122060220784775),(435,959380530956247174),(436,631407152995700067127346233396),(437,136347965382711),(438,1711436583985127484),(439,8449455543861774262324),(441,1153061706769506511),(443,1278049),(444,783716505988866100),(445,968377283910885428),(446,85771705958532),(447,3657476037802967013552518815928230494878187526),(448,1031441426817859781),(449,139099228053556),(450,1540300897656692758),(451,594279229125681128751108784272),(452,1040435979809529908),(453,9335133490566223077428),(454,631419546256495281921452195974),(455,1013427027905683604),(456,11007057972),(459,15053020595190753755202),(461,923326993851793540),(462,1153061707440644303),(463,932334193106534532),(465,986377388634980484),(466,86321730224180),(467,117110606282804),(468,12617670708),(470,11946467380),(471,1031448570488528965),(475,136353871487108),(476,8117504253867792105581),(480,623988277988702333652834582581),(482,4686035991408582983709),(485,123709756710964),(486,116009483796532),(487,1657386792527716400),(489,131955825385524),(490,1013427027905683508),(491,1085494519158644788),(492,138001326964788),(493,77380587588826834210037960),(494,77380144857962414540718253),(495,140752589652175),(497,1144050657008476245),(498,139103657705684),(499,9445849982156366487709),(501,1842040974185308206),(502,9445867996554674692252),(504,72846562295392469364818062),(506,77380587624862778054598864),(508,118210990080135),(510,1753174),(513,10537205812),(514,1884384),(516,10537320500),(518,1117025213370474697),(522,9150157086438265118780),(533,1531292598890307652),(534,1040455223410835663),(536,61151141169391593414703951042989858833),(542,115465033918152339079282710),(543,9335174023513430990996),(546,38085258972469627871150124),(567,9445872512798751989812),(574,139104932905056),(575,77380587593335930254500013),(576,1153054010859233485),(578,121508518387858),(579,12819284141),(580,14430027923),(583,1148557009375387855),(584,1148557009845231823),(586,1148550411634614491),(588,1333091880732368901),(589,8560329705973995921606),(591,7674773355910401163398),(594,69824827285535),(601,1013431976244936861),(613,1135030266232471759),(619,936828446616649777),(621,936859236700815505),(627,1148554259388358860),(630,2555846082366163931527589801771038),(638,139103657795741),(639,1144037465621504206),(647,16912449632),(657,37783101282031965672456265),(659,1884189),(661,1884316),(663,1085494519158989007),(664,15301640289),(665,228702579818544),(667,8214655695967844510660144619077663),(668,8597142120531425009812),(669,9445881516150320717996),(673,999920077985456290),(677,140200551833772),(693,8560329705970036015239),(705,1013430876867518609),(707,1040449725516660871),(714,1044949476249747589),(719,2150098843603716459575852614696964),(720,38386863030895451614470164),(722,15436218399),(725,1085497268072390820),(726,14430052487),(728,117108525678728),(737,131951865233439),(739,9408956494009484419229),(744,136903426236500),(746,1648386740299874350),(758,1144045712428351662),(766,1144024816807821366),(769,17047486590),(772,932341889620869256),(773,9445818464106941358256),(777,9445881522747390787746),(784,15385147566807593812028),(791,123709353640093),(800,1441220604396478512),(803,1040457422434017446),(805,1121520015695740980),(810,11806479219254102499369),(813,1148557008301686999),(833,140202833797267),(838,126035128889805807785943060),(846,8781690632659889864870),(859,1153045214095073425),(861,9408884439714182652111),(863,1823994134176776196),(864,2576175536713622981926657091674158),(865,140752589668557),(866,15385147558010427047996),(869,2535563671855448907461402672087084),(870,1148557008301646014),(876,2629943),(878,3350811),(881,38388006967745190941876272),(882,80273342496865),(884,1008928926910300366),(887,572025879401029680),(888,3252519),(889,16107962480),(890,2031713),(893,15237402456538739040278),(894,3481897),(895,16712081633),(897,14352044320389790793794),(898,14499618272979467206722),(899,5192920853160968408155732638793927),(900,1819512527466643500),(902,38388006895682650913603639),(905,2535568626033531506717101809696788),(908,136905372770529),(909,140204444385364),(914,3547447),(915,14942340130748496445506),(919,1040455223410811063),(921,3547457),(922,13577366650332836864017),(927,3481929),(928,1153061708514468047),(933,27381235811),(935,1884257),(936,1945622115810689074),(938,123709756727446),(941,267425577257171169380632272937),(945,127008023134343),(946,1148555904158957620),(947,3514711),(951,1148557009912299708),(952,139104932995273),(954,77077913376038260135559344),(960,131955825385655),(962,138555176222816),(964,15385071001765033975876),(975,1153045213423575185),(979,3481969),(985,1008886589873487968),(994,1085494518890438791),(999,127008023060627),(1014,109960827248712),(1028,118209782030471),(1029,51177427936563469212387987541813526534),(1043,80273342496798),(1047,15436316769),(1048,118207634505758),(1061,1148541614467629239),(1064,109961632555080),(1067,136354073264332),(1074,1540353673946349590),(1088,136351724003460),(1117,1396163716932059167),(1125,1013431976714641553),(1131,16644177951),(1137,4686035992508094652447),(1139,3210116313280386842655),(1141,77380144857964065217847501),(1142,175934679687228),(1145,8523395679379461947524),(1148,136349240836228),(1151,16712081637),(1166,8301958157414907936913),(1182,1657386792527724585),(1189,1441214007326769193),(1195,1441214007326769197),(1201,1441220607819104301),(1203,1031445275242373253),(1205,32038674249289998237229062),(1217,14093884498192558907423),(1218,1540282755446382614),(1220,945888953394594157173219557438),(1225,3383639),(1227,3383607),(1228,3416445),(1230,1071984270166614182),(1234,8117549263472565567628),(1236,12655038443398636167190),(1237,136348636864561),(1239,138003474981012),(1244,3383679),(1247,12617964806318856790047),(1252,1148557009912430812),(1255,77380661420845722727334094),(1257,3121473),(1261,1117016417478754461),(1264,1008875594085826632),(1265,3023157),(1266,999917328266281095),(1267,3210003715043230998548),(1269,3416405),(1280,1720444884831944759),(1281,3137857),(1286,1153054010859290825),(1293,262470492037476332793191841836),(1295,120960709206164),(1300,120960709206173),(1301,1396163716931960863),(1302,3416373),(1310,1148554259522642124),(1318,15384967400829514850324),(1326,1391681012522254396),(1327,37783101282035264676986933),(1328,110510986133649),(1331,14362091606),(1333,309521885785499995704404811836),(1335,1396185707164614694),(1341,38388006850642805812437047),(1357,125355601207437),(1371,9445818464106941382829),(1373,1148555905367113890),(1375,1711436586065731629),(1378,12544240884268099321929),(1383,15385147574503101579341),(1389,3547445),(1392,4686035992509906731039),(1401,131951865233505),(1406,2031633),(1421,7674638263315883761806),(1431,936828446616682629),(1433,13422567496),(1437,572004987136565279),(1438,1396146124611698719),(1444,122060220833927),(1452,14227873876),(1453,1228821),(1456,2031840),(1459,136352931922057),(1461,1720444885033271351),(1465,527407191603092719102008459281),(1467,309517654545131344502293340220),(1471,15033663584),(1480,1044962122512515238),(1489,38388006841633956014825492),(1490,4169450589554852831249),(1494,16644276321),(1499,1396163716932083743),(1502,1368199),(1507,309517654471344368206515503124),(1510,1153054010859307215),(1515,1153045214363574429),(1517,13490167941),(1522,1228933),(1527,16644276255),(1542,139102651064477),(1554,117659959222405),(1558,1153054010859290769),(1563,8892344050210917417096),(1564,8117414159882394960005),(1565,4686035992509906411542),(1567,1711437685778513980),(1571,1139534415078768788),(1577,1720444885033402430),(1578,1720444885033213983),(1580,138553901416509),(1583,1130533264211607716),(1596,1720444882952609847),(1617,71780786473970803196903463473769521158),(1623,208915598639163),(1631,1071983720276877513),(1632,17114800369),(1636,631425591586668718407550746814),(1642,1445725307562344510),(1643,1148548762098712766),(1648,8412674679794329354372),(1650,9445872508951535780027),(1654,140204444623080),(1668,8117490733720443977873),(1672,1144052860529279200),(1673,9372081033455385444553),(1678,2031645),(1681,9150634525732254580777),(1682,140202431144134),(1684,1076486768202145926),(1688,16980582625),(1690,17114800353),(1691,9335178533710866424028),(1692,1139534415078654100),(1701,1179745),(1703,100617260531847),(1707,10537279621),(1709,16980582641),(1712,16711983305),(1717,1212551),(1726,86321730297989),(1730,14295302277),(1732,120960709206212),(1736,1153054010859307209),(1738,1387141674270367764),(1740,563012082606710825),(1741,120960574963845),(1747,8560329696078257004680),(1748,138003609215111),(1751,110510986133639),(1752,9408884439714182586569),(1755,9445881521099398504670),(1757,1013430876867518665),(1761,8486502191235465855176),(1763,8449545644995674964101),(1771,9335178530960543547549),(1786,117112082899092),(1793,122608030015634),(1800,123709488226439),(1801,1153060607123661005),(1804,9408852908469007302810),(1811,1135039063399170237),(1821,1212439),(1824,17114833145),(1838,1945624866401779772),(1841,1153061707440685271),(1842,1153054010859307153),(1846,1013427028240867476),(1851,9335178530961348853917),(1854,4685743240939995267094),(1857,1040455223679312073),(1860,2576128491667288936085707345477676),(1864,136349979156614),(1869,8781695141205171814550),(1892,1148550411634647206),(1896,1204360),(1907,1044949476249747601),(1908,1711436585126027349),(1911,1114133),(1916,14295474326),(1918,38388006882169101574660118),(1927,14905446623357811671084),(1936,119688268305299409180672066),(1940,262472304688200871703243620368),(1958,5192928284126082183797983338430668),(1961,100066027905078),(1967,12617964804669790674951),(1990,14093884496544566591535),(2000,2031772),(2001,8301958181607116439685),(2009,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752872 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2400680d706d1 0x13607c801b009a 0x209c0a2832f0fbd 0x2b407c82770ffe) (w 0x13600d8253009a 0x4b466483010909 0xc0c2658a9b0dd2 0xa8c178837907b2)) (q (w 0xd5406b81b50656 0x5c129800d01f2 0x134080801b000e 0x1341bb8b7e800f) (w 0x352c0674007800e 0x36c065837c809b 0x2b4204810f00d3 0x1e129801b000e))) (q (q (w 0x209c0a2806b0fbd 0x1ac3ee401b8ffe 0x6c09d813f002a 0x43c6b5811501f2) (w 0x3f45de829a802b 0x1024129801500d2 0x211409f81a6802b 0x1bfc1d682b08037)) (q (w 0x3f407c801b04a6 0x1b943d94015802a 0x6c197804c8037 0x6e00a80fd01f2) (w 0xdda026c0151071 0x6c087406981ae 0xb42026c04d00d2 0x4ec0a1881301ae)))) (q (q (q (w 0x1c00a801b009a 0x563538318800f 0x6e27c84fb0179 0x136a026cc5f0ce9) (w 0xe7c05a40698842 0x2b6006839b0746 0x17a065c57b02ed 0x10740e740138026)) (q (w 0x33e00b8dc280bf 0x2c2096c01708f9 0x12ec46540b18732 0x54627d8294828b) (w 0x273a01ac06b0069 0x340204159802e 0x5ce2c584448083 0x7aa0c9ca7b06ad))) (q (q (w 0x59c1ab4005800a 0x69e12482e482cf 0x5da0dac57902ed 0x8f40bb41cf8476) (w 0x5d60ba817683d7 0x5da11dc57302ed 0x15740bb423d8afa 0x9de2b1817684a7)) (q (w 0x5da14ac56902ed 0x8dc0bb42418482 0x1d603a8176846f 0x5da03cc07902ed) (w 0x1b40bb407180e2 0x18e031817680db 0x5da0bcc17902ed 0x65c0bb4195832a))))) (q (q (q (q (w 0x66e0cd8176832f 0x5da0e0c1c102ed 0x70c0bb41bd837a 0x5de0e381768387) (w 0x6120d2c1ab0349 0x6ac0c141858356 0x71e0d582428307 0x1612121c1ab0489)) (q (w 0x6ac2c042458356 0x1ee0d5807a8533 0x6920d5c5ef0861 0xb243864215842a) (w 0x1f41208c368557 0x259400b895485a3 0x7ac11b81de85a7 0x1e4065839283d7))) (q (q (w 0xb962798334846f 0x10e04f80430135 0x2b204dc02b0305 0x3f6768811301fa) (w 0x2b2178c05b036d 0xb044ab43038192 0x43c40483028583 0xc0e5f281010226)) (q (w 0x2b218cc49b0a25 0x8641f080b30b2a 0xd7465f855b0a42 0x2cf436c86548433) (w 0x8ec31b431b85da 0xcd600b89388657 0x18a429e43459282 0x2b21b0c45903fa)))) (q (q (q (w 0xda631684371a9e 0x3f215dc3410575 0x6d431c43799b0a 0x5e413e437d8d46) (w 0xda429c417981b6 0x94631b80df04a2 0x54a150c66d0541 0x22c128436993c6)) (q (w 0x7240d481c48117 0xa6c12c81768353 0x24c1ab4251853a 0xeac276409385de) (w 0x66c13b817684b3 0x11a41e8846682ef 0x7041c880ac853b 0x2e420e0c06700e2))) (q (q (w 0x3ca21c4c19b04a6 0x7121ccc2c9057e 0x6d4676425184a2 0x121c15483368737) (w 0x371c05642a9860a 0x1ce21d89e500e6 0xc1625e84ad0169 0x17b423f81c70c1d)) (q (w 0x5841828612838f 0xaa20b0c4f5001a 0x86c324884b00e6 0xc141f7822b06e6) (w 0x56c10984f50032 0x23aa00cc6cd001a 0x2adc10640738aae 0x348a0adc5d70eea)))))) (q (q (q (q (q (w 0x10442ee861107ba 0x84e2558312841b 0x183a10dc4110169 0x2d2115c4190b72) (w 0x1c405642a989ee 0x96e12d831380ce 0x11c2050c0a1072d 0x1a4c3128da91a52)) (q (w 0xe7419443378d22 0x19c08943298d36 0x2f21b9c0ad01fe 0x10c04e8081011a) (w 0x106c20980bc813b 0x16d405a409d813a 0x2f3436180b4873f 0xe8e27a86a104de))) (q (q (w 0x3f200cc69b0031 0x17ea07ec07917b6 0x81677483cf040a 0x5821d5c0790805) (w 0xc4c08941618d36 0xc4c0f58176875b 0x3a6c14b80f90602 0x175c13b819b133a)) (q (w 0x7ae20c80b482ef 0x36dc311815b0d76 0xa5e24a86a109ea 0x8d41de8e2704f9) (w 0x94c0bd853d0a7e 0x95413a43018a42 0x124028825084eb 0x14841298b91071a)))) (q (q (q (w 0xebc77440498336 0xe364cc89eb0856 0x3860708c3904f5 0x1894327842d0169) (w 0x8461088242875f 0x25a0abc27302ad 0xb5411a40978422 0x2de05b836e8423)) (q (w 0x10469283330179 0x2f61ae815101c6 0x148402a85e30349 0xcc465f86470ab6) (w 0x198c12c846680ab 0x185c31f893d079e 0x8bc1638abf0b46 0x8d632a800681c7))) (q (q (w 0x85212cc0bb025d 0xbe2029cec900a6 0x1cc05a4273858a 0x1ce2eb86a1092a) (w 0x37c336837b0045 0x1b415840238646 0x73c04a406380c6 0x3413b829680db)) (q (w 0x73e06e80ac812b 0xa5e21980df1be9 0xace06580790565 0xb40fa809b0099) (w 0xb633a81370c46 0xc3a026c16505f9 0x5c41e409b849a 0x18da126c143108a))))) (q (q (q (q (w 0x50c41982d5847a 0x5a427c839e861f 0xcce006848f1392 0x6c0aa85c105b9) (w 0x27240b4876f0d2e 0x556199800d002e 0x215a0b4c2530a79 0x1d3a058c52f0162)) (q (w 0x40418142dd802e 0xdbe27e89388667 0x6421bdc24d002e 0x146c0f586a9020a) (w 0x1682082c2670d52 0x1a7c73141eb858a 0x124c514825e873f 0x6d60da86368763))) (q (q (w 0x2d21d9c24d0669 0x328a1dec4130836 0xbe40be818d0886 0x8bc17a82490636) (w 0x256441e88c71b32 0xa1416280170c7a 0x63624981050666 0x124c0c6839f12bd)) (q (w 0xdec3c283b1002e 0x2b20c6c3b3049a 0x1e45ed85ad1da2 0x3fc06a80ac85f3) (w 0x3ec1898113022a 0x8aa0c6c18d05f2 0x19340ef85ed0472 0x5469b8351038e)))) (q (q (q (w 0x99c05a85b50832 0x7e43528155002e 0xcb41ed4015801a 0xf7c0fc8d89001e) (w 0x5412f81558d4a 0x13bc1968946802b 0x150c6c48d9909e6 0x1e14082891b12b2)) (q (w 0x345bf8017002a 0x366c0668372802b 0x97c082c433143e 0x4b43c24015802a) (w 0x63400a8817094e 0x561268493002e 0x182404e807d0159 0x20405a409d80c6))) (q (q (w 0x18c7d9809d013e 0x27603a88d680c7 0x636289842311ad 0xfd428a841905c9) (w 0x9640f541c78d4e 0x3aa0f5c21f047e 0x211404081eb0086 0x10641db88d712ee)) (q (w 0x13d417289790106 0x6340e3884509a2 0x9344a080eb908a 0x6ba0c6c0150926) (w 0x211417a84d116b6 0xb9404183b712f2 0x8bc126894109ea 0x7ae00a818d12e2))))))) (q (q (q (q (q (q (w 0x7540ed82430085 0x4dc0548e031d22 0x124c0f582b90266 0x2042778fb3031a) (w 0x54126894105ca 0x2a403a81128153 0x25041728083076e 0x39da054c015049a)) (q (w 0x2a446b41338c4a 0x102054c015108a 0x211446b895b1aae 0x2a600a80a9031a) (w 0xb2c146808f00d9 0x474020806500fa 0x10e470c826f061a 0x144c46585831f66))) (q (q (w 0x1b634183130cb6 0x5600a80a91f41 0x2a627784f30439 0x36520c6c071076d) (w 0x340ef41d594ba 0x77e0068aba83b7 0xb3a0f5c00d0545 0x3447941f9801a)) (q (w 0x51e0068146843b 0x2aa0ddc00d0375 0x341b340ab801a 0x176006805c8457) (w 0x74211cc00d0c5d 0x3401741d1801a 0x5de0068176805f 0x752006c00d02b5)))) (q (q (q (w 0x2ac056415b8c7a 0x37606e82fe8157 0x10cc3b180b10156 0x2c609c88448157) (w 0x44c08780c90625 0x25dc162815a8273 0x3a4470889db038e 0x3e8400a810d0176)) (q (w 0x1fe403a82d1076e 0x3e8419988cf027e 0x178c0ed415b92f2 0x11242138586838f) (w 0x4320eac0bb1d22 0xedc0ea4243876e 0x12ec51441d581aa 0x2d847d0892104b3))) (q (q (w 0xd8c279831884cf 0x20c1db813884df 0x94c008826f10ae 0x1304199894f0a42) (w 0x1d72137c95b1f42 0x11dc56280e903ae 0x10b41b184f3084e 0x4d42f88e7c83af)) (q (w 0x113c132810f01d2 0xbf43c48ac503aa 0x233c4ad801513d6 0x243c1938fa10666) (w 0x5fc63c896a826b 0x215c041821d09a2 0xa2c07480ef0eaa 0x1c743e982c1167a))))) (q (q (q (q (w 0x9bc0eb81350e5a 0x259400a816112f2 0x9241338971121e 0x233c4ad884505da) (w 0x4d67d08b610666 0x1c940b780ef0515 0xbb41248c3f0f9a 0x1b41c340ef858a)) (q (w 0x1aec02089db0106 0x94c077897909ea 0x23dc00a894f0a42 0x256c1998845119e) (w 0x148a036cb611f42 0x2fc03683270416 0x5409a897704da 0x1b61338971121e))) (q (q (w 0x3a444d280210229 0x13cc1b2843b0082 0xae40994021885a 0x3a440be858701df) (w 0x16ec1db810f0176 0x4401088570106 0x13044b8822f04fe 0x14840b089791f42)) (q (w 0x40a008c95b129e 0x2ec06481af01de 0x86080821d09a2 0x26e44f5831f1311) (w 0x60c395872d0a82 0xb415c82db0616 0x16ec10e84d10042 0x1cbc3aa88570106)))) (q (q (q (w 0x148400888cf0202 0x99c2208015129e 0xbd44b8806d045e 0x21144ad816112f2) (w 0x467d08b610982 0x1fe402b80650485 0x252c09f81b90572 0x13405d872d0df2)) (q (w 0xbd40088165037e 0x13040b08979108a 0x99c4ad8fa1002a 0x1b4117890f16c2) (w 0x274c32a401192e2 0x8616282f5187e 0x7a41478caf0b3d 0x1cb407489971332))) (q (q (w 0xbb432a810f0e56 0x1d5442b402d8492 0xb446781010e5e 0x25e427a80410106) (w 0x31405f88450042 0x444bb826d0176 0x23dc00a826700da 0x3e845b0895b12ca)) (q (w 0x85434e401192e2 0x1cbc2f083630d2a 0x2540ad402d89ea 0x2d84008884512b6) (w 0x1a7410b81a4809b 0x13cc1b2805787e2 0x276c39785d906c6 0x2d84008804d01d6)))))) (q (q (q (q (q (w 0x23e2008c95b1f42 0x36ec42b80830b5a 0xf9c3e786ab0982 0x256c5b08e831f42) (w 0x13d405e404d8022 0x2d84741805f009a 0x23e2026c01112b6 0x2d8474187c50076)) (q (w 0x1f3c1ae804d0ac2 0x7ca008c95b0022 0x12dc05a403b8792 0x20f2026c4f30152) (w 0x1ffa010c95f0042 0x454089883101aa 0x3ec18981430292 0x4400b89390022))) (q (q (w 0x2562e888be80db 0x2d24067822b0229 0xc4c31a81050a16 0x3bbc5e340a981f6) (w 0x251c193859b14be 0x5c4ac82c51236 0x1e1407d83130656 0x1b40548d310a06)) (q (w 0x440f38011002a 0x2a616e893880db 0x2a05ec4b902a9 0x5c05e80218042) (w 0xb141398e5c817b 0x49415e40c585de 0x3144ae84fd102e 0x5c4af80bd1236)))) (q (q (q (w 0x4b401040bd845e 0x1b41d98503002e 0x2562010c0150022 0x860108011002e) (w 0x197c31d839d02b1 0xb1432a872d1332 0xcdc17183290016 0x5c1d984f50d3e)) (q (w 0x5c00a802112b2 0x3584010c06d0022 0x2f4202406d8022 0x2f600b895905aa) (w 0x5c05e8781118d 0x2f600a80110042 0x257400c874f13c1 0x5c4ac89471b32))) (q (q (w 0x1b405e867906e2 0x66008802105aa 0x8661686b70609 0x40409d8303102d) (w 0x31400b88c7107a 0x6d416e812d0f0a 0x24e2036c01712be 0x1b416e80170746)) (q (w 0x15dc676806c817b 0x540088019017a 0x7d4015812e8023 0xac40fe83410a82) (w 0x16fc1e3401581a2 0x14840b44019810a 0x5415b88568057 0x5625d85210676))))) (q (q (q (q (w 0x87c11980630ff1 0x7fc0ef406392e2 0xf242f08a1b0d2a 0x4740e3869480db) (w 0x23dc03688570c9e 0xdac498406d92ca 0x2f6008808592f2 0x31631e8cd50469)) (q (w 0x66c14d825b04a1 0x3340e740cf84ee 0x1ae035811881a3 0xf7c7098fb30849) (w 0x233a075c4b90a36 0x28f2042c011010a 0x3be28a851b076a 0x190410380a300c5))) (q (q (w 0x1cac077869b12ee 0x21145db82ed132e 0x12ec10080d9010a 0x3e8400888cf1262) (w 0xc42031c6f51282 0x125c790899309da 0x88c136870f0946 0x2161ab82c502ce)) (q (w 0x21438789930539 0x2161ab84290446 0x40649081f106ad 0x24c44b2890f00c6) (w 0x235a031c011119e 0x25041168a3d028a 0xb9c4bc41038dea 0x1c943b387db0206)))) (q (q (q (w 0x3a44228bb70e46 0x4449889210b62 0xa0401d865e8207 0x28f446584930182) (w 0x8944bc809f0102 0x190462a841f043e 0x266439587db0ff2 0x1c744cb8725027e)) (q (w 0xb144228bb705da 0x18c03c810306ae 0x24c447b89711f42 0x233c37a89410022) (w 0x25e435080ee8077 0x2edc39287db18aa 0x8041848977108a 0x24c468e881f0976))) (q (q (w 0x233c37a89410022 0x243c08080638076 0x233c008893112ca 0x25e435081b28207) (w 0x18c490835718aa 0x21145db87250fb6 0x107403c80cb046e 0x24c4467803b0206)) (q (w 0xee37a89410022 0x4e41bc80f90625 0x18e01d89211f42 0x25e4024c04912b5) (w 0x30c04c8ba3129e 0x243c21489710076 0x24c40318357058a 0xd341c440998022)))))))) (q (q (q (q (q (q (q (w 0xd6c570895b129e 0x10a401d8979108a 0x444988357058a 0xc9c2cd87128187) (w 0x42c05d8049129e 0x2744988357121e 0x444988357058a 0x4ba04ec03b0186)) (q (w 0x1fe401a807d02ea 0x148c3d181170926 0x253c1a182a50b36 0x220404180d50092) (w 0x207c0618845013a 0xe41ab82c50132 0x243c03184410852 0x1bd44a080111262))) (q (q (w 0x2cba01ac9710076 0x3e82024c49f07d2 0xd601d803501fa 0x43a031c3790075) (w 0x18c18980cd01f2 0x33c4ad40638076 0x256a04cc0350076 0x211461d897902ee)) (q (w 0xd401d809901d2 0x18c49083570852 0x80201ac0111262 0x207a01dc4bb01de) (w 0x25940808d1d1df2 0x233c48780111262 0x24c11c892080c7 0x259447b89791f42)))) (q (q (q (w 0x243c37a89411262 0x207a049c011119e 0x250404ccd1d0472 0x1f34071409d8dea) (w 0x72c0a787690f5a 0x2fc35f81a7039a 0xb14048808502ce 0x2484214835702c6)) (q (w 0x8bc0498679013a 0x23dc4b8806301d2 0x1bd401a893112ca 0x233c1248011121e) (w 0x3444d5817c80c7 0xb0c089810f0176 0x21677c88cf103e 0x25dc5168999024d))) (q (q (w 0x207c0d083090e3a 0x8e412486f51282 0x18c467808501d2 0x207a042c6f51282) (w 0x25e43508d1d0076 0x18c37a8941010a 0x155c3ad894e8077 0x176430786110b32)) (q (w 0x444988429006a 0xec0804063841a 0x444988965119e 0xbec4bb403b921e) (w 0xbd4275895b018a 0x25e401d86f5006a 0x25c442280111262 0x1a6c18e80ea810b))))) (q (q (q (q (w 0x146c27883bc8123 0x7dc1b040938a2a 0x17412283c1134a 0x116405181d1002a) (w 0x36644a78967040e 0x80406c809112ee 0x2147d081230976 0xd437a89411242)) (q (w 0x3c200ac9710076 0xd5c487896511ee 0x2114008893112f2 0x17241b482688123) (w 0x10c047409d848e 0xb2c0f7807f1636 0xa7a021c137025e 0x26a047c695013a))) (q (q (w 0x202c13481530b9e 0x1cc45168a4d0f4e 0x152c4a581e10e5a 0x68c05d808f05c6) (w 0x1ac47c810d006e 0xef423c864f0236 0x259447b851307e6 0x256c09f87f91afa)) (q (w 0x207c1ab82c5108a 0x5401d808505e6 0x243c4b880111262 0xde01a86f51282) (w 0x3240d182ad0aa9 0x1a1404080431d22 0xdc51e84f70a1a 0x1fe40e980391afa)))) (q (q (q (w 0x36644a78521027e 0xec1ab884512b6 0xd4179881f12e2 0x2140088931002a) (w 0xba201bc6f51282 0x1fe401b888101aa 0xbcc40f8845027e 0x4449880150076)) (q (w 0x2ec174403792e2 0x1fe401b849304da 0x541ab8845027e 0xec008893112e2) (w 0x120451e8e64802b 0x24449040378d42 0x81c02e84588087 0x48c1d0800503a2))) (q (q (w 0x1606c82010882 0x36400280a30a01 0x447d0803b0966 0x5437a89410846) (w 0x1657e87f90086 0x24c400284930829 0x441908977058a 0x25e437a8941002a)) (q (w 0xc2c5018c52800b 0x2bf461687f88087 0x250400a80050d42 0x8fc031405d8dea) (w 0x104429d8afd0ff2 0x12fc4ed8921147a 0x1a8402e84930976 0xec00a8fa1000a)))))) (q (q (q (q (q (w 0xd437a8941121e 0x25dc11c81fa800b 0x5637a89410022 0x31201dc0b1103d) (w 0x13ac47188cf05ea 0x25c47d08015108a 0x444988979006a 0x2ec0438e9080bb)) (q (w 0x8840378881021a 0x266418581e5043e 0x1f6c3e9873315b6 0x233c1628c5505ea) (w 0x18f47d08845017a 0x1dc02e832112ee 0x23dc4bc819f083e 0xd4008893112ca))) (q (q (w 0x17637a8941000a 0x24c44678eef13cd 0x3e8400a82c50022 0x2114002819f00ee) (w 0x3a44046808880c7 0x220419c819c80d7 0x107c060806b021a 0x25c04f406b80ee)) (q (w 0x28f404083310032 0x1dc031806b1196 0x36644a7819f083e 0xd44b88fa1002a) (w 0x17437a8941000a 0x39c0288dae802b 0xf0c1dd849f00d2 0x39940f683ed147a)))) (q (q (q (w 0x1fe403b8037141a 0x1420e83710076 0x250402e80150d42 0x171c6c840198dea) (w 0x1a8400c8035941a 0x2504002805d002a 0x8f431c40058dea 0x1400b8526802b)) (q (w 0xee00883fc8033 0x640028017102d 0x14616e80048033 0x7c481405d868a) (w 0x1a9431c80150476 0xdbc0054015812a 0x1400b805d0a06 0x8e400c400b8032))) (q (q (w 0x92c002406380ba 0x30ec41e406980c6 0x1fca035c0e90852 0x1e8c24987350126) (w 0xcac4a382a50a46 0x4e4035895f0d3e 0x10a416280171216 0x2c02e803b00d2)) (q (w 0x5aa034c0050032 0x1e446381150176 0x17f2035c01701fa 0x45405d884913ce) (w 0x1a4035807903c6 0x17400c80050076 0x20f200cc00b058a 0x255448d890b01e2))))) (q (q (q (q (w 0xa14002801700c6 0x4600883fd0016 0xee00b8d3512bd 0x46008805d000a) (w 0x366400b8d61128d 0x2c00280190022 0x2e002801712b2 0x29c2ee8ab70a95)) (q (w 0x1437f800a8023 0x251a002c051068a 0x5240ee400b802e 0x14603c81148033) (w 0x17cc2fa83f309ad 0x17d41fb80a080bb 0x13bc05a40638be6 0x1ae20c821a80d3))) (q (q (w 0x104412e801100a5 0x4635083470aae 0x14e1af83170431 0x104427b800d1b6d) (w 0x21612088d6801b 0x36350800d00e5 0xd12039c0d91cd9 0xe0462340878286)) (q (w 0x18405640899a72 0x120410980b480c3 0x3d32046c6a10e82 0x1224056408f8d42) (w 0x18d2048c76306c6 0x2eb2011c0050046 0x8c18a8941181a 0x375a011c13d000a)))) (q (q (q (w 0x2eb2049c0050526 0x356c1b588cf06aa 0x1ac42374095800a 0x1404a86790a06) (w 0x25e252883c812b 0x231c00280470115 0x22e04a8017012e 0x61c1e682a104f9)) (q (w 0x22c37a86351c82 0x141fe80df0882 0x129424889788117 0x22401788cf108a) (w 0x22c1a284b9087e 0x8c00283fd01be 0x18b413d4023827a 0x14072829305b2))) (q (q (w 0x2260028006805f 0x39426389af0125 0xa24672408b800a 0x13c0e14093800a) (w 0xd040f780ad00ce 0xe4415a825505c2 0x9f41e682790472 0x5ec011865701be)) (q (w 0x2ac4ad404f800a 0x10404884fe812b 0xc8c15d809512b6 0x1428186790866) (w 0x9847d0409194ce 0x2441fe80051282 0x13c5b0409186d6 0x139c1db8472809f))))))) (q (q (q (q (q (q (w 0xff421982970576 0xf440f4095800a 0xdc7d984b312e2 0x141e5813f0ff2) (w 0x11b429b8152806f 0x2afc1a681730e12 0x442f089710aaa 0x6240c5895b0a42)) (q (w 0x28ac30c861f049e 0x264c4cc87a71176 0x1cac3968731132e 0x118413f811f006e) (w 0x25e451e82ed01e6 0xcec1e588570792 0x11c4b2890f010e 0x211400280df0046))) (q (q (w 0x2440278979012a 0xa2c0c58f0e8023 0x47c39382f7051e 0x10f4113832504fe) (w 0x109c4324037870a 0x4400388ce807b 0x6c5a44011800a 0x1407d8297015a)) (q (w 0x37401186571a22 0x6e00888ff008e 0x1345a480fb0159 0x374023801b0322) (w 0x3bf200dc01107fa 0x136417780e51c76 0x11e00b882f000a 0x11c19a82390a55)))) (q (q (q (w 0x6c00880170046 0x257c69a80a88037 0x231c00d8011002e 0x140038011002e) (w 0x2b403881a8800f 0x6e00283d28023 0x6540fc827503b5 0x19c0e481c5059a)) (q (w 0x65c0fc4023800a 0x440388179038a 0x141c88023015a 0xd7469280b48023) (w 0x8e4ad815100aa 0x92026c35707f9 0x13e002838301ae 0x2b202ac00704bd))) (q (q (w 0x1406b8d6b065e 0x1c108827c80cf 0x1c644904087800a 0x934003891f122e) (w 0x256002827a8123 0x39204bc00504f9 0x1406d409b800a 0x27e0028256813b)) (q (w 0x602050c00502e1 0x1414940a7800a 0x2ae00281ea8153 0x1d92058c00505ad) (w 0x1416f40bb800a 0x2fe00282ea817b 0x98a05cc0050171 0x141c540c3800a))))) (q (q (q (q (w 0x32600283a4818b 0x192a066c005074d 0x1401f40cf800a 0x34600283d4807f) (w 0x9aa06ac00507ad 0x1418a40d9800a 0x37600283ca81b7 0x35a00ec0050039)) (q (w 0x1406f40d7800a 0xa6002802881bf 0x5ea071c005050d 0x141d440e5800a) (w 0x3ae002833e81cf 0x5e2077c0050381 0x141d540f1800a 0x3f6002840281f3))) (q (q (w 0x2da080c0050601 0x140ab40b7800a 0x1600280e08207 0x25c2010c6a70041) (w 0x182070c9751a6a 0x18606b810d1afa 0x21145f786a10069 0x4161268344806b)) (q (w 0x35401f85db03b5 0x24c38c895b000e 0xfe09e85af0d4e 0x24e05683b70ad5) (w 0xb945eb86050a25 0x29c04185ab0012 0x1c6429789db0aae 0x2e421d82828013)))) (q (q (q (w 0x35c0048093013e 0x34422813b103e 0x1c644ad85210aae 0x341f140098cae) (w 0xff438c895b0aae 0x414048803f0012 0x4433580868013 0x36072802b04a6)) (q (w 0x19468480690081 0x402008c58301ae 0x5c4b8402b800e 0x32004c00912b2) (w 0x34c44ad400d80a6 0x17bc09e800d007f 0x3608286790012 0x256a032c0670ff1))) (q (q (w 0x14c01540698656 0x17bc006865700d2 0x3608286790012 0xa9c36e80a50341) (w 0x286c1cb824f057e 0x21e067890e80d3 0xfe082803f0279 0x2a409f80110ff1)) (q (w 0x4600b85ef0982 0x62c7c6861914dd 0x2464dc899705de 0x4f4422801117dd) (w 0x24082803f002e 0x256c6b0890a8023 0x5c029890e807f 0x19e400485ef007e)))))) (q (q (q (q (q (w 0x20c018403f820a 0x1ec01380b70162 0x7408a8d6b004a 0x195c2f780d701f6) (w 0xf1440b803f06e2 0x256c117800704be 0x4140048011001a 0x1adc4ed80d2803b)) (q (w 0x17bc33c86ab11ae 0x8bc1e2881f0cae 0x7400b8025908a 0x414006800704be) (w 0x2fba006c0090022 0xcac008c84501f2 0x57a00ec105010e 0x1fe44d4846d083e))) (q (q (w 0xbbc079813f09d6 0x10a44ad855b108a 0x414006805507fa 0x20f403b85a4804f) (w 0x5c40b801701fa 0x13411783c5004e 0x34004801d00aa 0x740f3890e803b)) (q (w 0x9e015895a803b 0x242f7800703f6 0xcac00e8371001a 0xc600689308057) (w 0x28043658045088d 0x18f421489b90122 0xafc07680f50326 0xbc4000403f858e)))) (q (q (q (w 0x5341cc86df0316 0x1bdc39c87a10356 0x24117824d023e 0x1cfc1bf4001858e) (w 0x1d642708463008a 0x44dc803f1402 0x18f459d8965023e 0x8bc1e2801d0326)) (q (w 0x7ec09e802b0012 0x3d40038921001a 0x1a2000c03101da 0x26645678abf06da) (w 0x1cac39685cd132e 0xbbc31e894b0086 0x9c201fc22f078a 0x1d4c3d081d90356))) (q (q (w 0x47c3e086f70e72 0x1b02021c009049a 0x89c01b86cb0412 0x265c4c989b90122) (w 0x477e84e10086 0xf1401f82bf058e 0x2cec177822f0326 0x24844b2813d0852)) (q (w 0x47c003803103f6 0x24015800d049a 0xf9409e4001803a 0x1c0068001002e) (w 0x35c6b580b68063 0xf1401f88170572 0x47c117819312aa 0x2cec21480170bde))))) (q (q (q (q (w 0x97c006801d07fa 0x1c004802b0002 0x4448740018062 0x3f40c6810e801b) (w 0x24c400ecfa101ae 0xdc401c80268057 0xac00680090bde 0x3619580071242)) (q (w 0x44bc8023121d 0x19c2124023801a 0xebc01680c10a26 0x13d402080030d06) (w 0x3e8427a80410106 0x8c1b8897912b6 0x44a080090bde 0xe498800d049a))) (q (q (w 0x127c1ca83bf1479 0x107c03b88cb0166 0x156c42288d71b62 0x156c6d880c10a42) (w 0x243c4ad8fa10a42 0x44a089790bde 0x286a011c009049a 0x258c0c5824f09c6)) (q (w 0x28ac1458985053a 0x265c4c9873103b2 0x1bdc37e89eb1332 0x3cc1ab84290df2) (w 0x1964102402785da 0x1d444f589990f4e 0x1d2c38e87210e4a 0xafc1f582270462)))) (q (q (q (w 0x62c117830b12c6 0x89c1ba8228805b 0x1cc44cb86fb0f4e 0x6c402d802d0e56) (w 0x8bc1ab84290372 0xb601382ed01e6 0x1b9c0db805b0141 0x76450d87030316)) (q (w 0xd3c4f58999071a 0x91c45d88e70e3a 0x258c15c82bf012a 0x8bc1ab85250616) (w 0x24006802705da 0x51a018c15d023e 0xd340c482470206 0x265c37d8a2b0516))) (q (q (w 0x57407180310e56 0x149407982ed005a 0x14840068009023e 0x259406b895b108a) (w 0x2484001802312f2 0xe7d080070002 0xc00b800112bd 0xc12683451a6a)) (q (w 0xe00b88c68003 0x60448001119e 0x14c2003c0330309 0x27408a40098002) (w 0x344c31b400d815a 0x6a011cb610cf2 0xb65b080230ee2 0x3ec42880670fd9))))))))) (q (q (q (q (q (q (q (w 0x352a016cb61005a 0x2d841b880fb00ce 0x224416402d805a 0xb41bb40318286) (w 0x6c14c402d868a 0xde00b80338c6e 0x253a016c02d07f9 0x3645d640398002)) (q (w 0xb409e83571242 0xe4c38380b4807f 0x32c03c82b3081a 0x52c03240418002) (w 0x37c0518041017e 0x128415540418002 0x195c0168041103e 0x195c35680191242))) (q (q (w 0x25c40168679007e 0x10604488ce807f 0xc2021c0891199 0xdf4579403f807e) (w 0x11601f813d01b2 0x11409e837d123d 0xb4230803f009a 0x19e40da8d10808b)) (q (w 0xfe0228657007e 0x116016801904bd 0x1a029c089118d 0x22c017845f0b6e) (w 0xb2003c001098e 0x1a017c04106d6 0x1e00080c50136 0x1c0a487711039)))) (q (q (q (w 0x15614c8636800f 0x1c00080171ab6 0x1e017803f027a 0x8e00386570045) (w 0x41a01fc0470059 0x2fc0448f5300ce 0xbc011803f0002 0x640294007800e)) (q (w 0xbc00b802d0496 0x18b46704007800e 0x2e000800a8033 0x17bc0628017105d) (w 0xbc09e8001000e 0x1abc31a802e8047 0x1c2f780230cae 0xd1401880450cf2))) (q (q (w 0x253437f894e800f 0x31a011c001000e 0x10cc00780df01ba 0x8446b400f8002) (w 0x25c442280070dfe 0x86003813d1a62 0x210c07780fd0b85 0x1c00e86ff0c6e)) (q (w 0x1c12c8bee805b 0x34241728512805f 0xc606b86ff0846 0xfe2ec836300ad) (w 0x1bc02486071dcd 0x298403b83b700fa 0x35c37f83e707f2 0xee431040458846))))) (q (q (q (q (w 0x20c04087d30692 0xae426882e51306 0xc9c21180310a26 0x1bfc4908045121e) (w 0x256a018c001000e 0x276c1728e11007e 0x4fc3fc8031097e 0x4ec40f827f0046)) (q (w 0x211400386ff005e 0xb401080070dfe 0x8401b89708043 0xca010c001005a) (w 0x8402080170dfe 0xff40008007005a 0x8e06f81148043 0x82016c099000d))) (q (q (w 0x7dc0c2402f86d6 0x26c09b8005012a 0x129401040058002 0x22401788ce8043) (w 0x2f43168004805f 0x1c37f802e800b 0xc606f8050805f 0x10c01780211085)) (q (w 0x17bc0274021805e 0x207c09e80c30042 0x2482017c8450276 0x744ad800f004a) (w 0xbc1fe8021000e 0x6a007c089119e 0x6e1fe80210bde 0xa6407780fd0a55)))) (q (q (q (w 0x842f786370036 0x3e000800f002e 0x253a00dc2b906b5 0x3e82005c0010016) (w 0x760038d3101b2 0x8e462c835b1079 0x143c0078021002e 0x2c01680070a06)) (q (w 0x1294007401d803a 0x2482012c8cf108a 0x140c1ab850f002a 0x1e0078461000e) (w 0x400783071231 0x39c00d883c802b 0x3f46b58071015a 0x1c007802101ae))) (q (q (w 0x5600a8007802e 0x7400a80071189 0x20f2003c001004a 0x3c48d8817041e) (w 0x740128007002e 0x2dac0a08e88800f 0x17342e581210fa6 0xc0124015858e)) (q (w 0x4ac16980148007 0x1bbc00182ef0dc6 0xd5c214863d0b36 0x1c117800b04be) (w 0x47c0078021003a 0x40b6834a8007 0xe0448002800f 0x406680f10031)))))) (q (q (q (q (q (w 0x2d402f8da68017 0x1ac305808e801f 0x9dc2eb86a1092a 0x6ec00540158002) (w 0x1a8403580310d1e 0x37406f82770bae 0x1e41c7800e8033 0x3e06e80df052a)) (q (w 0x25da00dc0750229 0x6c00f87f916e6 0x3c487800b0572 0x37c05d801912e2) (w 0x233c4bc894f0472 0x2504015846112b6 0x2e00180010dea 0x256c00a80851089))) (q (q (w 0x7ec37a894112f2 0xc01584610016 0x3ac0cb8128801f 0x562a6855319ae) (w 0x172402e804b0679 0x3ac0de85548033 0x93c031401b812e 0x7fc0c785d50522)) (q (w 0x6400a801b0156 0x26fc4c2834d09a2 0x32442280e905da 0x1e6406b87f900ea) (w 0x207c7af87350de2 0x1d843d18f210e0a 0x125c25184a70e3a 0x47c29180290212)))) (q (q (q (w 0x233c4bc895b12ca 0x1344b8859b0852 0xc9c007802b08c2 0x97c4a78011121e) (w 0x22400080030016 0x3e07d83ac8017 0x4600182030015 0x2c1fe82d5001d)) (q (w 0x2d6406f8110801f 0x2c0088d35066a 0x2ccc02c8958802b 0x3c19a83570012) (w 0x34d41cd8017002a 0x26005801105aa 0x8c005871b0021 0x3ec07f800c801f))) (q (q (w 0x26004800b05aa 0x20ea006c30f0015 0x50c006895900b2 0x241fe8345009a) (w 0x34d41cd8017001e 0x26000800b0022 0x2c00480ef0c6d 0x1cc01e84b28013)) (q (w 0x17c15484b28017 0x232006c0dd01a2 0xc301400f80d6 0x566608b608023) (w 0x1600480010009 0x4637980150021 0xc00886ff12f1 0x6669a8920802b))))) (q (q (q (q (w 0x5400c80dd001d 0xc070400f8022 0xd4a007c011001e 0x3e82008c0030472) (w 0x21c0088d35001a 0x64492400d820a 0x360018105001a 0x2d84008c01700a9)) (q (w 0x3c00683710bde 0x233a00ac0010012 0x4f406d8001003e 0x660018978802f) (w 0x248449882591f41 0x3a4005401b802a 0x1fe43b08fb300c2 0xc7c15c8ba50c42))) (q (q (w 0x166c25d8201000a 0x241b880bf01ba 0x6c01c8fa10002 0x54006800f002e) (w 0x22002c0891242 0x3c2f780010022 0x16002800d06e2 0x3e8c009400b8882)) (q (w 0x3dc1ae8e8302a2 0x6b45b380ad12b6 0x2d8448784f50d06 0xd4487400d8032) (w 0x1c1ac80c0801f 0x2692003c00b0a26 0x20425f891d015e 0x30940038a3d09e2)))) (q (q (q (w 0x1fe420f8077021a 0x207c06b895b027e 0x3c48788450276 0x1e7c51e8518800f) (w 0x3404480068017 0x19a003cb610032 0x211409f87f90d06 0x367d0801916c2)) (q (w 0x1ac09f800b0ff1 0x64350895b092a 0x89a005c84516c2 0xb1c392868d0932) (w 0x24f40cc87ad0f46 0x14004859b045e 0x76c157806c801f 0x342409881ff00fe))) (q (q (w 0xb1c15f83eb026e 0x4606b89650572 0x1411782a50a65 0x342451e40138012) (w 0xe5c00982b90022 0x3cc013800f07ee 0x125c251849305da 0x23dc4ad84290a46)) (q (w 0x1406b8965129e 0x1fe442280010012 0xc9c026859b174a 0x240028931129e) (w 0x233c00589710002 0x1c006801916c2 0x23b434740098112 0x175c350806b0c1e))))))) (q (q (w 0x256c4b8872d092a 0x148c362863b0b32 0xb242538a6b16ee 0x1342148009103e) (w 0x1c193800d1262 0x145b08019129e 0xc082803b0002 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h16 h28 h32 h44 h51 h52 h58 h59 h64 h76 h79 h92 h108 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752872 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1130 21),Z2025,Z2888⟩,⟨⟨Z288,Z4021,Z288,Z288⟩,Z1352,(R u101 Z2304 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z548 76),Z4102,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1592,(R Z2434 u79 79),Z3515⟩,⟨Z929,(R (R Z1843 u44 44) u52 52),Z2696,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3959,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1187 32),Z2056,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,Z1447,Z2345,Z3298⟩,⟨⟨(R (R Z670 u69 69) u79 79),(R Z4121 u60 60),(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1723,(R u121 Z2516 121),Z3577⟩,⟨Z981,(R u101 Z1895 101),Z2767,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3976 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1227,Z2117,(R u57 Z3112 57)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,(R u32 Z1511 32),Z2371,Z3327⟩,⟨⟨(R u16 Z786 16),(R Z4138 u60 60),(R u16 Z786 16),(R u16 Z786 16)⟩,Z1758,(R Z2592 u122 122),Z3658⟩,⟨Z1031,(R u101 Z1939 101),Z2799,Z3873⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4001,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1293,Z2170,(R Z3183 u58 58)⟩,⟨⟨Z502,Z4085,Z502,Z502⟩,(R Z1550 u96 96),Z2394,Z3471⟩,⟨⟨Z896,Z4154,Z896,Z896⟩,Z1801,Z2679,Z3718⟩,⟨Z1076,(R u101 Z1987 101),Z2849,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1144 21),Z2031,Z2906⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2316 101),Z3247⟩,⟨⟨(R u76 Z593 76),Z4106,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u32 (R u16 Z1609 16) 32),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨Z936,Z1854,(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1195,(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4042,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),Z2353,Z3307⟩,⟨⟨(R u16 Z687 16),Z4125,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1727,Z2548,Z3613⟩,⟨Z988,(R u37 Z1906 37),Z2776,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3980 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1239 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z486 76),Z4059,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u32 Z1516 32),Z2375,Z3335⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4142,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1762,Z2630,Z3665⟩,⟨(R Z1041 u92 92),Z1958,Z2806,Z3877⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4007,(R u76 Z176 76),(R u76 Z176 76)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3198⟩,⟨⟨Z512,(R Z4089 u51 51),Z512,Z512⟩,(R u32 Z1557 32),Z2400,Z3491⟩,⟨⟨Z901,Z4158,Z901,Z901⟩,Z1811,Z2683,Z3724⟩,⟨(R u21 Z1083 21),(R u101 Z1997 101),Z2855,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1158 85),Z2045,Z2910⟩,⟨⟨(R u16 Z358 16),Z4029,(R u16 Z358 16),(R u16 Z358 16)⟩,(R Z1367 u59 59),Z2325,(R Z3260 u123 123)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4112,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2482 u108 108),Z3564⟩,⟨(R Z962 u51 51),(R Z1868 u108 108),(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3968 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,(R u57 Z2080 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z446 65),Z4046,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1488 85),Z2361,(R Z3315 u96 96)⟩,⟨⟨(R Z720 u80 80),(R Z4130 u60 60),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1750,(R (R Z2563 u52 52) u58 58),Z3617⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),Z2791,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3986,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1251 57),Z2148,(R u121 Z3144 121)⟩,⟨⟨Z492,Z4063,Z492,Z492⟩,Z1533,Z2382,Z3359⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4146,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1774,(R Z2644 u123 123),Z3680⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z2826,Z3881⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4011 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1319,(R (R Z2217 u108 108) u123 123),(R Z3206 u122 122)⟩,⟨⟨Z530,Z4094,Z530,Z530⟩,(R u32 Z1561 32),Z2411,Z3501⟩,⟨⟨Z908,(R Z4162 u60 60),Z908,Z908⟩,Z1818,Z2687,Z3752⟩,⟨(R u85 Z1105 85),Z2009,Z2863,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1168 85),Z2051,(R u57 Z2925 57)⟩,⟨⟨Z402,Z4033,Z402,Z402⟩,(R (R Z1390 u92 92) u123 123),Z2336,Z3292⟩,⟨⟨(R Z640 u5 5),Z4116,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2486 u80 80) u108 108),Z3570⟩,⟨Z970,(R u101 Z1889 101),Z2753,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3972 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1218,(R u121 Z2102 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z455,Z4051,Z455,Z455⟩,Z1500,Z2367,Z3319⟩,⟨⟨(R u16 Z779 16),(R Z4134 u51 51),(R u16 Z779 16),(R u16 Z779 16)⟩,Z1754,Z2583,Z3652⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1934 101),Z2795,Z3861⟩⟩,⟨⟨⟨Z151,Z3996,Z151,Z151⟩,(R u121 Z1274 121),(R (R Z2166 u108 108) u122 122),Z3167⟩,⟨⟨(R u76 Z498 76),Z4081,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1545,Z2388,Z3424⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4150 u51 51),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1797,Z2675,Z3712⟩,⟨(R u85 Z1065 85),(R u37 Z1974 37),Z2838,Z3885⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4016,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1338 u92 92) u122 122),Z2276,Z3211⟩,⟨⟨(R u76 Z541 76),(R Z4098 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1566,Z2420,Z3509⟩,⟨⟨Z923,(R Z4166 u60 60),Z923,Z923⟩,(R (R Z1839 u44 44) u52 52),Z2691,Z3760⟩,⟨(R u85 Z1109 85),Z2019,(R (R Z2884 u52 52) u64 64),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1131 21),Z2028,Z2897⟩,⟨⟨Z291,Z4022,Z291,Z291⟩,Z1353,(R u101 Z2310 101),(R Z3237 u59 59)⟩,⟨⟨Z554,Z4103,Z554,Z554⟩,Z1597,Z2435,Z3517⟩,⟨Z930,(R (R Z1844 u44 44) u52 52),Z2697,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1189,Z2057,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),Z2346,Z3301⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1724,Z2537,Z3578⟩,⟨Z982,(R u101 Z1898 101),Z2768,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3977 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1229 u96 96),Z2124,(R u57 Z3117 57)⟩,⟨⟨Z478,Z4056,Z478,Z478⟩,(R u32 Z1512 32),Z2372,Z3328⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4139,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1759,(R Z2593 u122 122),Z3660⟩,⟨(R Z1036 u92 92),(R u101 Z1940 101),Z2802,Z3874⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,Z1294,Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z503,Z4086,Z503,Z503⟩,Z1553,Z2395,Z3473⟩,⟨⟨Z897,Z4155,Z897,Z897⟩,Z1808,Z2680,Z3719⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),Z2850,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1154,Z2042,Z2907⟩,⟨⟨(R Z322 u5 5),Z4026,(R Z322 u5 5),(R Z322 u5 5)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2317 101),Z3252⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z4107 u51 51),(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2464,Z3525⟩,⟨Z941,Z1860,(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3964 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1197 32),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),(R Z4043 u51 51),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1481 85),Z2356,(R Z3312 u96 96)⟩,⟨⟨Z715,(R Z4126 u51 51),Z715,Z715⟩,Z1729,Z2551,Z3614⟩,⟨Z989,(R u37 Z1907 37),Z2777,Z3831⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3981,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z488 76),Z4060,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1518,Z2376,Z3337⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4143,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1763,Z2639,Z3666⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),Z2814,Z3878⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4008,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3199⟩,⟨⟨Z525,(R Z4090 u51 51),Z525,Z525⟩,(R u32 Z1558 32),Z2401,Z3495⟩,⟨⟨Z903,Z4159,Z903,Z903⟩,Z1813,Z2684,Z3737⟩,⟨(R u21 Z1085 21),(R u101 Z1998 101),Z2856,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1159 85),Z2046,Z2911⟩,⟨⟨(R u16 Z370 16),Z4030,(R u16 Z370 16),(R u16 Z370 16)⟩,Z1378,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4113,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2483 u80 80) u108 108),Z3566⟩,⟨Z967,(R Z1869 u108 108),(R u101 (R u85 Z2742 85) 101),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3969 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1202 32),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u65 Z447 65),(R Z4047 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1490 85),Z2362,(R Z3316 u96 96)⟩,⟨⟨(R Z721 u80 80),Z4131,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1751,(R (R Z2565 u52 52) u58 58),Z3619⟩,⟨(R Z1012 u52 52),(R u37 Z1913 37),Z2792,Z3840⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3991,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1265 121),Z2152,(R u121 Z3150 121)⟩,⟨⟨Z495,Z4064,Z495,Z495⟩,Z1536,Z2383,Z3385⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4147,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1783,(R Z2645 u123 123),Z3707⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),(R Z2829 u51 51),Z3882⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4012 u60 60),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1331,(R (R Z2219 u108 108) u123 123),(R Z3207 u122 122)⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,(R u32 Z1562 32),Z2413,Z3505⟩,⟨⟨Z920,Z4163,Z920,Z920⟩,Z1822,Z2688,Z3756⟩,⟨(R u85 Z1106 85),Z2011,(R (R Z2880 u52 52) u64 64),(R Z3911 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3956,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1170 85),Z2052,(R u57 Z2926 57)⟩,⟨⟨(R Z403 u80 80),Z4034,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1391 u92 92) u123 123),Z2340,Z3293⟩,⟨⟨Z651,(R Z4117 u51 51),Z651,Z651⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2487 u80 80) u108 108),Z3572⟩,⟨Z971,(R u101 Z1890 101),Z2764,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3973 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1220,(R u121 Z2106 121),Z3105⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,(R u32 Z1501 32),Z2368,Z3321⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4135,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1755,(R Z2588 u122 122),Z3653⟩,⟨Z1016,(R u101 Z1936 101),Z2796,Z3866⟩⟩,⟨⟨⟨Z157,Z3998,Z157,Z157⟩,(R u121 Z1277 121),(R (R Z2167 u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u76 Z499 76),Z4082,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1546,Z2389,Z3447⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4151 u51 51) u60 60),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1798,Z2676,Z3713⟩,⟨(R u85 Z1066 85),Z1983,Z2839,Z3886⟩⟩,⟨⟨⟨Z190,Z4017,Z190,Z190⟩,(R Z1339 u122 122),(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z542 76),Z4099,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1569,Z2425,Z3510⟩,⟨⟨Z924,Z4167,Z924,Z924⟩,(R Z1840 u44 44),Z2692,Z3762⟩,⟨(R u85 Z1111 85),Z2022,(R (R Z2885 u52 52) u64 64),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1133 21),Z2029,Z2899⟩,⟨⟨Z293,Z4023,Z293,Z293⟩,Z1355,(R u101 Z2311 101),Z3245⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,(R (R Z1600 u79 79) u96 96),(R u16 Z2439 16),Z3519⟩,⟨Z932,Z1845,Z2698,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3961 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1191 32),Z2060,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z417 1),Z4040,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1456 21),Z2347,Z3302⟩,⟨⟨Z677,Z4123,Z677,Z677⟩,Z1725,Z2541,Z3579⟩,⟨Z983,(R u101 Z1901 101),Z2770,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3978 u60 60) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1230 u96 96),Z2135,(R u57 Z3118 57)⟩,⟨⟨Z479,Z4057,Z479,Z479⟩,(R u32 Z1513 32),Z2373,Z3331⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4140,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1760,Z2626,Z3661⟩,⟨(R Z1039 u92 92),(R u101 Z1941 101),Z2803,Z3875⟩⟩,⟨⟨⟨Z174,(R Z4003 u51 51),Z174,Z174⟩,Z1305,(R (R Z2191 u44 44) u59 59),Z3193⟩,⟨⟨Z504,Z4087,Z504,Z504⟩,(R u32 Z1554 32),Z2398,Z3475⟩,⟨⟨Z898,(R Z4156 u60 60),Z898,Z898⟩,Z1809,Z2681,Z3721⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),Z2851,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1156 85),Z2043,Z2908⟩,⟨⟨Z333,(R Z4027 u51 51),Z333,Z333⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2320 101),(R Z3258 u123 123)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4110,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1659,Z2469,Z3540⟩,⟨Z944,(R Z1865 u108 108),(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3965 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1199 32),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4044,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1482 85),Z2358,(R Z3313 u96 96)⟩,⟨⟨(R Z718 u80 80),Z4128,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1732,Z2560,Z3615⟩,⟨Z990,(R u37 Z1908 37),Z2778,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3982,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1245 57),(R Z2142 u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z489 76),Z4061,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1519,Z2379,Z3339⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4144,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,Z1765,(R Z2641 u123 123),Z3668⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),Z2815,Z3879⟩⟩,⟨⟨⟨Z179,Z4009,Z179,Z179⟩,(R Z1313 u58 58),(R Z2196 u59 59),Z3200⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R u32 Z1559 32),Z2406,Z3496⟩,⟨⟨Z904,Z4160,Z904,Z904⟩,Z1814,Z2685,Z3739⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),Z2858,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1166 85),Z2048,(R u57 Z2923 57)⟩,⟨⟨(R Z400 u80 80),(R Z4031 u60 60),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1384,Z2330,(R Z3263 u123 123)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4114,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2484 u80 80) u108 108),Z3568⟩,⟨Z968,(R Z1870 u108 108),(R u101 (R u85 Z2745 85) 101),Z3816⟩⟩,⟨⟨⟨Z87,(R Z3970 u79 79),Z87,Z87⟩,Z1214,(R u121 Z2096 121),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1493 85),Z2365,Z3317⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1752,(R (R Z2567 u52 52) u58 58),Z3620⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1932 101),Z2793,Z3841⟩⟩,⟨⟨⟨Z139,Z3992,Z139,Z139⟩,(R u121 Z1268 121),Z2161,Z3155⟩,⟨⟨(R u76 Z496 76),Z4079,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1543,Z2385,Z3412⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4148 u51 51),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1788 u51 51),(R Z2646 u123 123),Z3708⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),(R Z2832 u51 51),Z3883⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4013,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2220 u108 108) u123 123),(R Z3209 u122 122)⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R u32 Z1563 32),Z2414,Z3506⟩,⟨⟨Z921,Z4164,Z921,Z921⟩,Z1825,Z2689,Z3758⟩,⟨(R u85 Z1107 85),Z2016,(R (R Z2881 u52 52) u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3957,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1171 85),Z2054,(R u57 Z2927 57)⟩,⟨⟨(R Z404 u80 80),Z4036,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1392 u92 92) u123 123),Z2341,Z3295⟩,⟨⟨Z654,Z4119,Z654,Z654⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3574⟩,⟨Z972,(R u101 Z1891 101),Z2765,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3974 u51 51) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1221,(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z466,Z4053,Z466,Z466⟩,(R u32 Z1503 32),Z2369,Z3322⟩,⟨⟨(R u16 Z781 16),Z4136,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1756,(R Z2589 u122 122),Z3654⟩,⟨Z1019,(R u101 Z1937 101),Z2797,Z3868⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,Z1282,(R Z2168 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z500 76),Z4083,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1547 u96 96),Z2390,Z3449⟩,⟨⟨Z883,(R Z4152 u51 51),Z883,Z883⟩,Z1799,Z2677,Z3715⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),Z2840,Z3896⟩⟩,⟨⟨⟨Z284,Z4018,Z284,Z284⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2284 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z546 76),Z4100,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1571,(R Z2430 u79 79),Z3512⟩,⟨Z925,(R Z1841 u52 52),Z2693,Z3763⟩,⟨(R u85 Z1112 85),Z2023,Z2886,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1142 21),Z2030,Z2903⟩,⟨⟨(R Z296 u69 69),Z4024,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1358,(R u101 Z2313 101),Z3246⟩,⟨⟨(R Z564 u79 79),Z4105,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1603 u79 79) u96 96),(R u16 Z2444 16),Z3521⟩,⟨Z933,Z1848,Z2699,Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3962 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1193 32),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4041,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1470,Z2348,Z3304⟩,⟨⟨(R u16 Z684 16),Z4124,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1726,Z2547,Z3591⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),Z2771,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3979 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1235,(R (R Z2138 u44 44) u58 58),Z3129⟩,⟨⟨(R Z480 u12 12),(R Z4058 u51 51),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1515 32),Z2374,Z3333⟩,⟨⟨(R u16 Z792 16),(R Z4141 u51 51),(R u16 Z792 16),(R u16 Z792 16)⟩,Z1761,Z2627,Z3663⟩,⟨(R Z1040 u92 92),Z1957,Z2804,Z3876⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4004 u51 51),(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3194⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,(R u32 Z1556 32),Z2399,Z3488⟩,⟨⟨Z899,(R Z4157 u60 60),Z899,Z899⟩,Z1810,Z2682,Z3722⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),Z2853,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1157 85),Z2044,Z2909⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4028,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R Z4111 u60 60),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,(R u37 (R u1 Z1666 1) 37),Z2475,Z3563⟩,⟨(R Z959 u51 51),(R Z1866 u108 108),(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3967 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1200 32),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z443 65),Z4045,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1487 85),Z2359,(R Z3314 u96 96)⟩,⟨⟨(R Z719 u80 80),Z4129,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1749,(R (R Z2562 u52 52) u58 58),Z3616⟩,⟨(R Z1010 u28 28),(R u37 Z1910 37),Z2790,Z3833⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1248 57),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z491,(R Z4062 u60 60),Z491,Z491⟩,Z1532,Z2380,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4145 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1770,(R Z2642 u123 123),Z3670⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2816,Z3880⟩⟩,⟨⟨⟨Z180,Z4010,Z180,Z180⟩,(R (R Z1314 u28 28) u58 58),Z2214,(R Z3205 u122 122)⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R u32 Z1560 32),Z2409,Z3500⟩,⟨⟨Z906,Z4161,Z906,Z906⟩,Z1817,Z2686,Z3746⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),Z2859,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3954 u51 51),Z35,Z35⟩,(R u85 Z1167 85),Z2049,(R u57 Z2924 57)⟩,⟨⟨(R Z401 u80 80),Z4032,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1389 u92 92) u123 123),Z2335,Z3291⟩,⟨⟨(R Z639 u5 5),Z4115,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2485 u80 80),Z3569⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z3817⟩⟩,⟨⟨⟨Z88,(R Z3971 u79 79),Z88,Z88⟩,Z1215,(R u121 Z2100 121),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1496,Z2366,Z3318⟩,⟨⟨(R Z723 u80 80),Z4133,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1753,Z2579,Z3651⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1933 101),Z2794,Z3854⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,(R u121 Z1271 121),(R (R Z2164 u108 108) u122 122),Z3158⟩,⟨⟨(R u76 Z497 76),Z4080,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1544,Z2387,Z3415⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4149 u51 51),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1796,Z2674,Z3710⟩,⟨(R u85 Z1064 85),(R u37 Z1972 37),Z2837,Z3884⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4014,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2221 u108 108) u123 123),(R Z3210 u122 122)⟩,⟨⟨(R Z533 u12 12),(R Z4097 u60 60),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1565,Z2416,Z3508⟩,⟨⟨Z922,(R Z4165 u60 60),Z922,Z922⟩,Z1831,Z2690,Z3759⟩,⟨(R u85 Z1108 85),Z2017,(R Z2882 u52 52),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3958 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2055,(R u57 Z2928 57)⟩,⟨⟨(R Z405 u80 80),Z4037,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1393 u123 123),Z2342,Z3296⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4120,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1712,(R Z2511 u51 51),Z3575⟩,⟨Z980,(R u101 Z1894 101),Z2766,Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3975 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1224,Z2112,(R u57 Z3111 57)⟩,⟨⟨Z469,Z4054,Z469,Z469⟩,(R u32 Z1504 32),Z2370,Z3325⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4137,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1757,(R Z2591 u122 122),Z3656⟩,⟨Z1025,(R u101 Z1938 101),Z2798,Z3871⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4000,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1288,(R (R Z2169 u108 108) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z501 76),Z4084,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1548 u96 96),Z2392,Z3470⟩,⟨⟨Z894,(R Z4153 u51 51),Z894,Z894⟩,Z1800,Z2678,Z3716⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z2841,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z287,Z4020,Z287,Z287⟩,Z1341,Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z547 76),Z4101,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1572,(R Z2432 u79 79),Z3514⟩,⟨Z927,(R (R Z1842 u44 44) u52 52),Z2694,Z3767⟩,⟨Z1129,Z2024,Z2887,(R Z3940 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
