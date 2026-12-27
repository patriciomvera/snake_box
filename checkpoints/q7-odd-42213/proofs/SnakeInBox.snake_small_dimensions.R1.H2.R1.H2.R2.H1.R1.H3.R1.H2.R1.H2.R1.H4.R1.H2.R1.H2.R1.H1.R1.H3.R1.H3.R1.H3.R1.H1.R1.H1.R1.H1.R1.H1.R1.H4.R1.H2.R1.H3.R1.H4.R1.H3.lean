import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s2536143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (lf 15503515783) (lf 876621) (lf 61029808136231)) (node (node (lf 11342585993) (lf 123155503644696) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 1712333) (lf 140753462198448)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 16711885015) (lf 16846119099)) (node (lf 14966595735) (lf 292768064666468384) (lf 12913288357382577635406) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 5436448837) (lf 876643)) (node (node (lf 13892706439) (lf 15301640227) (lf 13892706439) (lf 13892706439)) (lf 12953460881) (lf 14430150867) (lf 2007219)) (node (node (lf 14429659287) (lf 123159530176596) (lf 14429659287) (lf 14429659287)) (lf 35738222026805) (lf 8255168603) (lf 9445872513900345000124)) (node (lf 53330676293649) (lf 1728707) (lf 17114587343) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 5436465223) (lf 15906480301)) (node (node (lf 1543675923) (lf 16644374648) (lf 1543675923) (lf 1543675923)) (lf 32988906012708) (lf 117112149942421) (lf 16980549861)) (node (node (lf 17593863946248) (lf 125359358771296) (lf 17593863946248) (lf 17593863946248)) (lf 139101174472877) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 303139) (lf 125908377182341) (lf 9445746397716005126304) (lf 3195179))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 13893165199) (lf 17114718383)) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (lf 1482905) (lf 47834259308566) (lf 2039929)) (node (node (lf 12684845197) (lf 138553901154406) (lf 12684845197) (lf 12684845197)) (lf 12953575599) (lf 16980386013) (lf 141304224555201)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 486445941139456068) (lf 3162431)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (lf 11879653543) (lf 876635) (lf 495452590436827174)) (node (node (lf 9731940485) (lf 15771828248) (lf 9731940485) (lf 9731940485)) (lf 97318524493969) (lf 14027432081) (lf 140753327751344)) (node (node (lf 117110136283269) (lf 15435874371) (lf 117110136283269) (lf 117110136283269)) (lf 8254890043) (lf 136904298930389) (lf 68727732019261)) (node (lf 14966546575) (lf 17248559295) (lf 123710025162959) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 7315497029) (lf 1925347)) (node (node (lf 44533509398537) (lf 17046683683) (lf 44533509398537) (lf 44533509398537)) (lf 11289668610479358230546) (lf 14430134419) (lf 2023603)) (node (node (lf 1237139) (lf 15772319828) (lf 1237139) (lf 1237139)) (lf 68723839311925) (lf 14832853147) (lf 2089087)) (node (lf 1581217) (lf 46734412128261) (lf 53332690051105) (lf 3293467))) (node (node (node (lf 4764917767) (lf 3342703) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 3422740499) (lf 12080144436) (lf 3422740499) (lf 3422740499)) (lf 12685058213) (lf 8117540287063797563540) (lf 16443547829)) (node (node (lf 7969714099905612644488) (lf 136354475212896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091061) (lf 12839492372788973043788) (lf 17249067261)) (node (lf 1351717) (lf 56630687883271) (lf 6913040483) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 15771762704) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 8781650092566125265038) (lf 140203773255855)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (lf 2040001) (lf 9076798002144061571270) (lf 2056315)) (node (node (lf 12684796045) (lf 16912449643) (lf 12684796045) (lf 12684796045)) (lf 17114325179) (lf 16980353229) (lf 9482770506747171569856)) (node (lf 1026915284316102788) (lf 14564253833) (lf 486445941139210276) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 1794253) (lf 1108012517094375590)) (node (node (lf 13758472325) (lf 1376291) (lf 13758472325) (lf 13758472325)) (lf 11879702673) (lf 15101206673) (lf 811091)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 12685107379) (lf 15101272217) (lf 68727664771132)) (node (lf 999903581619568790) (lf 9445602264933595480224) (lf 15101321423) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 15906513101) (lf 68726792429613)) (node (node (lf 97316510998665) (lf 1597608) (lf 97316510998665) (lf 97316510998665)) (lf 1532083) (lf 51132995624981) (lf 1859795)) (node (node (lf 14429642887) (lf 123159664394326) (lf 14429642887) (lf 14429642887)) (lf 11658900736126696767532) (lf 14698569883) (lf 69826438225983)) (node (lf 15100813465) (lf 14295867589) (lf 53332488618016) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3277179) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 7449731087) (lf 61029808201775)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 1466535) (lf 9003002018649834291348) (lf 16712130775)) (node (node (lf 1532059) (lf 15301697636) (lf 1532059) (lf 1532059)) (lf 69823350956091) (lf 139103053766869) (lf 141304358969569)) (node (lf 10773132750418740527108) (lf 15503843527) (lf 1876069) (lf 3227955))) (node (node (node (lf 11342520455) (lf 10200834072) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 1513262256791076940) (lf 16040960177)) (node (node (lf 10268876947) (lf 15772155968) (lf 10268876947) (lf 10268876947)) (lf 12953493673) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 990879889287708812) (lf 138555109113976) (lf 990879889287708812) (lf 990879889287708812)) (lf 2089151) (lf 69825498701915) (lf 3227907)) (node (lf 1324083581831888902) (lf 118761216065732) (lf 1099008066820260004) (lf 3293509)))) (node (node (node (node (lf 106662426886276) (lf 3178845) (lf 106662426886276) (lf 106662426886276)) (lf 385069) (lf 1925327) (lf 197920146923622)) (node (node (lf 9731956871) (lf 1597475) (lf 9731956871) (lf 9731956871)) (lf 12953460909) (lf 5704933395) (lf 2023669)) (node (node (lf 10268893331) (lf 16913031292) (lf 10268893331) (lf 10268893331)) (lf 12550824091) (lf 6376104027) (lf 141304224653533)) (node (lf 1318945) (lf 680003) (lf 17114587355) (lf 3326229))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 15906611405) (lf 15906676941)) (node (node (lf 7674638256168252850316) (lf 15302197348) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661834789) (lf 46734747664404) (lf 16980582645)) (node (node (lf 18143619768341) (lf 15772336214) (lf 18143619768341) (lf 18143619768341)) (lf 12685107381) (lf 68725987057755) (lf 69826371108926)) (node (lf 10805780625) (lf 14295801989) (lf 123709890961617) (lf 3227943))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 16040730831) (lf 17114718439)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819161239) (lf 47834326425623) (lf 2089207)) (node (node (lf 12550627475) (lf 139653278580836) (lf 12550627475) (lf 12550627475)) (lf 12953575611) (lf 139103322218709) (lf 17249050873)) (node (lf 125905692598437) (lf 15503777927) (lf 55531981545509) (lf 3178813))) (node (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (lf 12819226767) (lf 14027448465) (lf 17248919761)) (node (node (lf 117110136283283) (lf 14227767363) (lf 117110136283283) (lf 117110136283283)) (lf 16711688361) (lf 136903762043093) (lf 16980599003)) (node (lf 990895282853150860) (lf 35738356260897) (lf 69825364451415) (lf 3318163)) (node (lf 15503532199) (lf 118761216065672) (lf 1099008066820014244) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 745551) (lf 495453140528414790)) (node (node (lf 11342651529) (lf 125354526933016) (lf 11342651529) (lf 11342651529)) (lf 35737416622097) (lf 14027432081) (lf 130857723101360)) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (lf 4228358203) (lf 14564384921) (lf 9372081034554964132026)) (node (lf 12819112079) (lf 35738289045536) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (lf 876591) (lf 6241787981) (lf 1007723)) (node (node (lf 13892968591) (lf 876579) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 14698586323) (lf 2056439)) (node (node (lf 10268893319) (lf 125358553464916) (lf 10268893319) (lf 10268893319)) (lf 68723839311931) (lf 4501428942933745877018) (lf 9445872513899808129212)) (node (lf 1297071879269580816) (lf 1859779) (lf 9371954918371161194702) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 6376005711) (lf 139104127590605)) (node (node (lf 1812111379) (lf 16912810108) (lf 1812111379) (lf 1812111379)) (lf 32988906012692) (lf 121510599237781) (lf 16980549845)) (node (node (lf 17593863929864) (lf 126458870415456) (lf 17593863929864) (lf 17593863929864)) (lf 16980123837) (lf 68725718556749) (lf 9445881518900173848766)) (node (lf 319523) (lf 8412670172895966150788) (lf 9445746397715736690848) (lf 3244331))) (node (node (node (lf 13745036271623) (lf 123154966773776) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 16040845519) (lf 16040714415)) (node (node (lf 29138736029701) (lf 13087801408) (lf 29138736029701) (lf 29138736029701)) (lf 2039989) (lf 51682885550102) (lf 16712114393)) (node (node (lf 14832328845) (lf 139653412798566) (lf 14832328845) (lf 14832328845)) (lf 140200686117039) (lf 139103053717709) (lf 17249018081)) (node (lf 125905692565637) (lf 14564253893) (lf 486445941139456036) (lf 3211583)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824393) (lf 12175328519692063703106) (lf 131407143297191)) (node (node (lf 112709673787525) (lf 136349643374616) (lf 112709673787525) (lf 112709673787525)) (lf 11879702697) (lf 1843409) (lf 1007715)) (node (node (lf 7822230218758660702340) (lf 15436636262) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228341811) (lf 16711885013) (lf 68726792364093)) (node (lf 14966841487) (lf 17248559293) (lf 140202833862871) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3342687) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 7315628109) (lf 2056427)) (node (node (lf 1771031555610981269512) (lf 12080971828) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1482931) (lf 14698569875) (lf 2056419)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 68723839311917) (lf 14967070931) (lf 69827243663455)) (node (lf 1843361) (lf 55531042021381) (lf 53332622934096) (lf 3178785))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 5302181903) (lf 1957999)) (node (node (lf 5570224147) (lf 13087703092) (lf 5570224147) (lf 5570224147)) (lf 12148056213) (lf 9003002018649834406036) (lf 16443416757)) (node (node (lf 155035032051730) (lf 138553498501216) (lf 155035032051730) (lf 155035032051730)) (lf 16980091053) (lf 123709890978005) (lf 141304359002337)) (node (lf 29140078338053) (lf 12027664488512300269574) (lf 106993846205060452603936802) (lf 3211569))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 10182836929063844724740) (lf 125357211287616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 1384601) (lf 8191327264458147414166) (lf 8523849851)) (node (node (lf 14832607381) (lf 16913358972) (lf 14832607381) (lf 14832607381)) (lf 17114325179) (lf 9298167940976811344076) (lf 3162371)) (node (lf 1026919682362613892) (lf 14564335813) (lf 130307497681061) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (lf 11342749833) (lf 1925325) (lf 1108016365720617126)) (node (node (lf 13758734477) (lf 12080021539) (lf 13758734477) (lf 13758734477)) (lf 97318390276241) (lf 1728595) (lf 811059)) (node (node (lf 1252013892092182534) (lf 16643981379) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12685107355) (lf 16711884953) (lf 563017030879117372)) (node (lf 999903581619568782) (lf 1597507) (lf 17114603743) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 14832738501) (lf 13429720636300764741676)) (node (node (lf 114908697043081) (lf 14228455508) (lf 114908697043081) (lf 114908697043081)) (lf 1466515) (lf 51132995510293) (lf 1859763)) (node (node (lf 1761431) (lf 125358687682646) (lf 1761431) (lf 1761431)) (lf 11658900734477227950124) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 12953329809) (lf 15369609413) (lf 123710025212065) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3342715) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 4058707078566841466894) (lf 69826438094895)) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (lf 1564839) (lf 1761367) (lf 2040055)) (node (node (lf 1794203) (lf 15772450916) (lf 1794203) (lf 1794203)) (lf 69823350956079) (lf 14832853205) (lf 17249067233)) (node (lf 10773348923200854310916) (lf 13893165191) (lf 57731139264581) (lf 3277107))) (node (node (node (lf 84122371432581) (lf 11275534360) (lf 84122371432581) (lf 84122371432581)) (lf 12819226791) (lf 1513254010252525584) (lf 17248936145)) (node (node (lf 117108257235091) (lf 136352327729216) (lf 117108257235091) (lf 117108257235091)) (lf 12953493657) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 990895282853200020) (lf 139654620758136) (lf 990895282853200020) (lf 990895282853200020)) (lf 17114325167) (lf 53332690001999) (lf 3252619)) (node (lf 11745435815) (lf 972891882010476680) (lf 1062975421309026468) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 368675) (lf 1794243) (lf 1925227)) (node (node (lf 11745239183) (lf 14227767331) (lf 11745239183) (lf 11745239183)) (lf 11879686289) (lf 6107619411) (lf 2056437)) (node (node (lf 118207768879251) (lf 17046683715) (lf 118207768879251) (lf 118207768879251)) (lf 16845856923) (lf 6241869907) (lf 141304224653501)) (node (lf 35736342700049) (lf 811075) (lf 140202699579599) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 15906480269) (lf 15906676909)) (node (node (lf 7674638256168252850312) (lf 15436415078) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834773) (lf 50583239688212) (lf 16712114405)) (node (node (lf 13745439023113) (lf 136353804124246) (lf 13745439023113) (lf 13745439023113)) (lf 139100906021045) (lf 68725718605909) (lf 9445881521099734106334)) (node (lf 15100813465) (lf 15369543813) (lf 9445746397716005191888) (lf 3309863))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 14027448463) (lf 16040911055)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 1107989973884518550) (lf 52232641372183) (lf 16577781975)) (node (node (lf 14698373275) (lf 15435915366) (lf 14698373275) (lf 14698373275)) (lf 140200686117051) (lf 15101305045) (lf 141304224751841)) (node (lf 125906229469349) (lf 127008023109831) (lf 59930430971973) (lf 3277117))) (node (node (node (lf 11342520453) (lf 13087473688) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 15101206735) (lf 15906513073)) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (lf 16711688345) (lf 119311441764505) (lf 16980598971)) (node (lf 10805797015) (lf 35738356162593) (lf 69825364418639) (lf 3326211)) (node (lf 127004935774343) (lf 118761216049288) (lf 1892455) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 876623) (lf 495453140528414758)) (node (node (lf 6198790635083801870468) (lf 126454038577176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605713) (lf 15101206733) (lf 1153052362329948336)) (node (node (lf 14295408773) (lf 15301640259) (lf 14295408773) (lf 14295408773)) (lf 4094124083) (lf 136903762043033) (lf 2072701)) (node (lf 14966595727) (lf 35738154827808) (lf 140202833862875) (lf 3293449))) (node (node (node (lf 2483200005) (lf 3277151) (lf 2483200005) (lf 2483200005)) (lf 483363) (lf 7315529805) (lf 1941739)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 14295916691) (lf 2023651)) (node (node (lf 118207768879239) (lf 126458065109076) (lf 118207768879239) (lf 118207768879239)) (lf 68723570860085) (lf 14967087323) (lf 9335178535360133824700)) (node (lf 1319065) (lf 1613893) (lf 1843297) (lf 3195163))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (lf 4094009357) (lf 7449747535) (lf 139104127590573)) (node (node (lf 3422724115) (lf 17047027838) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 119311307415701) (lf 16980549813)) (node (node (lf 10268876937) (lf 15033262176) (lf 10268876937) (lf 10268876937)) (lf 12685058221) (lf 12839366271999406669900) (lf 9408965512754617893054)) (node (lf 417827) (lf 1630279) (lf 9445746396616225063072) (lf 3260715))) (node (node (node (lf 13745036271621) (lf 125353990062096) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 14966972559) (lf 140203773452495)) (node (node (lf 46730922074117) (lf 116561118134336) (lf 46730922074117) (lf 46730922074117)) (lf 1581225) (lf 119311441748167) (lf 17249018073)) (node (node (lf 12684894357) (lf 16643981419) (lf 12684894357) (lf 12684894357)) (lf 17114341567) (lf 14832804045) (lf 17249018049)) (node (lf 125906229436549) (lf 14564335815) (lf 468429893160960036) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1106053) (lf 1106053)) (lf 11342766217) (lf 1695949) (lf 1108016365720846534)) (node (node (lf 11611021453) (lf 138548666662936) (lf 11611021453) (lf 11611021453)) (lf 106114751783057) (lf 15101206673) (lf 1007699)) (node (node (lf 1237015) (lf 876611) (lf 1237015) (lf 1237015)) (lf 8254906427) (lf 14564368537) (lf 68727664902236)) (node (lf 855771900466610318) (lf 17248559281) (lf 15101321431) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14027432133) (lf 1941613)) (node (node (lf 2951623176328392572936) (lf 12886278208) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550840499) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 14429642899) (lf 138552693194836) (lf 14429642899) (lf 14429642899)) (lf 68723570810925) (lf 16846151899) (lf 69827243663423)) (node (lf 10805780625) (lf 11953868503918561476612) (lf 53332622934048) (lf 3178789))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 7449862223) (lf 69826438291535)) (node (node (lf 3025491222364862709779) (lf 116560312827956) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 103915996881045) (lf 9002984002601856041108) (lf 17114800375)) (node (node (lf 155037179789339) (lf 139653010145376) (lf 155037179789339) (lf 155037179789339)) (lf 9298023808194401697964) (lf 139103322218715) (lf 141304359002305)) (node (lf 55528894341157) (lf 12027736546106338197510) (lf 15504023779) (lf 3326257))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 53331750412305) (lf 17248936173)) (node (node (lf 10182981044251920580612) (lf 126456722931776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 2039977) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 14832607373) (lf 17046683755) (lf 14832607373) (lf 14832607373)) (lf 1564847) (lf 1826911) (lf 3187075)) (node (lf 1026919682631049348) (lf 14027366537) (lf 130307497435301) (lf 3178821)))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 1695939) (lf 66527500755045)) (node (node (lf 918828891648401540) (lf 12885426211) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 5839167571) (lf 679987)) (node (node (lf 1252047976952643590) (lf 16644595832) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12819325083) (lf 9150593986187843240088) (lf 68726725247036)) (node (lf 999903581619536014) (lf 565315) (lf 140202699612375) (lf 3227925))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 15906480325) (lf 13429788191944845393964)) (node (node (lf 6493974569610265067656) (lf 14362673238) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 50583239802948) (lf 1728691)) (node (node (lf 14429642887) (lf 126458199326806) (lf 14429642887) (lf 14429642887)) (lf 12953559227) (lf 1810525) (lf 69827176546366)) (node (lf 15100813457) (lf 13758931077) (lf 141302345490649) (lf 3326245))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 1564823) (lf 52232641470535) (lf 17114783975)) (node (node (lf 14698111123) (lf 136354743648356) (lf 14698111123) (lf 14698111123)) (lf 1432179870104240174) (lf 16980353243) (lf 17249067201)) (node (lf 99517413531813) (lf 15503909063) (lf 59930162520133) (lf 3309875))) (node (node (node (lf 92918464454789) (lf 98966247473176) (lf 92918464454789) (lf 92918464454789)) (lf 11745419407) (lf 15101206735) (lf 17248936113)) (node (node (lf 12147925139) (lf 138551351017536) (lf 12147925139) (lf 12147925139)) (lf 12148088985) (lf 123709622509781) (lf 114248139091603012690067514)) (node (node (lf 990895282853200012) (lf 139654889193596) (lf 990895282853200012) (lf 990895282853200012)) (lf 1581121) (lf 69825498701911) (lf 3260675)) (node (lf 127005338443943) (lf 114362498449544) (lf 1099004218327990436) (lf 3211591)))) (node (node (node (node (lf 1409359877) (lf 3293533) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 1053962173398220994) (lf 893035)) (node (node (lf 13892722831) (lf 14362001443) (lf 13892722831) (lf 13892722831)) (lf 12953460905) (lf 5839151123) (lf 2007267)) (node (node (lf 10268893319) (lf 17047249022) (lf 10268893319) (lf 10268893319)) (lf 9224227824150620029082) (lf 8255152219) (lf 9445872513900345131228)) (node (lf 53328528744465) (lf 1614019) (lf 14967038159) (lf 3227927))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 8707854109071898083468) (lf 16980484301)) (node (node (lf 7674638256168252833928) (lf 1376363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140480991253) (lf 121510599237843) (lf 16712114389)) (node (node (lf 17593863946260) (lf 138552827412566) (lf 17593863946260) (lf 17593863946260)) (lf 16980091067) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 15100813457) (lf 125908377247941) (lf 8302034753247350751392) (lf 3326247))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14966972615) (lf 16040911023)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 1581237) (lf 51682885648454) (lf 2023655)) (node (node (lf 10805797013) (lf 15772467302) (lf 10805797013) (lf 10805797013)) (lf 1581247) (lf 139103322218701) (lf 17249050849)) (node (lf 125905424130181) (lf 118211393151111) (lf 57731139018789) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 14027448465) (lf 17248690353)) (node (node (lf 12147957909) (lf 14362001475) (lf 12147957909) (lf 12147957909)) (lf 16711491737) (lf 15101272279) (lf 17114816731)) (node (lf 12819112091) (lf 35738289143856) (lf 12913153249393756520526) (lf 3350935)) (node (lf 11745419399) (lf 647245) (lf 61029942616135) (lf 3162443))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (lf 11342766245) (lf 745539) (lf 468430992672604198)) (node (node (lf 1207006484530044932) (lf 10201423896) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1369121227842879504) (lf 123709085556881) (lf 140753461969072)) (node (node (lf 14295670933) (lf 15302418532) (lf 14295670933) (lf 14295670933)) (lf 4094124059) (lf 15101272277) (lf 68727732019293)) (node (lf 10403111055) (lf 12953575601) (lf 15101321435) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3293535) (lf 4630683653) (lf 4630683653)) (lf 876603) (lf 6241755205) (lf 1958123)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 14698602707) (lf 2023635)) (node (node (lf 14429659287) (lf 14227955796) (lf 14429659287) (lf 14429659287)) (lf 35738221977645) (lf 16846135515) (lf 9445872510601273245884)) (node (lf 1319057) (lf 55531042086981) (lf 53332690051153) (lf 3244315))) (node (node (node (lf 2617434119) (lf 3309935) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 6375989319) (lf 139104127393965)) (node (node (lf 5570207763) (lf 105565196386356) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 9003002018649834406084) (lf 16443547861)) (node (node (lf 14563877013) (lf 15772418144) (lf 14563877013) (lf 14563877013)) (lf 139100905971885) (lf 12839492374438441861196) (lf 141304359002361)) (node (lf 811043) (lf 56630687948871) (lf 1859683) (lf 3309867))) (node (node (node (lf 1188959098322862084) (lf 126453501706256) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449468967) (lf 16040714383) (lf 140203773452463)) (node (node (lf 46732801155093) (lf 117660629778496) (lf 46732801155093) (lf 46732801155093)) (lf 1581209) (lf 122609976533143) (lf 1153058410315284696)) (node (node (lf 14832377997) (lf 16644923512) (lf 14832377997) (lf 14832377997)) (lf 1564859) (lf 16980353237) (lf 17248821441)) (node (lf 810742502202318980) (lf 14027382921) (lf 486444291670442020) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 1204357) (lf 1204357)) (lf 11879653541) (lf 1679555) (lf 1108016365720846502)) (node (node (lf 13758505101) (lf 139648178307096) (lf 13758505101) (lf 13758505101)) (lf 12953460911) (lf 1712273) (lf 1007667)) (node (node (lf 47830433718291) (lf 1925187) (lf 47830433718291) (lf 47830433718291)) (lf 12819341499) (lf 16711950553) (lf 68727664902204)) (node (lf 999887088542466190) (lf 17248559265) (lf 140202833862863) (lf 3293455))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 14832771277) (lf 68726792429645)) (node (node (lf 2951695242168969052172) (lf 1376323) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12148170899) (lf 1744981) (lf 2056371)) (node (node (lf 1237127) (lf 139652204838996) (lf 1237127) (lf 1237127)) (lf 11658630518499585720364) (lf 14967070875) (lf 69827243532351)) (node (lf 12953329817) (lf 11953940561512599404548) (lf 53332622835744) (lf 3195173))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 6375989263) (lf 69826438291503)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 9002857884217955877012) (lf 9003002017000365523092) (lf 16712130791)) (node (node (lf 1269907) (lf 126459138850916) (lf 1269907) (lf 1269907)) (lf 1564735) (lf 15101305051) (lf 17249067257)) (node (lf 55528894275589) (lf 14430101703) (lf 1053968771944571074) (lf 3195187))) (node (node (node (lf 10268778631) (lf 139647641436176) (lf 10268778631) (lf 10268778631)) (lf 12819243183) (lf 53331750395921) (lf 16040960209)) (node (node (lf 10182981059645083369476) (lf 12885778496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 2039961) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 846764701211852940) (lf 17047576702) (lf 846764701211852940) (lf 846764701211852940)) (lf 17114325167) (lf 53332690034775) (lf 3195139)) (node (lf 1368103) (lf 14564237449) (lf 1099008066820260036) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3342675) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 1794255) (lf 197919140266084)) (node (node (lf 1216014783430647814) (lf 548899) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751766673) (lf 6107603027) (lf 67076786634802)) (node (node (lf 10268893331) (lf 16912449603) (lf 10268893331) (lf 10268893331)) (lf 16845889723) (lf 1794139) (lf 141304224719069)) (node (lf 999903581216882830) (lf 581699) (lf 14967070935) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (lf 128655344124076) (lf 13758931085) (lf 16980484325)) (node (node (lf 7674566190327676371080) (lf 15033761888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 50583239802900) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 14362173526) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 53332555817045) (lf 69827176415294)) (node (lf 15101075617) (lf 15369674949) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 13355835527) (lf 11275468816) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 1368215) (lf 52232641470487) (lf 17114783959)) (node (node (lf 14698373275) (lf 138553766936676) (lf 14698373275) (lf 14698373275)) (lf 1432213954964701230) (lf 123709890928845) (lf 141304358772929)) (node (lf 95119098552453) (lf 14430036103) (lf 59930162520101) (lf 3326259))) (node (node (node (lf 9731907717) (lf 105563317338136) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 1712335) (lf 16040730801)) (node (node (lf 14295408787) (lf 139650862661696) (lf 14295408787) (lf 14295408787)) (lf 12953395353) (lf 14564384981) (lf 17114833147)) (node (lf 990895282450497676) (lf 35738356260913) (lf 69825498701903) (lf 3293443)) (node (lf 11342766215) (lf 118760544960648) (lf 9003074083391570215076) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 1679437) (lf 909419)) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (lf 11879653521) (lf 102157552558725185994768402) (lf 2007251)) (node (node (lf 1253527) (lf 117661971955796) (lf 1253527) (lf 1253527)) (lf 1548349) (lf 6376087635) (lf 9445872513900345131196)) (node (lf 53330676293657) (lf 1630403) (lf 17114587351) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 1695823) (lf 16980484269)) (node (node (lf 1204243) (lf 1925288) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 119311307530389) (lf 16712114357)) (node (node (lf 13745371906056) (lf 139652339056726) (lf 13745371906056) (lf 13745371906056)) (lf 12953559213) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 15101075617) (lf 117111747289221) (lf 9445746397716005191840) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 16040714439) (lf 17114718415)) (node (node (lf 46730922074131) (lf 139650057355316) (lf 46730922074131) (lf 46730922074131)) (lf 1482921) (lf 51682885648406) (lf 2023639)) (node (node (lf 10403094669) (lf 136354877866086) (lf 10403094669) (lf 10403094669)) (lf 17114341567) (lf 15101305037) (lf 17249050817)) (node (lf 99517413499013) (lf 127008023044231) (lf 59930162274341) (lf 3326269))) (node (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (lf 8781505959783715618958) (lf 15101206733) (lf 140753462198480)) (node (node (lf 14295441557) (lf 14362894422) (lf 14295441557) (lf 14295441557)) (lf 1116998272785121432) (lf 123709622509721) (lf 17114816699)) (node (lf 14966595739) (lf 35738289143840) (lf 12913288357932669026382) (lf 3178761)) (node (lf 15503581351) (lf 745549) (lf 61029808365639) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x137237ac6230de9 0x1c924bbc3c70ae6 0x1bac39b49798ace 0x25f624a84de92f7) (w 0x25fe386868d0969 0xd6e1ad8363046d 0x2521b1c68d0e6d 0x1a6c3914981886e)) (q (w 0x39c16147238e4e 0x1b5c2cd84e88e4f 0x26162a085ac9307 0x10de21b843302ed) (w 0xdbc39e827705b5 0x1c8c19e834b046e 0x17cc34e85f8930f 0x1db43d681d28be7))) (q (q (w 0x2922fcc00b0ed6 0x1acc307498984fa 0x1ab439d498b8d52 0x161c20e498d8d4e) (w 0x1a5426f498f8b22 0xdc07b80189323 0x13224c9c4c70996 0x132a264c4d10d3e)) (q (w 0x1b0c38e84d18d5a 0x265e37b871c932b 0x125425b49998d86 0x267636b84ec9337) (w 0x3d40b7499f8242 0x47400c49a1829e 0x1a9c27849a3822e 0x16241e784eb89d6)))) (q (q (q (w 0x4241dc84cc934b 0x23cc17e88ac934f 0x1ae43a3899685fb 0x237431b88d2932f) (w 0x24b431b89229353 0x26b6351871c9357 0xbce17a82f31159 0x26be1ac8361046d)) (q (w 0x23324d8c5c90c05 0x23924d9c8db0a16 0x24aa4dac8f30a16 0x21f24dbc5130a1a) (w 0x26de4db888b0a16 0x26e637b874d0e41 0x1ffa17dc2fb05f9 0xbdc46049bb909e))) (q (q (w 0x1c8217dc2fd05f6 0x125426e42fd8dee 0x26fe35c86e6937b 0x16fa4e0c6bd0dcd) (w 0x270e0db85930eae 0x13724e2c3d700bd 0x18dc2f749c78d22 0xb9c17588ac9393)) (q (w 0x21cc172887685cf 0x18424e6c2e71397 0x23b41ea86db03f2 0x18424e7c8e7115a) (w 0xf5427749d187aa 0x21dc17c888a93a7 0x1cca17cc2fb10e6 0x163427642fb8dd6))))) (q (q (q (q (w 0x1374346873293ab 0x27661d884c693af 0x1cd24edc4950971 0x1bdc38f49dd8dd6) (w 0x167c1eb84f093bf 0x254c11b44f18dae 0x13aa0eac1d503b6 0x1d2c17e49e187ae)) (q (w 0x279630a894093c7 0x44a3d2c84f0f49 0x6940c649e78f36 0x27ae1d884c893d3) (w 0x17124f6c1a5031d 0x18dc39149ef8916 0x1de63bc87a093e3 0x24aa3d0c253046d))) (q (q (w 0x22aa4f9c6b90d86 0xbcc4fac8c705ee 0x1b1436188cc85e7 0x1f1c414880493ef) (w 0x8da4fcc2290816 0x27f631389fb8cc2 0x1146225845113ad 0x1c824ebc3d70031)) (q (w 0xc7c39049ff8d86 0x1df43e44a018a6a 0xd940ca47c98452 0xd2436287209407) (w 0x281e37d8236940b 0x5224cfc59f133d 0x212c3ce4a09834a 0x3f407f88cc8f3b)))) (q (q (q (w 0x159c36184ca9417 0x154c2b2841c941b 0x284617588aa941f 0x10b41fc4a1385c2) (w 0x1df43d14a1587ee 0x245648a80188f47 0x1c8a50bc2eb1179 0x286e2b48a198c7a)) (q (w 0x36250ec3d709dd 0x28861598a1f829e 0x1b743094a2381ee 0x8da513c1f9144b) (w 0xe7c4eb436986d2 0x28a607f88b293af 0x1cda515c58d09d5 0x1be42994a2d8de2))) (q (q (w 0x28c62aa841c945f 0x8a2519c6950971 0x164c2e147c78f8e 0x117c3354a358362) (w 0x28e621a867e946f 0x117429284330839 0x1c7251dc5c30b8a 0x14ca4c3c9870d42)) (q (w 0x1a2251ec4ab02aa 0x280a51fc63f052a 0x652501c1b70b26 0xd8c26f4a4186e2) (w 0x48447f89a29487 0x264e50789929347 0x15941d881050991 0x128c252841d0032)))))) (q (q (q (q (q (w 0x15944f549939326 0x29160fc88b4941f 0x291e235806107f5 0x168a524c1f91165) (w 0x63422e852f8a5e 0xedc2fa45a3832a 0x293638086b69497 0x264a527c6950585)) (q (w 0x1741cf83d10a16 0x102c4dd88429327 0x294e1a98a518caa 0x1dc252ac6f70e75) (w 0x2c3e18a579096 0xcec1a3823694b3 0x2c52b880094b7 0x7e44394a578816))) (q (q (w 0x297e425880094bb 0x1372530c68b0bc5 0x6842d84a638aea 0x54c2aa853294cb) (w 0x29a632185ee94cf 0x8da535c08f016d 0x28c2536c33d0696 0x1df43bd4a318ad2)) (q (w 0x1df615780d88ef7 0x29be25a86910bc1 0x17ba538c2b10d6d 0x52a539c4b5074a) (w 0x1bac38640c38186 0x1074323823694eb 0x1c8c39086f90df6 0x1c42323ca3114da)))) (q (q (q (w 0x67c2d64a318dd6 0x1154320841c94ef 0x29e61cf86870d02 0x8dc1f286410cfd) (w 0x1bf437f841d0dce 0x1cf422e862b0d36 0x29ee1cf82d30e86 0x29f6343824d0cfd)) (q (w 0x182c36781ff14f5 0x29fe28586e694f7 0x29f43244a818d7a 0x1bfc11b4a838cfe) (w 0x2a1e1948384950b 0x2a26373850b1165 0x1dc63b987710015 0x23123b9c6bb0bdd))) (q (q (w 0x1a5425b4a8b83f2 0x9b41c84a8d858a 0x10c43244a8f84e6 0x642548c6810d0e) (w 0x15d44de4a9382a2 0x2a561948710937b 0x4f254bc7c91091 0x10a43864a99821a)) (q (w 0x2a7606d84ba9537 0x1cd254fc1f5046d 0x29641144aa1869e 0x2a8e34782c294b3) (w 0x2a9654a832901ce 0x8a2553c8ad1156 0x1a3438647c38f86 0x1a2c2f04aa9896e))))) (q (q (q (q (w 0x2006400840a9557 0x2ab61a28339046d 0x2abe25a868d0e21 0x1664558c1530a65) (w 0x69c05e4ab38dfa 0x2ade07382c4956b 0xc7255cc08902f1 0x19142f84abb82a2)) (q (w 0x2afe3478736957b 0x1dae3b6876b0015 0x642560c1f91185 0x39c4cd4ac3829e) (w 0x138a563c53f158b 0x18ac5424ac9821a 0x7e417188aa950b 0x7040e28ab69597))) (q (q (w 0x14fc5628aca959b 0x29741ea8ac1148a 0x2b061d284b494bb 0x19a565c1f91159) (w 0x2a2a3b6c76d0efe 0xf1424a8a630e8e 0x2b460a9841c959f 0x2912569c2b10639)) (q (w 0x29161ea8a5d159e 0x1db6205876d0ff9 0x191a567c6f70e79 0x7fc1698acf12de) (w 0x24e256ac6b90d9e 0x2b540ff8647137a 0xf4430583c5073e 0xf5452e86b9148a)))) (q (q (q (w 0x19541a88a968c8f 0x2916399873704d6 0x17d2323c6471491 0xdc43a24a498782) (w 0x2a5e071814294bb 0x264a56ac14f02e5 0x2e2323c6470d7a 0x1a3c3884993811a)) (q (w 0xf042644ad78586 0x22d42ba88c495b3 0x129415986b695b7 0x2b7e07b8a1e95bb) (w 0x1d12511c4a51445 0x22fc3234ae186d6 0x1cc05b464785da 0x2b960a9817295c7))) (q (q (w 0x22d2573c0d1031d 0xbbc32345058a0a 0x2ba625084ec8c8f 0xc6618d83190d6d) (w 0x160420589bb1041 0x16060448ae28637 0x2b824ddc3130699 0x9d40524ae18dfe)) (q (w 0x2bae08684e095c7 0x22da576c50f116d 0x29ec5454aef83f2 0x6442308ad094f7) (w 0x2b461cf898f032a 0xfea578c58d0b79 0x12842664af380f2 0x2a2c3a88aee95eb))))))) (q (q (q (q (q (q (w 0x65a53dc64714f6 0x2a2e1b3812902b2 0x2bbe34384310d01 0x13a257bc09b0175) (w 0x160c2744af98b12 0x12a42774afb894e 0x1cfa57ec6df025a 0x2bfe36f835f0b16)) (q (w 0xcd619a833f046d 0x1812580c5930e7d 0x193c4fc4b038b92 0x17343074b058c9a) (w 0x2c2623f85c4960f 0x23644c74b0b8aba 0x16342e1498f9196 0x11ec2c485c2961b))) (q (q (w 0x2c462af85c4961f 0x1c82589c09b04fd 0x13d45744b158ac2 0x2c5e325860c95d3) (w 0x1c7a57fc75715fd 0x1443084b198c6e 0x2c7604f81949637 0x2a58fc48b0d0d)) (q (w 0x162c275477b8ef6 0x2c8e04d81949643 0xda2592c0990175 0x122c344436986de) (w 0x2ca61ec83f8964f 0x2f2595c58b1339 0x17243034b2d8922 0x2cc63748724965f)))) (q (q (q (w 0x1cf2599c09d08d1 0x122c1fc4b35950a 0x2ce62ac84ca966f 0x2cee31c83b30bdd) (w 0xcde1a08337046d 0x183258bc3c5162d 0xf6459b4b3d8b9a 0x1cfc3308a84967f)) (q (w 0x297c3f74b418e86 0x17da52fc3af0816 0x1cfa2fbc71d0d56 0x2d0e542823706d6) (w 0x1d063a086a30e85 0x1d0e018825103d1 0x26024c4c4671311 0x15457149818066))) (q (q (w 0x1c0e315870295c7 0xf82335c6270cd5 0xe8c2e743e1873e 0x12b61d084ac8b9f) (w 0x26921e1c39d0785 0x189432449a589fa 0x28de3138a368c93 0x18ca31ac61d0c69)) (q (w 0x70c0f846338c3a 0x7c60e282a88387 0xeba154c399093d 0xe5c1e543af872a) (w 0xf361cb83cc8797 0x195a0e8c1c103a1 0xe541d6449f8c3e 0x195630f8654875b))))) (q (q (q (q (w 0x74a2e5c6210b95 0x4c427841d38382 0x195e3638a4a89e3 0x1602525c6c11579) (w 0x1b1c52445818372 0x17de36085f69493 0x29e251dc39d1475 0x6ac5684a79845e)) (q (w 0x11462bd8450957b 0x261a568c61f1609 0x7042fc49878dee 0x1dde3bb800a8bf3) (w 0x2a3b7c76f0015 0x1efc114400b8eea 0x1efe3e082288eeb 0x7c2114c7c50451))) (q (q (w 0x1f4c0f847c18fa2 0x1f3e3e781f08f8b 0x7c23e8c7d503e1 0x1ff420541f18fae) (w 0x1f563ff840a8fa7 0x102a3ebc8030815 0x201c20547fd900a 0x1ffe40a82a88817)) (q (w 0xaa2401c8170551 0x20c42e542a99026 0x201e41785ca900b 0x172a409c8330b95) (w 0x214437a45cb905a 0x1bd642986f4902b 0x1dd23f0c84d0fc1 0x21343e94775909a)))) (q (q (q (w 0xaa642682a88fa7 0x1eba2e5c84d0b95 0x213c3b747af909e 0x1efe42787be8edf) (w 0x1f523e7c84f0f9d 0x213c40347d5909e 0x1e0e4258782900f 0x1ec23cac84b0f29)) (q (w 0x212c3dc47b19096 0x1fbe42587ee8f73 0x1f023fbc84b0fed 0x212c40247c19096) (w 0x203e422880e900b 0x8a2005c8450015 0x21143eb4229908a 0x1e1641487848faf))) (q (q (w 0x1ea23c7c8290f1d 0x20a43f847a99052 0x1fe641487f88fe3 0x2072408c8291021) (w 0x20a441348179052 0x1dde4148776903b 0x1fa23fec8290ff9 0x1fac3c847e98fd6)) (q (w 0x1ed63f587b48f23 0x1e1a3dec7eb0f79 0x1fac3cc47878fd6 0x1f7e3f587de8f33) (w 0x1f323c6c7eb0f19 0x1fac0f847cd8fd6 0x105620a801883e3 0x621d0c3a10031)))))) (q (q (q (q (q (w 0x226400c439d873a 0x209e48880188fd7 0x621c9c3930031 0xe8c00c439f873e) (w 0x103e20780188747 0x6220dc41b0031 0x241c00c48299162 0x20be47d8018905b)) (q (w 0x62418c8e30031 0x247400c48339232 0x212e47f8018908b 0x62426c90b0031) (w 0x240c00c484f90f6 0x214e465801890a3 0x107200cc85d0031 0x4420e4017802e))) (q (q (w 0x5600a841c8023 0x172a20ec1c71025 0x71c40345cb838e 0x20160e38804900f) (w 0xb12409c6d9130d 0x441d0485d8d26 0x263432f887b802a 0x163c43d4899894a)) (q (w 0x128c312863d1132 0x15642658995094a 0xee41d0487b8d86 0x156426584c9094a) (w 0xa9452c48998d86 0x5c48a48b1854e 0x232e4b38011002a 0x238e09181190739)))) (q (q (q (w 0x7e447dc6dd0c21 0x240e12b872091ff 0x187411f842913f1 0x16ea483c5e30bca) (w 0x24462c7890b88f6 0x20a248cc6591315 0x183a08cc1230232 0x247632c812383f2)) (q (w 0xeb24c3c6d90b9a 0x1d0c0bc49958fda 0x178c345870c960b 0x126424b8a56968b) (w 0x2d2651982c2968f 0x1c8c390824d140d 0x281e37b873e849b 0xa5e14b828d046d))) (q (q (w 0x28b25a5c56902e9 0x1ab42774a2d8ae2 0x2d3e1568aba969b 0x1be42cb84a714cd) (w 0x2d4609580d894cf 0x53c1578b538952 0x2c3cf42af81ea 0x66454c4b55822a)) (q (w 0x2d6629b84b496af 0x2d6e29b85710b59 0x1a5a5aec6d7140d 0x8a43ed4b5f8baa) (w 0x2c3cb4b618666 0x2d8e27b84ca8f2f 0x10e43904b65820e 0x2da62b189d896cf))))) (q (q (q (q (w 0x2dae2ce85971195 0x4400a80171061 0x4400a884496db 0x1dc05e4b6f92de) (w 0x1d345034b718112 0x2c960368b2496e7 0xe425bac535096d 0x11e405e4b7786ca)) (q (w 0x2de604480770022 0x2dee04c808d0169 0x27825bec1351089 0x14fc2d849e18262) (w 0x188c387896896ff 0x1f641974b818c3a 0x2e16311870c9707 0x2d9625086cb16c9))) (q (q (w 0x13aa50ec1311439 0x1bbc3884b878b3a 0x2dc459289149713 0x269e36589a69717) (w 0x2e3609581311229 0x2e3e13082630e69 0x2e461cc83950969 0x2e4e13082630e71)) (q (w 0xb3a5cac0db0285 0x20ec31a4b978556 0x2dda5ccc61d0fa6 0x19543994b778eaa) (w 0x20225cdc68b0b92 0x13a25cec4730fa6 0x18d25cfc6db07aa 0x1dec3f94ba1847e)))) (q (q (q (w 0x2e8e1ca8027075a 0x2e9625084f709d9 0x2952589c36d1625 0xdc45034ba78e92) (w 0x2eae3a48b5c9753 0x2eb618587c10f85 0x2ebe313827714b5 0x2ec609a812d1065)) (q (w 0x2e123e6c7cd0815 0x8f438a4b858c3a 0x18bc1d38a6e9767 0x2ede1918b88976b) (w 0x18bc2108aab0e19 0x1e5e3cb80ee9557 0x181a5bbc1a916ed 0x97c5814bb98092))) (q (q (w 0x17242f14bbb84c6 0x12ec1d38b46977b 0x180a5dfcb91096e 0x2f0e2238bc1889a) (w 0x1cfa5dcc0471771 0x1bdc1b886d70b3e 0xeb25e2c8f511ee 0x19643434bc78842)) (q (w 0x2f2e2e485e09793 0x2f3620183ff08e5 0x1dc440d80df0a91 0xaa25e7c8010fae) (w 0xaa6258851b018e 0x26ba258c4a116c5 0x1abc3904b638c7e 0x1f244204bd1859e)))))))) (q (q (q (q (q (q (q (w 0x1cca5d0c61d1742 0x1cda5e9c6230c3e 0x23da5eac3510de6 0x25d25ebc7490ebe) (w 0x2f665eb88f50eaa 0x2f425edc42b0bc1 0xf543064bd18d8a 0x2ee25efc65917bb)) (q (w 0x123c1fa4be18b92 0x16bc222873297c7 0x8f43874be58aee 0xd441bf4be78c62) (w 0x1c1c2eb869697d3 0x2fae01c839c8baf 0x29863188a6117cd 0x2f9e06f80cb096d))) (q (q (w 0x4400b80151059 0x2ece11f8bb297db 0x1d125f7c4210969 0x13dc4e94bf18cb2) (w 0x19643094bf38942 0x41c2674bf58dae 0x2fe65828b9697ef 0x2db25fdc13305b5)) (q (w 0x10945374b6d91e2 0x15dc39b4a6f8842 0x2ffe379873497fb 0x1b141a3863f13bd) (w 0x2a863258aa0868f 0x1b1417ec74905f9 0x300e0f782da9803 0x25fa602c017073d)))) (q (q (q (w 0xe42603c421084a 0xd940d48b410532 0x20fc3194c098eaa 0x212432a4c0b8ffa) (w 0x2dc4592882c981b 0xcac52c4c0f891e 0x304637d8aba94b3 0x1a22607c1a7181d)) (q (w 0x183a5b1c39116c6 0xc8c5f44c138cb2 0x30561a48b9697d3 0x305e32e81ff0c1d) (w 0x212a60cc749068d 0x24e400b8011002a 0x2e2e0d38b8a9837 0x183260ec7e506ad))) (q (q (w 0xf5432c84f30d62 0x30863558744983f 0x2fd460f860d05b2 0x307e1ea86db0cb2) (w 0x1cfa611c6df1439 0x1bdc3a4834706d2 0x309e5ea89f8984b 0x1c92614c4970969)) (q (w 0x1140554c2b8df6 0xd6c5a04045848a 0xd6c59a4c2d8eaa 0x2cd63aa8299051e) (w 0xe42617c8470ca9 0x2d8a618c2a10366 0x1d7c150848f0366 0x2cd432c8aee96c7))))) (q (q (q (q (w 0x2e7a577c7550cb2 0x8da5cfc4f70942 0x1bec308860d04ee 0x1c8c390863f0d56) (w 0x30d61ea83f89867 0x30de23b84811195 0x27423e81a7016d 0x30ee37d871e9873)) (q (w 0x30f625a85db0e19 0x2d0a61fc4430b59 0xd1c5ae8a5504f6 0x310632e8612868f) (w 0x1ff2621c01517d5 0x2002622c5770ae2 0x184a623c5770ae2 0x2d62624c65b07a2))) (q (q (w 0xd245e84b59892e 0x25bc00b8b6e9897 0x313635884f296df 0x313e25084f90995) (w 0x16b2628c74713bd 0x11bc2d84c538a7e 0xa64147823698ab 0x13cc358861098af)) (q (w 0xf3c1eb8c0498b3 0x269e25089a6980b 0x13a262dc3b507f5 0xfda62ec3cf0b3a) (w 0x173a50aca150786 0xbc1f845cf8c52 0xf0c1f8402f87f2 0x3e607c84cc98bf)))) (q (q (q (w 0x3142630c31f0e29 0xdac39e4b6796ce 0xa6c1488a85046e 0x318e32f8a8298a3) (w 0x319631e85631331 0x319e148809b0171 0x31a633083730e79 0x1b9a628cc510d0d)) (q (w 0xa1a635c6cd0e9e 0x11ac2d847cd8f9a 0x31be5dd838298db 0x2b8414a828b046d) (w 0x2f0c2d74c718d06 0x31c632c8c709787 0x20fa639c04b0795 0x31d631983af0fe2))) (q (q (w 0x31de25b8247004e 0x25fe31783a712fd 0x85a61fcc3f0b61 0x11043014c7980c2) (w 0x2f0e5e18c7b888a 0x2f404c80891061 0x1d44184c7d8176 0xa8c34b4c7f80d6)) (q (w 0x320e421849e9903 0xe12642c6590d05 0x18b438a4c87850a 0xf540fc8bf49913) (w 0x322e095882c97eb 0x1832646c24303a1 0x1b5c5ef4c8f8cb2 0xeac07284ba97bf)))))) (q (q (q (q (q (w 0x183453d860e9923 0x1c3a53dc6cd0e52 0x20ec3194c938652 0x1e7c0894c958eea) (w 0x11d42e14c978016 0x9e40524c998b22 0xf82052c191031e 0x1af42664c9b88ba)) (q (w 0x327e0378828993b 0x1c72650c6d9159d 0x15b426e4ca38eba 0x329e31b871c994b) (w 0x2cd2654c14f1051 0x1c4a59ac6d50cb2 0x4844ea47138c5e 0x13c58d49d589fe))) (q (q (w 0x32ae31c86889637 0x5c656c0111051 0x32c608d8828995f 0x80a659c12709d9) (w 0x182e02e82770c16 0x20a265ac74d159d 0x1bc1d04cb780d2 0x32ee03988289973)) (q (w 0x32b600b80151959 0xeba61ec6eb1879 0x133a65ec76b0fda 0x3ec4144cbf8946) (w 0x191c3074cc181e2 0x17343b94cc38c1a 0x4a40978828998b 0x332625084ee998f)))) (q (q (q (w 0x26e2665c0f51051 0x12da666c3430ace 0x90c5cc4ccf81ce 0x11442294cd18bca) (w 0x14041ea83f088a3 0x334e25084c688a7 0x335628383b7098d 0x332a664c1351991)) (q (w 0x15bc2d64ccb8206 0x2ecc1c24cd78a72 0x122c2e14bb38656 0x12ea66dc4fd19b3) (w 0x1f543b785430752 0x146428f84b699bb 0xe6407384b88a3f 0xbc44574cdf872a))) (q (q (w 0x1ada670ccdf1192 0x1a5a671c6bb0b9a 0xdc2654ce58dd6 0x33a635e8ce7898e) (w 0x1d02675c19f0279 0x9f40ca4ced8cc2 0x122c27e85ba84fb 0x33c61dc84c899df)) (q (w 0x8a440a4cf3820a 0x33d624685bc902b 0x1d7467bc4910b81 0x33ee0f282ce99f3) (w 0x199467ec3d10c19 0x196439d4cff8daa 0x13ec4cf4d018daa 0x1b6c5ee4d038942))))) (q (q (q (q (w 0x31c636a8c709a0b 0x341e32f858f0e81 0x133251ac7531469 0x116c0ca4d09876e) (w 0x342e12981e688b7 0x133a4e9c6db13a5 0x16843a04d0d8bda 0x1b0c4bc4d0f8cbe)) (q (w 0x317e0178c5e92f3 0x2c9c24584fd0c7a 0x344e3d881d29a23 0x34560d5848b0b79) (w 0x195a68bc4fd1655 0xedc2f94d198b9a 0x34763618b389a37 0x31a268fc50719cd))) (q (q (w 0x11742774d218dee 0x13e42764d2389da 0x1d6c58a4d258da2 0x349e36786e6962b) (w 0x34a635c85091671 0x34ae26584330999 0x1702696c2970721 0x16c2764d2f837e)) (q (w 0xf742754d3189d2 0x128427c8d309a67 0x18dc2f84d318da2 0x16602c84ee9a6b) (w 0x16fa69bc6bb0dcd 0xb242f84d398356 0x34f62b685ba9a77 0x1b9a69fc5910b75)))) (q (q (q (w 0xedc2f74d418d4e 0x351614f86869a87 0x2da2684c6c71a11 0x128427b8b698d86) (w 0x352623b83fa9a8f 0x352e48486151209 0x329a6a6c06f0291 0x13f44f04ca78d82)) (q (w 0x11fc2de4d4f8b1a 0x354e14e86889aa3 0x16ea6aacb950995 0x12942654d578b16) (w 0x30ee31b8c3a9ab3 0x34ca6adc26f0d09 0x12946844d33824a 0x357e2e685f49abb))) (q (q (w 0x2c626b0c5910b79 0x1b0c6664b198d82 0x115c22c8740999b 0x359604183f89ac7) (w 0x10c426386ad0e39 0x184a6b3c6c3085a 0x16f26b4c6db07aa 0x6ac2e24d6b8362)) (q (w 0x35be0d585bc9adb 0x153c2994d718abe 0x35d619482c09ae7 0x35de244808f0179) (w 0x35e637b83491631 0x198c6bdc4770d0d 0x1a2422c86809afb 0x34863a48d209aff))))))) (q (q (q (q (q (q (w 0x1d241a34d818dae 0x50c52385b0868f 0x360e2b384c6948f 0xfc26c2c56d0b5d) (w 0x361e1e78477076e 0x1a026c4c1c90be5 0xedc6694d8b8cc6 0x129c2cb84ec99a7)) (q (w 0x363e1a782da9b1b 0x13b26c8c48107f5 0xbac4574d93894e 0x17d468585ee9b2b) (w 0xfea685c69f0d62 0x3cc6ae4d978916 0xe641cb8a6281e7 0x36663ae89f09abb))) (q (q (w 0x1c726cdc6df05b5 0x1b0437b86370e92 0x367e133849e9b3b 0xfea52ec6d914b9) (w 0x368e2458da18106 0x36962ac86c3098d 0x79a6d3c5350e49 0x55406c4da984a2)) (q (w 0xacc1c941558956 0x23fc0ee82db07b2 0x17342fa82ff040e 0x20526d5c6d91b2a) (w 0xc24194832704ba 0xac434b82c1046e 0x225c1cc890f0546 0x2056203839b121a)))) (q (q (q (w 0x205416d820705fd 0x17d42f781c904a6 0x1b6415b83751b2a 0x7bc30448159236) (w 0x1acc3a282db0c96 0x1b641cd83970d56 0xdc46d58909102a 0xdd4531891b076e)) (q (w 0x13742b6810d056e 0x23f41cb839909c2 0x141c48048158d8e 0x337c47c86e1102a) (w 0xb6a40acd9510f2 0x246c1b88dab9232 0x7e4283890114c6 0x43466f88f90dba))) (q (q (w 0x21e41cb839909c2 0xdfa6d6c8af1b2a 0xb0c34b8139061a 0x1edc3df8321054a) (w 0x179413381cd0386 0x242430a8b2f0c06 0x138440a89051b5a 0x243444b8399072e)) (q (w 0x21e41cd8395000e 0x22ba40ac8fd1b2a 0x20546d6c8c905be 0x1b641b882da902b) (w 0x205627b88149b5f 0x365443c8cdf1b59 0x22ba40ac81511f2 0x20546d6c8e105ca))))) (q (q (q (q (w 0x36546708878902b 0x36c6194837e99c3 0xfc401784350785 0x103423d8c629b67) (w 0x5c4174c638ea6 0x36d649480150022 0x2ab45a7c36b169d 0xa6c1488237150a)) (q (w 0x157c04781709b6f 0x197414586809b73 0x13826ddc72314da 0x1441f04dbd892a) (w 0x36fe1f883fb08be 0x102a6e0c6d50c19 0x2fca6e1c42b0a32 0x1b745384bf38db6))) (q (q (w 0x196436a861294e3 0x270628489c08c27 0x93c6e2c03903cd 0x1c7435585f10ee6) (w 0x371e3ac863713e2 0x180c30382670385 0x372e2e688fe9b93 0x1c8a599c4791665)) (q (w 0x30aa6e6c3430ebe 0x1dea615c23714da 0x2aba6e7c0e101d2 0x5c4274dd18a7e) (w 0x374e4448011002a 0x52573c0cf15cd 0x32826eac47508fe 0xc3c11b4ca186d2)))) (q (q (q (w 0x1c8438e82571baf 0x22c645882c29bb3 0x1c42669c6c719a5 0x11045ce4ddb865a) (w 0x13742d586ed084a 0x125429f87110e2a 0xa9c0148c969bbb 0x325e25982c3058e)) (q (w 0x32524ecc55713b1 0x1c3c21585d70486 0x344c3e14c958e22 0xb0412187149a27) (w 0x11041e64ddf865a 0x7040e28d749bc3 0x269e27b89a69bc7 0x137a6f2c19d0b5d))) (q (q (w 0x2c1a6f3c7450ada 0xb7c4484b0783fe 0x5400b87ea9bd3 0x78452547eb8022) (w 0x128427b8d089bd7 0x196436a8ace9bdb 0x37c618f87249bdf 0x1ffa5eec5cd17b9)) (q (w 0x1ab427947ff8fae 0x15d43994df38e8a 0x14fc4cd4df58dd6 0x37e6319870e9bef) (w 0x13aa6fdc4fd09d9 0x7d46204dfd89fa 0x37a46f1889283eb 0x15942a987ea9883)))))) (q (q (q (q (q (w 0x4e42714de3914a 0x1b1c1db84ce9bff 0x225417288909c03 0x197c6bd4e039882) (w 0x381617588909af7 0x224a53dc65914f5 0x21c4703cde9159a 0x382e28786e69c13)) (q (w 0x2b02706c53f096d 0x14444f74ac18a6a 0x21c2707c1bb13df 0x384e7038e119c0a) (w 0x224c0e081c50589 0x159c3904e159bd2 0xf145314e17863e 0x385e3618e169c33))) (q (q (w 0x2bda70dc661066d 0x20c0a44af78512 0x387e22b85c49c3b 0x1a5a710c2eb10e1) (w 0x71c0e2849b0de2 0x389621185489c47 0x2ce2713c57514ed 0x226c36184930a0e)) (q (w 0x38a670188a71c26 0x1a5c374875d1c2d 0x384c44d81c71c52 0xb0406d8e03114e) (w 0x224c70a81c50382 0xdb40ca4e179bd2 0x385e70b889e9c53 0x2602715ce111c4e)))) (q (q (q (w 0x9641ae84cf1a5a 0x1c8439181510d5a 0x36c1a1817902e6 0x1d8436188a51c2a) (w 0x229c709889b0ab2 0x171212cc1b71c06 0xd8a696c48b0a0e 0x1f6426f87e106aa)) (q (w 0xb042d683310272 0x96444f85751c2a 0x7040e28e2b112a 0x380c112821f0436) (w 0x9667088de91126 0x16bc09c83551485 0x1f743f088171c4a 0x87c10d83310fb2))) (q (q (w 0x15d47098e03044a 0x11043468a628437 0x20643e9821f97ca 0x67c2d78e250846) (w 0x385471182c10436 0x225c0e081c50aea 0x224c7098e031146 0x86e12c8e111bd2)) (q (w 0x385a112c6dd160d 0xc7c160421b8436 0x1f861588aba84b3 0x15b444bc46b0b5d) (w 0x159c3a48720913f 0x22a437b82c1063e 0x1b0c0e081c50436 0x380c4538e131136))))) (q (q (q (q (w 0xfda10dcde91126 0xbb444848a3878a 0x380e29f8ad6960f 0x1faa708c3a507ed) (w 0x116433547eb914a 0x385e34086891c27 0x159c566cacd1135 0x1faa711cde91126)) (q (w 0x1a043448663085a 0x17bc01c81e70516 0x1be41a58a6d0be2 0x18dc65389f10d56) (w 0x1fae3608de9114a 0x224c0e081c504b1 0x388c3f541c59bd2 0x179a12cce0510e2))) (q (q (w 0x128436184cf074a 0x385406d80e71136 0x86c44e81c70382 0x1c8c3168de91126) (w 0x388c12c88a1038a 0x1a220e0ce0510e2 0x274a0e2c63d090a 0x13d459c41c78a06)) (q (w 0x229a12cc4a10d86 0xd0c50d41c18382 0x70662081c08fd7 0x22440e082e51129) (w 0x22861ea8dca8383 0x140c27b8acd10e1 0x37a4449821b113a 0x1b0c2c687689127)))) (q (q (q (w 0x13bc22e8de30996 0x224c0e086df09da 0x381c44d84a10e52 0x4cc10d889d160e) (w 0x227406d82eb10e2 0x21c670a82e50436 0x128444d82eb1c11 0x225210dc21b113a)) (q (w 0x28344538c410eaa 0x224c0e08e1501b6 0x226c10d88711152 0x2dc20e0ce211c0e) (w 0x704448421b891a 0x21c66ca88788383 0x201220ec39b0839 0xe6c2e548058736))) (q (q (w 0x201e1cd88068b97 0x349243cc6bd189d 0x337c43848918942 0x22563a48dee9127) (w 0x3ca44dc4f719a5 0x1d7c3f540f38a1a 0x22763a989108fd7 0x2c0a452c615165d)) (q (w 0x18545f048a78c2a 0x24463678cc29153 0x335248ec6d51239 0x10bc6b34acd8d8e) (w 0x2cbe3608c3a960f 0x332259cc6cf19c5 0x1d246bc4be18dbe 0x31060de8db89877))))))))) (q (q (q (q (q (q (q (q (w 0x370a627c4f71b0d 0x141c44c4cc38c3a 0x2ef630a8bbc9133 0x2d9a4bfc54312fd) (w 0x10646314b678dee 0x21ee3a9887a8833 0x2bba612c6d91849 0x1aec6e34aef8daa)) (q (w 0x298611d8a6098c7 0x2fc263ec1a718f9 0x1d746884bf18daa 0x2d9e3a38b669993) (w 0x2ed2209c41315dd 0x108c5374aef8a86 0x2aae2118aaa94df 0xd1a5dac543180d))) (q (q (w 0x20443543478dae 0x1b442b4c079182 0x18544334cd39996 0x1c448a4cd590ca) (w 0x14f42054cdf9182 0x1ab46864ce38a6e 0x159c390872317a2 0x310a686c1070692)) (q (w 0x1a1c3318c43802e 0x10d40f4820f07d6 0x132c26782370072 0x1ab437d86f904a6) (w 0x28145e887230c56 0x1b0c2b381070692 0x34460e782c497a3 0x295265ec1c11979)))) (q (q (q (w 0x1d4c67b4d258e96 0x1be42aa8a0499ef 0x359e2e786b6940b 0x1c8a6bcc811107d) (w 0x43c2704d87886a 0x122c2e04d95893a 0x2ea636c8ba89b73 0x1ada5f6c95317d9)) (q (w 0x141c2dd4dc38db2 0x3045d14dc78916 0x2e8e0e081430282 0x17126f1c10f09bd) (w 0x141c2ad8de9837e 0x295a6f7c7670916 0x25f426e810f078e 0x20842bf4a578382))) (q (q (w 0x246c4b68e058faa 0x38261f184ca9c0f 0x385636b84a709e5 0x3886205853b0969) (w 0x388e0e0877b197a 0x38ae2a18a9b0969 0x12d4388802714b1 0x3aa52cc1c1096e)) (q (w 0x3ae0e0876b0f26 0x17942f082430c69 0x62717c6911c5b 0x21a400a8011002e) (w 0x387e70f85be9c63 0x3692719c5610e49 0x163c2e04da589ea 0xcac3884e3588ea))))) (q (q (q (q (w 0x38e60cd8c869c6f 0x5cc13c82551bad 0x9560c889ed02e2 0x9e636d83d515f5) (w 0x27b637885790e65 0x27e257dc7fb0799 0x375e0e085790af6 0x2ea271dc2a50e4d)) (q (w 0x26245204e3d8e96 0x133a520c6d50c1a 0x16b271fc69d0d62 0x26fa211c5af0846) (w 0x29124dfc6d10eb2 0x7045684a458382 0x241e0e0890695a3 0x2a3b5c1c10ed5))) (q (q (w 0x7043b7400b8382 0x2d1e0e08b468edf 0x1dc23bdc1c10ef5 0x7043bb47718382) (w 0x1f1e0e087c68eef 0x1f0a3e4c1c10f91 0x7043ba47c38382 0x1efe0e087be8eeb)) (q (w 0x2efa114c1c10451 0x7045aa4bbf8382 0x309e0e08c2696ab 0x2eb24fcc1c113f1) (w 0x7045b04bad8382 0x2f3e0e08bce96c3 0x2e823cbc1c10f2d 0x70466e4ba18382)))) (q (q (q (w 0x325e0e08c9699bb 0x3252458c1c11161 0x7046e74c958382 0x7060e08d129b9f) (w 0x344e140846b0d11 0x20a2720c0151051 0xca45184e4381ee 0x391e175888c9c8b)) (q (w 0x3894724c7d71035 0x392e3bb87c69c4b 0x27e2726c7ad03a5 0x48a727cb9d050a) (w 0x19ac3414e518b9a 0x94c12486829ca7 0x19c3b5877e9cab 0x1f0c3dc81c28eff))) (q (q (w 0x39662bd87389caf 0x16b272dc5750b59 0x214272ec56f0a6e 0x251c00b8011002a) (w 0x18f4240867e9cbf 0x398e3bd840a9cc3 0x39962b485551ba5 0xca41a88c950581)) (q (w 0x3256348868b0d26 0x12a436f812d09d9 0x122c31b86889ccf 0x5dc0bf81789cd3) (w 0x361e2198d8682ff 0x151265ace1b1969 0x17ca70dc7d31032 0x1dbc4f341e383c6)))))) (q (q (q (q (q (w 0x3ae06080ea93cf 0x39ae2b9856f1001 0x1d12736c2630ca9 0x14342644e6f86d2) (w 0x4061dc81011ce3 0x4263658109099d 0x350a728c6dd1ca1 0x350e31486250d8e)) (q (w 0x7e445f4e7392a6 0x20043fb83cc9ceb 0x39e6073813e9cef 0x1cf273dc29d117d) (w 0x39d43074e7d8daa 0x39d631386290dba 0x2b2273fc77b15f5 0x25aa564c2db078a))) (q (q (w 0x18a40914e8192f2 0x37142f741238c4e 0x127434b4dc58be2 0x3a1629a85b09d07) (w 0xde01b80d1073d 0x52407d80f1073d 0x156c2e04e878372 0x254c0ea85f09d13)) (q (w 0x18a431282350466 0x8ce2508da483ab 0x156436184a119cd 0x3a2e14f88689b4b) (w 0x66c7454e8d8342 0x23c417588891d17 0x23c414083851cf6 0x14d47134e8f9cf6)))) (q (q (q (w 0x25ac7198725128e 0xc7c312862b0652 0x3a4e16f88d89d23 0xbac4448e8f1d22) (w 0x39ec47886df1272 0xca47404e8f8d32 0x3a06312862b063e 0x25ba74ac5350969)) (q (w 0x2602747ce8f0db2 0x14d406d8179053e 0x25ac1a68aaf1692 0x1b1c36083a51252) (w 0x66410785f10be6 0x189411a822f070a 0x39ec47882810c52 0x83c2f8422f856e))) (q (q (w 0x8bc194896b0d82 0x39ec47886290c4a 0x20c33e83fa845f 0x24a407388890a06) (w 0xca44b5871f1d02 0x23c4315831f0c4a 0x291a11ac3a51cf6 0xfec0418889033e)) (q (w 0x2f0c4548b469303 0x2abe444819f027a 0x12dc33e89810a06 0xe941d583a7046a) (w 0x172430a890f0c36 0x3a044948e7512ba 0x251c39285350e3e 0x1894194896b1c66))))) (q (q (q (q (w 0x39ec478862b063e 0x179415f84ba846b 0x18ac3928535046a 0x254c2e486150c4a) (w 0x25ac18f8e7512ba 0x23c474089290652 0x2abc4a342359cf6 0x243c30d84fd0a06)) (q (w 0x172430a8e7b11e2 0x25ba38fce7512ba 0x67c5fe8889133e 0x39ec4788bc306f2) (w 0x2e624c0ce7512ba 0x251a557c497121e 0x1c7c55789810eba 0x1a3429a842b0e46))) (q (q (w 0xafc0e784b90976 0x185431285e50bc2 0xc7c73a895d0b92 0x24a4194896b064e) (w 0x1c7e73d88f11d02 0x26062b0875d0e45 0x2b443014aaf8c4a 0xfc40d08b5b078a)) (q (w 0x1d2433e886912de 0x243c3128723053e 0x172430a8e7b11e2 0xe9c1d28e7512ba) (w 0x21a42358a648cfb 0x1894313829f0cfe 0x14d438b8e7b11e2 0x4346c747178cfa)))) (q (q (q (w 0x67c09e83831b1f 0x1c5c281888901ce 0x1a8438f8aaf128e 0x25ac49482350d3e) (w 0xc9c19483211d02 0x23c47478281063e 0x8d611789531cf6 0x1c5e0cf82eb1111)) (q (w 0xb6c38fc6b51bf5 0x1c5c4a381330b1a 0x8d41be8385069e 0x39ec4788e8f0502) (w 0x39c54c82da846b 0xde474889290d42 0xe12557c34f1d02 0xbac4448aaf1d16))) (q (q (w 0x2abe73d88f10502 0x2abc4b785930e89 0x38ce313862b069e 0xc7c194898112d5) (w 0xa043128e3306fa 0xe0a4c0ce7b11e2 0x39ec47882811d1a 0x12e2719c981128e)) (q (w 0x14540888dcf0cfa 0x25f429a8ce31112 0x2f0c2d6849505d6 0x3a041bc896b1252) (w 0xc7c19383290642 0x23c4370890f0c36 0x25742e486151cf6 0x1d142b689471cea))))))) (q (q (q (q (q (q (w 0x38cc1a78aaf12de 0x24e44c086270c56 0x8d4747822f12a6 0x8bc38b8384845f) (w 0x8d449c8981128e 0x3a3c73d88f10502 0x1b240ea422f9d26 0x91c2f141d592a6)) (q (w 0x185473942358482 0x8bc17689668cfb 0xc8419387c8845f 0x260603f83f88e2f) (w 0x2602557c53f1549 0x8bc45f49818a06 0x38ce0cf8382845f 0x39ce0e887b10f85))) (q (q (w 0x39d6376853b0e19 0x1b6473dc3711601 0x3a2e09084ea9d03 0x80a746c089016d) (w 0x2f82105c04f0416 0x162747c20300ba 0x824117405980ba 0x13e4747422f917e)) (q (w 0x3a4617688be9d1f 0x1a02749c6eb0e1d 0x3a5e3138625045e 0x1eea74cc53f1461) (w 0x3a6e0878dc90eee 0xb1a74ec53915a1 0x15d42d54e9f8392 0x3a8e3aa8e969d43)))) (q (q (q (w 0x1b7c752c1331749 0x15b42ba89291272 0x6742d885af0a7e 0x1a0c235848f10d2) (w 0x25bc3128627045e 0x25ac3b389471d46 0x200a478c8f10ebe 0x38c68848038ef6)) (q (w 0x3a9e15282c09d47 0x3aa62bb864d0e65 0x2adc16280e30759 0x22244788e969d57) (w 0x3a5e29d8c2891e3 0x36c2756c7751075 0x2d943a288d9069e 0x18ae313862b0dae))) (q (q (w 0x172445484db1b91 0x178406e8c8c9d5f 0x18c1d6877b0bca 0x3abc0a0813d003a) (w 0x1eec3f7862b1272 0x1ff420588010f66 0x350c4a985c91786 0x15042b689290cfa)) (q (w 0x16bc29a85390a7e 0x67c487861b0b62 0x48a1d6ce9112ce 0x21a41d6895d0daa) (w 0x122c24789470ed2 0x1894313868308d6 0x3a443828375045e 0xeb607382c68247))))) (q (q (q (q (w 0x1294159812915bd 0x43c06f813e8c57 0x32361e488a495bf 0x22fa758c57b0815) (w 0x1a0447888890246 0x48e11786250c4e 0x23645e788a903a9 0x243c30d80e701ca)) (q (w 0x12c2759ce9112ce 0x14f475944b18d86 0x50c06d84b11252 0x257429a896b0282) (w 0x3ace31386291a0a 0xebc5d284b91251 0x4346e485c90dbe 0x1dc409e83cb0196))) (q (q (w 0x2f3c3dc87ef0fee 0x1464487861b188e 0x15d449c85770ada 0x350c5e589528fdf) (w 0x14f4213842b1252 0x3acc03280630fde 0x15d449c8d0512ba 0x16bc43485190aee)) (q (w 0x1a0c235848f0b62 0x8bc31486250c4e 0x251c0cf874912de 0x12e23f7c96b0eba) (w 0x338c5a38dcf14be 0x75449488d90a7a 0x18c4ae86150cfa 0x3acc682886900ca)))) (q (q (q (w 0x243c314861b091e 0x8bc3418e9112ce 0x15d449c86250c4e 0x16c42d785190aee) (w 0x67c3f7868308d6 0x1d243ae896f128e 0x25ac11786250c4e 0x23c409188bf0d02)) (q (w 0x222411786250c4e 0x7560738b488247 0x1f22117c35117fd 0x13f4578461b84ce) (w 0x1bb428c870c8c4b 0x25f409c899a8c4f 0x43c088877a8c53 0x1bbc192870e8cfb))) (q (q (w 0x21a62ef82c08fdf 0x36c2444c3a513b5 0x206c2a348d9833e 0x141c2de481b8fae) (w 0x243e213881a91e3 0x24a636f813315d1 0x24e61a983510f8d 0x38aa4a3c8a91b79)) (q (w 0xbac45f4953892a 0x112420541238246 0x25760828ad8917f 0x1a024b3c7bd0385) (w 0x1a2c302496b8ea6 0x2b662a08c5492df 0x1812574c56f0815 0x2882578c26504d6)))))) (q (q (q (q (q (w 0x11ac1f94c558952 0x36c62248e229a87 0xc72711c04901d5 0x5c0a7870106ce) (w 0x2744148aad046e 0x48c15580990136 0x3ace2c98e3c9d23 0x138275ac44709c1)) (q (w 0x3ade33e877b0792 0x102c1d785191851 0x9d41014eb98fe6 0x36bc1b8819500aa) (w 0xc141be4ebb8356 0x12d275ec7d10616 0x1a5a5edc3a717b6 0x3afe31182270f8a))) (q (q (w 0x312e3ae85611895 0x38863f983af1c41 0x2f02760c51d0d2d 0x102c5e0ca57078e) (w 0x1ddc75e86970c46 0x3aea761c4951d6e 0x112417d4ebb8b26 0x3b1e2bd84dd1d8b)) (q (w 0x36e450d85911959 0x6ac3ae8349140a 0xf244a34cad8246 0x3b260cd8066928f) (w 0x2b7c205813d0f0e 0x295c761857b021e 0x32b4461853b128e 0x14d415b8ebb118a)))) (q (q (q (w 0xeac25b8427072a 0xaac45e84950972 0x200256fc8bb0b92 0x2c3b88ebf1782) (w 0x2641f04bc1892a 0x3b0e1fa80bb08c2 0x147c765c81f0a8d 0xe5427084dd0cfa)) (q (w 0x125425b84b9084e 0xfd424585149d9b 0x100c2a34ecf87ee 0x151c20183cc9da3) (w 0x44433e87fb103e 0xf147678061027e 0x1372769c13709a6 0x3b5e2d78ed59bc2))) (q (q (w 0x251c223819b0ed9 0x25f4270813f027a 0x2b7c461810d0a76 0x109c1ca8535195a) (w 0xeac2fd88bd096e 0x1db645b84950972 0x102c612857b1189 0x137433e856d0a3e)) (q (w 0x12bc4618ed309c2 0x12e42138395074a 0x48c45e8495096e 0x30962c98cf695bf) (w 0x215c6128ec71189 0x50c33e819b0816 0x2312612c8bd027e 0x102c6dc857b0ea6))))) (q (q (q (q (w 0x138426e867d0ada 0x30940308ecf078a 0x1b8456f853b0356 0x14d409b84d3095e) (w 0x12e42138395074a 0x22dc45e8495096e 0x12e41d5876d15bf 0x66c3e6476d892a)) (q (w 0x43c270813d078e 0x14ec53089471782 0x17245dd8cad1186 0xe5429a82b715be) (w 0x12e41d584b7084e 0x1db445b88bd092a 0x39ac4bb8ed68edb 0x19f43b887fb0816))) (q (q (w 0x14dc09e810f0222 0xeac45e876d033e 0x12dc25c8395084e 0x1d4c3a0476d892a) (w 0xdc444a47cd86e2 0x15ec7368bfe95bf 0x188475f4c259272 0x1f0c29d8bb699ef)) (q (w 0x1bb43884ebf9002 0x14dc4004ed78a76 0x137421185ad0882 0x16c276cc4950b5e) (w 0x39ac537cce314de 0x2c67b8ed90ae6 0x1254088867d0ee2 0x1f4434b4cf7833e)))) (q (q (q (w 0x3abc4628bd50de2 0x1ddc5e087b71d76 0x22bc08681110ede 0x12542e48bdb0bf6) (w 0x88475f88c29783 0x23143e88e3d043a 0x1ddc29085790d2e 0xf1c1e4840b0ee2)) (q (w 0x2f044be84e10ada 0x12542e48eb717b6 0x2fe25e0c8bd115e 0x2fe636283490ac2) (w 0x224008855f02f1 0x2740a781531052 0x164c42b81950322 0x80413488c50156))) (q (q (w 0xb6c3e380871272 0xd3c18f83030656 0x1b7445e8383070a 0x3142055c1230356) (w 0x48c24586590ea6 0x12345b88ca898a3 0xdc46d781910402 0x231442b85931c7b)) (q (w 0x112422582fb015a 0x125426e8afb0882 0x2c9a225c1ab1176 0x189c462862d0ea6) (w 0x22f4457840b0af2 0x38f442b4afb8502 0x113c2bd80ad118a 0x112c2b68afb0886)))))))) (q (q (q (q (q (q (q (w 0x2ac1408a61010e 0x6ac5fc88c315de 0x19f43b887770f16 0x43409c813b0222) (w 0x22ec45780db0ba2 0x39406f82ab1782 0x2fe2225c2b70eda 0x18c4387444f8356)) (q (w 0x27741bc89390f17 0x1a5c2e3860d0c96 0x15e437587fd1d7a 0x22f44578c51118a) (w 0x2bee42b86dd116e 0x36404e84ab002d 0x20a40a78c41031e 0x2bec1408b71198e))) (q (q (w 0x6640cd8857091a 0x39fc01e80430282 0x111c22788c315de 0x25f4270856d078a) (w 0x22dc5e088bb0896 0x36c2e882b7092a 0x1db445780df01ca 0x12d2225c1230556)) (q (w 0x1dec671840b074e 0x138402185730ade 0x67c67b814112fa 0x37c45788bd0896) (w 0xadc24a876d01ca 0x286c2c88b6c8897 0x3acc47b444f9b72 0xc2c3e8476d91d2)))) (q (q (q (w 0x12346ea898895df 0x6442e0874102a6 0x6dc2c987571406 0x157c5b649898246) (w 0x111c3e94a038a9e 0x147c2a38ecd1032 0x125425b84b9084e 0x2f0633e8ce295f7)) (q (w 0x12dc2d48573027a 0xb744564bf9892a 0x36e2225c44b1883 0x31460df87610ac2) (w 0x33de39286e90e65 0x38f641d86ef1bf1 0x32f2757c6ef0e1d 0x4440878ebf884e))) (q (q (w 0x26453580149d9b 0x48c42b8ccb19a6 0x53c0478e4094d7 0x1644535817302f2) (w 0x215c24681ab0b0e 0x57c05b4a6b8246 0x332c6698099031e 0x3a447144cd390ae)) (q (w 0x7840a8808f046e 0x38a6167817302f2 0x215c2468a6b19a6 0x6c01081430336) (w 0x22bc46183491d9a 0x43429a88b90d92 0x48c45b81ab0556 0x1a5c2ff865494d7))))) (q (q (q (q (w 0x3374205884303e2 0xbec4bd844904d6 0x2f5453586eb0a76 0x22f4457844b056e) (w 0x137425b84b9084e 0x25f4088810f092a 0x2ab467d882894d7 0x8040ff814f1996)) (q (w 0x36bc2c98ebb0322 0x6ac53588c506e2 0x43422588b90d92 0x48c45b897d0556) (w 0x33760108cbc94d7 0x33740a1819f14d5 0x112c4be810f0222 0x12dc25c8427115e))) (q (q (w 0x112c65e4a6b892a 0x12dc25c8427115e 0x33ee088810f092a 0x48c15586c91c51) (w 0x2ab41b68b229c53 0x215c2468cd31c52 0x6c01081430336 0x112c45c810d19f6)) (q (w 0x125425b85350972 0x48c0d58a6b0ada 0x111c0108a5e99a7 0x50a67dc4e1027e) (w 0x2fe42d48e418042 0x2fe624a84b9096e 0x33ec5fc8cd3116d 0x22bc2258a6b0a3e)))) (q (q (q (w 0x12dc25c8427117a 0x147c67d4a6b892a 0x12dc25c842712fa 0x29ac6204cd3892a) (w 0x230c2b08cac94d7 0x17ec75d88c514ea 0xebc1fe84291cfe 0x1fcc25982ab115e)) (q (w 0x230a620c49509ba 0x14d445b8cad995a 0x3b346d882fa9d9b 0x36c645e88af092a) (w 0x86e140821b1051 0x1734055814f1482 0x3aec10081911186 0xdc46d785931d66))) (q (q (w 0x1ddc45c8db1118a 0x22bc3b587890556 0x13741e288b70356 0x150c6564a41892a) (w 0x14d445b8a41195b 0x36c24a8c41096a 0x38a404a4a41916e 0xb3c0bc81e503c2)) (q (w 0x230c2b08c418692 0x107c214857f14ea 0xaac36483fd07fe 0x36c62b688b70356) (w 0x36c45c84b3197a 0x2b8a714c8af1056 0x804055814f0436 0x36bc75d8191032a)))))) (q (q (q (q (q (w 0x10fc2bd88c506e2 0x22f44578eb90a8e 0x15b445b81ab103e 0x310446140ab8a32) (w 0x14d4055841f0a86 0x29042b68e29096a 0x1b2424a88b70356 0x1ddc08680db1172)) (q (w 0x22bc3b587890556 0x338c5f785b08157 0x3b642b98e6b0437 0x19f43b888ad0156) (w 0x44409c813b05ba 0x112c45e88af092a 0x2ae53580df01ca 0x17d418081ff0f41))) (q (q (w 0x17340f886110bde 0x172c45d86970dba 0x297c3f683c90a42 0x12541d78cbd1d72) (w 0xf1445c88bd115e 0xadc09183a5088e 0x230a2e5c8b90d92 0x331c53a81e5182a)) (q (w 0xffc3648db10afe 0x2a2c41447898852 0x94c0f282371d22 0x17bc2fa885703fe) (w 0x1b742e6819b0c22 0xf402188bb0282 0x2084415876f1d6e 0x15b436488af0f12)))) (q (q (q (w 0x22b42708447078a 0x172c091841f074a 0x1254270897d1172 0x39406d844b0966) (w 0x172e0558a6b01be 0x1f0475e821d1849 0x151c2bf86eb0d2e 0x20944218eb7100a)) (q (w 0x1ff420588011032 0x22bc3e987d70faa 0x22b42708447117a 0x12d429a8cad0a32) (w 0x112c15b88b70b96 0x25f453580df01ca 0x102a225c4950156 0x10c3bd821b8436))) (q (q (w 0x112c0cf856f0282 0x39445e88af115a 0x13842238a6b01be 0xb74055897d092a) (w 0x112e38582c68157 0x23744688eb311bd 0xcc411487da8b97 0x102620485468f13)) (q (w 0xbec5e9844913f1 0x1ddc3e847a1872e 0x302419f8b409033 0x1bac4a9840a9043) (w 0x32f2412c5790af6 0x29061cb8111021e 0xb1a535c19f0b61 0x22fa545c327039a))))) (q (q (q (q (w 0x24e439b87390a3a 0xeac545867d0eee 0x444087842701ce 0x2fbe2138a40917f) (w 0x1b8409b80ab05fd 0xa8c6088c569813 0x1d841a186970722 0x14ec73f88c30b92)) (q (w 0x12dc45784030a3a 0x6dc088810f09ba 0xeac4be8c0906ba 0x125445580e70972) (w 0x151a608c1230156 0x3044205844905f6 0x137425b8427117a 0xeac33e881f116e))) (q (q (w 0x125445580e70972 0x304645780ab12fa 0x30444c4c9891189 0x22ac07384b70a6a) (w 0x30241ae810d092a 0x3046055897d116e 0x1a8c1268a8f05b5 0x1b043b087210722)) (q (w 0x9ac3d04a8f8246 0xcb44c482fb12f6 0xc7c54788c30a76 0x2adc16382a3054a) (w 0x304445c8bef0052 0x43460481b706ba 0x109c29a897d09ba 0x22ac07384b70972)))) (q (q (q (w 0x1e8645b80ab092a 0x4fc09e80431d91 0x26263c3867d09c2 0xa9c2e48ce515f5) (w 0x4fc021877b079a 0x200433e87f709c2 0x12dc213857b0816 0x39c25c83ab0a3e)) (q (w 0x37546574a8f892a 0x6fc71a85c108fe 0x1b641af873f0dfa 0x22bc54788c50eae) (w 0x39c25b8535117a 0x22dc05584951156 0x48c60487a10ada 0x20a402a82da97df))) (q (q (w 0x372445d814f0dba 0xa455b82a30d26 0x22bc3de867d0036 0x36e2608c111021a) (w 0x102c2bd88c50eae 0xd740c881951822 0x334c08684db036e 0x15b428f8c0917de)) (q (w 0x22f445788b70f42 0x12dc25c84270a6a 0x2ac24a88ab01ce 0x2fbe0cf8ed88f43) (w 0xd5416182190661 0x1ccc72c868f0de6 0x302444a88c49813 0x11245f788ad06ba))))))) (q (q (q (q (q (q (w 0x338c3f187dd1176 0x1dbc3bb877114ae 0x12e421383ab0cfa 0x14fc46184dd0a6e) (w 0x4440878495096e 0x39c3d08bf912fa 0x2ac45788bd1156 0x1fa63f4835497df)) (q (w 0x2afc224826b0816 0xc7c4dc88c50e66 0xb1c456868f054a 0x50c014819f156e) (w 0x22e466e8a410d82 0x230c087811117de 0x14dc29f897d09ba 0x14d421387a117f2))) (q (q (w 0x22f407384b70972 0x125405588ab115e 0x1e2e195878a8157 0x36e23d0c75d13dd) (w 0x122c1f849b98ea6 0x19642c98a549483 0x17fc34b4bef8daa 0x100c28e89ed079a)) (q (w 0x30462c28dd29813 0x3aba60ac6f7194d 0xc0894c258646 0x21c46718a5f0f46) (w 0x39da3d1c537084e 0x8043084c418892 0x188c3108696995b 0x3396378840a995f)))) (q (q (q (w 0x36c639c87370892 0x1ce437884491035 0x14445204e298e6e 0x3a4604c805e9c6b) (w 0x1ccc57784490ff9 0x3ae65e9868f157e 0x3aee37983030e6d 0x3702764c4410b5d)) (q (w 0x1022766c6590b9a 0x1b6416d44018802 0x3b6609183688813 0x3b6e2a1853b1001) (w 0x3a9a76ec6370be5 0xff47684ea7864a 0x12dc75f84b89da3 0x147418486f49d7f))) (q (q (w 0x9a613480968deb 0x23aa76fc68f0e19 0x388a770c8f5182a 0x25f425a84dd004e) (w 0x281a711c871092a 0x1c7432286d906d2 0x1d2409186c10dee 0x3b8e3a48ba886d3)) (q (w 0x3b9618f8e9f0bed 0x366631b8d990eba 0x3b9631b8ee513e1 0x2d0452a830f13f5) (w 0x3b742f7824f0d4a 0x1bdc58c86370d82 0x158470749fb8246 0x1d743af88e89c1f))))) (q (q (q (q (w 0xc60188da89dcf 0x2dce36c835f16e5 0x3ac26d4cdf10585 0x17346094df18af2) (w 0xd7c39f4eb18daa 0x44c2704ee98db2 0x2c205879f088e 0x3a443884951b9e)) (q (w 0x36e4440400b81c2 0x3bb63ae88d09dd7 0x1eca777c93917fd 0x17ba778c3af0fe2) (w 0x17342f74ef38d56 0xd6e091835a9deb 0x204a11bc123046d 0x48c51d48138246))) (q (q (w 0x26be09189ae9477 0x29b2548c1231521 0x48c5564a6d8246 0xcd60918334955b) (w 0x2a0a55ec1231579 0x48c19b4a838246 0x296e0918a5a866f 0x425a1c1231685)) (q (w 0x48c12640118246 0xa5e0918296849b 0x5a00ac1230029 0x48c5b140178246) (w 0xd1e091834696c7 0x2de2619c1231865 0x48c6164b798246 0x31c60918c70985b)))) (q (q (q (w 0x2cd262bc12318ad 0x48c6024b358246 0x37660918dd8980b 0x36ea650c1231941) (w 0x48c6db4dbb8246 0x37560918dd49b6f 0x952615c1231855 0x48c62142558246)) (q (w 0x39be0918e6e9887 0x32d254fc123153d 0x3044f341238246 0x444294cb590e2) (w 0x2d7e3838b5e9def 0x223a5c1c7751705 0x19745894ef99d66 0x3bf60ff82911df7))) (q (q (w 0x4477fc0171065 0x3c0623f84751baa 0x3c0e23f847516dd 0x4400b80151099) (w 0x3c1e05588729e0b 0x20643dd82210385 0x26c430283c90eee 0x323440c4f098b92)) (q (w 0x3c2424f822104ce 0x12dc0628eb71092 0x172424a86971922 0x3c2616f8f06991b) (w 0x1c52785c3c509c1 0xb947834f0d857e 0x231c66788769e1f 0x237c667888e9e23)))))) (q (q (q (q (q (w 0x3c247878f109e27 0x2d12787c2e7092a 0x198419a4b459e1a 0xa743a08b7796ee) (w 0x3bda786c3650eaa 0x17c277bc017002a 0x3c560ec8f118c76 0x3c5e0ec863b0be5)) (q (w 0x1b6478cced91681 0xff41ff857e9e37 0x314662888d08aff 0x3c7600880171051) (w 0x22b278fc08107ed 0x31a45a14f2185be 0x33b61b98cec9687 0x3c8e44189471109))) (q (q (w 0xe945f88dbf0e89 0x12bc37084d30a2a 0x235406f8eb69e4b 0xfea793c49510ea) (w 0x68442a8081091e 0x12d41d28a6b0b62 0x39c791800a9e53 0x3c94355891d1e4e)) (q (w 0x3c8e36c80270ada 0x102c79185d114bd 0x15bc2b9846b0842 0x125425a80271722) (w 0x3c244cd83711e0e 0x3c1c28a8f290b4a 0x1b8424a84d3095e 0x2ee46e44f238b4a)))) (q (q (q (w 0x3ca62ef81d29e4b 0x39ac1608ddf0f62 0x1c5438884290d1e 0x3cae46188ab0652) (w 0x3caa796c3290e29 0x2e4479182e105d6 0x266c24a84b5004e 0x10c2704f239e1e)) (q (w 0x37c33e81410ef6 0xb02797c495033e 0xb847844f318d1e 0x223454a88749e13) (w 0x3cbc210840a952b 0x12d40138b9114d6 0x223a535c99b092a 0x29ac79188c505ea))) (q (q (w 0x3cce78785730ade 0x15bc5358f23111d 0x3cac1758f0f0ae6 0x12d45c880271e66) (w 0x29ae78784951336 0x3bfa791c08107e9 0x387277fc011002a 0xc9c3e34e1d8a22)) (q (w 0x39c4684f2b8642 0xca44344f339102 0x2a5443a868f1e5a 0xdc40fc8daa90d3) (w 0x13844d8810d11aa 0x39c7028447089a 0x2e4453583a710d2 0x3c1c787899b096a))))) (q (q (q (q (w 0x12547848f130db2 0x36ae6c482c090d3 0x1a3c79683290c5a 0xe9454a88751106) (w 0x3c2424a8f0f096a 0x44465e4f3590d2 0x37c702844709c2 0x9c5c88a6b1e6a)) (q (w 0x21a44cd8495096a 0x15fe415857e9e6b 0x20ae1e28dcb1e4e 0x20ac270867d0afd) (w 0x10a4796887511a6 0x2e4453588691e6a 0x266c24a84b5004e 0x15fe7838f091e1e))) (q (q (w 0x32342458c7111a9 0x3c4c7838b910ada 0x100c5358f33092a 0x2a5407386270c5a) (w 0x3c3c4cd857f0a42 0x3c9c71046279e12 0x234c24a83c51b96 0x138433e8e209057)) (q (w 0x2a5407386271056 0x15fc20183ff0a42 0x12d40138b911e0e 0x3c24787899b092a) (w 0x189e79887108aff 0x3cb4194882b8bbe 0x36aa434c2eb1156 0x29ae31687110d1e)))) (q (q (q (w 0x22ac45c8f2d0652 0x3c242bf8869074a 0xbac7878495096a 0x20c59b457f8afe) (w 0x39c72348698a22 0x230c78488dd096e 0x368a2bfc4950afe 0x17242f24c718a22)) (q (w 0x27ee3a489fa991b 0x220a6d1c1ab0b81 0x38864698dab81ce 0x27e2787c56d1dc5) (w 0x3c3c2bf4f35864e 0x23141758f128aff 0x15fe24a8f090afe 0x3002789c0e51e5d))) (q (q (w 0xdcc58e4c018692 0x1e44144b1d846e 0x14442de81491baa 0x9540a781531e5f) (w 0x3ce60868dbc9e6f 0x146429f85431c09 0x6ec70e88aa9e77 0x29b414480b49e7b)) (q (w 0x2240b88179030e 0x3cfe04d80b4830f 0x2fe2702c5191c09 0x3b8c46e4f419e26) (w 0x3c242bf856d0a7e 0x3d1603181409e87 0x26e2702ce050afd 0x14d42b68f478356)))))))))) (q (q (q (q (q (w 0x15fc7a188d11e93 0x7e44a14f439e12 0xa8c3498daf0c06 0xb9447483290586) (w 0x111c22684e1021a 0xadc24a8f331e76 0x14fc45b89011e86 0xa5411b4f3b8afe)) (q (w 0x3d3610b8f4b8516 0x14fc45b82eb1e75 0x3b8c4464f3b8afe 0x3d3a7a8c0e71e9f) (w 0x224c2b68f5117f2 0xda44a04bf99e86 0x14d42b68afb0756 0x240424a84b91296))) (q (q (w 0x15fc5fc88811e66 0xda679d8f43056e 0x5cc0468151046d 0x230a5fcca6d02f2) (w 0x3d3e09b8f439c8e 0x15b479d83691dc6 0x39321b4c57f1e92 0x1c3c3b585df0486)) (q (w 0xb0c163868f0052 0x39c088810f03aa 0x3be677c888c9c9b 0x230a79dc0db1c39) (w 0x2dcc4564f499d66 0xd9c11b4f519186 0x17246e4436786da 0x3d5678488de9ea7)))) (q (q (q (w 0xb944624f5786d2 0x3ad27adc3691eb3 0x246c24a8e051c9a 0xca42bf85430a7e) (w 0x3d5c1b48f5b11ee 0x3ad6175888e9c0b 0x38161b488c51c0a 0x23147abc2e511ed)) (q (w 0x338a7aec3691eb7 0x25627a0c5731e82 0x14d457d83ab1b32 0x3d044a68e0512ea) (w 0xe941b4857f1236 0x237c24a80e70972 0xda44478f5d1e12 0xda61b488c505d6))) (q (q (w 0x9c024862913cd 0x12d45c884dd0b5a 0x12544be899b0182 0x18a617288c68aff) (w 0x12e257dcf071e12 0x1254789867d1c82 0x21d4600888c9723 0x16bc2208ce29803)) (q (w 0x30040cf8d999722 0x2bec4be84dd072e 0x12542bf85350a7e 0x1846a1457f86d2) (w 0x216a600c1430b5e 0x1840408143033a 0xe941e282e507ee 0x273407384b909ba))))) (q (q (w 0x14547838369092a 0x169425786e109a6 0x3a465a4d438afe 0x1374024899b1c0b) (w 0xfc2789c97d092a 0x338c6e789db074a 0x14542d7846b0882 0x169425786e109a6)) (q (w 0x125426e83c51126 0x276c1d28f1e9e83 0x3d040d088551c0a 0x134c28a8f071e26) (w 0xf142d284af0dc2 0x25f424a84dd0092 0x3c7e1b4857f1a86 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,17614197995917986568899581444951810054),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(23,118761216065669),(24,98967322140813),(27,896324638145159302),(34,151043193563002863555249766407),(44,9076770979996205637767),(82,67102983767830900373586054),(85,6198651001501764984857),(97,155035032051733),(117,19949194593124084025966596),(121,125908376821907),(124,73752444949314404689027219),(128,120960574496901),(132,8117526774614708363397),(140,92369245626500),(145,9408979023550479843517),(170,986386184996552851),(191,1004423675800354956),(195,5131994374424177701526197203173509),(224,32040223829836485148057604),(225,161631296610310),(226,1153060607928934576),(227,1040449725516685462),(232,1315079681447600132),(233,1315106069726666756),(234,382843355748802585),(241,1062975419295572101),(248,1842004136921817106),(250,1108012515215138985),(261,1035925232752582793),(269,8275485590897981956027835883208736),(271,4685909891720273322016),(274,130857387729071),(276,1806001728584532012),(279,69826370871355),(281,1139534415213011140),(282,468429893160902701),(283,12483674284),(294,77380587606836832189685934),(298,67103500276664964442407060),(300,1139534415213011092),(308,1216014784571498502),(316,1040455223679320279),(318,8818543570815791923350),(331,106115355779217),(340,1751951388109856789),(343,14429888659),(371,1253440),(377,10268180532),(380,8053587992),(381,69827377872990),(382,1148557009576755388),(396,9076897086833086128283),(397,311992929939422362203222278210),(410,12953559214),(411,139101174472878),(419,1148557008100319413),(429,140200686117036),(433,69825297276990),(435,1564844),(436,38085627907365398196707413),(457,80273342496835),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(470,382838957232390169),(471,1459221259950268420),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(496,1035945575865442438),(512,1567320847227289693),(516,1148522370530853014),(517,15053020595190753755202),(519,112709740839044),(521,140203236368577),(522,113809252466820),(524,1148556458747240655),(525,120406322233476),(526,222108194734179),(529,53332622811168),(539,923346238124015764),(549,4612176961917619044372),(551,5192923324204900933555203066822720),(552,38387453479846891496267846),(553,1121523315238371524),(557,8191295734861366821014),(591,1648386740299874350),(598,981902380739747986),(600,1139531666433941652),(612,990910679573102740),(616,9261364524272049627284),(629,999917878962077846),(632,140202229817479),(642,1121515615502409814),(655,52232909922324),(663,9371954918370892693659),(703,42372225603901412319850633155570212916),(704,936832844864536709),(721,628941247698974383220416757902),(741,810717210481524788),(743,15436906723),(747,37782953708079925550268453),(761,129757741613220),(763,77380587570812985120686244),(764,30225580658762184805892100),(773,131404995559591),(777,140203236311206),(781,15089936610131060293671),(786,1013430876867526816),(787,563000534983155748),(788,98967388422196),(789,1745043),(793,1639370194458083372),(794,1639378441399271468),(803,1121523314164293729),(804,1135037413527748780),(810,1648378493358686254),(811,125909249728676),(821,1144045712428351662),(830,15089828501747556081668),(890,15053110685878018875453),(897,1144052860663316666),(905,4612235513113438953532),(907,15089914069593136472110),(911,9076811516241478312086),(913,1153060608667254972),(915,382838957232504857),(928,1153061708313116862),(929,125355601207437),(949,1751936540138848260),(950,1139516267297505344),(951,1769950938648330244),(952,1787965337157812228),(953,1121526064957112516),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,7748447747163028619411),(959,2435051291319650533380),(961,3252489),(962,3318025),(963,3350793),(964,37480611406061045989883948),(965,563017030409134125),(966,3350797),(967,3318031),(968,3350799),(970,3252501),(971,25389877416323669033009156),(972,3350805),(974,3252503),(976,1139534415548121241),(977,17614299425298978765985462968905818118),(978,3219739),(980,3318043),(983,3219749),(984,3252517),(986,3350821),(988,3252519),(990,3350823),(991,1769972931565568044),(992,1787960941393371154),(993,1783483730447679532),(994,1801471740275482642),(995,1819512527466643500),(996,1842030525603495980),(998,140203706294494),(999,1769946542883889170),(1000,1819486138784964626),(1001,14352044320389790793794),(1002,14499618272979467206722),(1003,14794766178158820032578),(1007,3350845),(1008,137451705696443),(1012,1842007436194955310),(1013,16980222145),(1015,68726724976693),(1016,3318085),(1019,3252551),(1020,3318087),(1022,14942340130748496445506),(1023,2150158273189152981948456065581074),(1024,14610298737421724516418),(1025,222855202075917003446466691076),(1026,218259904036963),(1027,216060880781411),(1031,3285329),(1032,3318097),(1033,9445881522748330311830),(1034,14563614787),(1035,3318109),(1036,19949416080169151068422148),(1037,307041169819187842248950251586),(1038,3318111),(1040,9445881518899099869374),(1042,1010197460063806521014512951362),(1043,80273342496875),(1044,92368775725188),(1045,37782953708079374922121269),(1046,1026900988382969956),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1058,1143994578694602878),(1061,963850593599782998),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1065,810728206269186100),(1070,54429382639636),(1076,123708347064473),(1080,548888),(1084,1121517267924459668),(1085,9408979012007151444116),(1092,108307734503444),(1096,1121518367436087446),(1097,5704802357),(1098,140204712976574),(1099,114905475432480),(1100,1139534415078260870),(1101,125908847091925),(1102,1148541614803321039),(1103,122609573044256),(1104,127008962699433),(1105,118760410251335),(1106,544992186539229222),(1107,544996034964398118),(1108,544992186538844167),(1112,2150098844208105591415719610859524),(1119,95042366040467542734908474590808709660651551459581975),(1125,1117012568181407864),(1132,4612122903329531928601),(1137,108312164229252),(1144,8302034753247149424800),(1149,127008761233574),(1151,127008761233577),(1153,77380587633871627382128813),(1155,17282012711237326575327518455906025508),(1157,9445746397716005191887),(1159,307041169819187842248950194242),(1160,1121527164602957921),(1162,1116972980930379896),(1164,140203236155558),(1166,140203236540585),(1172,123709958054101),(1180,14905541226988472623148),(1187,4464575992130507022343),(1193,563017029469773901),(1198,1031445275444158597),(1203,224853215207430),(1205,1148548762702717104),(1207,554003234286264358),(1211,463924093772251215),(1212,1139548160517644476),(1213,69827377741886),(1214,51682885672982),(1215,68726255427661),(1216,968388282382753937),(1217,9408812373322977894598),(1218,563003286044123168),(1219,140203236565161),(1220,1012661249297580984451612180484),(1221,130857387319462),(1222,1153061708313116883),(1223,1013432525396541492),(1224,51682885394454),(1225,7674638263316085088398),(1226,1747442840008957956),(1227,1148557009912430812),(1228,9445881522748330311893),(1229,50583374045204),(1230,9408839395470833500310),(1231,1148536666665402521),(1232,846776246486589580),(1233,84122774044758),(1234,123709488226454),(1235,118211795656837),(1236,1067452076055625780),(1237,1067469668241670228),(1238,9445872512251077689564),(1239,12953575596),(1240,495453140528439366),(1241,977380083239649332),(1242,977386680309416000),(1243,119305065365528),(1244,1148541614937571488),(1245,9298023808193998979227),(1246,572010484829167686),(1247,139104932790487),(1248,1153058410315129045),(1249,1148541614803321025),(1250,7932847631706153353351),(1251,54432134520902),(1252,1139544861513105604),(1253,10201071640),(1254,524312),(1255,1017919075747807296),(1256,1108012517094514854),(1257,1040450275608510614),(1258,1108009217821393049),(1259,118210855846020),(1260,9003024536647971258573),(1261,47834460618772),(1262,69827377872958),(1263,9445881522748867313852),(1264,122060287959175),(1265,9408979022453115945148),(1266,8412724170455587283040),(1267,2435078316766309433348),(1268,855768601864618126),(1269,990910679573176468),(1270,69826371084375),(1271,1153045214430232729),(1272,1153060608197492924),(1273,139104663568468),(1274,98966314680372),(1275,139104663273524),(1276,262470492037476332793191841836),(1277,1148557008570138820),(1278,140203773083820),(1279,9445872513898734330044),(1280,9445872513900343959613),(1281,1013431426019229760),(1282,140754468692149),(1283,9445881522749001416894),(1284,972861642219094152),(1285,84122639433780),(1286,1139529467276443796),(1287,118761551667348),(1288,12080848948),(1289,1253428),(1290,8412688191692588777604),(1291,1253483),(1292,1153060607593390268),(1293,140754468577468),(1294,1108004270019068039),(1295,945853788350218387),(1296,115458788458643),(1297,14295416979),(1298,130857387475110),(1299,130857387475113),(1300,92369245610068),(1301,1013428677844189334),(1302,69825498669118),(1303,9335052421375286984858),(1304,69827377725500),(1305,46733808001044),(1306,1148541614534819993),(1307,1144045712428294318),(1308,1153052360450875589),(1309,77379554463061318557016224),(1310,1126021967399051411),(1311,1153060606787821737),(1312,123709555261636),(1313,572008835561537558),(1314,314473646127153998484904353836),(1315,65289225819766613115871252),(1316,1031448573777313925),(1317,1139536614974136484),(1318,74357940935341590908985522),(1319,45633759518740),(1320,274854729019115366590001463342),(1321,21103746043025664075431042373938323519),(1322,9445881522749001547998),(1323,1182079707477549035912689670677829907248103428),(1324,1393962650317358500624415881583126218140696582),(1325,139100905971886),(1326,140204511707358),(1327,262473514794756239832709087236),(1328,563007134804353069),(1329,572010484829143110),(1330,436899746759057425),(1331,16980336855),(1332,9335151505515361181892),(1333,69218234859624297375694901),(1334,16980091054),(1335,67792777977970753722514664202713972768),(1336,9224471042172615540923),(1337,73753182891143736221933650),(1338,69827377856604),(1339,436900847075991577),(1340,9445804942310728138925),(1341,140204444541154),(1342,140753461969069),(1343,1153058410315284693),(1344,140754200477909),(1345,9445868003702574022860),(1346,140204578291884),(1347,562985691106377760),(1348,9445854497302811836500),(1349,454899300049461268),(1350,414377898519330836),(1351,21103644618596432220003676026472669209),(1352,9445868003702573760684),(1353,999903583431557270),(1354,76168968148202393189228568),(1355,238708374114467845),(1356,83015275585556),(1357,563017029805252677),(1358,81919790981188),(1359,1040433780048076967),(1360,131404458352762),(1361,67623992074260),(1362,4612100396326712680473),(1363,58035080926042198874169369),(1364,563009333223923732),(1365,563007134804615245),(1366,12685058222),(1367,4612122914324849532953),(1368,1126021967399051474),(1369,140202498285778),(1370,936845489248239752),(1371,382835108740366361),(1372,8117414157133011886213),(1373,1126004373065261234),(1374,1013422079700615318),(1375,69825297104947),(1376,121509256011858),(1377,999903581619536019),(1378,414379000178581529),(1379,4612122915425703338009),(1380,74356280566222827522080855),(1381,127006479278144),(1382,1031448024491663570),(1383,9445881522749001547966),(1384,314470321470415540720478142508),(1385,1126004373065261210),(1386,990895282853150867),(1387,563000534983155732),(1388,563003284902903825),(1389,1144031964371361887),(1390,9224480056518695886995),(1391,17114833127),(1392,1148553160883421371),(1393,113260906021007),(1394,990912327162527892),(1395,999887088206897294),(1396,1010191112170186332089059213378),(1397,83018967040070),(1398,136903761657952),(1399,1819488887564034066),(1400,468430992672546863),(1401,972891881875906693),(1402,9002984003701568995476),(1403,7674633757517434462344),(1404,74357239914028594649227462),(1405,45943645725843942057443380),(1406,118761685827731),(1407,1148555359034204353),(1408,9445881521099733999806),(1409,495453140528439334),(1410,68916889132195395157622932),(1411,9445872495206566863053),(1412,9445746396616225038496),(1413,9445872500154570481824),(1414,9445746394417134698656),(1415,9445746394417134690464),(1416,9445746394416664912032),(1417,1071953480082833553),(1418,9335178538109449806012),(1419,1108012517093662791),(1420,1153060609606852796),(1421,1108012517093875847),(1422,77077212192565436357984391),(1423,140753462108336),(1424,9408852906269715513494),(1425,8191210148874247389329),(1426,936845490254913671),(1427,140753327890608),(1428,1040450275138142343),(1429,9408852906269715611798),(1430,8301827554674377588872),(1431,1153060608197230779),(1432,9335151509363249086587),(1433,1071978770998018193),(1434,140203236270257),(1435,123709555261576),(1436,9224493560170953719986),(1437,134155788370125),(1438,1108016365720871110),(1439,1040455223477338247),(1440,9445881518899099844780),(1441,9445881521099733975212),(1442,37782916828106975730901013),(1443,262468981064678267941168398340),(1444,382843355748802580),(1445,9334975842585475760268),(1446,9261373529272213880982),(1447,1148555356550946997),(1448,7933045805483725848723),(1449,968371786755506323),(1450,3173137230899041058820),(1451,88520819679252),(1452,53332421550148),(1453,572010485097603104),(1454,9445881522747390746814),(1455,37782953708079925550424114),(1456,37480611392548597437677612),(1457,139101174464657),(1458,120960709206197),(1459,9408979025203169960124),(1460,1139529467276443853),(1461,1117015317564457080),(1462,981897982156210240),(1463,1144034165945630846),(1464,936845490254913669),(1465,140204712902849),(1466,121501739794452),(1467,140203773141168),(1468,8043699247229109936261),(1469,6494033124651959386247),(1470,9371914346387263750270),(1471,563003285440167968),(1472,16912310332),(1473,32038895677780574549164076),(1474,8389484636),(1475,972895730905170070),(1476,68725651243067),(1477,9150521906049252991096),(1478,1117010915222388856),(1479,69827176046639),(1480,8295745714558427387551783061757975),(1481,69825296998447),(1482,81915763957768),(1483,1098981675319459988),(1484,37480722203628425615786028),(1485,110621398422651286210592814),(1486,32039854998555396720312336),(1487,127008492937429),(1488,37480722140567033904218156),(1489,25390246427772384673071110),(1490,1108007568553975958),(1491,1148557009711120606),(1492,140754603188446),(1493,1148557008100319422),(1494,32038858743756181790359570),(1495,1139542110049312935),(1496,1135025313731870844),(1497,563000535318634528),(1498,68725181653069),(1499,68725651284027),(1500,468430992672219143),(1501,468430992873758767),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,17614238568164834107961725334996574212),(1505,3837386691975785865248),(1506,9445701345220748083264),(1507,1459212464192790532),(1508,1153061707843240112),(1509,486445941273698372),(1510,184724061036560),(1511,168797668150216573936684183442075429158916),(1512,1153060608130326709),(1513,8523702366),(1514,69825297129531),(1515,141304223744064),(1516,141295700901952),(1517,3837377684775725842509),(1518,1108016365720871127),(1519,140203236540631),(1520,972895731307823239),(1521,108864805675144),(1522,572024229395554336),(1523,414377896640176147),(1524,572025876515348512),(1525,108312969494662),(1526,1026940575633997924),(1527,1153061709319823585),(1528,1148555359436914878),(1529,127008023158934),(1530,140203236450473),(1531,9003002017000365523125),(1532,9335043388883304874129),(1533,1108003718585270438),(1534,572024229395554366),(1535,69826370846779),(1536,534849946030915780637762986004),(1537,1107989973884387367),(1538,981902929958592644),(1539,136348636741648),(1540,6612379995671306050116424070217734),(1541,269902968788186869195566759980),(1542,1837529677708247086),(1543,1026917481862799460),(1544,77077323039681759478480920),(1545,1148553160413692070),(1546,1153061709319807196),(1547,135255434215599),(1548,140204712566957),(1549,981902380337037398),(1550,1801509124409081902),(1551,140203236507863),(1552,9408947493957323702462),(1553,118761685926023),(1554,68726725025851),(1555,21103644601263457654040081686669410348),(1556,50583642480708),(1557,9335151509363248971948),(1558,1148553159809441964),(1559,1819515279198765102),(1560,1153027620231151761),(1561,633901773749102415626188144828),(1562,1040450275608494216),(1563,136354073288824),(1564,113809185407112),(1565,140204712960181),(1566,38388006931716396070641746),(1567,53332488609824),(1568,274854729019115365490154291206),(1569,981897982156251301),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,135255434059942),(1573,1139534412930908308),(1574,9076820523440733208726),(1575,125908511531215),(1576,9335052406529261830196),(1577,563003286044188704),(1578,118207567528083),(1579,12953534641),(1580,74357461301979076122427542),(1581,972891882479747205),(1582,1108004270019068111),(1583,8412688191693260423366),(1584,103912238317660),(1585,9335174023513095176360),(1586,1153061709319676109),(1587,936844940499099788),(1588,1153061709118619823),(1589,140204444647640),(1590,114905475416096),(1591,31435871794158843363450912),(1592,123708212846745),(1593,1468220762757849127),(1594,4021840609817492029444),(1595,269901155104287026273338302525),(1596,792726454291169289),(1597,468430992672694351),(1598,62871226962398830050476096),(1599,7084310912915574169664),(1600,98414478770258),(1601,1765480330611507246),(1602,1148547662855405744),(1603,292766964148076561),(1604,130300517253180),(1605,8412683654553561759844),(1606,468430992873914404),(1607,1148553160413692102),(1608,454914145603756037),(1609,563017030878896181),(1610,314474552821505182713977937966),(1611,1886474563802689492889026456379398),(1612,1153045214162182304),(1613,1035950524204638342),(1614,9187451443338951557268),(1615,756688859836784772),(1616,1153061709319880876),(1617,9335178535360133865692),(1618,122601385640006),(1619,1153060609606852828),(1620,92369379704964),(1621,1153047412648550576),(1622,1108012517094375559),(1623,7181320242),(1624,7932856640555279499396),(1625,9076798002144061571225),(1626,108099036849946628),(1627,6198795139783477764228),(1628,950343643813716100),(1629,6198795139783477764230),(1630,30225949706249592599789572),(1631,9003002020299101733012),(1632,92369245610118),(1633,15053034108739421585474),(1634,1121526065091354820),(1635,11275526276),(1636,76472970819351034742751408),(1637,99517077823622),(1638,140204712829121),(1639,414377900465627161),(1640,20605244974835051226356791550004461634),(1641,262473514684107295087332081684),(1642,8486529173794392449040),(1643,563003285842878496),(1644,1153045214564909216),(1645,1153045214564901024),(1646,30225949706249592599814150),(1647,1116972981131706488),(1648,12952707139),(1649,123314344747336099095494722),(1650,123315119627687931564097602),(1651,9003002018649834406021),(1652,9187469459386929922181),(1653,436884899660742676),(1654,140754602934447),(1655,1153045214564942039),(1656,990910679572709509),(1657,120960776315013),(1658,8302034753247350358161),(1659,626471413061253009550160543838),(1660,9335065933273747423377),(1661,1182075624255299484123335678538351554777497620),(1662,1108016365720846543),(1663,140203236540623),(1664,1153061709118496990),(1665,140202162692249),(1666,130857387704535),(1667,1153061707440578750),(1668,1031443076219551892),(1669,8449559153044570308740),(1670,9445872510600803426485),(1671,140754602811582),(1672,454892702778163205),(1673,140753326710833),(1674,123709958095064),(1675,1148541614467727510),(1676,127008962683044),(1677,129757741752484),(1678,9335065929974743187604),(1679,9003024538846994514053),(1680,140204713099439),(1681,9076770979996205965462),(1682,9408979023553500029150),(1683,1153058410180960472),(1684,9335174021313602404500),(1685,9002984002601856114836),(1686,1153045214430666912),(1687,9445746397716005126337),(1688,1121518367436087431),(1689,8191327264457945718919),(1690,1139544861513105572),(1691,1153058410315161816),(1692,1153045214564942040),(1693,9003074083391570157749),(1694,9445746396616225063007),(1695,9445746396616225063119),(1696,1153058410180837587),(1697,42372225603901412319850633155570212928),(1698,1153052360450580625),(1699,139102651064525),(1700,118761148940424),(1701,1035953266741813315),(1702,7969714099905612644487),(1703,15101255815),(1704,8302034753247350726816),(1705,1153051260939149481),(1706,604181238061297200769406279688),(1707,77380661308244735987212496),(1708,9003002018649833898131),(1709,9445804952206936891567),(1710,69825498636355),(1711,1099005318040944804),(1712,8302025743848535875744),(1713,1153061706366836926),(1714,972891882010255513),(1715,75566940623003356736667826),(1716,130857387614374),(1717,8302034753247350751385),(1718,1153045214430691536),(1719,1013431976714764496),(1720,1013431976446263501),(1721,9224385468831423414426),(1722,562985691106394148),(1723,923334691372802184),(1724,2990417),(1725,140754602811568),(1726,140751381332143),(1727,140753327743152),(1728,140204712845487),(1729,9335151498367663227076),(1730,122602056712224),(1731,1153060606586691772),(1732,129757741613093),(1733,1153051260871901359),(1734,1108005919353659542),(1735,1107983376008601623),(1736,118761014722696),(1737,9076798003793396162710),(1738,47833453633555),(1739,123709555245192),(1740,1182071540700803780618377098825117219395149847),(1741,968378385436033174),(1742,140204712960220),(1743,1648386740299874343),(1744,972891881876037785),(1745,1153045214564942032),(1746,9335065929974877429893),(1747,9335178535360133562461),(1748,626473226745202411854532853780),(1749,8412399899736201928725),(1750,548928),(1751,140199679279254),(1752,1010197459362776192571587182654),(1753,8744783630414852522182),(1754,981901280825409620),(1755,140199880695953),(1756,1153045214564941984),(1757,9445872506202891190441),(1758,47834460635158),(1759,8818579613909079687364),(1760,1148548762367180998),(1761,9408965511654300860594),(1762,73753182891143742128226472),(1763,1153045214564942037),(1764,10847153946333888954374),(1765,127008962560169),(1766,139104060408001),(1767,15089819494550180372486),(1768,563003285440069692),(1769,981897982155882520),(1770,123709689569415),(1771,2576128491667288936085707345477676),(1772,77380587633871626241040558),(1773,563017029805056045),(1774,2535563673064706809012201162506256),(1775,563000534513369133),(1776,1468229559052197894),(1777,423386199231766547),(1778,436900846270357521),(1779,631424986976139899957829845014),(1780,9445746396616225063105),(1781,1139536614974202029),(1782,125908511531156),(1783,15101239489),(1784,123315119551120691188826178),(1785,631423777755100336306609701014),(1786,572025879535558743),(1787,563003285574426644),(1788,110016861820443817507520556),(1789,9076811516241478566038),(1790,1013431976379072662),(1791,3468379737510098706453),(1792,1031445275242807444),(1793,4612122914324513988628),(1794,3136185196506557620230),(1795,76771438557433324471173196),(1796,73752592523266994566897812),(1797,1153058410315284705),(1798,563003285440184340),(1799,140754468741273),(1800,118760544469061),(1801,1144045712428376238),(1802,9408839397120100843670),(1803,9445877009802451091630),(1804,896286151345365074),(1805,262472305979671137239970709570),(1806,8301796029477522948244),(1807,9445746396616225054880),(1808,8412526029114077519893),(1809,28413151353713248478363669),(1810,2515281262251981731508037960171586),(1811,4685909894469454929945),(1812,21104009714348698306058638328865505342),(1813,563017029335531597),(1814,110016824845891428028088388),(1815,110016824845891427021455428),(1816,981897982155816976),(1817,436884902143983641),(1818,123708347285657),(1819,563017029805154349),(1820,292766964148019217),(1821,382838957635182617),(1822,117270416639039205540323372),(1823,1022438075987951764),(1824,310765968152494085),(1825,959359089606967428),(1826,572025878327337013),(1827,138549807513624),(1828,12876304794493026664514),(1829,262463237744553761983627837444),(1830,309511307094165450004266950679),(1831,17614096561584327188230061121174118446),(1832,130857387729065),(1833,76775497444674020832575662),(1834,130855843766437),(1835,3910970977696532979718),(1836,572017631654699070),(1837,572010485164728352),(1838,436899197473169440),(1839,1008926177124515936),(1840,140754468847821),(1841,262470492037476332790507159556),(1842,1139532215585275928),(1843,122060287959187),(1844,1153060608197533872),(1845,119687567288493311217205314),(1846,1648378493358686257),(1847,9408965512754617893036),(1848,990909029164458132),(1849,32038674276312695781498884),(1850,68726725238869),(1851,262474119257666047147430658054),(1852,382835107062530056),(1853,1153061709118619873),(1854,9445881521099197178046),(1855,30830486412040401280090116),(1856,140754603163873),(1857,549493036447842323),(1858,121502545084448),(1859,65289336752464527927345286),(1860,9445746397715535364256),(1861,999917878962077849),(1862,7674566190327676338309),(1863,75264118741675602070536359),(1864,7305658333200229924999),(1865,69827377856572),(1866,121501739794500),(1867,68725584339012),(1868,572025878663045180),(1869,17282053276055626889155732055487725572),(1870,21104030009139818081447655068085469228),(1871,90713736257556),(1872,572010485164728400),(1873,454892702778204165),(1874,135254830145749),(1875,68723436593188),(1876,572024229798355023),(1877,97925795604661681705484313),(1878,1643872141999194156),(1879,68726724984891),(1880,140203236565158),(1881,17114833121),(1882,139649319157784),(1883,1012666085185398941849200246788),(1884,2576098779594782961553203148513298),(1885,69825297096763),(1886,14905261974123822055442),(1887,247613700556306142509884555268),(1888,441403896880578610),(1889,569517103277352646072343863432),(1890,572025878461669447),(1891,572025877991931983),(1892,436900846203625504),(1893,15053101663283588055116),(1894,140203236565190),(1895,74961296977442542328152200),(1896,1567320846489067599),(1897,185594998984065189865095425354166655745147049743646724),(1898,98531217857769513719308294),(1899,68725584339004),(1900,17114325164),(1901,119688268305299409180672066),(1902,139103590449316),(1903,68726725247027),(1904,77380661285711338512613440),(1905,17114833118),(1906,77380587539282838314983444),(1907,141304223498304),(1908,1153061709118423233),(1909,77379443800584883375177752),(1910,1157564204535513140),(1911,122106193749526506361020460),(1912,1319609671501783044),(1913,1130537662728151236),(1914,1099008066954502340),(1915,981897982156111924),(1916,1013393487498805272),(1917,1040428282691240081),(1918,15503581329),(1919,1135026966690889852),(1920,1135030815786934396),(1921,1144038015041675390),(1922,1035947774888738918),(1923,6198790622437203173461),(1924,815218059987574869),(1925,109407246106646),(1926,140202632290473),(1927,17114832991),(1928,1099004218327802020),(1929,3468402264857574285336),(1930,1099004218327802025),(1931,125907236135081),(1932,1153061708849987756),(1933,140754602934444),(1934,981897982156013702),(1935,42372225603901412319850633155570212888),(1936,12886384704),(1937,936857587298934929),(1938,10847153946333888954391),(1939,67961446684417020420403209778113978372),(1940,10773389469341865779204),(1941,14905446628856040955950),(1942,563009333223759925),(1943,37389040621142279537816676935302021266),(1944,67623992074276),(1945,8264952076524132671509),(1946,17614096554156082120668584884350394414),(1947,557140121178733820764602155156),(1948,83018967064646),(1949,8301796029477522948117),(1950,8301845565224931983412),(1951,6494042131851214160008),(1953,16912449560),(1954,144128933447737351),(1955,140202833854684),(1956,140202833412220),(1957,12483698857),(1958,837762450564874376),(1959,16912687228),(1960,1148539962045464640),(1961,10847153946334090280966),(1962,76771438670028262756491316),(1963,139649319157824),(1964,17047232638),(1965,17046683712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536143,get4 s2536143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c7c0cf8d99199d 0x350c4be889309ba 0x15fe1b484950afe 0x350e24a8e23096d) (w 0x15545b64d99826e 0x1d2431f88129c47 0x176437a86969e3f 0x16845b646f58ef6)) (q (w 0x344437a4f418b32 0x1bd625c82c50586 0x3d3a6a1cf131a85 0x4dc1b48d430a7e) (w 0xac46014f138afe 0x198445d82371606 0x3b6465088950c96 0x1d2460a8f1f1172))) (q (q (w 0x14d44be810d0db2 0x15fc1b481371a86 0x1247024c039e26 0xbac2bf4c1589ba) (w 0x4344be457f9806 0x9560a782549807 0xe02179c2f315f5 0x1bb429143819776)) (q (w 0x350e2468f2295f7 0x234c34b85c911a9 0x1d0478b86e90cb2 0x20643a98b411602) (w 0x12d45db80e5074a 0x13740248397096e 0x25f42c9810f092a 0x2d0429a8f469683)))) (q (q (q (w 0x1b642e5859306e2 0xda4784887511a2 0x172e78382f30afe 0x3cda5a0c2f5116d) (w 0x69417a80fd0b26 0x14d44be810d1682 0x384425c42f59b32 0x3cf406d8145028e)) (q (w 0x13741e282f511a2 0x51624a897d021a 0xbd62cc85a11cbd 0x172a5a0c0491969) (w 0x5161b4857f028a 0x23a22e5c1b11e75 0x384645b8d9985ca 0x3afa726c3291c99))) (q (q (w 0xb1437a8f138052 0x50c0cd88628deb 0xe941fb80610102 0x372c4a04f3b8972) (w 0x3cec7084f3d9286 0x220479984dd078a 0x125426984af0a2a 0x51415b83690dc2)) (q (w 0x381279dc57f116e 0x177c75f4f47826e 0x1a3c15380290e1e 0x125416182c70972) (w 0x3d1e1948f471e9f 0x1bd625c86f5096d 0x15fc79d82eb116d 0xc9c0e682c08aff))))) (q (q (q (q (w 0x3d7607389cc9e77 0x14d40d585931371 0x15fc7ae8495096e 0x38147a749b9828a) (w 0x12444983291c9a 0x3d760738e049e9f 0x25f424a84dd0092 0x15fa7afc14506d2)) (q (w 0x25f426e8f4f1df2 0x5144dc849506d2 0x36bc10683f49df3 0x224c37a82a31e02) (w 0x6440a984b9074a 0xf140d5859306e2 0x4347838eb3092a 0x125426e8f4f0092))) (q (q (w 0x3d7c77c897d021e 0xda40a2857f1372 0x4dc4388f469df3 0xa543404f018092) (w 0x5478e4f478cb2 0x13747808f489e3b 0x26e41b4897d092a 0xbac0a2857f1df2)) (q (w 0xc9c2fc41459df2 0x5147ad457f8052 0x16b45c88ce28bf3 0x5147aa49b9833e) (w 0x14540cf8c009723 0x1b8426984af129a 0x12e41d284dd078a 0x3be624a888f01ce)))) (q (q (q (w 0xdf415c86351779 0x2a2c3e38bbb15e2 0x19f475f87771082 0x1a4c66784b9084e) (w 0x393407386f5054a 0x246c4be8111021e 0x17e40a2888f1722 0x21ba31ac369092a)) (q (w 0x840a1819b1e46 0x145c7818635074a 0x169421383c51036 0xf1c07388c50972) (w 0x246c7268ef909ba 0x25f45c88495199e 0xda40a2888f0bf2 0x25641d58ed28c6b))) (q (q (w 0x169431a89631b96 0x12e421383a51df2 0x2e440738ccf1c9a 0x223c4be84dd078a) (w 0xda43708495095e 0x17e40a2891b118a 0x17e635988fe86d3 0x5141b482eb1189)) (q (w 0x19f4220840a828b 0x3942d78b5b0846 0xda61cb85750272 0x18d60e4862d0bc5) (w 0x209237ac8ff1099 0x7cc11b4b918cfa 0x1a5c2ff841c9c9b 0x3aec757830b16be)))))) (q (q (q (q (q (w 0x95220ec6eb0e66 0x26a43404255822e 0x35362888d4c96bf 0x20a40d8856104a9) (w 0x14446a6814900f2 0x4a409788509a9b 0x12cc1d589889df3 0x3943bd4f03892a)) (q (w 0x3c0c67d4f2381be 0xe5c41285791336 0x1bac4a9849509c2 0x3143e84cfb828a) (w 0x2edc53a85d50d2e 0x1bac01384b314be 0xe8c37a4f498ffa 0x3d3e1ca890e8deb))) (q (q (w 0x33ee24a8cfb0971 0x1bac4a984951e91 0x1e7476d8a589e93 0x1bac4bd811306a6) (w 0x1374024839717aa 0x1e760a2897d092a 0xd4c39681c31605 0x102c072867c9eab)) (q (w 0x1bac4a9879d0a76 0x30425a84dd072e 0x5144be84950972 0x125426e82fb0892) (w 0x17245ed479d828a 0x3042598a5897b7 0x1a5c0648eb894b3 0x266c29d8e770bfe)))) (q (q (q (w 0x254c1a9844914b2 0x2f54375897b05f6 0x125426e8049072e 0x29660a282f312fa) (w 0x151a75ccf550a45 0x20643fd881f1812 0x1241cb8bd50ef6 0x50a7aac49509ba)) (q (w 0x2bbc4ee4f5f833e 0x28942e3864b0d2e 0x13840fc83c511fe 0x20945c887fd1e4e) (w 0x232424a86eb12a6 0x39406f857b0af2 0x3bb46dc4f2790ea 0x3c9c46e8f6191a2))) (q (q (w 0x12d429a8a130356 0x15b445584950972 0x3c240a2857511a2 0x2f40478abc9e4f) (w 0xfd478b829f06ce 0x66c42c8081091a 0x840d588d30286 0x266c4c4810d1e06)) (q (w 0x12544128f4919f6 0xe942ba88d11192 0x15ec7938a1310ea 0x51417988ab0af2) (w 0x350c42c4cfb9e12 0x6ac7b04d438336 0x15d4468856d0ac2 0x3c2467d88dd028a))))) (q (q (q (q (w 0x107c4c78f6099f7 0x39fc6048a571e07 0x1fec40f81ab1da2 0x39479188d11032) (w 0x2374509887506d2 0x12d43ce80c10a6a 0x2f5478488c90972 0x25f424a84dd0092)) (q (w 0x1e760a282f319f6 0x3d540108d430285 0x13741d283c511a2 0x12cc08788ab092a) (w 0x67c7644c09884e 0x26e624a84dd1372 0x1edc73f8eb90815 0x17e416d4d438ede))) (q (q (w 0xf1c46a86dd03f2 0xe9c6d8834f1a86 0x52c79183c5021a 0x12401387710f4e) (w 0x23244dc8c09096e 0x1e7445584dd14b2 0x284c43a810f092a 0x33ec5ea897d1e12)) (q (w 0xeba2fcc14505e6 0x6ac3f985f91e06 0x12dc0138f230ac2 0x21d44dc88d11812) (w 0x1e7452c88dd1426 0x33ec4be84dd0092 0x23240a282f3092a 0x6ac77542f39e12)))) (q (q (q (w 0x17e615b80e71e66 0x18cc34982430581 0x85a3cec9471772 0x3b3c5128beb0cea) (w 0xf141e4807b110a 0xb5c09484e1109e 0x19d601e84d3021a 0x18c43d3c93913b9)) (q (w 0x372c5128e210c96 0xf141e4888503f2 0x1cd4736837c928f 0xb6c64a8c8094b3) (w 0x7e452c834f06a6 0xca437588850dba 0x19d44a384e10f3a 0x12bc194870f0bf2))) (q (q (w 0x15d42b686e1092a 0x20fc3ea88430dd6 0x224c2bc857b0ffa 0x51417982b701ce) (w 0x12e4073800b139a 0x15e417984950a86 0x2e29a82eb028a 0x22342fcc75d0bf1)) (q (w 0xbcc24a84b901ce 0x14d40a285750ada 0x12e2005c2eb0016 0x12d233ac2b71e66) (w 0x125417586750016 0x2e0a2857505e6 0x19d63ae847b0b81 0x12d406d85351e6d))))))) (q (q (q (q (q (q (w 0x22dc08f81b10972 0x15b424a800b1e0e 0x8da005c1450aea 0x23d23cec3671526) (w 0xdf24a3c7670eba 0xd9c0c84c09971e 0x325678b814f1903 0xe542bd8579121d)) (q (w 0x3ca267dc1450aea 0x1c3c16382430052 0x3c5c1b34d438652 0x23b436e81f905b6) (w 0x3aac15186931b92 0x136c5c881110052 0x2a3c66988eb021a 0x15d41798d43139a))) (q (q (w 0x20943de87b5074a 0x1bac4a987d30fda 0xe540a285790af6 0x21da3f6c2e50016) (w 0x1fb407384b3152a 0x51438286eb05ca 0xbac00582f3056e 0x1fb467d800a8fdb)) (q (w 0x9f61b6827c951f 0x22344cd85610bf1 0x1fb45478ccf1102 0x15d42b682f3092a) (w 0xb9a2fcc2eb028a 0x297a3f6c4b31a86 0xaec07486970baa 0x1fb45188a75096e)))) (q (q (q (w 0x1bac4a988250f6a 0x15ec2bc82f3092a 0x514783800b072a 0x36c6a642bb8bf2) (w 0xaec4618cfb096e 0x3c1c45b81b1023e 0x15b42ba800b0bf2 0x3b6a005c145092a)) (q (w 0x12d407080e90ee2 0x350c1aa42bb8972 0x1ff43d887e3083a 0x12cc29d8edb0faa) (w 0xaec13586eb12a6 0x137402482fb0892 0x392a15dc4951126 0x376c75d80e101d2))) (q (q (w 0x9ac15d8a31096e 0x25f426e82fb0092 0x1254375897b1126 0xaee00582f3028a) (w 0x384074804913cd 0x25f425c84dd01ce 0x2c17984951126 0x18dc3608ef2883b)) (q (w 0xde416345d5994e 0x337475f81430052 0xe5424a88bf021e 0x17e602484270966) (w 0x286c2c385911ba5 0x1d740d5831f1dd6 0x38a42fc888d192e 0x169421383950a6a))))) (q (q (q (q (w 0x137417981450092 0x1ed6005897d092a 0x29b40e282711cc1 0x16442278b6d0fdb) (w 0x251c0d58db90b0e 0x113e29a82e511ea 0x20963df87e306a9 0x107415d87b5089d)) (q (w 0x2b4439c444f85d6 0xc9c64b47b59272 0x109c1ca87fd0f6a 0x38a23dac049078e) (w 0x109c1ca88810bf2 0x1ce41bc8c968bf3 0x39dc22084490b5e 0x14dc4dc87b58f6a))) (q (q (w 0x109c1ca8bd50bf2 0x25f424a84dd0092 0x674040885a8bf3 0x12bc43b8c011d9e) (w 0xf141d286e109a6 0x12cc172849509ba 0x12bc37084d30a2a 0xbcc20e85f91b32)) (q (w 0x2c15d844f05d6 0x228c26e42bb828a 0xe545ea87b4889f 0x17e60248537084e) (w 0x333c0058c1512f9 0xbcc15d8495096e 0x230c0dd87a08577 0x137478382f31e02)))) (q (q (q (w 0x14d4005897d092a 0xaec78382e70576 0x1ed670284b68f43 0x12405582f30f42) (w 0xaec4be849509ba 0x9040e947a18016 0x17e417348a38586 0x3c1c0558145083a)) (q (w 0x22dc005897d09ba 0xaec17984950f42 0x12405582f30f6a 0xaec4be849509ba) (w 0x315c1c8400b8016 0x7e4302895a8157 0x516310861f03de 0xaee0058f0911ad))) (q (q (w 0x844c4881f0801 0x256a173c90d027e 0x136c16d86030dba 0x1cd41a782e7021a) (w 0x187c4a28eb312da 0x12e466781450546 0x25a450b888701ce 0x1a5c17288ef1926)) (q (w 0xaec45e8621092a 0xb9e005861d0c46 0x4f4179c10d1b5d 0xb9c2ba85a912da) (w 0x22f466781450546 0x1a5c50b888701ce 0xaec31084950c46 0x36bc4b642bb8016)))))) (q (q (q (q (q (w 0xaec4be8733021a 0x125434b82a3028a 0x22f4310861f0c46 0x4a448a400b8016) (w 0x47c43a42bb825e 0x25f41b484dc85cf 0x67c6294369892a 0x9ac1238b828803)) (q (w 0x17e60ec8a4a883b 0x2c17682df11b5 0x1ed632e860e8f43 0x2d3a45fc54f1195) (w 0x24524a3c237150a 0x6440ca814f013e 0x26e62c888ca9313 0x19d240dc3a71035))) (q (q (w 0x16644654a4b8b22 0x2a560358b7a951f 0x8da5a7c75d194d 0x2ab44a34b7b8c8a) (w 0x45e08b882c928f 0x64a149c2931529 0xeac25c4a95829e 0x15d429e8a5794ae)) (q (w 0x2e0e0cf84951cba 0x2e462a7855f002d 0x1d1260ac65f1195 0x15ec26e46698cd2) (w 0x1b546924c97878e 0x157c45f46658cca 0x18e41d985f2917f 0x16142c788ca99f7)))) (q (q (q (w 0x2a3e2d08a8e9a87 0x29b47a5866116bd 0x3bda5afc705067a 0x324a6a6c54d0aba) (w 0x39c5a482c70bbe 0xd4c6044db19116 0x2c1758db09813 0x25cc37587a10652)) (q (w 0x255400587531b63 0x2a8c6494e058016 0x38144b84e298652 0x11541f04e058016) (w 0x2892755c3f707f6 0x1d8c7024eb98c96 0xe140cd886a9c0b 0x17ca764c281053e))) (q (q (w 0x3bae0ee8ecf8776 0x3b2403d81dd042d 0xbac44582d70576 0xb4c56189149d93) (w 0xa543ce4ac383ee 0x325466f4f018516 0x3c04561821707de 0x3c5c0f9879c9587)) (q (w 0x2b0c03d83bb042e 0x26243ce4ac39e02 0x2b0c0ee81d906ce 0x365a4c4c1ab0b6a) (w 0x232c1d98cfb0426 0x26242de85870b22 0x14d424581ab1d92 0x3814175888b154a))))) (q (q (q (q (w 0x1e8400589710652 0x2b0e0148b489313 0x17d24c4c2ed1311 0x222a64ac6990d4a) (w 0x25c45578e0585d6 0x2c4c489490f42 0x391629f8e449313 0x2e0a4c4c2ed1311)) (q (w 0x39c5c1c13d0222 0x3b262d6819f0f42 0x23ca780c0410c0d 0x3c0e4c4800b0ece) (w 0x3c1e2a1853b13f1 0x23a2781c7631e05 0x2c78189490eca 0x176425c4f039312))) (q (q (w 0x2c4c482f88bb3 0x25c429f8cce85f3 0x1e8478182f9092a 0x3ab43194f098016) (w 0x3c9e14a86829d5b 0x23d429f8ac50f41 0x1d944c482f91e06 0x2c70242f99e12)) (q (w 0x21a451d8c709313 0xdac5494a3b8916 0x2a4e76a85aa86d7 0x2c9a562c00b1b61) (w 0x255467d8639041e 0x161c2c888cb158a 0x2a9429a81ab1b72 0x324a562c00b0f42)))) (q (q (q (w 0xdb416d4db18c5a 0x2acc3538e7a9c0b 0x11d423f88cb0dfa 0x14d42c981ab0b82) (w 0xbe44a48ac5154a 0x2c479898912e2 0x23cc4c48aaf0f42 0xbe600589710f42)) (q (w 0xbe2562c4810d11 0x336217cc2ed05ca 0x54c0b84cd98a1e 0x67c2ba8ec89cf7) (w 0xf241e38e629d93 0x3ae61e28eb89dab 0xb1475f80290971 0x3c2629e8a5e9e07))) (q (q (w 0x3c0c25c84b70006 0x3cde04e80ba9e53 0xb0c162832703a5 0x12e440d84b69e93) (w 0x3c260008f089037 0xbe438284951035 0x262448987a101ce 0x12da7aac5790af6)) (q (w 0x1254487c4b9121e 0x262407389130e0a 0x25cc2bc857b0f42 0x2c17c89490e96) (w 0x3d8e3bb89389ec3 0x39c161857f156d 0x3d96073813c8aff 0xeac5e04f67833e)))))))) (q (q (q (q (q (q (q (w 0x2f0624a84b9096e 0x3d842ba874912e5 0x3b2a7b0c00b05f2 0x12e425b83ab0cfa) (w 0x206c1fe80e7092a 0xbe438280e712fa 0x1cda1fec4950f42 0xeac3bb8a8b1272)) (q (w 0x43c07384950972 0x25f41fe86f10222 0x1d744a443fd8f42 0x2f0240dc00b05f2) (w 0x194c39c4bc181ce 0xb0c49c83210f8e 0x3002329c0e71516 0x1ddc3294c01878a))) (q (q (w 0x25cc24a84b90756 0x4f45e08111021e 0x39c0cf82f90e92 0x244c4c48f611036) (w 0x2afa329c7a10016 0x1b740fc82db069e 0x194c1518ec912be 0x1d244b9813d021a)) (q (w 0x206c0cf891305f2 0x1e844c480e71ec2 0xb9447946538016 0x194e00586531783) (w 0x50c088810f19b9 0x12e425b84271226 0x3b2e24a80e7033e 0x194c5e08f6992fa)))) (q (q (q (w 0x1e844c48f611036 0x2ea44b946538016 0x4342e5481b8aea 0x19647308a8e8b97) (w 0x362a5e0c6f71a02 0xcf619e8a6d1e96 0x286a7aac00b1ea9 0x36e42c388cb0fda)) (q (w 0x1fb60d585611496 0x3acc4b98f5507f9 0x25244c4891305f2 0x19433e43fd8016) (w 0x3d860328a969eab 0x1acc15887b5046d 0x3dae36e836705b6 0x3dac29a863f1b75))) (q (q (w 0x3b2425b895f03f2 0xbe424a813d021a 0x1e8407386531226 0x262400583fd033e) (w 0x43431e88129d93 0x2ea4547856919d6 0x194c17c8ec912e6 0xff43d0898901ce)) (q (w 0x194c3f643fd8016 0xbe6005894905f2 0x194e5a48f13058d 0x190c1d98ef30e39) (w 0x15b440d48138d82 0xbe47658f669037 0x1e844c4800b07fa 0xff634f853285f3))))) (q (q (q (q (w 0x9043c447a18e42 0x3b0a675c3031313 0x29b46194ec98102 0x362765c1f51867) (w 0x15846194f138d52 0x3db62878d269867 0x2d9a7b7ca6d0e41 0x15a45b74b6794da)) (q (w 0x280650082c29ee3 0x281a711c5691c45 0x3dce37b873d08c6 0x3c727bac31f058d) (w 0x196c5124f779932 0x3dee31f835a9ef3 0x3daa7becabb046d 0xba44564f7f83fe))) (q (q (w 0x177425c4f8185da 0x2bde0408af69f07 0x1a1a7c2c51310e5 0x3dec3404f878cb6) (w 0x3dee59a8659112a 0x3e261dd81e50be9 0x12dc5498dcf0ff5 0x1a743064a93892a)) (q (w 0xe4439086710d32 0x16bc1a786e90332 0x11242208e590e66 0x14f429b87231cee) (w 0xf140248a930a6a 0x12542ba8a6312fa 0x39662b088b68ce3 0x315c1d98d7f1885)))) (q (q (q (w 0x35fe2f885ef0df2 0x35fa69ac6c11a69 0x1b0458c8b2f0d56 0x3dec4624d7f8c6e) (w 0x199e333860e9ef7 0x2b4a7c5cd7f1171 0x2302569c1510df6 0x3e3e7c08f8d85ca)) (q (w 0x3e4644982a71d7d 0xea429b8c410e65 0x3afc25b868f14c6 0x125444989db1e06) (w 0x31064d780aa8753 0x19c633882e51175 0x185475fc2e51f15 0x2f4c670800b0ce2))) (q (q (w 0x338617288aa8ce3 0x12545ba46718ce2 0x292c31e8f1c9f27 0xc740ad8f930e46) (w 0xe4462b86fb0562 0x39c45b81b706ba 0x19c63388ce105ca 0x39640df8b051895)) (q (w 0x19c2582c8b701b6 0x390465e467185ba 0x185445d4c4b93b6 0xb947c58f7b1f27) (w 0x3142338c6710016 0x2dd42e04c5181ce 0x125445b848b036e 0xb947bdc5750ada)))))) (q (q (q (q (q (w 0x19c42b6857518a2 0x3e2e2458a3e98a3 0xbc42ba8b051ef5 0x19c475f85d118a2) (w 0x1c147a888c4960b 0x3e3c58286710ada 0x1752338c2e5139a 0x12544ed83a516ea)) (q (w 0x19c61a18670960b 0x1ccc2fe83a91e79 0x43c1e28f030d1e 0x25f426e8bd30222) (w 0x39c449800b092a 0x19c63af86708753 0x2dd6340865d066d 0x2afa628cb2f18ad))) (q (q (w 0x2adc4be82a31b1e 0x2c2ba89db0bba 0x300c7b54c5781ce 0x23cc005861511da) (w 0x3de2601cf810ce2 0x15745b64d8f87a2 0x1be43d04ebf8a9a 0x36e431e817b16da)) (q (w 0x3dac6c78ebf0e46 0x122c51f8c030ada 0x2b2c36e8c5711d2 0x22b4463861511da) (w 0x19c47c088f30016 0x2c1447547a1939a 0x231c4e680e70f42 0x4347b547a18ce2)))) (q (q (q (w 0x18f42998b6c9807 0x1ac411b871d0626 0x23fc0fa86ab0d3a 0x13844be83c50ada) (w 0x122c75f8a3f1806 0x1b746c78c5711d2 0x185447689cd1596 0x2c45688c7092a)) (q (w 0x19c43d08f8111e6 0x27340738b048627 0x19c4463831311d6 0x19647308f408627) (w 0xc4c47b86f71a02 0xcf471147a18ce2 0x23ac77086371632 0x1c143d088ed0c2a))) (q (q (w 0xc4c47b86f7115a 0x19c47c088f30016 0xcf631f8f468627 0x1b5411b8a9f0ccd) (w 0x1e861d98a688ccf 0x196c6c782090d0d 0x281450d8b6d08ee 0x29a623b8f86940b)) (q (w 0x22b430a8a0511d9 0x3e04479800b0626 0x281618983490ce2 0x1a245d783ed1e99) (w 0x296c19d828b0d02 0x3b742f886ab1632 0x23ac31b88ad03b6 0xc4c3628671140a))))) (q (q (q (q (w 0x2b2c36e8c568627 0x2734005861511da 0x23cc3828bd91dce 0x19c446383131f02) (w 0xfb624a84b48677 0x3e0447983a91399 0x15d419d875d118e 0x1c141898bd91dce)) (q (w 0x1a0a189c671115a 0x3ce416d433b8516 0x19c479083128753 0x196432d8b6e8627) (w 0x281631f82368ce3 0x1aac37d8c170e46 0x92c3404a9f8e42 0x1aac60b4b058c7e))) (q (q (w 0x2ebe36e87251856 0x1a6c0abc1570a65 0x196c67e4c038d3e 0x1f863f0823698af) (w 0x33f637b83711a42 0xb6c13b826d0d0d 0x3bda75fc23706ce 0x19846504ee188ee)) (q (w 0x2ea2650ca6d0696 0x9243444f03951e 0xfae6e285f107d6 0x2c646e2824f0be1) (w 0x18dc36086a30d4a 0xfac3b94f218eb2 0x277c6348a6c87d7 0x31a631b86c10dee)))) (q (q (q (w 0x1c9279ccca11631 0x3c7279ec6f90aaa 0x34842cc85a116ce 0x1ae43ac86d31752) (w 0x3c7423b8ebe96cf 0x18fc35786f90df6 0x67c5c14d218c7a 0x2e0e1898a7701ce)) (q (w 0x29b45c18f7f1175 0x22f431f8d210e42 0x67c09e810d115e 0xc4c53b853501ce) (w 0x305c5c188ba9a43 0x1c7439186ab14da 0x2b6c53b85351a42 0x1b9c7c28b67118a))) (q (q (w 0x22f418984d30da6 0x22ac3ac86b9115e 0x1b4c3734b679172 0x2e0e3ac86b90a1e) (w 0x14d43738ccf1f09 0x22dc5b38c631e42 0x22ac35c87591706 0x2b42373c4951182)) (q (w 0x2d9e39b873306a2 0x34fa5c1c10f0ca5 0x11b42d74ccf88ea 0x2dee37d8b7a9a43) (w 0x1f8217ac2f51751 0x1916392864506ce 0x3ca425b8f090971 0x34fe2cc8f1c8fc3))))))) (q (q (q (q (q (q (w 0x1c8a75fc2a513f1 0x2dee536872116f6 0x2dea702c1ff1c09 0x23c21e4f098ac2) (w 0x190c1d985690906 0x2ae607d8ab89e43 0x3812794c3790b59 0x14c42564e058dba)) (q (w 0xac4538831d01ae 0xc761d28b4881af 0x9e2105c26d0415 0x165470a427989fa) (w 0x14c636d8bdc895b 0x349a538c4f51b49 0x1b246864bdd8d76 0x7163ae81c49a1b))) (q (q (w 0x2c526d2c75d1c1d 0x1aec7054b158d72 0x33663b18cd89c17 0x39a2707c6c91f11) (w 0x1b7460b4e158eba 0x2d1e1cc8b46982f 0x2e821a3c59f068d 0xe5465e4ba1847e)) (q (w 0x39a636c8e6e997b 0x279a62cc6db18b1 0x21c407549e790e2 0x39be1cb8e7e81d7) (w 0x28ea66ec39719b9 0x1d246504a3b8a22 0xbd675982f49943 0x3c225bdc6c116f5)))) (q (q (q (w 0xe5452f4e7f8d82 0x297e1cb8e76872b 0x31a273bc3971da9 0x38546644c698e92) (w 0x20861b288209993 0xfaa5afc74916bd 0x1b0432243eb8d76 0x29165e98a448c8b)) (q (w 0x30ca70ece1d1e5d 0x34345e84c338eba 0x33760218cdc97a3 0x952149c1a70525) (w 0x1d54410425581e2 0x2d7e1a48b5e9043 0x61a322ca6d0c89 0x1d6c7b64187834e))) (q (q (w 0x15342dd4d0d8d72 0xb8c3734ed58b0e 0x1c8c37d8a049e13 0x3d1e5368f2f8e42) (w 0x29dc29e8e5d14ad 0x67c09e8111092a 0x17e411b4a578aea 0x397632286ab0df6)) (q (w 0xfd27a8c2ed1e11 0x10cc38e4f6d87a6 0x2b3c240863d1b7e 0x1d245e083711e06) (w 0x3d4426986d90dee 0x20e452b8618959f 0x12e47b483ab0cfa 0x2b3c4b98575027a))))) (q (q (q (q (w 0x259417c8913092a 0xbe6189819f1ea2 0x247447f8e1912e5 0x1a2410a83f88c33) (w 0x1374240863d078a 0x25cc3a4881b1e06 0x125430c895f14ae 0x1a7418989651226)) (q (w 0x3d4417c86c112aa 0x134c25789490a2a 0x1fb210acf511116 0x236c37382150eba) (w 0xd3c39c42159ea2 0x2894359864b05b6 0x1a8c35782da85f3 0x1fb62c389b88c33))) (q (q (w 0x1b9a40dcf0b11fd 0x3d1a10ac21505d6 0x1aac39246e799da 0x3bcc39248398a6a) (w 0x8524dcc535074a 0x8567a888c105be 0x2c6411b86ab1bd5 0x19fc1388a5b165e)) (q (w 0xd9c591879c94af 0x11fc23a8010959f 0x2cbe0a981909647 0xf0a52bca571c29) (w 0x13c1fa40338066 0x36fe78488c09783 0x5046f5c06107e9 0x16841b986689c33)))) (q (q (q (w 0x6ac3f685c086e7 0x2bde2478af68cd3 0x1822779c7591a4d 0x11e4f380470792) (w 0x39c44582eb1b7d 0x8567a8821511b6 0x85610a82df1b7d 0x80411b81df1051)) (q (w 0x5440bd82db1c0a 0x5dc0bc817d029e 0x5f63a186dd0556 0x389c0138b4109bd) (w 0x12dc25a857514c6 0x12540be85351cb2 0xd245cb83490626 0x2b045d7417d8d8a))) (q (q (w 0x18dc2e681e10bde 0xd245cb849502fa 0x3e4c45c417d8d8a 0x276c4dc84b693cf) (w 0xda443949b9892a 0x26e445b857517a6 0xd240be89e70c6e 0x5f610a86c50016)) (q (w 0x15d4531819f1801 0xdd40be82fe9583 0x5f610a86e10626 0x3b6444a8c3b13cd) (w 0x2b044394b419832 0x36c4ed83a5116e 0x12545a088c502fa 0xc4c1ba82ff0016)))))) (q (q (q (q (q (w 0x85437084d30a2a 0x2f4c1b4417d895e 0x9bc1d44ac18aea 0x19745128687078a) (w 0x122c1d4c6dd03fe 0x1b742b08a9f14b6 0x2c15586c513ce 0x295a52dc75d042a)) (q (w 0x1d7452d86370916 0x1b84189837505fe 0x2a8a0bec17d042a 0x1ccc39c8f5d06f2) (w 0x12422084490b5e 0x12542ba84df14c6 0x14f429b8a5e8893 0x125426f80491526))) (q (q (w 0x12542ba8a630892 0x296e6d288b694af 0x231445e8a9394ae 0xc4c17088ab15be) (w 0x17ec0be813710e2 0x85400589e71547 0x2ebe76a8bec9683 0x1a8c37c8c5716dd)) (q (w 0x1bdc3a48f389803 0x2a4a6dfcb411833 0x4dc43888d512b6 0x3d743f04a938626) (w 0x17f44f687330d1e 0x298c224897d0092 0x1f8600584950aea 0x2a4c45e8a1314b6)))) (q (q (q (w 0xc4c1708dbf118a 0x17440be813710e2 0x5f610a8aa31682 0x296e2ba8bd314ad) (w 0x1b0429a871914e5 0x2a4e23a8d608e33 0xe7a52dc89314b5 0x36c21b4aa387b2)) (q (w 0x103c1d2814f0972 0x15a4049843d076a 0x3cf221bc63f0902 0x19c42aa815307fa) (w 0x3dac31f84371802 0x1374086856d14da 0x183c1e283d91b7a 0x125448e88ff182e))) (q (q (w 0xff60be81f90dba 0x3dac447810d1ecd 0x1c9221bc1f905d6 0x18fc1a58f3d1ee2) (w 0x5f418988df086e 0x2b7c4a68d8f15be 0x3b6221bc17d03f2 0xcf63a48895067a)) (q (w 0xff4355869d086d 0x3d2c53c866687fb 0x4341e28dbc886f 0x2d060fc8f6b11fe) (w 0x237c0738da5111d 0xc7c34e8a9e9803 0x14d416386dd1682 0x30044ed84b70bba))))) (q (q (q (q (w 0x256446f848b147e 0x8540be800b092a 0x1d745f783fd0eba 0x18544b143fd87fa) (w 0x328467e4bef92b2 0x3d7425b85351e3e 0x1374024810d0db2 0x1d245d4856d09be)) (q (w 0x185446a4c01892a 0x30045f74cfd91a6 0x85400583fd19fa 0x27964f2894287fb) (w 0x37c251dc1b11475 0x3b4c6de84dd0cfa 0x12dc1d284270756 0x125425780e713b6))) (q (q (w 0x2202600c8930dc2 0x25146008d6185d6 0x184252dc5fb14b6 0x137c1e2810d05f2) (w 0xbe62ba86dd14c6 0x36960fc849511a2 0x369452d82f91281 0x5f4382849503f2)) (q (w 0x296e10a831307fa 0x36f41d483c51865 0x2d04086869d0d66 0x1d742458a3f1ed6) (w 0x296c0be81f90dba 0x256c52b89428753 0xea467e88930c2a 0x85418983fd0016)))) (q (q (q (w 0x25443f0894094af 0x33f452b8893129e 0xc4c1fe800b0752 0xbac44247e1842a) (w 0x1c1430a895b1802 0xea467e83fd02fa 0x1f842d282150016 0x36e42b68abe94af)) (q (w 0x15fc329819906f2 0x14d4088810f1896 0x276c25b8cd3084e 0x254451d8e211106) (w 0x224c0be849514ae 0xff400583a919fa 0x1f843ae82150626 0x14d46ce8eb4842b))) (q (q (w 0xe944ed84b501ce 0x18dc36084950bde 0xfc5c143a982fa 0x26e40a1813d063e) (w 0x174424a80e7033e 0xff618988930d82 0xff41758c69111d 0x5f431b83a90d4a)) (q (w 0x1d2465089de8753 0x18dc36083a9129a 0x2d7c4ef43a9842a 0x17441d488df0e92) (w 0x5f410a86370d82 0x12dc3d184b88753 0x2f4c26f80491eba 0x15d41fe8a630892))))))))) (q (q (q (q (q (q (q (q (w 0xff618985d1092a 0x444087831f0ca5 0x12540738cd31372 0x112644986c10ba2) (w 0x35822bfc5fd09b9 0x5f41fe89450892 0xff61d482150c6e 0x2b0408784231895)) (q (w 0x137c5318049033e 0x21d2224c4950aea 0x2324224865385d6 0xc4c1d485d111a2) (w 0xc4e0be821507fa 0x1d7470a828b1cfd 0x8560be82150626 0xc4e44186151109))) (q (q (w 0x5f610a82df02f9 0x5400b80110745 0x1acc1588666842b 0xff63ac88c08753) (w 0x1b744f98a891181 0x294a1fec3fd02fa 0x11261b1873317ca 0x218c2b38efd1e8d)) (q (w 0x1f860be88b28f47 0x4f24dcc2a70589 0x129450f49df821e 0xb6c100882901ee) (w 0x22c250fccc70dba 0x28ee54582c7039e 0x146c26e4a5386a6 0x295e3fc87fd1bc2)))) (q (q (q (w 0x146c52dc11109bd 0xdfa544c7fd14ae 0x1d6c4e04b419272 0x2d7e46088b3116e) (w 0xfaa38ec6f90e39 0x173477987590c6e 0x15442b18f1c9707 0x3dc2528a0c9803)) (q (w 0x4bc0368e909867 0x3dca625c20107b2 0x2dcc56d4c6986be 0xd42644cd38ada) (w 0xe44146824c9ac3 0x36fe56f892e9b4b 0x26626f0c6dd153d 0x240e36186f71206))) (q (q (w 0x1b844ccc37505fd 0x3dfc19b4df187fa 0x43429a8de10682 0x1b0c669813d0b5a) (w 0x5f426988b3115a 0xd0c6d24cd39be2 0x215c361835d0ace 0x6640be88b3115a)) (q (w 0x334e669819d033e 0xff61fe86e105fd 0xff26d2c21f0b5d 0xb6a669ccd30ebe) (w 0x1d7c4564df18546 0x26bc0ff8df09cb3 0xc7c1a083370586 0x334c4394ed38dba))))) (q (q (q (q (w 0x1d743a4894c99a7 0x3bf604e81949de7 0x3c0e2a6855d1b69 0x2740ca84570175) (w 0x9340ff86189e13 0x22da126c3910e42 0x3b4c1264cd399a6 0x3b4e086835d049b)) (q (w 0x1b0c39086ad1a3d 0x39ba68fc7610ab2 0x13842238f0b8086 0xb0c34a82a71322) (w 0x331c00d8d1f063e 0x3b4c2fd835d049a 0x4fc36185590ec2 0x156436188ab1da6))) (q (q (w 0x1f8466981b70ec2 0x3072126c87307fa 0x9bc11b42298452 0x7e47c58f6a87fb) (w 0x34b40c08dc68fc3 0x23fc6738aa28303 0x2a8e35986b50566 0xb0c5f283531e69)) (q (w 0x1a54346849b06c6 0x15d417c8bd50846 0xa8c50085ac983b 0x1bdc5d48daf0ada) (w 0x4f40868c1d125e 0x233449088e5033e 0x28060be88f9124e 0x2804669c5671bc1)))) (q (q (q (w 0xa0463c4d1f83f2 0x1e8a63cc3850286 0x72463c819f0336 0x3daa3d1c1f9058e) (w 0x16bc2358a3f1532 0x234446f819f0aea 0x1e8e19e81f90f46 0x23a447b8a4f05f1)) (q (w 0x347c18f87a3118e 0x1e8e0fc8a01067a 0x24846df819f1839 0x28060be88f9124e) (w 0x1aac42283d911fd 0x18fc10b872503ae 0x7e47b58a23052a 0xbe41cc8c1c947f))) (q (q (w 0x28fa54cc57517a6 0x4f40868a010ace 0x67c54c814300c2 0x3a7c63c4a3f83f2) (w 0x1864550860e983b 0x18fc39286ab0dd2 0x218a68fc6dd1ed6 0x4140cd8061030e)) (q (w 0x43477c813d027e 0x7e450085671a3e 0x1d2451f8ef3147e 0x29b414f8efa830f) (w 0x31e40cf819b10c6 0x61c18f82c70392 0x126c224418783f2 0x15d421182f90d1a)))))) (q (q (q (q (q (w 0x232446888df033e 0x17ec3a4818711ae 0x774524418783f2 0x9340c387a28893) (w 0x28944c58ac8830f 0xd8c399834f0c96 0x1b742ba82f90d1a 0x23a40fc8bd705f3)) (q (w 0x61e12687a3030e 0x2a6409e82f3125d 0x27dc49088e5033e 0x5f40c386a10d86) (w 0x36d20c3c24d03f2 0x286c3908a4b0df2 0xbce66985610356 0x5f460e831f0eba))) (q (q (w 0x5f4179468d83f2 0x36d42c38db885e7 0x27de3558dd88f47 0x192c39a8d2d125d) (w 0x38141a789f70c1e 0x27de0fc86dd05b6 0x85c2e086771449 0x1384030856d078a)) (q (w 0x19de34a813f1322 0x72433b810d13ed 0xb0c16382a30d1e 0x7e42b082f3063e) (w 0xe7c47f42f382fa 0x1d7417949f78746 0xbce759868d0332 0x1d740c0875d0fc1)))) (q (q (q (w 0x5f417988cd0ab2 0xb6c5508b0485e7 0x19da346c6dd1ed6 0x1a34086813d0332) (w 0xb1c151868f0392 0x1d7454f831f0586 0x16943b681f90dba 0x231c0be88e50ab2)) (q (w 0xbce0c3824d05e6 0x1d746dd863d0f45 0x117c33bc1ab1e06 0x1a74361860f11fe) (w 0x1b740be818705e6 0x28ea0c3c24d03f2 0x1bc429142f39e56 0x61a346c5790936))) (q (q (w 0x17920c3c24d05ca 0x1ab4651476d8042 0x2aea3d1c63d16d2 0x1e940a647e1869e) (w 0x6643ae8d2c829b 0x28060be887d0ab2 0xdfc1a7818105b5 0x2a7c18f85071546)) (q (w 0x1b0c0fc86dd0eba 0x28040be887d0ab2 0x61c43b824d030e 0x28060fc82f88303) (w 0x223a51fc2a50585 0x6044408a01067a 0x9341728187049a 0x61e07b88528303))))) (q (q (q (q (w 0x2452126c0f715a9 0x8ec1c2433d81ee 0x29fa54cc327058e 0x20479b4a9f8d9e) (w 0x1b0c2b38f6e9543 0x206e249881a9547 0x2b563588e091c7d 0x1b0c7658f47182e)) (q (w 0x36c582c5670dba 0x6ac6964bd78302 0x5c1ce4c1d8ab2 0xef61e083bd002a) (w 0xbfa1e0c1ff1e8d 0x292c33b4bd797ae 0x1584459817d0356 0x28040be8bd71242))) (q (q (w 0x2f5e0cf837e8cef 0xbfa33bc67705fd 0xe6426e4c799402 0x1ac447f4db9872e) (w 0x22645068dbb87b2 0xd2c7b548998a0e 0x206a68fc1f91a3e 0x3be41dc84cf1c7e)) (q (w 0x159c3618d1f021a 0x1d7445b817d1242 0x19de33b818101b6 0x183c536866d0e49) (w 0x206e35686b10f6a 0x334a33bcc790ced 0x31e633b86c30686 0x31e4669c2e51165)))) (q (q (q (w 0x137a63cc67702fa 0x1d7c63c4d1f8926 0x280445546778cee 0x1be42518ab098f3) (w 0xbb433b4de18ace 0x1b840be8b5e9c13 0x2d7e70486770d9e 0xb4c50f856719e1)) (q (w 0x36c28582f905a2 0x2d7c70486770302 0xb46704817d1166 0x5a33bc2ed1155) (w 0x328450d4a1f947a 0x13842b98f0a96bf 0xec42674cf189be 0x29b43368f3c9c13))) (q (q (w 0x363c0fa8a2516de 0x283426783e30762 0x1b0c0fc8b051036 0x23142b38adf0dba) (w 0xb4456f818101b6 0x606168817d1b7e 0x158e2a885631ded 0x15e440dc49b09bd)) (q (w 0x36fe0d58a92960b 0x1dac74fc79301d9 0x69c5fc4ecb90e2 0x32d424e84de9da7) (w 0x26405b4cb59d96 0x2afc3748da8816f 0x116400a4da98e6e 0x12942674efb885a))))))) (q (q (q (q (q (q (w 0x1d742ac89ee9e07 0x1f2460649ef8362 0x1bec31f8c40981b 0x31a2620c7210e46) (w 0x128c2634c698db2 0x2542785c6c30aa2 0x33b45514f1f8c2a 0x333437b8c651e82)) (q (w 0x159c0d48c409547 0x652620c3430d86 0x26c784818d0a5e 0xd041ad81228a5f) (w 0xd0634a8a628247 0x329c2ea86f90779 0x33b637c8ca68bab 0x1b0c26780db1dc9))) (q (q (w 0xbd663282f49dcb 0x3cba784c5851a01 0xd946874f2f866e 0x3d2c6c582369e6b) (w 0x18dc35586fb0bf2 0x278c0b2887a9b17 0x2dba43dc5590d86 0x141c6674f379daa)) (q (w 0x362c2ea4f398ab2 0x318c3558d3a8bab 0x318e31b8ca713e2 0x14243618d411a51) (w 0x34ee00a83a09a53 0x138a332c58f0cc9 0x2842344d418ada 0x3d062d08d3e9b17)))) (q (q (q (w 0x1a547a8cf3b1cad 0x5242528cb89ebb 0x31044564f678996 0x14340808f669ed3) (w 0x3d9c47184c89ecf 0x34fa471c1010a1a 0x31941b88ba91a1e 0xaf45de4ba9918a)) (q (w 0xaf61c28a3b1742 0xae4391862d1779 0x1a5c02482bd063e 0x126c3788a6309be) (w 0x1c142e48bc31c4a 0x2f545e98d5d02fa 0x15d421185ad0b5e 0xf061e082f89a7f))) (q (q (w 0xf044f38d3f1175 0xf063618f4704ba 0x67c43980ff11c5 0x159c36183c10332) (w 0xf045e888aa8783 0x238a1e0cf691752 0x3d9a471c0ff0ace 0x22e25d4c1a501fe)) (q (w 0xee408443c18782 0xf061e088b68213 0x329c35683b71dc9 0x17dc16684ce97a3) (w 0x18dc45583b70d86 0x2f444f88ca70d5a 0x8da166c3c10ace 0x3be416d43c18522))))) (q (q (q (q (w 0x18b42f745f7869e 0x2f462868d0893e3 0x34fe2d28e590599 0x126c26f810d1751) (w 0x16b42d7821f1c4a 0x1b0c0be87050846 0x23142b388bd115e 0x1694166874915b6)) (q (w 0x1cc65b4e5989a6 0xd3c08f8a230a5e 0x11f405d407386fa 0x20a40478069002a) (w 0x2ae40bc824d02a6 0x3b2a65bc0ff02e6 0x298c06081cf0092 0x290c1b18da90582))) (q (q (w 0x1cc455837b157e 0x32dc18f871b0692 0x215c769809b0522 0x1b0c0be81990342) (w 0x1d2456d88c50ace 0x4dc26985a5059a 0x34fc45c8e5901fe 0x3067b08bcc80e7)) (q (w 0x67c79588110eee 0x137c0878a2d06a6 0x6c73742918936 0x90412381e9177a) (w 0x2d840838b970472 0x22bc18f82911156 0x16bc10f8bd5117a 0x1245168353033e)))) (q (q (q (w 0x126c26f810f14c6 0x2f2a0f4c8731172 0xb4409d88bb1746 0x22bc0be82b71476) (w 0x4ee439819f117a 0x2ef45d180211cdd 0x41c5cb81c90bd2 0x2e8409d88ab0692)) (q (w 0x2f5436181e9070a 0x298c0248a2d06a6 0x389424d84df021e 0x67c21185af043e) (w 0x231469f8e27117a 0x2b6c382817d115e 0x134c2d282cd0e92 0x4ee03988731172))) (q (q (w 0x4ec30a8a57185d 0x298c26f83530092 0x389424d8a2d13da 0x389c21185af043e) (w 0x2b6c0398873033e 0x134c3828749118a 0x22bc2d282cd02fa 0x1ce69f88b9117a)) (q (w 0x69c5b88b251051 0x7a672485488277 0x30ba10fcbd312d9 0x15d46d242d19512) (w 0x1ccc135865486f7 0x137c0248a5e8a93 0x3fc26445e989ba 0x44e15381128e37)))))) (q (q (q (q (q (w 0x11e624184791e39 0xedc28685670e35 0x136c70c4a5780e6 0x82c16d4a5f878a) (w 0xfd435286b30b9a 0xf141db85ef0d06 0x13741a7864b021a 0x126c51689ed09be)) (q (w 0x18dc462837b1c4a 0x5f438288bd0e92 0x1cc2d282cd0d86 0x16b4211846b1b72) (w 0x1d2456d40738b5e 0x1cc2d282cd09a6 0x82e36188e280e7 0x21ca166c3b71ce1))) (q (q (w 0x34fc039819f14ae 0x3cac6438bcc80e7 0x1e7c3bc87bf101e 0x1d7c6a9479b8f36) (w 0xedc28683fa8f3f 0xedc2868da091c7 0x16c4689838494af 0x1d2458c8535063e)) (q (w 0x2e8631b86f71b3a 0x82a5d1c5671b39 0xbac039420b834a 0x1c145ec8aa2985f) (w 0x3743bd4aa38e52 0x1d243734c8781c6 0x32de3af8c408dcf 0x1c1447b8bd91881)))) (q (q (q (w 0x23dc17888de9a27 0x354e11a8e389a7f 0x1b0c6d0cca105f9 0x38661db83f49b53) (w 0x39262d685351b51 0x1243cd81130d2d 0x137c26e83530bfe 0x126c28e8a2d13da)) (q (w 0x16b42d788711c4a 0x223c5ea8da50846 0xadc0c088851c92 0x30bc443817d0e0a) (w 0xb7c0394113939a 0x44e617811310ea 0x1e6e34884d50c05 0x44c2ba8f0f111d))) (q (q (w 0x9465a4113985e 0x36a265ac2c30582 0xde465a4e498ace 0x138c52183c9196b) (w 0x13147694e599322 0x2bdc24783f507f2 0x13162b383c50102 0x1a441b18bb91969)) (q (w 0x13721b1ce590d2a 0x39244478363098a 0x5f40c08875110a 0x68442a819900e6) (w 0x44e61789cd0226 0x44c2ba8da9111d 0x30bc039856705be 0x1274071877e8227))))) (q (q (q (q (w 0x36e426f813d0282 0x2f3a1b1c4e30792 0x137c09e849b01c6 0x131621185ad1b72) (w 0x1f943b7880f0181 0x1a5c15283550fc6 0x9ac2ff8111021e 0x28b44f684df09ba)) (q (w 0x3694712849b0a3a 0x16bc2d684231a26 0x1c140be8db9043e 0x1ca060c1131546) (w 0x30606088c705ca 0x60403982e511d9 0x34ea060c0c1185e 0x166435b85ff8022))) (q (q (w 0x3dcc33082370622 0x2b741a78a070e7a 0x240c18f85cf17ae 0x1d2463282fd1b3a) (w 0x44c61781810d86 0x13122e7c6d90dee 0x504271846d0086 0x38921b1c5af06c6)) (q (w 0x1316348849b1786 0x3042d685350b9d 0x10c24e87968b9f 0x4f426f84e3003a) (w 0x229a3f2cdb90282 0x73c3b6480f8386 0x2f1c716476d952e 0x1db43bd87f31082)))) (q (q (q (w 0x2a5c3bb47f38b92 0x38e405489391207 0xe141408c0f10ca 0x256451682911446) (w 0xa4610f85af1b72 0xedc70c82130be5 0x43423582910c6e 0x38941e281110fe6)) (q (w 0x36e40398363021e 0x16b42d78423043e 0x1c140be83c70226 0x5f438284c509ba) (w 0x16b42d784231b72 0x38e45e64291843e 0x1f045d6880d046a 0xcec72e43638d2e))) (q (q (w 0xcee38288d31352 0xcec24d85c906c5 0x28b44f683530c96 0x16bc2358e250a3a) (w 0x2f541bd85ad0a6a 0x1c140be87e5021e 0xa4446f8db90846 0x30403985cf043e)) (q (w 0xd4c32a42918226 0x211c7128a2d13da 0x173c4b1837b1512 0x16b4211829112b6) (w 0x1c140608db90b5e 0x30bc0c0811302fa 0x7c42e8f248183 0x4f40a184db0cfa)))))))) (q (q (q (q (q (q (w 0x37475b42918f7a 0x23ba148c29101c6 0x3c3c060433b96e6 0x1e6c6cf860686c7) (w 0x210c148869109aa 0x9fa262c7d50816 0xa2c1b686630146 0x2f2c4ac8e5d03e6)) (q (w 0x109c2158de116de 0x15b403985b10a6a 0x7ce20f80c10aea 0x256413fc3b71d85) (w 0x2f2c14f8081034e 0x11bc212842110de 0x246c26281f308d6 0x1cc269836312da))) (q (q (w 0x15cc2ba8c2f0302 0x7ce08980c10ade 0x15b40f98ee311bd 0x258a0f9c0c10aea) (w 0x15b42ba81f31dc6 0xb7c61781810182 0x66457b40c180e6 0xa4c33c8c2a83e7)) (q (w 0x3dc4188c7f18fa 0x7cc5fc8f47020a 0xb9442d8567053e 0x67c0cc80730d86) (w 0x30608980c1033a 0x44e218842d0bdd 0x126c4f685fd14c5 0x23b430a88ea83e7)))) (q (q (q (w 0x30403982e506c7 0x126c2bf89ec898b 0x16b421181e88a3b 0x173e2ba8da503d3) (w 0x216c2b38af70c89 0x14742e78199033a 0x21dc5d188f70aea 0xb9447088ef11da)) (q (w 0x18dc1db85ef0d56 0x5f43828c2f098a 0x131606080730d86 0x131417582df0301) (w 0xbac0c044c580e6 0x195600883a08c8b 0x27b428e835305a1 0x16bc21185cf145a))) (q (q (w 0xdec5e98d5d1c4e 0x1c147248bef0aea 0x30bc189819f02fa 0xb6a060c4c50182) (w 0xb4635986a5040e 0x38fc39280db1ee9 0xe8a262c6ab0d86 0x3dc16885cf825e)) (q (w 0x17bc2b38e3f06ce 0xedc7758f171dba 0x1cc06086370d86 0x1cc16f80730c8a) (w 0x3060e484c480e7 0x1c6a322c073116d 0x6dc456471b8a1a 0x156436187a28f83))))) (q (q (q (q (w 0x3b5478e47a38a0e 0x374a3f2c75d199e 0x1e8c3f247f39daa 0x19142ac85070916) (w 0x20363498af08fcb 0xfc242ec4a31565 0xb6a4d4c3fb00a2 0x6dc6964a07825e)) (q (w 0x3b9c62088e89513 0x3b9c5444a9780e6 0x2a8e54b855900e6 0x141c76a8ccf16d9) (w 0x3b9c2ac87a30916 0x2a5e54b8aa300e6 0x1a5c3db82a70edd 0x1cbe578872f0386))) (q (q (w 0x2a8e039820b1101 0x141c2458ccf0fe5 0x27bc3ae85590f46 0xbd44a647f39546) (w 0x218a17ac0731de6 0x24e4795848f1c72 0x43c1e2877707ea 0x240426f84dd1152)) (q (w 0x1cba4f7c353128a 0x1cc458189b10792 0x2a8e2e4890113de 0x2a8c2498105099d) (w 0x2a8e00d807b0772 0x1ccc1e4868f1ea1 0xd4c1a88b031362 0x13744548f5c975b)))) (q (q (q (w 0x277a300c60109c6 0x66c3b6877701ba 0x21440fb8e9110c6 0x2f1e77c89011446) (w 0x1a542f283a513dd 0xbcc79d81cd01c6 0xf144808bc71272 0x2eb430086070792)) (q (w 0x17244a2835106a6 0xfbc781885093df 0x38c5454bc780e2 0x1e6c1e4872f1cae) (w 0x17243988b031362 0x50a397c35306a2 0x2f1c43180db0336 0x1cbc4f780610102))) (q (q (w 0x1e6e4a289011546 0x218c252819b1aa9 0x184038808110a2 0x1cbc551879b13de) (w 0x23442b38901128a 0x1cbe03986c305be 0x3cec454810f1c95 0x2f5455f8a430c9e)) (q (w 0x1204008479b8e72 0x22a474d49ef88ee 0x27bc1fa83c509c2 0x6c2e484930946) (w 0xee408284cf0772 0x3a8c3cd4a4380f6 0x107c205479b957e 0x2840cd80150522)))))) (q (q (q (q (q (w 0x1354748805f10c6 0xa464a28901078a 0x397c1e984771b15 0x192c3db87d5083e) (w 0x378414889b11b92 0x1e6c2b6857b0af2 0x214401e807103ee 0x1b0c5218ef91446)) (q (w 0x1cc2e489451202 0xb7c46885670e5e 0xa46039894105ea 0x122c696887b1e6d) (w 0x3ce42ac85070f46 0x2a5c3f982910eba 0x3cec7b142f58fca 0x1cbe26f8991093a))) (q (q (w 0x17945de84290579 0x3cac17981cd0272 0x13643bb86971272 0x181c1e4872f021e) (w 0x2f4c5d6872d0c02 0xaf61a983510b92 0x122c40a8d3d1b71 0x36e43b682bc85e7)) (q (w 0x371c696856d0332 0x2f4c3cd42bd8b92 0x1a5c26b813c89b3 0x241c37482b9057e) (w 0x2eec18f83210e42 0xae62e4838306fe 0x17042428de11c61 0x6640cd8cf90cea)))) (q (q (q (w 0x15b42bd85790572 0x1d742ac86c309b2 0x1d741798705057a 0xb7c4c742b98ab2) (w 0x1d742ac87a31b8e 0xbd43f282910572 0x2eba15cca970fe6 0x141c3d1848b199e)) (q (w 0xae415ec75d0ab2 0x2a5c3f987e50522 0x279430a82bc8523 0x138a148c0730522) (w 0x378a15cc1110792 0x6f467a42bd893a 0x15642ea8b4e857f 0x3be416842f38eba))) (q (q (w 0x18dc77585ef0be6 0x159c1db8e5d06da 0xa4417980730d86 0x1d7460e42918fca) (w 0x1ce14880731286 0x64a148c5871e09 0x602179c45d08c2 0xb7c105c0730416)) (q (w 0x6642de42f58c8a 0x13661008a0689af 0x82c3f281071131 0x23ca039c2f500e6) (w 0x2cc2105c7590ebe 0x2fd449b42f5863e 0x175645e896d12b6 0x13a20e3c127038d))))) (q (q (q (q (w 0x8da2f2c58b09fa 0x1bfc60b860d14f2 0x2cd473e86ab0dfa 0x18061af87550cb2) (w 0x22f2322c2ed1179 0x14fc388467585be 0x1e6e17288bc8e5f 0x18743118c9311de)) (q (w 0x235a3f9c9690fcb 0x1fce3f9887b8cea 0x12c1e589670ff5 0x101444cc6030c0a) (w 0x1754310861f0446 0xb945d088ee880b 0x101430a88bd12a2 0x25b432289650fe6))) (q (q (w 0x167c19d44058baa 0x221c3f98405033e 0x209a19dc93712da 0x37642ae80150022) (w 0x399c5958d930d3e 0x162c5ae86f70dbe 0x175627e8944880b 0x2d7422f836f0809)) (q (w 0x162c36f8d250e96 0x324c46b436f9642 0xdbc4b484058cea 0x23bc311861d0baa) (w 0x10121b7c9450f36 0x1e6c47786230c3a 0x25a43a58b5c880b 0x162c1b782d5080a)))) (w 0x25b449b833b128a 0x2d5942e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,66527433515093),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(23,118761216065669),(24,98967322140813),(25,1026937276964839565),(27,896324638145159302),(34,151043193563002863555249766407),(35,272377942098592401989392547844),(44,9076770979996205637767),(57,139102516093015),(82,67102983767830900373586054),(85,9445602264933595562144),(91,7674566190327542120583),(96,626468994877572400713565511733),(97,155035032051733),(107,5071206585475893846513996392792251),(117,1918569482702643314692),(121,125908376821907),(124,73752444949314404689027219),(128,120960574496901),(132,990909030104211589),(137,1099004218328096973),(139,8412404431376664789092),(140,92369245626500),(145,1148557009710751933),(157,936845490791792785),(162,92919940604008),(166,216060075130907),(170,986386184996552851),(171,9224371956933029675195),(190,16979255381),(191,1004423675800354956),(192,1139537711398584407),(195,7859123705255805616180),(224,32040223829836485148057604),(225,161631296610310),(226,139103322087600),(227,127008023134361),(232,1315079681447600132),(233,1315106069726666756),(234,382843355748802585),(241,1062975419295572101),(244,2515281263461055152098503842873376),(248,1842004136921817106),(249,4685945929314459148375),(250,1108012515215138985),(261,141304223694912),(266,124809201172684),(269,8275485590897981956027835883208736),(271,17046528094),(274,130857387729071),(276,4649056922773817245740),(279,69826370871355),(281,1139534415213011140),(282,468429893160902701),(283,12483674284),(294,990909028627644563),(298,999920074293977235),(300,1139534415213011092),(308,1216014784571498502),(316,127008694296791),(318,1076482368477593750),(319,4665521250063267500877322965360776),(328,8486515706431924699238),(329,95119098388615),(331,106115355779217),(340,1751951388109856789),(343,14429888659),(348,463922444504342535),(349,136349576364152),(350,51682885181459),(351,1013431976714764433),(358,1031445275242340500),(360,1022421580360491158),(362,8456593494),(371,98966180364312),(377,932354537024651418),(378,9335151509363248554045),(380,1040422781911310423),(381,69827377872990),(382,1148557009576755388),(393,8486529178192438960152),(396,9076897086833086128283),(397,311992929939422362203222278210),(398,887255859863134228),(410,12953559214),(411,139101174472878),(414,9150544409203177455736),(416,572010484829044787),(419,140204712845493),(429,140200686117036),(433,8486529200182671515712),(435,1564844),(436,314468810091798113996593373205),(437,1148539963320828054),(441,1148555360443424943),(445,572010484829118496),(448,257522661737749244834262409248),(457,80273342496835),(458,32040223973969267557703684),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(468,1148544910586380457),(470,382838957232390169),(471,1459221259950268420),(478,1031444175731146949),(480,102266461061265),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(496,1035945575865442438),(501,633900564454280362779431305384),(502,50583374045252),(510,105015844151468),(512,4612122919273994133529),(516,1148522370530853014),(517,15053020595190753755202),(519,112709740839044),(521,140203236368577),(522,113809252466820),(524,1148556458747240655),(525,120406322233476),(526,274855635860936928313903366196),(529,53332622811168),(539,5192928279894472853236560499785897),(548,1031448573777354885),(549,4612176961917619044372),(551,7969876220142590550098),(552,38387453479846891496267846),(553,1121523315238371524),(557,8191295734861366821014),(572,119860794556561),(591,1648386740299874350),(598,1148538315932745878),(600,1139531666433941652),(610,626468994877572400713564594212),(612,990910679573102740),(616,9261364524272049627284),(619,8302034753247350751265),(620,1108012514678292615),(629,999917878962077846),(632,140202229817479),(642,1121515615502409814),(654,4685945929314257821783),(655,52232909922324),(663,42207532655818064223487422742362464392),(664,130857387729111),(676,110621398517228527652814911),(689,9335047913926496256052),(703,4095650118955552137298),(704,936832844864536709),(721,628941247698974383220416757902),(741,1013402835158753301),(743,124804704387204),(747,37782953708079925550268453),(748,3726688205987186515988),(754,9408947486809692717254),(756,262474119405294048980687765580),(761,129757741613220),(763,74357202849376718119764031),(764,1139536614974136489),(767,981900731069595794),(768,140204243214529),(773,131404995559591),(777,140203236311206),(780,138001461330070),(781,15089936610131060293671),(786,1013430876867526816),(787,563000534983155748),(788,98967388422196),(789,1745043),(793,1639370194458083372),(794,1067443828376248418),(802,2039915),(803,1121523314164293729),(804,1135037413527748780),(809,98967388323864),(810,8043730788922128744582),(811,125909249728676),(818,1148557008704381135),(819,9408879933363091505321),(820,77380403053827703516528760),(821,1144045712428351662),(824,1076487319165960318),(826,1482859),(827,16711581748),(830,15089828501747556081668),(838,572007736318550042),(883,1148557009576771804),(890,7305671841799350550630),(897,1144052860663316666),(905,4612235513113438953532),(907,15089914069593136472110),(908,77682818994189795821527122),(909,120960574849177),(910,9445872510601273245915),(911,9076811516241478312086),(913,1153060608667254972),(915,382838957232504857),(919,563017030140862524),(928,1153061708313116862),(929,125355601207437),(949,1751936540138848260),(950,31435797993665150559920133),(951,1769950938648330244),(952,1787965337157812228),(953,1121526064957112516),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,7748447747163028619411),(959,2435051291319650533380),(961,3252489),(962,3318025),(963,3350793),(964,37480611406061045989883948),(965,563017030409134125),(966,3350797),(967,3318031),(968,3350799),(970,3252501),(971,25389877416323669033009156),(972,3350805),(974,999894786331902102),(975,1139540462057037993),(976,1139544861513105613),(977,139103322153165),(978,3219739),(979,122106193817082702546346028),(980,3318043),(983,3219749),(984,3252517),(986,1108012517094187174),(988,3252519),(990,3350823),(991,1769972931565568044),(992,123706333732928),(993,1783483730447679532),(994,1801471740275482642),(995,1819512527466643500),(996,1842030525603495980),(998,140203706294494),(999,1769946542883889170),(1000,1819486138784964626),(1001,14352044320389790793794),(1002,14499618272979467206722),(1003,14794766178158820032578),(1007,3350845),(1008,1126003273486450751),(1010,8389484597),(1012,1842007436194955310),(1013,16980222145),(1014,1117016417612955768),(1015,68726724976693),(1016,3318085),(1019,3252551),(1020,3318087),(1022,14942340130748496445506),(1023,2150158273189152981948456065581074),(1024,14610298737421724516418),(1025,222855202075917003446466691076),(1026,218259904036963),(1027,216060880781411),(1030,468430990323638319),(1031,88860512349193672690352134),(1032,3318097),(1033,1153060608197492941),(1034,14563614787),(1035,3318109),(1036,19949416080169151068422148),(1037,51683154124822),(1038,3318111),(1040,140204243140801),(1042,3910998008641085620268),(1043,80273342496875),(1044,92368775725188),(1045,37782953708079374922121269),(1046,1026900988382969956),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1052,9335151509363718848605),(1058,1143994578694602878),(1061,963850593599782998),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1065,810728206269186100),(1070,140202498285781),(1076,123708347064473),(1080,548888),(1084,1121517267924459668),(1085,876596),(1092,108307734503444),(1096,1121518367436087446),(1097,5704802357),(1098,140204712976574),(1099,114905475432480),(1100,33249297426094277352079406),(1101,125908847091925),(1102,1148541614803321039),(1103,122609573044256),(1104,127008962699433),(1105,88255274419400942188396548),(1106,544992186539229222),(1107,544996034964398118),(1108,544992186538844167),(1112,2150098844208105591415719610859524),(1119,1117016417478754424),(1125,1117012568181407864),(1132,4612122903329531928601),(1137,1031441426616098952),(1144,8302034753247149424800),(1149,127008761233574),(1151,127008761233577),(1153,1002751381052680664796064972806),(1155,17282012711237326575327518455906025508),(1157,9445746397716005191887),(1159,2515281263158676100723159224303636),(1160,1121527164602957921),(1162,1116972980930379896),(1164,140203236155558),(1166,140203236540585),(1172,123709958054101),(1180,14905541226988472623148),(1187,140199880671404),(1193,563017029469773901),(1198,1031445275444158597),(1205,1148548762702717104),(1207,554003234286264358),(1211,463924093772251215),(1212,1139548160517644476),(1213,69827377741886),(1214,51682885672982),(1215,68726255427661),(1216,968388282382753937),(1217,9408812373322977894598),(1218,563003286044123168),(1219,140203236565161),(1220,37480611406061045989883941),(1221,130857387319462),(1222,1153061708313116883),(1223,1013432525396541492),(1224,51682885394454),(1225,7674638263316085088398),(1226,1747442840008957956),(1227,1148557009912430812),(1228,1116991674909917249),(1229,50583374045204),(1230,9408839395470833500310),(1231,1148536666665402521),(1232,846776246486589580),(1233,84122774044758),(1234,123709488226454),(1235,118211795656837),(1236,118761216049287),(1237,1067469668241670228),(1238,9445872512251077689564),(1239,12953575596),(1240,495453140528439366),(1241,977380083239649332),(1242,977386680309416000),(1243,119305065365528),(1244,29139474219027),(1245,9298023808193998979227),(1246,572010484829167686),(1247,139104932790487),(1248,1153058410315129045),(1249,1148541614803321025),(1250,7932847631706153353351),(1251,54432134520902),(1252,1139544861513105604),(1253,10201071640),(1254,524312),(1255,1017919075747807296),(1256,1108012517094514854),(1257,1040450275608510614),(1258,1108009217821393049),(1259,118210855846020),(1260,9003024536647971258573),(1261,47834460618772),(1262,69827377872958),(1263,391830761445163027),(1264,122060287959175),(1265,9408979022453115945148),(1266,8486529217774857560160),(1267,1035953269896061033),(1268,855768601864618126),(1269,990910679573176468),(1270,69826371084375),(1271,14631444613),(1272,1099004218327990381),(1273,139104663568468),(1274,98966314680372),(1275,1040424432454123652),(1276,262470492037476332793191841836),(1277,1148557008570138820),(1278,140203773083820),(1279,9445872513898734330044),(1280,1040424431178752087),(1281,1013431426019229760),(1282,139104127238318),(1284,972861642219094152),(1285,84122639433780),(1286,1139529467276443796),(1287,118761551667348),(1288,12080848948),(1289,1253428),(1290,8412688191692588777604),(1291,1253483),(1292,1153060607593390268),(1293,140754468577468),(1294,1108004270019068039),(1295,9224371956932157210771),(1296,115458788458643),(1298,130857387475110),(1299,130857387475113),(1300,92369245610068),(1301,1013428677844189334),(1302,69825498669118),(1303,9335052421375286984858),(1304,69827377725500),(1305,46733808001044),(1306,1148541614534819993),(1307,1144045712428294318),(1308,1153052360450875589),(1309,2150185501824687082370019671310342),(1310,1126021967399051411),(1311,32989308690452),(1312,123709555261636),(1314,38387896237737305700835372),(1315,65289225819766613115871252),(1316,1031448573777313925),(1317,1139534415548506272),(1318,74357940935341590908985522),(1319,45633759518740),(1320,274854729019115366590001463342),(1321,21103644618587364169443821749264351238),(1322,9445881522749001547998),(1323,1031441426616230041),(1324,906210496653136089734894305340),(1325,423386199231766535),(1326,140204511707358),(1327,62871374171527409349951513),(1328,563007134804353069),(1329,572010484829143110),(1330,436899746759057425),(1331,16980336855),(1332,140752992198832),(1333,69218234859624297375694901),(1334,16980091054),(1335,67792777977970753722514664202713972768),(1336,1139534415213011077),(1337,73753182891143736221933650),(1338,69827377856604),(1339,436900847075991577),(1341,140204444541154),(1342,140753461969069),(1343,1153058410315284693),(1344,140754200477909),(1345,9445868003702574022860),(1346,140204578291884),(1347,562985691106377760),(1348,1153045214430666945),(1349,454899300049461268),(1350,414377898519330836),(1351,1148554259388268664),(1352,9445868003702573760684),(1353,1013430876934627488),(1354,999903581619511438),(1356,292763115857379348),(1357,563017029805252677),(1358,81919790981188),(1359,1153058410180960469),(1360,7674777876554405118097),(1362,4612100396326712680473),(1363,58035080926042198874169369),(1364,563009333223923732),(1365,563007134804615245),(1366,12685058222),(1367,4612122914324849532953),(1368,1126021967399051474),(1369,140202498285778),(1370,936845489248239752),(1371,382835108740366361),(1372,8117414157133347430533),(1373,1126004373065261234),(1374,1013422079700615318),(1375,69825297104947),(1376,4685909891720541315093),(1377,3136216737647807332357),(1378,140753327726768),(1379,4612122915425703338009),(1380,74356280566222827522080855),(1381,127006479278144),(1382,1031448024491663570),(1383,999893686014886033),(1384,314470321470415540720478142508),(1385,139100973138107),(1386,9003033546046249164948),(1387,563000534983155732),(1388,563003284902903825),(1389,1144031964371361887),(1390,9224480056518695886995),(1391,17114833127),(1392,1148553160883421371),(1393,113260906021007),(1394,990912327162527892),(1395,999887088206897294),(1396,1010191112170186332089059213378),(1397,83018967040070),(1398,136903761657952),(1399,1819488887564034066),(1400,468430992672546863),(1401,972891881875906693),(1402,9002984003701568995476),(1403,96218610139281),(1404,74357239914028594649227462),(1405,4612109407376003186714),(1406,118761685827731),(1407,1148555359034204353),(1408,9445881521099733999806),(1409,495453140528439334),(1410,69825095983126),(1411,9445872495206566863053),(1412,9445746396616225038496),(1413,9445872500154570481824),(1414,9445746394417134698656),(1415,9445746394417134690464),(1416,9445746394416664912032),(1417,1071953480082833553),(1418,1139548161390158012),(1419,1108012517093662791),(1420,1153060609606852796),(1421,1108012517093875847),(1422,77077212192565436357984391),(1423,140753462108336),(1425,123709689569413),(1426,936845490254913671),(1427,140753327890608),(1428,1040450275138142343),(1430,8301827554674377588872),(1431,999919526551486614),(1433,1071978770998018193),(1435,123709555261576),(1436,9224493560170953719986),(1437,134155788370125),(1438,1108016365720871110),(1439,1040455223477338247),(1440,122106193731489567527501856),(1441,9445881521099733975212),(1442,37782916828106975730901013),(1443,32039670540121858879045636),(1444,382843355748802580),(1445,9334975842585475760268),(1446,9261373529272213880982),(1448,7933045805483725848723),(1449,968371786755506323),(1450,3173137230899041058820),(1451,88520819679252),(1452,53332421550148),(1453,572010485097603104),(1455,140754603188429),(1456,37480611392548597437677612),(1457,139101174464657),(1458,120960709206197),(1459,2576168108166656024956687278940204),(1460,1139529467276443853),(1461,1117015317564457080),(1462,981897982156210240),(1463,1144034165945630846),(1464,936845490254913669),(1465,140204712902849),(1466,77380587570814082820317360),(1467,140203773141168),(1468,8043699247229109936261),(1469,1153060608197492910),(1470,9371914346387263750270),(1471,563003285440167968),(1472,16912310332),(1473,76473745668179320697684136),(1474,8389484636),(1475,972895730905170070),(1476,68725651243067),(1477,9150521906049252991096),(1478,1117010915222388856),(1479,69827176046639),(1480,123709890871443),(1481,69825296998447),(1482,81915763957768),(1483,1098981675319459988),(1484,37480722203628425615786028),(1485,110621398422651286210592814),(1486,32039854998555396720312336),(1487,127008492937429),(1488,9408979014198187532320),(1489,140204712960213),(1490,1108007568553975958),(1491,1148557009711120606),(1492,1098999269652897942),(1493,1148557008100319422),(1496,1135025313731870844),(1497,563000535318634528),(1498,68725181653069),(1499,68725651284027),(1500,468430992672219143),(1502,544994935452770340),(1503,262473817100029646078455365636),(1504,936857587298918535),(1505,3837386691975785865248),(1506,9445701345220748083264),(1508,1153061707843240112),(1509,486445941273698372),(1510,184724061036560),(1511,168797668150216573936684183442075429158916),(1512,1031441426750316692),(1513,8523702366),(1514,69825297129531),(1515,436884902144081945),(1516,141295700901952),(1517,3837386693624248025165),(1518,1153058409308528856),(1519,140203236540631),(1520,972895731307823239),(1521,108864805675144),(1522,572024229395554336),(1523,414377896640176147),(1524,572025876515348512),(1525,108312969494662),(1526,1026940575633997924),(1527,9371981942711529709673),(1528,1148555359436914878),(1529,127008023158934),(1531,9003002017000365523125),(1533,1108003718585270438),(1534,572024229395554366),(1535,69826370846779),(1536,1139532216055480488),(1537,1103503969262198971),(1538,981902929958592644),(1539,136348636741648),(1540,572024227247915055),(1541,269902968788186869195566759980),(1542,33551602663459632861003820),(1544,77077323039681759478480920),(1545,1148553160413692070),(1546,9408956501705730130040),(1547,15503999151),(1548,17114833125),(1549,981902380337037398),(1551,140203236507863),(1552,9408947493957323702462),(1553,118761685926023),(1554,68726725025851),(1555,21103644601263457654040081686669410348),(1556,50583642480708),(1557,9335151509363248971948),(1558,1148553159809441964),(1560,1153027620231151761),(1561,139102718173331),(1562,1040450275608494216),(1563,136354073288824),(1564,113809185407112),(1565,140204712960181),(1566,38388006931716396070641746),(1567,53332488609824),(1569,981897982156251301),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,135255434059942),(1573,15503335559),(1574,9076820523440733208726),(1575,125908511531215),(1576,9445872502352050094257),(1577,563003286044188704),(1578,118207567528083),(1579,135255434215631),(1580,8523395679381877997718),(1581,972891882479747205),(1582,1108004270019068111),(1583,8412688191693260423366),(1584,103912238317660),(1585,77380587629368027217887400),(1586,1153061709319676109),(1587,936844940499099788),(1588,1153061709319626945),(1589,140204444647640),(1590,114905475416096),(1591,31435871794158843363450912),(1592,123708212846745),(1593,1468220762757849127),(1594,4021840609817492029444),(1595,269901155104287026273338302525),(1596,8523206479812238172212),(1597,468430992672694351),(1600,999893686014918806),(1601,1765480330611507246),(1602,1148547662855405744),(1603,15089733919008555704326),(1604,130300517253180),(1605,8412683654553561759844),(1606,468430992873914404),(1607,1148553160413692102),(1608,454914145603756037),(1609,563017030878896181),(1610,135805055565988),(1611,572013783364026447),(1612,1153045214162182304),(1613,1035950524204638342),(1614,9187451443338951557268),(1615,756688859836784772),(1616,17114833085),(1617,9335178535360133865692),(1618,122601385640006),(1619,1153060609606852828),(1620,92369379704964),(1621,1153047412648550576),(1622,1108012517094375559),(1623,7181320242),(1624,7932856640555279499396),(1625,9076798002144061571225),(1627,16980287681),(1628,950343643813716100),(1629,6198795139783477764230),(1630,3689691126247949647876),(1631,9003002020299101733012),(1632,92369245610118),(1633,15053034108739421585474),(1634,1121526065091354820),(1635,11275526276),(1636,9335065929424920166576),(1637,99517077823622),(1638,140204712829121),(1640,20605244974835051226356791550004461634),(1641,14228660308),(1642,8486529173794392449040),(1643,563003285842878496),(1644,136904298971296),(1645,1153045214564901024),(1646,3689691127350883926025),(1647,1116972981131706488),(1648,12953485364),(1649,123314344747336099095494722),(1650,123315119627687931564097602),(1651,9003002018649834406021),(1652,9187469459386929922181),(1653,37480611406062145702838309),(1654,1153060608197492955),(1655,1153045214564942039),(1656,252569087675446006927650267140),(1657,120960776315013),(1659,626471413061253009550160543838),(1661,15369609380),(1662,8486529193585601749044),(1663,140203236540623),(1664,1153061709118496990),(1665,140202162692249),(1666,130857387704535),(1667,1153061707440578750),(1668,1031443076219551892),(1669,8449559153044570308740),(1670,139104932913377),(1671,140754602811582),(1672,454892702778163205),(1674,123709958095064),(1675,1148541614467727510),(1676,127008962683044),(1677,129757741752484),(1678,9335065929974743187604),(1679,116004785676310),(1680,436900846203306001),(1681,9076770979996205965462),(1683,1153058410180960472),(1684,9445872513349314060436),(1685,9002984002601856114836),(1686,1153045214430666912),(1687,9445746397716005126337),(1688,1121518367436087431),(1689,8191327264457945718919),(1690,139103590695076),(1691,1153058410315161816),(1692,1153045214564942040),(1695,1144007222540894260),(1696,122601385541654),(1697,9408956494009484279928),(1698,1153052360450580625),(1699,139102651064525),(1700,118761148940424),(1701,1035953266741813315),(1702,9335065932723052249140),(1703,15101255815),(1704,8302034753247350726816),(1705,31435797993671748502102033),(1707,77380661308244735987212496),(1708,9003002018649833898131),(1709,9445804952206936891567),(1710,69825498636355),(1711,1099005318040944804),(1712,8117540287062857785477),(1713,1153061706366836926),(1714,972891882010255513),(1715,75566940623003356736667826),(1716,130857387614374),(1717,8302034753247350751385),(1718,1153045214430691536),(1719,1013431976714764496),(1720,1013431976446263501),(1721,9224385468831423414426),(1722,562985691106394148),(1723,923334691372802184),(1724,2990417),(1725,140754602811568),(1726,140751381332143),(1727,1153060608197271740),(1728,140204712845487),(1729,9335151498367663227076),(1730,122602056712224),(1731,1153060606586691772),(1732,129757741613093),(1734,1108005919353659542),(1735,15503843494),(1736,118761014722696),(1737,9076798003793396162710),(1738,47833453633555),(1739,123709555245192),(1740,123156644495424),(1741,968378385436033174),(1742,140204712960220),(1743,1648386740299874343),(1744,140204713083100),(1745,1153045214564942032),(1747,9335178535360133562461),(1749,8412399899736201928725),(1750,548928),(1751,140199679279254),(1752,1067421839351357493),(1753,8744783630414852522182),(1754,981901280825409620),(1755,140199880695953),(1757,127007754363015),(1758,47834460635158),(1759,123709823844559),(1760,1148548762367180998),(1761,9408965511654300860594),(1762,73753182891143742128226472),(1763,1153045214564942037),(1764,10847153946333888954374),(1765,127008962560169),(1766,139104060408001),(1767,15089819494550180372486),(1768,563003285440069692),(1769,981897982155882520),(1770,123709689569415),(1771,2576128491667288936085707345477676),(1772,77380587633871626241040558),(1773,563017029805056045),(1774,2535563673064706809012201162506256),(1775,563000534513369133),(1776,139103120875733),(1778,436900846270357521),(1779,631424986976139899957829845014),(1780,9445746396616225063105),(1781,114362498449417),(1782,125908511531156),(1783,15101239489),(1784,1107989973079081011),(1785,631423777755100336306609701014),(1786,572025879535558743),(1787,563003285574426644),(1788,110016861820443817507520556),(1789,9076811516241478566038),(1790,1013431976379072662),(1791,3468379737510098706453),(1792,1031445275242807444),(1793,4612122914324513988628),(1794,127005539819670),(1795,76771438557433324471173196),(1796,9003002017000365596820),(1797,1153058410315161825),(1798,563003285440184340),(1799,125909249466501),(1800,15033172032),(1801,1144045712428376238),(1802,139103590686896),(1803,9445877009802451091630),(1804,1031441426616467592),(1805,262472305979671137239970709570),(1806,4564091872698032134110991810199698),(1807,9445746396616225054880),(1808,8412526029114077519893),(1809,1139532215585603648),(1811,4685909894469454929945),(1812,563009331411722260),(1813,563017029335531597),(1815,110016824845891427021455428),(1817,436884902143983641),(1818,123708347285657),(1819,563017029805154349),(1820,292766964148019217),(1821,382838957635182617),(1822,117270416639039205540323372),(1823,1022438075987951764),(1824,310765968152494085),(1825,959359089606967428),(1826,4686035998007666155573),(1827,138549807513624),(1830,102266125492391),(1831,17614096561584327188230061121174118446),(1832,130857387729065),(1833,76775497444674020832575662),(1834,130855843766437),(1835,3910970977696532979718),(1837,572010485164728352),(1839,1008926177124515936),(1840,140754468847821),(1841,262470492037476332790507159556),(1842,1139532215585275928),(1843,122060287959187),(1844,1148555359906676908),(1845,119687567288493311217205314),(1846,1648378493358686257),(1847,3763487110841554223108),(1849,32038674276312695781498884),(1850,68726725238869),(1851,262474421489161483201370275844),(1852,382835107062530056),(1853,990912325283381388),(1855,1153060608197533870),(1856,140754603163873),(1857,549493036447842323),(1858,121502545084448),(1859,65289336752464527927345286),(1860,9445746397715535364256),(1861,999917878962077849),(1862,7674566190327676338309),(1863,75264118741675602070536359),(1864,7305658333200229924999),(1865,69827377856572),(1866,121501739794500),(1867,68725584339012),(1868,572025878663045180),(1870,21104030009139818081447655068085469228),(1871,14315051716762860142596),(1872,572010485164728400),(1874,135254830145749),(1875,68723436593188),(1876,572024229798355023),(1877,8486475169086804394118),(1878,32947139744644019507281964),(1879,68726724984891),(1880,140203236565158),(1881,17114833121),(1882,139649319157784),(1883,1012666085185398941849200246788),(1884,127004733988935),(1885,69825297096763),(1886,14905261974123822055442),(1887,2150158270771006118239079124811820),(1888,441403896880578610),(1889,569517103277352646072343863432),(1890,572025878461669447),(1891,572025877991931983),(1892,569517103277352646072947966097),(1894,140203236565190),(1895,129757741351045),(1896,1567320846489067599),(1897,1139531663681945745),(1899,68725584339004),(1900,17114325164),(1901,119688268305299409180672066),(1902,139103590449316),(1903,68726725247027),(1904,981899631423553588),(1907,141304223498304),(1908,1153061709118423233),(1909,129757741392005),(1910,1157564204535513140),(1911,122106193749526506361020460),(1912,1319609671501783044),(1913,141304223744096),(1914,1099008066954502340),(1915,981897982156111924),(1916,123155436830816),(1917,1076480171736342663),(1918,8191286718314249896081),(1919,1135026966690889852),(1920,3837386691973973352455),(1922,1035947774888738918),(1923,2535563671855448907461402672087084),(1924,9445881521098727366875),(1925,1139531116745236676),(1926,140202632290473),(1928,1099004218327802020),(1929,9113637413006729183379),(1930,1099004218327802025),(1931,125907236135081),(1932,1153061708849987756),(1933,140754602934444),(1934,119860593524904),(1935,1026887242675462247),(1936,139103590523025),(1937,15089819494548301324294),(1938,10847153946333888954391),(1939,1071986467646316713),(1940,3579091739246523310141),(1941,14905446628856040955950),(1942,563009333223759925),(1943,9445872510600199282862),(1944,67623992074276),(1945,8264952076524132671509),(1946,140754602811585),(1950,1139544861982810300),(1951,6494042131851214160008),(1952,140202699489448),(1953,16912449560),(1954,144128933447737351),(1955,1153060609204125870),(1956,88255274473445787856699396),(1957,12483698857),(1958,837762450564874376),(1959,37480611550193828399530053),(1961,10847153946334090280966),(1962,123615875086315979421130761),(1963,139649319157824),(1964,17047232638),(1965,17046683712),(1967,436884899660726280),(1970,382835107532316694),(1971,73752592523239503688810644),(1973,127005137092758),(1974,936862535100989575),(1979,77379554472072916193575072),(1982,9224227824150016016556),(1985,3874271165776117669908),(1990,16644579448),(1992,247613700556247612757293187076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcee46b8c9311dd 0xdbe1a7856d0e71 0x2cf2202c1331349 0x1d9c69745d58cb6) (w 0x1fce09984ea8f37 0x24dc36f81330e3d 0xf1427e8b368e3f 0x7bc0fc895b0c12)) (q (w 0x22f438f82db041a 0x188c0998735069e 0xb5436f86210c3e 0x83649b858d126e) (w 0x25441e28c4d1a69 0x81c4ad86150c12 0x187c0f781f9028a 0x2d520a2c6df0c42))) (q (q (w 0xb1434b801f0932 0xfc0a28d9b0546 0x324c09e814312d2 0x187417288ef033e) (w 0x1cd41a7890d0c42 0x249c073861f0c46 0x4cc2b686df174a 0x221c46b8729043e)) (q (w 0x8344a28675117a 0x51649b82d5142e 0x2592106ca4f096d 0x16f20a2c1450c8a) (w 0x16f216ac5870a96 0x271a22dc59108b6 0x324a304cc7b0886 0x153469c46218dd6)))) (q (q (q (w 0x239403988e68c8b 0x17602e82da8ceb 0x160c3b084fd0c89 0x23340be88ce8e3f) (w 0x259e03988b2921b 0x161477449c782fa 0x1c7c17288b4940f 0x285e1748f8c8e3f)) (q (w 0x1c7c50b82e5138d 0x334c0398a168e3f 0x301457e839c938f 0x8cc5388d471846) (w 0x22d438f84a109ea 0x242a119c9c71166 0xb94119490b8b12 0x271e0be88b48467))) (q (q (w 0x13ca119c2e50466 0xdd43e04a178266 0x13f45874a2385ca 0x288c5858f1d1487) (w 0x13f4172871f0ec2 0x2902119c2330e3f 0x5c008839d180a 0x22ca3b0c4fd002a)) (q (w 0x5f46da49c7938e 0x1a644d64a239836 0x293e2c18644935b 0x2d322f2c6d70bc9) (w 0x2d5c4d24a718d46 0x154c42e4a799486 0x4d4096839c90bb 0xbec75c84dc952f))))) (q (q (q (q (w 0x50400e813c9547 0xcac1918dd6803b 0x2ecc5db87c2961f 0x2cae1db8a5e9643) (w 0x123c598c29b0179 0x4cc1048d9a966b 0xfc5df420986ce 0x2cde648813d0286)) (q (w 0x102a59ec07f10b1 0x389c2118b4d8a72 0xd5c3758be50aea 0x67c3e487bf0fc6) (w 0xfc0108b4686af 0x4f40a184bb096e 0x1040218606968f 0x2e725a7c8a90282))) (q (q (w 0xacc5a84b578506 0x2c4734b518952 0x2eb62b682fa96bb 0x2ebe0978129105d) (w 0x7243478db10be5 0x2eee19482c70586 0x10b6206842d1ca5 0x2efe0be80731241)) (q (w 0x243646780731219 0x386a5e3c7631a4d 0x1d2458c4bf58856 0x157c6a84bf98dee) (w 0x307622389f8981f 0x1b5c23084671be5 0x126425b4c2f832a 0x2c22626c0e11883)))) (q (q (q (w 0x1a2c7544b098aae 0x31fe622893898fb 0x180a65ac5650e35 0x2c32639c60518e6) (w 0x152c2df4b0d836e 0x334e0d58624999f 0x1ddc24d857914b5 0x38c07380dd0a8a)) (q (w 0x10409f4a5b902e 0x33e60998ace99eb 0x28ae27f81211455 0xe841cf850309dd) (w 0x167c2794d138dbe 0x1bd637a88289a4b 0x268a50bc56d142d 0x1dda4d1cd1309a6))) (q (q (w 0x2fca689c0df01ca 0x14d45fb4d2f8266 0xaac6e14bf78d96 0x1bfc21b8dc09a73) (w 0x340432c86ab0dfa 0x1b2c65f44378ea6 0x34ee01683f4997f 0xe023b7c0dd0edd)) (q (w 0x39ca1c0c5c915e2 0xdfc18689070476 0xc0048381070a 0xc73940098b92) (w 0x2bc4637430d8612 0x1c242f149078b92 0x8d44838b61061a 0x32bc29080090612)))))) (q (q (q (q (q (w 0x4f406e80c50d2e 0x1b405b40098b92 0xc2648389f880db 0x25ca186c19f1a7d) (w 0xf6c2ea452185da 0x9241298e168bab 0x148446247098456 0x2d860db8c988a43)) (q (w 0x2df2637c0391ac1 0x3dc4224b7d8256 0xd427b84a11846 0x4269ec92f1bda) (w 0x2be269fc5650aa6 0x211257cc6db07b6 0x13b41eb86a901b2 0x3546292852909d6))) (q (q (w 0x274c4b18bef1919 0xe944ac84a10392 0x34f427b803916fa 0x13225bec521125e) (w 0x50c08680db1aa2 0x2dbc4a6819d0282 0xfc423b848b0902 0x28dc72a4d518942)) (q (w 0x1b2c07c4d558456 0xf9c6aa81ed01f3 0x21bc4228d5107aa 0x20c0408071111e) (w 0x35462508061005a 0x7b438482e50ed1 0x1c26370884501f2 0x3c2c384855318dd)))) (q (q (q (w 0xf541eb848116de 0xfdc1fd8d97079e 0x23145be84a11aa2 0x13dc49785211a7a) (w 0x8fc1c24709925e 0x3540b74b7d848e 0x2ba42d640d5819e 0x3e625280f895d3)) (q (w 0xa1a637c2df11bd 0x1ddc3e581111e8a 0xdfc13087c70f7e 0x14647034d3d870a) (w 0x4e44c884e1088e 0x38c69e8d51833e 0xa9c15282c70c4e 0x25b44628c6f0652))) (q (q (w 0x1cc4ba81c91236 0x18bc34a88f7127e 0x24bc03989750c62 0x14847ac8709127e) (w 0x354634a8d509aab 0xe141bf82610451 0x189c2158d5116fa 0x237c19482a5058e)) (q (w 0x35544ac88c503b6 0x1cc4ba81c912da 0x23dc384893f125e 0x23126a8c5211eb2) (w 0x324c6aac8df05be 0x1cc4ba868f1aa2 0x23dc384893f125e 0x35526a8c5211eb2))))) (q (q (q (q (w 0x25d40e48d511aea 0x24fc7ac88f700e6 0x148649785210e12 0x3ad212ac1a504a9) (w 0x5e2290c8c50a42 0x364a384c1711376 0x17744ac49bb8b06 0x276c1d282c71776)) (q (w 0xca407389730016 0x355635d8d5e9aa3 0x132a6b0c3d51481 0x9b47484d8b8aa6) (w 0x14be04c85a30a5e 0x26fa478c55b11e1 0x8ec1634da58a02 0x1d4c5e44da9847a))) (q (q (w 0x14fc5da85b09793 0x2b163208ac49b73 0x13ba6e0c06f10a5 0x604467411b8236) (w 0xf3c0084dc387aa 0x378e5338c05980a 0x5226f9c54b1ded 0x30142774e0781f6)) (q (w 0x12846a38ba50b2e 0x29fe3ac8a7e9c2f 0x319a70bc1331c2d 0x3bdc712c08f0912) (w 0x2afa716c1a70cc6 0x121477b4e318b52 0x8f41bf447b88f6 0x19fc147866a847b)))) (q (q (q (w 0x2f861ef8be09c93 0x2a7a725c50118d5 0x39243444a9f8d7a 0xcfc32e8a909c93) (w 0x67442c4a91866a 0xbec58b84dc9cb3 0x32ae2408caa962f 0x3146147833718a1)) (q (w 0x36272ec15102dd 0xec477b4e71856a 0x128457c8d6104f2 0x313c4ec8df295f3) (w 0x2be467e86c71136 0x175227ac4f50942 0x18e477a45d58db6 0x12042a98ef695f3))) (q (q (w 0x50a6f9c89b189e 0x21d442c8e73833a 0xfec52b80610102 0xedc6f680db1be6) (w 0x6740a04a579156 0x20c040887510b2 0x274c0868c3500c2 0x165c77b4ded8942)) (q (w 0x2e7c6f6848108ae 0x13dc52b8cfd1156 0x295c27a88d094af 0x295e140868289eb) (w 0x37b609986df09e5 0x67443a85031d15 0x32ce36f8cb29be7 0x39f609981a90321))))))) (q (q (q (q (q (q (w 0x31b6468853518d9 0x31b443a819f0c51 0x32ca314c8ab11a2 0x1240754c6d8a06) (w 0x3ae26e897d004e 0x123c42c8a6513e9 0x14d4468862908d6 0x11d42a78ef68c53)) (q (w 0x237a314c629085e 0x30b24fac91d1402 0x26344c14a658db2 0x50a22cc45908aa) (w 0x8e03280ad0046 0x1b4427c84a109d1 0x260e31d8ef4815b 0x204a4c6c56d1d15))) (q (q (w 0x33f41e78ef71a9a 0x1d746b083f1149e 0x236c486848b09fa 0x299c48648138cee) (w 0x2ac2748c67711b6 0x37ca74dc5af0ada 0xcdc6bf4df38b2e 0x7d453643378ebe)) (q (w 0x24341ea88ab0db6 0x7d633b88db19fa 0x129c37c8df31d35 0x18a424789ef10b2) (w 0xfe450a88d108d6 0x13d428188690106 0x33f448683d51156 0x3a6a6f9c67711b6)))) (q (q (q (w 0x11dc77b84a70df2 0x243423586290902 0x1c8274dc67711b6 0x1ab4390c7250cda) (w 0x3a8e34f86b11a0a 0x1c8403d843307e9 0x315c68288531dee 0x1ac425484a71b76)) (q (w 0x1b6c45586ad0d3e 0x236c4868cfd07aa 0x285c2d64d058cee 0x67c33b88db121a) (w 0x1aac3908a24942f 0x14d447f869d03f2 0x67c74d8d05142e 0x7d41ea86db1156))) (q (q (w 0x33f44868df310ea 0x317a50bc67711b6 0x122c27e88131b0e 0x7d450b88d11dda) (w 0x243467e83d509ea 0x3bda0fac67711b6 0x1e7c31e881394ce 0x231c14e875f14d2)) (q (w 0x33f448688ab03ea 0x3a6a3cfc67711b6 0x21d43cf848f1cb2 0xa7466488d11be6) (w 0x22ac27a81f5118e 0x236c67e890d07aa 0x33b477b41f58cee 0x32ac344862908ee))))) (q (q (q (q (w 0x3bda27ac1f50c6e 0x120423b879f9d22 0x81c10989c4942f 0x1ac42548d3510a6) (w 0x18dc77581331bda 0x7d433b88db121a 0x3bdc23184671156 0x285c3418e91180a)) (q (w 0x236c48681f50c6e 0x9ec5fd4ced8cee 0x1acc2e6866b04ee 0x33b420687a10d4a) (w 0x13d43a48a170d06 0x24340fa86370d82 0x3bda0fac67711b6 0x293a27ac5970b3a))) (q (q (w 0x24344688eed09fa 0x214a50bc67711b6 0xac41044ced8256 0x22ac104c2951e96) (w 0x19dc46d890d03ea 0x236c104890c83eb 0x1d7c62842098cee 0x226c627856298a3)) (q (w 0x158e33b88db121a 0x1c62104c2091155 0x1cc444c86910b8e 0x16c42d686890886) (w 0x7d426985350c52 0x82470a88d10c6e 0x228446a8563119a 0x1c6633b88db121a)))) (q (q (q (w 0x1bec30c85f91c99 0x1b0438c87250d56 0x4cc455834f0c6e 0xe0c18f88df06a6) (w 0x234448683851742 0x19dc46d82091c2a 0x26047908de28bf3 0x67c42c8875091e)) (q (w 0x19dc46d890d0342 0x1bee1048e1511a2 0x28dc09081a504f9 0x16b4235856d0d06) (w 0x19dc46d890d0b62 0x12041d98af284fb 0x299c12a8c0510a6 0x24341eb85030ada))) (q (q (w 0x31ea38cc67711b6 0x16bc5c98e4f18fa 0x14d429e871917aa 0x23241ea88d504fa) (w 0x237c5ad890d11ae 0x1bec2fc81f51742 0x236c1048e1511a2 0x18dc2b188cd0cee)) (q (w 0xfe42368b3c84fb 0x16bc5c9846b1c9e 0x9f44c68bd50846 0x243446b88c90a06) (w 0x2e8446f8b5b0bf2 0x82470a88d10df6 0x19dc46d8563119a 0x2164790881284fb)))))) (q (q (q (q (q (w 0x2e4c727843f08da 0x23245ea84230b5e 0x2d6c2fc890d11ae 0x234437d8ba111be) (w 0x158c46682091c2a 0x37b238cc67711b6 0x9c1ca48998926 0x12d425b84211143)) (q (w 0x15b446b85a71132 0x39041ca49818aee 0x38b47694af38966 0x19dc46d890d14ce) (w 0xa0c77789f8967b 0x2cf43414b93850a 0x36c5c98859091e 0x235c46488990972))) (q (q (w 0x226633b88db121a 0x192c34184811dc1 0x31145338af31132 0x260474285b10a7a) (w 0x2d6c48688d71192 0x15dc2b6867711b6 0x171c3258c729133 0x301424087a10d06)) (q (w 0x14f462387f714ce 0x243426988d71192 0x370c46a85770d82 0x237c43a87191132) (w 0x1bec2fc81f51742 0x236c1048e1511a2 0x18dc2b188cd0cee 0x29ca4c0c27d0ba2)))) (q (q (q (w 0x192c30186910b8e 0x26042d8846b0d06 0x22641e28dc311aa 0x237c13e88750e32) (w 0x7d437d85f91742 0x234431b86c10ba2 0x158c46682091c2a 0x3bdc314871c84fb)) (q (w 0xcdc65586891afa 0x82413e88c70ebe 0x2faa104c6c10c6e 0x17bc2f8812b0262) (w 0x12d445084b684fb 0x12e0258e56866f 0x158e040808f1569 0x10f22fcc0791971))) (q (q (w 0x1bee1da86298122 0x309c72782350709 0x16bc46f853717aa 0x2942b6859f0b5a) (w 0x26c45e1860704ce 0x232431288d10342 0xf3c1e281f511ae 0x234c1ea88d50b92)) (q (w 0x233420f88590412 0x4ac3f588c71a8e 0x15a437d8853029e 0x299c60284810c7a) (w 0x19dc46d890d07ae 0x1f546138c82814b 0x2e9a133c5ad0a6e 0xeac5e547198dae))))) (q (q (q (q (w 0x2d6c6238b990ee2 0x99c2b6871911be 0x2f0c483864b1aa6 0x234443a8b4f1362) (w 0x2940cc81ab034a 0x231c37d8853017e 0x351c3f58569119a 0x301420f84810c7a)) (q (w 0x7d446b88c914ce 0x23542e483d7078a 0x19dc46d890d07aa 0x216410488d30e0a) (w 0x13f46a685ba814b 0x24344688eed0916 0x3512133c67711b6 0x18d410b471d891e))) (q (q (w 0x22ac14f80810d06 0x26c4303864b03de 0x23542e483c503ea 0x19dc46d890d07aa) (w 0x294247820911a6 0x10342c68266814b 0x19dc46d890d11a2 0x242c2ac8c5e84cf)) (q (w 0x29410482671dee 0x13f4776848b142e 0x19dc46d890d11a2 0x1c8c6018a0484cf) (w 0x286c77b85551e8e 0x2eac38c827b14da 0x1d2433b88db121a 0x243446f859f11be)))) (q (q (q (w 0x263231ac67711b6 0x278467648998a06 0x38bc25c490b89d6 0x1c479183f5074a) (w 0x12a46f64981807a 0x226443a898110a6 0x15c42bb883f0816 0x235c464856d188a)) (q (w 0x99c05288d3121a 0x19dc46d820903ea 0x2e6c11a483f8e0a 0x393a44cc3330432) (w 0x210c44c83850506 0x1f4c3ea8b9d0fb2 0x158a3ecc5af17aa 0x1f642368859053e))) (q (q (w 0x21d40cf8b5b0b5e 0x120420f88d71192 0x158c2818d648ac7 0x22ac2b486fb107e) (w 0x120431e8d47119a 0x234c0fa890d083e 0x1c1433b88db0412 0x1e7c31a8267014a)) (q (w 0x158c3f588c68ac7 0x19dc46d890d1026 0x18d632f87188ac7 0x236c48680a51bd9) (w 0x26bc7be479f8cee 0x3cbc31f869b0d42 0x1f66536875f1b9a 0x236c2b1859d1219)))))))) (q (q (q (q (q (q (q (w 0x16743cf48138cee 0x158c33b88db121a 0x20fe6688bca8f3f 0x214c03d83f5074a) (w 0x1f4c205883b1302 0x22662e488d71192 0x3143e7880b1799 0x16ac25b819d0616)) (q (w 0x15c45168b5b0d2e 0x22aa185c6f10a6e 0x237c5ed830b1132 0x2940fa88130c6a) (w 0x12a42498477087e 0x99c48684a1119a 0x1724382867711b6 0x158c3588c5711aa))) (q (q (w 0x824469879f0d4e 0x166c38c430b90ea 0x2d6441f46358cbe 0x140c2fc83f3074a) (w 0x23542e48bdb0616 0x12a42508c57119a 0x1e7c35384930d62 0x99c2b1843f08ee)) (q (w 0x7d410488d3014a 0x19dc46d890d1192 0x152439b40a58e0a 0x82603480b683eb) (w 0x33e2133c19f0709 0x107417d430b834e 0x25ec51883030e1a 0xf4c70c441d8dd6)))) (q (q (q (w 0x15bc19b454980e2 0x3aec6fc4337892a 0x131a2b1c6eb043a 0x1a6427a83b10aca) (w 0x13dc1eb84ef09d6 0x237238cc1310942 0x282c504479f814a 0x61e08281868f9f)) (q (w 0x33c1cf48138e32 0x2b60568d311122 0x3bda41fc56509e9 0x4c467648998aae) (w 0x5660ac8b529303 0x13d641f89eb09e9 0x301427685291e25 0xee4429890b1302))) (q (q (w 0x14a627a84a10e32 0x1a6427683b91301 0x13d425085290996 0x1a6409984ec8a53) (w 0x13d42508529099a 0x14a65788734899b 0x13b426483bf1301 0x133469584f50d32)) (q (w 0x133626685650942 0x3aec4fc832b06a9 0x1bac39b82fb04d6 0x2c2227ac7fd0fce) (w 0x154c55847198ece 0x131c01b85328fcf 0x133640984cc806f 0xcd2409c5531cf5))))) (q (q (q (q (w 0xb442f7483f98ce 0x133627b84cc9217 0x27e24c0c6fd1479 0x26365e5890716fa) (w 0x3192502ca610611 0x9ec52a4a098e92 0x282e37b873f1bb2 0x13e467480ad10f1)) (q (w 0x81c6cd40ad8942 0x27f47344a179db2 0x22662a5889893fb 0x29561dc8a9717e5) (w 0x3d2a3b7c0e30edd 0x1cee343873b0dfe 0xff2304c4410c11 0x5021fec30f0496))) (q (q (w 0x1a646094a61821a 0x120c0364a738d3a 0xb6c571818c80db 0x3c92241c2b102a2) (w 0x2ac627184dd0d22 0x2ad654985871dfd 0x22e1df808b0879 0xefe48b807311f1)) (q (w 0x2b8e36e83d91959 0x1df2526c4ab1499 0x9ec16d477d85ae 0x89636e81ff044a) (w 0x2bce22f8b3b002d 0x12ac36485cd11f6 0x10d462b8016967b 0xb245c9c5f50be2)))) (q (q (q (w 0x1b242e686dd01ae 0x12ac25484a50d5a 0xb4c59e860e81af 0x35e2e686dd01ae) (w 0x1c0447d8af30c1d 0x173415580d70d6e 0x2e4a164c6c90dba 0x1c04164877d0596)) (q (w 0x1b7406b86b70632 0x35e36482ab0b9a 0x89411b82cb1e21 0x35c36482ab019e) (w 0x95c16742c98b9a 0xb2e36481e10be2 0xb2c11b81290449 0xaac2e680d70592))) (q (q (w 0x8962e68ae281af 0x35c11289f71051 0x32b206bc5cd1c1e 0xea112c6dd07be) (w 0x1b7426c41038206 0xb2e03988b48593 0x22ca18cc3bd0bdd 0x233a1dec8b50016)) (q (w 0xf7e46688db0016 0x24ea18cc6c70631 0x10f2255c92b02fa 0x14ec57d44d98062) (w 0xaac17f46b7892e 0x7e4551477d85b6 0x137417d85fd110a 0x346a47dc00b092a)))))) (q (q (q (q (q (w 0x242e1db86c71216 0x1cda4fbc23f06f9 0x20ec3e989dd089a 0x1bac4fb8aa38c66) (w 0x14ec44388930652 0x1c441948e930a86 0x29424fbc3290dd6 0x1cd4131844d0a32)) (q (w 0x1c145c0837d0e6e 0x28c43758c930856 0x155c78e437d8652 0x1ac464e4af38a96) (w 0x19cc042802b1222 0x142c1f883f7091e 0x1b1c1db8982810b 0x2bee1d88d909307))) (q (q (w 0x1c54130842513f1 0x2ecc5db838506fe 0x1aac37f8666967b 0x22946cf89b08ccf) (w 0x25ec13582fa8dff 0x2e4e3a68c689703 0x24a25ccc7551e69 0x41c0c349298b1a)) (q (w 0x56615a8158830f 0x1e820dcc1b91571 0x141c4ec47a18d82 0x281e37e8a0693b3) (w 0x46a55cc75b1a51 0x13f46b0411b8952 0x29fe35c8a7e9737 0x2fea22cc59b08b1)))) (q (q (q (w 0x128c3f34ba78dbe 0x2fee3af8d7e8fcf 0x1802601c6bb18c5 0x168461746018db2) (w 0x30be1ae8e7c9827 0x2b3a606c61f1819 0x1ae45c14acf834e 0x10b621a842c9707)) (q (w 0x2d5a21ac0dd1371 0x2c82111ce4f0446 0x18545a749b9970a 0x13d65e984f49643) (w 0x27aa59ecb851679 0x18544ab4b4f81ee 0x33746de4b5792c2 0x125425b8427027e))) (q (q (w 0x111c1ca4bd393b6 0x36f45e9897d0006 0x223407388dc97a7 0x22264448bba98c7) (w 0x29ac7964c6581ce 0x12ce19483a50966 0xe944ed85cb1b79 0x172e4348c71078a)) (q (w 0x145c535c57b0fa9 0x1bac6e988fb12a6 0x372c446888707a2 0x185c41b817d05d6) (w 0x2c43885fb0ba2 0x33fc6084c6999f6 0x31a4175888f086e 0x29aa608c5cd19f6))))) (q (q (q (q (w 0x221c37588fb12a6 0x21c40be888d111e 0x29ac2bc88fa94d7 0x5f42e5888d111e) (w 0x2f241028eb094d7 0x20dc2458c1114d6 0x17ec2e8800b0c2e 0x25d46a88f56840b)) (q (w 0x1b840be898711be 0x1a5a535c20501ae 0x36f41a7810d1be2 0x304624a86eb13ba) (w 0xe940868f171ed5 0xf140fc89db1b7a 0x192c6088c631b96 0x7e436e8e51078a))) (q (q (w 0x81409b8a6b1b96 0x185c41b880701ae 0x17ec2e8800b02fa 0x18e426c8cfa840b) (w 0x5f410288c289b3 0x12dc5c288a0900f 0x20d430b4837896a 0x187419d46178fa6)) (q (w 0x16f440a86170677 0x20dc29a879b0356 0x2c5c2b685790af6 0x1b7440386eb12a6) (w 0x122c005849501ae 0x185e2e685fb0ba2 0x15e441b85350f35 0x2be2403c4950ada)))) (q (q (q (w 0xe544ed48358766 0x2962450c003018a 0x1f14182caef060a 0x201442186971142) (w 0x20043eb87d50ffa 0x87e10f85e88f8b 0x30a2535c5111ad5 0x14ec76b8e7518ee)) (q (w 0x3b32577c49507fe 0x5c00a8011073e 0x33fc4624af996de 0x185c10285cd15f2) (w 0x1b242af84d895f3 0x122c57c83b3106a 0x1bf47844af9840a 0xacc0aa4b178ea6))) (q (q (w 0x6ec2c385bc82ab 0x153c2c38da2970b 0x2be458b88c49823 0x29aa102c2050c2e) (w 0x170230bc5350ada 0x22b41c181991d2a 0xa5412485f3074a 0x3b6431d8b270502)) (q (w 0x1bf42c2873f069e 0x2be63a986d9140e 0x4340aa4c698916 0x39dc01e8dbd0836) (w 0x102c07480e11b9e 0x36c16f8ec710ea 0x221c37589db12a6 0x21c428b8495111e))))))) (q (q (q (q (q (q (w 0x3d0c1d283bb05d6 0x31de0be849518d2 0x23ec1a7856d165d 0xb7c4e6887513ee) (w 0x1c4094841a91f7 0x36f41e283f500f6 0x31c444788fb021a 0x174424581ab18ee)) (q (w 0x5f47a1849518d2 0x20dc29a8b8491f7 0x1bac28889531d8e 0x122c47d88c510e6) (w 0x125463485170ba2 0x29aa47dc17d1e86 0x185c41b4a6b8a6a 0x1bac4a98ec7043e))) (q (q (w 0x3d0c47d888512c6 0x122c24a817d18d2 0x23ee28b82050ba2 0x3194450830503e1) (w 0x201442188ed0d2e 0x20043ea87fd100e 0x254c763821f0816 0x256c48489630dd6)) (q (w 0x8142e8848b092a 0x38f20f8c8fb0a2e 0x187c3e98ad1161e 0x20546b743058c9e) (w 0x1ff418287a6961f 0xa7c57b8e52860b 0x3b3a3d3c2df10b2 0x215c5678cc703ca)))) (q (q (q (w 0x2df40cc87a71156 0xcac71c8e930c5a 0x319443d83050472 0x3b1c37589530ba2) (w 0x32023d3c56d092a 0xe945e98f17021a 0xb7c46380e70972 0x23bc0d588ad02a6)) (q (w 0x15b44038b0f0f4e 0x7c420b82050916 0x3b1c41b853511f6 0x174428b86eb12a6) (w 0x15fc17d487b892a 0x1254005887b0aff 0x354463741f183e2 0x2e1617288f710f7))) (q (q (w 0x231447d8c698dc2 0x18ec79341f183e2 0xdb61b683670cd6 0x20cc03d83bb07e9) (w 0x644097812907c2 0x161c0d5815306da 0x5f426981f11186 0x2be420b82050916)) (q (w 0x3c620f8c48b092a 0x197c77f83b31e2e 0x32aa1b6c6d90e76 0x163c77f8cfb041e) (w 0xdb6245875306da 0x318a28ec5790a39 0x325c487473b85be 0x25d4175851d0e76))))) (q (q (q (q (w 0x7c424a85a506da 0x2584461891712d2 0xdb60be800b040a 0x38e228ec29f1541) (w 0x33ec78e48fb8656 0x2c9c32f82950492 0x3c6c245863b14fa 0x21ee370887a921f)) (q (w 0x2c9a550cc6906d9 0x223a57cc63b052a 0x243a550c8c51542 0x243e0f88aa10b26) (w 0x2314447887b11ed 0xdb448787530ece 0xcac71c885890f7 0x6ac3d383050a3a))) (q (q (w 0x8142458c651192 0x1bac4a98ec70e52 0x15fc16f85d115de 0x2c24a836d10f6) (w 0x53c2078b6c8f4f 0x6443ce80a3013e 0x43400d8367032a 0xe945e983951e2e)) (q (w 0x231c0d580e713b6 0x254c76381f10f4e 0xb7c19d85d115de 0xdb42bf856d0dd6) (w 0x1e9e43d800b092a 0x35d46de8693008d 0x3a407082430792 0x222464987311b9e)))) (q (q (q (w 0x21dc43a830513ee 0x15b4587840b0f4e 0x20dc29a848b0afe 0x174457789531d8e) (w 0x125400582df0676 0x11e1b6887b0dd6 0x22144768c6511a9 0xdb410282df008e)) (q (w 0x242463287c4808f 0x1744577895b110a 0x125476386eb12a6 0x794044810281c3) (w 0x2b3c66383bb00ee 0x8e41958e3910ae 0x15b463283051156 0x15fc43988bd115e))) (q (q (w 0x2c02388ad01c2 0x1bac4a98ec7040a 0x12542e8887b15de 0x15fc10f404786da) (w 0x254c7638047100e 0x21ec39486eb15de 0x174424584950016 0x14d444e404786da)) (q (w 0xe941d984b51e3a 0xf144348e35118a 0x7c424a84dd0afe 0x2c023851106da) (w 0x11c2458a6a80ef 0x28d446240e18ada 0x10fc41b8e2b0dd6 0x38d46cb806f07c2)))))) (q (q (q (q (q (w 0x38425a83a518e2 0x12542698aef00ee 0xdb410285d10916 0x11a03bc0470a22) (w 0x81403b88bb0b96 0x2c17289e6808f 0xe946f54077808e 0x36f41e289db027e)) (q (w 0x66c0408cd481c3 0xf144f38a5f07ea 0xfbc26b81408207 0x10b401941f180c2) (w 0x1d4c14f8af7017a 0x6640cd85c119aa 0x102a019c9e70916 0x10c7918e6f1e3e))) (q (q (w 0x150c0f880330282 0xe9425a85350a76 0x38407280df0206 0x25f41cb84470ada) (w 0x122c24a84af1b7a 0x11c5ab807706c6 0x102a019c00b02fa 0x43c33e8819195e)) (q (w 0x188c1138c930222 0x40e33e840b0c3a 0x66c66a829f1d91 0xe9401081430356) (w 0x122c26980e513b6 0x11c03b836313ce 0x176c61441f18016 0x2c29d8e7515de)))) (q (q (q (w 0x12dc16f8e20840b 0x89e4f3854312fe 0x1ba467e8db10d11 0x3c6c74082df052a) (w 0x3b1c5f787530b26 0xcc0f882270206 0x279c2458495026e 0x1dc1b182051a96)) (q (w 0x2c0be804716ae 0x137430b84b48067 0x21a463883c5074a 0x122c24a80330626) (w 0xce005804713ce 0xdf464986311271 0xb7c43a40778dd6 0x15b43cd887700ee))) (q (q (w 0x125476385e90ffa 0x21c401985fb0916 0x220c4bf8205110e 0x172c0be888d008e) (w 0x164c21b41f18a6a 0x89c0f8888e844f 0x223c61e85cb0066 0x172c4468883044e)) (q (w 0x11c005849502fa 0x30f441b41f18066 0x6c42de8535044f 0x3b1c4a9821f0ada) (w 0x125400582050dd6 0x144401985fb0916 0x32942dd43058e52 0x19fc6d98439078a))))) (q (q (q (q (w 0x231432c87531506 0x21cc28888c3060a 0x12540be84af03e2 0x7c601980470916) (w 0x19c2182ca391505 0xc541c8436d9822 0x8dc0df8a9102ea 0xdb4320843b0872)) (q (w 0xa743448b1f0cba 0xcc023848b02fa 0x1e6c29a8c3c837f 0x254c10f856d100e) (w 0x230c10286eb1d8e 0x12540be800b05ca 0x1ca401985fb0916 0x324c19187d0862b))) (q (q (w 0x3af21b6c6eb1d26 0x18cc11f8243075a 0x1a5c450836d0e16 0x1f4c3fe88051076) (w 0x89c47589511db6 0x81476386eb12a6 0x3821b6c00b092a 0x31675e80c50192)) (q (w 0x1834044814f073d 0x332c2e3817902e6 0x215c0628c4b0d2e 0x39b418f83830336) (w 0x24e44ee8a590c96 0x1dc45586dd0f16 0x1f543fe81ab1086 0x2c3c1b688bd115a)))) (q (q (q (w 0x87c2b682270a6a 0x8143758ec712a6 0x2c24a817d1186 0xcc2fd80470916) (w 0x32618a872903e2 0x40c6de83c511fd 0x171c2e989db01ca 0x12544bf8ec70d2e)) (q (w 0x2772081c6eb0016 0x1dc49c80c51cda 0x8143ea87fd1086 0x1e2c4bf84951d8e) (w 0xb7c19d40778dd6 0x17ec375810300ee 0xeac4ed4077840a 0x316088867d1e46))) (q (q (w 0x38407382df118d 0x1dc477840b018a 0x87c29a856d161e 0x8147638c3d12fe) (w 0x17ec245800b092a 0xc5439481f10066 0x146455f40778192 0x8e42a38ab71272)) (q (w 0x3dac3bb881f11ba 0x43c08880c505be 0xeac2ee83a7021a 0x12544ed80e1096e) (w 0x2c0fc891712d2 0x1dc47a873b02fa 0xcc245817d0b4a 0x32418a81f1026e))))))))) (q (q (q (q (q (q (q (q (w 0x255c482836c80ef 0x11c0be831500ee 0x11e0f880330bf6 0x1aac542826d0c1d) (w 0x164c68040778daa 0x19643a98bc900ee 0x6fa062c0330916 0x237c6a888f70ece)) (q (w 0x314462897505be 0x11c0f8817d0dc2 0x23145c28974818b 0x11c0f8817d0dc2) (w 0x19643a98a7c808f 0x122c01980c5008e 0x102c2bc81f48067 0x1d82023cce51092))) (q (q (w 0x2e6c2ea82790766 0x1bb428c8710818b 0x3860be89228193 0x40e04986410879) (w 0x23cc472803311cd 0x1b6c2e689d0837f 0x1b6047806c843f 0x26bc19a808d02e9)) (q (w 0x3dc6ac436d86c2 0x5f40398924872f 0x387c14885be875b 0x257c3ad85090ac2) (w 0x24d40be8925075a 0x10b623a8f048523 0x2c1c14885b70c8a 0xeb44af85090eb6)))) (q (q (q (w 0xa4649a817d124a 0x59458a86a31501 0x15843ad82910b8a 0x24941d6895f0a12) (w 0x257c55c893502fa 0x24d40be83ad124a 0x16f221bc58d0523 0x15840d58a67085a)) (q (w 0x160c782442d8522 0x10b6148842d0b12 0x10b421b81ab181d 0x10b427e8290885b) (w 0x10b62238ec48523 0x10de222844305f5 0x366a21dcf15046d 0xac421d44d7826a))) (q (q (w 0x29b44bc443b8d66 0x14464b388c28a13 0x13ac52e860b1b5d 0x31b428186ad0d6a) (w 0x333a28cc59f023e 0xbb4461453b8b0e 0x1e603c8e068a8f 0x10ce1f8843318bd)) (q (w 0x30122c4c55b19e5 0x54c6b945c1981e 0x128c2a58acc8b97 0x17760ce886c8ba7) (w 0x5d40c785250ad5 0x151c01989708ad7 0x1dc4735844e8c2f 0x44403080210a7a))))) (q (q (q (q (w 0x4f40a184b7021e 0x245c4b489db074a 0x12bc09b8515092a 0x113e30b894b09a6) (w 0x1242208537179d 0x108c2d7897d0b5a 0x125448b896909ba 0x190607286171296)) (q (w 0x19f475b8cf10281 0x15cc2b7821b092a 0x113c07280df0c82 0x252c24a891712d2) (w 0xb94461421b8c2e 0x86c0cf844f91ea 0x230c72386171296 0x1bf42cc873e8437))) (q (q (w 0x182c5e082028c2f 0x230c176821a8c17 0x129c2cb8dec8437 0x19162a98e008c83) (w 0x2f2a338c5a10a5d 0x1af4635473b8c2a 0x1d6e46688db1366 0x26323d3c4cd1199)) (q (w 0x2b644698cfd074a 0x36540338b2b14be 0x50400e80ef000a 0x2edc46688d7027a) (w 0x16b4221856f08d6 0x17ec0cf85b11192 0x26c23c3c7990f0e 0x10ec32588d319fa)))) (q (q (q (w 0x36bc30c86a10e8a 0x18ac1b8885303ee 0x19f426d801b0db2 0x1f2412e8787021a) (w 0x2ecc45588cd11ae 0x23242d6856d176e 0x14723c3c5fb033e 0x2b6477b8859034e)) (q (w 0x1aac4fa4799883e 0x38cc46a834f17e2 0x1e6420582230f0e 0x110c2b7846b10ba) (w 0x2edc2d685b10ada 0x23340cf88c911ae 0x1e1e3d388cf1156 0x7e448c8ac90c25))) (q (q (w 0x7dc6d747998db2 0x1b1c429810d0876 0x1dec469801b003a 0x1e6446a82b9114e) (w 0xd3c132826b0c56 0x88c4fc8e3304ba 0xaf40cf88c911ae 0x44440788d48877)) (q (w 0x18b46058141190a 0x127c1c28eaf0152 0xc0411083231e96 0x169c5ce88fb0876) (w 0x1ca445587bd033e 0x232429c87fd108e 0x27f2180c8d70a82 0x186442c82b10526)))))) (q (q (q (q (q (w 0x214c0fb80231b5e 0x44433e82690036 0x4341b887911192 0x102c2d4856d0ca6) (w 0x232446b85390ae6 0x29446e862b0a82 0xa4e46684cd119e 0x70c75788a71815)) (q (w 0xddc14187c9093e 0x19c47d8087015e 0x74077800504d2 0x1ca41498141027a) (w 0x1ee43ca87830b52 0x102c3c687911cd6 0x14e42b987fd108e 0x21d446b85411192))) (q (q (w 0x15b478688c705d6 0x1334467875b1156 0x1605288dd119a 0x123c0d3827f11a5) (w 0x97c42c88a70102 0xc8c4fc828304c6 0xe0c1bf82810656 0x1d6c46488d7000a)) (q (w 0x15cc2d485410a72 0x13344678f0d118e 0x2374455856d119a 0x2fc2002c5fb014a) (w 0xdc446a891d0d56 0x16455856d000a 0x232446b83010815 0x29446e85410a72)))) (q (q (q (w 0x21e23584cd119e 0x33f431c810d1215 0xf1c3048ef709c6 0x16bc46a8087087e) (w 0xbac1b888750f32 0x133446788ab10ba 0x3a4a043c75b119a 0x107211ac631046a)) (q (w 0x2e0213fc5750a72 0x2b4429442938aea 0x186c42443018b92 0x107636b8ea486ef) (w 0x1ff442386ff1815 0x186e3a98dc68877 0x2dfa3adc7d31329 0x7f411b478d833e))) (q (q (w 0x4bc1b382db0906 0xa6e14d83c08907 0xfea1e0c1ab1621 0x316a3ccc3bb00f6) (w 0x1fc74347a780f6 0x214a3e2c4eb07ae 0xb432b47d19cce 0xfb2402c6b11a16)) (q (w 0x38dc60543ed8a7e 0x102c3198e74900f 0x2df4749480f9082 0x108c1ab853909ea) (w 0xa4c5f2897b0b5a 0x15d4375819f17d2 0x21a663c88de86af 0xb6a43dc7671511))))) (q (q (q (q (w 0x43445581f91316 0x10b41a7864b09c6 0x237436e897b05f6 0x22262bd81370302) (w 0x1ff420f87e71ded 0x15b417288c71272 0xbec4f687350472 0x1ed4325865b046e)) (q (w 0x1abc35982b11316 0x1bac36e88c911ae 0xcc46681f91112 0x236c09b818111ba) (w 0x124c26347b58cee 0x214c27085070772 0xb6c164810d0252 0xf143258735069e))) (q (q (w 0x233436e88ff0c1e 0x7e433b88db0066 0x74421385e689c3 0x1ec4317801b0e1a) (w 0x1f0c6eb812910a6 0xd441a982db0592 0x1b7446488d7069e 0x23c20e8c6eb0f16)) (q (w 0x1ac40d585cb08f6 0x15b43da84e10d56 0x2224469878b148a 0x19dc46d8033119a) (w 0x237437585fb118e 0x2baa44ec1370302 0xd3c0e882db0d22 0x183c1e2864b0e6a)))) (q (q (q (w 0x291444e869d11fe 0x1b742fd88d30f16 0x23740fc88890dd6 0x231c3da81370302) (w 0x1b1c2e684e083a3 0xcc46686eb03a2 0x236c09b818111ba 0x22ac17287b50cee)) (q (w 0x289c45541d191a2 0x74444c865b07a2 0x236c4688033119a 0x74646f88690cee) (w 0x31621e8c3d5144d 0x2941ea88dd175a 0x7e41e8864b0266 0x22ac46f81d1119e))) (q (q (w 0x36ba0e8c8ab0ca6 0x7e40e882b30252 0x2b8c3598dae87a3 0x138609781d103f2) (w 0x214c0eb807b1e99 0x7e411683d109c2 0xf1427188ce87a3 0x39a4513856d09ce)) (q (w 0xea4204810d0cce 0x7441e88ed903f2 0x74645581d10cb2 0xea609385030f89) (w 0x235c019835711a1 0xf4633b88db1192 0x36e45d98c0b14e9 0x67c29f8b5b1d52))))))) (q (q (q (q (q (q (w 0x1e643e844098dd6 0x163424584fd1a9e 0xf44467840911a2 0x284443a88c911ae) (w 0x2354455861519fa 0x19dc46d80a511ba 0x2be478d43d183a2 0x2d62270c7530b26)) (q (w 0x39418d8e7518ea 0x2ecc2218b47066e 0x314c3c6853f1b72 0x237c27088d1033e) (w 0x29445588dd07a2 0x232446b8cfd0c2a 0x284443a81d111aa 0x17ba19bc67711b6))) (q (q (w 0x3c5c1688a170d42 0x206434b43d18be6 0x235446485c91642 0x138633b88db03a2) (w 0x138446983d11155 0x39d45ac862d074a 0x39406f86ed092e 0x110c5db8b470636)) (q (w 0x314c3c6853f1b72 0x21d446488d7033e 0x4cc46d800b1422 0x167c1b88bab11ba) (w 0x12bc19b83df11be 0x1ab468b43d18cee 0xf4446887531602 0x4cc36f88df06e2)))) (q (q (q (w 0x19dc257833707be 0x12bc6fd83de87a3 0x214a270c8d10cee 0xbfc6a78c050f4e) (w 0x129c23d84a909ca 0x37f433b84af07be 0xdd4468858d09c2 0xf7c09986df1422)) (q (w 0xf7e33b84af066e 0x25fc5f48ea91409 0x67c5ad86eb0812 0x235c71984098f3e) (w 0x23541ef83371192 0xf44508887503a2 0x232446b840888f7 0xf7c19b81d111aa))) (q (q (w 0xcde1e88a1110ea 0x31fa204c6a10e49 0xe143cf8c530656 0xf4446488d7066e) (w 0x284443a83df033e 0x36e43cf433788f6 0x21d41ef819f066e 0x6ac47843379422)) (q (w 0x23744bd856d07a3 0x133433b88db121a 0x1a84081848287bf 0x263c4ec83b100da) (w 0x33cc478845b10a6 0xd3c2ad862b0356 0x2334283848b07be 0x1e46e0447b866e))))) (q (q (q (q (w 0x694466850d0f9e 0xd5c43a84838c56 0x237446788d71192 0xcdc46684cd121a) (w 0x23c2270c67711b6 0x6ac24589d9131e 0x1384468847b0d32 0x162223dc337119a)) (q (w 0x4a442984e58a0e 0x139e19b88cd025e 0xd5c173465388f6 0x237423d865311a2) (w 0x235c26688cf121a 0x233433b88db1192 0x120c46642e7866e 0x11ee43a811f066e))) (q (q (w 0x236c052878711b9 0x234419b88df0cee 0x120c2d380048907 0xcdc17388df08f6) (w 0x21c2d6400591a2 0x234423d819f000a 0x1619b82e711be 0x2cac4698cfd0011)) (q (w 0x217424e8d9513de 0x4f400e88cd01de 0x2633b88db11aa 0x216404e81a71d19) (w 0x1f4c20f8ad91dee 0x2442e879313de 0x233446488d70ae6 0x67c0a0806119ae)))) (q (q (q (w 0x186a004c0a511ba 0xcdc46680878ab6 0x164c00282e711be 0x1600282e711be) (w 0xbfa052c07b05fd 0x19dc052885300e2 0x233400284a506ea 0x2662052ca13066e)) (q (w 0x237a077c6771426 0xb6c1a783df06e2 0x214c6ea80ef03ee 0x128c25286b50d4e) (w 0xcdc46684e7000a 0x341dc8eaa81df 0x74428380a501de 0xcdc46680050942))) (q (q (w 0xfd42408ef6814b 0x128c3568a5d0b42 0x7dc429807b0772 0xcdc4668005094a) (w 0x29446884e111be 0x379c2ba88de81df 0x1a9c08682d909be 0x128446784930d5a)) (q (w 0x234419b88cd000a 0xf1432580ef014a 0x234c67e88a51606 0x7bc0fb88530892) (w 0x129435881d111aa 0x236c19b88cd000a 0x2426f40ef8cee 0x21d4429835711be)))))) (q (q (q (q (q (w 0x235c086811f025e 0x129424981d11192 0x128448688dd119e 0x236c19b88cd000a) (w 0x2605288d10cee 0x242708daf11bd 0x29446880050d6a 0x1c32002c8ab01de)) (q (w 0x262a085ab084a 0x29624780811c31 0x2c92055c75f0155 0x231a077c2a1091e) (w 0x2bfa002c00519c2 0x164c1e841d18dfa 0xb9e27e85c085b3 0x18f439183fd0d09))) (q (q (w 0x340460d85b70b66 0x225458b86590cca 0x109c54d43378dee 0x16142c78c1a86af) (w 0x9e013875a87bf 0x38223dc6590f99 0x47408b40e180e6 0x2fb4338882c822f)) (q (w 0x5440a9814f046e 0x45c0d389e9032a 0x36208ec08f011a 0x8dc41684a30622) (w 0x27404d809917da 0x4bc4164311831a 0x2fb224ec62b0907 0xc42266c85d0b42)))) (q (q (q (w 0x2340448169093a 0x5860478161034e 0x5a62c3859117d9 0x2fb2188c1311915) (w 0x582270c59d0b2e 0x11a20b0c08d06ce 0x9ec02f80b38166 0x540ca83dd04e6)) (q (w 0x5cc41681530262 0x58404481a7049a 0x139e04784e10136 0x139c0b18311031d) (w 0x22404781a709c2 0x12740c743118136 0x22424e44e782c6 0x14602880b28b67))) (q (q (w 0x14402f84550175 0x654139827b04de 0x20b40a980150b66 0x69c273824d02e6) (w 0x26c0b08089011e 0x9bc24e852e80a3 0x2b92059c089034e 0x13c58941738aa6)) (q (w 0x2cc05d40b18162 0x1334188809b0162 0x2fb422b846302d2 0x23c0d3816102e6) (w 0x18ac416405180a2 0x632028c08900a2 0x5441b380b1893a 0x2240468051046e))))) (q (q (q (q (w 0x5840b98bed013a 0x2c2028c08f034e 0x20b404c815f034e 0xd9c044805101ee) (w 0xb747104051811a 0x5f470689568163 0x248c0b48941092a 0x23c270893300a2)) (q (w 0x14449181370162 0x2c420088ea8163 0x24cc0be89570ada 0x23c0b4894109c2) (w 0x3772028c0511246 0x254417080050652 0x255c4a080a7120a 0x29e491893302fa))) (q (q (w 0x4740a780691059 0x13840b481a7031a 0x1444418117011e 0x3c473840698112) (w 0x2fb411b882d0a56 0x27404d80990312 0x220c08b808f011a 0x1a2028c08900a2)) (q (w 0x146046805106ce 0x28f415a816d1575 0x2fb411b882d0e02 0x23404e809b0132) (w 0x1a60288089011e 0x64c0ca814f0905 0x14404481a700d2 0x255a028c08d06ce)))) (q (q (q (w 0x172c2aa8941155e 0x23ac187831702ea 0x1440d389af046e 0x23aa034c18b0136) (w 0x255c4a08aaf06ba 0x3c444185551722 0x3dc49180f5000a 0x25445518c928163)) (q (w 0x23ac5528543120a 0xdb44ac89570dd2 0x2c45598a2f143e 0x2fb428b80690472) (w 0x2741a7814f034e 0x3dc49180d30316 0x3d400280f11106 0x95c1f7843c80d3))) (q (q (w 0xff418780bd046e 0x2e4424381750b7a 0x96c04081ea8163 0xa5c2178439017a) (w 0x26bc1ac836d066a 0x1440d38aaf11d6 0x29b45a540b3800a 0x2c44a080b312ae)) (q (w 0x3d4491888300d2 0x1440d380f701e2 0x62c04d809d029e 0x28c41b8895880d3) (w 0xc7c536853512ae 0x26c034816f02e2 0x1a60a78051034e 0x2e4217845717d9)))))))) (q (q (q (q (q (q (w 0x5bc0b883fd0a4a 0x15ac0be89328163 0x63c028816909c2 0x2ca069c923034e) (w 0x250405c895704de 0x34c2af842f0ad2 0x1440c780b102d6 0x5a2059c923034e)) (q (w 0x1847af8941090e 0xff447580b50172 0x220c059817506da 0x36c07b80f101ea) (w 0x69c034818f0162 0xcd2034c14f00a2 0x4a403440b186c2 0x220c5a880a680d3))) (q (q (w 0x25042b28923155e 0x5ac2928b9117da 0x1404e81910ada 0x26c5368957155a) (w 0x29e0d3814f031a 0xcc4aa82ed1171 0x2abc4a0858d1266 0x3dc07889231106)) (q (w 0x144ab80a702e2 0x63404d8aad14da 0x1440d381290322 0x2fb2053c069029e) (w 0x115c0b88525085e 0x64c0c680b9019e 0x23ac19a809b051a 0x53c02881a7014e)))) (q (q (q (w 0x266c49940a780d2 0x302c21b85aa8167 0x256425b84971552 0x2b5c19680b30b3e) (w 0x107c2b6890512a2 0x15a44ab894117da 0x2745f689231722 0x149400280db01ee)) (q (w 0x5bc0c8818d0a6a 0x29c06a81751342 0x1440d3814f00d2 0x1a640a891280a3) (w 0x17a2053ca5507ed 0x24b2059c5751d8e 0x380a05ac93d0436 0x271c05a40d381ce))) (q (q (w 0x1a2413d8e1281eb 0x18ca08bc3870d02 0x21043d581a308de 0x172a08ec7c90eea) (w 0x1aa45a9415f8b0e 0x4ac07b814f174a 0x5a62ad85be82c3 0x32f20b5c42918e9)) (q (w 0x16546c9416f807a 0x155c4f541898dae 0x64e1e983f0831f 0x1dfa0d1cc3f166d) (w 0x13dc70b41eb803e 0x102c7358d2084b7 0x9ce2ce8dec84df 0x9ee0c884650319))))) (q (q (q (q (w 0x3c6a146c2a71d05 0x1d9c58642978b16 0x2b1215ac4fd0916 0xcc45942e18532) (w 0x22d2188c8b5061f 0x7c443f43178066 0xb9418841f190fa 0x21ea1acc2b50623)) (q (w 0xd661ac836d8aae 0x152c264802b1b2d 0x2d841dc85070022 0x2a321c3c7670a0e) (w 0xcc49743ef81ce 0xe1c188443d927e 0x1e721acc2b506b2 0xe441478299175e))) (q (q (w 0x1e6c29a8711063e 0x6dc1ae8db50b22 0x362214cc7671822 0x118e3168387874a) (w 0xb9437583170531 0x122c11980b5087a 0x306c0198db48533 0xd7c5038d07062f)) (q (w 0x290214cc7670532 0x5400b839d073e 0x1d9c64c443d8a0e 0xa6421e81b70a0e) (w 0x10f42a5887a887b 0xfc214cc3590532 0x4d40968a97073e 0x5c1ce83f0887b)))) (q (q (q (w 0x10f44dd8c05002a 0x10f636f84fd080a 0x26ec60244658916 0x1b7c27e812d15fa) (w 0xd6423282988907 0x392421c8de88533 0xa5c27e840d0916 0x366a14bc76705c2)) (q (w 0x2bf435a839d009e 0xf544e98b9b186a 0x1d9c17089af052e 0x103a14bc4fd0916) (w 0xa5e14b8135025a 0x24920c7c507031d 0xc42170c9350066 0xd6414c829706da))) (q (q (w 0xa6612182c6852f 0x37da188c32d1d26 0x35e431943599582 0x121b6c42508e6) (w 0x158c1aa443985ba 0x127629a8e00890f 0x24d2266cc0509e5 0x2efc49843ad875a)) (q (w 0x96e36f825a89c3 0xd740d48ad30155 0x38607089328157 0x3a72055c3430155) (w 0x20944bd44e78a82 0x38ea295c5750526 0xbb41f5452f8642 0x5a2b5c5cd01ae)))))) (q (q (q (w 0xeec1ce45b3949a 0x18ec31c82370b66 0x305c35d86cf0ad6 0x2b8c2e689110cb6) (w 0x14822b5c6e50b9a 0x33146aa862d0c42 0x2abc2e68a7b0ad6 0xfaa2b5c0d7000a)) (q (w 0x15ac15882370c76 0x17341768c170dca 0xbbc43e43eb81ae 0xbbc6fa888e8ad7) (w 0x173453d89110c96 0xbb41f588728b67 0xfac2d985050a8e 0x189a1f5c54705da))) (q (q (w 0x36c16345058652 0x21f418c84a30996 0xca428285350a7e 0x17c40e480d7000a) (w 0x14b438143198b9a 0xacc2548b3909da 0x22d41128a9717d6 0xc6455785211bea)) (q (w 0x17c46e28039045a 0xbbc5ee866d0ee6 0x196c2a383eb05da 0x1435d86cf14f6) (w 0x1734488864b01ae 0x73 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1474612),(4,563017030140936269),(5,66527433515093),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,17593863946245),(17,2951623180726640427013),(19,262470492258846274375257702421),(23,118761216065669),(24,98967322140813),(25,123703179010133),(27,340322912878049595222113151707324710297734),(28,9298280536465791000641),(34,151043193563002863555249766407),(35,1010197459362812227416389943362),(37,3911029531088892821543),(40,1026901538876981348),(44,9076770979996205637767),(46,9076694405056497369223),(52,16644776003),(54,112710680453255),(57,139102516093015),(59,9408970011955728621740),(60,972865490711134341),(66,42706500256574412438503981769150218337),(67,140202833854677),(69,71334740884036637108084869),(82,1031441425945141393),(83,8523368657785120669832),(85,2072769),(86,1121518367771648213),(88,12953575613),(89,2576175536713881281387383289954380),(90,138552828133500),(91,7674566190327542120583),(96,626468994877572400713565511733),(97,155035032051733),(98,127008962781399),(100,68725852823612),(105,4612122914324513988633),(106,846764701010518156),(107,15504023733),(112,1139536064412590180),(117,232759024658543935502294384661),(119,106113610686599),(121,125908376821907),(122,117661972627580),(124,972894630655205523),(128,120960574496901),(129,990906280989720749),(132,990909030104211589),(137,1099004218328096973),(139,9445877009802451230911),(140,92369245626500),(141,9076770979995400216723),(142,148380726276954465421245002123600931856408),(145,1148557009710751933),(157,936845490791792785),(162,876630),(166,216060075130907),(170,120406590783635),(171,9224371956933029675195),(172,118210050556051),(175,137454054760658),(176,122060220833939),(180,9445746397715736731808),(181,490947339595644932),(183,4981071301650388500484),(185,986405429000274068),(190,16979255381),(191,1004423675800354956),(192,1139537711398584407),(195,117107988676660),(196,1148538315999994006),(199,123709353992340),(201,972891882614456455),(209,262473817284528615862038634516),(220,990895282383364229),(223,9150598488138068787264),(224,32040223829836485148057604),(225,161631296610310),(226,139103322087600),(227,127008023134361),(232,1148541614736203969),(233,1315106069726666756),(234,382843355748802585),(241,1062975419295572101),(244,2515281263461055152098503842873376),(245,2435136860812551987206),(248,8301998720047989596184),(249,4685945929314459148375),(250,13503588686185123004494),(258,563016479982411861),(260,7674566194725924208775),(261,141304223694912),(262,414377898989232148),(266,124809201172684),(269,138546787311701),(271,127008962699430),(273,2150158271677774314969489882955825),(274,127008761372807),(275,2576175536411280860074305299005516),(276,4649056922773817245740),(279,69826370871355),(281,16980385985),(282,4686036001857030864941),(283,12483674284),(286,292768063928246304),(294,990909028627644563),(298,122060555886739),(300,1139534415213011092),(301,16980304085),(307,436884902009765913),(308,1216014784571498502),(311,67798659881706363680014104443079622673),(313,118211594543302),(316,127008694296791),(317,932349587209011350),(318,9003074083391570370711),(319,314474552821496189809985060916),(326,549493036447866899),(328,139103657795686),(329,572025878663061551),(331,15101075577),(332,490925348289355796),(333,12483698833),(340,1751951388109856789),(343,14429888659),(346,15101255873),(348,463922444504342535),(349,136349576364152),(350,51682885181459),(351,1013431976714764433),(356,127006345150599),(357,1139528367764471929),(358,1031445275242340500),(360,1022421580360491158),(362,8302021240249244057760),(364,140202833780944),(368,8486515701484524347494),(371,8302034752147771941024),(377,932354537024651418),(378,9335151509363248554045),(380,1040422781911310423),(381,69827377872990),(382,1148557009576755388),(384,172883715232398104363020297572664717205548),(386,9445868003702574022853),(388,1182081070102621328855738443689696616910258208),(389,122060220498065),(390,76773025112532749274849305),(391,1013426475666186327),(392,572025875709927444),(393,8486529178192438960152),(394,8301904097724489982037),(395,68010121097625910757654649),(397,311992929939422362203222278210),(398,887255859863134228),(410,12953559214),(411,633902378470208089878615564374),(413,864790092891242603),(414,9150544409203177455736),(416,572010484829044787),(419,140204712845493),(427,68727664648261),(428,4686035998007800537113),(429,140200686117036),(433,8486529200182671515712),(435,1564844),(436,314468810091798113996593373205),(437,1148539963320828054),(438,4021840612566875078672),(439,122608365330542),(441,1148555360443424943),(443,13540410107939457957927),(445,572010484829118496),(446,38388006918186353922916405),(448,31435871794158843229233184),(451,129757740572709),(457,80273342496835),(458,32040223973969267557703684),(459,1098999269854716051),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(468,122060220342417),(470,1139537163924217958),(471,1459221259950268420),(478,963886879765110888),(479,558512880086581315),(480,1153045214162190541),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(488,123709958037712),(495,9408852910117939150934),(496,1035945575865442438),(502,563003285574426692),(503,414377898519330841),(510,12819341489),(512,4612122919273994133529),(514,15101255887),(516,9335178530961013309619),(517,15053020595190753755202),(519,112709740839044),(521,140203236368577),(522,113809252466820),(524,1148556458747240655),(525,120406322233476),(526,140202632470741),(529,53332622811168),(534,69827377619015),(537,8412710711890688999622),(538,29139474259987),(539,69827377635407),(540,1581108),(541,1405111662285900627643193701845583060707852332),(542,1013428127618662532),(548,1031448573777354885),(549,4612176961917619044372),(551,16912449600),(552,38387453479846891496267846),(553,1121523315238371524),(556,9445881502405955821775),(557,68010194893606654997430422),(561,125901396811813),(562,123709488201860),(572,119860794556561),(573,140203236532446),(577,123709488201875),(579,60486323928942186048439778347372240942),(590,1031441426750275677),(591,1648386740299874350),(597,1139547059529613432),(598,1148538315932745878),(600,1139531666433941652),(601,69215615241799853479993365),(610,626468994877572400713564594212),(612,990910679573102740),(614,74357129242571351646634134),(616,9261364524272049627284),(619,968378385436033159),(620,69219120677191388044361896),(624,1139533865389334624),(626,15101239429),(627,2576175538225075449395465035399212),(629,999917878962077846),(632,140202229817479),(634,314474552378742799696000467005),(642,563000535318700068),(644,1139548160517644462),(648,756672915240050772),(652,140202162323609),(654,936862533289246865),(655,52232909922324),(656,139649050722388),(660,38387896273771601955930159),(661,314474552821496187609418252332),(663,382841706414252057),(664,130857387729111),(669,9445746396066469290144),(675,16913473660),(676,8449568166842706763911),(689,110016935620930912435929147),(693,136903425425432),(703,38388006931717495716503634),(704,936832844864536709),(708,123709555384453),(721,628941247698974383220416757902),(743,124804704387204),(745,125909182669013),(746,127008962699471),(747,37782953708079925550268453),(748,3726688205987186515988),(750,9297807599672186118169),(754,1148541614467727558),(761,129757741613220),(763,74357202849376718119764031),(764,116008745582729),(767,981900731069595794),(768,17114652865),(772,468430991934496847),(773,72241804161104485893341351),(777,140203236311206),(779,1153061708849963198),(780,138001461330070),(781,1148541614937571541),(786,1013430876867526816),(787,563000534983155748),(788,8707854109071898083461),(789,1745043),(793,1639370194458083372),(794,140204712845519),(800,14698602694),(802,1031444725486993556),(803,1121523314164293729),(804,1135037413527748780),(810,8043730788922128744582),(811,125909249728676),(820,77380403053827703516528760),(821,1144045712428351662),(826,9335016377178527531072),(830,15089828501747556081668),(838,572007736318550042),(859,563001636575420442),(883,1148557009576771804),(890,891792999561855078),(893,1062970472298815621),(895,906210194384796718875747663942),(897,1144052860663316666),(900,623988277804270929959900577932),(905,4612235513113438953532),(907,15089914069593136472110),(908,8302007727800557510816),(909,120960574849177),(910,140753461649553),(911,139103322169537),(912,9335178535360335151292),(913,1153060608667254972),(915,382838957232504857),(919,563017030140862524),(925,544994935452770372),(928,1153061708313116862),(929,125355601207437),(944,1013429777355882700),(949,1751936540138848260),(950,31435797993665150559920133),(951,14499438108649850052614),(952,1787965337157812228),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(958,614092615507860416647996309654),(959,2435051291319650533380),(961,3252489),(962,3318025),(964,37480611406061045989883948),(965,563017030409134125),(966,4612122914325856264217),(967,3318031),(968,3350799),(970,3252501),(971,25389877416323669033009156),(976,139103590695117),(977,139103322153165),(978,3219739),(979,972891882480017541),(980,3318043),(983,3219749),(984,3252517),(988,3252519),(990,3350823),(991,1769972931565568044),(992,123706333732928),(993,1783483730447679532),(995,1819512527466643500),(996,1842030525603495980),(1001,14352044320389790793794),(1002,14499618272979467206722),(1003,14794766178158820032578),(1004,139102986444974),(1007,3350845),(1008,1126003273486450751),(1010,8389484597),(1011,137453853434069),(1012,1842007436194955310),(1013,16980222145),(1014,1117016417612955768),(1015,68726724976693),(1016,3318085),(1017,122060287959238),(1019,3252551),(1020,3318087),(1022,14942340130748496445506),(1023,2150158273189152981948456065581074),(1024,14610298737421724516418),(1025,222855202075917003446466691076),(1026,69218862436280206116585609),(1027,170161456398450072011649760244226828288065),(1030,468430990323638319),(1031,8275532635339926829490472726577196),(1032,3318097),(1033,986405427121127564),(1035,3318109),(1037,51683154124822),(1038,3318111),(1040,140204243140801),(1042,3910998008641085620268),(1043,80273342496875),(1044,92368775725188),(1045,37782953708079374922121269),(1046,1026900988382969956),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1050,134155922612429),(1051,309515236361441714717917298764),(1052,9335151509363718848605),(1055,7674714833305843409036),(1058,1143994578694602878),(1061,963850593599782998),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1070,17114554581),(1080,548888),(1084,1121517267924459668),(1096,1121518367436087446),(1097,5704802357),(1098,140204712976574),(1099,114905475432480),(1101,125908847091925),(1103,122609573044256),(1105,88255274419400942188396548),(1106,544992186539229222),(1107,544996034964398118),(1108,544992186538844167),(1112,2150098844208105591415719610859524),(1119,1117016417478754424),(1125,1117012568181407864),(1132,4612122903329531928601),(1137,1031441426616098952),(1144,1013431976244936864),(1149,562985690569318417),(1153,1002751381052680664796064972806),(1155,3837386693622905561120),(1160,1121527164602957921),(1162,1116972980930379896),(1172,15101255893),(1180,14905541226988472623148),(1187,140199880671404),(1193,563017029469773901),(1198,1031445275444158597),(1205,1148548762702717104),(1207,554003234286264358),(1211,463924093772251215),(1213,69827377741886),(1215,68726255427661),(1216,1148539965535903891),(1217,127008962683053),(1218,563003286044123168),(1219,140203236565161),(1220,37480611406061045989883941),(1224,51682885394454),(1225,7674638263316085088398),(1227,1148557009912430812),(1230,9408839395470833500310),(1231,1148536666665402521),(1233,968358042323173508),(1234,123709488226454),(1235,118211795656837),(1236,118761216049287),(1237,1067469668241670228),(1238,1153060609405583580),(1239,12953575596),(1240,495453140528439366),(1242,977386680309416000),(1243,119305065365528),(1244,14610384306913283522592),(1245,9076811514592278274198),(1246,572010484829167686),(1247,139104932790487),(1248,1153058410315129045),(1249,1148541614803321025),(1250,7932847631706153353351),(1251,139102583947432),(1252,1139544861513105604),(1253,10201071640),(1254,524312),(1255,1017919075747807296),(1257,1040450275608510614),(1258,1108009217821393049),(1259,118210855846020),(1262,69827377872958),(1263,391830761445163027),(1264,122060287959175),(1265,9408979022453115945148),(1266,8486529217774857560160),(1267,1035953269896061033),(1268,855768601864618126),(1270,69826371084375),(1271,14631444613),(1272,1099004218327990381),(1273,139104663568468),(1276,262470492037476332793191841836),(1277,1148557008570138820),(1278,1148555358832640172),(1279,9445872513898734330044),(1280,1040424431178752087),(1281,1013431426019229760),(1284,140204712829133),(1285,77380661434359821083853020),(1286,1139529467276443796),(1287,118761551667348),(1289,1253428),(1290,8412688191692588777604),(1292,1153060607593390268),(1293,140754468577468),(1294,1108004270019068039),(1296,115458788458643),(1297,9335034403677772824780),(1298,130857387475110),(1300,92369245610068),(1301,123709488152729),(1302,69825498669118),(1304,69827377725500),(1305,46733808001044),(1307,1144045712428294318),(1309,2150185501824687082370019671310342),(1311,32989308690452),(1312,123709555261636),(1313,1153045214095073440),(1314,38387896237737305700835372),(1315,65289225819766613115871252),(1316,1031448573777313925),(1317,1139534415548506272),(1319,9445872500154771898583),(1320,274854729019115366590001463342),(1321,21103644618587364169443821749264351238),(1322,127008023158981),(1323,130857723101233),(1325,67294743390343628106073905321132367893),(1326,140204511707358),(1328,83015275585544),(1329,572010484829143110),(1330,140202632290476),(1331,16980336855),(1332,140752992198832),(1334,16980091054),(1335,67792777977970753722514664202713972768),(1336,1130522268155822230),(1337,140204176105638),(1338,69827377856604),(1339,436900847075991577),(1340,9445746393866840514580),(1341,140204444541154),(1342,140753461969069),(1343,139104933036245),(1344,140754200477909),(1345,9445868003702574022860),(1346,140204578291884),(1347,562985691106377760),(1349,454899300049461268),(1351,1148554259388268664),(1353,1013430876934627488),(1354,999903581619511438),(1356,292763115857379348),(1358,81919790981188),(1359,140754200355029),(1362,4612100396326712680473),(1363,58035080926042198874169369),(1364,563009333223923732),(1365,563007134804615245),(1366,12685058222),(1367,4612122914324849532953),(1368,10847153946333620658246),(1369,140202498285778),(1370,623989790105423748993664680060),(1371,382835108740366361),(1374,1013422079700615318),(1377,3136216737647807332357),(1378,140751247114413),(1379,4612122915425703338009),(1381,127006479278144),(1382,1031448024491663570),(1383,122057334636689),(1384,314470321470415540720478142508),(1386,9003033546046249164948),(1387,563000534983155732),(1388,563003284902903825),(1389,1144031964371361887),(1390,9224480056518695886995),(1391,17114833127),(1392,1148553160883421371),(1393,15503999111),(1395,999887088206897294),(1396,8275485590898055752009130818682912),(1398,136903761657952),(1399,563004935110320213),(1400,468430992672546863),(1401,1013431426489106600),(1402,9002984003701568995476),(1403,96218610139281),(1405,118761551667336),(1406,118761685827731),(1410,69825095983126),(1412,9445746394417000456352),(1413,9445872500154570481824),(1420,1153060609606852796),(1421,1108012517093875847),(1422,77077212192565436357984391),(1424,36573806527539157284364295),(1425,123709689569413),(1427,140753327890608),(1428,1040450275138142343),(1430,8301827554674377588872),(1431,999919526551486614),(1432,7674624745369370722440),(1433,1071978770998018193),(1434,779210706197250184),(1435,262473817100029646079260827668),(1437,134155788370125),(1438,2535529008627506978150144409042976),(1439,1040455223477338247),(1440,122106193731489567527501856),(1441,9445881521099733975212),(1442,37782916828106975730901013),(1443,262471096758649569834780794900),(1444,382843355748802580),(1446,1010196854899879905402200621122),(1447,990910679573176467),(1450,3173137230899041058820),(1451,9298194966416557285481),(1453,572010485097603104),(1454,7896071221203576725568),(1455,140754603188429),(1457,139101174464657),(1458,120960709206197),(1459,2576168108166656024956687278940204),(1460,1139529467276443853),(1461,1117015317564457080),(1462,981897982156210240),(1463,1144034165945630846),(1464,936845490254913669),(1465,140204712902849),(1466,77380587570814082820317360),(1467,140203773141168),(1468,8043699247229109936261),(1469,1153060608197492910),(1470,59927746158624),(1471,563003285440167968),(1472,69827377741871),(1473,9335174024613210783912),(1475,972895730905170070),(1476,68725651243067),(1477,9150521906049252991096),(1478,1117010915222388856),(1479,69827176046639),(1481,140204712779969),(1482,81915763957768),(1483,1098981675319459988),(1484,17114456257),(1486,32039854998555396720312336),(1487,127008492937429),(1488,9408979014198187532320),(1489,140204712960213),(1491,118210252128422),(1492,1098999269652897942),(1493,1148557008100319422),(1496,1135025313731870844),(1497,563000535318634528),(1498,68725181653069),(1499,68725651284027),(1500,468430992672219143),(1501,8449491560009778503700),(1502,544994935452770340),(1503,1139533859148005463),(1505,3837386691975785865248),(1506,9445701345220748083264),(1507,1121530463137833176),(1508,1148544913673683120),(1509,486445941273698372),(1510,184724061036560),(1511,168797668150216573936684183442075429158916),(1512,1031441426750316692),(1514,69825297129531),(1515,436884902144081945),(1516,141295700901952),(1517,3837386693624248025165),(1519,140203236540631),(1520,1040450275608535175),(1521,108864805675144),(1522,572024229395554336),(1523,414377896640176147),(1524,572025876515348512),(1525,108312969494662),(1528,1148555359436914878),(1529,127008023158934),(1530,269902968640626434002379194434),(1531,959382182505652317),(1532,140204712960188),(1533,139103590424764),(1534,572024229395554366),(1535,69826370846779),(1536,1139532216055480488),(1537,9445872513349582553256),(1538,119861197504711),(1539,136348636741648),(1540,572024227247915055),(1541,269902968788186869195566759980),(1542,4095636594410358423596),(1543,1013431976446238880),(1544,140752589643984),(1545,9408807865323961450646),(1546,9408956501705730130040),(1548,17114833125),(1550,2150170653798176453410861072367660),(1551,140203236507863),(1552,9408947493957323702462),(1553,118761685926023),(1554,68726725025851),(1555,21103644601263457654040081686669410348),(1556,50583642480708),(1557,9335151509363248971948),(1558,1148553159809441964),(1559,122060220670106),(1560,1153027620231151761),(1561,139102718173331),(1562,1040450275608494216),(1563,136354073288824),(1564,113809185407112),(1565,140204712960181),(1568,50583239294995),(1569,981897982156251301),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,135255434059942),(1573,15503335559),(1574,50583239565331),(1575,125908511531215),(1576,139103590424753),(1577,563003286044188704),(1578,118207567528083),(1579,135255434215631),(1580,8523395679381877997718),(1582,1108004270019068111),(1583,8412688191693260423366),(1584,103912238317660),(1585,9297969744653746610197),(1587,936844940499099788),(1589,140204444647640),(1590,122060220809369),(1593,98531513050719486512644174),(1594,4021840609817492029444),(1597,468430992672694351),(1603,15089733919008555704326),(1604,130300517253180),(1606,468430992873914404),(1607,1148553160413692102),(1608,454914145603756037),(1609,563017030878896181),(1610,135805055565988),(1613,1035950524204638342),(1615,756688859836784772),(1616,17114833085),(1617,9335178535360133865692),(1619,1153060609606852828),(1620,92369379704964),(1624,7932856640555279499396),(1625,999917878962176153),(1626,117111747281049),(1627,16980287681),(1629,6198795139783477764230),(1631,8117553797861740028052),(1632,92369245610118),(1633,15053034108739421585474),(1635,11275526276),(1636,9335065929424920166576),(1637,99517077823622),(1638,140204712829121),(1641,123709823836368),(1643,563003285842878496),(1644,136904298971296),(1645,1153045214564901024),(1647,1116972981131706488),(1649,123314344747336099095494722),(1651,9003002018649834406021),(1652,9187469459386929922181),(1653,37480611406062145702838309),(1655,1153045214564942039),(1657,120960776315013),(1658,175654130839355399),(1659,626471413061253009550160543838),(1661,15369609380),(1665,140202162692249),(1667,1153061707440578750),(1668,1031443076219551892),(1669,8449559153044570308740),(1670,139104932913377),(1671,140754602811582),(1672,454892702778163205),(1673,14942245541958624911366),(1674,123709958095064),(1676,127008962683044),(1677,129757741752484),(1678,9335065929974743187604),(1679,116004785676310),(1680,436900846203306001),(1681,9076770979996205965462),(1682,9408947481311798935702),(1683,1153058410180960472),(1685,9002984002601856114836),(1686,1153045214430666912),(1687,15503909077),(1689,8191327264457945718919),(1690,139103590695076),(1691,1153058410315161816),(1692,9408965511654300860597),(1693,936857587298902149),(1694,144294180267732053650733324577071138226180),(1695,121510330744965),(1696,122601385541654),(1697,9408956494009484279928),(1699,139102651064525),(1700,118761148940424),(1703,15101255815),(1707,77380661308244735987212496),(1709,9445804952206936891567),(1710,69825498636355),(1711,1099005318040944804),(1713,1153061706366836926),(1715,75566940623003356736667826),(1716,130857387614374),(1718,1153045214430691536),(1719,1013431976714764496),(1720,1013431976446263501),(1722,562985691106394148),(1723,923334691372802184),(1725,140754602811568),(1726,140751381332143),(1728,140204712845487),(1729,9335151498367663227076),(1730,122602056712224),(1733,9002997515050207035540),(1734,1108005919353659542),(1735,15503843494),(1737,9076798003793396162710),(1738,47833453633555),(1739,123709555245192),(1740,123156644495424),(1741,968378385436033174),(1742,140204712960220),(1744,140204713083100),(1746,16980582615),(1747,9335178535360133562461),(1748,29140346839060),(1749,8412399899736201928725),(1750,548928),(1751,140199679279254),(1754,981901280825409620),(1755,140199880695953),(1756,563003285440143392),(1759,123709823844559),(1762,73753182891143742128226472),(1764,10847153946333888954374),(1765,127008962560169),(1766,139104060408001),(1768,563003285440069692),(1769,981897982155882520),(1770,123709689569415),(1771,2576128491667288936085707345477676),(1773,563017029805056045),(1775,563000534513369133),(1776,139103120875733),(1778,436900846270357521),(1780,9445746396616225063105),(1782,122060220809414),(1783,15101239489),(1786,572025879535558743),(1787,563003285574426644),(1791,3468379737510098706453),(1792,1031445275242807444),(1794,127005539819670),(1796,9003002017000365596820),(1797,1153058410315161825),(1798,563003285440184340),(1799,125909249466501),(1800,15033172032),(1802,139103590686896),(1805,262472305979671137239970709570),(1806,4564091872698032134110991810199698),(1809,1139532215585603648),(1810,112711687209105),(1811,4685909894469454929945),(1812,563009331411722260),(1813,563017029335531597),(1816,4685909895017532907553),(1817,436884902143983641),(1820,292766964148019217),(1821,382838957635182617),(1823,1022438075987951764),(1825,959359089606967428),(1826,4686035998007666155573),(1829,140204444647639),(1834,130855843766437),(1835,3910970977696532979718),(1837,572010485164728352),(1838,846779545021481100),(1839,1008926177124515936),(1840,140754468847821),(1841,262470492037476332790507159556),(1842,1139532215585275928),(1843,122060287959187),(1844,1148555359906676908),(1845,119687567288493311217205314),(1846,1648378493358686257),(1849,436862909092601864),(1850,68726725238869),(1851,262474421489161483201370275844),(1852,382835107062530056),(1855,1153060608197533870),(1860,9445746397715535364256),(1861,999917878962077849),(1863,75264118741675602070536359),(1865,69827377856572),(1867,68725584339012),(1868,572025878663045180),(1871,14315051716762860142596),(1872,572010485164728400),(1873,9335092953771664892092),(1875,68723436593188),(1876,572024229798355023),(1878,32947139744644019507281964),(1879,68726724984891),(1880,140203236565158),(1881,17114833121),(1883,1012666085185398941849200246788),(1885,69825297096763),(1887,2150158270771006118239079124811820),(1888,441403896880578610),(1889,569517103277352646072343863432),(1891,572025877991931983),(1896,1567320846489067599),(1897,1139531663681945745),(1900,17114325164),(1902,139103590449316),(1903,68726725247027),(1907,141304223498304),(1912,1319609671501783044),(1913,141304223744096),(1914,1099008066954502340),(1916,123155436830816),(1917,1076480171736342663),(1918,8191286718314249896081),(1919,1135026966690889852),(1920,3837386691973973352455),(1923,2535563671855448907461402672087084),(1931,125907236135081),(1933,140754602934444),(1934,119860593524904),(1940,3579091739246523310141),(1941,14905446628856040955950),(1942,563009333223759925),(1944,67623992074276),(1945,8264952076524132671509),(1950,1139544861982810300),(1951,6494042131851214160008),(1952,140202699489448),(1954,144128933447737351),(1956,88255274473445787856699396),(1957,12483698857),(1959,37480611550193828399530053),(1961,10847153946334090280966),(1962,123615875086315979421130761),(1965,17046683712),(1967,436884899660726280),(1970,382835107532316694),(1971,73752592523239503688810644),(1973,127005137092758),(1974,936862535100989575),(1979,77379554472072916193575072),(1985,3874271165776117669908),(1992,247613700556247612757293187076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ca116caaf1165 0xbb45c142b3955e 0x22b201cc0d70072 0xba401c831985da) (w 0xb5e16b84ee8073 0x22da1f5c599165d 0xe435d8aed178e 0xf451d403985da)) (q (w 0x16ce19587c88a5b 0x22da2dbca9f1165 0x153c00845c185da 0x14d46b645cb8abe) (w 0x188609688288bd3 0x1445985e91549 0x1b3c4e088ad0916 0x1d8c2878d0d0a8e))) (q (q (w 0xbb417485c105c6 0x151e17682ef10e6 0x2abc0738df711cd 0xba443988b30b83) (w 0x151c17682e3000a 0xbbc35c86bd016a 0x194e17788728bd3 0x151c367864705ad)) (q (w 0x199646c856a85af 0x199429f8a311189 0x4cc19482db069e 0xba437182d7115a) (w 0xbb417180050d9e 0x29ec35e86a10d3e 0x230c2f485470d3a 0x36d216bc2ed0d72)))) (q (q (q (w 0x3d22f4c5550ad2 0xbb43678a810a02 0x22d207ac2d71a4e 0x8b4456466585da) (w 0xbb42a3866509f2 0x3d416b82e91a4e 0xbb443982e3000a 0xbb4439422d85de)) (q (w 0x134c2e042d785de 0x170417685b68b83 0xba407a822d05ae 0x3d62a382e3000a) (w 0x8b632d83db1449 0x1216bc3b508a5 0x1d9418c43b585c6 0x192c6fa431981ea))) (q (q (w 0x38c06e8d3c87b7 0x4f401f8a3a88a7 0xd4c1a884530286 0x248c0cf878b11b2) (w 0x247c2b5892711f2 0xca439783290dd6 0x151a229c0b50dd6 0x230c18c82ef0566)) (q (w 0x1417680f50eb2 0xb5c1d042b385c6 0x24441128db50ce6 0x363427586b10b3a) (w 0x2bf4159813313a6 0x1b3c229850107aa 0x3d43ac85470072 0xe617180050632))))) (q (q (q (q (w 0xf545f08a550109 0x142c17780f50a8e 0x89601c866505da 0x151c112820105f1) (w 0xb5e31588288567 0x8962a382f90449 0x2141dc862b0739 0x3d417782b305da)) (q (w 0xe42a382250c8e 0xe417688c48073 0x86a01cc0f50e9e 0x206a042c17d1bee) (w 0x4845c340f58ade 0xace2518d8a844b 0x82218cca7d1db1 0x2c6c59441ad835a))) (q (q (w 0x114e3a38a0a8413 0x2db22a3cb23005d 0x19522b5c47f08ea 0x16de23f84751baa) (w 0x17061ec8b1b07ed 0x191e472817d11cd 0x247a32dc5011169 0x165c72f4665955e)) (q (w 0x14cc068839c8ccf 0x1c4a338c4c719ce 0x192459346738a82 0x2a0c51b82710456) (w 0x16da324c48b18be 0x174c56683fb094a 0x12542bf45d3876e 0x1c7457b866a8aff)))) (q (q (q (w 0x19ae0cc819d10b6 0x3c7233bc56719e5 0x17142df847f0b06 0x132a23fca4309fa) (w 0x1be42a886c3006e 0x15462118ad0806f 0x122c1cc0113fd 0x124442b4347868e)) (q (w 0x1aa62ca8f1c8b7f 0x2b6a35cc56d1041 0x16b4459856d015a 0x1c647bb40ad81a6) (w 0x34e1ba87c10a76 0x2312367c2810275 0x15cc2d546e38b3e 0x159427b8b4e8dcb))) (q (q (w 0x1c665fb80048e27 0x3c74414814f04f5 0x524507807900de 0x1c3a3adc0ff0a1a) (w 0x1a1439e862d0dd2 0x30c418f83350cc2 0x271a342c2a10eaa 0x1c8c2c1863d0d52)) (q (w 0x2dcc37b874d0246 0x160e29a86d91726 0x6743b68bc31cc5 0x22e44f382b90b92) (w 0x136445d82bd10ae 0x104c1d889cd0d0a 0x2e6442e8f1d0902 0x1b641ba88bd115e)))))) (q (q (q (q (q (w 0x142a0853906be 0x230c29f88b305ba 0xba446085350b06 0x301216ec6d90d72) (w 0x4b457e87130312 0x13dc6118cf31052 0x22cc16e88b50942 0x14d42c188c30a7e)) (q (w 0x1b642cf8820825b 0x104e66689c685bb 0xdd421c8ac71399 0xb7420988c3116a) (w 0x104e1ba89cc85bb 0x20fa2c1c5a11df9 0x11ac42b8c31011e 0x3c742d685ab033a))) (q (q (w 0x1d544108b990ada 0x22cc209885d0352 0x1b641af812d05ba 0x13f42e1412d918a) (w 0x4b445b87570b16 0x164c46242dd918a 0x1d5c744812d116e 0x22d401988b3118a)) (q (w 0x230409688b705ba 0x74478e42dd85d2 0x1d5c2dc842f08b2 0x22dc01988b505ba) (w 0x231417488c1025a 0x230401988b508fe 0x4b445b875705d2 0x141c45b41d1918a)))) (q (q (q (w 0xd7e0e888b3025a 0xd946b18af31385 0xb7409688b70eae 0x23140e888b306be) (w 0x4b445b83750f82 0x22cc28380d2825b 0x1d9c09688b5062a 0x74615a82e91182)) (q (w 0x230c42b834316c5 0x74445b8db908de 0x2d1c073843885bb 0x22dc45e85b105ba) (w 0x2ac46142dd83a2 0xb741afc53f062b 0x22dc43988b3087e 0x56411b441383a2))) (q (q (w 0x35f44c9815995ce 0x215c150809d0276 0x11dc0e888b7033a 0x313c5cf89e6885f) (w 0x21cc217841288b3 0xba446084590352 0x264c33181588827 0xa8404e8b330276)) (q (w 0x74445b819d10ae 0xb740acc3cf08ee 0x104c3af88c30a7e 0x10fc0d484591166) (w 0x22dc17488c110e6 0xda4042441383a2 0x1f8c41d848686d3 0x29443ea87d30c2a))))) (q (q (q (q (w 0x37d42d684230a72 0x4ea217c97b0526 0x215c150809d152a 0xd3c2178199033a) (w 0x2b6c1b4851112f6 0x22bc4398413116a 0x22dc3948375117a 0x4b417488c103a2)) (q (w 0xba209c477087e 0x43408c84e3078a 0x3d42fe8a5088b3 0x6bc3ad447f89c6) (w 0x241a7847f021a 0x1bac6fa829312f6 0x22f445788b30a22 0x2b6c209843f082e))) (q (q (w 0x22dc09688b50e52 0x16e617488c103a2 0x1bac4a98205044d 0x125446182278a7e) (w 0x22d42dc866382fa 0xba446081d1116e 0x32c22dcc43f025a 0xf3c69984eb005e)) (q (w 0x11dc20985b90a06 0x4ea2dcc59d0827 0x215c13d82a1029e 0xd3c0cc819d021a) (w 0x244bd842f08fe 0x14443758df50526 0xdd445e88af06d2 0x104c2b68477087e)))) (q (q (q (w 0x22dc09685b9116a 0x9ee17488c103a2 0x25ec22c834f0eb5 0x4b445985110a1a) (w 0x198c0d782e91182 0x16e445a827b10e6 0x74445b84130ada 0x105c09682e91182)) (q (w 0x89213dc477087e 0x2c45a83cf0a06 0xda613d82e91182 0x14aa112c3cf0449) (w 0x28c475d8a750c62 0x16b41498ebb023a 0x28c453a82471d42 0x40408c875a823b))) (q (q (w 0x25ec1a7811d0a6a 0x89445a8adb0a22 0xda4459850d035e 0x1ca41ba88bd026e) (w 0xba446081d1116e 0x3a9a08ec417025a 0x1dec21c8563039e 0x1f8c41d82b906aa)) (q (w 0x1f543e9840b14a2 0xaf41ba88bd115e 0x15d4375800912f6 0x2c28882931bea) (w 0x6be09682e91182 0x376c51883070a55 0x6bc13f85390d1a 0x22f400585110dd6))))))) (q (q (q (q (q (q (w 0x4b417488c106ea 0x2e7c16e88b2835f 0x302c4fc83011176 0x16c42d684250ae2) (w 0x22bc19281a902b2 0x6bc45a859d117a 0x29d412386eb087e 0x21cc096827b1462)) (q (w 0x5660e888b7023a 0x269c4f0862109d5 0x56421c427f89ee 0x27844144159862a) (w 0x58627b816119e6 0x16740b0835f1165 0x47443981af116a 0x74445b843f04f6))) (q (q (w 0x3c7208ec1590a6a 0x25ec18a415994ce 0x1fac0ac4161825a 0x1adc0618e0c82b3) (w 0x1f1c4fc87a9092e 0x1cbc0048ebb048e 0x564461853f14ea 0x22f445781610e5a)) (q (w 0x19340e888b7023a 0x10e2061c12d0c9e 0x15c44578ad1064a 0x29d4395872f048e) (w 0x30ba0b0c12d0a7e 0x58420f8f1d02a6 0x22dc061811d0ada 0x56446140c383a2)))) (q (q (q (w 0x12ea061c11d0186 0x39c1f781618bbe 0x29d421c81c710e6 0x4740ac88c30a7e) (w 0x22e409681d1116e 0x192c30686b10a62 0x30c45d86db07aa 0x1f6c1f7832e8187)) (q (w 0xd5c60587d70bbe 0x39c25d427b848e 0x32a40c8427b84f6 0x140c090807913c2) (w 0xd3c21c827b10e6 0x15b42bb85710606 0x29d417d872f13ba 0x564461853f0dd6))) (q (q (w 0x22f445780c30352 0x74445b811d06ea 0x10b411340c3825a 0x2c4de84951186) (w 0x12bc06188b5138e 0xba446081d1116e 0x3aec4fc40c3825a 0x22d456d82930012)) (q (w 0x91c39488bd115e 0x4b4375870d0e22 0x1b2c6958f1c82b3 0x140c381a902e6) (w 0x17246398ad1064a 0x2e7c4f088bb13ce 0x17443fa84f50ada 0x22f44578c0b0faa))))) (q (q (q (q (w 0x47409682e91182 0x12842698247063e 0x61e06188b309ee 0x3c7445c85531135) (w 0x5640c3841f0c5e 0x1c4406188b3023a 0x1bac0e888b70e1a 0x32d44394159825a)) (q (w 0x1efc4058bcd033a 0x16ac75d826b0762 0x28b478e82fb0b5a 0x47445e85170ae2) (w 0x1c4412380c31166 0x1bac0e888b70e1a 0x15dc2d54187825a 0x22dc0c38159086e))) (q (q (w 0x4ea0acc12d03a2 0x21cc0ce88570542 0x22dc24083b10e36 0x61e06188b303a2) (w 0x20a40ce80ef10ad 0x5cc07f810510e6 0x22dc12681871e3a 0x30c459811d03a2)) (q (w 0xe2c34042278352 0xcd4387828f0c5a 0xbec3258227063e 0x4b4375857717ca) (w 0x74445b81590a6a 0x54c06c8828844f 0x3c7434f86a100de 0x4641d88f670292)))) (q (q (q (w 0x1434080871b01fe 0xe5c35080d88203 0xcfc04a40d981ee 0x10440d481731026) (w 0x19f461188b484d7 0x36c0a1813d00ca 0x3bc42b819d04d6 0x128c0a980d91052)) (q (w 0x22bc29c82270816 0x40443988bd0a82 0x14d40e888b70352 0x47406188b302b2) (w 0x15c1eb85a281b3 0x26bc0a1806107e6 0x40c0c3882901b6 0x12041d88b4f141e))) (q (q (w 0x4b439480d91e3a 0x7440d4810110e6 0x30c45981590a6a 0x121a02bccc7023a) (w 0xa4c0d781f50c2a 0xdd445a8adb12f6 0xba446086eb0e52 0x33cc02b40d9825a)) (q (w 0x40443980d909ee 0x1f4c3f188431076 0x15040d482270faa 0x22bc0ac85350a72) (w 0x4740e888b7117a 0x19c202bc0c31166 0x3c7437c859713c2 0x128427b8d470962)))))) (q (q (q (q (q (w 0x144460086c3116a 0x30c02b88b31186 0x15e17488c1023a 0x3661a7811f0eb5) (w 0x1a4c34885d9156d 0x39c5a3410381ce 0x5660648b3c823b 0x230206bc0d70009)) (q (w 0x61e2878507061e 0x6845da89771739 0x22bc02b8205115a 0x5f44618495117a) (w 0x22b40cf8872835f 0x22da0e8c0570a1a 0x192c22685af12d6 0x22bc21d89b1088a))) (q (q (w 0x7d63168729117a 0x39dc4fc86ef0519 0x32340e781f5078e 0x18c431783810502) (w 0x279c2e4873b070a 0x22e445e88af1176 0x10fc1e541f58652 0x9ae07f8872844f)) (q (w 0xca4083c1070009 0x356c39e427b915a 0x267c439428f8cc2 0x392c34f86bf154e) (w 0x22cc29f82e90a02 0xb76368874f1502 0x8c467d87031acd 0x7241518d9b1d1e)))) (q (q (q (w 0xdfc1a782c70586 0x1b4420880390266 0x22b446182dd0652 0x128469580db05d2) (w 0x9aa180c4f90d7a 0x12846958301033e 0xba445686bd09f2 0x9ac74c88b284d7)) (q (w 0x231417488ad0652 0x9ae1da88c305ba 0x41c16ec50b141d 0x215c23c813a8603) (w 0xc1e457877100ca 0x215c04781a7016d 0x39ac2d7846b0152 0x22f44578281060e))) (q (q (w 0x43c01e8411083e 0x67c1c2830780c2 0x50c17488ad0652 0x41407b8829027a) (w 0x22b40cf82dd01b6 0x3fc16e430f85d2 0xc0445a830f10e6 0x2a9a135c26b1186)) (q (w 0xbbc43982dd85c6 0x230c171c53f05d2 0x22d2135c26b1166 0x3f40024085810a) (w 0xc3e1948ad68603 0x230c29f80fd000a 0x28a406d82e9115a 0x348c2cb8f1c81fb))))) (q (q (q (q (w 0xcbe1128f1c862b 0x332a098c1311995 0x3c742ce84eb07ba 0x2abc00281311b1a) (w 0x3f4439826b1186 0x4c636882e9115a 0x128436883151121 0x4c4459826b0266)) (q (w 0x21442e88b28263 0x5740ca431581b6 0x20a40508371032e 0x3c742d0810501ee) (w 0x36c04288b3062a 0x2a642738df482bb 0x41c46c8e5b06a2 0x4f4086815d118a))) (q (q (w 0x22bc45a80851166 0x67c06d80391176 0x4c2042c2e9115a 0x21cc04284d30cb6) (w 0x21613588c301fa 0x363478e8c05170d 0x1404368813301fb 0x167478e413184d6)) (q (w 0xc56285802e82bb 0x22b40378a7710e5 0x142c1fc856d05d2 0xc5416b845708ba) (w 0x3c7422b845d0a6a 0x2a6216bc26b0a4a 0x27e4205867d01c6 0xd441a985390a82)))) (q (q (q (w 0x168446280ad11b2 0x10fc19488bd115e 0x2b617488ad033e 0x1dec01e8cf31051) (w 0x37407185410816 0x2b466b813d0b5a 0x15b445e88af033e 0x2b621f82e9115a)) (q (w 0x98454c8ebf0585 0x2ea218ac37f070a 0x14e42d6433f8d7a 0x137c086833e86ab) (w 0x129405688730ada 0x22d435e84cb0926 0x142c26584a31e3a 0x230c35e82d7076a))) (q (q (w 0x2b6098808504d6 0x230c05682e31165 0x23141ed8468815b 0x2841e98c6b08ee) (w 0xacc1cb88291e3a 0x2b4135850b19e6 0x14d40428131116a 0x230c29f88b30d7a)) (q (w 0x22b40cf8652815b 0x18bc38a42d785d2 0x21cc17482dc85c7 0x22cc35e82b285bb) (w 0x22ca19fc2ef05ba 0xbbc19f850b05ba 0xc6468742dd9e3a 0x2b6c32f874f08ee)))))))) (q (q (q (q (q (q (q (w 0x2b416b82dd0b5a 0x230c13580850262 0x22c04c8828810b 0xd3412582571326) (w 0x3b4c0a78151066a 0x22e047817102f2 0x5440ba83fd0319 0x2dc05c804d0536)) (q (w 0x41407b88290132 0x22e0478c670116 0x26636987631501 0x2b64b48073124d) (w 0x3cc205bc14d0f01 0x2df41c28c930476 0x319c5364131864e 0x30446da8a1b011e))) (q (q (w 0x6d4248875d1496 0xd14002408f8ac2 0x5c60ef8004829b 0x42a0bac2cf0009) (w 0x1b14002410b856e 0x6d63658004831b 0x120efc6c90009 0xb7c002424b85e2)) (q (w 0x9ae155800484af 0x12155c2ad0009 0x76c00242ad8672 0x7860f0800483b7) (w 0xbfa0f2c1e50009 0xadc0f342cf856e 0x7b615b81ec83cf 0x2a9a16bc3490009)))) (q (q (q (w 0x2ab400242dd856e 0xabe157800485bf 0x12178cb970009 0x332c00242ff96ca) (w 0xcd661d80048633 0x1219cc2b71a15 0xadc799433f9b6e 0xd264a38004868b)) (q (w 0x121a6c2b71b89 0xadc0c0435f9c1e 0xda615b87088303 0x121c5cd390009) (w 0xadc01840f981f2 0xf6e65f80048063 0x318a19dc2b70675 0xadc26c43dd856e))) (q (q (w 0x104e15b880487fb 0x12084c1090009 0xadc045400584fe 0xeac5198d108117) (w 0x12e434a8ab684ff 0xeae010801f056f 0x31e15480c71d3d 0xaa649580391249)) (q (w 0x10be0748ac3058d 0x10ee09781291095 0xaa6154817d1269 0x5d222bc4fd1869) (w 0x336a155c2ab055a 0xc8c2d942ad8b16 0x11662cf8e8a8647 0x19d219eccf30679))))) (q (q (q (q (w 0x11fe2698bbf0466 0x24b44a589291279 0x23944948674890f 0x96c49044918466) (w 0x121c248893109b3 0x23d41728510890f 0x86a23fc48708fe 0x8cc45b421b82fa)) (q (w 0x80a243c44f05ca 0xf5435a8d9b0f4e 0x13b41d0856b0caa 0x26947338d9309d6) (w 0x1b7c09984fd1a9e 0x121c32388e90b1a 0xd4c23f84af089e 0x2db223fc34f04ba))) (q (q (w 0x13ca243c5570a96 0x522248c4ef0b6a 0x1be0378503024a 0x3c607d80f1081d) (w 0x24f207dc25303cd 0x18ca092c3290ace 0xca43888c930856 0x143e5f289f889bf)) (q (w 0x39d2295c1db0be5 0xfea1ffc3ff18ea 0x12cc6e8456393de 0x12ce29f830f0652) (w 0x15ae47382f71169 0x168e473829d16ed 0x1a1c430846b1bc9 0x1d042b685b38e3a)))) (q (q (q (w 0x168c14b893106ca 0x21fc4738755053a 0x24ea1b2c8b50ad6 0xd96473836505d2) (w 0x239a2b5c0ff17a1 0x1a3c3874125824a 0x3cc2fc88e28b47 0x10c422a85fe8b6b)) (q (w 0xedc36385ef07ee 0x17e425186b10a1a 0x3ce2b585b501e6 0x3422218c55909c1) (w 0xedc03d802b0826 0x103441a83e08827 0x1c46a48014881b 0x128c19c83a11676))) (q (q (w 0x131c4ae83970d62 0x15221cbc3b70d8e 0x17fc19c83a108ee 0x64a19cc3b7094a) (w 0x291a0c9c01508ee 0xfc42478019033a 0x3dc1cf884f10a2 0x3cc19c8d0901b6)) (q (w 0x154c0c9855b0a6a 0x11561db83970aca 0x154c22a84130ac5 0x10521cbc3b7072e) (w 0x1ac42ff819306be 0x41c5078d090566 0xedc1cb80f90d8e 0x64e083864481f3)))))) (q (q (q (q (q (w 0xf6a1cbc1d10b61 0x74407c43db820e 0x16bc42e8ada83a3 0x3e427b846b03a2) (w 0x195c07d85ee83a3 0x1b1c0e889ef042a 0x3ee23b8481076e 0x5400b83a10e31)) (q (w 0xf6c23b848113de 0xedc1cb853501f6 0x372a07dc46b01f2 0x74607d80f907ca) (w 0xe5e2d98ec709e9 0x15d41edc2e511cd 0x27341628695072e 0x150429c8e0101b6))) (q (q (w 0x29d47498c930a6a 0x3e4285806909ee 0x1bac07d81db0392 0x19e4337867b0c5a) (w 0x219c18884e6872f 0x16bc71f819d01b6 0x3a842ba8df50a6a 0x6746c287e687cb)) (q (w 0x1aac75383e510c2 0x38fc06d831087cb 0x3a846fa855309ce 0x3a9c1f2887f110a) (w 0x1b1c1cb85ef042a 0x123c23584f701e6 0x7441db84770902 0x72407c850b00d2)))) (q (q (q (w 0x2db21cbc0fb03b6 0x12721f2c2e510ba 0x2eec209c62701b6 0x12041f284558652) (w 0x76c0e483b708ee 0x12bc1cb852101f6 0xf961db8454872f 0x2db2209c413058d)) (q (w 0x3b6439e44559566 0x131e0838e00893b 0x29d42d8830d111d 0xc3607984c70a6a) (w 0x2732263c56d0fcd 0x2eec2d782e50cd6 0x154c70080db098e 0x19bc33c849d061a))) (q (q (w 0x17cc35582150c5a 0x11ac1cb8c950cae 0x3ec78b84770902 0x22320e8c1d1076e) (w 0x674430430d8bba 0xe5e186807310fe 0x3b7429580c10bdd 0x3061db86c70c6e)) (q (w 0x3bfc2ba885d12e9 0x16bc29a80c1127a 0x11dc240846b0b62 0x123c0e8839701f6) (w 0x30607980f909ee 0x3ee25284a30bfd 0x36620e8c0db0c89 0xedc0e8c1d11776))))) (q (q (q (q (w 0x304270894b1cbe 0x13dc240847701f6 0x131e12b80f90a0e 0x11dc07d80c1116d) (w 0x131c07c85070902 0x13840e8894a8183 0x3e428383b709ee 0xdcc3b441938326)) (q (w 0x92c7a582371afa 0x142c36381070556 0x3e428384f709c2 0x1aac1db8c951e2e) (w 0x3db20e8c1db0cae 0xaae20a824b80e2 0x76c67d81d11cbd 0x7460c980f90a0e))) (q (q (w 0x92c08280f70829 0x1a1a263c3b70182 0x3cb4474829d0eaa 0x14d453a894d0cbe) (w 0x397c31684c71c02 0x3041db8cfb0be6 0x64c27b84e11296 0x64e07c850703a2)) (q (w 0x3662263c7e1046d 0x7440c981c907ca 0x141c27b84e11296 0xce40ed419381f2) (w 0x128c32b8b3b0892 0x64e36381930d62 0xfd4027804d05b5 0x141c0c988b6809f)))) (q (q (q (w 0x28c11b419381f2 0x197c2d0846915c2 0x16e02d805c8147 0x17631d81e10be5) (w 0x3b645a1866d0e89 0x30820e8c8c51e82 0x128c19c44498d4a 0x72464485f28673)) (q (w 0x14d41db83e50652 0x21fc039888d097a 0x273407980f909ee 0xa2c51b83f488d3) (w 0x1da4344867f0422 0x197c2b282148423 0x8442a9820f0d06 0x1b1c2f78ef50be6))) (q (q (w 0x159c1db80c10a0e 0x83e07c850b05ca 0x3bfc125862b1065 0x14d437485270e1a) (w 0x3bfc1f28b6c8423 0x1b1c56e82ab0aa6 0x12f40e482110bd6 0x83c316863903ba)) (q (w 0x3e4060856705ca 0x389c47a4211876e 0x1b642908a75127a 0x14d427b84af0422) (w 0x64c2b3846901f2 0x846107862d05ca 0xfd40b1816705e5 0x18ac1d1807b0076))))))) (q (q (q (q (q (q (w 0x154c10a41638496 0x195c261836702c6 0x3c5c10786390422 0x58e06080f9076e) (w 0x85432f85a11cd1 0x231435581678aa6 0xe8a107c53514ea 0x3bc2a9862b16f2)) (q (w 0x23d40cc830d0542 0x14d42ba8e270b5a 0x8440b389748423 0x1aac27b820f127a) (w 0x17cc316863b10e6 0xedc67d8edd0cae 0x3e407981630326 0x19fc1c6876882cf))) (q (q (w 0xe5c2d6420f8d06 0x29d449e85751872 0xc422f820f0c5a 0xedc0f3802d07ea) (w 0x3cc0b184f70182 0x59c29085350a16 0x3e42838193095e 0x58c0b381e71a7e)) (q (w 0x18b438688c2841f 0x1d1422486e90bde 0x154c008845f08ba 0x10341078ed90db2) (w 0x79c006802d07ea 0x30427b83b70d8e 0x58c0b380f90a6a 0x8463aa82ce841f)))) (q (q (q (w 0xe3c02680d50745 0x1da41fa835d05b6 0x1a943598211146e 0x93c30585ef0d12) (w 0x18ec0f182491caa 0x1b1c107822b1306 0x3cc0608507076e 0x59c01880f90a16)) (q (w 0x3e427b82cb02c6 0x131c39a403182c6 0x19fc35582710c96 0x18b418f85ef0d12) (w 0x14d43758a750e22 0x18b4630404d9186 0x14844ba85f305e2 0x1da402e8535009a))) (q (q (w 0x3563258a56809b 0x95c13582cb0099 0x13dc36384af0872 0x130c06085070a16) (w 0x1361db803101f2 0x18ac051805b1065 0x1ba4293870d1dfe 0x14d4363838b06be)) (q (w 0x3b6413580f9097a 0xc436c83b700ba 0x18b4060804d1746 0x1aac0e841638c72) (w 0x1b64394816302cf 0xc4026825700ba 0x8520b1c639076e 0xd242b2855306e6))))) (q (q (q (q (w 0x1b1c0b185ef0d56 0xc436c83b700ba 0xb9422a4031809a 0x3440cb404d87a6) (w 0xe7c64d84610252 0xdc44c3804d07c2 0x195c0b385f2809b 0xedc5dd804d03ce)) (q (w 0x12fc06d803109ee 0x13636c872901f2 0x3bfa068cba31185 0x344315885d0556) (w 0x1340608ba3076e 0x79c10a8656809b 0x115453282e50b32 0xedc25f80311776))) (q (q (w 0x30436c804d0146 0x27f2068c0f901b6 0x1bf42cc853302b6 0x1340518efe82b7) (w 0x56c0608ba301a2 0x1b6401880f9097e 0xb4406785ce809b 0x13459d8cfb07fa)) (q (w 0xc406083b70d8e 0x197c224404d86e2 0x195c1fa80111936 0xd40158d1919f6) (w 0xedc0ad804d001a 0x12fc01880c109ee 0x1a22015c37101f2 0x18ec2f982490422)))) (q (q (q (w 0x142c07983b71e2e 0xae01580c101f2 0x62026c05b009d 0xb12027c84f1ce6) (w 0x184027405b8682 0x3dc1cf83f5014a 0x64c06d80c101e6 0xedc2f7863b03ce)) (q (w 0x13e32b80350d8e 0x16c49e83e507b5 0x13c03883f5078a 0x148431b863b03ce) (w 0x195c2f781c9006a 0x3041db86c7095e 0xac25f80db0326 0x132027c0f909ee))) (q (q (w 0xf9442588e706ba 0x12fc060893d01ee 0x131401a86b30d4a 0xedc0e480f909ee) (w 0x16e02785eb0062 0x43472a82d103cd 0x1cdc4c8864b069e 0x1a3c02d85750e66)) (q (w 0x13c06d80c1058a 0xac29080350392 0x132015c193095e 0x3dc1d1804d86ce) (w 0x18ec08286b30d4a 0xedc027802b0be6 0x298c45a402b8182 0x326c22f8e690a42)))))) (q (q (q (q (q (w 0x3401683f5078a 0xce40ee863b18ae 0x1a9c356849301f6 0x380432b85ef1676) (w 0x1b1c257802b1c7e 0x30407c84f7076e 0xe82015c0310326 0xd7c35384a5009a)) (q (w 0xc40608e3f1c02 0xac13583b700ba 0x2302015c02b020e 0x3e4285802b04ae) (w 0x1363168f2c8063 0x30b439e85251829 0x2e2a027c35b0eaa 0x67443582a10c56))) (q (q (w 0x15d42d585ad08d6 0x134479804f12e6 0x195c2f986ab0c76 0x26dc1db8c9519f6) (w 0x24ec2838949095e 0x159c4b8853509ee 0xc407c850b0056 0xa845bc81e6809b)) (q (w 0x6640ce886b0a3a 0x13e72d88cb186e 0x6640ce80b910d5 0x395412885ad08ce) (w 0x30dc465804f0492 0x25cc2ba85530aca 0xa74460404f8a6a 0x154c2b288cb1af6)))) (q (q (q (w 0x12bc4db804f0eaa 0x13dc49d85071292 0x3e4285802b0062 0x14144da404f809a) (w 0x25c402681c9009e 0xac25785350ace 0x13601880f90a16 0x1a3c35889f10e1d)) (q (w 0xedc36382c10826 0x26d401883290062 0x13e07c802b095e 0x25c431b84c50bdd) (w 0xac1db86c7009e 0x13401880f90a16 0x45a02dc2e50392 0x16c46040a58712))) (q (q (w 0x16e07c850b0056 0x230205cc35b0e79 0x30607c850b0056 0xc42578e291369) (w 0x142c0158edd12e2 0x36c2f9862d01f2 0xedc02d86571c7e 0xb94060404d809a)) (q (w 0x81c32b404d809a 0x38fc35a8daf059e 0x16e07983b71c02 0x230c45686cf150d) (w 0x331c2838cf28183 0x15423d820281a3 0x3443be819504ea 0x1ca409686d906e2))))) (q (q (q (q (w 0x4dc0d5855b0b26 0x47c07f8e1c80ab 0x21740d5805510e6 0x1562c9855b0c56) (w 0xb3c16f817105e1 0x2a14414869b020a 0x18ac0ff820117e2 0x4b436c83710efa)) (q (w 0x14e43ea40d18e52 0x1efc1918bb70ce6 0x1e2c24f88431092 0x2f0c32587450dd2) (w 0x22ec2e488a7120e 0x144445788bd01a2 0x67c46088b5095e 0x22b402a88b710e6))) (q (q (w 0x1b641b8877d03de 0x41a079c729025a 0x1a6c3568e09059e 0xc1c41440f98aca) (w 0x4140a1813d150e 0x14440cf80db020e 0x9c51d4117895e 0x215c45c81f508da)) (q (w 0x2a1c060805b04c2 0x22bc45e832911b2 0x16b429c8565083e 0x16bc23584af0a22) (w 0x1cc3158117033e 0x1ca409688ad1e82 0x22d42b688bb0572 0x15445b88c10b3e)))) (q (q (q (w 0xd24049817e804f 0x6c41481fd05be 0xe2c24984dd1cee 0xec471f8027036a) (w 0x1b641b8877d117a 0x14e415e8565083e 0x14440cf856d0b5a 0x18ac08b80f9095e)) (q (w 0x21cc7a0859f116a 0x22b44608055116e 0x9e45d8729025a 0x2440bf82cf05bd) (w 0x9c0ff82011052 0x22d43158565022e 0x1df4460859f1e82 0x22dc43986d906e2))) (q (q (w 0x1ca409688ad00aa 0x230430a80f2804f 0xb3a02ac0d11176 0x22e202dc729025a) (w 0x2b3c42b40918062 0x22b2049c23911f6 0xcc70d40d180ae 0x2d9c11f8267116e)) (q (w 0x3a4c21588af117a 0xbec32686eb0e22 0x3e610d851081e7 0x22dc24583d10779) (w 0x27742b685750bfa 0x45e07c84d312f6 0x215c238819b0045 0x20a478e806d083e))))))))) (q (q (q (q (q (q (q (q (w 0x156c31582d508b6 0x141c00d8cc70356 0x389a011c8b70916 0x1ddc134802309ce) (w 0x1e2c49c878f1022 0xaf41de804d1172 0x22bc45e87310bfa 0xf1c07c86eb09a6)) (q (w 0x45c1a8834f0792 0x1b624588f08047 0xbec2b681178356 0x37d445b80331166) (w 0x13c4f3415b81f2 0x395c17886070392 0xca4195827b036a 0x126c45980f3063e))) (q (q (w 0xae426e8691092a 0xd440ad87310046 0x17ec1ba88bd06a6 0x45c459402381f2) (w 0x15b42ba88b70066 0x8e07c802312f6 0x341a027c76701a5 0x156c6df40d38ea6)) (q (w 0x9ec296810681e7 0x63c45c882901b6 0x2e04315804d0b12 0x3c742428d710ada) (w 0x3e407988af117a 0x13c4568929116a 0x13c2c3806c809f 0x164c30d404f8356)))) (q (q (q (w 0x3cc579804f118a 0x3ce36388b8809f 0x13a023c7e9008d 0x14e4528404f8a0e) (w 0x15c4568e270046 0x37d445788bd085a 0x22dc2ba80090526 0x56e07c86eb009e)) (q (w 0x67c011837b14a1 0xa4c6fa88af117a 0x3e437585750012 0x56c531849b01a2) (w 0x1520adc04f116e 0x43402688b9004e 0x15cc2d7844109c6 0x231409b84d30dc2))) (q (q (w 0x56c09688ad033e 0xd220b1c04f116e 0x41c16f817503c2 0x22e40fe81b504d6) (w 0x154414877d00b6 0x1b641b8862b004e 0x22bc086867d0036 0x1dea013c13709a6)) (q (w 0x138c00e81410086 0x108c29c840b004e 0x22bc45e82bd0b5a 0x67c46280f90dc2) (w 0x22dc0ad812d115a 0x4ea013c163009e 0x11e431580c1067e 0x22b40cf806310ae))))) (q (q (q (q (w 0x13c45b812d10ba 0x3060ad88c500e6 0x34fc2d8846b0145 0x27f435684cf0e32) (w 0x15b4456819f17d6 0x340da862b0db2 0x4b446283490462 0x13c45b802702b6)) (q (w 0x1c4429a81088147 0xc7c4fe86ad0dd2 0xd2411880a302ea 0x2314013856d01f2) (w 0x28e13581b502b6 0x28c0a6817102e9 0x242051c26b036a 0xf140518cc700aa))) (q (q (w 0x12bc45787971b2a 0x742b681370dc2 0x504060813d01b6 0x9c46288ad033e) (w 0x22dc269815b025a 0x330c7574091809e 0x1dc43bd82291372 0x4c454380dd04c2)) (q (w 0x22f404888d90652 0x9c0b180f9115e 0x504060801d027a 0x56c09688ad033e) (w 0xc200ec04f116e 0x43402a88b900b6 0x2314013856d003a 0x134c370813702b6)))) (q (q (q (w 0x745098872803b 0x68406c837e804f 0x21cc0d2804f116e 0x22b4194885d003a) (w 0x3e40138729025a 0x1594244808a8063 0x3b6414d899280ab 0x160408c858306d6)) (q (w 0x3c747a0809d08fa 0x9c018885700aa 0x217400e8873034a 0x1e2c16688b88063) (w 0x7443988bd184e 0x28c429c85350012 0xa4c01386eb0652 0x22bc07c804f116e))) (q (q (w 0x15421f810080ab 0x3441948a310a6a 0x69401888c515b6 0x13c45b80f909a6) (w 0x7443980ff004e 0x7468188b4803b 0x1b84462812d059e 0x8fc5f4850e804f)) (q (w 0x30241c285410a72 0xca45188c93033e 0x9c06880318dd6 0x22f4457804f116e) (w 0x16e2cb815c80ab 0x31c26585d701e5 0x1c441618535004a 0xc9475782a51d4e)))))) (q (q (q (q (q (w 0x13ec37584a1095e 0x21cc07f801d116a 0x22ea045c02700aa 0x15b417d8ad1038e) (w 0x22bc74986311966 0x22e429c85410116 0x128429a84cb0d8e 0x13c45b802701fe)) (q (w 0x22d402a887309f6 0xca4068404f803a 0x1c42027c04f00ab 0x9c375804f00aa) (w 0x22d42b282fe804f 0x3014002404f803a 0x7445a804f00b6 0x154c17f4005804e))) (q (q (w 0x9c00e88b5000a 0x142b388c2800b 0x16c4f08e42804f 0x2da401384b119ce) (w 0x1446186c309ee 0x1600e88b50942 0x29fa00ec6cd08a5 0x1446080278da6)) (q (w 0x21404c88b6809f 0x1600288c1009e 0x28fa027c6d31c15 0x1d6460140558642) (w 0x16f473385b68117 0x26ec0d8858d13aa 0x22d427f86df024e 0x230400288b30066)))) (q (q (q (w 0x14fc79487368123 0x1bac04888b70e5e 0x1542048c0051166 0xc9c1bc8cf716b6) (w 0x11141114099863e 0x702051c8af117a 0x1ccc34782c10476 0x16bc21183850146)) (q (w 0x22cc5ea88bd16b6 0x389402d40a3800a 0x230c1a58a6d159e 0x14459821b116a) (w 0x80c0a3805880b7 0x32a44f440599da6 0x186402c809b03fa 0x16c39281b90d5a))) (q (q (w 0x10bc05181a110ae 0xd4c36f8a130132 0x2f5409088c3069e 0x17ec10d88b5034a) (w 0x16645780051166 0xdfc0d0805b10ad 0x1cdc3748725063e 0x21cc09081a500b2)) (q (w 0x22cc10d88b51186 0x1ab44ea4059800a 0x22dc3ae8ca3135a 0x22d4360863700b2) (w 0xbbc048821b1186 0x174400288b310e6 0x13e3b1804e80b3 0x18b447d85bf0cfd))))) (q (q (q (q (w 0xed416e8c931e0e 0x192c32688b70ec6 0x1bac17d8351010a 0x86c5c0897b1182) (w 0x22f445a89c70046 0xdd400288b3115e 0x2462c68cee8047 0x38ac55e84930921)) (q (w 0x22f43e4880f083e 0x1bac00288b3115e 0x163404880931186 0xd441a9834f1186) (w 0x22da049c1330dbe 0xbec32680930802 0x1445988c312f6 0x24e02c80230ba2))) (q (q (w 0x8e4615826d0d05 0x18dc360864b15a2 0x11ac2118b5b17aa 0x4cc3be819f0b5e) (w 0xd3c45780051166 0x4dc1ba80230dbe 0x22e049808b00b2 0x1a3c18f872705ad)) (q (w 0x38ca04cc73319ee 0x264568808b047a 0x22bc0cf8b5b0846 0x24c5ea86370d82) (w 0x22e00288b300b2 0x22dc048c75d0121 0x16401180930116 0x1660cc81428047)))) (q (q (q (w 0x8c045c0c31159 0x2f2011c0051166 0x20a2049c1ad1976 0x24c044808d163a) (w 0x48412a836b0536 0x6bc45a40938b3e 0x68443988570126 0x16b42358199033e)) (q (w 0x3674461853f0b56 0x8c09688ad118a 0xc52049c0051166 0x26e18f82d701ce) (w 0x166c2ca86431e39 0x21400e89c7132e 0x1404988c10d76 0x33ba00ec023118a))) (q (q (w 0x8c46287530b16 0x382a049c01d116e 0xcc46086cd0ea2 0x7445b8093116a) (w 0x144598023118a 0x1420088b2803b 0xfb40758e0c8047 0xcc45b80230966)) (q (w 0x230445a821b092a 0x22b400288b30072 0x19b479e8f1c8127 0x9dc5bd8a6d0baa) (w 0x15c049821f0a62 0x22ec2e687a10d82 0x27bc01740a3803a 0x170477d8208805f))))))) (q (q (q (q (q (q (w 0x173457e802f1052 0xbe1ea85310db6 0x21cc01180a31185 0x22dc456802f0a06) (w 0x22ec02b8093018a 0x24c1ea8641003a 0x7600e88bb00ae 0x8e073844b07dd)) (q (w 0x17c41d281c9056d 0x25ba017c0e70bde 0x215a049cb8f04be 0x67c0d088730752) (w 0xa1418588568147 0x122c66940bd8472 0x36e44038a748183 0x1cd2061c6eb0a7e))) (q (q (w 0x1332062c38301aa 0x1aac35686f91676 0x69c02d40c78d82 0xe14111846f10ae) (w 0x4cc0638725063e 0x18dc36083510dbe 0x15dc05180c31186 0x15b406088b70ae2)) (q (w 0x174402b88ad003a 0x22f445780051166 0xdfc17a80c480b7 0x18dc360846b00b6) (w 0x15dc05180c31186 0x15b406088b70ae2 0x174402b88ad003a 0x22f445780051166)))) (q (q (q (w 0x1aac13e80c680b7 0x31631b86c10d46 0x21cc1a686b118d9 0x1c9404d834b05ae) (w 0x16c2d8853d018a 0x30c46186c10c6e 0x22dc2b885770146 0x22f402b88ad0182)) (q (w 0x174400288b3115e 0x301202dc01d0ada 0xb41fb83fb0226 0x129c358869f0bea) (w 0x27841d0402d8776 0x742b684a9005a 0xb4099899c805b 0x16c462801d0ada))) (q (q (w 0x30e6ce88c2805b 0x22cc46280c58f1a 0x16c09688ad000a 0x140c27e88b710e6) (w 0xffc74b40c7805a 0x230c6dc8bb30636 0x174445788bd13f6 0x4b445688c50ada)) (q (w 0x110c2d380051166 0x134c00d83bb018e 0x16c09688ad033e 0x140c27e88b710e6) (w 0x20a200dc01d005a 0x30a406f80e502de 0x47418d8b47055e 0x1445988af117a))))) (q (q (q (q (w 0x2ed406140c789a6 0x23142e885a7018e 0x22b40cf80051166 0x22dc439805b025a) (w 0x74016850309fa 0x14dc29e831a8187 0x22bc45e80c30b62 0x22dc0cf84d3003a)) (q (w 0x16c09688ad09fa 0x14459850310e6 0x31200dc01b005a 0x1445988c50886) (w 0x21cc02d812d115a 0xb428184fd116e 0x3b0a00dc01b003a 0x215c14d807f091e))) (q (q (w 0x6640d0823110e6 0x2ed46dc83490f1a 0x17442fd883700ba 0xe94259853f092a) (w 0x86c01988b707da 0xb645a80051166 0x12cc01680d71175 0x15cc2b7812d115a)) (q (w 0xcc45b857515b6 0x6c45a821b003a 0x336202dc0051166 0x21445b81ab0ada) (w 0x144e3805b1182 0x377a00dc01d0036 0x28402f401d8d1e 0x1084072839480b7)))) (q (q (q (w 0x5d203fc4b5096e 0x20a40f2803b02da 0x39c51081df04d6 0x6c00288b301b6) (w 0x12ec2108b468077 0xf5c1f4803a8143 0x4cc6f684ed07c6 0x1fc24980a10dbe)) (q (w 0x16b445a856d0aee 0x22f471385b116b6 0x67c00d85350ba2 0x284a01dc0051166) (w 0x15a44618a310652 0x14d428186df01fa 0x3ab203fc11f0036 0x28c41958a75176a))) (q (q (w 0x86c1498ea117aa 0x22f403f88b515b6 0x14d42e880051166 0xec43987290036) (w 0xabc03788288077 0x69428180790602 0xec371406f8242 0x110c194815880ff)) (q (w 0x15a431a8f1c8143 0x22bc05088c30aaa 0x6c29a85b10b5a 0xec462807f0146) (w 0xe9454e81748143 0xb7c1a4805d03c2 0x2edc40787c904ba 0xcd44618db91766)))))) (q (q (q (q (q (w 0x110c05081df04d6 0x1fc05185ad0b62 0x14d42e888af117a 0x22cc01d88c50036) (w 0x2bbc016405d800a 0x12cc06b88bb12ee 0x17445a821b092a 0x23142e880051166)) (q (w 0x196c69b402d8076 0x2143a386cd02fa 0xec462802d1182 0x22cc04580051166) (w 0x13c460402d800a 0x22dc00288b30066 0x157c21e403b805a 0x6c24584050b96))) (q (q (w 0xec45a802d116e 0x301423a84328037 0x142af854f1e3a 0x1892016c5030036) (w 0x4840a48a2b07ce 0xb40dd85031982 0x49c03c402d9a9e 0x36c18e403b8a06)) (q (w 0x1c940a483f3063e 0x29c434f84a90bf2 0x140c1eb8a1d0a06 0x3154414404f8242) (w 0x18f436f804f1982 0x230c5338f1d0902 0x4841128e4500f2 0x140c02b88ad00de)))) (q (q (q (w 0x14459802d116e 0x46c64f8a14805b 0x13e281801b000a 0xf5c41484a9133d) (w 0x1b5c281803b009e 0x3742016c02d118a 0x14fc1948f2d1056 0x286c1478a6c8077)) (q (w 0x212027c4810c7a 0x127c639405d9b4a 0xb60d2802c80f3 0x140c2aa8569065d) (w 0x1464462407f805a 0x230c03783291462 0x14d402b88ad00fe 0x26e4461402d805a))) (q (q (w 0x39c06f8771068e 0x241c64881a31642 0x307c45d89e70b92 0x22e445788bd0b3e) (w 0x15c456819f0036 0x17446080051166 0x24e41118e3280df 0x2ecc5db8c4500ff)) (q (w 0x15dc5ad85b112fe 0x34ea045c19f0b5a 0x1dc401e882917d6 0x11ac45788bd188e) (w 0x12d434885e68143 0x72405083a7084a 0xb5c0c68c0505e2 0x22c46185550ad2))))) (q (q (q (q (w 0x36c07380df055e 0x32440d185ad0b62 0x22f429a806f118a 0x67c00d88b9115e) (w 0x144598057115a 0x502051c02d10e6 0xf5403188bb1152 0x11bc62380a10ee2)) (q (w 0x1d0c0bc81a710ae 0xb5c0c682af05e2 0x230c06d80e701be 0x32440d185ad0b62) (w 0x22e445788bd0116 0x15c456819f0036 0x230401688730146 0x22e00288b300ba))) (q (q (w 0x99c0a080450665 0x338c11180630fbe 0x69c42b846d179e 0x394178874302f2) (w 0x6c45788bd01b6 0x14f443988ad033e 0x14fc461818d05ae 0x22ea022c0051166)) (q (w 0x229411b80a19c0a 0x70c1e5823904d6 0x1f7c3fa833306a6 0x1f541338e330f7a) (w 0x215c23680a919c6 0x5e40bb81a702a2 0x22bc45e82f10e86 0x67c5ad801b1172)))) (q (q (q (w 0x21cc2d38bd50a7a 0x63416b88ad1182 0x14459853f1186 0xb245de88ba8153) (w 0xd3c1358241048e 0x1f7c1338e330666 0x22bc45e8ce30446 0x14f429f801b1172)) (q (w 0x262061c0051166 0x10fc2228f1d0c7a 0xc6406180051166 0x50c086803f0152) (w 0x2d6c0c68045027a 0x2f5429f88c3033e 0x22cc46088730b4e 0x1fa022c8ad000a))) (q (q (w 0x1e1449c407f8ffa 0x1114236873900ce 0x2a2c13f803f00fe 0x1140738f650286) (w 0x22bc45e85a717aa 0x67c5ad801b1172 0x22cc29e8873115a 0xa0c7194045800a)) (q (w 0x19c49c871700ff 0x2a2c13f8315007e 0x2d6c0738f650286 0x22947364099833e) (w 0xccc110822f0386 0x22f449c8e3306fe 0x1eec0cf801b1172 0x2ba054c8470fba)))))))) (q (q (q (q (w 0x2f442b8267048a 0x8e410c8097159e 0x43401f83cb0152 0x1fdc2b6813d0286) (w 0x311c3c180990f22 0x16bc2bb8c4519c6 0x14fc4618a67008a 0x14f40cf84d30146)) (q (w 0x22b402e88c10116 0x22e4016887300ae 0x22bc00288b30036 0x9ac0504097917a) (w 0x8dc03181411152 0x69c0bd815110ae 0x20a40bc817702e2 0x2f3c178803d0e86))) (q (q (w 0x63404b80db01ca 0x26c3c18099055e 0x15dc6228c4719c6 0x230c53380450b5e) (w 0x2d6c045853f0a7a 0x6c45c88af117a 0x15c456819f09a6 0xb443980051166)) (q (w 0x116051805d1182 0x1d245368a1b1e39 0x230c5338d810c6a 0x114462806f0a7e) (w 0xb443980051166 0x1162b08090805b 0x18942a782e70fe5 0x122c27e858d0356)))) (q (q (q (w 0xb601688b700bb 0x12ea037c0e904fd 0x1064324408b8e16 0x16ea048c0390ec6) (w 0x10442a786490b0a 0x24478e40978916 0x25c1e0801b000a 0x271c00d81870916)) (q (w 0xcc46087630072 0xb445a80051166 0x15b420088728073 0x19643748a5d1426) (w 0xec2ed88c50e1a 0x25fc45684b50166 0x279c30a8057040a 0x21429f88c1077a))) (w 0x86c24a8039116e 0x22f401688b5138e 0x14459801b1172 0xb)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,168),(4,563017030140936269),(5,66527433515093),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,563017579560869933),(17,4612176957519572533273),(19,16980582613),(21,15369674873),(23,73753182891143735751909401),(24,314474552821496176064613228569),(25,123703179010133),(27,626464763342037829934531534982),(29,4612140935321771057205),(34,16980386007),(35,172881056735802094290874000286575810265134),(37,3911029531088892821543),(38,1876181),(39,9445881522749270048973),(40,1026901538876981348),(42,35738087759892),(44,88512363921416),(45,7637843850511506276487),(46,1843415),(52,16644776003),(54,123709958037664),(55,55531041890309),(57,139102516093015),(59,9408970011955728621740),(60,7424169089927126147656722250580014),(63,3578961118363446878225),(67,140202833854677),(69,4612176957520579371028),(71,1139534415011127380),(73,4685968447862754123823),(82,1144044063160803519),(83,8523368657785120669832),(85,2072769),(86,558512881428783188),(88,12953575613),(90,138552828133500),(91,145691330953243),(92,77380661420849021798850732),(96,15101296855),(100,68725852823612),(105,140202833731774),(112,1139536064412590180),(119,106113610686599),(120,112710210723974),(122,53332421566486),(125,117112150016204),(129,454917993894682649),(133,7822104116319625445429),(139,15101313237),(145,1148557009710751933),(146,66801047699544089108652085),(152,562985691106353184),(162,876630),(170,120406590783635),(171,9224371956933029675195),(175,137454054760658),(176,4021845122214286106644),(180,9445746397715736731808),(181,490947339595644932),(185,986405429000274068),(190,16979255381),(192,1139537709519003701),(196,1148538315999994006),(199,123709353992340),(209,262473817284528615862038634516),(223,9150598488138068787264),(224,32040223829836485148057604),(225,161631296610310),(226,139103322087600),(233,1315106069726666756),(234,382843355748802585),(237,125905424130100),(239,16443547700),(244,2515281263461055152098503842873376),(245,2435136860812551987206),(246,1026915284114505781),(248,8301998720047989596184),(249,4685945929314459148375),(258,563016479982411861),(261,141304223694912),(262,414377898989232148),(269,8322211925),(275,1468287283748200454),(276,4649056922773817245740),(278,127008023109798),(281,16980385985),(282,4686036001857030864941),(283,12483674284),(294,990909028627644563),(299,1384500),(300,1139534415213011092),(301,16980304085),(307,436884902009765913),(311,67798659881706363680014104443079622673),(313,118211594543302),(316,127008694296791),(326,549493036447866899),(328,139103657795686),(329,572025878663061551),(331,15101075577),(332,490925348289355796),(333,12483698833),(340,9335088446873300566118),(342,1153061707440644256),(345,1098998720098902164),(346,15101255873),(348,463922444504342535),(349,136349576364152),(350,51682885181459),(351,1013431976714764433),(362,8302021240249244057760),(363,16980090932),(364,140202833780944),(368,8486515701484524347494),(369,563005484933161020),(371,8302034752147771941024),(380,1040422781911310423),(381,69827377872990),(382,1148557009576755388),(386,9445868003702574022853),(388,1182081070102621328855738443689696616910258208),(390,9297843639466133823521),(391,563000535318700052),(392,572025875709927444),(393,8486529178192438960152),(394,17614096554156082120668584334258864148),(395,68010121097625910757654649),(411,633902378470208089878615564374),(413,864759856120029237),(414,74961518356394068535197816),(418,8264825944947502260245),(426,563003286044237856),(427,68727664648261),(428,4686035998007800537113),(433,8486529200182671515712),(434,140202094542912),(435,1564844),(436,623988277804234894565006475317),(437,1148539963320828054),(438,4021840612566875078672),(439,122608365330542),(443,13540410107939457957927),(445,572010484829118496),(446,38388006918186353922916405),(448,31435871794158843229233184),(451,129757740572709),(457,80273342496835),(458,32040223973969267557703684),(462,108311694327940),(463,109411205955716),(464,116008275722372),(465,124804368744580),(469,3136185197056112009221),(470,1139537163924217958),(471,1459221259950268420),(479,558512880086581315),(481,1026937276964839556),(485,1468220762757849094),(486,1468229558850871302),(494,9297843628468399939605),(495,9408852910117939150934),(496,1035945575865442438),(501,1148538314254712982),(502,563003285574426692),(503,414377898519330841),(514,15101255887),(516,9335178530961013309619),(517,15053020595190753755202),(519,112709740839044),(522,113809252466820),(524,1148556458747240655),(525,120406322233476),(526,140202632470741),(534,69827377619015),(535,46733271146501),(536,9335047914476721348704),(538,29139474259987),(539,69827377635407),(541,117657878691926),(542,1013428127618662532),(548,1148548762098712766),(551,16912449600),(552,38387453479846891496267846),(555,1040455223410819208),(556,1148536666665304217),(561,125901396811813),(562,123709488201860),(575,4686031507602916499503),(577,123709488201875),(579,8302030245798761463872),(590,9445881521099734106284),(591,1648386740299874350),(597,1139547059529613432),(598,1148538315932745878),(600,1139531666433941652),(601,8449171789044414685237),(612,990910679573102740),(614,74357129242571351646634134),(616,9261364524272049627284),(619,968378385436033159),(620,1139533865456238676),(623,110016861820443816769265708),(624,1139533865389334624),(626,15101239429),(629,999917878962077846),(632,140202229817479),(644,1139548160517644462),(655,52232909922324),(660,38387896273771601955930159),(663,382841706414252057),(669,9445746396066469290144),(675,1013429777422925957),(703,38388006931717495716503637),(721,68726724984883),(745,8449622216635909316744),(747,37782953708079925550268453),(754,1148541614467727558),(756,1139532215988371540),(761,129757741613220),(763,74357202849376718119764031),(768,17114652865),(772,468430991934496847),(777,140203236311206),(779,1153061708849963198),(781,1148541614937571541),(786,1013430876867526816),(788,8707854109071898083461),(789,1745043),(794,140204712845519),(803,1139528367697559616),(818,529902414494705247877689942041),(819,8265145765950108827744),(820,77380403053827703516528760),(827,139102718173317),(830,15089828501747556081668),(882,436899747228942415),(883,1148557009576771804),(890,891792999561855078),(893,1062970472298815621),(895,906210194384796718875747663942),(905,118211795853459),(907,15089914069593136472110),(911,139103322169537),(912,9335178535360335151292),(913,1153060608667254972),(919,563017030140862524),(944,1013429777355882700),(949,1751936540138848260),(951,14499438108649850052614),(952,1787965337157812228),(954,1751958533056086060),(955,1823994134176776196),(956,3318039),(957,1842008532686258180),(959,2435051291319650533380),(962,3318025),(964,37480611406061045989883948),(965,563017030409134125),(970,3252501),(977,139103322153165),(978,3219739),(983,3219749),(984,3252517),(988,3252519),(990,3350823),(991,1769972931565568044),(993,1783483730447679532),(995,1819512527466643500),(996,1842030525603495980),(1001,14352044320389790793794),(1002,14499618272979467206722),(1004,139102986444974),(1010,8389484597),(1013,16980222145),(1014,1117016417612955768),(1015,68726724976693),(1016,3318085),(1019,3252551),(1020,3318087),(1022,14942340130748496445506),(1023,2150158273189152981948456065581074),(1024,14610298737421724516418),(1025,222855202075917003446466691076),(1030,468430990323638319),(1035,3318109),(1038,3318111),(1042,3910998008641085620268),(1043,80273342496875),(1046,1026900988382969956),(1047,954843394345042004),(1048,864771401797632064),(1049,1134987379439861884),(1052,9335151509363718848605),(1058,1143994578694602878),(1061,963850593599782998),(1062,1035908187637710950),(1063,684627416702812184),(1064,1008886589873487968),(1070,17114554581),(1080,548888),(1084,1121517267924459668),(1097,5704802357),(1098,140204712976574),(1099,114905475432480),(1103,122609573044256),(1105,88255274419400942188396548),(1106,544992186539229222),(1107,544996034964398118),(1108,544992186538844167),(1112,2150098844208105591415719610859524),(1119,1117016417478754424),(1125,1117012568181407864),(1132,4612122903329531928601),(1144,1013431976244936864),(1149,562985690569318417),(1153,1002751381052680664796064972806),(1155,3837386693622905561120),(1162,1116972980930379896),(1172,15101255893),(1180,14905541226988472623148),(1211,463924093772251215),(1213,69827377741886),(1216,1148539965535903891),(1218,563003286044123168),(1220,37480611406061045989883941),(1233,968358042323173508),(1234,123709488226454),(1236,118761216049287),(1237,1067469668241670228),(1239,12953575596),(1240,495453140528439366),(1244,14610384306913283522592),(1245,9076811514592278274198),(1247,139104932790487),(1250,7932847631706153353351),(1252,1139544861513105604),(1253,10201071640),(1255,1017919075747807296),(1259,118210855846020),(1262,69827377872958),(1263,391830761445163027),(1264,122060287959175),(1265,9408979022453115945148),(1266,8486529217774857560160),(1270,69826371084375),(1271,14631444613),(1273,139104663568468),(1276,262470492037476332793191841836),(1280,1040424431178752087),(1281,1013431426019229760),(1284,140204712829133),(1286,1139529467276443796),(1287,118761551667348),(1292,1153060607593390268),(1294,1108004270019068039),(1297,9335034403677772824780),(1298,130857387475110),(1301,123709488152729),(1304,69827377725500),(1309,2150185501824687082370019671310342),(1311,32989308690452),(1312,123709555261636),(1313,1153045214095073440),(1314,38387896237737305700835372),(1316,1031448573777313925),(1319,9445872500154771898583),(1320,274854729019115366590001463342),(1321,21103644618587364169443821749264351238),(1322,127008023158981),(1325,67294743390343628106073905321132367893),(1328,83015275585544),(1329,572010484829143110),(1331,16980336855),(1332,140752992198832),(1334,16980091054),(1335,67792777977970753722514664202713972768),(1337,140204176105638),(1340,9445746393866840514580),(1342,140753461969069),(1347,562985691106377760),(1349,454899300049461268),(1351,1148554259388268664),(1353,1013430876934627488),(1356,292763115857379348),(1362,4612100396326712680473),(1364,563009333223923732),(1365,563007134804615245),(1367,4612122914324849532953),(1368,10847153946333620658246),(1370,623989790105423748993664680060),(1371,382835108740366361),(1378,140751247114413),(1379,4612122915425703338009),(1381,127006479278144),(1383,122057334636689),(1384,314470321470415540720478142508),(1386,9003033546046249164948),(1388,563003284902903825),(1391,17114833127),(1393,15503999111),(1396,8275485590898055752009130818682912),(1400,468430992672546863),(1402,9002984003701568995476),(1405,118761551667336),(1406,118761685827731),(1410,69825095983126),(1412,9445746394417000456352),(1413,9445872500154570481824),(1420,1153060609606852796),(1424,36573806527539157284364295),(1427,140753327890608),(1430,8301827554674377588872),(1432,7674624745369370722440),(1434,779210706197250184),(1435,262473817100029646079260827668),(1437,134155788370125),(1439,1040455223477338247),(1440,122106193731489567527501856),(1442,37782916828106975730901013),(1444,382843355748802580),(1446,1010196854899879905402200621122),(1450,3173137230899041058820),(1451,9298194966416557285481),(1453,572010485097603104),(1454,7896071221203576725568),(1455,140754603188429),(1457,139101174464657),(1461,1117015317564457080),(1463,1144034165945630846),(1464,936845490254913669),(1466,77380587570814082820317360),(1471,563003285440167968),(1472,69827377741871),(1476,68725651243067),(1477,9150521906049252991096),(1478,1117010915222388856),(1482,81915763957768),(1486,32039854998555396720312336),(1487,127008492937429),(1488,9408979014198187532320),(1491,118210252128422),(1493,1148557008100319422),(1496,1135025313731870844),(1499,68725651284027),(1500,468430992672219143),(1503,1139533859148005463),(1505,3837386691975785865248),(1506,9445701345220748083264),(1508,1148544913673683120),(1509,486445941273698372),(1515,436884902144081945),(1516,141295700901952),(1517,3837386693624248025165),(1519,140203236540631),(1521,108864805675144),(1523,414377896640176147),(1524,572025876515348512),(1525,108312969494662),(1529,127008023158934),(1530,269902968640626434002379194434),(1532,140204712960188),(1533,139103590424764),(1534,572024229395554366),(1535,69826370846779),(1538,119861197504711),(1539,136348636741648),(1540,572024227247915055),(1541,269902968788186869195566759980),(1542,4095636594410358423596),(1543,1013431976446238880),(1544,140752589643984),(1545,9408807865323961450646),(1548,17114833125),(1550,2150170653798176453410861072367660),(1553,118761685926023),(1554,68726725025851),(1555,21103644601263457654040081686669410348),(1561,139102718173331),(1563,136354073288824),(1568,50583239294995),(1569,981897982156251301),(1570,122408425186410819356295234),(1572,135255434059942),(1573,15503335559),(1574,50583239565331),(1576,139103590424753),(1577,563003286044188704),(1580,8523395679381877997718),(1582,1108004270019068111),(1593,98531513050719486512644174),(1597,468430992672694351),(1603,15089733919008555704326),(1606,468430992873914404),(1607,1148553160413692102),(1609,563017030878896181),(1610,135805055565988),(1616,17114833085),(1619,1153060609606852828),(1627,16980287681),(1636,9335065929424920166576),(1645,1153045214564901024),(1647,1116972981131706488),(1649,123314344747336099095494722),(1652,9187469459386929922181),(1653,37480611406062145702838309),(1657,120960776315013),(1658,175654130839355399),(1661,15369609380),(1671,140754602811582),(1673,14942245541958624911366),(1674,123709958095064),(1677,129757741752484),(1678,9335065929974743187604),(1679,116004785676310),(1680,436900846203306001),(1682,9408947481311798935702),(1686,1153045214430666912),(1687,15503909077),(1690,139103590695076),(1694,144294180267732053650733324577071138226180),(1695,121510330744965),(1696,122601385541654),(1697,9408956494009484279928),(1699,139102651064525),(1707,77380661308244735987212496),(1710,69825498636355),(1711,1099005318040944804),(1716,130857387614374),(1719,1013431976714764496),(1722,562985691106394148),(1723,923334691372802184),(1729,9335151498367663227076),(1735,15503843494),(1739,123709555245192),(1742,140204712960220),(1744,140204713083100),(1746,16980582615),(1747,9335178535360133562461),(1748,29140346839060),(1749,8412399899736201928725),(1750,548928),(1764,10847153946333888954374),(1766,139104060408001),(1769,981897982155882520),(1771,2576128491667288936085707345477676),(1773,563017029805056045),(1776,139103120875733),(1780,9445746396616225063105),(1782,122060220809414),(1783,15101239489),(1786,572025879535558743),(1791,3468379737510098706453),(1798,563003285440184340),(1800,15033172032),(1802,139103590686896),(1809,1139532215585603648),(1812,563009331411722260),(1816,4685909895017532907553),(1817,436884902143983641),(1820,292766964148019217),(1821,382838957635182617),(1823,1022438075987951764),(1838,846779545021481100),(1839,1008926177124515936),(1840,140754468847821),(1842,1139532215585275928),(1845,119687567288493311217205314),(1851,262474421489161483201370275844),(1852,382835107062530056),(1855,1153060608197533870),(1865,69827377856572),(1872,572010485164728400),(1873,9335092953771664892092),(1875,68723436593188),(1876,572024229798355023),(1878,32947139744644019507281964),(1880,140203236565158),(1881,17114833121),(1883,1012666085185398941849200246788),(1888,441403896880578610),(1891,572025877991931983),(1896,1567320846489067599),(1897,1139531663681945745),(1900,17114325164),(1903,68726725247027),(1907,141304223498304),(1912,1319609671501783044),(1913,141304223744096),(1916,123155436830816),(1919,1135026966690889852),(1920,3837386691973973352455),(1933,140754602934444),(1941,14905446628856040955950),(1942,563009333223759925),(1951,6494042131851214160008),(1954,144128933447737351),(1956,88255274473445787856699396),(1959,37480611550193828399530053),(1961,10847153946334090280966),(1962,123615875086315979421130761),(1965,17046683712),(1967,436884899660726280),(1970,382835107532316694),(1973,127005137092758),(1985,3874271165776117669908),(1992,247613700556247612757293187076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2536143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dba00dc55d1431 0x13f45278a431616 0x1cc1748972805b 0x1c7c49f817d125e) (w 0x15e17b80048073 0x2452042c2971275 0x1ae002807500d6 0x114203ac2570009)) (q (w 0x24621b864d0af6 0xc4a04bc1d90009 0x1512015c5fb0056 0x7e40024099903e) (w 0x28629f8aa88137 0x28e497817d127d 0x218203ec07d0009 0x12054c85f02fa))) (q (q (w 0xc03340af85da 0x27bc1f940b3822a 0x30e0fd8004817b 0x86a062c1db0009) (w 0xc0c5ff40c787da 0x35632e8d6881a3 0x301206bc59d0ccd 0xf5c2508d47006e)) (q (w 0x3662268c0c806f 0x37e42a819f10c5 0x3a60cd81a11101 0x15f2075c1f70009) (w 0x1d7400d40f38a3e 0x3e62b385e88037 0x355a07ec6c11391 0x85c00240ff8ea6)))) (q (q (q (w 0x32606483548203 0x232a083ca010009 0x106c20a8073004e 0x133a013c833081e) (w 0x42636180db0ace 0x9c42584f71b05 0xe84419839d0d86 0x6745b18018804f)) (q (w 0x3f441688270346 0x20bc07383a3073a 0x20c2089c833004e 0xc7c0d18113033e) (w 0x3f44168827041a 0x20bc07383a3073a 0x288a089c833004e 0x103c20d80271346))) (q (q (w 0xc5208cc833082a 0x14f408dc7fd1e56 0x44c5ad8bc3120e 0x18542328851033e) (w 0x40c0738393104e 0xe8c1ce80fd105a 0x24544178119109e 0x106c0138a231b4a)) (q (w 0x1bd44198415081e 0x20cc1cf80ab1062 0x17940898850823b 0x464427839f0742) (w 0x106c511811d108a 0x9c4198415081e 0x2f0c483811a8227 0x141728831033e))))) (q (q (q (q (w 0x1854089853d0a6e 0x179442688510b92 0x39c08e884517be 0x20b448a8119109e) (w 0xe8c41380fd1b4a 0xe841cf839d0726 0x103c419841b1446 0x9e013882f082a)) (q (w 0x3f636b81211a49 0x2b2089c21b077d 0x162c1ef40ad8436 0x46e099843a8233) (w 0x35a08ec3ad0551 0x3a406f40d78b1a 0x3a6311833a81bf 0x86a077c1b301dd))) (q (q (w 0x141c584411f958e 0x3e0078050824f 0x357a028c61d1d59 0x24a4664412d8d82) (w 0x4ee102821a826f 0x302a0a3c61f14a1 0x1d2c19b414d8c3a 0x24e131809282a3)) (q (w 0x30220acc6150dfd 0xf1c048415b8dd6 0x5761ac821a8123 0x2c82072c0e50755) (w 0xa5400241638b92 0x5b60eb800482cf 0x120b7c29d0009 0xa7c002417185ca)))) (q (q (q (w 0x5de145800482eb 0x120bcc2890009 0x20c00240818102 0x1c603880048107) (w 0x120bdc2eb0009 0x1ec002417d83ba 0x5fe103800480f7 0x1d2002c2130009)) (q (w 0x13f45204027804e 0x77c06285f4830f 0x64e04d8610831b 0x140c0cac08307ed) (w 0x6b65ca8af4832f 0x6b434c8a6109dd 0xe7c1ce8b7f105e 0x13ca0d6c0270742))) (q (q (w 0x65c42783a114c2 0x15b436f839d073e 0x18427b882f18a6 0x16c423583f507e2) (w 0x106c0c38e5f004e 0xe741cf840f082a 0x6c60408be2835f 0xfc4030846b0359)) (q (w 0x14fc41784f707ee 0x6c400c819d035e 0x61c72f8197109e 0x103c1cf8027073a) (w 0x14a20c3c4150836 0x1b1c2fa41978c9e 0x6be36a8c8e835b 0x2f5c14182a50451)))))) (q (q (q (q (q (w 0x6c400c8d7504ce 0x374c02681ed0472 0xe7c0e4839d104e 0x214420a841b081e) (w 0x6601383290e52 0x212a0dac50d0329 0x18540dcc1870016 0x15c41841bb905a)) (q (w 0x20bc01381bb0966 0x15e1ce839f036a 0x3f600580fd1095 0x15c062882d0c2a) (w 0xe841ce81b5105e 0xe8c1cf81af109a 0xe7c1d080fc80af 0x18540c6882c81fb))) (q (q (w 0x6bc426839d01fa 0x2e207ec3a3073e 0x1a6c31d86790cde 0x17cc64a83f51062) (w 0x20b404184b30bea 0x21341ce80270c2a 0x15c1d1839f035e 0x20ba02bc1b901fa)) (q (w 0xe7c1ce8057036a 0xe741cf81b480af 0x214451583168173 0x21142358ea081fb) (w 0xe74041805707ea 0x212c013853f073e 0x15e05c882f030e 0x3f20c6c6dd0325)))) (q (q (q (w 0x103c20d841500ae 0x65202bc0b9073e 0x2454289839d073e 0xe7c306405780ae) (w 0x2e642283a30cb2 0x8c2ef808b03a9 0x1c2c2f1408b81ce 0x3f616282c70d26)) (q (w 0x14451d82b91489 0x21140ad8ec71bae 0xa940d58d2d0ea6 0x90c383842b0d2a) (w 0xc3c71482c3058e 0xca42ad84c901b6 0x209c1c98def1062 0x9c02b884f073a))) (q (q (w 0x2d020c9c1871096 0x64a0cac19b11f6 0xc4441241938a0e 0x6e60b88830836b) (w 0x26e4143854104dd 0x1dbc3b8877b0f96 0x32451d80e301ba 0x2364130819f0652)) (q (w 0x213436a80b88377 0x6b441681bb02c6 0x2a1c42280190262 0x67c05789150062) (w 0x9c41383930372 0x64c42883a3073a 0x61c4258057109e 0xcc08f88508033))))) (q (q (q (q (w 0x61c4258057109e 0x245200cc019105e 0x6600c8027815e 0x58c48387711371) (w 0x2e600c807480af 0x2cb2007c00f10c9 0x64e0448175037a 0xb120d6c8a712ad)) (q (w 0x6e6071813f003e 0xda20e3c09b0201 0x122c4a585b10a6a 0x12b462141d188d6) (w 0x1a0c34484670ed2 0xfd427e83b30bda 0x61427941d787f2 0x25406f84a703a2))) (q (q (w 0x123c24584811dfe 0x42c47a81d708ee 0x25c062817102f6 0x2d436f86e10202) (w 0xd9c26b4095809a 0x5dc0b382370562 0x4d403889c5012a 0x34009804d016a)) (q (w 0x135c0c58c58801b 0x1c405a8135138a 0x26c36e86110d66 0x60c036401387b2) (w 0xbe439c894b0ada 0x2fcc16d893d069e 0x1acc512864b00a6 0x184c4ba86dd0c22)))) (q (q (q (w 0x1c4097805f07b2 0x2d5c009809b07b2 0x341eb80b48027 0x360758013009a) (w 0x252c1ee830d0285 0x61c67d848300ea 0x1ec0408005111a 0x2d449680610106)) (q (w 0x64c21e4005809a 0x252c0ba848f1aee 0x6640cd819f10da 0x14e34a8f908027) (w 0x25625c8427075d 0x1dac3f884991882 0x14c7a487ad0f66 0x50c09e80e5007e))) (q (q (w 0x5c447a89170026 0x5ec446807501ce 0x13449680b5000a 0x13944a540058ba2) (w 0x38fc307401385f2 0x4c4ba86591a7e 0x3161dc8d8f0dba 0x18ac05c4035806a)) (q (w 0x145ab80350217 0x1ec0854035927a 0x31201ac0350202 0xb6c086813d01b6) (w 0x8dc15886dd1db2 0x25d2062c93d111a 0x18ac41980c50026 0x21b40bd888d0336))))))) (q (q (q (q (q (q (w 0x5d40bb816711ea 0x2d5c49e803502de 0x1ec5d84013800a 0x295427b8bf307ee) (w 0x145ab801307aa 0xd624584568027 0x192c5d3836f1bd9 0x35a432c89750d66)) (q (w 0x1b741ea86110d62 0x145ab8013016a 0x22a40208e78800b 0x14dc5e183088027) (w 0x17240cf81a30a7a 0x26c00680048083 0x344c6208776800b 0x13cc1f184ec801b))) (q (q (w 0x7c54c88b0818b 0x3d941638143007e 0xb5c479825d01ce 0x259418f834314da) (w 0x23d46d288e6825f 0x19344d8413585d2 0x59c0bb82368307 0x68e29f8f2c8317)) (q (w 0xcf2041c0830291 0x159c27b8a0d1846 0x1d245af41498942 0x75e2c6891e83a3) (w 0x766446807310f9 0x134c0c080730239 0xb0c01281d283b7 0x1efc19282a51d4e)))) (q (q (q (w 0x3dc05c41dd8f5e 0x12409f41df820a 0x33c26440438086 0x1ec72f88510a4a) (w 0xfdc240847700e2 0x34fc679404987e2 0xf640618a24819f 0x17340be8a488187)) (q (w 0x29e1ea80a682fb 0x28fa076c28d01d9 0x193c4ee41e1864a 0x2bc460e41e386a6) (w 0x2b4439a89b105f6 0x178a0f2c6eb0b92 0xae20f3c631039a 0x1344f241ed8aea))) (q (q (w 0x48e36b812283df 0x1bdc533804f1cbd 0x252c27086d70c6a 0x18d40918e2283eb) (w 0x402091cbf91b3a 0x1964061416d82da 0x7de0268b568187 0x314431b8b7517f5)) (q (w 0x14d43168dcc83f3 0x13ca0fdc4bb0bc2 0x67409e810d0b2e 0x7ec1d281b110de) (w 0x40e25380e70206 0x6c62ae854d0ec1 0x1a220fdc23311c9 0x5620fec63b02ce))))) (q (q (q (q (w 0x56645289b106ee 0x19645e48a7d00ed 0x5c00a801880ef 0x34c39f86fd0022) (w 0x2e200cc6d70b16 0x4600b80150022 0x83200ac53b0b22 0x5a200bc31f0a6a)) (q (w 0x161400841698a0e 0x7fe09381690b1e 0x20f2100cb5d11c9 0x42101c1d30f62) (w 0x3b02102cc1307d6 0x118c25d42078a36 0x14fc07383ef0142 0x252c3a481f48413))) (q (q (w 0x80e10184de83eb 0x34c107c6170021 0x27400840d38ea6 0x299c0278010813b) (w 0x1b5c37b87490c6a 0x6240788c04809f 0x13c409084590106 0x2b12041c1a50a06)) (q (w 0x18fc78d40f182ce 0x399400887230b2a 0x74465087490c6a 0x12cc4414121911a) (w 0x3d220c4c1210076 0x258402081a59de2 0x310425c853d009e 0xfc5aa82a70932)))) (q (q (q (w 0x3d940a18a9901ca 0x67c0738aaf0a5e 0x224c26981450312 0x1ca45ec8bc48083) (w 0x82404588ea8313 0x39c0c4853f1552 0x5aa020c04110ee 0xb1c04581898486)) (q (w 0xca4714842f03aa 0x22041a281f50117 0x106041804111d2 0x12e429e80290349) (w 0x12cc09041a5896e 0x12640d241218626 0x3940298b55156e 0x18540a1813d007e))) (q (q (w 0xdc45d58961122e 0x67c0738aaf0b3e 0x23d2090c4d30242 0xd8c43b82090246) (w 0x6245a441218242 0xca4714842f058e 0x167c1b88bab1296 0x250c47483450c2a)) (q (w 0x10604180410242 0xdc40998c0f0409 0x20e27e858b0356 0x1892045c0e70115) (w 0x14d406041218916 0x48e31a81b08183 0x8a2020c0830081 0x58c401408383c2)))))) (q (q (q (q (q (w 0x2edc75382030bae 0x8a437782a5184a 0x98404180dd01c6 0x236454381310192) (w 0x1ca4027892d0652 0x249c0cf88f909a6 0x20e472817b10fa 0x6260f080511c51)) (q (w 0x8a437782031d4d 0xa1c56c818901c6 0xdfc13081dd0f96 0xca40cf813104ce) (w 0x249404189208313 0x157c00c40838082 0xca43a9837f069e 0xab40cc8123125a))) (q (q (w 0x13f4245875301fe 0x6602088e50106 0x1c5c3fc884900f1 0x17244838bc31e56) (w 0x1044838a3a8083 0x2d401f8ba11266 0x39c5578f650286 0x24dc0bd887f033e)) (q (w 0x1ca40058931126a 0x306405a40419126 0xe5203cc9330966 0x68c07489770852) (w 0x86c24a813b018e 0x2d45fc89328107 0x31e18f83290436 0x31c217808300f1)))) (q (q (q (w 0x252c045888080f3 0x1e2041c4e102f6 0x12cc4a740798c2a 0x1e408e89610076) (w 0x10600c80410106 0x21fc0458eb30169 0x64020803302f6 0x5ec10488768083)) (q (w 0x191c4748363016a 0x1b8402081bf0402 0x343c10740418032 0x1b641b8874903a2) (w 0x6240b181ba80f3 0x24b40cf8a870262 0x24840bd887d00f2 0x249447c89270e52))) (q (q (w 0x6402088e5123e 0xb0c40682288033 0x3c478d404183c2 0x164c1b8875301a6) (w 0x6600c80798db2 0x3722045cc110021 0x31e2e481630796 0x323200cc01900e9)) (q (w 0x153c17340d38042 0x20415f81bd07f2 0x50a078c4fd091a 0x6207fc13d1eaa) (w 0x3e0c0d2401982e2 0x196404d8d68823b 0x2b7c05a41238032 0xec6d5413b8032))))) (q (q (q (q (w 0x14fc259830f02f6 0xee091813b0106 0x239c0bd811f10ed 0xee091803b11d2) (w 0x122c03b8a7d0939 0x1de3a986590daa 0x6201dc0190076 0x282041c03b0c02)) (q (w 0x234598413b81ce 0x20c03a41a3834e 0x11240888d408107 0xdfc098834f0376) (w 0x67c4968a870652 0x21f40c08923078a 0x239475886130c1e 0x1b54300809b02f6))) (q (q (w 0x196449088f9124e 0x20c091891f0032 0x6603a801900ee 0x20e16283870975) (w 0x2c2c24581190b85 0x58405041238e96 0xc945c440a18a7e 0x6f620e801882c3)) (q (w 0x74610e814d0fdd 0x2ea0dec59f0379 0x2760d38d77013a 0x11f400840bb82ea) (w 0x7560ba8d77013a 0x42068c0d10f11 0x33ac16241dd8ad2 0x5ec44542018586)))) (q (q (q (w 0xa41ca42039b4a 0x8260d381d4840b 0x21ac03e8a6703a9 0x102203ec1990342) (w 0x1f444541a18d5e 0x2a2c102407d833e 0x21aa0eacb49058e 0x75204ecc07013a)) (q (w 0x14dc67189f90e2e 0x244c4b281d58a7a 0x2fc05c420581ce 0x2e9c3bc811501d6) (w 0x3d940d08939007e 0x1bec0978a990286 0x81421f88cb0c7a 0xd441a98a67186e))) (q (q (w 0x244c4b284d3069e 0x80c073804f12e6 0x2fe29a8da500fa 0x1ce2097c05503a9) (w 0xe0c14086830c96 0x299c61b88cb0c7a 0x25cc2bb843f00fa 0x244c4b2812f009e)) (q (w 0x369410180e7017e 0xa04141809c809f 0x80c5338e33186e 0x13e6d280bf009e) (w 0x30dc60380bb10d5 0x13c0a4892a80fb 0x1acc5d3404f9b4a 0x9a04ec09b031a)))))))) (q (q (q (q (q (q (q (w 0x13dc6798c230c56 0x14fc49584a10a6a 0x61a013c04f12e2 0x140436880f7143a) (w 0x128443c8ce90942 0x9e0578026809f 0xba05dc5970021 0x250a05fc5cd0c6e)) (q (w 0x20459a412f8522 0x163468a408d811a 0x2bc29a80271292 0x2bc013894909fa) (w 0x13e29a804e804f 0x9c02782e911c9 0x23a429f88f4809f 0x26fc02782e90293))) (q (q (w 0x1c1409a404f804e 0x239209ac02709a6 0x13e409a82e90292 0x3cfa027c027009e) (w 0xd841c8413582f2 0x5bc1a187d90352 0x23cc29a820b0293 0x6420bcc027009e)) (q (w 0x4ac0a7824d0162 0x275c27540b18352 0x2c627b8cf30162 0x2dac3898cdf15f5) (w 0x13dc6798b8d0162 0x9c47985351256 0x2c64a489710a7e 0x2c20a7c1551809)))) (q (q (q (w 0x37a2027c04f02f2 0x1d9c29a84fd0916 0x2bc027802711e6 0x15942a98010804f) (w 0x2c603d816c809f 0x556192832d0f85 0xee420b83cf0179 0x53a05ec0cf00f6)) (q (w 0x2e427780f70e26 0x2f436f8c23171a 0x2d5205ec4a109ee 0x50c031806517ce) (w 0x134c533807d1eca 0x39c0cf8913004e 0x2f44958aaf12e2 0x5c44a4888b11e6))) (q (q (w 0x317406780b8817b 0x128436f862b1846 0x5c447940cf89ee 0x26944dd8010829f) (w 0x57c008416d89fa 0x714602813682bf 0x4de27e875d149e 0x25c20bcc0450179)) (q (w 0x53c0138179061e 0x2f4494892b01ce 0x8da013c17b1116 0x2f609a8a6d1cba) (w 0x9a09ac5570021 0x45c4a44027815e 0x209208bc56d0aea 0x5e62bc897b1702))))) (q (q (q (q (w 0xb620e2c69b09a1 0x123c5c541d58916 0x8160ce8f448407 0x1b9a101c20310d5) (w 0x1c3a105ca09151e 0x83e3758a3117ea 0x4a415d806b0325 0x8462c38ace80d7)) (q (w 0x1cfa109c09b1ed5 0x232c08086fd05a6 0x2c9c562841904a6 0x1b64245816703fa) (w 0x25ca10ac7531e36 0x27cc2b381170dce 0x24ec4b8821b0956 0x39c0a141178ada))) (q (q (w 0x19f401084b8842f 0x12540738217027a 0x8655285430816 0x21ac086808d159d) (w 0x23c449580210336 0x2524245856d0356 0x45c2bc857b0aea 0x244c4b280271276)) (q (w 0x642046c14f1116 0x64c0a983670576 0x66c435807d0346 0x4fc03085790042) (w 0x24ac073857b011a 0x122c2b681ab11e2 0x45c49d85751292 0x2594445814f004e)))) (q (q (q (w 0x2b6473540219226 0xa6a046c0650ee2 0x21ac0d38b8b06d6 0x434088810f011a) (w 0x244c3158143027a 0x30dc0cf856d12ca 0x53c557892b10ba 0x844b9888b022e)) (q (w 0xb8a046c0271276 0x19f40a9c40b0a82 0xca44b289130282 0x24ec2b9856f033e) (w 0x2abc495804d12aa 0x38c0138117029e 0x54a0c8c88b011a 0x1f40a9c063190e))) (q (q (w 0x21744aa808d0322 0x15cc557892b009a 0x24ec4b289130ade 0x9c08b83291116) (w 0x2360108973029e 0x22fc465898119bd 0x59c20c8ac500f6 0x3c6c245821503fa)) (q (w 0x45c382856d0ea6 0x25240108973004e 0x4445294021811a 0x2594489813d06fe) (w 0x67c255804d12aa 0x24ec4b8888b029e 0x5d45c5408d804e 0x222c7af814e822f)))))) (q (q (q (q (q (w 0x646032877682eb 0x1f0c49c864f0e71 0x7f603287710eee 0x21ac08bc48f022d) (w 0x5d409e811103fa 0xc9c010819f13be 0x2594315808d0642 0x6044af84ab1226)) (q (w 0x53c013893b12e2 0x36844b9408d9116 0x24ec10d89f3011a 0x9c4b884ab0ace) (w 0x1d743d18668811b 0x159c04689490916 0x23601389710956 0x244c4b98a5311b1))) (q (q (w 0x67c09e811112ca 0x2554013893b0652 0x53c557892b009a 0x34f20bac88b011a) (w 0x67c09e810f03c2 0x3d7c54580650652 0x217403e891312ca 0x2554013893b02ea)) (q (w 0x234557892b009a 0x6520bac14f1116 0xca403282158eee 0x1f40d18210842f) (w 0x85c0d1c86b0916 0x434088814300c2 0x2594489813d13be 0x5d44a480271276)))) (q (q (q (w 0x25cc0a7808d1116 0x301c03581a2811b 0x1394085406b90d6 0x5d403589488217) (w 0x53c445808d0336 0x5d403c894880d7 0x347c267406b80d6 0x16e1e9805a80f3)) (q (w 0x61404f8a6d02e5 0x378415983e300be 0xaec075805b1196 0x18ac1d883b9073a) (w 0x504030807900b7 0x27cc0cf80db0042 0x1ac073892b0ace 0x222c0a780271276))) (q (q (w 0xdfc71c893880bf 0x1e4140820280f3 0x17c0888777070a 0x37407189651226) (w 0x9c49d862b033e 0x39c495814f12e6 0x7f202fc88b00d6 0x133c251807d00c6)) (q (w 0x2594489806100b6 0xa0c435405b8ace 0x24e412e8e331da6 0x4443b887770f86) (w 0xc9c190805b0282 0x844b2891300be 0x67c06e80e301b6 0x39c495856713e6))))) (q (q (q (q (w 0x24ec0c0895f00d6 0x222c0a78973004e 0x17e083895e80b7 0x259402f8e7709c5) (w 0x26141aa80dd01c6 0x67c013893b12e6 0x222c0358021029e 0x85202fc05b12e2)) (q (w 0x45c435805f0222 0x37407189651226 0x16c4b883290c56 0x9c49d814f12e6) (w 0x222c03580e71256 0x6ac3f688f080b7 0x16c4a4848b031e 0x1ac073892b01b6))) (q (q (w 0x159c105405b9116 0x1ac073892b13e6 0x257a02fc05b1116 0xf141e38e3f035e) (w 0x10fc46584e30762 0x18c0a9814080c7 0x259448985ad0a6a 0x67c010835501b6)) (q (w 0x1344aa80271276 0x53c02f89710652 0x39c495885d00fa 0x18e02d888b00d6) (w 0x232c21f89850815 0x102a046c9651226 0x19f4046841f1a42 0x2594489807d00c6)))) (q (q (q (w 0x67c010835501c6 0x17c4b880271276 0x39c495885d029e 0x8602d888b00d6) (w 0x184c5398ad50c1d 0x9e36c86590136 0x25240c78d43010d 0x39c495805b0042)) (q (w 0x5ec445806b01b6 0x14e40b04021815e 0x1ec03880b880b7 0x18e16a801080bf) (w 0x39da035c6651261 0x1c62a085a9057a 0x220a03dc1290171 0x26a41f0407d809a))) (q (q (w 0xeb44b0408787e2 0x23e047885e811b 0x23e204fc23311cd 0x7ec49640af9126) (w 0x38ec0e082c6822f 0x180c02586048253 0x27e04f893c8097 0x36c0738259125d)) (q (w 0x54e2d182c2829f 0x5ce4b181bd1269 0x84a0bac365127d 0x10d40e481c702ce) (w 0x2fa0c2c10d16aa 0x6f449e40bf8d82 0x41c04641a392ea 0x175a0d7c02109a6))))))) (q (q (q (q (q (q (w 0x5c447641c18ffe 0x277406c897a838f 0x36618881e1104a 0x7ee30f8df51289) (w 0x3dac4a0817d1df1 0x24e404d82390f16 0xc452d89431242 0x10ac1ba80e906fa)) (q (w 0x1bac64983291462 0x23dc0de88e682fb 0x24c40de894c83fb 0x258c0ea82e08407) (w 0x7040e8420b8042 0x3a9c3f781610a72 0x193407941c1854a 0x1f1c4ee897b103a))) (q (q (w 0xd4c71940f3904a 0x7d44a641d18126 0x6f44b641f58042 0x6f448d4211926e) (w 0x6f40a7421591fa 0x2efc4a5414f8042 0xcb414c8152842f 0x68c0a781f482a7)) (q (w 0xa8c5d3414f8042 0x7e63af81f88433 0x309c4fc85a917d1 0x8763758ea90a72) (w 0x258210fc5c903cd 0xfc0a1412f825e 0x27c4984223827a 0x89608b8920813f)))) (q (q (q (w 0x2532117c5670961 0x68c04f81bd0072 0xfe4254805e8073 0x13f4245858d09d2) (w 0x2ca118c3d50db6 0x2ce09e81430446 0x24ca119c09b1449 0x23b211bc959037a)) (q (w 0x239a11dc9610156 0x8ec697823d8156 0x29a407c8148847f 0x8fc472816f0ebe) (w 0x51a0a4c44f0476 0x1bcc181853d17fa 0x2d543c480d1189a 0x88c5ad80e51162))) (q (q (w 0x346073813d0286 0x20941618e310419 0x8ca106c0e70f12 0x1bcc10087350c96) (w 0x39c068820d054a 0xfd4622889681a3 0x14f419883a50fba 0x32c62682c30972)) (q (w 0x1840728b55054e 0x39c09e81430446 0x83604082088403 0x4cc42d8c590b2e) (w 0x8040ce80ab0136 0x344110823d07aa 0x524227823d07aa 0xad44a140d18476))))) (q (q (q (q (w 0x8c4708414991da 0x34404f823b0403 0x40c3f5801081a3 0x8dc1ea8cb7125e) (w 0x5bc01c81f914d2 0x68c0fe86db037a 0x3440b9817517b2 0x311469040d18042)) (q (w 0x1fa081cf2b13f2 0xb0c29e810306a6 0x2d5443382a7189a 0x88c03080e50412) (w 0x14bc0a1813d16b6 0x33c533892501ce 0x840cf808d12c2 0xd2c07c872080ff))) (q (q (w 0x8b46b486ab0d3a 0x26c0c681330426 0x227c27940f987aa 0xc7c1d28ea307ea) (w 0x313416184b90a6a 0x4345aa82a70196 0x4f4111806101ca 0xf5407c80e70286)) (q (w 0x59c56280ba8207 0x4cc109822d18b2 0xf5408187690136 0x169401086e10dbe) (w 0x2e43558ae28177 0x59c31f80b10a12 0x18a2081c09b0456 0x128c07d89ef0c7a)))) (q (q (q (w 0x46c09e83b90212 0x40e0818f6b021a 0x42604d862b0ace 0x88c03080e50309) (w 0x247c0738143027a 0x26c36e8c490212 0x67c03f80bb127a 0x336a03fc72906ea)) (q (w 0x17dc39c40bb8b1a 0x2c4325856d0b1a 0x35a462c86b302ce 0x26c0c681330426) (w 0x772058c3d50db6 0x29b2084c7210aaa 0x1d7400d8e610cba 0x1d74624808b0037))) (q (q (w 0x22e04d86dd0916 0x4bc058893d1262 0x42203fc0d100fe 0x35a4355869d14da) (w 0x26c0c6822d01aa 0x2c6010817307aa 0x2f5c18f812505f9 0x6444a86c3069e)) (q (w 0x5cc1ba80b1127e 0x18402c40b18042 0x6f40a78035005a 0x840d18ef303ea) (w 0x640a881fe805b 0x7d4779802d127e 0x1fc0b981a30162 0xb60a2802101a2)))))) (q (q (q (q (q (w 0x224c02f80a711f1 0x1a447e83d515fa 0xd601086e11212 0xa9c21a80cb0239) (w 0x50c01f80e516aa 0x249402cc0e71eca 0x71c097819f04b6 0x1a601a802d12c2)) (q (w 0x1c8203fc0ab11c9 0x1aac34e8e2314da 0x273c512822d01aa 0x113c1ea80ab1596) (w 0x67c02c40a780d2 0x16407c892c80b3 0xd401680a71a5e 0x295402440a780d2))) (q (q (w 0x2fcc4948b9f09ee 0x6c008404987aa 0x248400dc279080a 0x6e00d89408163) (w 0x2d5421a80cb1f05 0x39c09e8143007e 0x299c10640d180de 0xf0a07cc0df01ab)) (q (w 0x29043ae8b0b0a8e 0x66407c84fd04f2 0x2c405f801b01a2 0x1402483d5006a) (w 0xb403480a70402 0x24f2002c021006a 0x40a00dc005047a 0x247c2b3862b1892)))) (q (q (q (w 0x67c02c809b0dba 0x24d401a802d0036 0x2cfa00dc005127a 0x22c49a402d80be) (w 0x1449e801b1262 0x18ac016810a800b 0x6bc10b801b8a0e 0x84269808d016a)) (q (w 0x13c0ef8026805b 0x9e04d8d8f0186 0xb605a802d12ea 0x1426981db011a) (w 0x8bc49240058042 0x4ba024c0db01ce 0x36a40e3832704ce 0x23a024c9610092))) (q (q (w 0xd9c5d3404f8336 0x26c0c686b300d3 0x1402483d50472 0x22408280bc8093) (w 0x2260d3862b0172 0xe9449981c90259 0x39c5a48a8b058e 0x2046258089123e)) (q (w 0xc9c11c8e3910c2 0x2340028181047a 0x24f2002c0210092 0x1240468005005a) (w 0x2ac47540058042 0x20c18f8da6805b 0xbc35580e70586 0xc7c21740498d82))))) (q (q (q (q (w 0x14d429b83950e4a 0x3aa425c84b7084e 0x1aac024868f0d2a 0xb43608637005e) (w 0x1fd4063404981ce 0x14f467187d50f7a 0x5145ad8bc3166e 0x35442d40898b92)) (q (w 0x224024408b833a 0x12607381450042 0x20c017831f1071 0x14c36086370586) (w 0xfc024861506c6 0x22c7b2814301ca 0x17ec03f80e70156 0x84002825b015e))) (q (q (w 0x20e0b881fc8093 0x12611e80210092 0x12410d807300fd 0x2b40a240498042) (w 0x17245e180c680ff 0x45403282a71e92 0x1fe43d887b90166 0x1f1c3e187850ef2)) (q (w 0x2a6409e81430446 0x2260cf802100aa 0x9ca03ccf2b00f1 0x446028beb0952) (w 0x171c2f78b3b1a6a 0x1ddc01e82051772 0x1b040e8819f00f2 0x1ddc0b189231356)))) (q (q (q (w 0x299c106885f00f2 0x22407380e301ba 0x2bc269819f03a2 0x124010807f04b6) (w 0x3014139408b800a 0x34d467d86b10022 0x3142ce8010811b 0x1acc35a85ef1676)) (q (w 0x23404b817f00d2 0x1b0436f813314ce 0x185402c89231356 0x134c12d80af0116) (w 0x1a601080050092 0x32c21a89070349 0x1645aa8089054e 0x3d940a180e5007e))) (q (q (w 0x85412d892f01ce 0x134c0de807f00d2 0x1240cf8021000a 0x50403c806680d3) (w 0x1dbc5aa87770f02 0x374026893302c6 0x67c0e8808901c6 0x22e010807311fa)) (q (w 0x22c30a804d1265 0x222045c02100e6 0x1e2053c91f01ce 0xfe405480611206) (w 0x126c53183c5041a 0x16bc0f4846b0a2e 0x15d40f6837b057a 0x67c0e880a70436))))))))) (q (q (q (q (q (q (q (w 0x247a030c08b015e 0x7a2053c0af00b2 0x86c2ba837b03e6 0x2bc28a8061014e) (w 0x67c2d286e10116 0x8403480050092 0x24da024c02100fe 0x159c6d04061815a)) (q (w 0x8403986c3127e 0x22e00c80a280ff 0x84034804900fe 0x4ac33b81868093) (w 0x35c01b89e109d6 0x2ada01bcd4709ee 0x14e07380531146 0x2ac77380bb11d1))) (q (q (w 0x2c6400b8ca680d3 0x1b0431b802f0d56 0x39c30a802d1dce 0x32c04a40178042) (w 0x1ecc3b587f1001a 0xb607380530f5a 0x111c4c4847f0e71 0x3d3c3798ad10306)) (q (w 0x2f6c34b81cd040e 0x10d462682c30972 0x8407382a70196 0x3940168b550b92) (w 0x39c09e81430446 0x10c00988a4805f 0x1a2009c02101ce 0x134c00b802f0332)))) (q (q (q (w 0x134c0a28037044a 0xcc0398116802f 0x892017c4e1013e 0xbc01b80171126) (w 0xe40fe40178042 0x8401784d3002e 0x372432683ca802f 0x6e4349802f8096)) (q (w 0x1de40018001022a 0x1efc3db87c70ff2 0x181a000c14500aa 0xe0218bb919ea) (w 0x3d2434982a70eee 0x1f1c3ba87ad0002 0x4fa000c055028a 0x72c0018b550efe))) (q (q (w 0xb0c1638693054e 0x454c83270336 0x1f1c3fc802e8003 0x1362001c7bf0f6e) (w 0x208a017c049008a 0x111c639857d0fee 0x1ce434586f10c06 0xde32783530e6a)) (q (w 0x4c001ca8b0005 0x629780010b92 0x51401b802f01ce 0x14024801709a6) (w 0xe628385d2805f 0xe2e480550005 0x1fd407d82271ea5 0x1dbc68e8a0f0f6e))))) (q (q (q (q (w 0xe4499800301b6 0x139402f80b9007a 0x247c2b085071866 0x5c01084e100c2) (w 0x88c08781908007 0x3d1201cc13d0286 0x38c06e87770222 0x23c02780790072)) (q (w 0x18400b800300e6 0x13a001c02109c2 0xd4c01b838300e6 0x138400b80030126) (w 0xdc00040038042 0xc019800181ce 0x84017806109c2 0xe0028049002e))) (q (q (w 0x39fa017c1ef1241 0x248c09b803782ee 0x17ec017875d1252 0x8400186150092) (w 0xfc016402f800a 0x39c09e814301ca 0x29e40d885c4805b 0x3e427e875d0916)) (q (w 0xbc073802d0332 0xc30a8049002e 0x3852017c0050042 0x1384070875d006e) (w 0x840018615005e 0x23e2001c0050092 0x224c48088fd1252 0xc017c0210226)))) (q (q (q (w 0x24a449740038092 0x63a01bc1bd129a 0x122c2dd811902ca 0x24fc4f1874b0246) (w 0x1cc36184310a0e 0x8401b808b09c2 0x15840cc8120806f 0x2124768849e807f)) (q (w 0x1f24025800d102e 0x1bc00989070f8e 0xb454c86150b92 0xec051894d007e) (w 0x86c108802f095e 0xdc073802100aa 0x124001801706ea 0x33c4964003800a))) (q (q (w 0xc227400d8006 0x13418283f48027 0x298c325805f078a 0x11ac24d89ed0c56) (w 0x1da41bd85af03d2 0x1b840098375033e 0x16943948969122e 0x3449e8575125a)) (q (w 0x2e2006c0210006 0x744044401796e2 0x25a448b801300b2 0x340ae80e70006) (w 0x49c00a400d800a 0x2ad200ac50702d2 0x18ac02f806d15f6 0x252c283855b0356)))))) (q (q (q (q (q (w 0xbe001800d125a 0x844a5829711e9 0x21b42c680f0806f 0x430a802d0336) (w 0x252c4b48917006e 0x8425780b50436 0xc002800d005e 0x241c01c87c68003)) (q (w 0x134106895710da 0x17ec0fb80551532 0x245c0d1885d033e 0x25d4010801912d2) (w 0x70c24f81ac801b 0x2f0c3b787b71086 0x255c2e48163120e 0x4c0cf800d009a))) (q (q (w 0x25d400c81f7122e 0x1400180010bf6 0x7544a540058042 0x44ba8019000a) (w 0x5a000c0210006 0xe0d982a101de 0x34bc002c17111cd 0x2392009c1c7001b)) (q (w 0xa40b5401782e2 0x4ec01184bb0142 0xc4400980170a7e 0x3400b40138002) (w 0x3600980e7038e 0xdea009c1e10369 0xa62ba842d1bfe 0xa40a3805b008d)))) (q (q (q (w 0x37d44bd80090026 0x35740fd85750526 0x437585a5001a 0xc46ae8034801b) (w 0x4006837501d2 0x6f4697892e801b 0x3404140298042 0x9c49f402f8042)) (q (w 0x2abc2d2802900d6 0x340b9802f0002 0x9c7ad40298042 0x24ba017c00d038e) (w 0x47c01780358032 0xbe010800d0052 0x834088820510cd 0x258c42e81890376))) (q (q (w 0x3a408f80351212 0x4c4194826706ea 0x40201bc021033e 0xdc04d862b00be) (w 0xa041148ea70392 0x3a4133813104c2 0xdd4194819f11b2 0xa408f8035005e)) (q (w 0x360108001001a 0x3c432848f0005 0x33c002400391d6 0x3e0738016800b) (w 0x12ec24b83570299 0x14fc09d80230142 0x3c18880171c1a 0x2bc00086eb1d52))))) (q (q (q (q (w 0x84041800d000a 0x2bc06788fc800b 0x3e1ba80e90062 0x18542e48bc30381) (w 0x7243168d1b046e 0x3a9c3f780dd0a82 0xd410a81e102c2 0x98400782290042)) (q (w 0x236407482670262 0xdd4194819f155e 0x160068001000a 0x102c0aa85391461) (w 0x4c0718c870ee2 0xc415e897b0012 0x3aa40fd82930aea 0x169437581ed1aba))) (q (q (w 0x4e2a08b4c801f 0x1bb429182bd0295 0x138a011c56f0936 0xa607a85a900e2) (w 0xbe2b986090b5d 0xb1426d86931b91 0x2024239801f0b5e 0x1f4c3de80ff0cfa)) (q (w 0x50c2a085390026 0xc6017813d0222 0x7c1b68edf0589 0x2b64205401f80ca) (w 0x7e00f867d0efe 0x16c42b784db02b2 0x3c01780310b5a 0x43c088814303c2)))) (q (q (q (w 0xa018c021027a 0x4c07f8003809a 0x11b40f582c4806f 0x15cc4bb85af0d2a) (w 0x16c42b7801e8073 0xc430a80370b5a 0xe408f800f006a 0x50c09e8111021e)) (q (w 0x73c07e401f8042 0xc6009877b0006 0x1edc30186510f7d 0xf1c4bb8ab10d22) (w 0x16a415c82bd0062 0x78408f800f006a 0x840a9801f033a 0xde0e780d28063))) (q (q (w 0x19c15380b70199 0x135409f80370efe 0xde1e4856f09b6 0x11cc01187a51015) (w 0xdc2d58aab173a 0x54c0f0800f02b2 0x31ec37240238042 0xc2e48023006f)) (q (w 0x47c00780350062 0x840a9801f033a 0x8c30a80028047 0xd40a9801f033a) (w 0x7e010811f001e 0x38c643867d0409 0x8c0098ae88047 0x3c040a0402395b2))))))) (q (q (q (q (q (q (w 0x321c75b867d0d22 0x150429c80131cee 0x4e01780dd01c6 0x15bc5ce8aab0005) (w 0x8c00985ad0b62 0x47c0078035005e 0xa018c01f0042 0x47c00780350046)) (q (w 0x840188615003e 0x16bc23680028047 0xc430a80230ae6 0x8408f800f006a) (w 0x2d143178e768047 0x374071800302b2 0x376a018c02102c2 0xdc018401d803a))) (q (q (w 0x7400186150b92 0x67409c80f50052 0xd400f80e30046 0x36b4010811f001e) (w 0x1f9400680050002 0x18540c440038002 0xdd4074819f0026 0xe6c34b40138042)) (q (w 0x58437780130732 0x98411482a503c2 0x236407482670262 0xc1ba8329033e) (w 0x40068005001e 0x160a489348007 0x36498808511cd 0xc37080050402)))) (q (q (q (w 0xad447240058042 0x71407d815e801f 0x156c283818f1526 0x24a405740138356) (w 0x24a4007401d9202 0x1014501400f9c22 0x13f466d85bd0ece 0xb40cc8e110916)) (q (w 0xbec132856d114e 0x3c079864f13ba 0x340a981e1003a 0x253200ec0210dc2) (w 0x740de81fd056a 0x7601086e1001a 0x74073800f0019 0x401086e1000a))) (q (q (w 0x121c6b740058006 0x2b2c0df8d8f0a0e 0x3844245829711da 0x1b8406c8b810ada) (w 0x23da006c02109a6 0x384414b88ed00ee 0x5a006c021001a 0x36c0738e110026)) (q (w 0xc000800d001f 0x794475400d800a 0x13414b836311c2 0xa5c47240178bf6) (w 0xd5c3178bca803b 0xa5c00b836311d6 0x3844019801d009a 0x840a981e102f2))))) (q (q (q (q (w 0x3e00786eb0bf6 0xa5c24582d911ed 0x847088033003a 0x4002800d001e) (w 0xad449b40058006 0x1d9c00a400d91de 0x6dc0068033124e 0x8400288ef128a)) (q (w 0xec400840058006 0xf32006c0870b0a 0x126c58284dd0222 0x4a007c4030af2) (w 0x1ec109401581b6 0x8e40408c4b0326 0x296c0ca893910be 0x54057892506fa))) (q (q (w 0x3a4c215837501d2 0x8401983291462 0x207c0078544802f 0x1540a987c90ff6) (w 0xdd40748033002e 0x28c4749842b02b6 0x5f2007c0210652 0x3b1c522401781ce)) (q (w 0x54c1618dd70d2a 0x24041be8351002e 0x56c375837501d2 0xca45188e930856) (w 0x2cfc105400f801e 0x41407b805f0172 0xcc01a85070026 0x37a00bc02109a6)))) (q (q (q (w 0x9c00c401d841a 0x5c4a1894d003f 0xc0028021001e 0x83442f400f8002) (w 0x83c52d8517032a 0xdd40748015015e 0x28c4749842b0122 0x5e01080330652)) (q (w 0x101c2bc82b91161 0x39dc0038dc88047 0x1edc30a802313f2 0x14434982a7039e) (w 0x54c16182c70f7e 0x78c1ba80e900aa 0x28c4749842b0122 0x218a003c0210652))) (q (q (w 0x296c28b8195041a 0x39c00b8901041e 0x3a4c048842b000e 0xdd407483291462) (w 0xcc00a8034800f 0x1c040ab40178042 0x1374008818b0ada 0x13041e283d30202)) (q (w 0x2bec6cb83f901d6 0x3dc245805f0172 0x724009850709ca 0xb0c16385350d2a) (w 0xcc01a8017061e 0x26200bc0210652 0x1fbc64382070856 0x34f402b8163054a)))))) (q (q (q (q (q (w 0x37442e820d01be 0x3a4480832901c6 0x17240f384af06ea 0x640f7804d1282) (w 0x1c00b85fb129a 0x40028003001e 0x217400e40238042 0x79c011804106fe)) (q (w 0x1340f789410b92 0x1c00b894d0032 0x84074800f0bf6 0x1419483750006) (w 0x303c0b640078002 0x13f436f81ab0266 0x54007c91f03ae 0x248200ac00701ce))) (q (q (w 0x5400bc931019e 0x56003800301ce 0x17c2458afb00c5 0x4c0d580f71526) (w 0x4a200ec5070ab6 0x2d2416385df02b6 0x10bc0a981451c52 0x7400740238652)) (q (w 0x152c09a400f8046 0x54003800e803b 0x8c00b8001000a 0x1c00080050006) (w 0x106400e400f802a 0x24fa00bc04d0c36 0xc3a00ec92903aa 0x7400c893f0182)))) (q (q (q (w 0x1c00a800f0406 0x40108003000a 0x15040cb821c8003 0xc4c2e48a31043e) (w 0x1f40268d2f110a 0x221c438872f10fa 0x840de888f0dd6 0x272c000805d1102)) (q (w 0xca44e540038002 0xe000887f0006 0x1600080451119 0x16b2003c3d50139) (w 0x12c5e1873119c6 0x21c444183130b92 0x3e44288870f92 0x74c0bf82190581))) (q (q (w 0x1c00785d1011a 0xd3c1a887750f5a 0xe14142828306fe 0x83442a80df085e) (w 0x221c12d8a6710fa 0x223401081bd111e 0x21fc00180051102 0x18fc05240078002)) (q (w 0x441c88a69135e 0x1fac1a18a670352 0x5bc010887f037a 0x223400388770ebe) (w 0x1c82003c0010006 0x35a4355869d1cca 0xf5404d818d1b1e 0x1f2453789f8801f))))) (q (q (q (q (w 0xc4c2e489071786 0x21f444388711106 0x4600088850042 0x2cec266859d1cc9) (w 0x2e9c35986b50342 0x23404b836702fe 0x3c00886c10c6e 0x2d6c53381330dbe)) (q (w 0x21f401081bd111e 0xc8406f800104b6 0x834003831f064e 0x14440888d14ce) (w 0x16000887f0006 0x223400280ab10ed 0x7c2001c0010006 0xc26980210036))) (q (q (w 0xc08380011102 0x223c00f8020800b 0x28ea002c001000a 0x42c009803d01b6) (w 0xa5c43b832902b6 0x134c0f8888710e2 0x84000803303b2 0x134c44081f100fa)) (q (w 0x32003c0210002 0x1c44780170832 0x122c2838073009a 0x134c010888103e2) (w 0x1e00080050006 0x21c4194821d1461 0x244e58001110e 0x172437582350526)))) (q (q (q (w 0x12bc03e802b03b2 0x840008005110a 0x2600380030aea 0x2e10d857f0015) (w 0x15d4005800910f9 0x1c0008005110a 0x3b2004c0210006 0x3a9c3778795004a)) (q (w 0x2b6402082291002 0xbc1bf80c90702 0x2174106885501be 0x17240f385a5110e) (w 0x14442802b00fa 0x76443888770652 0x244478019095e 0x8400180070002))) (w 0x3a817b02e2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h20 h28 h44 h58 h59 h64 h78 h79 h81 h91 h92 h100 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2536143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z982 91),(R u37 Z1876 37),Z2613⟩,⟨⟨(R u100 Z186 100),Z3931,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1182,(R u120 (R u100 Z2049 100) 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,Z1447,(R u100 Z2257 100),(R u121 Z3150 121)⟩,⟨(R u79 Z757 79),(R (R Z1630 u64 64) u160 160),(R Z2408 u15 15),Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z344 79),Z4001,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1228 120),(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z545 79),Z4115,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1501,(R u37 Z2290 37),Z3207⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R u79 Z2428 79),Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u37 Z1959 37),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z408 1),(R Z4031 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2152,(R u121 Z2977 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4133,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1541,Z2343,Z3261⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,Z2485,Z3519⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u120 Z2841 120)⟩,⟨⟨Z469,Z4065,Z469,Z469⟩,(R u92 (R u91 Z1423 91) 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3052⟩,⟨⟨(R u78 Z705 78),Z4152,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u79 Z1587 79),(R u78 Z2371 78),Z3306⟩,⟨Z927,Z1817,(R (R Z2562 u58 58) u178 178),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1020 92),(R u37 Z1885 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u78 Z284 78),Z3935,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1214,(R u120 Z2053 120),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z505,Z4089,Z505,Z505⟩,(R u21 Z1456 21),Z2261,Z3167⟩,⟨(R u79 Z765 79),(R u92 Z1639 92),Z2413,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z372,Z4015,Z372,Z372⟩,(R Z1256 u27 27),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4119,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1513,(R u101 Z2311 101),Z3211⟩,⟨(R u79 (R u78 Z806 78) 79),Z1730,Z2439,Z3447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3825,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z2804⟩,⟨⟨(R u1 Z420 1),Z4036,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1325 92),Z2165,(R u121 Z2981 121)⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,(R u78 Z1545 78),(R Z2354 u14 14),(R u120 Z3292 120)⟩,⟨Z883,Z1785,(R u57 Z2490 57),Z3525⟩⟩,⟨⟨⟨Z172,Z3913,Z172,Z172⟩,(R u21 Z1143 21),Z2009,Z2852⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R u92 (R u91 Z1427 91) 92),Z2217,Z3105⟩,⟨⟨(R u78 Z714 78),Z4158,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u91 Z1592 91),(R u78 Z2375 78),Z3313⟩,⟨(R Z932 u81 81),(R u100 Z1853 100),(R (R Z2567 u58 58) u178 178),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1027,(R u101 Z1891 101),(R Z2644 u116 116)⟩,⟨⟨(R u78 Z291 78),(R Z3981 u20 20),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R u57 Z2926 57)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,(R u85 Z1478 85),(R u100 Z2267 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),Z1656,(R u79 Z2417 79),Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1934 101),Z2771⟩,⟨⟨Z391,(R Z4021 u20 20),Z391,Z391⟩,(R u121 (R u91 Z1274 91) 121),Z2124,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z556 79),Z4124,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1524 u14 14),(R u101 Z2320 101),Z3231⟩,⟨(R u79 Z810 79),(R u100 Z1749 100),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3870,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2825⟩,⟨⟨(R u65 Z437 65),Z4041,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u91 Z1369 91) 92),Z2169,(R u121 Z3028 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4142,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,Z1557,Z2361,Z3296⟩,⟨(R Z904 u20 20),(R u100 Z1797 100),Z2541,Z3557⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3920,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),(R (R Z2032 u36 36) u56 56),(R u120 Z2889 120)⟩,⟨⟨(R u78 Z486 78),Z4074,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u92 Z1431 92),Z2221,(R u57 Z3117 57)⟩,⟨⟨(R u78 Z719 78),Z4165,(R u78 Z719 78),(R u78 Z719 78)⟩,(R u91 (R u79 Z1598 79) 91),Z2385,Z3321⟩,⟨(R (R Z957 u20 20) u27 27),(R (R u100 Z1865 100) u116 116),(R Z2589 u116 116),Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3742,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩,⟨⟨(R u79 Z331 79),Z3990,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R u121 Z2930 121)⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1490 85),(R u37 Z2278 37),Z3198⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u79 Z2424 79),Z3420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1939 101),(R u120 Z2791 120)⟩,⟨⟨Z403,(R Z4026 u20 20),Z403,Z403⟩,Z1293,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2973 121)⟩,⟨⟨Z566,Z4128,Z566,Z566⟩,(R u78 Z1532 78),Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z814 78),(R u100 Z1753 100),Z2472,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u120 Z2837 120)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R u91 Z1384 91),Z2185,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u79 Z656 79),Z4147,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u79 Z1582 79),Z2367,(R u120 Z3301 120)⟩,⟨Z922,(R u100 Z1801 100),Z2551,Z3598⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3926,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1169 85),(R u100 Z2044 100),(R u120 Z2899 120)⟩,⟨⟨Z495,Z4081,Z495,Z495⟩,(R u92 Z1438 92),Z2252,(R u121 Z3137 121)⟩,⟨(R u78 Z723 78),Z1609,Z2394,Z3326⟩,⟨(R u91 Z971 91),(R (R u100 Z1869 100) u116 116),(R Z2593 u116 116),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R u37 Z1879 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u100 Z187 100),Z3932,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1190,(R u100 Z2050 100),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u78 Z502 78),Z4086,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u21 Z1449 21),(R u100 Z2258 100),Z3155⟩,⟨(R u79 Z758 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2409,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1052 21),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z346 79),Z4005,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1235,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R u91 Z546 91),Z4116,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1504,(R Z2299 u173 173),Z3208⟩,⟨(R (R Z798 u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),Z2429,Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z2796⟩,⟨⟨(R u1 Z411 1),(R Z4032 u20 20),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2156,(R u121 Z2978 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4134,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u78 Z1542 78),Z2346,Z3262⟩,⟨(R u21 (R u1 Z842 1) 21),Z1763,Z2486,Z3521⟩⟩,⟨⟨⟨Z146,Z3909,Z146,Z146⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u120 Z2842 120)⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,(R u92 (R u91 Z1424 91) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u92 Z3094 92)⟩,⟨⟨(R u78 Z706 78),Z4153,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1588,Z2372,(R u120 Z3307 120)⟩,⟨Z928,(R u100 Z1846 100),(R (R Z2563 u58 58) u178 178),Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z2639⟩,⟨⟨Z286,Z3937,Z286,Z286⟩,(R u120 Z1215 120),(R u120 (R u100 Z2054 100) 120),(R u57 Z2923 57)⟩,⟨⟨Z509,Z4090,Z509,Z509⟩,(R u21 Z1458 21),(R u100 Z2263 100),Z3178⟩,⟨(R u79 Z770 79),(R u92 Z1645 92),Z2414,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3757,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z374 u136 136),(R Z4017 u20 20),(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z551 79),Z4121,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1515,(R u101 Z2313 101),Z3225⟩,⟨(R u79 (R u78 Z807 78) 79),Z1732,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1971 37),Z2806⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1328 92),Z2166,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4139,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u78 Z1546 78),Z2356,Z3293⟩,⟨Z900,(R Z1787 u36 36),Z2511,Z3546⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,(R u21 Z1144 21),Z2011,Z2858⟩,⟨⟨(R Z480 u14 14),Z4071,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u92 (R u91 Z1428 91) 92),Z2218,(R u57 Z3106 57)⟩,⟨⟨(R u78 Z716 78),Z4159,(R u78 Z716 78),(R u78 Z716 78)⟩,(R u79 Z1595 79),Z2376,Z3317⟩,⟨(R Z933 u81 81),(R u100 Z1855 100),Z2574,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1029 92),(R u101 Z1892 101),(R Z2645 u116 116)⟩,⟨⟨(R u78 Z293 78),Z3983,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1220,Z2064,(R u57 Z2927 57)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4097,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u85 Z1481 85),(R u100 Z2269 100),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z774 79),Z1659,(R u79 Z2418 79),Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1936 101),(R Z2776 u56 56)⟩,⟨⟨Z392,(R Z4023 u20 20),Z392,Z392⟩,(R u121 (R u91 Z1277 91) 121),Z2135,(R u121 Z2943 121)⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4125,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,(R Z1525 u14 14),Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z811 79),(R u100 Z1750 100),Z2465,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3872,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R Z1983 u167 167),Z2826⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u91 Z1372 91) 92),Z2170,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4143,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,Z1562,(R u78 Z2362 78),(R u120 Z3298 120)⟩,⟨(R Z906 u20 20),(R u100 Z1798 100),Z2544,Z3559⟩⟩,⟨⟨⟨Z178,(R Z3922 u20 20),Z178,Z178⟩,(R u85 Z1166 85),(R (R Z2034 u36 36) u56 56),(R u120 Z2893 120)⟩,⟨⟨Z489,Z4076,Z489,Z489⟩,(R u92 Z1432 92),Z2222,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z720 78),Z4166,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u79 Z1599 79),Z2387,Z3322⟩,⟨(R u91 Z967 91),(R u100 Z1866 100),(R Z2590 u116 116),Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,(R u21 Z1045 21),(R u101 Z1898 101),Z2700⟩,⟨⟨(R u79 Z334 79),Z3995,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨⟨Z542,Z4101,Z542,Z542⟩,(R u85 Z1493 85),(R u37 Z2281 37),Z3199⟩,⟨Z794,(R u37 (R u1 Z1678 1) 37),Z2425,Z3424⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u120 Z2792 120)⟩,⟨⟨Z404,(R Z4027 u20 20),Z404,Z404⟩,Z1294,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2974 121)⟩,⟨⟨Z567,Z4130,Z567,Z567⟩,Z1533,Z2335,Z3258⟩,⟨(R u78 Z816 78),(R u100 Z1754 100),Z2482,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3903,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u101 Z1988 101),(R u120 Z2838 120)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,(R u91 Z1393 91),Z2188,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z660 79),Z4148,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1583,(R u78 Z2368 78),Z3302⟩,⟨Z924,Z1808,Z2553,Z3602⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3927,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R u120 Z2045 120),(R u120 Z2901 120)⟩,⟨⟨(R u78 Z496 78),Z4082,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u92 Z1439 92),Z2253,(R u121 Z3138 121)⟩,⟨(R u79 Z751 79),Z1614,Z2399,Z3327⟩,⟨Z972,(R (R u100 Z1870 100) u116 116),Z2594,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R u37 Z1880 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z188,Z3933,Z188,Z188⟩,Z1196,(R u120 Z2051 120),(R u120 Z2909 120)⟩,⟨⟨(R u78 Z503 78),Z4087,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u21 Z1452 21),Z2259,Z3158⟩,⟨(R u79 Z759 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2411,Z3357⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1053 21),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨⟨Z547,Z4117,Z547,Z547⟩,Z1507,(R u101 Z2304 101),Z3209⟩,⟨(R u79 (R u78 Z804 78) 79),Z1712,Z2435,Z3443⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1084 21),(R u37 Z1961 37),Z2797⟩,⟨⟨(R u1 Z414 1),(R Z4033 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2158,(R u121 Z2979 121)⟩,⟨⟨(R u92 Z605 92),Z4135,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u78 Z1543 78),(R Z2351 u14 14),Z3263⟩,⟨(R u21 (R u1 Z847 1) 21),Z1765,Z2487,Z3522⟩⟩,⟨⟨⟨Z152,Z3910,Z152,Z152⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z2849⟩,⟨⟨Z474,Z4068,Z474,Z474⟩,(R u92 (R u91 Z1425 91) 92),Z2198,(R u92 Z3097 92)⟩,⟨⟨(R u78 Z709 78),Z4156,(R u78 Z709 78),(R u78 Z709 78)⟩,(R u79 Z1589 79),(R u78 Z2373 78),(R u120 Z3308 120)⟩,⟨Z929,(R u100 Z1849 100),(R (R Z2565 u58 58) u178 178),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 Z1023 92),(R u101 Z1889 101),(R Z2641 u116 116)⟩,⟨⟨(R u78 Z287 78),Z3938,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1216,(R u100 Z2055 100),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R u21 Z1462 21),(R u100 Z2264 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),(R u92 Z1650 92),(R u79 Z2415 79),Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z2753⟩,⟨⟨(R Z375 u136 136),(R Z4019 u20 20),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1268 121),Z2112,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z554 91),Z4122,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1518,(R u101 Z2316 101),Z3226⟩,⟨(R u79 Z808 79),(R Z1734 u36 36),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u37 Z1972 37),Z2823⟩,⟨⟨(R Z429 u137 137),Z4039,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1331,Z2167,(R u121 Z3026 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4140,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1548,Z2358,Z3294⟩,⟨Z901,(R Z1788 u36 36),(R u121 Z2516 121),Z3551⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3916,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),Z2020,(R u120 Z2887 120)⟩,⟨⟨(R Z481 u14 14),Z4072,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u92 (R u91 Z1429 91) 92),Z2219,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z717 78),Z4160,(R u78 Z717 78),(R u78 Z717 78)⟩,(R u91 (R u79 Z1596 79) 91),Z2382,Z3318⟩,⟨(R Z934 u81 81),(R u100 Z1857 100),Z2586,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1032 92),(R u101 Z1894 101),Z2649⟩,⟨⟨(R Z296 u69 69),Z3987,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4098,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u85 Z1487 85),Z2272,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1666 1) 37),Z2420,Z3415⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R Z2777 u56 56)⟩,⟨⟨Z400,(R Z4024 u20 20),Z400,Z400⟩,(R u121 Z1280 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R u91 Z558 91),Z4126,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u78 Z1529 78),Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),(R u100 Z1751 100),Z2467,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u101 Z1985 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z443 65),Z4043,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R u91 Z1373 91) 92),Z2181,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z651 78),Z4145,(R u78 Z651 78),(R u78 Z651 78)⟩,(R (R Z1574 u15 15) u27 27),(R u78 Z2365 78),(R u120 Z3299 120)⟩,⟨Z920,(R u100 Z1799 100),Z2547,Z3560⟩⟩,⟨⟨⟨Z179,Z3923,Z179,Z179⟩,(R u85 Z1167 85),(R u100 Z2042 100),(R u120 Z2894 120)⟩,⟨⟨(R u78 Z491 78),Z4077,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u92 Z1434 92),Z2250,Z3129⟩,⟨⟨(R u78 Z721 78),Z4167,(R u78 Z721 78),(R u78 Z721 78)⟩,Z1606,Z2388,Z3323⟩,⟨Z969,(R (R u100 Z1867 100) u116 116),(R Z2591 u116 116),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3747,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z335 79),Z3997,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1226 120),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z543 79),Z4102,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1496,(R u37 Z2284 37),Z3205⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R u79 Z2426 79),Z3425⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,(R u21 Z1078 21),Z1957,(R u120 Z2793 120)⟩,⟨⟨Z405,(R Z4028 u20 20),Z405,Z405⟩,Z1296,Z2144,(R u121 Z2975 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4131,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u78 Z1536 78),Z2340,Z3259⟩,⟨(R u78 Z818 78),Z1755,Z2483,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1995 101),(R u120 Z2839 120)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R u92 (R u91 Z1421 91) 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z698 78),Z4149,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u91 (R u79 Z1585 79) 91),Z2369,(R u120 Z3304 120)⟩,⟨Z925,Z1809,Z2557,Z3603⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,(R u85 Z1171 85),(R u120 Z2047 120),(R u120 Z2905 120)⟩,⟨⟨(R u78 Z497 78),Z4083,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u92 Z1440 92),(R u100 Z2254 100),(R u121 Z3143 121)⟩,⟨(R u79 Z753 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3328⟩,⟨(R u91 Z979 91),(R u37 Z1873 37),Z2600,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1017 92),(R u37 Z1882 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3934,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R Z1205 u20 20) u56 56),Z2052,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u78 Z504 78),Z4088,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u21 Z1455 21),(R u100 Z2260 100),Z3166⟩,⟨(R u79 Z761 79),(R u92 Z1637 92),(R u79 Z2412 79),Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3755,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨(R u91 Z548 91),Z4118,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1511,(R u101 Z2310 101),Z3210⟩,⟨(R u79 (R u78 Z805 78) 79),Z1729,Z2437,Z3445⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z2799⟩,⟨⟨(R u1 Z415 1),Z4035,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2164,(R u121 Z2980 121)⟩,⟨⟨(R u92 Z607 92),Z4136,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1544,(R Z2353 u14 14),Z3291⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,Z2488,Z3524⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3911,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z2850⟩,⟨⟨Z475,Z4069,Z475,Z475⟩,(R u92 (R u91 Z1426 91) 92),Z2214,(R Z3099 u116 116)⟩,⟨⟨(R u78 Z712 78),Z4157,(R u78 Z712 78),(R u78 Z712 78)⟩,(R u91 (R u79 Z1591 79) 91),(R u78 Z2374 78),(R u120 Z3310 120)⟩,⟨(R Z930 u81 81),(R u100 Z1851 100),(R (R Z2566 u58 58) u178 178),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z1026 92),(R u101 Z1890 101),(R Z2642 u116 116)⟩,⟨⟨(R u78 Z288 78),Z3939,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u120 Z1217 120),(R u120 (R u100 Z2056 100) 120),(R u57 Z2925 57)⟩,⟨⟨Z516,Z4092,Z516,Z516⟩,(R u85 Z1475 85),(R u100 Z2266 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),(R u92 Z1651 92),Z2416,Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),Z2770⟩,⟨⟨(R Z377 u136 136),(R Z4020 u20 20),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u121 Z1271 121),Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z4123,(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,(R Z1521 u14 14),(R u101 Z2317 101),Z3227⟩,⟨(R u79 Z809 79),(R Z1735 u36 36),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u37 Z1973 37),Z2824⟩,⟨⟨(R u65 Z434 65),Z4040,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1339,Z2168,(R u121 Z3027 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4141,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,Z1553,(R u78 Z2359 78),(R u120 Z3295 120)⟩,⟨Z903,(R u100 Z1796 100),(R Z2537 u81 81),Z3555⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3917,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1157 85),Z2026,(R u120 Z2888 120)⟩,⟨⟨(R Z484 u14 14),Z4073,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u92 (R u91 Z1430 91) 92),Z2220,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z718 78),Z4161,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u91 Z1597 91),Z2383,Z3319⟩,⟨Z936,(R u100 Z1859 100),(R Z2588 u116 116),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3706,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),(R u101 Z1895 101),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3989,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1222,(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z539 79),Z4099,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1488 85),Z2276,Z3196⟩,⟨(R u79 Z776 79),(R u37 (R u1 Z1672 1) 37),(R u79 Z2421 79),Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1938 101),(R u120 Z2790 120)⟩,⟨⟨Z401,(R Z4025 u20 20),Z401,Z401⟩,Z1288,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨⟨Z565,Z4127,Z565,Z565⟩,Z1530,Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z813 79),(R u100 Z1752 100),Z2470,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3900 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1986 101),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R u91 Z1375 91) 92),Z2183,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z654 78),Z4146,(R u78 Z654 78),(R u78 Z654 78)⟩,(R (R Z1579 u15 15) u27 27),Z2366,Z3300⟩,⟨Z921,(R u100 Z1800 100),Z2548,Z3561⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3925,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2043 100) 120),(R u120 Z2895 120)⟩,⟨⟨(R u78 Z492 78),Z4078,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u92 Z1437 92),(R u100 Z2251 100),(R u121 Z3132 121)⟩,⟨(R u78 Z722 78),Z1608,Z2390,Z3325⟩,⟨(R u91 Z970 91),(R (R u100 Z1868 100) u116 116),Z2592,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),Z1905,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z343 79),Z3999,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1227 120),Z2086,(R u121 Z2933 121)⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4114,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,Z1500,(R u37 Z2287 37),Z3206⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u79 Z2427 79),Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z1958,(R u120 Z2794 120)⟩,⟨⟨Z406,(R Z4029 u20 20),Z406,Z406⟩,Z1305,Z2147,(R u121 Z2976 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4132,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u78 Z1540 78),Z2341,Z3260⟩,⟨(R u78 Z819 78),Z1756,Z2484,Z3517⟩⟩,⟨⟨⟨Z139,Z3907,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u120 Z2840 120)⟩,⟨⟨Z463,Z4049,Z463,Z463⟩,(R u92 (R u91 Z1422 91) 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z702 78),Z4151,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u91 Z1586 91),(R u78 Z2370 78),(R u120 Z3305 120)⟩,⟨Z926,Z1811,Z2560,Z3604⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3930,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1180,(R u100 Z2048 100),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u78 Z498 78),Z4084,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u92 Z1446 92),Z2256,(R u121 Z3144 121)⟩,⟨(R u79 Z754 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3351⟩,⟨(R u91 Z980 91),(R u37 Z1875 37),Z2606,Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
