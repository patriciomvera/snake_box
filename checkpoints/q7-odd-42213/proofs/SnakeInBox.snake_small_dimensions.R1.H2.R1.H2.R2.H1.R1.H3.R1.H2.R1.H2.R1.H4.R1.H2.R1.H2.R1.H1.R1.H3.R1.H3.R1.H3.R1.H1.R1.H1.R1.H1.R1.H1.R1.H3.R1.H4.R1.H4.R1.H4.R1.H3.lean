import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 14027432133) (lf 139104396091621)) (node (node (lf 95118293082253) (lf 1925288) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914795126800) (lf 14564352197) (lf 67076786634802)) (node (node (lf 5838921751) (lf 136354475212896) (lf 5838921751) (lf 5838921751)) (lf 4501284810151336230938) (lf 53332690034775) (lf 8389492796)) (node (lf 6509830173) (lf 581699) (lf 61029808136231) (lf 3178789))) (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 5302181903) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 51682885550102) (lf 9224480056518695862450)) (node (node (lf 1476558856) (lf 16107044971) (lf 1476558856) (lf 1476558856)) (lf 4094074925) (lf 140202833862863) (lf 141304358985967)) (node (lf 1368227) (lf 1026932878448541828) (lf 9076843046387410583718) (lf 3277117))) (node (node (node (lf 13221601413) (lf 548899) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 7583965263) (lf 140203773255855)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 9002857884217955877012) (lf 136904298930391) (lf 17114783959)) (node (lf 2213753419977885646860) (lf 139100905906333) (lf 17248821471) (lf 141304359002337)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 128108608659625) (lf 3293521))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 132505178579089) (lf 141303419363561)) (node (node (lf 3557007381) (lf 17046683715) (lf 3557007381) (lf 3557007381)) (lf 9076653868811560468630) (lf 15101288605) (lf 8389615675)) (node (lf 12819062935) (lf 12819292335) (lf 486445941139456068) (lf 3227907)) (node (lf 127004935774343) (lf 745539) (lf 1958123) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 15771762704) (lf 548871) (lf 548871)) (lf 15637815465) (lf 1679557) (lf 139104396091565)) (node (node (lf 112711552835717) (lf 17047027838) (lf 112711552835717) (lf 112711552835717)) (lf 97318390276241) (lf 1777813) (lf 2007251)) (node (node (lf 12282159251) (lf 15301697636) (lf 12282159251) (lf 12282159251)) (lf 12819325107) (lf 69825498701903) (lf 17249050861)) (node (lf 6509830161) (lf 1630403) (lf 495453140528185382) (lf 3211559))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 6863008549520194945170) (lf 119311441649815) (lf 16712114357)) (node (node (lf 1270064574820999186) (lf 16912449643) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 8389107757) (lf 14967070935) (lf 141304358887615)) (node (lf 55528894341157) (lf 6912925767) (lf 62129454243941) (lf 3227973))) (node (node (node (lf 1105927) (lf 14362001443) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 62128917192781) (lf 1974385)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 34638307581975) (lf 6376087635) (lf 16577650871)) (node (lf 270233571774595084) (lf 1564735) (lf 15101206689) (lf 141304224751857)) (node (lf 8412526040113556504708) (lf 5436399625) (lf 136905372803301) (lf 3211615))) (node (node (node (lf 1140924423) (lf 16912769148) (lf 1140924423) (lf 1140924423)) (lf 16040468655) (lf 1080987069898670224) (lf 9445818464107210014928)) (node (node (lf 10537312403) (lf 126458199326806) (lf 10537312403) (lf 10537312403)) (lf 16711590057) (lf 1843405) (lf 17114833147)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 486445941139210276) (lf 3326211)) (node (lf 127005875298439) (lf 1794253) (lf 68727060930661) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 139647641436176) (lf 1204357) (lf 1204357)) (lf 876589) (lf 1679501) (lf 130307497500845)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 1098997070428668052) (lf 2023635)) (node (node (lf 14429642887) (lf 138553766936676) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 12913288357932669026382) (lf 69827243663455)) (node (lf 123705863938193) (lf 6778626117) (lf 131407277777063) (lf 3162411))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 14966972615) (lf 132507192058063)) (node (node (lf 7674638247921714299016) (lf 12214689846) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32988906012692) (lf 9076798002144061571270) (lf 2007269)) (node (node (lf 12550643867) (lf 136355548954736) (lf 12550643867) (lf 12550643867)) (lf 68723570745373) (lf 17114587351) (lf 9445881521099734106334)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 7584161895) (lf 3162443))) (node (node (node (lf 2617434119) (lf 15301640227) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 7583965201) (lf 62129722695729)) (node (node (lf 12013723795) (lf 1597547) (lf 12013723795) (lf 12013723795)) (lf 34088551759894) (lf 1794259) (lf 16712130793)) (node (lf 10537361549) (lf 8523341879) (lf 9445746397715736690848) (lf 1157564759124410608)) (node (lf 56628540137479) (lf 57179973926980) (lf 1117020816129425576) (lf 3342687))) (node (node (node (lf 139273) (lf 12215189558) (lf 139273) (lf 139273)) (lf 16040452239) (lf 5839151123) (lf 9445818464106941382832)) (node (node (lf 12147990677) (lf 136353804124246) (lf 12147990677) (lf 12147990677)) (lf 16644473000) (lf 15101173917) (lf 17114816699)) (node (lf 999903581619536014) (lf 4094042145) (lf 9003074085041039229124) (lf 3211535)) (node (lf 11342766245) (lf 1925327) (lf 68727060930605) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 98966515908636) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 6376005711) (lf 1957999)) (node (node (lf 113811198713999) (lf 12080472116) (lf 113811198713999) (lf 113811198713999)) (lf 3959873587) (lf 52232641372183) (lf 2056371)) (node (node (lf 1543675913) (lf 131956831289446) (lf 1543675913) (lf 1543675913)) (lf 4094124061) (lf 15101321435) (lf 69827176546398)) (node (lf 319523) (lf 15369609413) (lf 131407143297191) (lf 3309867))) (node (node (node (lf 11074084997) (lf 12080021539) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 16040714383) (lf 132507191861423)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 9076798002144061472918) (lf 16712130791)) (node (node (lf 14698373275) (lf 139654620758136) (lf 14698373275) (lf 14698373275)) (lf 139100906021021) (lf 6510329936) (lf 9445881518900173848766)) (node (lf 99517145063557) (lf 127007486173319) (lf 8121032805) (lf 3293515))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 123709085573265) (lf 508967238012370992)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 14967070875) (lf 9445854497302812360920)) (node (lf 6936696433977169445004) (lf 11732696719070832541742) (lf 15504023779) (lf 1157563659344281824)) (node (lf 96218610196615) (lf 647245) (lf 909419) (lf 3195245))) (node (node (node (lf 1155085) (lf 15033761888) (lf 1155085) (lf 1155085)) (lf 7583703087) (lf 1728659) (lf 1007667)) (node (node (lf 3691175955) (lf 126458870415456) (lf 3691175955) (lf 3691175955)) (lf 8254890043) (lf 2072733) (lf 68727732019261)) (node (lf 270365) (lf 4161142816) (lf 9003074083391570215076) (lf 3293461)) (node (lf 11342766217) (lf 1679437) (lf 68726792233005) (lf 98965710602256))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 11342749833) (lf 1712333) (lf 132507057823949)) (node (node (lf 112710479126669) (lf 16107503728) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1728709) (lf 2023669)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 69825498701915) (lf 17249050875)) (node (lf 270353) (lf 680003) (lf 495453140528414790) (lf 3227941))) (node (node (node (lf 1089541) (lf 123155772080156) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 7449862223) (lf 69826572574767)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 423386199232135190) (lf 16980582645)) (node (node (lf 2147663880) (lf 16108052592) (lf 2147663880) (lf 2147663880)) (lf 4094074909) (lf 15101321423) (lf 141304358985919)) (node (lf 1466531) (lf 1630279) (lf 9076870068535266164902) (lf 3277119))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 16711950553) (lf 17114783927)) (node (lf 144131132739452940) (lf 851282596235411612) (lf 141302345490641) (lf 141304358969585)) (node (lf 125906229436549) (lf 1035945575395639430) (lf 136905372803303) (lf 3162451))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 4058562945784431820814) (lf 132506252353681) (lf 141303419363505)) (node (node (lf 3556941829) (lf 17047249022) (lf 3556941829) (lf 3556941829)) (lf 12282405033) (lf 2072795) (lf 8523833435)) (node (lf 14966546575) (lf 140200551833775) (lf 486445941139456036) (lf 3252619)) (node (lf 100617059360903) (lf 12175328519692063703106) (lf 1925347) (lf 3244399)))) (node (node (node (node (lf 548883) (lf 131951059927056) (lf 548883) (lf 548883)) (lf 15637749897) (lf 15906480325) (lf 132507057627309)) (node (node (lf 918828892453707908) (lf 100067638165556) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 14564237461) (lf 2007219)) (node (node (lf 14429642899) (lf 15772450916) (lf 14429642899) (lf 14429642899)) (lf 12819325083) (lf 69825364451415) (lf 16980484285)) (node (lf 10805813393) (lf 1728707) (lf 495452590436827174) (lf 3227943))) (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14966989007) (lf 110621361578709332567638062)) (node (node (lf 97316510998665) (lf 123157516910646) (lf 97316510998665) (lf 97316510998665)) (lf 1482805) (lf 135804250415255) (lf 16980549861)) (node (node (lf 1270064576834273307) (lf 16913358972) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 8389107741) (lf 17114587355) (lf 141304358756543)) (node (lf 55528357404677) (lf 5839052807) (lf 66527500755045) (lf 3293509))) (node (node (node (lf 1543577607) (lf 14362632278) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 34088551858214) (lf 8255168603) (lf 9372063017957162926262)) (node (lf 88521223397525) (lf 4228341815) (lf 17248821409) (lf 141304224751841)) (node (lf 1368103) (lf 7047012361) (lf 132506789388457) (lf 3244383))) (node (node (node (lf 73735) (lf 17046683683) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1080987069898653840) (lf 9445818464107210014896)) (node (node (lf 12147925139) (lf 14362173526) (lf 12147925139) (lf 12147925139)) (lf 12215287976) (lf 2072801) (lf 16980599003)) (node (lf 999887088542466190) (lf 4228358193) (lf 125909316706469) (lf 3350935)) (node (lf 6715398561535624495238) (lf 1925325) (lf 62129722662989) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 10469269532) (lf 1335429) (lf 1335429)) (lf 876603) (lf 15906480269) (lf 8855504637150434525356)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 3691421747) (lf 1761367) (lf 2023603)) (node (node (lf 14429905047) (lf 139653278580836) (lf 14429905047) (lf 14429905047)) (lf 9224227824150620029082) (lf 12913288357382577635406) (lf 69827243663423)) (node (lf 123156108116112) (lf 5167947781) (lf 128108608413863) (lf 3195179))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 16040714439) (lf 132507192058031)) (node (node (lf 7674638256168252850316) (lf 15772074038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 29140413874196) (lf 8191327264458147414166) (lf 16443547829)) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (lf 95509714816837451367415836) (lf 17114587343) (lf 9445881521099734106302)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 8121032807) (lf 3195211))) (node (node (node (lf 4764917767) (lf 15302156388) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 12013756563) (lf 1925315) (lf 12013756563) (lf 12013756563)) (lf 12819292339) (lf 2056411) (lf 16712114409)) (node (lf 12684861595) (lf 8523341871) (lf 1859683) (lf 1157564759124410592)) (node (lf 10846928735012479320070) (lf 57179302821896) (lf 1117024664621449384) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 1376323) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 12470404365078690807826) (lf 9445818463007429755056)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 16980385949) (lf 16846119099)) (node (lf 999903581216882830) (lf 4161241136) (lf 9003074085041039229092) (lf 3326223)) (node (lf 92919941079177) (lf 1794243) (lf 62129722466349) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 7449747535) (lf 69826572574823)) (node (node (lf 11745222791) (lf 15772057652) (lf 11745222791) (lf 11745222791)) (lf 3691405331) (lf 51682885648454) (lf 1859795)) (node (node (lf 2214780937) (lf 136354877866086) (lf 2214780937) (lf 2214780937)) (lf 8389107771) (lf 123710025162959) (lf 69827176546366)) (node (lf 417827) (lf 13758931077) (lf 9076870068535266394310) (lf 3326251))) (node (node (node (lf 13221568645) (lf 12080930868) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (lf 12685058213) (lf 9076798001593970114710) (lf 16712130775)) (node (node (lf 981886983818403986) (lf 139654889193596) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996946589) (lf 6510329888) (lf 9408965512754617893054)) (node (lf 125906229469349) (lf 127008023044231) (lf 8121098345) (lf 3342667))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 132505178595473) (lf 508966138500743216)) (node (node (lf 1946329107) (lf 16644595832) (lf 1946329107) (lf 1946329107)) (lf 12819292311) (lf 14698569883) (lf 2056315)) (node (lf 10805797007) (lf 12819325111) (lf 8634112179769926238370) (lf 3162371)) (node (lf 127005338443943) (lf 630851) (lf 876643) (lf 3244397))) (node (node (node (lf 9887797121270329483268) (lf 15302197348) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288702993) (lf 14698602707) (lf 811091)) (node (node (lf 5838659603) (lf 15033262176) (lf 5838659603) (lf 5838659603)) (lf 4228341811) (lf 16980222109) (lf 8389607532)) (node (lf 6509830173) (lf 4026925088) (lf 9003074085041038983332) (lf 3277079)) (node (lf 15637749927) (lf 5436448837) (lf 110016382146554406048989228) (lf 100065222246416))))) (node (node (node (node (node (lf 548869) (lf 125353990062096) (lf 548869) (lf 548869)) (lf 15637749925) (lf 15906513101) (lf 132507057823917)) (node (node (lf 112711552868493) (lf 16644374648) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 14161584277) (lf 2056437)) (node (node (lf 47832446984199) (lf 139653010145376) (lf 47832446984199) (lf 47832446984199)) (lf 12685107355) (lf 53332690001999) (lf 16980599021)) (node (lf 6509830161) (lf 811075) (lf 495453140528414758) (lf 3309861))) (node (node (node (lf 872488965) (lf 125354795368476) (lf 872488965) (lf 872488965)) (lf 1532067) (lf 7449731087) (lf 69826438291535)) (node (node (lf 44533509398541) (lf 12214362166) (lf 44533509398541) (lf 44533509398541)) (lf 12282388627) (lf 122610110881991) (lf 16712114405)) (node (node (lf 2147647496) (lf 16643981419) (lf 2147647496) (lf 2147647496)) (lf 8389107765) (lf 17114603743) (lf 141304358953199)) (node (lf 1859747) (lf 5839118407) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 6510223437) (lf 9372026984762365821102)) (node (node (lf 3025491222364862709779) (lf 15301640259) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34638307680279) (lf 136354476007638) (lf 16577781975)) (node (lf 270233571774644244) (lf 1135011022429913244) (lf 15101272225) (lf 141304358969569)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 132506789404841) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702695) (lf 1080987069898670284) (lf 141303419314385)) (node (node (lf 10182836931262867980292) (lf 123159664394326) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16711606453) (lf 1794205) (lf 8523833403)) (node (lf 12819030159) (lf 17114325175) (lf 468429893160960036) (lf 3260675)) (node (lf 127005875364007) (lf 1695949) (lf 2056427) (lf 3285391)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349106503696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 13758931085) (lf 139104127590605)) (node (node (lf 1216014783430647814) (lf 12080144436) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030833297) (lf 2007237) (lf 2056439)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 69825364418639) (lf 9445872513900345131196)) (node (lf 15100813469) (lf 1859779) (lf 128108608643271) (lf 3309863))) (node (node (node (lf 1409392645) (lf 131951865233436) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 6493974569610265067656) (lf 125356540198966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661834789) (lf 118211661586583) (lf 2072821)) (node (node (lf 1270064576834265106) (lf 17046683755) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723570810925) (lf 140202699579599) (lf 140204578824415)) (node (lf 55528894275589) (lf 6912794631) (lf 7047274597) (lf 3342661))) (node (node (node (lf 2617319431) (lf 15033172003) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 7584096337) (lf 62129856946225)) (node (node (lf 14161191059) (lf 876611) (lf 14161191059) (lf 14161191059)) (lf 34088551858198) (lf 6376087579) (lf 2039929)) (node (lf 10805813403) (lf 8523341883) (lf 141302345441489) (lf 141304224686305)) (node (lf 56628540203047) (lf 7047094341) (lf 136904835899561) (lf 3293535))) (node (node (node (lf 1140924421) (lf 17046986878) (lf 1140924421) (lf 1140924421)) (lf 16040452263) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 99516339626117) (lf 15772336214) (lf 99516339626117) (lf 99516339626117)) (lf 16644489396) (lf 1843357) (lf 16980598971)) (node (lf 999903581619568790) (lf 4228358177) (lf 128108474179749) (lf 3178765)) (node (lf 8486285992611741450374) (lf 1695939) (lf 62129722662957) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10940022812) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1695823) (lf 9298240007368015970476)) (node (node (lf 11745239183) (lf 125356405981236) (lf 11745239183) (lf 11745239183)) (lf 3959857203) (lf 52232641470535) (lf 2056419)) (node (node (lf 118209782145159) (lf 15435915366) (lf 118209782145159) (lf 118209782145159)) (lf 1548349) (lf 123710025195735) (lf 69827243532351)) (node (lf 1335331) (lf 6778560517) (lf 131407143526599) (lf 3244331))) (node (node (node (lf 9463472261) (lf 1376291) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 13893165199) (lf 140203907735759)) (node (node (lf 7674638256168252850312) (lf 131953610063926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988905898004) (lf 9076798002144061571222) (lf 2007221)) (node (node (lf 12550627475) (lf 139654083887216) (lf 12550627475) (lf 12550627475)) (lf 103916399665309) (lf 9371954918371161194702) (lf 9445881521099733975230)) (node (lf 95119098552453) (lf 127008023109831) (lf 66528037642341) (lf 3244363))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 101553901350691461298487312) (lf 508967238281003088)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 12282388647) (lf 1794203) (lf 17249018089)) (node (lf 12684894365) (lf 69823216705591) (lf 6913040483) (lf 1157564759124345056)) (node (lf 10847144907794593103878) (lf 57179973926920) (lf 1925227) (lf 3342691))) (node (node (node (lf 92918464454789) (lf 1597608) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 1761491) (lf 1007715)) (node (node (lf 810733704834072708) (lf 139652339056726) (lf 810733704834072708) (lf 810733704834072708)) (lf 4228358203) (lf 2072781) (lf 9372081034554964132026)) (node (lf 1318945) (lf 4161241120) (lf 8707908163813707907236) (lf 3227925)) (node (lf 11879653543) (lf 1925339) (lf 68726792429645) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 6375989319) (lf 62129856897103)) (node (node (lf 13892706439) (lf 131953475846196) (lf 13892706439) (lf 13892706439)) (lf 12282405043) (lf 51682885648406) (lf 1859763)) (node (node (lf 2214764553) (lf 138553901154406) (lf 2214764553) (lf 2214764553)) (lf 68723570860085) (lf 140202833862871) (lf 69827176415294)) (node (lf 811043) (lf 125907840311429) (lf 9076870068535266394278) (lf 3178801))) (node (node (node (lf 10000375941) (lf 12214255651) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 1712209) (lf 140203773452463)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 12685058197) (lf 15101272279) (lf 16712130743)) (node (lf 1286173) (lf 139100905971885) (lf 53332622835744) (lf 141304359002361)) (node (lf 125905424130181) (lf 1035945575865442498) (lf 132506789404901) (lf 3178833))) (node (node (node (lf 13355835527) (lf 1925283) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 3556941843) (lf 16912449603) (lf 3556941843) (lf 3556941843)) (lf 12282290327) (lf 16846119067) (lf 8523849851)) (node (lf 12819112087) (lf 140200551866551) (lf 1876069) (lf 3187075)) (node (lf 100616656707719) (lf 745549) (lf 1007723) (lf 3309933))) (node (node (node (lf 86321394720901) (lf 15436415078) (lf 86321394720901) (lf 86321394720901)) (lf 7583703085) (lf 14430134419) (lf 811059)) (node (node (lf 3691175943) (lf 15772418144) (lf 3691175943) (lf 3691175943)) (lf 4228341787) (lf 1135030266031079580) (lf 68727664902204)) (node (lf 2214830097) (lf 1597507) (lf 1892455) (lf 3195163)) (node (lf 128104447402121) (lf 7315529805) (lf 110016824881924623630434348) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 126453501706256) (lf 155655) (lf 155655)) (lf 128104447385737) (lf 14027432077) (lf 139104396091597)) (node (node (lf 95118293049477) (lf 16912810108) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849681) (lf 1777861) (lf 2007267)) (node (node (lf 10256777044238822162438) (lf 126459138850916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16845873339) (lf 69825498701911) (lf 139105067180221)) (node (lf 794657) (lf 1614019) (lf 468430992672604198) (lf 3326245))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 4058707078566841466894) (lf 69826438291503)) (node (node (lf 2951623176328392572936) (lf 13087719478) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550824083) (lf 135804250415303) (lf 2040053)) (node (node (lf 1269787) (lf 16644923512) (lf 1269787) (lf 1269787)) (lf 4094009373) (lf 140202699612375) (lf 141304358887647)) (node (lf 1351717) (lf 6912860231) (lf 1908841) (lf 3178821))) (node (node (node (lf 7231862348606289805445) (lf 1597603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 7583965261) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 1794139) (lf 16577781943)) (node (lf 270233571774644236) (lf 1135011022429847708) (lf 17248821457) (lf 141304358904033)) (node (lf 8412490009117514285188) (lf 4765294601) (lf 136904835915945) (lf 3342675))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1008921229322190992) (lf 141303419314353)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 16711606441) (lf 16980336797) (lf 114248139091603012690067514)) (node (lf 14966841495) (lf 17114325167) (lf 486444291670442020) (lf 3293443)) (node (lf 127005338427527) (lf 1679555) (lf 1941613) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 138548129792016) (lf 1106053) (lf 1106053)) (lf 483373) (lf 1941709) (lf 139104127590573)) (node (node (lf 9731956871) (lf 13087703092) (lf 9731956871) (lf 9731956871)) (lf 132503030800529) (lf 1613973) (lf 2023651)) (node (node (lf 12282159239) (lf 136354743648356) (lf 12282159239) (lf 12282159239)) (lf 12550824091) (lf 12913153249393756520526) (lf 2089087)) (node (lf 15100813457) (lf 1613893) (lf 131407277777095) (lf 3326247))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 14027448463) (lf 140203907735783)) (node (node (lf 7674566190327676371080) (lf 126456051843126) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012708) (lf 122609976533143) (lf 16980549813)) (node (node (lf 10537361555) (lf 17047576702) (lf 10537361555) (lf 10537361555)) (lf 68723570810909) (lf 14967038159) (lf 140204578824383)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 66528037642343) (lf 3342663))) (node (node (node (lf 4764803079) (lf 15033720928) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 6510223377) (lf 62129856716849)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 30239925518358) (lf 1827035) (lf 17249018103)) (node (lf 86322065875085) (lf 4228309039) (lf 141302345375905) (lf 141303956250849)) (node (lf 56628003266567) (lf 5436383241) (lf 136905372803241) (lf 3318163))) (node (node (node (lf 73733) (lf 12080971828) (lf 73733) (lf 73733)) (lf 16040583343) (lf 6107619411) (lf 9445818464107209818288)) (node (node (lf 10537312389) (lf 131955757547606) (lf 10537312389) (lf 10537312389)) (lf 16644489384) (lf 16980385997) (lf 17114816731)) (node (lf 999903581619568782) (lf 4228259873) (lf 130307497435301) (lf 3326221)) (node (lf 8486322024707295297670) (lf 1794255) (lf 68727060930637) (lf 3277179)))) (node (node (node (node (lf 1204359) (lf 11275567132) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 13892722831) (lf 126455917625396) (lf 13892722831) (lf 13892722831)) (lf 3557187603) (lf 52232641470487) (lf 2056403)) (node (node (lf 2214780949) (lf 15772467302) (lf 2214780949) (lf 2214780949)) (lf 4094124085) (lf 140202833862875) (lf 69826438225983)) (node (lf 303139) (lf 11953940561512599404548) (lf 127008828350631) (lf 3260715))) (node (node (node (lf 10000343173) (lf 1376419) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 16040845519) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 136351656640566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170917) (lf 9076770979996205891734) (lf 17114800375)) (node (node (lf 14698111123) (lf 138555109113976) (lf 14698111123) (lf 14698111123)) (lf 139100906021045) (lf 1843297) (lf 9445881521099197104318)) (node (lf 125905692598437) (lf 118211393151111) (lf 7584161893) (lf 3260747))) (node (node (node (lf 10134560903) (lf 15436374118) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 132506252353743) (lf 508967238281003056)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388631) (lf 16846151899) (lf 17249018073)) (node (lf 10537312397) (lf 69823216672815) (lf 106993846205060452603936802) (lf 1157564758855909600)) (node (lf 100617059377319) (lf 57179973910536) (lf 893035) (lf 3178861))) (node (node (node (lf 92368171745412) (lf 14362673238) (lf 92368171745412) (lf 92368171745412)) (lf 3288719377) (lf 1794259) (lf 1007699)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 1679517) (lf 2072701)) (node (lf 2214830097) (lf 34088887386144) (lf 9003056068993060733092) (lf 3277077)) (node (lf 128104984289447) (lf 1053962173398220994) (lf 68726792429613) (lf 11275468816)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 7449731143) (lf 62129856897071)) (node (node (lf 13892968591) (lf 136351522422836) (lf 13892968591) (lf 13892968591)) (lf 12550840499) (lf 47834259308566) (lf 1728691)) (node (node (lf 2147663892) (lf 139653412798566) (lf 2147663892) (lf 2147663892)) (lf 68723570860061) (lf 15101321431) (lf 69826371108926)) (node (lf 1351843) (lf 15369543813) (lf 8781695141208057757862) (lf 3211569))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 6510223439) (lf 131407143362735)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 12148056213) (lf 16711885015) (lf 17114783975)) (node (lf 33537319477275) (lf 139100905971869) (lf 6510215200) (lf 141304359002353)) (node (lf 99517413499013) (lf 963883583311200390) (lf 136904835916005) (lf 3211601))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 123709085556881) (lf 132507192107185)) (node (node (lf 1946329093) (lf 16913031292) (lf 1946329093) (lf 1946329093)) (lf 105015642742935) (lf 1843419) (lf 8389615707)) (node (lf 14966595727) (lf 17114325179) (lf 59930162274341) (lf 3195139)) (node (lf 127005875314855) (lf 647235) (lf 1941739) (lf 3342701))) (node (node (node (lf 95117487743109) (lf 1376363) (lf 95117487743109) (lf 95117487743109)) (lf 7583703057) (lf 14698569875) (lf 679987)) (node (node (lf 5838659591) (lf 131956428636256) (lf 5838659591) (lf 5838659591)) (lf 8254906427) (lf 1826911) (lf 8389607484)) (node (lf 53328528777233) (lf 565315) (lf 56631493189671) (lf 3326235)) (node (lf 11879653541) (lf 7315497029) (lf 110016824868412175078228012) (lf 13087408144))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126a373c5dd0dcd 0x13e4417493d8752 0x1b7438e493f8646 0x250e33b871c9283) (w 0x2516360852d0961 0x251e2c3867d059d 0x15d62ba86870af5 0x1d6c3ae87810361)) (q (w 0x1a742ce457b801a 0x40408f49498d26 0x253630d871a9297 0xb040dd81b30c25) (w 0x184e34f84850816 0xfdc04580930161 0x1a4434b87308127 0x25460388122929f))) (q (q (w 0xfda4a9c6790599 0x12724aac5230a32 0xa4c16649578cfe 0x256e36084b492b3) (w 0x12cc25a86c50781 0x12cc34884b892bb 0x12e607082b08967 0x258633f895f8646)) (q (w 0x227445086011129 0x25962aa858292c7 0x1b624b3c7ed0f65 0x1a9c36c49698d46) (w 0x25b61b3822892d7 0x256a4b7c7ed0f25 0x16bc32c49718a62 0x25d633d849a92e7)))) (q (q (q (w 0x1c624bbc6010ae1 0x19dc38c49798dba 0x1c6a4bec49b12f7 0x1ba4386497f8dba) (w 0x6ec48582289303 0x1c724c1c19f0366 0x261e36e898586a2 0x1df24c4c1e100c9)) (q (w 0xa4c159477d8fda 0x97c12d82ca9317 0x1adc35d88f484b7 0x1aa435188a084bf) (w 0x1e643e787b8931b 0x8a24c7c21507c6 0x824c8c5e10c6e 0x10944be499381d6))) (q (q (w 0x1dac3cd44218842 0x250c24d4425842a 0x25f60ee80648f37 0xfda4cac61b0e3d) (w 0x824cbc4e509ee 0x35a46dc86511b6 0x3a41528999825e 0x77c36385a29337)) (q (w 0x267e1ae8228933b 0x8524d0c6e30e39 0x10241fb47998f32 0x250c24e49a3899e) (w 0x264e0798992934b 0x21da4d3c5e90e01 0x268c24849a983be 0x26ae36e86fe9347))))) (q (q (q (q (w 0xb2a4d6c35106f1 0xc944d549af86a2 0x26ce26c85349363 0x26d60b881690862) (w 0x1e424dbc7030d41 0x1ec10a876d0fd6 0x26ee37986a09373 0x14f24dec32f055d)) (q (w 0x270628389bf889a 0x1f824e1c3250dfd 0x271631483e312ce 0x26124cbc389132d) (w 0x27264d789c78cf2 0xa4c16549cb8a0e 0x273e3748730939b 0x343ca87e90ec1))) (q (q (w 0x15dc123861493a3 0xcf411449d38ae2 0xc4437a49d5866e 0x27661cf89d293af) (w 0x158a4edc293055d 0x141c24d49dd8cea 0x27861a889cc93bf 0x8a24f1c67d0595)) (q (w 0x15ca19cc3390682 0xc2c1b449e58376 0x1da24f3c17102d6 0xa8406b47698ed6) (w 0x27a615186a08ed7 0x1b7437d49eb8de6 0x27be37586a093db 0xefa4f8c1870a75)))) (q (q (q (w 0x27d621889f38712 0x22d24fbc6a50db1 0xac24fcc8ad0bd2 0x27f614989fb864a) (w 0x61c4ffc44d0a7d 0x10a430583f69403 0x280e1c486710cd6 0x19a2502c10105a1)) (q (w 0x1cc2503c6710486 0x1a1436c4a09894a 0x282e39c8733094a 0x283635384bf0db1) (w 0xc94507c18706e9 0x284e19283749423 0x7ac17481871122 0x1ce41a4826b05b2))) (q (q (w 0xe2450683bf0862 0x222a50ac0630342 0x61c50bca13140a 0x9ac16c81eb05d2) (w 0xefc21887390692 0x18c0e581a10712 0x164c2cc8a150926 0x281c30b4a158d72)) (q (w 0x10c41df4a198cd2 0x9940fa81ea9437 0x287e50d8738943b 0xdea510c6f10451) (w 0x27844484a23864a 0x68445481eb05d2 0x21da4d4c9a90396 0x18c47a89a903b6)))))) (q (q (q (q (q (w 0x289608084a09353 0x272c45a4a278a0e 0xe241df84290ce2 0x72c4e588709453) (w 0x28b62f886fc9457 0x141c517c187137d 0x1ff40c5881c9463 0x28d613a837a9467)) (q (w 0x126c23689d70d41 0xfbc1f8843102e6 0x1bdc1d18389077e 0xb7416a83bf086a) (w 0xe242838a2b05b2 0x1ae44d4859700c6 0x28a449a49d79112 0xe241df84290ce2))) (q (q (w 0x28de32686fc9453 0x40451cc293059d 0x28c445d88a31477 0xba40fa8a29147b) (w 0x72c4d489d703be 0x28342c9859900c6 0x285435385930d72 0x275e07b81229353)) (q (w 0x22ea50ac43d0a7d 0x1d840064a299362 0x1a942b847618ec6 0x28fe26e80d68ec7) (w 0x5b2520c5e90df5 0xc5437f4a438262 0x291e23d89ba948b 0x47a524c4250fcd)))) (q (q (q (w 0xffc37d4a4b81ee 0x293e0ed8228949b 0x220a4e8c9d10429 0x220a528c18713fe) (w 0x113c29f4a53889a 0x295e3a1888894ab 0x1a8252cc6790561 0x227252dc6f1054e)) (q (w 0x297e3a18a5d93fe 0x852530c44d07a1 0x19d42b047958f2a 0x1ed63da83e294c7) (w 0x299619d83350451 0x24ca533c6770dfd 0x24d2534c73d0e86 0x29a6534893b0e92))) (q (q (w 0x1a8c3748a090db1 0x7ac37689e89413 0x281c13281f50452 0x2222535c1a10ce2) (w 0x29be4518a6d85d2 0x29c645082e9110d 0x15ca539c2e91145 0x7c41fb82290c22)) (q (w 0x1cc40f586ef0de2 0x282c252826b05b2 0x18c0d083890db2 0x61c29e4a758d4a) (w 0x29e60c580b694ef 0x14fa01cc03900ed 0x1b5c25a4a7b830e 0x29fe040824e94fb))))) (q (q (q (q (w 0x1fda540c1310625 0x183c2b94a8380e2 0x2a1e33c871c950b 0x1d6e3ae875b0019) (w 0x127a3aec17b0a75 0x3dc2504a898202 0x2a3636e8a409517 0x1cea510c5e51441)) (q (w 0x23d2547c6ef0a56 0x77c4444a91935e 0x2a5609983f69527 0x287254bc6e90e65) (w 0xd241684a1d8342 0x2a6e1da88769533 0x2a6c54eca0d13e5 0x2a6e2c986b900c6))) (q (q (w 0x2a5c54d8a2b1111 0x166413581db03ca 0xd345244a2b8d72 0x1c6438e82610c52) (w 0x2a7e03781249537 0x2a5c550ca311111 0x68451581eb05b2 0x2a8e35c859900c6)) (q (w 0x220c535846d13bd 0xefc1f884291112 0x2a5c24983a30712 0x18c0d081eb05b2) (w 0x1a8c2c98a2b0b2e 0x28ae55186b90b32 0xe243388429077d 0x273c283893494d7)))) (q (q (q (w 0x22d41df8431144a 0x124c53583a30712 0x10c44e78a3c94d7 0x29ac2498389077e) (w 0x28ac0ef82e903ea 0x1ae42cc80630396 0x273c5484a2b8b26 0x22a444884310526)) (q (w 0x18c0e584bf13e6 0x77c36c8a2b0b32 0x1a8c2c986b905d2 0x29ae25f8876947b) (w 0x1ae436c8a2b147a 0x22a2515c6a30b26 0x141c0e5889113c2 0xaa411383f6947b))) (q (q (w 0x102406884e31523 0x1a824dbc491136e 0x1c0c27a84e31522 0x11d425a89b7018e) (w 0x1ae41c483b5097e 0x1c0e35185970342 0x25724dbc4ff147a 0xb7443b83b508ea)) (q (w 0x29ac0ef80630712 0x13fc28389b703be 0x1d24517888292bb 0x26de0ef8a2b12ba) (w 0x20b2327c64f0a79 0x26fc45a4a3d945e 0x1d244ae81871392 0x257651589b70396))))))) (q (q (q (q (q (q (w 0x23d44dbc101059d 0xa4c51784ff0e06 0x228c53481cb1176 0x28ac37b895d0e7a) (w 0x28ac39e895d1526 0x257639e8a6c8e07 0x124420484e307ed 0xe241df84bf08ea)) (q (w 0xb944384a6b8d46 0x21dc2838a7694db 0x220c535844d076a 0x68403189931102) (w 0x1c0c4ae82e90712 0xb3a381ca2b0e92 0x4044aec49f0cfe 0x29ae1d188771457))) (q (q (w 0x1cec14889af1111 0x10241fb84d30d42 0xed423a89a30922 0x165c2cc81cb0712) (w 0x21c41358a6b1102 0x26a436b82e503d6 0x1aa40e586b9110e 0xe240d080631326)) (q (w 0x15da4c9c70305d2 0xc1c1a349a3873e 0xd9439d4a6b8496 0x2a46071812494ef) (w 0x25be10a896f0f91 0x72c4f089c31171 0x1b744d788b89527 0x1c0c0e58a930cf2)))) (q (q (q (w 0x2a8e1a483749527 0x2ca552c27f06f5 0x19e437f4aa78102 0x22d2555c2b11553) (w 0x2abe0c38aad93fe 0x2aa44fdc0e113f5 0x2aba558c3251553 0x2ace54988bb0e86)) (q (w 0x4407483a10921 0x1a840f882a90ae6 0xe241df84bf08ea 0x7ac35380630342) (w 0x89c1f585df0bca 0x68435c89970446 0x2ad62cb859300c6 0x1cec55bc6db0dfd))) (q (q (w 0x72c35c89cd0692 0x2ae621883250b32 0xed455c8a2b11e9 0x264c0e583a3156a) (w 0x208255acab31526 0x72c1d183b51456 0xe2424983be9573 0x25c607b89709577)) (q (w 0x22455ec40f049d 0x288401083f7068a 0x1cec08586ef0de2 0xb441a48531096a) (w 0xbac0ed81f112e2 0x208425f8475143a 0x20ac4198ab91576 0x72c0d086b90712))))) (q (q (q (q (w 0x264c381859900c6 0x12e455a8ab31526 0x2265598293064a 0x28bc27f8a4b0969) (w 0x11d44cb883101c2 0x61c35c83b5097e 0x23ca1a2c7031256 0x22453483451456)) (q (w 0x2a4c38181cb0746 0xa4c4fd40899566 0x25c614680b2868b 0x2240ef8703110d) (w 0x2a4e27f853a93f7 0x12fc23a82dd096a 0x2ace0c380890d72 0x2ad629b8a770ea9))) (q (q (w 0x2ae643b85071111 0x1b6c36e8a571569 0x1c0c2cc86b90dfe 0x27ec19280890862) (w 0x11e415286a093f7 0x2666074899894af 0x21ba4cdc4791335 0x1cea4fdc99313f6)) (q (w 0x28841148ab586be 0x2244515888a9577 0x72c4fd81df0112 0x2261da89930746) (w 0x22e24fdc2e7110d 0x27ec47981cb1456 0xe8c1da80891352 0xb9c43740898e06)))) (q (q (q (w 0x26ac52f88a29353 0x2064450817b0656 0xefc559889b132e 0x2a744c987030712) (w 0x1ae403185930112 0x1c0e064816a8113 0x1a824c9c4750969 0x286a52fc311061e)) (q (w 0x1bf2257c389095e 0x1f2250dc5f1065a 0x144c4b3c3e312ce 0x7ac1ae873a953b) (w 0xd760d082210de2 0x287a559c6f11569 0x7ac1358a0b9416 0x287e03183890342))) (q (q (w 0x2ad64558a2b11c9 0x60c05a89c30ff1 0x224250bca1702ea 0x22a255fca17139a) (w 0x1ce41a48abf142e 0xefc2188429086a 0x130c48143bf8712 0x1b6c37486d9077e)) (q (w 0xefe03181cb0d0a 0xefc50bc5250e61 0x287450f82e903f2 0x166435c85930112) (w 0x28944724abf80c6 0x1cc427f8abf1156 0x18c50e83a3077e 0x22450f81f905d2)))))) (q (q (q (q (q (w 0xefe35c85930b32 0x17a455fc3250df9 0x23fc449890311ee 0x29d436c8a030982) (w 0x1a1436d86ef1442 0x68429887310bca 0x76c1df83b51412 0x1ae450e8a1f05d2)) (q (w 0x16642cb859300c6 0xb6450543bf8112 0x18c1c486b9077e 0x25aa1dfc5990b26) (w 0xefc48284c30d72 0x2a521dfc5930112 0x25540b8816d086a 0x13b441945978712))) (q (q (w 0xac4504c0e112ab 0x24143a5893b064a 0x22ec14983bf0112 0x15ca505c88903be) (w 0x29d62bb8a1f8816 0x252a505ca0b14dd 0x265c4114a9582f2 0x265e04488fd01c2)) (q (w 0xdea560c4750921 0x2ad2561c32b02f2 0x21e40ef83a30396 0x2241df8a0b0e8a) (w 0x2b161748878956b 0x2241df8a0b0e8a 0xa4c4cb82b0958f 0x240c5638893064a)))) (q (q (q (w 0x21e40ef88ab0e7a 0x282c3a28ab5076a 0x158a1dfc089077e 0x101433549978cfa) (w 0x19ec2c14a0b8ce2 0x11441ea4ab5893e 0x2b2604f816e958f 0x1c62565c0950169)) (q (w 0x15642d04acd8c36 0x8a2567c6b90b7e 0x146c2584ad18c7a 0x43423e84b695a7) (w 0x149439a4ad58d92 0x2b66219864495af 0x2b6e3128627131d 0x167256ec67b0b0d))) (q (q (w 0x18642c44adf8ab2 0x2b8e33a858295c3 0x1542572c51f0aa1 0x1bf2573c4570a36) (w 0x18643984ae98bd2 0x2bb604a827295d7 0x128256ecadd093d 0xe8c2c34aef8752)) (q (w 0x264e25e899295e3 0x9ac16f805f03d5 0xb7e300870c84d7 0x127a579c3a911dd) (w 0x16c2d04af58752 0x2be634a873295ef 0x3257dc45107ad 0x1afc2ce47698ed2))))) (q (q (q (q (w 0x2bfe28e84b295fb 0x15642de86c50b41 0x2c0e04a81709603 0xd1a1b1c363133d) (w 0x186c32c499f8442 0x15542c24b0588a2 0x2c2628e895a960f 0x196a585c61b0cad)) (q (w 0x15542c34b0d88a2 0x10ea588c3a9161f 0x9140584b13812e 0x9a61348a20962b) (w 0x206a58bc5590b35 0x288258cc8b90656 0x2c6e39c87350c6e 0x2c7648e832b104d))) (q (q (w 0x18bc559896d1635 0xd7c39a496d8d7e 0x1ce258fca210452 0x71a39bc7370d1a) (w 0x9aa01fc03f048a 0x67c01f41c78342 0x9ae0d182a8807f 0x191a154c5e50de9)) (q (w 0x178432146478bc2 0xef61c483bc8c87 0x156a1e0c3890781 0xe1c1d0455b871a) (w 0x7ae0d081ea8743 0x7b20f7c1a103dd 0xe241e141ed8342 0x19162f086448787)))) (q (q (q (w 0x185a30ac5df0c29 0x67c0e246178bbe 0x7260cf81c8838b 0x29aa37ac6bb1419) (w 0x178456c47398e0e 0x17fe2eb85fe941b 0x17ea2fec5d70bf9 0x6640e945fb8bae)) (q (w 0x7560cc81d483a7 0xe5a239c38308e5 0xe041d9439786fe 0x6be0cb81ae8767) (w 0x18b2315c5d90c55 0x1764314462d8bb2 0x155e2ed85568c53 0x2a120d8c1970361))) (q (q (w 0x1ac44d14a6b8d56 0x2a162d68b109347 0x165a501c21d1405 0x177c3094597831a) (w 0x108628684208c27 0x2b6a4ecc6b113b1 0x16c45824ad98bb2 0x24e00d809295b7)) (q (w 0x322bdc1970af5 0x1d7c00647678ece 0x363b2800c8ebf 0x8523b2c7910429) (w 0x1e5c10a47918f26 0x1e4e3d883e2842b 0xf8a3cbc7b307c5 0x1ee41f147b18f6e)))))))) (q (q (q (q (q (q (q (w 0xf8e3dd83e28f67 0x11ca3dbc7c508e5 0x1f0c23947b98f8e 0x1eee3ea855688e7) (w 0x1b9a2abc7d30aad 0x1fac3b246e78fde 0x1e4e3f587928ecb 0x1f62239c7eb08e5)) (q (w 0x1fb43af47c38fda 0x1e463f687908ebf 0x1dd23cbc7ed0f2d 0x1fa43c147758fd2) (w 0x1e2e3f4878a8f07 0x323d4c7e90f51 0x1f9410a400d8fca 0x1ec63f287b0842b))) (q (q (w 0x1eaa3bcc7cf0ef1 0x1f3c3e047ab8f9e 0x1f163e787cc8f83 0x1eca3b3c7cf0ecd) (w 0x1e943b947b38f9e 0x1e1e3d287868ee7 0x1e3a3bfc7a50efd 0x1e943b7478f8f4a)) (q (w 0x1e9646980208edf 0x821f6c3ed0041 0xe1c010438b8716 0x1f1e4218020870f) (w 0x823e6c8d10041 0xe24010437d86fa 0xe361c680208713 0x821f3c3e70041)))) (q (q (q (w 0x21d401043f387e6 0x1f4e46380208f9f 0x823eac8df0041 0x235c01047d991c6) (w 0x1fa645f80208fcb 0x823f5c8a70041 0x230c01047ed9196 0x210e44780208fdf)) (q (w 0x823ffc7ff0041 0x7c1fb4021903e 0x207e42383f6803f 0xfda00ac01507ed) (w 0x217440f401b8036 0x1e9642e87a487ef 0x1f1a2adc1a50ab5 0x216c3e647c7832a))) (q (q (w 0xdf6422837c8f9b 0x1eea1c6c1a50719 0x6742ab47bb833a 0x1f3e41b87ce8aaf) (w 0x1f523e9c8530fa5 0x21b43ec47d590d2 0x1f9643087e48fb3 0x1faa3f4c84b0fd1)) (q (w 0x215c3f647eb907e 0x1fbe42787ee8fdb 0x1ffa40fc83b1085 0x205401047ff8fea) (w 0x184e34486128043 0xaca049c00f0125 0xa544e848438cfa 0x7c46d4847852e))))) (q (q (q (q (w 0x21d649380150036 0x77c447c6c70b41 0x180c22e8668914f 0x145c290801a917f) (w 0x231e14982b09187 0x2c32465c32306f5 0x263a468c27f0bd2 0x15942eb823307fe)) (q (w 0xea444b48d38ac6 0x11c41d5876091af 0x225a46fc49d0942 0xde2471c89d0c36) (w 0x16e44894b0584fe 0x2c462dc88ac961b 0x2c862d585b51231 0x2c8e192832b1031))) (q (q (w 0x2442592c5b91129 0x17144a44b278b72 0x77c2ce4b298c5e 0x1564596c62f1657) (w 0x9a2597c6c30b96 0xa441664269847e 0x2cce21e80b69663 0x2cd62b186750df5)) (q (w 0x1cd259bc44d07ad 0x3e43b04b398dd2 0x268628189a09677 0x110e221844907c5) (w 0x4a259ec7130d01 0x1a5c25b4b3f8182 0x2a0614f8a809683 0x2d0e30c84ff0e61)))) (q (q (q (w 0x35a5a2c7170a79 0x2d2623e8b478216 0x2d2e073812f0542 0x1dea5a6c07d0fa6) (w 0xb02083c107001a 0x1f742ff477b9662 0xa6c16645ff8f66 0x14ea5a7c0f91663)) (q (w 0x14c459c4b518a06 0x1b0459c4b538d82 0x2d5e293887496ab 0xb025acc67f0599) (w 0x1e825adc0d9034e 0x5c2199c333042a 0x343bb47a1811e 0x2d7629884b08eef))) (q (q (w 0x2d7e07580f306f9 0x160a5b0c0db0ecd 0x2d962aa8b638c36 0xb2a5b3c07d016d) (w 0x6c3ec4b698cf2 0x1e825b5c92f002a 0x20405647a18222 0x19525b7c08f16db)) (q (w 0x2cea5b8c5d70bb2 0x186c32a4b3b81fa 0x2dd62f4856096e7 0xdfc1c288c511ba) (w 0x177437e892896ef 0x1b745744b798bae 0x540df8abc96f7 0x4c43e98b4d0452)))))) (q (q (q (q (q (w 0x23c04b80950266 0x242c429817102da 0x177437d4abd9696 0x1bfc36f8a9c969b) (w 0xa643404b7d9356 0x2e0637086fe96ff 0x236a5c1c6c10e75 0x1c6a5c2c10b0222)) (q (w 0xbba5c3c25504ae 0x17f25c4c2c1053a 0x2e2e2eb87930fae 0x9541298b69170d) (w 0x2e363b2879c96d3 0x17f23dec7930f79 0xd845764b8f8466 0x2e4639f89ce95db))) (q (q (w 0x2d525c9c3651671 0x4343ea4b958e7e 0x94c1684b97822a 0x175c5a64b9984aa) (w 0x2e6e1178700969b 0x1bea5cec31b1701 0x2e7e2fa83fb14c6 0x161a3bbc77701c9)) (q (w 0x94c5834ba180a6 0x15542b14ba384ae 0x10742118582974b 0x2e860288ba0974f) (w 0x15825d4c62f0ce1 0x10943ef4bab8aaa 0x1c625d6c5d7171e 0x1c725d7c5dd0bb2)))) (q (q (q (w 0x2e825d8c34d0dca 0xc541ba4bb38aaa 0x14f420d8718976b 0x8bc37e4bb78a12) (w 0xd341ba4bb98bee 0x2ef653186fc9777 0xe1a5dfc0bb0eed 0x113c1eb4bc1808a)) (q (w 0x2ee64ee8bb89787 0x1f4a5e2c0d90581 0x2f1e00a801f0036 0x1d625cdc2331735) (w 0x2f2639a873b0c5e 0x2f025e5c0f30fa9 0x44c1704bc1833e 0xe8c27f84b2979b))) (q (q (w 0x2f4636d873a979f 0x1c6a5e9c5090e39 0x102427e4bd58dca 0x18244c04bd78922) (w 0x2ca5ecc6af067a 0x14bc22d816b02a2 0x2f6e088808f0036 0x2f7604b845b0165)) (q (w 0x116c31883b50875 0x1f4a5efc52f012e 0x1f742fd4be18222 0x1f9c3144be38f66) (w 0x1cec0e384ba97cb 0x2eee18d8bba838f 0x16725f3c35306f1 0x2f625f4c63303ca))))) (q (q (q (q (w 0x6c3f44beb8e7e 0x2fb6476801f002a 0x2da5f7c7a306b1 0x13dc5ed803f0072) (w 0x62c35a80f11712 0xc6c1a583748073 0x2f6e34a873a807f 0x263a5f8c4750975)) (q (w 0x271c1664bf39762 0x8cc1168bb8938f 0x2fd61ca83d29773 0x12445fbc4090741) (w 0x2fee00880eb17f3 0x116c27e818b015d 0x14ea5fec3ef012e 0x9bc58f4bff8832))) (q (q (w 0x2f665ec8b55139e 0x8a44ea86090e19 0x300e1c783d29803 0xe82602c01b1781) (w 0x12442048c07802a 0x1cc434a859c9813 0x302e2e187430c5e 0x303639886950b35)) (q (w 0x170c605862f0112 0xd9c58d4c0b8e86 0x304619d8a65181f 0x1eca609c32b0dfd) (w 0x1ed260ac5090a06 0x2daa60bc5090a06 0x1bd25b5c92f003e 0x14c44704c198e86)))) (q (q (q (w 0x307639e89809837 0x1cea60fc5e90cb5 0x112c29f4c218866 0x3096227853c9847) (w 0x17842f28731125d 0x30a61d184ba984f 0x3cc0104c2b81ee 0x3ac1c44c2d81e2)) (q (w 0x30c636f86fa985f 0x30b2619c32906f5 0xd444e34c2d81d6 0x166c13681ea938f) (w 0x178c2ad4c358b42 0x30e61378642986f 0x253261dc40f1839 0x134c1544c3d8dba))) (q (q (w 0x310623e838a987f 0x2ca621c6351431 0x1cca622c287012a 0x2b2623c63706ce) (w 0x1d0c36c4c49811e 0x10b43224c4b8d6e 0x2f0e0388bc2989b 0x313e1e8841d0a79)) (q (w 0x314643d82e31159 0x1bfc1b1863717a1 0x2f4618a833b14ca 0x8f4031835d0451) (w 0x12ec1708663050e 0x139408983650072 0x1b040788bd11712 0x13fc4408837053a))))))) (q (q (q (q (q (q (w 0xcac5be435d88ea 0x14ec439887f18a7 0x31541ae881698ab 0x113c21f84450fee) (w 0xb8c29f853b087a 0xadc53f822886bb 0x299461b86a1053e 0x19b431b862f0e42)) (q (w 0xe543c381ae94ff 0x1b7c11a856107c6 0x1bec59a87010cea 0x229458c8b7c98ab) (w 0x2d6a62bc53b1162 0x29fc2b281250d3e 0x315c53283c50792 0x18bc45785550b06))) (q (q (w 0x179c33686190c6e 0x11143fd828f18aa 0x14fc21e844f087e 0x22cc45288b11622) (w 0xd7443888b7107e 0x1d4c36087590556 0x313a1aecc510a6e 0x139401c4b5b887e)) (q (w 0xe622787f71102 0xe2627c06b0245 0x220441b86c117a2 0xe629d853f09fe) (w 0x111401c8c53102d 0x21cc29f853b087e 0x2a7201cc2e310fe 0xdd437c86810992)))) (q (q (q (w 0xa4434c873b0692 0x2f4627f85550e1e 0x291616086db1489 0x11d40788bd10d42) (w 0x10fc2228c5518ae 0x1b04155853f0a76 0x30dc45788b1114a 0xe443885c5040a)) (q (w 0x169c33286670cc2 0x14dc3ac875306ba 0x2ee4619403998a2 0x23c03e87ec86bb) (w 0x62c5a580b5016e 0x201c5be8b1d17a3 0x14ec29f84191192 0x4ec0b94c53969a))) (q (q (w 0x3ac3f88111011e 0x1bc439180f1185a 0xcac14886a10582 0x13245be8681062a) (w 0x1c3c54e84c70dbe 0x14fc20c84750d82 0x1c8e5a6853b09fe 0x160c0e68a490c55)) (q (w 0x1c8c1c088410b0e 0xd745ce8c530aaa 0x2d3429d84190e1e 0x14fc227853f173e) (w 0x1c8e07882c086bb 0xd72524c3c90245 0x14dc3a987590c92 0x2e8c1bc435d986e))))) (q (q (q (q (w 0x31662fa856098af 0x1e0c0d74c5b8722 0x8141ae4c5d805e 0x1994333820b0b8a) (w 0xbbc29b87590b4e 0x2aea1aec0390586 0xa3c14288090fea 0xe2a332c66d0516)) (q (w 0x1cc03a8a7f1696 0x314c42b8807163a 0x1994331862f0bc2 0x14fc21e853b09fe) (w 0xb1c52446638d82 0x2c1c2aa86810b06 0x2df433286190cc6 0x2a742f386df0992))) (q (q (w 0x1b0438782ab18aa 0x13fc5cf843d169a 0x14fc227853b0832 0x18bc2c18c528cc7) (w 0x179c033866d0c32 0x1ff42b083d3051e 0x198c1c0837f070a 0x14fc2278b9f087a)) (q (w 0x1996298873a8cc7 0x14dc3a986630eb1 0xd7401c82c305de 0x2ca40f088da8cc7) (w 0x6bc16080230542 0x20bc0d3878701e2 0xca4195856707c6 0x1c0433a86df062a)))) (q (q (q (w 0xa3c33685e70df6 0x113c21f83cd101a 0x2494155843d088a 0x16b448d862f11b2) (w 0xb0c177853f0b72 0x1d4c3ac835d0cc6 0x2f121aec0390a6e 0xa441af81251306)) (q (w 0x2cec1658abd00de 0xde45cc825301ee 0x62c3b28251069e 0x17ec41287d70fb6) (w 0x1bfc11d83150656 0x201436f828f0df6 0x113c21f84ff153a 0x2e7429f853b088a))) (q (q (w 0xd744848851118a 0x1d4c38787590c92 0xe416182ef0a6e 0xe041bf83d08073) (w 0xf360d3820c86bb 0xece1e8806b0765 0xf42331cba70a79 0xecc1eb4667874e)) (q (w 0x1fd65ff853e8767 0x832524cb8d0501 0x7341654a7f80ce 0x7441674abb869e) (w 0x1e543b38b3b157b 0x105c2c14b298f32 0x198e3318b7d8836 0x18aa01cc1870071)))))) (q (q (q (q (q (w 0xd40594b8d8fc2 0x18bc3364035816a 0x9ec1bd4bc58b8a 0x314e29384b097ff) (w 0x6ba62ac10b0fa5 0x17145964c5f846e 0x318630c8584965b 0x166c1dfc3bf0b39)) (q (w 0xf02631c6b70e1e 0x319e2c78c658866 0x137c06380150711 0x31a6030849109d2) (w 0x3092257c061095d 0x55c0454c6b830a 0x2d4120803d0822 0x1a9c248403d815e))) (q (q (w 0x9062f4865682af 0x2bda636c6c3152d 0xc944d34af780b2 0x21ec2da888298df) (w 0x31ce229865a98e3 0x12dc25a84310781 0x18741d3858298eb 0x31e62d9887c98ef)) (q (w 0x15ca63dc081016d 0x220a63ec6050382 0x2242ce4c7f8b76 0x15642b94c818b36) (w 0x16fc2ac87629907 0x42408787ce990b 0x322619589aa990f 0x1f3a645c475096d)))) (q (q (q (w 0x2b3a646c0f301d6 0x15646404c8f83d2 0x109a648c6b90b7e 0x18841d284218842) (w 0x324e35b8b38884f 0x2b1a57dc07115f5 0x4546454c9580e2 0x325e280853a9917)) (q (w 0x2e6e1948b9b06f5 0x32660cc819b0595 0x2a2264dc0710ff9 0x2dda64ec3830702) (w 0x1a8264fc8c50b6a 0x328e3528ca18ab2 0x384652c179023d 0x32a636e8680994f))) (q (q (w 0x2234655c2e910e5 0x32be0bd811e995b 0x2072658c17b0a7d 0x171c1e04cb38266) (w 0x32de0c3811e996b 0x21ca65ccc9d1179 0x6044ff4cbb8b9e 0x28de51b871a997b)) (q (w 0xe141c182930d01 0x1cda660c6dd197f 0x9c40b84cc38c6e 0x16ac2c14cc58e6e) (w 0x1cc430c862f1192 0x235434086dd11c2 0xe141c18381193e 0x32e2663c8c50dee))))) (q (q (q (q (w 0x16ec5304cc9897a 0x1582665c37f0702 0x18044628ccd8b72 0x333e1c2837f0bce) (w 0x1582659c1811965 0x17a41c2837f0b6a 0x144c1a7896e99a3 0x26ac5ce8b9b06ea)) (q (w 0x4cc40e832b0a76 0x233442083df193a 0x26e2659ccb307c2 0x51c5cd837b014a) (w 0x21040c0832b0a7e 0x2961ed8005119a 0x30024dccccb11a9 0x233c422873f1986))) (q (q (w 0x18bc3984cd38dd2 0xe044ef4cd58d7e 0xbe45bf4cd78706 0x33661c2838316ff) (w 0x127a66dc51d11c1 0x32a266ec3830702 0x223446e88e10526 0x337e29087369953)) (q (w 0x541be4ce18c6a 0x339622b8ce3803e 0x12da4adc95b11c1 0x91c0e24ce78d8a) (w 0x339622e8ce499d3 0x33ae31a85330e6d 0x33b637c84f911b9 0xdf2677ca891179)))) (q (q (q (w 0x2072678c0c901de 0xe7c1be4cf3868a 0x33245848491019e 0x238405284751182) (w 0xdd41a783510696 0x33cc44686b316be 0x49c40e81790656 0x268a679cc9d117a)) (q (w 0x2e2446a869d0b96 0x54c4608a010582 0x11d41cf8491097a 0x4bc1be81c30d66) (w 0x33cc64e88bd0d9a 0x324076837c99eb 0x15d267accf319ea 0x23542f388730b96))) (q (q (w 0x12f44608a010e02 0xabc1cf81a70922 0x11d4678812f06fa 0x223414983250d62) (w 0x327445e8cf319ea 0x33d636682ec99e7 0xec1e98bfd1935 0x302427684f702a2)) (q (w 0x1ad423a85b90922 0x22f41bf88cf0702 0x231466888d5193a 0x237467a84d519e6) (w 0xa3c5b34c9b914a 0xf4c3fe8a3300ce 0x16e41ae843d089e 0x326c66488c110e6))))))))) (q (q (q (q (q (q (q (q (w 0x23541bf8381027a 0x237467988c519a2 0x1d1c56b4b67914a 0x29447088c10d82) (w 0xc2c1ba834f06a2 0x5e419582f30622 0x445b3881d0276 0x235464e88bd024e)) (q (w 0x135467988c519a2 0x256a5b3c8dd114a 0xcac1ba83511992 0x4bc28f881d02f2) (w 0x33c06a8c9d117a 0x2e741a780a492b7 0x4bc40e832b06ea 0xdf44ad88c1030e))) (q (q (w 0x2374452812716ce 0x2eb2052ccf516be 0x159c66c822f0b6a 0x21041bc83750aca) (w 0x9441ed838506fe 0x159e0dd8229118a 0x1b1446485af16c5 0x22f428f84bd096a)) (q (w 0x256e1c28381193a 0x159a5b3c4eb0149 0xb0417781a70366 0x233c4228375062a) (w 0x26e22b3c8a50d9a 0xd444708c1b19a6 0x327445e85670692 0x5e435786f7114a)))) (q (q (q (w 0x2d9c46081350acf 0x324052812f103a 0x257c40e40c981a6 0x2234149812f01a7) (w 0x32e2064c8a50192 0x6e41774b6788ea 0x13e440e4c9b8582 0x326e5af8c9a99a3)) (q (w 0x22344afc29312bd 0x4ec18783051936 0x1ab436684d5027a 0x29445280c906fa) (w 0x52052c0a519a2 0xc1458f8c3b0a66 0x211409d821b0442 0x1cf435b86a3119e))) (q (q (w 0x32da064c37d09f2 0x156c1cf815701b2 0x12d425880f7076a 0x4ec00a8a5f0a5e) (w 0x12fc23a84f909ea 0x233c66b88bd0d76 0x324470837d0d46 0x311a064c4eb1182)) (q (w 0x32446c430f8dd2 0x32e2064c4d5014a 0x1c40924c3b8982 0x335e22c855099a7) (w 0x33ce25a8431096d 0x33de35d84bf0969 0x7c06780d50a5e 0x27c44604cf9919e))))) (q (q (q (q (w 0x13fc53e4cfb89de 0x33e42078cfb0e1a 0x33c06a86a30d76 0x32fc6564a7d9972) (w 0x128e08084a299f3 0x29f653e86db19f1 0x1b62649c73d1925 0xd441ba4cf98d72)) (q (w 0x20740bc8c1b19fb 0x33c06a84b5025e 0x32e425f86bb062a 0x3560bd894a819f) (w 0x229406480cf14f9 0x32605288d909aa 0x32b2067c4090921 0x29f640e88dd068a))) (q (q (w 0x2da67fc325055d 0x280421e88d5051e 0x61c52a87fd0a7e 0x54465682ab05d6) (w 0x33c4248803b029a 0x1a9c45280c914fa 0x23041be80a511b2 0x33ba0a6c8a516ce)) (q (w 0xe0c1c0814d097e 0x4bc45280a511b2 0x29446c88a514fa 0x27fc46a414d8192) (w 0x282a53ec1870e86 0x1cec4704b678516 0x33c630c858299df 0x233c6724d019192)))) (q (q (q (w 0x14944c388e099cb 0x171c4394d0389fe 0x341e36e8acc9a0b 0x342635c85c30db1) (w 0x32b2685c5bf19f1 0x236406488dd1982 0x2372064c8a5014a 0xe042514d039a06)) (q (w 0x147c45e44a38706 0x58439a44a38946 0x1a2465c8b090a3a 0x1adc45286d90d0a) (w 0x53406488e10e8a 0x2baa0b0c0a511b2 0xe0434085830db6 0x1adc575c3850706))) (q (q (w 0x327445e851d0b4e 0x22943a2888d0526 0x58443985c71192 0x32447088a51876) (w 0x32ac05288d9029a 0x1542052c0a511b2 0x18425a40c9831e 0x2ddc46a414d8962)) (q (w 0x169c43985cd0b9e 0xdfc1c08a6082c3 0x2dde1db84b294c3 0x13bc00d8d0d8222) (w 0x2d9466d88c09a1f 0x23142d3838114c2 0x336e2e788d50b9a 0x1cf43748cf10e61)))))) (q (q (q (q (q (w 0x1aec1c2838111c2 0x235466d8b651192 0x21cc2e685cf118a 0x169c0b08d051192) (w 0x16c42c141618702 0x33c62d888d499b7 0x1aec23a84bf0299 0x2bae57588e09a0b)) (q (w 0x344627f89871835 0xa3c1064d139a0a 0x2d8c4704d1580ce 0x1b643a4873d11aa) (w 0x1aec1c28381097e 0x1d246784d178d46 0x12fc35186bb0db2 0xd444a64cf19a2e))) (q (q (w 0x344c67888dc9a2f 0x33c60b080a5114a 0x166c0f384370c89 0x78443941e78b42) (w 0x44425d4d138b42 0x13043a786d89a33 0x31ac3fe4d1b8d76 0x13fc0b1806500e6)) (q (w 0x21cc0f081110976 0x230434d83bb0d76 0x5343a58d0282c7 0x1a6c0b184c10db2) (w 0x79a0b1c6bb0d0e 0x12dc25986891a36 0x168402f84c115fe 0x15ca0f3c6bb0776)))) (q (q (q (w 0x58c6894d038c02 0x58467888c90776 0x58635d80a5114a 0x7120b1c05f096d) (w 0x32744524cf18c22 0x5860b088bd1a27 0x345a660ccc111b9 0x30e439a4d1d8dba)) (q (w 0x347e35b8c398e62 0x1ff446a828f0ce1 0x10f4227844d0c32 0xdfc1c083d10b06) (w 0x141c4c34d21870a 0x144c118896e9a47 0xcac1bd853b028e 0x2354519873f11ba))) (q (q (w 0x4440478ccb02e2 0xd441a788e11836 0x21041ef83490696 0x61c45e83e1119a) (w 0x332c14043e18ffa 0x8bc14c87650f3a 0xde41ba82cd1732 0x2104091807107c2)) (q (w 0x344c0528127119a 0x61c0b088d9114a 0x144e1db84ba87c3 0x25be37684dd0275) (w 0x116c2b886610875 0x12ec0c984870d1e 0xedc04e89e70966 0x13d409d801b0442))))) (q (q (q (q (w 0x3dc467860109aa 0x334409e86ad08ea 0x14dc38787530eae 0x58468988bd07c2) (w 0x3332692c0a5002e 0x2da41938cd9175a 0x3494462837906ea 0x1d5c37b864919a2)) (q (w 0x210438783510ea6 0x14dc1ed838506fe 0x22940b088d9030e 0x1b841948790975b) (w 0x18ac34083750fc2 0x160c16382c9039a 0x1cfc2d988dd0b0e 0x332c1dd88d51192))) (q (q (w 0x2eb447086c10976 0xe0c1ef838108ea 0x3dc1c288cd1082 0x344c45e83e1030e) (w 0x2294052816111b2 0x6c27a875287c3 0xf8426c852f0a62 0x14dc0b080a5119e)) (q (w 0x331a1f0cd13117a 0x1ac444682931a22 0x22f435688dd0d6a 0x2eb63418685193a) (w 0x23841a486c10e69 0xc9436d86dd06ea 0x327445e8d11197e 0x156c14886a0997f)))) (q (q (q (w 0x16cc69085cb198e 0x332c46488d510e6 0x11d446784bb0776 0x34822adcc9d117a) (w 0xb0417782050b66 0x304c18a881d01e2 0x23241a886dd06ea 0x1a4c36086c511c2)) (q (w 0x223464e88bd175a 0x23641f08187197e 0xb02177c8a502c2 0x3c42d98d21040a) (w 0x232446a88731822 0xeec665813b0552 0x156c25d86990622 0x32fc4468d1105de))) (q (q (w 0x327445e811108ea 0x233c42288dd1966 0x2945d68187002e 0x22940b088d907c2) (w 0x25bc09e8cd085df 0x13fc4c24311802e 0x14bc67d801a8ab7 0x25be46784ff09b2)) (q (w 0x1cc147845b0125 0x64c665887311aa 0x86c185809d02e2 0x103c09d801b0222) (w 0x5c467870d09aa 0x135409d40938a6e 0x25bc00b8093060a 0xf845d682ef0622))))))) (q (q (q (q (q (q (w 0x2940b088d9114a 0x229465c82ef09f2 0xc2c04e81708127 0x13bc09d801b0222) (w 0x147c26a8d0f0a8a 0x22f20b0c8cf002e 0x5320c9cd13097a 0x582177c68d0d2e)) (q (w 0x230468988bd09e6 0xdd20b0c0a50126 0xc46195830582f2 0x23841a88133103a) (w 0x22f4664814d0d82 0x237426d84d9193a 0xedc274801a87c3 0x147c46784bd0966))) (q (q (w 0x78458044d58222 0x16cc46a88c90776 0x135445e44d98b76 0x2940b083e1193a) (w 0x24e04988c1114a 0x21ca052c01b19c9 0x1b0456b41618b96 0x1bfc1a488e10db6)) (q (w 0x5d419583751356 0x22f4276881d0a96 0x229427588dd193a 0x135600d8ce287c3) (w 0x2920bec17d06f5 0x2962018457119e 0x1bfc276832b1039 0x1d1c46e88e10dba)))) (q (q (q (w 0x13fc25144db8e9a 0x136c26f80a50aa2 0x2960c988a507c2 0x19ba1f0c8cf09a9) (w 0x93430a44d584ce 0x136e2ac8576849b 0x160c4a283b51191 0x1c044d5864b11c2)) (q (w 0x207419583850702 0x33c26f84ed07c2 0x22f41ae86b308ea 0x13ac46e8c9d193e) (w 0x23542dd8193114a 0xe041e94545814a 0x256c470496f86fe 0x5e408f80f71612))) (q (q (w 0x207454488bd08ea 0x3641c1838101e2 0x229405288d50a8a 0x1aac16f40a58326) (w 0xb7e1a883728327 0x1516215842d0e6d 0x2234276895f1039 0x2382052c8a5014a)) (q (w 0x1d143a5895b9982 0x13fc25188a4975b 0x28b61948a2c8947 0xa4c2518b6515d5) (w 0x173444688c9118a 0xe0443982e90b8e 0x169c05288d9114a 0x23845b188c88947))))) (q (q (q (q (w 0x169c25186b70d72 0x29446c83850702 0x2bae1a882cc8947 0x32fe0808cb38526) (w 0x22f443982e9111a 0x25ac35b86bb11c2 0x29446c88a50946 0x32629280c88947)) (q (w 0x330613f84510cb1 0x1a9c2758c4b12b5 0x229444680a511b2 0x128c46a8cab1976) (w 0x1852251c0a511b2 0x2eb4656495b8496 0x29446c88a50946 0x2eb623d814c8947))) (q (q (w 0x186c1c2838119b5 0x128c61d88a49957 0x2302052c0a511b2 0x169c251c0a514c2) (w 0x344c37a88bc94c3 0xe0424d4a6194c2 0x29f43aa4c3b8706 0x230453086490dee)) (q (w 0x13fc38f4a7d814a 0x2bac07b84b5195b 0x223414984bf08ea 0x2314648861905d2) (w 0x232425185b710e6 0x1cf447083511956 0x23044528a7d11ba 0x22f435d8a61014a)))) (q (q (q (w 0x20c05b44a39a26 0xba46544a6188c2 0xe0c37a87490e86 0x344c45e88a5070a) (w 0x128c46a88730b9e 0x1bf41198a488947 0x306c0388b9511ba 0xb141a8812311c2)) (q (w 0xdd41bd8349069e 0x19e414c8c9b062a 0x192446688410522 0x29446086b5030e) (w 0x15d2162c4a3114a 0xe432e8661073e 0x1b041a487350e76 0x1b6c36e88e106ea))) (q (q (w 0xe0c37b8d110d02 0x124c35a8187070a 0x29446088730372 0xc3a53ec4a3114a) (w 0x159c40e430f8e7e 0x29f446e833f066e 0x2d7c35a8c9b062a 0x236405288c1058a)) (q (w 0x2104524433f8946 0xc645b48567919a 0xde411784f9103a 0x1924452835106ea) (w 0x292605288c1030e 0x23845ecc73f17b1 0x14ec52a84ff1492 0x23040c388cf108a)))))) (q (q (q (q (q (w 0x562524c693014a 0x29543fe8a3300fa 0x29f418a832b103a 0xb1419f8a4911ba) (w 0x23045af81870126 0xa845a342c5814a 0x24c5af82c506fa 0x16e42b2409388ea)) (q (w 0xe141bf81bb118a 0x21cc0d384a311b2 0x19bc2e28d00858b 0x17f437b80390ce6) (w 0x6bc14787870fbe 0x179c21e87fd046e 0x15841ae8bc30aca 0x141c088c50b72))) (q (q (w 0x23041ed838506fe 0x192425188d9014a 0x1624986b50556 0x72c0f085871191) (w 0x19c3fe828f041a 0x58426c896f1786 0xe141bf8381000a 0x29446084a311b2)) (q (w 0x32e443982c50126 0x26e425182ed114a 0x128c46c80a51182 0x24e0c08374800b) (w 0x12c2052c6350ce1 0x16ac2b042c58782 0x12d219fc38506fe 0x12d2251c47b0a52)))) (q (q (q (w 0xc8c1ba44d988f6 0x26e61a48372914b 0xb824bbc6ab12ed 0x22f41488a338d92) (w 0x1c5c389849b0d02 0xe141c183810692 0x9743154713800a 0x29de3618a769493)) (q (w 0x2a5a53ec2910561 0x1cc25a3c6c30c32 0xe045b14b5f8a3a 0x14dc2624b63870a) (w 0x326e2d985869837 0xe040e581df1192 0x33ba654c005070a 0x32e627f86190e22))) (q (q (w 0xe0465dc5b30b05 0x6340694cc7870a 0x10cc4f9805d02e2 0x23242e0859d0b42) (w 0x1a743408cb9198e 0xe0c17082910d32 0x32a427f8005070a 0xa54190856681a7)) (q (w 0x46c340837906ea 0x1c44313871300e2 0x16cc66383d316c6 0x1b0c36388e11192) (w 0xe141bf83830702 0x21cc65480f7000a 0x1c463e0878c8acf 0x189c03881d308aa))))) (q (q (q (q (w 0x161c1ae83d316c6 0xf7c1c085b3198e 0xf6c1c2837f0012 0x2832389c0050586) (w 0x16742d085730c0a 0x1c4c46485590b82 0xd6c4708229036e 0x159c069836506c2)) (q (w 0x306c46088731952 0x1446788450d62 0x127c07b849b0d9a 0x34e45e83810706) (w 0x194c10685c511a9 0x159e00281df04ea 0x20741568ced0d01 0x69c2b388cb06f6))) (q (q (w 0x15942b080670236 0xe042dc835d07a6 0x21cc1c2837f0706 0xab61c08383093e) (w 0x1a0408b82ff06e9 0x1e4418b82950562 0x9740d481d30f12 0x16ac58785830aca)) (q (w 0x34c46282ad1192 0x21041c18381093e 0xe141bf8009119a 0x34e45e80050586) (w 0xab6361836505c1 0x34c44682e310e5 0x1bcc52b40d3800a 0xe645e0822907c2)))) (q (q (q (w 0x21142b98571036e 0x159e3588005119e 0x180c11489eb07c1 0xeec31985670c0a) (w 0x1ac4580859d076a 0x1b2446788450ab2 0x140ef85c508ea 0x159414783cc87c3)) (q (w 0x25bc03380710ffa 0x77c1f088c50b72 0x141c2837f0b8a 0x1bdc3a943cd90e6) (w 0x8dc33785fd07c3 0xdfc19f85650bce 0x235436683db070a 0x19b46678752867f))) (q (q (w 0xcfc46281611a42 0x1f0c3f3862b0e1e 0x10f40e987890f1e 0xd74147861904ba) (w 0x1c43fe85830b0e 0xf3446485b312de 0x230466588d510e6 0x241ef8381097a)) (q (w 0x1b3400282c3070a 0x115c62140d381a6 0xb3a0b0c74707ca 0xd7c540433f92ae) (w 0x8a45108a6506ff 0x31021e6c28d050e 0x1b1425984b50776 0xeec047898887b7)))))))) (q (q (q (q (q (q (q (w 0xd2c05d89d08acf 0x1c4e1658abb059e 0x27ca3e1c6bf0b35 0x1ff62ce859f0d8a) (w 0x168a420c6c713d1 0x263a465c62f0d7e 0x25aa4c4c35506ae 0x1140e2496b8986)) (q (w 0x161c12e81d293a3 0x156445349e98b06 0x2a062f786fa93d7 0x46e1ea811b0a79) (w 0x1daa60dc5b118ed 0x1c0a620c47901d6 0xc2c09d4703818e 0x16cc2dd89188617))) (q (q (w 0x31b61b18c6c9887 0x255e08089570599 0xac263bc4f91059 0x11ec6294847908e) (w 0xc2c0b54c538d82 0x6d4144820c9953 0x18442bc4cb980ea 0x27ae2e089ea998f)) (q (w 0x190a664c2370e01 0xaba665c2710872 0x127a664c32d1992 0x333608282cf00aa) (w 0x26961a885071349 0x33fa667c2e91069 0x336641c81970336 0x2cd266dc32b06e9)))) (q (q (q (w 0x13fc24e4ce38bd2 0x79456f4ce58e76 0x33b6171883495bf 0x2ce24bdc97b0939) (w 0x21ac1a486c10a3a 0x66c0cc89af1932 0x66c0cc82ce99df 0x1d044d7886a99f7)) (q (w 0x33b441e819b0332 0xb3c080884899ff 0x33fc0cd819919de 0x29aa677cced107a) (w 0xd4441e4cff8382 0x33b441e8c9919da 0x32641a48b529a03 0x20f44248d0110d6))) (q (q (w 0x33b441e89b719da 0x2a5a5a9c19b0332 0x26ba687c62f0d7e 0x14fa688c19b0332) (w 0x159a229c4530312 0x165425d456780e6 0xae423a85958d42 0x11f43e342b98d5e)) (q (w 0x165616085950372 0x8a42c785991971 0xa8414f84bb0f8e 0x275415c85950d3e) (w 0x161442a863d0ace 0x1b04298873b0c32 0x114c3f981011092 0x3dc64c8349106a))))) (q (q (q (q (w 0x1cfc374885f19f6 0x67442c81950332 0x21343578ced107a 0x21aa15ccb5319de) (w 0xae615c85959a02 0x1eda3e3c3ff07a1 0x16ec43147f38f62 0x165439f873d10be)) (q (w 0x1cda15ccb530572 0x26da2cac61909fe 0x1c6242cc19b0332 0x20f25a9c6dd0a0e) (w 0x162a42ccced10b2 0x33be30c86971852 0x33ee29886c11325 0x2882680c8591092))) (q (q (w 0x6ec0ed85730c0a 0x20d42de86950d0a 0x1a5401c85bd0b3a 0x18bc39d87370d0a) (w 0x1b0415c8867032a 0x213442c88490a62 0x3dc64c83491a02 0x21ac0cd8199059e)) (q (w 0x33b441e8ccf1a22 0x654500885e832b 0xb3c07b8d01109a 0x3444435819b0332) (w 0x1cda0cacced107a 0x217c3ac85af18c2 0x218c15c819d0332 0x33bc39a42b9999e)))) (q (q (q (w 0x1b040ce81990e6e 0x1a2434d89e4909b 0x16ac25d883510a2 0x19842c585850746) (w 0x6740cc86190cba 0x326a2c5cccf10c6 0x1cec34b84bb0746 0x67415c884d0b16)) (q (w 0x216442485310d82 0x3dc64c83491a02 0x21ac0cd8199059e 0x20f466788631a22) (w 0x65442a419999da 0x3dc25d41958332 0x167421989f28333 0xae630c8654833b))) (q (q (w 0x229a2c5c19519b1 0x18bc6314835833a 0x65c0cd82b2907b 0x32120cbc1951072) (w 0xa0c565419b890e 0x213628389f09093 0x65c07084f91025 0x65441c858b10ce)) (q (w 0x65e3638ade832b 0x162e27f843d0a79 0x20f2409c18706f5 0x13fc4df48398b86) (w 0x155e1c28556907b 0x9323ddc3850f75 0x1a8c60e424d8826 0x214623a8cf68827)))))) (q (q (q (q (q (w 0x2c3a42ac73f1a1d 0x16ac58348598b56 0x218e2d58bb290bf 0x3202433c6bf1815) (w 0x1afc596486b8d72 0x2b7e35c8ca293cb 0x159a587c6c91915 0x16a45b245678222)) (q (w 0x23462db88d0965b 0x2fea5b2c5ab1749 0xfc40b04ba58d6a 0x17fe2eb85fe82c3) (w 0x30025bac5b516e9 0xf945fe4bfb8d5e 0x71e36081c697fb 0x109a600c27d1865))) (q (q (w 0x1afc5e444278a1a 0x11ac1f284689793 0x167c34785a288d3 0x167e23c8ba488d7) (w 0x2f62213c441084d 0x37c5b045a38d82 0x7c6024b61832a 0x2f660d682b2974b)) (q (w 0x127a602c741139d 0xea4605c47101f6 0x2e4e3618b92983b 0x30ce17a82f70595) (w 0x95c12a89e30b09 0x1142b683a093c7 0xea42c1456d819e 0x482640c55518c3)))) (q (q (q (w 0x242c5e34c8b8202 0x326636186a0978f 0x127264dc04d03a5 0x1f242884ca381f6) (w 0x17ac2b04ccf8f2e 0x30ba66cc67b0722 0xa6c1674c2f81e6 0x5fc29f4ced8206)) (q (w 0x16e4486417f889e 0x1c843504cef8b76 0x18f439d47258e4a 0x27764ee8ae899ef) (w 0x1afc2d285e115a1 0x340601883d695a3 0x6c00a801f0ffd 0x1cf44e74d0f9012))) (q (q (w 0x94c12e86589a23 0x1ede26487b69a27 0x2ffa690c3290dfd 0xd9c5644bff8306) (w 0x15c02d84b29593 0x147c08583da9a4b 0x263a693c01d0022 0x15942b183ff0bda)) (q (w 0x142c38c4d29832a 0x254c38d4d2b8dc6 0x142c286898e9a5b 0x116400a4d2f832a) (w 0x1d045c94d3188be 0x1aec3a489689a67 0x2a6e0ca8a9a92d3 0x234a56cc19515b1))))) (q (q (q (q (w 0x6543ad48d3832a 0x360ca800c8eb7 0x1da23afc1950ebd 0x6543b04769832a) (w 0x1d9e0ca87668ec3 0x10923ccc1950f31 0x6543ca4425832a 0x1d960ca87648f2b)) (q (w 0x8523c8c1950f21 0x65446f4215832a 0x41e0ca810691bf 0x263a5f9c19517e5) (w 0x654199498f832a 0x1dde0ca87768667 0x2cea5dfc195177d 0x6545944b3b832a))) (q (q (w 0x1c4e0ca87129653 0x211a4c4c1951311 0x3a43e74195832a 0x1d9c3c681d4908f) (w 0x34de3b387989a6b 0x34e63b3878d03a5 0x6c269dc0bb1742 0x17042ce4d3d8f02)) (q (w 0x74a69fc55903be 0x34426a0c7950f16 0x22ec45c8d118d6e 0x3516286871e9a87) (w 0x247a6a3c44d0cb1 0x1fba6a4c6b70d72 0x23f400f80150036 0x1b2408684b49a97)))) (q (q (q (w 0x17d44c74d4d88fa 0x1bfc38086e10dbe 0x293e0d08a4e9a9f 0x35461ed83c10965) (w 0xabc158802f0af5 0x1c6420c86548af7 0x6a41574d538c42 0x355e1dd85a09aab)) (q (w 0x1ed26acc6c503c2 0x18a26adc5050a02 0xd8c39d462984ae 0x357e08082cc9abb) (w 0x77c2d24d618526 0x35963638d3e9ac7 0x2caa6b3c05b13e5 0x16f42ce4b2b8d8e))) (q (q (w 0x1674031859a9ad3 0x34661dd8d189ad7 0x1c6a6b6c6a30e19 0x17946b64d6f95b2) (w 0x11d41624d6d8bbe 0x263a6b8c6bb1a0a 0x1adc3994d738be2 0x3844154d75925e)) (q (w 0x1b243504d778562 0x35e62f185e508ea 0x1cca6bdc6b5053a 0xe8c2354d7d8d7e) (w 0x3606080833e9aff 0x72c36289cb11d9 0x178c2f0846b0b36 0xb841d18a8a9397))))))) (q (q (q (q (q (q (w 0x360e27c882a9517 0x9044914d859256 0x27442b842419256 0x82444049d18ae6) (w 0x18402e89e69b0f 0x141c08089c69b13 0x242c4c185729b17 0x178c2ef82270446)) (q (w 0x178c2f08b2a9b1b 0x363e54382ca9657 0x22026c8c1f50b39 0x2d645444d9383ea) (w 0x1ff26cac10116b3 0xd441bc81751b12 0x167423586bf125e 0xfc411185e11b26))) (q (q (w 0x1ff616182750bc6 0xd4449786bf0e75 0x36262f085e50692 0x1ff644082090ff9) (w 0x364e45982091655 0x1e6a3fec8810ffa 0x22cc35f892f06a2 0x23b46c38b2b0b3a)) (q (w 0x178c2f080630776 0xe8c3fe84ff1102 0x1e2411a87908f37 0x19d437181d51a52) (w 0x261402886210c46 0x271c16f8bb10e3e 0x233c2ea83511b1e 0x1ff427f857d04ea)))) (q (q (q (w 0x248c2e0890b0b4e 0x24ba4c2c8810b8a 0x36443fe89850a62 0x1b1444085e30bc2) (w 0xfc43cd89f31b26 0x1b1c6b1479b9102 0x24ba4e3c5e30bc2 0x8742358ad1130a)) (q (w 0x178c113885d0bc2 0x217644089c71166 0x7dc3e189c9125d 0x271c459885d0396) (w 0x13fc44085e30bc2 0x1c320fbc79b0ffa 0x250418a892b0a82 0x9d42ef85e506e6))) (q (q (w 0xc846aa479b89fe 0x96442ecd410ffb 0x2e845d8879b1216 0x7fc44d85730b0e) (w 0x128433f867b05c6 0x178c2ef85d50936 0xea42d982c309fe 0x1b2c29a81f7122e)) (q (w 0x1b341fa83f111da 0xfd6387868303ee 0x624491828f1011 0x1e6c38f88fd0c36) (w 0x1b24459835106f2 0x245c13a84ff07ea 0x263a1fac68303ee 0xff411d8b7d1576))))) (q (q (q (q (w 0x2f5433c86750dc6 0x186c4a68b0b0cb2 0x9d446785d50b5e 0x14d61a881f7122e) (w 0x248c14781831011 0xb7c1bc85358a6a 0x3182365c27506a2 0x1e6e30d894d0cea)) (q (w 0x202414789230b5e 0xde24c2c1f7122e 0x23b44c282750306 0x261636588b30d92) (w 0x16bc4e4c3a91569 0x34a60fb89170c36 0xad401182370329 0x23c097889b0f4a))) (q (q (w 0x45c0b8816d05c6 0x2c2c69480f701fe 0x20ac14789230b5e 0x5d40c181791012) (w 0x245c13a88cf0baa 0xdec1a4835303ee 0x213447e47a584ea 0xc94415892b09e6)) (q (w 0xb8c44d4d558646 0x26143d28d551ac7 0x1b2c45986c911da 0x7fc16043f587ea) (w 0xdb4080811f01b2 0x160454446cb862a 0x195c33c8677059e 0x1d0449585e915d2)))) (q (q (q (w 0x149414787371246 0x61c0c188fd1012 0x245c13a85e10202 0x2bd448b47a583ee) (w 0x16ac1a487a4930b 0x1b2c1bd81f7122e 0x1b0c45982751b1a 0x24bc36088ed0d26)) (q (w 0x9023d2c68307ea 0x20ac2c084f3051e 0x5e416888fd1012 0x365408081870306) (w 0x36342d587a506f2 0x23b40fb891704ea 0x24bc36188b30d82 0x3612120c68307ea))) (q (q (w 0x1b9a3d2c323064a 0x1a041d784cb1a9e 0x1d84238849f093a 0x155446782cf03a2) (w 0x1b9e2ea82150f2a 0x1b9c08282c90e25 0xac41a581a9035a 0x233c2ea8373055e)) (q (w 0x245c1498abb04ea 0xaba373c7a503ee 0x242c2b981a70f4a 0x90444d82930dce) (w 0x1b0436188ed1166 0x177c34183f5125e 0x1ac42b942418bc6 0x178c2ef81ff07eb)))))) (q (q (q (q (w 0x1c4e1a7898e8dcf 0x19961a88665125d 0x17842f2851d0e75 0x12ec04783c09aab) (w 0x5c40c1869f1012 0x22cc089851f05c2 0x23f46aa892f05be 0xdec1a48175030e)) (q (w 0x9d41f887a506e6 0x35026c2c1f70482 0x2c2c07f8b070bda 0xa3c4918d290c36) (w 0x1e941bd81831012 0x17541a6835106a6 0x7dc48b85ab04ea 0x363e292873a9a53))) (q (q (w 0x17941a48d29125e 0x13cc4954d298bc2 0xdcc19183251056 0xde2694c2751a52) (w 0x1e944094d91830e 0x36144768d2911fa 0x90413a86e71216 0x149440988fc8dcf)) (q (w 0x17842f2873b04ea 0x26e613a89b90482 0xb7c694c2e31165 0x226c13a89b9125e) (w 0x1acc6c649b98dce 0x1ad444d4d859216 0x364e1d48d949b1b 0x1b2e0fb89170d96)))) (q (q (q (w 0xdb43ca8c5d023d 0x8d408082cd0696 0x14f447e4c5d8baa 0x24bc39d84ff0a4a) (w 0x17941a4835106da 0xa446af4d978bc2 0x363417188b30d96 0x1b9c44d88ed1372)) (q (w 0x1e445be8b8c9abf 0xd446cb823b0c96 0x31746af85630696 0x1b2c1488abb18c2) (w 0x26e46c682e31166 0x155412085d511da 0x1b9c44d8d850b56 0x1992365c1f7122e))) (q (q (w 0x19962f085e50692 0x26e611a823b0ac5 0x17a41ca81af0ac5 0x61c0c1845516ea) (w 0x1e543c18333173e 0x26e42ea87910f7e 0x195c32d861f0c3a 0x24ac491831b0bd2)) (q (w 0x61c47e8c050e8e 0x17842988c2702f2 0x245c2d5855504ea 0x19941bc892f03ee) (w 0x19941bc853504ea 0x9d4332837304ea 0x226c6c282411a52 0xfbc6cb0dce)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,7674638256168252850309),(28,42706561145902555011210416294084747350),(30,7674566192526900969608),(31,68723436609568),(68,1121523314164293729),(73,53330475188253),(82,77380661380308926557970608),(100,9445881507353825247377),(103,1098997070428741780),(105,14563614787),(106,436896996301971476),(131,25994340335139282386731012),(141,3837359668177857462295),(166,9076798002144061571207),(171,1121515068565520532),(176,77078319244940828349309135),(177,74356907868128918665224327),(190,32988570296337),(191,6509797393),(201,9445872513900143747260),(202,2150098844208105591415719610859524),(203,8781695141208258961583),(204,9076798001593970114583),(205,1121526065091354841),(206,609136625549358436973200851078),(215,1315079681447600132),(216,1315106069726666756),(226,810742502202318980),(227,5172633490890096238072543470485671),(228,1026919682631049348),(233,1324087980348203014),(234,1324114368627269638),(243,75264192600716641195188359),(245,819750800968704134),(246,1035923583082487942),(247,1035927981531652230),(251,8671014647075161030777),(266,1806001728584532012),(294,138554573168781),(301,30239925592079),(303,136905774579798),(308,9408970012502665863330),(309,837769598330101906),(340,1144052860663316666),(342,1148518522240155798),(348,1076422440597127248),(354,609136020754362200886062203014),(367,69823015346224),(375,1130525566757953671),(386,4161241117),(389,981889732597473426),(391,1148557009711145135),(392,8389115933),(409,307041168527758110209454997532),(412,9335106447525364908189),(415,423386197419933718),(418,68723168157725),(430,6979977283),(433,9408893424920318804130),(446,80273342496835),(447,9408965480865357799581),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,1459221259950268420),(464,125358017388676),(473,98531291680774055686422596),(478,126458200178887),(479,616568497283720817802066059390),(480,126457663250566),(481,126458200121478),(486,631422266450067196952605597841),(493,69823657410009289765077124),(496,1157564758855778429),(497,15053020595190753755202),(499,923326993851793540),(502,932334193106534532),(505,986377388634980484),(506,1062977070778040484),(507,119860593524899),(521,1148557009912430780),(528,38387453479846891496267846),(530,1842030525603495980),(531,69826572378191),(545,123314603042287727034376258),(553,7584096273),(564,131956429430928),(565,1071984270166769830),(569,1751949738842415122),(593,1108005919353659542),(599,14966907031),(601,999917878962077846),(604,32988906012701),(618,77380144857966262831538351),(620,9076798003793396162710),(621,9003056070092773687460),(649,74357129229057803783684231),(674,1153061706366836926),(683,222108194734179),(685,122604070322231),(691,1040449722765156487),(694,73753072152123709762871444),(698,1062977070777794724),(701,247607957346947703477347958790),(709,122609573044256),(714,1153061705090981983),(715,70730462401132714161053846),(719,125358822563987),(721,631425893486019173394882666658),(765,13429734148748914294828),(766,13429788193594314162220),(767,307042076661112988414421516332),(777,72544293883936524698296489),(778,1135039063399170220),(779,1135037413527748780),(788,13503521126143398363185),(789,13503584177088541343790),(790,13503584176538181550126),(801,1080995317645164718),(802,1144046262788145326),(803,1144045712428351662),(807,4169464113549619372064),(817,3837386691975785865248),(818,1108014715378327607),(819,468430991464718404),(890,140754200363223),(897,999887088206897294),(904,2760999),(905,2150158270771006118244577152786476),(913,9002857884217955877021),(914,77682892848727232232439986),(923,1153061708313116862),(924,138004615635100),(941,1751936540138848260),(942,6510329885),(943,1769950938648330244),(944,1787965337157812228),(945,9187541525778134745284),(946,1751958533056086060),(947,1823994134176776196),(948,1842008532686258180),(949,7748447747163028619411),(951,3350797),(953,3350799),(954,3252501),(955,19949194611137382822494212),(956,3318037),(957,604171565363247488111751913494),(958,3219739),(959,3350811),(961,3252517),(963,3350821),(965,3252519),(967,3350823),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,4685981958661636546622),(976,8191322747111268819079),(978,15771082805),(980,3252549),(981,3318085),(984,14794766178158820032578),(985,14942340130748496445506),(986,14610298737421724516418),(987,1801492083522560018),(988,1837518131762454546),(989,224307217989731),(990,12433582936723997425730),(992,3318097),(993,9408911461862038323398),(994,3318111),(995,490949539357368390),(998,80273342496875),(999,92368775725188),(1001,1026900988382969956),(1002,1134987379439861884),(1004,1143994578694602878),(1010,1080944183911415920),(1012,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1015,1008886589873487968),(1017,262470492332655769768214151186),(1018,6510207008),(1022,55528894382125),(1023,657604719426961424),(1033,6510051376),(1039,810728206269186100),(1050,4990047236500344315675665480597638),(1052,1148554810352263394),(1054,122603130593312),(1056,75566866777478066511241399),(1057,54429382639636),(1059,756691059061342340),(1060,7674633757517434462344),(1062,8523620439),(1064,136904097587350),(1066,1148557009375518910),(1068,544992186539229222),(1070,2150185499406429583244293052882950),(1071,544996034964398118),(1073,544992186538844167),(1075,9408961006405741690977),(1077,9187550532977523703905),(1082,1117012568181407864),(1095,8560329705973257527462),(1106,34088417493021),(1107,8560329705973257527465),(1119,77380144857964065217847501),(1121,9408893443614701092999),(1123,32989040254996),(1125,9408924972660920205478),(1128,68727060865041),(1129,17282012711237326575327518455906025508),(1131,1035926876180766772),(1133,1116972980930379896),(1135,14647138180723541983236),(1137,8855473082259450224692),(1182,56631157776466),(1183,1139547053220143157),(1184,69827377741886),(1185,69825297276990),(1186,9408812373322977894598),(1187,3837386676579804168214),(1188,1071984270166614182),(1189,47832447057940),(1190,572024230469492798),(1191,1153061708313116883),(1192,2147663889),(1193,67624126308374),(1194,139653077254172),(1195,51682885484599),(1196,34088551882774),(1197,1135039063399170237),(1198,391851654179504150),(1199,3691421725),(1200,5570469917),(1201,8744567407048492089396),(1202,495453140528439366),(1203,12950091770787864870978),(1204,9335174030110970544343),(1205,1153058410315186401),(1206,633902378027499746207540281506),(1207,6979870728),(1208,72845455256526777146785932),(1209,4464621033075656753200),(1210,54432134520902),(1211,9335137996365948010692),(1212,69827377872990),(1213,572017632124526614),(1214,59848580340445931772117127),(1215,69827377872958),(1216,9445881522748867313852),(1217,6863004042621361627236),(1218,1058472362108403734),(1219,69827377741879),(1220,2576128490155799620174094440783916),(1221,30240126828564),(1222,136905640345652),(1223,262470492037476332793191841836),(1224,9408924976506190790818),(1225,1108009218291196054),(1226,572019281996005438),(1227,486445941139071012),(1228,945853788819996819),(1229,100615851262099),(1230,8781695141206178586793),(1231,1135011021691650204),(1232,69825498669118),(1233,1044961022799282309),(1234,572010484828921878),(1235,68727060865084),(1236,136901480054836),(1237,8523849788),(1238,69822679744544),(1239,69822679760934),(1240,8523849781),(1241,9371954918370892693659),(1242,628941247698974383220416757902),(1243,47832447205414),(1244,468429893160902701),(1245,74357940935341590908985522),(1246,562979093835186205),(1247,62128917299232),(1248,572019281593294880),(1249,8389607477),(1250,2271904730338006202848682145497134),(1251,1058472919314129065),(1252,495453140528324630),(1253,71032952232050039343292471),(1254,34088551882790),(1255,9445881522749001547998),(1256,604186074354943536044875022504),(1257,5111771407403575510474127448834244),(1258,9335106447525834768546),(1259,10133700616),(1260,623994323983129723818510745733),(1261,32989040255012),(1262,37783101313563761207377956),(1263,572010484829143110),(1264,69822679785510),(1265,3837386668333064380454),(1266,9408924972110828724393),(1267,76774980719648480066453646),(1268,88859885128367218314625030),(1269,1040457421293019305),(1270,8523849836),(1271,76473634987712128990462130),(1272,794718),(1273,117661570228358),(1274,122609909424262),(1275,9445854497302007029976),(1276,8855464076159572877366),(1277,138555176706172),(1278,68723168157716),(1279,7584096288),(1280,925793),(1281,633898146676441616215547707565),(1282,47832917008422),(1283,9445818464106941382829),(1284,1144038008866381845),(1285,9445818464106941358256),(1286,1144046262788087982),(1287,6510067772),(1288,68725986803765),(1289,68723637919776),(1290,14026547232),(1291,9445881521099734106337),(1292,5192920853161189796119410466488524),(1293,563017031214342189),(1294,100067437764742),(1295,73753035317191154129739940),(1296,1148555905367113890),(1297,68723033899040),(1298,51682885550135),(1299,572010484829044791),(1300,1144014369299284021),(1301,47833453879334),(1302,68727664943149),(1303,7584096350),(1304,69826572460119),(1305,7932955736241568268438),(1306,11878760480),(1307,38388007008284184792236081),(1308,30240126844950),(1309,47832447229990),(1310,1080949678986215452),(1311,75868175800576053846638739),(1312,68727664943205),(1313,8191210155471317213334),(1314,75869098007175351069999229),(1315,74357940935341591244529842),(1316,13503584177088541343783),(1317,10133700628),(1318,68727664648261),(1319,8634116660276118233255),(1320,16107503713),(1321,131952670416977),(1322,6509821969),(1323,9224480056518695641235),(1324,67623992074260),(1325,77078097897519442973646995),(1326,1080962873125404704),(1327,9076897086833086128283),(1328,72845344589573134576918664),(1329,554002134774620228),(1330,8633927506343123763357),(1331,8389287996),(1332,1157562001888608368),(1333,9335097462319832473764),(1334,136901345738806),(1335,139654687866932),(1336,138555176222772),(1337,1144051205892194356),(1338,9003056068993060806820),(1339,1148555359906676919),(1340,7674638254518985392264),(1341,794704),(1342,98410317651988),(1343,8560081976655523119113),(1344,68727664943181),(1345,11275468809),(1346,56631627538470),(1347,69825297104947),(1348,47834259308599),(1349,609126650398519927660924878935),(1350,69827377897573),(1351,1148553160883396798),(1352,29139205685253),(1353,14966071328),(1354,47832447033364),(1355,9445881522749001547966),(1356,105007051751446),(1357,314473646348532946167048814636),(1358,311992929939422362203222278210),(1359,2147647493),(1360,1144006671912935511),(1361,12818284576),(1362,62126433763345),(1363,62870636653085369849487502),(1364,68723503702045),(1365,68723503702036),(1366,1080963972637048864),(1367,131953609941046),(1368,8389042205),(1369,1148553160883421371),(1370,4058752127208035762198),(1371,16845348924),(1372,1144031964371361887),(1373,56628540227631),(1374,463901001544548359),(1375,68727664902197),(1376,1098997070764212372),(1377,8389001245),(1378,136904231526496),(1379,508963937195270152),(1380,9408839390520346411162),(1381,7674638264415596716168),(1382,572024230469492830),(1383,1121523316177813670),(1384,631419243840446821342454792354),(1385,74357239914028594649227462),(1386,972895730301067411),(1387,9445881521099733999806),(1388,314470321470415540720478142508),(1389,572019281995628561),(1390,3837386685926659637270),(1391,9224493560170953719986),(1392,1076417492458979366),(1393,554003234286264390),(1394,9445746394417134698656),(1395,77380144799408473029337248),(1396,563017031214735420),(1397,69822679760918),(1398,8781474434586324025489),(1399,56631157776406),(1400,896273507364388902),(1401,1080981565830127687),(1402,56630687973398),(1403,9076843046387410083975),(1404,9445881518900173889726),(1405,62129386848273),(1406,9408911461862038323366),(1407,9408852906269715513494),(1408,8892371100950437871782),(1409,8191210148874247389329),(1410,62126567981073),(1411,495453140528439334),(1412,9408852906269715611798),(1413,4685981960860727042096),(1414,1144039658134380649),(1415,972895730301067399),(1416,1026920778719633462),(1417,8781650092566125265041),(1418,62870636653088117823225992),(1419,9076870068535266418886),(1420,1135007172124975158),(1421,633902378211998707192077582498),(1422,1135033560404377661),(1423,633902378211967181993612247202),(1424,1080990362527146085),(1425,98966516506685),(1426,1026919679208005684),(1427,1135032458745421929),(1428,17614360195764928077450771906454241284),(1429,1058473471284535465),(1430,572019281996062790),(1431,9408924972111030050985),(1432,34088551628819),(1433,6493974569610130817105),(1434,563009334029361188),(1435,508963939007627272),(1436,9445881522749001416894),(1437,1787965339640979460),(1438,4685972948162437439538),(1439,1270064574820999191),(1440,9261373529272213880982),(1441,9445881521099733065823),(1442,4685972947612547407904),(1443,9445881522745243000943),(1444,968371786755506323),(1445,118209647976595),(1446,1024107),(1447,4161200147),(1448,69825498669088),(1449,572025879535558743),(1450,9445881522747390746814),(1451,77078171589914098054824056),(1452,391851654649405462),(1453,468427692862636064),(1454,9408947481861890392262),(1455,77380661420849021799112919),(1456,1823994134915096582),(1457,572019282063188035),(1458,544994935452770340),(1459,77380144857964063606808745),(1460,69822679752751),(1461,1144034165945630846),(1462,53199119357155448965939336),(1463,53199119357155448965890183),(1464,62129588469840),(1465,4685981960860727042128),(1466,4612231016111485501508),(1467,8191327264457945694343),(1468,16912310332),(1469,572025879736918076),(1470,468430992672694351),(1471,441397847553171511),(1472,8389099579),(1473,9408965508355497582782),(1474,1117010915222388856),(1475,69827176046639),(1476,74962403673991226116571284),(1477,307042983687519092713074475052),(1478,14462814868921438027822),(1479,13429788193594314162225),(1480,9408979023553701462238),(1481,1153061709319749815),(1482,9408979020803647135934),(1483,9298127387684947132540),(1484,30239858483222),(1485,8388976672),(1486,1024059),(1488,468430992672219143),(1489,468430992873758767),(1490,8634058124478226407589),(1491,468430992672809039),(1492,77380661380308928101482672),(1493,486445941273698372),(1494,9076798003793396162695),(1495,8523702366),(1496,8523595835),(1497,468430992873545735),(1498,12684083232),(1499,572024229395554336),(1500,563007134804353069),(1501,69827377455136),(1502,4612172464368527114300),(1503,19949194611138482535448580),(1504,108312969494662),(1505,57181114761233),(1506,77077913394052657503928489),(1507,1026940575633997924),(1508,631425591586668718407550746814),(1509,9297974246605583335548),(1510,9076766462650871070886),(1511,972895727079120967),(1512,4665486585927598045061330173493350),(1513,572024229395554366),(1514,69826370846779),(1515,623995532539951399430811517076),(1516,454892702778163205),(1517,9408947493957323702462),(1518,8892262985418631422092),(1519,1085494518219399313),(1520,8412683654554367066212),(1521,2271899778577775274351287710793772),(1522,15053047628335000698926),(1523,69822209974304),(1524,74357830281905344559374511),(1525,1148557009375109293),(1526,981902380337037398),(1527,14757962747159199006766),(1528,1108007568553853078),(1529,2576128491365168170659189658861612),(1530,468429891281420293),(1531,15302434948),(1532,9003038047446651535492),(1533,5192923331761462141452026243301538),(1534,76171218975285291726766216),(1535,4026900497),(1536,68727060406304),(1537,108308875231240),(1538,9408979023553500029150),(1539,8634103167071704154309),(1540,604185469744410231049165586580),(1541,5839044627),(1542,633902378211985201893505482950),(1543,633902378211998707191070949538),(1544,42540468488705584851994938665537388701),(1545,8389607453),(1546,122408425186410819356295234),(1547,119688342092277903713206338),(1548,1148554810352271575),(1549,62129319985231),(1550,6912925715),(1551,4612194982366664065072),(1552,77078245480477032680317118),(1553,53331481591825),(1554,53332622442513),(1555,1153056760309465214),(1556,9076798001593969721415),(1557,9076798001593969074199),(1558,99515802632220),(1559,896315842521899142),(1560,8389492827),(1561,33539064520742),(1562,609136625549358428175966994566),(1563,15436906723),(1564,633902378359595187678180262094),(1565,6308945987),(1566,572025879736934462),(1567,139654890217658),(1568,99516138307731),(1569,131956831363177),(1570,8892267488468502978700),(1571,9445881521099734130863),(1572,6493974569610130817159),(1573,9408961008055680303320),(1574,1144046262788169902),(1575,2147663879),(1576,125356473090102),(1577,1148538315999994054),(1578,8412683654553561759844),(1579,3837386693622704234528),(1580,4612154448320548937796),(1581,563007134804754509),(1583,1315111018065862660),(1584,495453140528414807),(1585,9408961004756541432034),(1586,131407076188294),(1587,131407277514886),(1588,40546200512425496035685994571203100823),(1589,6510329873),(1590,633902378470239620021729198242),(1591,68727060865077),(1592,1080989266169765993),(1593,4169450606599229276177),(1594,74357424381469331744276614),(1595,139104327958556),(1596,126455112474729),(1597,62870636653085369849487496),(1598,73753367372096930460377261),(1599,131952670613609),(1600,495453140528439383),(1601,9003074085041173471396),(1602,1121526065091354820),(1603,100616589467780),(1604,8523849757),(1605,47832446959624),(1606,99517077823622),(1607,9187519006128649724039),(1608,1121527164602982497),(1609,1148557009912316094),(1610,62129386864657),(1611,53332421566496),(1612,77078245471472032650027186),(1613,1324087980348203017),(1614,5839020087),(1615,1135032458544029763),(1616,75566940623003906559590578),(1617,51682885648403),(1618,1946337300),(1619,3557007382),(1620,549711270947254737214635131022),(1621,69826572509251),(1622,122604070223934),(1623,53328260284436),(1624,6510215197),(1625,69822679785494),(1626,9187528000683587739782),(1627,6509740052),(1628,8560068465856640852101),(1629,544996034964373574),(1630,7584096285),(1631,69824827285557),(1632,62129789796369),(1633,9445881516150320775343),(1634,77380661294717441678770326),(1635,73752924623204367514050724),(1636,68723033915437),(1637,131957436235919),(1638,391858251249369095),(1639,311992929976338370547801489474),(1640,16979091484),(1641,2147647505),(1642,9445881521099398504670),(1643,77379554490087314904318097),(1644,508963939276185677),(1645,68723637747741),(1646,5839020054),(1647,9445881514501254799550),(1648,9445881516150522241214),(1649,563012082808430628),(1650,631424986976139899957829845014),(1651,8523368657784919343254),(1652,1067452079008948356),(1653,1153061708514320574),(1654,47832447107091),(1655,131956697145449),(1656,71637304344289428509073540),(1657,9076770979996205965462),(1658,12215287929),(1659,77078245480481981489201327),(1660,9445854496202495418584),(1661,140202833797270),(1662,69823015346208),(1663,9335097462319832539309),(1664,468418343120994309),(1665,76473561187228334476247204),(1666,136904097587335),(1667,572025879736934494),(1668,9445854496203099398360),(1669,9445854496202428293336),(1670,999917878962151559),(1671,981897982155816976),(1672,1148557009912447198),(1673,508963937866604583),(1674,72846340682231216505757705),(1675,572024230469492791),(1676,9076838537839242788999),(1677,9187577559523157352663),(1678,572025879736934455),(1679,633902378359608698477062373582),(1680,8389607469),(1681,572025878663061559),(1682,999917878961578119),(1683,1040455223477985427),(1684,129204764352566),(1685,69826371084375),(1686,572017629976780822),(1687,2576128491667288936085707345477676),(1688,8634089656273022886021),(1689,1148557008301703351),(1690,30830043577577798159613956),(1691,262463237744553761983627837444),(1692,19949268479188366558019588),(1693,17282053276049279438216880597648973828),(1694,1747451633954234372),(1695,9076870067985376010409),(1696,32038674285319895036256262),(1697,75264413921088933163139126),(1698,572017631654699070),(1699,508967238012510256),(1700,136905774579814),(1701,1008926177124515936),(1702,999917878961954963),(1703,309517050082158476346085720108),(1704,549710667369995814319500083332),(1705,4686022496006420889679),(1706,9408947492307921985726),(1707,74357498236005668642668679),(1708,8560329705974398263431),(1709,119687567288493311217205314),(1710,5172633493308538258687149508755618),(1712,47832917008437),(1713,129204898570292),(1714,1071983720276615337),(1715,117661570228361),(1716,74357830308926942525276326),(1717,9076870068535266394247),(1718,1153060609539793084),(1719,2576168108166508387948204992708652),(1720,9187514498681939878094),(1721,20771479616327491572077834781940203566),(1722,77380476948900286828101758),(1723,1058431678365999154),(1724,1099007516124569778),(1725,129207046168757),(1726,9445881521099197178046),(1727,1071984270166507591),(1728,51682885427238),(1729,16980467740),(1730,1058473467928977508),(1731,15772491953),(1732,1058472920923758647),(1733,69825498636343),(1735,9408965512754617917630),(1736,6510067760),(1737,56630687809591),(1738,47833453936695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19941a886c1125d 0x17943608b5e8483 0x13e41a145358bc2 0x874209866585d2) (w 0xdca209c5df044e 0xba444d46cb864a 0xdec209892b064a 0x7dc4938275030e)) (q (w 0x1b9e3a28a168827 0x17842f2841311fa 0x104e0fb89270d6e 0x1adc2f085e50dcd) (w 0x226c3d283728dcf 0xba4459835104ea 0x249c209892f05ce 0xca44c741f783ee))) (q (q (w 0xd2407b82e08827 0xec40828adc8f7f 0x7de0fb8880942f 0x2b760d787830f29) (w 0x7da5afc291055d 0x18c0b141f79b0e 0x2e7e21287e682c7 0x18c1e04c5d8c56)) (q (w 0x22040fa81f69abf 0x361e1d488ec83ef 0x263a6c6c1a7055d 0xb9c4404d978c3e) (w 0xd241a88d749b33 0x23b26bac5e10bca 0x22cc6ba8d610dea 0x22046cc82e91136)))) (q (q (q (w 0x366636e86fc9aeb 0x24bc3a489c11245 0x1d2c47e81870e7a 0xba444049c19aea) (w 0xa4427c8d769b37 0x23b423a86a10f4a 0x1b3c2f185e51382 0x35d46cd889b0d46)) (q (w 0x27a43b3878c9383 0xd24549873a9aef 0x61c2f085e51ac2 0x9041ba4d9d9166) (w 0xb9c4598d9d11da 0x366c44d83251102 0x61c36789c11256 0x1b3e6ba874511fa))) (q (q (w 0x24ac6cd89b11135 0x1b3e36789c1125e 0x1b3c49185cf1101 0x35d617a898e9383) (w 0x17ae2f685eb131d 0x23b22f6c6e711f9 0xba444d8d9d0a62 0x1b444978c2705ce)) (q (w 0x17b444086cf0daa 0x87433245ed925e 0x1b3c36a8d6d044e 0x3474459421d9102) (w 0x1b3c2e382e7122e 0x87449589c10bda 0x17b602e83c0843b 0x1dda10ec21d1101))))) (q (q (q (q (w 0x361c1ea46658062 0x202423380710a6a 0x14d621e83f107d6 0x12ca367c10115dd) (w 0x404476851f097a 0xd246b046d181ee 0x270606e8b288dcf 0x12cc4764c2781c6)) (q (w 0x361e07c811e9adb 0xa5c09080c30d01 0xf5c1ca876101ba 0x159462f85609b37) (w 0x35e63588d7898bf 0x1c626cec295055d 0x23b26cfc5090c4a 0xe637b821d0072))) (q (q (w 0x29ea6d0c031177d 0x177c2f0866d087a 0x353a6d1c92303ee 0x242c2aa8bb90cc6) (w 0x248c46785d50b96 0xdec1ba82550b66 0x61c10e8927064a 0x325c3cb4d4f9102)) (q (w 0x320412e862b0fc2 0x198c35a8039150a 0x172c485855518b6 0x61c49188cf0baa) (w 0x1bdc29b87530e1e 0x226c10e89270b66 0xe66d18d4f1102 0x7dc2ef8a151789)))) (q (q (q (w 0xe448b8881030e 0x1bdc49185370ea6 0xea46b64039843a 0x249c2d983d50746) (w 0x2844f34d4f843a 0x22cc08088ed1ab2 0x3dc6a789171656 0x202403881830246)) (q (w 0x150c2a7854d08c6 0x88c2f0866d087a 0x7dc2f185df07e2 0x218c6cd40a18e8e) (w 0x1e7c14080710246 0xdec5c387950f22 0x155446785d51776 0x249c19286fd0bee))) (q (q (w 0x1d9a2a1c6dd043a 0x35ec459454d90c6 0x48c1ea83a30da2 0x189c5dc8d368a9f) (w 0xd444bf8379169e 0x1b465dd88cf0baa 0x153c037806b1a52 0x1e244f4454f9136)) (q (w 0x1bc035875f0da2 0x23b41d48c1d07aa 0x153e2aa88cf0a9e 0x279e0bc84ed1055) (w 0x8c3684d298a9e 0x35ec24888b30742 0xfac35a84bd08ea 0x364485812310c6)))))) (q (q (q (q (q (w 0x226c10e8927024a 0x115438889e89a9f 0x1c403583c90da2 0x15545be8c5b00de) (w 0x189c1ca8d3a8da3 0x2a14640810107a6 0x4946a788ed0752 0x23f446786d10246)) (q (w 0x126a368c90b0aaa 0x1c461d4846f0a16 0x26c469489e70da1 0x17142e589171216) (w 0x1d1c49780a10b4e 0x41a050c92311fa 0x1ef422a46d1852e 0xe405088808f7b))) (q (q (w 0xa9408489988073 0x118c40440a188f2 0x20260c3818311fa 0x14d449785430a9d) (w 0x169c404843d08c6 0x172c48585c5122e 0x7dc335866f1102 0x14d649185df0bc2)) (q (w 0x14d42a1c53f11f9 0xe4337843d1012 0x248c0fb85df0bc2 0x14d6222853e8073) (w 0x1d841ca802f0ac9 0x48c09288630176 0x155410e8927119e 0x27a43648c288a9f)))) (q (q (q (w 0x233c07b8b3b1166 0x36c6c149998f16 0x1d8423a8999023e 0x305c2a7806f00d6) (w 0x13fc2aa88cf0baa 0x14d429d850711da 0x22ca2a7c1871256 0x23b41a882911af2)) (q (w 0x1e942838375055e 0x10f444d81a70a7a 0x1aac3368d850ae6 0x177c2f0890b0b96) (w 0x1e7a3d2c1f70bc6 0xa04037806b0ebe 0x2da411783d51333 0xde41ba8b4f0746))) (q (q (w 0x119c1a889cb0146 0x2cac33688b3087a 0x1e942a789170b8a 0x177c1f883eb0bc2) (w 0x1cfc49781f7119e 0x24ac3a688fd030e 0x16e43d240a39246 0x24bc47e81870146)) (q (w 0x249c491873f0e9a 0x150a051c92b043a 0x19bc21e880909d6 0xe449588810146) (w 0x7dc2ef85e11246 0x28e1a68bd48073 0x363a0fbc25d0849 0x1b046aa43eb86ca))))) (q (q (q (q (w 0x3ec07f876887e3 0x226c35a86a08a87 0x1b8418e86fc8a9f 0x245c1d189c68bbf) (w 0x1b8c2378acd0936 0x245a3d2c8810072 0x20262d385af1656 0x248e49584eb11f9)) (q (w 0xe410e8809124d 0x35042c248099102 0x2b344bd867501fe 0x33644c7492b8c36) (w 0xe8c485849b084e 0x245c36389c71a7e 0x17841a687a51256 0x220401c88cf0baa))) (q (q (w 0x264a3d2c8090586 0x202636481130a3e 0xd4c4598a2d0f49 0x1e9601c89870dba) (w 0x17842f286c31b1d 0x248c3d2892f0692 0x17bc4c7492b91fa 0x16bc2c083af0cae)) (q (w 0x11bc6c48a2d122e 0x128424e85250cee 0x4041a5833f069e 0x233c2ea892b1166) (w 0x874493803911fa 0x1e9649187a5125e 0x15423880270ec1 0x1274091811f0f2a)))) (q (q (q (w 0x4041a5833f0942 0x9e41b7892b1166 0x233c2ea87a504fa 0x17941f547a58072) (w 0x22cc1f5c6c30bc2 0x1e944a08957125e 0x358a3d2c92311fa 0x34fc4858ae9064a)) (q (w 0x22042f08acd122e 0x355449786dd0072 0x23b447e86c90692 0x24ba2f0c9230f4a) (w 0x248c47e894107d6 0x90447645e18bc2 0x24ae2f088b30f4a 0xb3414882930a9d))) (q (q (w 0x179423a899301ee 0x1b0428e854f8bc6 0xdca2f2c8b30bc7 0x272e19489c784fa) (w 0x24ba4f3c6c10a9d 0x248c47e89410bc6 0x178445987a511da 0x178601c8a2f1256)) (q (w 0x178e32c82330ca9 0xf423d2c0ff189d 0xb8c440492b8722 0x13c026895c945f) (w 0x280401c4b2b8202 0x1126224853e9853 0x333a491cc291245 0x1e22627c8cf0baa))))))) (q (q (q (q (q (q (w 0x75414c8d298f22 0xb44166862300aa 0x28b46ca8c3d12fe 0x248c2ea86dd06a2) (w 0xdbc32c45d58072 0x106420e84231b2a 0x17bc1b687009a77 0xdb44c1877a9a9f)) (q (w 0x30c437f85e9062a 0x220411382230dbe 0x1bea111c0391246 0x313c2f78d4f12a6) (w 0x34ec41580f10446 0x1ad42f081790baa 0x248c51788b30202 0x17044c242238072))) (q (q (w 0x30c42f4890b1b0a 0x248c2f088810992 0x108c55a42278072 0x36246278917083a) (w 0xcac3bb477b89fe 0x1d7a415c375169e 0xf6428887c9183a 0x20ac6c4877b122e)) (q (w 0x48c0138b2b044e 0x22cc08085d5023e 0x178427f88cf145e 0x23b444d82231246) (w 0xfac4d5892e8447 0x88c491832511fa 0x175636f86fe844f 0x88c155822705d9)))) (q (q (q (w 0x1b142a74223843a 0x89e12085e109fe 0x245c61e89e7125d 0x28bc4598241044e) (w 0xe449185e109fe 0x264a113c22311fa 0x34a40ea42418226 0x178637f89228a9f)) (q (w 0x1782120c6c90481 0x226c49186dd064a 0xfac2f24227844e 0x89c49783f10692) (w 0x88e61488fd0446 0x89e1a9834d0f31 0x249c01c85bb0445 0x2b8c4a64039843a))) (q (q (w 0x88e372894c843b 0x16221f5c6c51325 0x72c16843f18396 0x179633a85848bc3) (w 0x285a3bdc1050ec1 0x9842c2482b83a2 0x106432c488184b2 0x60c582489b8846)) (q (w 0x233e6188cce9167 0x2ce2476c5251a65 0xec424f48fd8e82 0x2222485c5430ed2) (w 0x17dc37e49178e8e 0x249e37086fc9247 0x1c6a497c6551241 0x1604168498386a2))))) (q (q (q (q (w 0xf8c1d58768930b 0x285e0e187ce93cf 0xad2517c3230569 0x492571c3210352) (w 0xca44914c29830e 0x249e18d89269247 0x1a02627c1e90b41 0x1952699c5dd0bb6)) (q (w 0x19269dc417083e 0xbd438e4065811e 0x15643e14d4f8dca 0x155a6aac5bd0c5e) (w 0x1b0c17045578f66 0x35b627988249ac7 0x15e26bcc31d1b39 0x1a026bdc6ab0e16))) (q (q (w 0x1cfc5c94d8385fe 0x23ec27988289b0b 0x31608180c49b13 0x1afc2ac862f1ad1) (w 0x15c26c7c9211ad3 0x40c5984d9b8b7a 0x225c6b4889c9663 0x24526cec8951146)) (q (w 0x363e484892d1b1e 0x1aac6cdc5591b35 0x225444b8963113a 0x8a601c82289b47) (w 0xce24ecc03913b1 0xe453243398072 0x274e01c89d294cb 0x28622cbc0390b2d)))) (q (q (q (w 0xe44b64a198072 0xd8e01c836292db 0x2c7a4eac03913a9 0xe400a4b1f8072) (w 0x6e01c801a802b 0x230a00fc039003d 0xe42d148c38072 0x2fee01c8bfa8b47)) (q (w 0x3042604c0391811 0xe46034c118072 0x31a601c8c68980f 0xf32636c03918d9) (w 0xe469843cd8072 0x2e9601c8ba49a63 0x293a6aec0391ab9 0x2d3449440398072))) (q (q (w 0x21846b48856949f 0x36960d0885310da 0x1e626d3c015103d 0x26246674da9869e) (w 0x5400f87ea9b57 0x36be00f87d49b5b 0x5400f801b0fd9 0x36ce34a87309b63)) (q (w 0x127a6dac5c51195 0xa4c6664db78746 0x369e00d8da6999b 0x18142b94db9803e) (w 0x36f62e58dbb836e 0x172c0db86050ae9 0xf641ee85109b7f 0x5400f87ce87b3)))))) (q (q (q (q (q (w 0x311e6238b1e9b83 0x8a2661c3671985 0x32a40b84dc386ce 0x37165d089e89953) (w 0x1c026e3c07d008d 0x19e41574dc9864a 0x37363178a189b97 0x36ba26dc5c109b5)) (q (w 0xdca6d7c0150036 0x373e157857b045a 0x374618b83210f31 0xf626e9c32b102d) (w 0x372c37f4dd58fa2 0x37660c187f09baf 0x41608283ab093d 0x5c26edc5550ac9))) (q (q (w 0x1afc1af87371996 0x33126eecb1f0452 0xd9c67b4cc586ce 0x186439b4cf78d7e) (w 0x33166628ddc9bbf 0x136a6eec31b06e9 0x48a6f0c6b30376 0xa2c114406980d2)) (q (w 0xd6c1144de3850a 0x15544f4435b86c2 0x1cc26f3c7891bcb 0x6c0104de98866) (w 0x224a6f5c015003e 0x2e8c1bb4ded85c6 0x37be152881e86ef 0x37c629585331a95)))) (q (q (q (w 0x1714317828b0cd5 0x370600d8dc09be7 0xde26d6c01b1b59 0x7526fac34f04f2) (w 0x33b45988df784b2 0x42408787ee99db 0x37ee116837a9bf3 0x188c38d4dfd846a)) (q (w 0x27ac5068d3e9bff 0x19341b94d3f8d8e 0x1bf450d82270e36 0x8a2700c6dd064a) (w 0x195a521c35b1486 0x1e2c3da4e038c46 0xac411a81b09c0b 0x161448a4e078566))) (q (q (w 0x176c2ec81cb03be 0x382e07b82ac9c13 0x3836087810911b5 0x171c0cec19d0b41) (w 0x3846506859c9c1f 0x29aa709c0ff0ecd 0x1c44064a6b836e 0x385e319859c9c2b)) (q (w 0xdfe1148a2106fd 0x19ba70cc18914a9 0x275438582850c72 0x386e29588748c73) (w 0x15ca5b7c07316dd 0x290270ec6010b96 0x29941bf4a6394c6 0x380e5c38e0286ff))))) (q (q (q (q (w 0x2dba6b7c9891add 0x7342c24b6f8512 0x17bc6b9461f8c3e 0x1384278801e9ae7) (w 0x196c20d86569c3f 0x1c40c181229c43 0x3896320873a9c47 0x389e35b87450db1)) (q (w 0x387258fcc0f163d 0x14cc70d4c0f8ab2 0x138470f8da69c37 0x8a401c8e169b4f) (w 0x38ae52c8abe9c53 0xc945bd4e2d864a 0x38c630c846a9c5f 0x22e2719c3a91659))) (q (q (w 0x18ec4f94e35997e 0x38e63b087ca9c6f 0x15da71dc2ab05d9 0x1c4a71ec6830d1e) (w 0x43c3ea47138696 0x186c4e44e3f8212 0x2a960c18aa49393 0x383a720c36105c1)) (q (w 0x74469b4e0f8d72 0x38c61d18e309c87 0xa4c722c0f70599 0xa2414182289c8f) (w 0x392e21688749c93 0x36a2639c27f18e5 0xd9c54b4da98696 0x8a2726c6bf0c7a)))) (q (q (q (w 0xb8434e82a31c2e 0xad2727c6c706b6 0x32fc4554e518052 0x395617388ba9ca7) (w 0x2b6a72bc44f07a9 0xdc432d4adb84fe 0x14ac2998dac9cb3 0x67c70e88609cb7)) (q (w 0x1ccc21b8b389cbb 0x26c1144e5f8dd2 0x243c2db89308137 0x398e02f85a09cc3) (w 0x1672681c6ab1a05 0x6ec6074e658c7a 0x38442d04c0f8d66 0x399e69f88569c23))) (q (q (w 0x39a648685af120d 0x39926f9c6091be5 0x399635f82290072 0x39ae317863116d5) (w 0x19aa736c35f0451 0x2b2a737c609047e 0x386c5c94acb850e 0x39c60bc88229c37)) (q (w 0x39ce4e8823d0ae5 0x370a718c1cb1c61 0x2fa41144dc386be 0x5c273ac6950dda) (w 0x16f46414e7786b6 0x39e627f8b929907 0x2e4a73dc7671ba1 0x14ac6e04e7d9be2)))))))) (q (q (q (q (q (q (q (w 0x3a0614b82b09cff 0xd0a741c52b1b61 0x79472043438606 0x3a1638b86589c83) (w 0x365a743c63d032d 0x18ec4a74d978c3a 0x39063638e409d13 0x2b22685c6a51a15)) (q (w 0x16dc66c4ac98a66 0x38763558e1c99b3 0x2fa272ec1a51cb9 0x14c42d14be98d8e) (w 0x2c2e2d78b0a8b47 0x35c26aec6c31ab9 0x1bdc6d14d71897e 0x31614d80c49b47))) (q (q (w 0x35ca73ec8ed1cf9 0x175c2f54d738bae 0x365e2ec8d968bd7 0x33b24f1c1cd13c5) (w 0xd545ea4007800e 0x2a6e5d78a9a99db 0x320272ec6ab1cb9 0x11c40624c818b5a)) (q (w 0x2dbe0c58b6e818b 0x3a2e1a484ff12ad 0x1ba4746c85519aa 0xd7c5fd4e8f8e7a) (w 0x1ba442983671d23 0x3a560dd8e1c9d27 0x222274bc18319a5 0x1a641704e999c4e)))) (q (q (q (w 0x36dc4534e9b8d1a 0x3a7611d86569b6f 0x290e1ad8b031485 0x1ba47268e9110a9) (w 0x103c4c04b038e7e 0x3a7e191882e9c9b 0x389629983671c49 0x15642df863b18c5)) (q (w 0x3a8e3a48d089d43 0x3a9613e82790849 0x1c32753c5b910f5 0x1824737859d0d0e) (w 0x2154317836305b2 0xb6636386e90e7e 0x21c2386c36d14b1 0x37cc1b14a5986a2))) (q (q (w 0x399242ac73f10aa 0x27926f9cde31406 0x247a42ac855034a 0x241a754c9130b56) (w 0xd2438f4eab8b66 0x11ac34e861905c2 0x12741d180f70b42 0x277e28386c713be)) (q (w 0x19ca756c5b311f1 0x3abe1bd8275142a 0x22ba758c5b3112d 0x20fc5814eb38b66) (w 0x3ade2dc88f69d6b 0x3ae642985ab10ad 0x2bf2755c5b91d55 0x6840d2886d0c5e))))) (q (q (q (q (w 0x3aee2dc885295fb 0x6c00f80150719 0x2c865908e689d7b 0x39a634e82a31cc9) (w 0x3afe43085b510a5 0x22d269fc26f1a7d 0x16ec44e4ec18b76 0x83c18b857a9d87)) (q (w 0x3b1e07b8cb29d8b 0x89a764c7491109 0x1d9c191837515c6 0x21cc43f887b102e) (w 0x49407d80ff00de 0x13e44378187023e 0x221216cc2d91112 0x3b2e43c86c712d6))) (q (q (w 0x2402766c4f91045 0xb6476587490e9a 0xb642e1888485b3 0x2a6a16cc2eb106e) (w 0x6b40ca4a9b976e 0x14f2765cae3056a 0x3b3e0c384931572 0x1cf473cce790a79)) (q (w 0x2214441844d1542 0x1d2c4b54aa1830e 0x3b4e44288791da3 0xb6455084eb10f1) (w 0x18040cd42d990e2 0x13d46e0419b9d46 0x3b3c7508aa189c6 0x3b4c0cd8883089a)))) (q (q (q (w 0x1ab444286b90b7e 0x1b3417842d985b2 0x3b4e27c88149d9f 0x13fc1b2863b0e75) (w 0x37ac426853b1066 0x3b3c16c4ed58d8e 0x3b3e14882e085b3 0x241276bc1e50451)) (q (w 0x37fa3a6c74d0e7e 0x25c0b84ed986a6 0x2d276ec5231db7 0x3b7e04b81710856) (w 0x1ab430683990af1 0xdd41a48ece9dc3 0x1b1c173893f0562 0x47c0c380f703be))) (q (q (w 0x8545f7493f830e 0x24fe49f82d897df 0x3b3e27184f510e9 0x8a2771caa305c1) (w 0xb9c4804ee584ce 0x227a49fc2d9127e 0x24fe16c893f05ce 0x18ec27184f51b59)) (q (w 0x350e45d86f71a86 0x22ec6a184f51cb5 0x24fc45b88ab109a 0x77c3638834927f) (w 0x350e0bc882e906b 0x24fa773c06f1521 0x141c29d493f89d6 0x138c27a8dea9dd3)))))) (q (q (q (q (q (w 0x20ca776c4f91dd7 0x3bbe27c8823109a 0x228a778c8550646 0xdd2779c893109a) (w 0x1efe0bc8ca50f7e 0x3bc415882911dde 0x21540ef86c71de6 0x49413a8a7e9de3)) (q (w 0x61c7664a7f86f6 0xa440d387bf14fe 0x3b5277ac2b1056a 0x138c76ac823030e) (w 0x1ba44c0840f09f2 0x1b1c77a83231dde 0x1d46fc4ef583be 0xce41418e41041a))) (q (q (w 0x60c42788231006 0x69c3df8a7f030e 0xc5415882b50522 0xce60ef86c71dea) (w 0x36e253fc27d044d 0x14cc2958df989ea 0x28c44518b931deb 0x3bc419c8893113a)) (q (w 0xc8c53e87be8673 0x1efc39f8eee8f7f 0x1cfc77986c703be 0x252431d8eec94fb) (w 0x3dc0ef82ad03be 0x77c3df8187023e 0x1b1c3df8ecd0d8e 0x138c6044ef183be)))) (q (q (q (w 0x1fe465c80f5098a 0x399431d8a6b08a6 0x1a7c15182a51292 0x77c36684930d3a) (w 0x3bce449889d1076 0x3bde2ac81bd1345 0x32e440f8b6f1de5 0xa9473284530ff2)) (q (w 0x292c156869d0546 0x20ec449889d030e 0x1b3453e87571de2 0xb6449f833903be) (w 0x11ac4a48a8a8673 0x250c38c83490c32 0x1b1c28389df0cee 0xce635683389287))) (q (q (w 0x277e1c68389114d 0xce2525cd3f1ac9 0xe446ad433989d6 0x1264037876107a2) (w 0x47c09280fb01fe 0x29f60c3844d137e 0x3b52545c1871769 0x1ba427c84e309ea)) (q (w 0x29f444a4d3f9dde 0x22644468893113a 0x29f43df8d3e94fb 0x3b2a53ec1df0d8e) (w 0x3ec7094d3f86da 0xac45ec836d023e 0xc6419387989c27 0xdd453f837a9dab))))) (q (q (q (q (w 0x17142758a7c94ff 0xce42d382d90b82 0x11bc66c87b485b3 0x159219cc49d11be) (w 0xb6467a48df8056 0x1df409542d9927e 0x1cc032412b899a 0xd8c15182e0927f)) (q (w 0x336614a82b094fb 0x34b430c8d7f1b29 0x178608085e10202 0xb3408f836d118d) (w 0x224a6bfc1010526 0x35fc0808cb709d6 0x4fc09542d985b2 0x11c40628789093a))) (q (q (w 0x1bc17a8d3503aa 0x47c463825900d6 0xa4c6b082cf1916 0x31608082c3000a) (w 0x25ea095c4711a69 0x4fe513833f1c62 0x3b426bfc0e9103d 0xd5c0954ed18d72)) (q (w 0x144ab833f093a 0xbb2095c1010586 0x37ec15a4ef18586 0x40409f4dfb8642) (w 0xb0c175413f8a0e 0x3be602a84a09de7 0x3b3277dc5bb0ca9 0xb640708efd89d6)))) (q (q (q (w 0x6c00f83869dff 0x3c061cf839907ee 0x28f627c85071479 0xbb4781c1df1285) (w 0xb640708a3d0b8a 0x3c0a51ec2f11dfe 0xe444f34eff8b8a 0x33724f3c3d707aa)) (q (w 0x206a4b7c96f0232 0xfec1e94f0589f2 0x3c26518889c9e0f 0x3bfe7848eff10dd) (w 0x3c2627588931116 0x34d251ecef1147a 0x255c24a82d1020a 0xb0c00281011b2a))) (q (q (w 0xcfc77c812a9de3 0x3c0c411412b8202 0x38476884f91036 0xcfe51e85c705b2) (w 0x384768c4f9102d 0xcfe65f833f05b2 0x28c62758a311125 0x3c2277cc9a91115)) (q (w 0x22742e1813f067e 0x28f427588931462 0x1ac69a433f867e 0x2cac69a4a318246) (w 0x13e44194a3d8246 0xb64070833f1e13 0x1cec373881a9e17 0x37ac31d853314ee))))))) (q (q (q (q (q (q (w 0x1ba407084e309ea 0x18ec7804f0d8d7e 0xb6427c8f0c9e1f 0x61c09142d99e16) (w 0x3c360708f089e17 0x18ec788c5331a21 0x13e40708eea9e27 0x3c5e30c8a769e2b)) (q (w 0x224c78cca011139 0x335278dc2d909d6 0x3bd6374873f1dea 0xb6419f88a31e36) (w 0x3c6e2718df8867f 0xe84020803b015d 0x16940fd859a9e3b 0x127278fc68d0d2a))) (q (q (w 0x3c8e2858f2188de 0x3b2a792c27f0fed 0x231c45b4f278646 0x10945f24f298646) (w 0x3cae3558c8297cb 0x404657c0e1195d 0x6944fa85a49e5b 0x201a4fac0190342)) (q (w 0x3cb46d64f2f889e 0x24ae222892a9e63 0x3b7c0b489b302e1 0xd7c67549b3812a) (w 0x3cce23783e29dbf 0xfdc79ac4770d41 0x19ba79bc1a3034a 0x3ce62158609047e)))) (q (q (q (w 0x138c27a8ceb1b81 0x3c4631a8f109e77 0xd7e1af836504d5 0x3bac79d82e71e61) (w 0xe2c350835f09f2 0x6c1c686b707ee 0x7c37486ad002a 0xd7e27a84e31e22)) (q (w 0x66a775c0e10249 0x1c472b419b8d5a 0x20dc27f8c469e63 0x2fac35b86e90d9e) (w 0x311e747887c8d9f 0x3a3e0d2883910ad 0x222453686cf188d 0x311e27a8e7c8d9f))) (q (q (w 0x1b0c6368f39139d 0x145c66a4e7d8c6a 0x3cee2998cc29e73 0x22aa79ec46f1279) (w 0x224c62380e11296 0x10ac66a4c4782f2 0x7fc5b2867111f2 0x179c16081a7040a)) (q (w 0x27545fd8981053e 0x1ba408f80d91e76 0x31b4455810102f2 0x7fe31a884f17d6) (w 0x3cfe27184f51a95 0x1d9a7a0c17712a1 0x3d0e06e80e31656 0x1f8a7a2c2e31175))))) (q (q (q (q (w 0x3d0c3cc4f478f16 0x47c091834f0696 0xa4c0808d610ffa 0x3d260708e969e87) (w 0x2bd22cac5951569 0xd246ef4f4b88da 0x377e0808d95156a 0xe2a7a6c0c701e9)) (q (w 0x16c443e4f4f87ee 0x13fc2504f519106 0x4046efcddf1ea7 0x3d5e04e843a9eab) (w 0x13e455083430a89 0xaac737870b0cd2 0x33ac79d8e6c8a8b 0x26043048aa10e17))) (q (q (w 0x20dc64086190a8a 0x1b342e8887b0d5a 0x2d1c64045458afa 0x14ac5e345d186ca) (w 0x14cc73f46098a66 0x1ba443e8cd5168f 0x3cf22a2c54509ea 0x18ac3f087970a02)) (q (w 0x205c0c086630a6a 0x2a1464084f9039a 0x1554161800510fe 0x1cdc6618e909cdb) (w 0x19242d58e6c9cff 0x14cc7414e6d8e1e 0x2fec76f8db09d07 0x225c7418cc309c6)))) (q (q (q (w 0x215e27a86e910ae 0x18bc4fa8b031de9 0x27d642b86bf19aa 0x2fee37484931cda) (w 0x3a4c67584e3178d 0x2fee27a8bfb112a 0x39fa2e8c5d11115 0x2fac3748c6d1cb6)) (q (w 0x330e30c8c8098db 0x14cc79b4c6d98da 0x31b441f86c31726 0x13d437486ad0ba2) (w 0x27d42a2887917f6 0x17462a286e90926 0xd8c2718e5f178d 0x22b444a86c317d6))) (q (q (w 0x21e45fd85d110a6 0xcfa2a2c4f50a8a 0x19fc42e45d18556 0x2fee12e898e93eb) (w 0x2ae4736c75d102d 0x21e42a284f90926 0x39fe0e58e9a8a8b 0x205c0c08aa319d5)) (q (w 0xc5427c88891542 0x3a0c4c088889d07 0x39b2741c6010d5a 0x151427c8e830a0e) (w 0x39b614382288a8b 0x3b522a2c54510f1 0x3a0e1bc837504f2 0x35ea748c2610cad)))))) (q (q (q (q (q (w 0x54780801f071a 0x3a4e27a84e30036 0x24f276fc0db0ec1 0x220a566cacd0cee) (w 0x32f440b45458a8a 0x151643c854509f2 0x36a277ac181137d 0x3cee1bd837504fa)) (q (w 0x124c39f8ab90a75 0x940a04f3d8302 0x220a012c0df024a 0xaac17841419dea) (w 0x51c012807a9eb3 0x18ec43e407b85fa 0x9644388b0714ee 0xc9c76a8da904c2))) (q (q (w 0x60443f837b1b22 0x3b5403d837485fb 0xbf413c827d131e 0x1ecc1f1876f1542) (w 0x50427f85050a02 0x220c37484530892 0x60479e875718e2 0x21cc29b85450d9a)) (q (w 0x3d2a0a0c87b10fe 0x50476842fd81ee 0x18741d789648283 0x3b542ff8e908eaf) (w 0x3cf444145ff864e 0x283a3b7c5370a8a 0x9f476a898f00f6 0x1e4c3b687b304f2)))) (q (q (q (w 0x17fc6c8407b8892 0x21fc3d9807b06f6 0x114c22486f710e6 0x325c3b7853b0a0a) (w 0x1ee76881410aba 0x1ea0a0c1cb1531 0x3cf440b407b830e 0x114e27c85370a8a)) (q (w 0x31fa2a2c01b0715 0x3b5203dc07b08a6 0x1ecc229cf3b1bea 0xce61d283388bff) (w 0xdd2081c1030ef5 0x24523b6c7b31b52 0x24ba3b7c5d91902 0x2e323bdc5d70bb2))) (q (q (w 0x3204542879704ba 0x3b5479d476f8ede 0x64c18a8eae925f 0x2a6630086e90e7e) (w 0xf541e8802b072d 0x3a462e58a98971b 0x17fa757c6950b49 0xea47aa44498892)) (q (w 0x38c06e87688bff 0x14f41e484a09da3 0x36c3b085351ab6 0x27fc3154f3d804e) (w 0x14ec28283a9156a 0x2cac69a875f0fc2 0xb3c07180dd069e 0x40465b8d610246))))) (q (q (q (q (w 0xa4c161870f000a 0x2d944844f4b830e 0x2c0c74881af10ae 0x226449087850e7e) (w 0x2d842eb885b0422 0x48c013807b1e7a 0x1cfc6758eec8423 0x1ddc5a7834918ee)) (q (w 0x2cac01380050422 0x3d2c0808cb70246 0x8460c389ff0586 0x24b45958f3d1e11) (w 0x40465b8d8b0246 0xb0c0028211030e 0x19ec24a85828423 0x3cf623887769607))) (q (q (w 0x237e54881ad11bd 0x150c01488431b89 0x1e3c08f81250932 0x38c06e890a9087) (w 0x29242c348439086 0x19ec24a8f4b9606 0x1e5c1f187e11086 0x84424ac53f088a)) (q (w 0x14ec28085050a0e 0x22c46c289209087 0x146c288d49eb7 0x13fc1088f5b1086) (w 0x238424a48438a76 0x141c1088843125a 0x27fc29d85010a0a 0x2e4c39f8a5c892b)))) (q (q (q (w 0x84424a888b1146 0x125629d850709fe 0x2e4c39f89ff1231 0x141c24a88af123e) (w 0x84419f853b09fe 0x3a4463688ac892b 0x1ec24a873f09ea 0x8445578211107e)) (q (w 0x3d1403d849505c6 0x84403d853b0a0e 0x3ad45574843892a 0x210c45784951176) (w 0xb8c108853b0a0e 0x8460c3807b092a 0x16ec49a44958b66 0x2e4e62182109087))) (q (q (w 0xb3a636ccef0421 0x38c06e834f147a 0x40414980c512b2 0x144578897147b) (w 0x3616108833f0b66 0x18e431a842b139d 0x39740c98e930d1e 0x1ba432481bb1d2a)) (q (w 0x1cfc42b46398e7e 0x269448f48578556 0x3a3242bc10110ae 0x244a4d2c6e90e7e) (w 0x269409f85b9181e 0x8442d3807b10ae 0x16e460788ac90af 0x1ec24a8857115e))))))))) (q (q (q (q (q (q (q (q (w 0x1a8224acd850422 0x399419b829f0c26 0x24d4309c6e90d7e 0x4fc2dd86ad10c2) (w 0x37842ac8cff0ae6 0x1ab463681bb1726 0x3b0410885a700f6 0x12561088d85092a)) (q (w 0x209242bceab0421 0x61c24a49a58b72 0x31b6171833e892b 0x1efa67fcc0f067d) (w 0x16cc48f47bf81c2 0x39f40c08dea9b0b 0x2a6427a84e309f2 0x1804356873f1302))) (q (q (w 0x26044268d849303 0x397424a82110b4e 0x215e03d864910ae 0x8442d38f031619) (w 0x1ec24a885710aa 0x84603d885719fe 0x1e043ad88cd0ec9 0xa5414b80ff0362)) (q (w 0x47c6fd82b504aa 0x3841bd83750562 0x394409248578646 0xc8c0708857119b) (w 0x2606087838a90af 0x125463682111725 0x84643c807b80f6 0x12561d483511b29)))) (q (q (q (w 0x2e4e038818f0fed 0x1eb2636c4eb0421 0x2d8476a47ad8a86 0x394633e888099ff) (w 0x1d7a72ec10f05c1 0x74c3408789052e 0x2af238ac8810e2a 0x36a43ca87670206)) (q (w 0x7fc6234abd8696 0x241427c8f3f1046 0x1ec47b86ad0e9a 0xec433c885c83ff) (w 0xd3458389650e32 0x218c4fa474d86a6 0x21762c084a10936 0x1c546a080e315c5))) (q (q (w 0x2c1c4b28b030762 0xd4c1a685550e2e 0x3bbc0708f268e2b 0x1d3442e85870762) (w 0xd4c17188930e2a 0x155447d88c1069a 0x1ec24a88ab0e1e 0x1d360bc88a48e2b)) (q (w 0x1c5417188931dde 0x7fc38784951156 0x2fd238ac07b11ee 0xc41e9485d80de) (w 0x31b42758714914b 0x38c3b347159d56 0x1ff41588da901ba 0x20ac7a1829306da))))) (q (q (q (q (w 0x11c407d8ce48ffb 0x25941d88d3893eb 0xbec3404ae3960e 0x1ed41ac846f05fe) (w 0xbee00687610f46 0x2fd607f83b10941 0x27d46a583f905f5 0x230439385330a56)) (q (w 0x22ac361834911f6 0x11c465142fb920a 0xbec78b8ae293eb 0x155444089051182) (w 0x38c69f42fb9156 0x27d417d88df91be 0x1554440875717ea 0xbee46088fb0ffa))) (q (q (w 0x2fd614b80dd1c25 0x1e345fa88df15c5 0x2c1c4b283b103a6 0xbea46fc5551102) (w 0x186454b873b09fe 0x1ff445586c311be 0x241437488fb1182 0x2d8449742fb8692)) (q (w 0x20ac3fec179194a 0xb8c45548df8202 0x13e441188df152f 0x155444082fb1126) (w 0xbee03d88fb1182 0x155430f88df1d99 0x237e03d88fb1182 0x2b8e1d48c1d1aed)))) (q (q (q (w 0x37b403d874d1d99 0x23fc17d88df1156 0x1c5459084eb00f6 0xb8c45142fb98da) (w 0x2fd627588f691bf 0x23fa17dc07b05f6 0x2352623c07b1c66 0x13ac6234b6396c6)) (q (w 0x215e0bc8856988f 0x1c5417d8c4717e9 0xec455a42fb80f6 0x314444a471581fe) (w 0x18d4737834297eb 0x2ad416485888687 0x1e5c2f98b0a988f 0x74c6a0878904fa))) (q (q (w 0x109c55a858900a2 0xd3430d8d2b0752 0x186c63085db06a6 0x215c76644278f36) (w 0x3b322f9c07b0aba 0x20ac51581cd0ffa 0x1ec47d88c10202 0x23fc17188ab0752)) (q (w 0x1ec2f988930c72 0x241424a8a968c73 0x1ec2f988930c72 0x1c5c55a45f38b66) (w 0x18e60808d9515de 0x17ca628c2951d89 0xbee17d8c6d09d6 0x1d7c1c9806f07a5)))))) (q (q (q (q (q (w 0x108c2888ccf0f92 0x2ad4250846f0bb2 0x4044158a89000a 0x17ce60e83a90586) (w 0x1e343af8b61153d 0x13ac47c482b8f12 0x1282636c2fb00f6 0xcfc63643398672)) (q (w 0x37d459587fc9947 0x7fc08088ff0246 0x84447d88c102f2 0x84403d8a9700f6) (w 0x2da477841ff9946 0x5e44a5837901be 0x31b42be83511662 0x1ec10881ff152e))) (q (q (w 0x7fe03d8ecd1946 0x3902672c3510bc1 0x13ac0ff4d39990e 0x2d8454f876683ff) (w 0x34fe0f48e5c953f 0x2a5a309c6ad0c25 0x15cc309890519ca 0x328c60781bb1bc2)) (q (w 0x213c10885c114d6 0x7fc2ac807b0d5a 0xe7c2bc407b98da 0x13ac03d41ff8386) (w 0x2222108c88500f7 0x21f455c8883159a 0x39e2309c49310f2 0x61c1af8883089a)))) (q (q (q (w 0x3bcc03d888510e2 0x1d943ce435f90f2 0x27c2607c281152f 0x21e42498c6d9572) (w 0x1ec764435f86be 0x35de39e86129947 0xd7c03d8ca3110a 0x29b21afc4eb10de)) (q (w 0xea443c86cf144e 0x2c0a651c35f0422 0x13fc6888af50c32 0x184c43881010942) (w 0x3d4410882e50752 0x3b241afc35f1946 0x35dc108461380f6 0x13ac43e835f0c26))) (q (q (w 0xb9409f887086bf 0x21e41af85c3067e 0x1d2419f86cf0422 0x2a82309c35f0422) (w 0xd7c10888891e26 0x220c77a88168423 0x844283861309f2 0x2964444421190f2)) (q (w 0x846275821086bf 0x184e37283550e39 0x9b42cc84330c85 0x1cdc34b8e9b0976) (w 0x2482321c6c30e6a 0x2cbc43f46cf8b76 0xd8c5aa46cf8d9e 0x2afc494874114d6))))) (q (q (q (q (w 0x15642e082e31132 0x14742ee885b0bae 0x2c0e171887e94b3 0x1dee490844d0ef5) (w 0x22c4651c2e710fd 0x37b62608e269aef 0x2dc42268a5911f5 0x1b3c43f81df1b1e)) (q (w 0x24546bb89251212 0x1b3e45888eb125a 0x175c55f84eb1251 0x21543bd4a598bba) (w 0x296447d8abf1252 0x24b42ee85d710fe 0x249252cc9151162 0x1b3e3678d770b72))) (q (q (w 0x29645b8cb031131 0x2afa367c8b10d9e 0x24a452cc5d70bba 0x363e4588b711aef) (w 0x1cfc5d581931211 0x280429f8921078a 0x16cc2c186e90bae 0xc5449285db0bb2)) (q (w 0x22c44968ca31b1e 0x2a4c5ca4e138d9e 0x384c1ba83490ef6 0x328c4928d8f0b66) (w 0x1b3c45888eb125a 0x543e64d8f830e 0x353426c84ef0036 0x22c2277c51d0d92)))) (q (q (q (w 0x36244944b7196e2 0x72c5b88abf0f7e 0x130449285b30b0a 0x176c2ec85dd0bae) (w 0x2dc647d88b10d92 0x1b24602843309dd 0x2262277caff0a3a 0x24a457fcb03157e)) (q (w 0x17742eb8b7109de 0x2bfa277c8b111f6 0x12c257fc5dd0bae 0x22c25b8c475097a) (w 0x1d045aa4aff95fe 0x13bc16d8aff1252 0x22c46c788fb0a3a 0x13be367892d11d6))) (q (q (w 0x2c5a367cca31249 0x1a2425847418c62 0x2c5e1e084ba95ff 0x77c70485b31229) (w 0x176c2ec8cba96ab 0x24a427c88289947 0xa443408abf12c2 0x176c2eb8b551466)) (q (w 0x17642ee871b0692 0x2c0c44c887f0226 0x1b3c45884ef11d6 0x38c3b044ef9162) (w 0x1b3e2f38abe8bb7 0x25d24b0c3ff0bf5 0x8a24bacb7d0832 0x7345834b03851a))))))) (q (q (q (q (q (q (w 0x166c03181ea96ab 0x5341e041eb8b3a 0x362616e859c9977 0x30ae0918c2b07a9) (w 0x12c03782930da1 0x1b4608f81250562 0x9bc1b44d8f81c2 0x68c0d286a086d3)) (q (w 0x384e03182e09c13 0x30da719c07b1095 0x10cc337458d8b1a 0x15cc12289d08cdf) (w 0x16940d08ed69c83 0x1a6c2d24e5d8ab2 0x10a400d83c09cdf 0x335e28d8cd69cf3))) (q (q (w 0x2d0257fc68315fd 0x188438f4b418d1a 0xed43e14e7d8a12 0x4341c34e8d8c76) (w 0x17a42bd4e91822a 0x9c08f4e938be2 0xec451540278246 0x6ac2b143b183a2)) (q (w 0xca418d8d2e8357 0x141461183e29d2b 0xc6c13b842512ae 0x325c1ba83790652) (w 0x2e6c5ce87949d6b 0x44c0fa8a329d8b 0x147447e41f586b6 0x16fc2cd48fd8d82)))) (q (q (q (w 0x35a2764c6b90ab2 0x33a76bcd5500c6 0x161a345c68b0d3e 0x218c091804d009e) (w 0x218e5cc8378809f 0x48c14c804d1a6d 0x218c16682d1004e 0xe2c2584b99969e)) (q (w 0x23f43ec4eef8712 0x19ca47ec34906a2 0x17145e28ef18ea6 0x3c4e2838acc9deb) (w 0x35ca78bc5bf0aed 0x1282793c6e10dbe 0x36e25a1cab51686 0x22427a1c52d0a4e))) (q (q (w 0x1d3c6844f4580f6 0x3d762e3886e9eb7 0x1f3a7afc5c70f9d 0x18047954f618b9a) (w 0x11d43568e089e57 0x68400c819c9ec7 0x2c8c4d5419d834a 0x17a43298b8c9ecb)) (q (w 0x3da63748f629ecf 0x34b24b3c9670a1d 0x1bbc79b4f6b86a2 0x6940cf83f49e6f) (w 0x157e2af870087eb 0x3da2333cb7d0ccd 0x60467e4b7d8d82 0x3db630685789ed3))))) (q (q (q (q (w 0x3dbe374873f0325 0x67c35586010af1 0xeb42c446ab834a 0x18d458b4f7183a2) (w 0x1b0439a87370d2e 0x3dce21483c0962f 0x18540d2819f14e9 0xb9c3f54a758ae6)) (q (w 0x3dde17387ce9eeb 0x747bcc2e90f9d 0x1faa7bdc0190026 0x68c00e8351179a) (w 0xd240d080190026 0x3dfe15c85a49efb 0x6940cf821914e9 0x55a7b0cf6114eb))) (q (q (w 0x30b41604f8181ea 0xfa479b4f839076 0x1a947b04f3787de 0x3e1617187ea9ec3) (w 0x3e1e00c8013003a 0x2f627c4c3491421 0x25aa0d6c1ad132e 0x168450689978e8a)) (q (w 0x6940d086490b3a 0x280442786b9043e 0x64009801d1ebe 0x1fb468e8f74834b) (w 0x4c00e8837034a 0x4045a14bd98032 0x382423a884b0752 0x1fb42d482e70fd6)))) (q (q (q (w 0x21b43a286b7034a 0x20dc500884f17b2 0x69600e80190026 0xc940d286db15d1) (w 0x21a47bd881f0d4e 0x69600c8013003a 0xc54192832b1f05 0x2f660cf80190346)) (q (w 0x19240d28f6110a5 0x13ac00c8013003a 0x1faa0d2ca01109e 0x213c1ba82e311fa) (w 0x236c03d87e91402 0x6400e8013034a 0x640108179106e 0x3a0a7afc013003a))) (q (q (w 0x1bc47e80f90ece 0xb8c09287eb0096 0x216c422811f106e 0x69446d807b0fd2) (w 0x5e400c801d0026 0xb0406c8a01109e 0x84357819f0346 0x216e009801d0032)) (q (w 0x216e42d83151ebd 0x216c10c8225068d 0x169c53a8ebe8433 0x4047c3883691fb) (w 0xb0406c8021194a 0x1ad410c819f0346 0x29d600c801d0026 0x68c06c86b50581)))))) (q (q (q (q (q (w 0xd444364e83833e 0x3dc1718b090fd6 0x11d408f8cdb106e 0x21a4500884f097a) (w 0x864741817910b6 0x640108a750fd2 0xab210cc013003a 0x6840d1885b8226)) (q (w 0x3a0e17187ce94eb 0x86450084ed109d 0xd4451b82de8433 0x13b440a42df8dba) (w 0x21a43f58345146f 0x4c00e801900f6 0x1b0c3df8a369d7f 0x28044278ebf0342))) (q (q (w 0x69446d8219103e 0x3d7e00c801d0026 0x23f441b84271ccd 0x3afc161821f0d62) (w 0x213c57488530c92 0x28047af886d0dba 0x1ec4348325108a 0x69446d8219103e)) (q (w 0x87e00c801d0026 0x744638a750fd5 0x28da213c0190026 0x2804427842701c2) (w 0x1fa45be8869064a 0x6410c881f043e 0x2562213c01d0026 0x30f43f6484581fa)))) (q (q (q (w 0xb847be82f11496 0x214c3f581130d92 0x1b741928ae905be 0x87c3f481a10346) (w 0x207c213864910da 0x7400981a50432 0x13cc40a41a58032 0x213c3f583510e9a)) (q (w 0x207c213886d1402 0x4c0d288690432 0x147c1208019003a 0x87c3f48a01109e) (w 0x69600c801d0026 0x12c210cc1131485 0x1f6210fc6bb0982 0x1b1436087ed187a))) (q (q (w 0xe2c1c484bd0962 0x147c27587d5034a 0x109e0c38d4a8483 0xf9c1f683f30482) (w 0xd443ec4241834a 0x1d3636486c10fd6 0x44c25d851f084d 0xfcc3ec83510fd6)) (q (w 0xe2c1f383ed0712 0x109e120874d034a 0x352c40ac51d16e1 0x9043a68427030e) (w 0xf9c1f6838907e6 0xe2440a4241834a 0x352a213c6c1034a 0xfb4213874d9402))))) (q (q (q (q (w 0x109e0d283f307ce 0x12ea40ac73d0de9 0x6941c58389107a 0xe2c1c48b5c907b) (w 0x171c4ef48fd8d82 0x13fc25f8eee93bf 0x166a51bc6bb034a 0x265430c87ed0b8e)) (q (w 0x6941c4838d0e3e 0x1fac1a887cf146e 0x109c3ec86bb1eee 0x1c7c3278d4a946f) (w 0x263a327c4ff0a3e 0x10742878a4b8a6a 0x132c3cc85830f8a 0x26544a68bd50cea))) (q (q (w 0x1b143f685af0c36 0x2e6407b864f0976 0xd441bc827d04f2 0xe241f9837d0f9a) (w 0x6941c583e707da 0x109c3ec82410926 0x352a213ca3711b6 0x44c25d851f107a)) (q (w 0xf9c1f6838907e6 0x1b2412081a50716 0x1912120c4270fd6 0x9b62d0859b04da) (w 0x87a213c4bf02ad 0x2040ac464f8a3a 0xcb40d48dca907b 0xa7464c41a99436)))) (q (q (q (w 0x29d62e689d2946f 0x383c3f581cb1475 0xfb41208bed13be 0xf9c7bc881f07e6) (w 0x3dd251dc38d034a 0x28ec3f68af50202 0xfcc1f6824117da 0x352a51dc1a507ce)) (q (w 0x13b47c04b5d89d6 0x1ac4f34bd58986 0x11c42828d5b0ec2 0x15841ca839108de) (w 0x17a42db8aef0cf6 0x125c29e49e7889a 0x1f340c389e71933 0x11341208bed06fa))) (q (q (w 0x29d43e98bd51a96 0x1f54324838d0d4e 0xe1c1c58f791476 0x6941f983e707da) (w 0x1fac0e589b693cf 0x279c3f689df1c1e 0xfb41208bed071a 0x19fc0d283f307ce)) (q (w 0x326457749b79476 0x1cf468f84ff030e 0x113478987d90dd2 0xcfc3f68a3b0c92) (w 0x9045f68f79136e 0x6941f983e707da 0xfb41f989b716ba 0x26de3e781a507ce)))))))) (q (q (q (q (q (q (q (w 0xfcc1f383ed0e99 0x2ac4010474d834a 0x1ec3ea89df89da 0xf9c1f6824117da) (w 0x26dc46d81a507e6 0x18e47c249e78e9a 0x26dc46d85bb0752 0xf9c1f6824117da)) (q (w 0x1f4a51dc1a507e6 0x28ec3f68de11482 0x1ec3ea83870dba 0xf9c1f6824117da) (w 0x26dc46d81a507e6 0x1ec52087d49477 0xf9c1f6824117da 0x1f4c4db88db07e6))) (q (q (w 0x29d60d283871bc2 0x9641d28e0503a9 0x254c0828a89059e 0x28dc62d87eb0202) (w 0x1b6c33a86770dbe 0x37843e98a750cf2 0xdf43e6838d0fda 0x1f542dd838b070e)) (q (w 0xfb41208bed00f6 0x236c0d283f307ce 0x1f3c51d87d9136e 0x29d629b85f2946f) (w 0x207c51d8a371f0a 0x2fb42dd87cf13ce 0xfcc1f383ed0482 0x1d344db88db034a)))) (q (q (q (w 0x11047998ccc8e9b 0x186432a81d5088e 0x1f341c687ed0b4a 0x207c341838906fa) (w 0x1ac43e985e90d6a 0x236c03d87d50b76 0xfb41208bed136e 0x72c0d283f307ce)) (q (w 0x307442e8b2893cf 0x10943c589e70752 0x358416782590f2a 0xdf43e681010526) (w 0x1f4c2f485df0352 0x1d3435a881f0d62 0x2fb403d87d50b76 0xfcc1f383ed0482))) (q (q (w 0x279e4db88db034a 0x32041c88c311b2d 0x28de2f485df1756 0x16942cd81df0ba5) (w 0x263c36f8abe8ba7 0x195c223844104f2 0x1fb42e986190caa 0x177c4f387eb146e)) (q (w 0x207c3e985e90352 0x1d3434186b50d62 0xdf43e6838d0c92 0x1ec3ea85bb0712) (w 0xf9c1f6824117da 0x26dc46d81a507e6 0x113428085388353 0x177e28d814c8ba7))))) (q (q (q (q (w 0x1bbc3788df30f85 0x335431785c50d2a 0x19dc24f474d8e8e 0x1a8426e801e8f87) (w 0x4924dbc559076a 0x256a4f3c1231b42 0x7fc5c485770b7a 0x1564171839f0386)) (q (w 0xaec39c8578946f 0x310423c8a5e8e73 0x2d763778f349477 0x2f5644d862112f1) (w 0xdda64cc0dd0ebd 0x1dda1bbc5551102 0xb0c0028b311ac2 0x234c1168adc999b))) (q (q (w 0xddc1bd837505fe 0x2e2aa80030016 0xe17c800315b9 0xbfe2aa888118ad) (w 0xccc00186f90ac5 0x2c17c89b905fe 0x2f43408d330996 0xe2aa811f01ba)) (q (w 0x3e4005ca9f125d 0x1bc0358ae2817b 0x234e53989389103 0x1d02539c6db1825) (w 0x15b42484741876a 0x234e46988888adb 0x375a62bc1791dd5 0x13e449d8d1f864a)))) (q (q (q (w 0x2b26f0cc571066 0x15c26f9c0b7085e 0x9ec6d44e058c06 0x399e28284a084f7) (w 0x109a75fc32513b5 0x37469a4eeb88ea 0x42c08887d89e27 0x11402184269e67)) (q (w 0x3c2449d442788ea 0x276c19283231e13 0x234c44481a71caa 0x6f444448d39272) (w 0x15646ac88889cab 0x2daa79ac5a71b0a 0x146c28a8f5f89d2 0x22240de87d89ec3))) (q (q (w 0xc345194f359e6a 0xa9452b81df0452 0x3dd6362810d17d2 0x228c7bbc1bb1111) (w 0x2b542188d4c9ef3 0x138c27c8b6b01ea 0x2c3a56ac48909ea 0x13943ec8b6b076e)) (q (w 0xcbc41980e909ee 0x228c2448ad51276 0xad4021898b1176 0x3ddc0d380d91146) (w 0x137c2748e788913 0x10c47804ad58aa2 0x11d41ed84b7099e 0x1d047804d4d8d8a)))))) (q (q (q (q (q (w 0x353406886a109a6 0x36144218f350d8a 0x114358847510da 0x10dc258456b8ad6) (w 0x3cca73cc6c50b36 0x122423a8491008a 0xa3c4444f778d62 0x12cc219866d1ef7)) (q (w 0x27fc21e84ff126a 0x20cc0bd853f0a76 0x204427184f91e02 0x19a27c0c38f1786) (w 0x10dc25946698ea6 0x2f3c29c4f838866 0x34940584f8587a2 0xa1c1388d510116))) (q (q (w 0x191c27284cf042e 0x24d43348f83174a 0x3e047c2843d089a 0x1b3429b8bc31022) (w 0x15ac2b7838f019e 0x3ddc6a688d30ada 0x122423a8491008a 0x3de2045c86d0d62)) (q (w 0x24ec36488bb068a 0x13b427589931066 0x3ddc04589051ec2 0x1bc05c87608117) (w 0xa9c523427180d6 0x2c042cd80391cd6 0x121c04542878d8a 0x3842728832868b)))) (q (q (q (w 0x22ec1da898b16d6 0x6ec7ba82871146 0x366c44482470c06 0x36144218f350ab2) (w 0xa1e35881a710da 0x22240dd8dc91145 0x12262f386011276 0x15ae03580510245)) (q (w 0x27a44c580dd0bb5 0x1f9c3f1878f0ad6 0x161c2c1825d0c56 0x13fc5d384bb0746) (w 0x6ec45181870a76 0x192423a81a711c2 0x1a3c2a9891f1112 0xa1c24485711b36))) (q (q (w 0x12f448283450d62 0x24d2143c8d30116 0x241414383459402 0x2412143c08b097a) (w 0x122604584bd030e 0x22242e589ff1269 0xa1c04584bd120a 0x3954799408b8912)) (q (w 0x398c61a408b8116 0x13dc2728014850f 0x1b141da8ad28913 0x11d42468bf88adf) (w 0x3aa46ed448d808a 0x310417645db923e 0x3dec05880b702b6 0xf44033844d126a))))) (q (q (q (q (w 0x2f0c40883a307a6 0x2c40af80b682b7 0x804147826c82bf 0x81c0f985a08403) (w 0x56c25d820102be 0x247c36285670fb2 0x2f0c2a985551022 0x1b340d382c30aca)) (q (w 0x2414022838f08ea 0x57e243848c82b7 0x283a0f9c5db1225 0x77c51983490646) (w 0x3a406588bb1066 0x24143ec88a302b6 0xeec617840d0802 0x2c341d0851f0a5e))) (q (q (w 0x7cc36283db096e 0x244c23a81a710da 0x57c2458045071e 0x3ccc469808b1112) (w 0x338c49d415b808a 0x1134658883282bf 0x24d427584f9120a 0x57e0d3893502be)) (q (w 0x80606c83250569 0x69c10082bf1145 0x259412e8c5c8403 0xed448f85550b0e) (w 0x103620a892d0746 0x2dac206852f15fd 0xc7441984f709ca 0x228c2fb8dd7065e)))) (q (q (q (w 0x80424886b5166a 0x57c3248475034e 0x22c489815b161a 0x3dc5bb415f91a6) (w 0x167c08f84ff0fb2 0x28bc0c088a30a76 0x13e427a883316d6 0x124448280d90086)) (q (w 0x24ec35684eb09c6 0x56c23a81a702be 0xc94784415b8116 0x14fa0afc2af0f7e) (w 0x2ec0834201879e 0xe5410081250246 0x247c0f98555009e 0xf3e0c3891311c2))) (q (q (w 0x8041718de11145 0x12f44828187034e 0x19f42b2888902b6 0x77c17188a302be) (w 0x69c16186c9079e 0x56c25e89050926 0x22c4448b0d1226 0x103c77a415f91a6)) (q (w 0x131c5ef8b6b09ea 0x24d454e88111ef6 0x10f421f844f088a 0x24b429f8a010a76) (w 0x61c24986cd11c2 0x8cc1bd43cf920a 0x804091440d8476 0x26fa246c76701f2))))))) (q (q (q (q (q (w 0x2dfc00685fd0f6e 0x36a41ba8b4f1bba 0x103424687dd0f32 0x2d940278391072a) (w 0x247c0f9855505fe 0x23844968187079e 0x12f44828493034e 0x2224586891302b6)) (q (w 0x57c45d88d30116 0x1ac07e8122801b 0x56e2ac888e8117 0x57e19885f10e01) (w 0xf3e140834b152d 0x372448981bb1145 0x322a246c1a7166a 0xb4402a83c70eee))) (q (q (w 0x176e0808d951662 0x1d9c3c48c1d000d 0xdb46d487910116 0x176e1ca85db069e) (w 0x4141a78d291bed 0x19f433d82cd059e 0x24b40f985650afa 0xcac2ed41f39226)) (q (w 0x254c1d287128acb 0x299c37f849f0dbe 0x17dc2fa81f30aca 0x24b415581bb1226) (w 0x2e7408081a711c2 0x1ec49d8889091a 0x2c34469800d11ea 0x24ec75f88a30376)))) (q (q (q (w 0x234c00688f500f6 0x3920f9c889034e 0x48c6458179000e 0x1e246fb80011656) (w 0xb3c6d487910ef2 0x404166834f0696 0x3fc0348280891b 0x1e643c887670f3e)) (q (w 0x15961bd837504aa 0x69c4448d1f11bd 0x3447a807b1276 0x360f988bb11a6) (w 0x5f20f9c3fb072d 0x145426c417d8656 0x1a942ac8f1689b3 0x19a62948f008bb7))) (q (q (w 0x192389c39f1b8d 0x23c4da89b304ca 0x8bc11682b48ef3 0x35241df8ec89087) (w 0x1d1c5d443bf8ab2 0x205c1718b1891a7 0x13f246fc6f71646 0x36e227ec3e507de)) (q (w 0x254e267842b0806 0x21ba4d9c4df1b71 0x11646dc49b58b9a 0x1d147444a2f88be) (w 0x2b4e7ae8896952f 0x33540a681610781 0x1a1434486d315fe 0x2cb444b46d38d76))))) (q (q (q (w 0x2cd66d985a49603 0x1adc46b85b11685 0x1ba419f8101112e 0x1bd25a1c8a10e7a) (w 0x2dae450873d136a 0xc24679810b04d5 0x13d427186a11b72 0x263417585c7186e)) (q (w 0x1cf437a86e90d6e 0x2dac23a84bf1142 0x1a842c684b696ef 0x26345bb82d305b6) (w 0x1cf437a86e90d6e 0x2dac23a84bf1142 0x397c2938df885a7 0x1cf435b82d31926))) (q (w 0xb9c44542d39142 0x14cc6618d1085b7 0x224419f88971e36 0x163644a88a105a6) (w 0x22742e483430325 0x13e478d8e5f1686 0x228439e86e90d6e 0x64e2c682d31122)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17282053283485685419283147776415940627),(2,1491011),(3,1324114371378864147),(5,2292174748450272631196984434376710),(6,17047003262),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,270233571774644229),(19,2147663877),(26,7674638256168252850309),(28,1040433780048076967),(30,7674566192526900969608),(31,68723436609568),(39,36573843430036157654892551),(50,7305658333200229924999),(52,17593662578695),(61,16979533911),(68,1121523314164293729),(69,3691249671),(73,53330475188253),(77,837764099563708551),(80,12282208403),(81,8523726907),(82,77380661380308926557970608),(94,2292174748450272631196984434417670),(98,459414994439020564),(100,9445881507353825247377),(103,1098997070428741780),(105,14563614787),(106,436896996301971476),(129,14647106643980540108804),(130,47834259185671),(131,25994340335139282386731012),(141,3837359668177857462295),(149,4685932413567103328260),(159,8560329651540653170743),(160,105014568083478),(166,9076798002144061571207),(171,1121515068565520532),(173,8560329707622524969126),(175,68727060406301),(176,77078319244940828349309135),(177,9076770979996205637767),(190,68722698199057),(191,6509797393),(201,9408960972863455027252),(202,2150098844208105591415719610859524),(203,8781695141208258961583),(204,9076798001593970114583),(205,1139547611097522405),(206,1108013067185864867),(210,1335409),(212,80273342496881),(213,3984965149814423920645),(214,3984965149811403816965),(215,1315079681447600132),(216,1315106069726666756),(226,810742502202318980),(227,5172633490890096238072543470485671),(228,1026919682631049348),(233,1324087980348203014),(234,1324114368627269638),(243,75264192600716641195188359),(245,609138438975003871658447847592),(246,1035923583082487942),(247,1035927981531652230),(249,1459221260285812740),(250,64986515114355347831464098),(251,15089936610131060293671),(255,9003074083391570092165),(256,53330944720905),(264,16979918935),(266,1806001728584532012),(268,549710363957796167558135783569),(270,38387564232378275183771710),(271,9187491980683735875782),(273,572019281995743291),(275,1819524075560099884),(276,102266259734690),(288,968354193227153521),(294,138554573168781),(301,30239925592079),(303,136905774579798),(308,9408970012502665863330),(309,837769598330101906),(310,628947897750361596845895565510),(312,218262923657225),(317,14905446627756126642193),(323,609136625549358428175966994583),(340,1144052860663316666),(342,1148518522240155798),(348,1076422440597127248),(354,609136020754362200886062203014),(364,1139537711398051893),(365,1121495274603593780),(367,572025879736582199),(375,1130525566757953671),(381,1139537157682946135),(382,116008611012695),(383,468430992873742368),(386,4161241117),(389,981889732597473426),(391,1148557009711145135),(392,8389115933),(409,307041168527758110209454997532),(412,279806489139381418887819214852),(415,139103724535895),(418,139654083887201),(429,105015642783906),(430,6979977283),(431,139650191917119),(433,1148522920622260386),(436,1144045709810942134),(443,3837386693622570016800),(446,80273342496835),(447,9408654724793481052317),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,1459221259950268420),(464,125358017388676),(472,56630687752199),(473,98531291680774055686422596),(478,126458200178887),(479,75264413966151874383954022),(480,126457663250566),(481,126458200121478),(486,77077913146324988097437841),(487,277330607658682447458564669456),(492,1576329145255452749),(493,69823657410009289765077124),(496,1157564758855778429),(497,15053020595190753755202),(499,923326993851793540),(501,1040455223880638614),(502,932334193106534532),(504,752161617890566214),(505,986377388634980484),(506,129757943210147),(507,119860593524899),(518,7315234848),(521,2535563670948496279326199804018734),(528,38387453479846891496267846),(530,1842030525603495980),(531,136903627415685),(545,123314603042287727034376258),(548,2292174757820739149429401725435933),(553,14905478176593018093597),(564,131956429430928),(565,1071984270166769830),(569,1751949738842415122),(580,13825712261),(582,32040297747422117519310892),(586,69825901289527),(593,1108005919353659542),(599,14966907031),(601,999917878962077846),(604,32988906012701),(618,77380144857966262831538351),(620,9076811514592278274198),(621,9003051565391419875492),(631,7181353014),(638,138553499181212),(649,74357129229057803783684231),(666,6510190624),(673,1842020080779714564),(674,65894242622850079749456004),(678,1002768005627685544232784904196),(679,32040297616812779986280454),(683,262474119626695511910847709250),(685,122604070322231),(687,563005483389517861),(690,18611342091828325623268568281328533508),(691,1040449722765156487),(693,2617507847),(694,9003060565444788527252),(695,8523409190731657134287),(698,1062977070777794724),(701,247607957346947703477347958790),(709,122609573044256),(714,5192928265382676990855906528378902),(715,8301953676907440742550),(719,125358822563987),(721,9408979020803177095330),(744,139103723774005),(745,62128917274711),(746,8389353532),(749,1121523316177797284),(751,74357239914028594649227399),(752,8560329651539981877303),(753,508967238012370989),(754,554003234286264358),(757,279807395833728110513388732462),(758,126457663250575),(761,4649047937567345532983),(765,13429734148748914294828),(766,13429788193594314162220),(767,9445881440825787473975),(772,1148543264271990884),(777,69825297080375),(778,1135039063399170220),(779,1135037413527748780),(783,4169432591651031146543),(788,13503521126143398363185),(789,13503584177088541343790),(790,13503584176538181550126),(796,4685941425714160517175),(801,633902377990552206066352316566),(802,1144046262788145326),(803,1144045712428351662),(807,9408960997608574828742),(817,3837386691975785865248),(818,20856405592772658119983110),(819,468430992672677956),(820,1031446924644434117),(823,77380144848943670346965168),(837,118761014583444),(853,1139543212245418147),(869,68723637919792),(871,130300517498933),(872,3173137251242355195924),(873,348491517981190419095328282055774125621463),(883,105009199374389),(890,140754200363223),(897,999887088206897294),(901,9445881516149313994914),(902,553977392339886100),(904,69825901322327),(905,69217054412140212074381445),(906,495453140528324615),(913,9002857884217955877021),(914,77682892848727232232439986),(923,1153061708313116862),(924,621519652645884097418602389660),(928,74357830281905344760963279),(934,77077913371531361771659426),(939,4169432591651232735311),(941,1751936540138848260),(942,6510329885),(943,1769950938648330244),(944,1787965337157812228),(945,9187541525778134745284),(946,1751958533056086060),(947,1823994134176776196),(948,1842008532686258180),(949,7748447747163028619411),(950,2150158270771006118242927683928096),(951,38217860739756093822885803305158148162),(953,3350799),(954,3252501),(955,19949194611137382822494212),(956,42207532655818064186526375102639046791),(957,131948576833633),(958,3219739),(959,3350811),(961,3252517),(963,3350821),(965,3252519),(967,3350823),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(973,4685981958661636546622),(976,8191322747111268819079),(978,5838733319),(980,3252549),(981,3318085),(982,1463717712080592900),(984,14794766178158820032578),(985,14942340130748496445506),(986,14610298737421724516418),(987,1801492083522560018),(988,1837518131762454546),(989,224307217989731),(990,2271892347914856037619194541916176),(991,1107986124787589149),(992,3318097),(993,67625804152854),(994,3318111),(995,490949539357368390),(998,80273342496875),(999,92368775725188),(1001,1026900988382969956),(1002,1134987379439861884),(1004,1143994578694602878),(1010,1080944183911415920),(1012,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1015,1008886589873487968),(1017,262470492332655769768214151186),(1018,6510207008),(1022,279806487847933670800211755014),(1023,657604719426961424),(1028,15101255863),(1033,6510051376),(1034,1148557009912398039),(1039,810728206269186100),(1045,10883876258658174255110),(1050,70126220951341721758015622),(1052,1148554810352263394),(1054,56825896815999337094086801),(1056,75566866777478066511241399),(1057,29140346839060),(1058,34088551882759),(1059,756691059061342340),(1060,7674633757517434462344),(1062,8523620439),(1064,136904097587350),(1066,9408979020804250853545),(1067,54981420294173),(1068,544992186539229222),(1069,1148536114761842854),(1070,57181383213061),(1071,544996034964398118),(1073,279253416621113366),(1075,9408961006405741690977),(1077,9187550532977523703905),(1082,1117012568181407864),(1088,31435871780660139377737737),(1095,8560329705973257527462),(1101,508963938873499696),(1106,468412845562855429),(1107,8560329705973257527465),(1113,7583809553),(1119,77380144857964065217847501),(1121,1148541615004549255),(1123,32989040254996),(1125,9408924972660920205478),(1126,270245116848013317),(1127,2555893127714840090222488850104386),(1128,68727060865041),(1129,77077913376038260135559344),(1131,1035926876180766772),(1133,1116972980930379896),(1135,702630265440616476),(1137,8855473082259450224692),(1142,140204712927415),(1150,77076990962235442539315332),(1157,123616465476733269268643844),(1163,1157557610486235262),(1169,68727664844845),(1171,8389492795),(1173,468429893093924934),(1175,122105677222650005162295325),(1182,56631157776466),(1183,7305671852795540676743),(1184,69827377741886),(1185,70126220757660545743331415),(1186,9408812373322977894598),(1187,3837386676579804168214),(1188,1071984270166614182),(1189,47832447057940),(1190,572024230469492798),(1191,1153061708313116883),(1192,2147663889),(1193,122609573724212),(1194,139653077254172),(1195,51682885484599),(1196,34088551882774),(1197,1135039063399170237),(1198,391851654179504150),(1199,3691421725),(1200,13429734148748914237484),(1201,8744567407048492089396),(1202,495453140528439366),(1203,262472306053458114634320543810),(1204,9335174030110970544343),(1205,1153058410315186401),(1206,77380661380308377741394082),(1207,57180443664405),(1208,72845455256526777146785932),(1209,4464621033075656753200),(1210,3837386685927398170694),(1211,9335137996365948010692),(1212,69827377872990),(1213,572017632124526614),(1214,59848580340445931772117127),(1215,69827377872958),(1216,7785350246907816067204),(1217,69827176546359),(1218,4095641094161963606038),(1219,69827377741879),(1220,2576128490155799620174094440783916),(1221,30240126828564),(1223,262470492037476332793191841836),(1224,9408924976506190790818),(1225,1108009218291196054),(1226,572019281996005438),(1227,1148554810687815905),(1228,277318517883936931955645480969),(1229,100615851262099),(1230,8781695141206178586793),(1231,1135011021691650204),(1232,69825498669118),(1233,1044961022799282309),(1234,1026906485068472348),(1235,68727060865084),(1236,136901480054836),(1237,8523849788),(1238,69822679744544),(1239,69822679760934),(1240,8523849781),(1241,1013423179547705396),(1242,1121524415689293876),(1243,334878395189878547951124107566930805874835),(1244,468429893160902701),(1245,74357940935341590908985522),(1246,562979093835186205),(1247,62128917299232),(1248,144296838723706290810587421937615167987716),(1249,8389607477),(1250,2271904730338006202848682145497134),(1251,62126568210477),(1252,4685981958661636546582),(1253,68727060545581),(1254,34088551882790),(1255,9445881522749001547998),(1256,604186074354943536044875022504),(1257,623995533130310267332200071364),(1258,1139514621721690274),(1259,10133700616),(1260,76171182117838041390874757),(1261,32989040255012),(1262,37783101313563761207377956),(1263,8301692432391032774709),(1264,69822679785510),(1265,468430989786751023),(1266,9408924972110828724393),(1267,20856405592774857612918790),(1268,88859885128367218314625030),(1269,1040457421293019305),(1270,8523849836),(1271,76473634987712128990462130),(1272,794718),(1273,117661570228358),(1274,6308945939),(1275,9445854497302007029976),(1276,8855464076159572877366),(1277,138555176706172),(1278,68723168157716),(1279,7584096288),(1280,925793),(1281,633898146676441616215547707565),(1282,47832917008422),(1283,9445818464106941382829),(1284,1144038008866381845),(1285,9445818464106941358256),(1286,1144046262788087982),(1287,6510067772),(1288,68725986803765),(1289,68723637919776),(1290,14026547232),(1291,8449424029661579591814),(1292,633901471333153050184327495884),(1293,563017031214342189),(1294,100067437764742),(1295,73753035317191154129739940),(1296,1148555905367113890),(1297,68723033899040),(1298,51682885550135),(1299,572010484829044791),(1300,1144014369299284021),(1301,47833453879334),(1302,68727664943149),(1303,8302016732799110881332),(1304,252559716987517330221212778500),(1305,7932955736241568268438),(1306,11878760480),(1307,41875712508991118697611001003181768837),(1308,30240126844950),(1309,74357940935323996776480915),(1310,3763527640491904901152),(1311,75868175800576053846638739),(1312,68727664943205),(1313,549700692145365843807141281937),(1314,75869098007175351069999229),(1315,74357940935341591244529842),(1316,13503584177088541343783),(1317,2150175605558407359385858518384672),(1318,68727664648261),(1319,2064491),(1320,16107503713),(1321,131952670416977),(1322,6509821969),(1323,9224480056518695641235),(1324,8389484597),(1325,77078097897519442973646995),(1326,1080962873125404704),(1327,9076897086833086128283),(1328,72845344589573134576918664),(1329,4612194984565888819268),(1330,851279847053607069),(1331,8389287996),(1332,1157562001888608368),(1333,9335097462319832473769),(1334,136901345738806),(1335,139654687866932),(1336,138555176222772),(1337,16845348893),(1338,8301602343903864479799),(1339,1148555359906676919),(1340,7674638254518985392264),(1341,794704),(1342,631423775873356776761120276630),(1343,14905541230839514759200),(1344,68727664943181),(1345,11275468809),(1346,56631627538470),(1347,69825297104947),(1348,47834259308599),(1349,12684369982),(1350,69827377897573),(1351,1148553160883396798),(1352,29139205685253),(1353,14966071328),(1354,47832447033364),(1355,77078208519436541124829391),(1356,77078356138428975834472480),(1357,314473646348514929019759984672),(1358,311992929939422362203222278210),(1359,14942159954874275610630),(1360,16980230312),(1361,12818284576),(1362,7583793169),(1363,62870636653085369849487502),(1364,68723503702045),(1365,68723503702036),(1366,1080963972637048864),(1367,131953609941046),(1368,8389042205),(1369,1148553160883421371),(1370,4058752127208035762198),(1371,16845348924),(1372,1144031964371361887),(1373,56628540227631),(1374,144296839149656701945826493130459018575876),(1375,68727664902197),(1376,1098997070764212372),(1377,8389001245),(1378,136904231526496),(1379,508963937195270152),(1380,1148531716178313370),(1381,8892267488468502978696),(1382,572019281996005463),(1383,1121523316177813670),(1384,631419243840446821342454792354),(1385,1121524412400320564),(1386,77379738971042150021128352),(1387,9445881521099733999806),(1388,314470321470415540720478142508),(1389,69826572509201),(1390,32038674276312695781498884),(1391,9224493560170953719986),(1392,1076417492458979366),(1393,257522661627167861782427516932),(1394,9445746394417134698656),(1395,77380144799408473029337248),(1396,563017031214735420),(1397,69822679760918),(1398,8781474434586324025489),(1399,56631157776406),(1400,896273507364388902),(1401,1080981565830127687),(1402,56630687973398),(1403,9076843046387410083975),(1404,9445881518900173889726),(1405,62129386848273),(1406,1085495069048594558),(1407,1103503968993730758),(1408,69519876027726994845777972),(1409,8892168410377152118929),(1410,62126567981073),(1411,495453140528439334),(1412,9408852906269715611798),(1413,4686017992406793510960),(1414,1144039658134380649),(1415,972895730301067399),(1416,1026920778719633462),(1417,8781650092566125265041),(1418,62870636653088117823225992),(1419,5192928280801130306443336580513926),(1420,1135007172124975158),(1421,633902378211998707192077582498),(1422,1135033560404377661),(1423,77380661402831873436385442),(1424,1080990369707925609),(1425,98966516506685),(1426,1026919679208005684),(1427,1135032458745421929),(1428,17614360195764928077450771906454241284),(1429,47832446869511),(1430,572019281996062790),(1431,9408924972111030050985),(1432,47832917008403),(1433,6493974569610130817105),(1434,633902378211985201343145492646),(1435,508963939007627272),(1436,9445881522749001416894),(1437,1787965339640979460),(1438,4685972948162437439538),(1439,1270064574820999191),(1440,1130522268155822230),(1442,4685972947612547407904),(1443,140202699489448),(1444,968371786755506323),(1445,118209647976595),(1446,1024107),(1447,4161200147),(1448,69825498669088),(1449,572025879535558743),(1450,4058752127208975163439),(1451,77078171589914098054824056),(1452,391851654649405462),(1453,468427692862636064),(1454,9408947497255791452338),(1455,98410317652004),(1456,1823994134915096582),(1457,1080933736537448515),(1458,544994935452770340),(1459,77380144857964063606808745),(1460,69822679752751),(1462,53199119357155448965939336),(1463,779215654804922503),(1464,1108009218291196102),(1465,4685981960860727042128),(1466,4612231016111485501508),(1468,16912310332),(1469,572025879736918076),(1470,140204712845475),(1471,441397847553171511),(1472,8389099579),(1473,9408965508355497582782),(1474,1117010915222388856),(1475,69827176046639),(1476,74962403673991226116571284),(1477,307042983687519092713074475052),(1478,11953958589105986699334),(1479,13429788193594314162225),(1480,9408979023553701462238),(1481,123706333732873),(1482,9408979020803647135934),(1483,9298127387684947132540),(1484,32038969469258819210313750),(1485,8388976672),(1486,1024059),(1487,1652879341253935148),(1488,468430992672219143),(1489,468430992873758767),(1490,981897982156251301),(1491,468430992672809039),(1493,486445941273698372),(1494,9076798003793396162695),(1495,8523702366),(1496,8523595835),(1497,468430992873545735),(1498,12684083232),(1499,572024229395554336),(1500,563007134804353069),(1501,69827377455136),(1502,4612172464368527114300),(1503,19949194611138482535448580),(1504,108312969494662),(1505,57181114761233),(1506,77077913394052657503928489),(1507,1026940575633997924),(1508,631425591586668718407550746814),(1509,9297974246605583335548),(1510,9076766462650871070886),(1511,972895727079120967),(1512,4665486585927598045061330173493350),(1513,572024229395554366),(1514,4686036006805034360880),(1515,623995532539951399430811517076),(1516,134151358357565),(1517,9408947493957323702462),(1518,8892262985418631422092),(1519,1085494518219399313),(1520,8412683654554367066212),(1521,2271899778577775274351287710793772),(1522,277332120402588641210264829996),(1523,69822209974304),(1524,8892375605650314944687),(1525,1148557009375109293),(1526,981902380337037398),(1527,38085074311363111413989420),(1528,1108007568553853078),(1529,2576128491365168170659189658861612),(1530,125351036895284),(1531,15302434948),(1532,9003038047446651535492),(1533,2251609936497372893390938084573223),(1534,76171218975285291726766216),(1535,4026900497),(1536,68727060406304),(1537,108308875231240),(1538,9408979023553500029150),(1539,1026940575633998021),(1540,73752887693693471329730708),(1541,5839044627),(1542,633902378211985201893505482950),(1543,33853833920188962826453008),(1544,5192928282312693409316950403989661),(1545,8389607453),(1546,122408425186410819356295234),(1547,119688342092277903713206338),(1548,1148554810352271575),(1549,62129319985231),(1550,6912925715),(1551,4612194982366664065072),(1552,77078245480477032680317118),(1553,53331481591825),(1554,53332622442513),(1555,17614360195764928077464284904494039061),(1556,6509723656),(1557,609133602644441471966393925640),(1558,99515802632220),(1559,896315842521899142),(1560,8389492827),(1561,33539064520742),(1563,15436906723),(1564,633902378359595187678180262094),(1565,6308945987),(1566,572025879736934462),(1567,139654890217658),(1568,99516138307731),(1569,131956831363177),(1570,8892267488468502978700),(1571,33249297426088228964261943),(1572,6493974569610130817159),(1573,9408961008055680303320),(1574,1144046262788169902),(1575,74357498236005667501957255),(1576,3689646084756466712582),(1577,1148538315999994054),(1578,8412683654553561759844),(1579,3557007368),(1580,4612154448320548937796),(1581,563007134804754509),(1583,88255422209552704338296836),(1584,495453140528414807),(1585,9408961004756541432034),(1586,131407076188294),(1587,131407277514886),(1588,4949465081598428824118705165451415),(1589,6510329873),(1590,139652339400801),(1591,68727060865077),(1592,1080989266169765993),(1593,508966138500882449),(1594,74357424381469331744276614),(1595,139104327958556),(1596,126455112474729),(1597,62870636653085369849487496),(1598,73753367372096930460377261),(1599,131952670613609),(1600,60480052568151),(1601,9003096605238333579428),(1602,1121526065091354820),(1603,100616589467780),(1604,8523849757),(1606,99517077823622),(1607,9187519006128649724039),(1608,1121527164602982497),(1609,1148557009912316094),(1610,62129386864657),(1611,53332421566496),(1612,14499438108649581494276),(1613,1324087980348203017),(1614,5839020087),(1615,1135032458544029763),(1616,75566940623003906559590578),(1617,66527634972742),(1618,1946337300),(1619,3557007382),(1620,67103426489689768914469006),(1621,69826572509251),(1622,122604070223934),(1623,53329870954518),(1624,6510215197),(1625,69822679785494),(1626,9187528000683587739782),(1627,6509740052),(1628,8560068465856640852101),(1629,609136020754362200886062203079),(1630,7584096285),(1631,69824827285557),(1632,62129789796369),(1634,633902377990552182424973082774),(1635,73752924623204367514050724),(1636,68723033915437),(1637,131957436235919),(1638,26296424220596698611761156),(1639,311992929976338370547801489474),(1640,16979091484),(1641,2147647505),(1642,9445881521099398504670),(1643,77379554463065167384281233),(1644,32989308690452),(1645,68723637747741),(1646,5839020054),(1647,9445881514501254799550),(1648,9445881516150522241214),(1650,1044962115666501687),(1651,8523368657784919343254),(1652,1067452079008948356),(1653,1153061708514320574),(1654,69826370822199),(1655,131956697145449),(1656,71637304344289428509073540),(1657,9076770979996205965462),(1658,12215287929),(1659,1148555359436914863),(1660,9445854496202495418584),(1661,140202833797270),(1662,69823015346208),(1663,32038969464750270773895174),(1664,468418343120994309),(1665,9335137996365948010660),(1666,136904097587335),(1667,572025879736934494),(1668,9445854496203099398360),(1669,1153058409308528856),(1670,999917878962151559),(1671,981897982155816976),(1672,1148557009912447198),(1673,508963937866604583),(1674,72846340682231216505757705),(1675,572024230469492791),(1676,9076838537839242788999),(1677,9187577559523157352663),(1678,572025879736934455),(1680,8389607469),(1681,572025878663061559),(1683,1040455223477985427),(1685,69826371084375),(1686,572017629976780822),(1687,2576128491667288936085707345477676),(1688,1013429776952729733),(1689,7181320242),(1690,30830043577577798159613956),(1691,262463237744553761983627837444),(1692,8523220018653901947012),(1693,508966138500735047),(1694,1747451633954234372),(1695,9076838520244908998791),(1696,32038674285319895036256262),(1697,136349911810081),(1698,572017631654699070),(1699,508967238012510256),(1701,1008926177124515936),(1702,571997517122980446598826475652),(1703,69825297096763),(1705,4686022496006420889679),(1706,1148550411634647238),(1707,74357498236005668642668679),(1708,8560329705974398263431),(1709,119687567288493311217205314),(1710,77078245444448234050519202),(1711,126457663250599),(1712,47832917008437),(1713,9408695262138332397718),(1714,1071983720276615337),(1715,117661570228361),(1716,1148550411634647206),(1717,9076870068535266394247),(1718,1139536065150615580),(1719,172883715272962920245334912622559960162348),(1720,1121522765952377038),(1721,309519165997544756919495245870),(1722,2150158270771006118244577354039340),(1723,16912310325),(1724,68723436593188),(1725,9335083949869669785764),(1726,9445881521099197178046),(1727,6641535013599545688116),(1728,51682885427238),(1729,441397847687389234),(1730,1144040757646008425),(1731,30238717411347),(1732,74357719601440902302064791),(1733,69825498636343),(1734,90713736257586),(1735,3173137251242355195933),(1736,6510067760),(1737,56630687809591),(1738,47833453936695),(1739,279808000370424893023302664236),(1740,69827377856572),(1741,9003096605238333579460),(1742,54407786769205916978675764),(1743,572024229798355023),(1744,20856405592772658254225414),(1745,76471790025011701868167220),(1746,734156016010969188),(1747,8301962686854803464244),(1748,1819512527802261548),(1749,17614218290707897049534109230584750124),(1750,981897982156128310),(1751,1135026966690889852),(1752,1035947774888738918),(1754,9408924972108949561510),(1755,574474002033251765351130742806),(1756,981897982156111924),(1757,73753367372096930460311721),(1758,9003096601389706879145),(1759,1085493417432424617),(1760,119860593524904),(1761,140200551743650),(1762,88859885128367218314625047),(1763,59243416400319521383055493),(1764,8389492789),(1765,67623992074276),(1766,5192928284126082183797983338430668),(1767,247607957420766206619247853574),(1768,1819512527668027438),(1769,92369446740029),(1770,1837537923642941517),(1771,68723503702052),(1772,85771570913308),(1773,468430992873914404),(1774,68723637968928),(1775,633902372972501819284898897942),(1777,1085469776657326242),(1778,88859885128368867582066694),(1779,118478567708927282362368006),(1780,77380661420849020725223623),(1781,981897982155915292),(1782,9408961008055076266199),(1783,6752319077325906935860),(1784,1148541065248735328),(1785,7637744768020833730696),(1786,62126098341920),(1787,1324114369768120326),(1789,29140078297108),(1790,3020202016),(1791,572024230469156911),(1792,14905541237437054664757),(1793,4686022496006420889647),(1794,73753367372096930460573892),(1795,10773348928149528936452),(1796,1126035163149123747),(1797,1148518522240155671),(1798,1116993323036344440),(1799,75264155684703894810968198),(1800,628947897750361596845895303334),(1801,74356280566225577106915463),(1802,136349106503689),(1803,74357830281905344559308966),(1804,794641),(1805,77380661434360917910806648),(1806,9335137994716478775460),(1807,123708883837075),(1808,508966138500735024),(1809,180241),(1810,1148555360443424943),(1811,9408961008055076266200),(1812,4990069519723467428909853051265186),(1813,563009331076177940),(1814,68726724927508),(1815,572025879736918069),(1816,1044962114592628775),(1817,139102583545977),(1818,9297978738109106020405),(1819,9408915964910768808070),(1820,1580799754298769412),(1821,16644489269),(1822,1112516666678870180),(1823,1135007721545826428),(1824,604186074354943536044874989709),(1825,17614360195764928077432756408097587204),(1826,83017289097266),(1827,83017289097269),(1828,837766848812695697),(1829,9150661540731674001528),(1830,9445881522748867059900),(1831,596757225156310956348273868950),(1832,468430990323638319),(1833,8264961069979492081717),(1835,468427692258238472),(1836,4169450606598088532001),(1837,1148540514217672758),(1838,609138438938101360918879723692),(1839,9445881522749001294014),(1840,1117024664285020265),(1842,631419546256495266526410383522),(1843,436896997912920086),(1844,631419546256301607894142754978),(1845,8892407130847169839230),(1846,8892168410377017901201),(1847,9076870067984168173734),(1848,123155772080161),(1849,604186074354943536044875063464),(1850,5132071149981424160061995609325730),(1851,67102135271651103980306574),(1852,574474002033400409435856822470),(1853,262463237855265752722788368388),(1854,572019281593229374),(1855,1130507972356784167),(1856,32988905766931),(1857,824258247410106500),(1858,38387564205351728073662512),(1859,9408884439714383716527),(1861,122608365002807),(1862,9408884439714182652111),(1863,1148554810351706214),(1864,7932987261437885997188),(1865,2535581007851001123897026340339718),(1866,2576175536713622981926657091674158),(1867,163857),(1868,75264635327077459491618942),(1869,1130507972356915350),(1870,4169459613796068098093),(1871,1116978477548412981),(1872,1148554809681158351),(1873,9335174031760842088664),(1874,1842034377115516977),(1875,125355600846953),(1877,126459139006569),(1878,1035951067718557792),(1879,9261373541367915528358),(1880,1035926878462746676),(1881,1035927977974374454),(1882,2535563673064448460006931931856913),(1883,1026943868463816800),(1884,1035953269560516713),(1885,125355265302633),(1886,124809201172684),(1887,68723168157732),(1888,1080963974248079414),(1889,1080962874736451636),(1890,1783494179029368864),(1891,83021651173429),(1893,262473816140686350512724017158),(1894,139103254085660),(1895,139104865599608),(1896,1842008535035191302),(1897,16979877916),(1898,1819512527667970077),(1899,1148550411634647175),(1900,69827176570927),(1901,8191286718314249896081),(1902,8301967182756507205777),(1903,14647012048045118373892),(1904,1139536614974398628),(1905,74355690216362675144196128),(1906,860289795288826018),(1907,3557031941),(1908,69825498636320),(1909,136903627669652),(1910,16980230172),(1911,609133602681357510002217107588),(1912,5152356036069617329068758263267504),(1913,12080971831),(1915,1044962122512277637),(1916,136901277696052),(1917,544997684701659216),(1918,16979329052),(1919,69822218401793570960498740),(1920,125908712800453),(1921,70126220757662195010773079),(1922,139100435169308),(1923,468418896635412488),(1924,139646433460252),(1925,6509740040),(1926,1144053402029170709),(1927,9408915964911775596741),(1928,1148557009912471759),(1929,252559717245803276298761584644),(1930,139102045773845),(1932,131953475723316),(1933,139102046814260),(1934,68916446482411162749247630),(1935,1130534363857469609),(1936,51683154124822),(1937,69825095983126),(1938,92368641335345),(1939,37783470270965980770877486),(1940,9150404781666373705748),(1941,1139543212379906212),(1942,436896996302168093),(1943,1035907085978312785),(1944,57181114777617),(1945,1144032512986611838),(1947,1148553161286049955),(1948,77380661420846272550281435),(1949,14905478176593353826336),(1950,215426654481617591692678971396),(1951,139103254986848),(1952,1946337297),(1953,9408843898519966613556),(1954,1139528365549494324),(1955,3006759),(1956,3557007377),(1957,498194322785074921205992951625526486351942),(1958,810733704968315012),(1959,65894242622850078675615876),(1960,131956831748201),(1961,122601385541654),(1962,77380660763244850986926135),(1963,8781650092566125265031),(1964,16644374581),(1965,9187577559523090243800),(1967,1144038015041650814),(1969,1139548161188749475),(1970,98966516523133),(1971,802222928558244485493789605937),(1972,572010483016982557),(1973,69826370789398),(1974,76473561133181838802059428),(1975,1148557009375502524),(1976,495453140528062471),(1977,126457864577158),(1982,1108003716772913215),(1983,4990044759108075236517432364171344),(1985,1076479072627450006),(1988,105011749855285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc78d83651cbd 0x22840c9888b0e7a 0xb4e13782288327 0x21bc1738d8b1115) (w 0x25a20c9c1931146 0x224425f8f190b9e 0xb6a0c9c8a10326 0x191a16dc8a306a2)) (q (w 0x42c777434397ba 0x3d21edc3db0222 0x3d345fc458d801e 0x263608982ea8c8f) (w 0x36e20c9c19310dd 0x207a5a1c45708ba 0x22825b5c115021a 0x64e0c9889309d6))) (q (q (w 0x177c10f8f730aa1 0x177e26086bb0a36 0x36e24dac9b50db1 0x6442708cd709e2) (w 0x2dde46881928323 0x32456b86ef145d 0xdd41a483511146 0x64440c8b2302f2)) (q (w 0xb9c4458b770ff2 0x22540c986bb10de 0x64435289b48323 0x13c46d341918d76) (w 0x1b4a4dac18d15ce 0xbac2e78d1b0d4a 0x64c37b851d1352 0x6444da889c8da7)))) (q (q (q (w 0x227436988a31eca 0x20e20c8c1930322 0x193a369cd090d0e 0x193e34b82ef18ce) (w 0xb4a4dac5cf10dd 0xc0c33986710496 0x2b5e1dd8b0e85a7 0x2eaa5bbc1131115)) (q (w 0x21aa5d4c5e90b52 0x36e257cc6b715f2 0x18c50e4c358266 0x36e250ec59b0b3a) (w 0x135c3504c5d89d2 0x32e06380cb096a 0x134c6a680d10d41 0x1ac423a80cb0922))) (q (q (w 0x1d02065c5590d8a 0x180c6cd47418d8a 0x1d046dc8c8b9e02 0x356477b881f0196) (w 0x16ec2ac886f113a 0x1ac42d3883b1d62 0x179c4f64cc3964a 0x1ac46d185711142)) (q (w 0x16e4671c48719af 0x15642dd85a70b66 0x330e6618b251d62 0x228a52dca5b1cc9) (w 0x207c6dd8a5b1986 0x21bc44e8d591dee 0x16ec36285590d62 0x11d441d8eb1164a))))) (q (q (q (q (w 0x440654cc38b4e 0x1914110826a9a3f 0x3d0c2d28b0f0d42 0x58c0a683bb09ae) (w 0x58e1f486c508ea 0x124402184db10dd 0x347c0b1881f073e 0x156435884751076)) (q (w 0x58e2e0886e8087 0x36e4780840f0ae2 0x10e2ac86b10086 0x10c1da81631cf1) (w 0x1912021c55908ea 0x166c0ed84370a62 0x156436284a50b42 0x291c6dc41638b82))) (q (q (w 0xe45c682a707f2 0x18643ad859d0f4e 0xf5477d806f00d6 0x11342ae8cc3111a) (w 0x6dc1d180b9113a 0x121c2b885e709b6 0x11d436284bb076a 0x12f444981630216)) (q (w 0x10c6ac8ef7103e 0x21bc2e086b10ab2 0x15f42ae8ce28087 0x1b1452d88a30c92) (w 0x356477b881f08ea 0x10c35885bd1b76 0x335a0b1c83b0ab2 0x15740b180cb1e02)))) (q (q (q (w 0x228c3a086490afa 0x207c23a86c514b6 0x16f46dd8d591dee 0x20ec2ac80430d62) (w 0x2eb41e0404390de 0x6045da416398a6 0x44c36484ba894b 0x3dc2438f8294b7)) (q (w 0x296c44583511a5a 0x116c33686190866 0x228c5e187f9051e 0x13ac44981871532) (w 0x172c297838f08ea 0x1ac3b04a999986 0x61c4494b0f80de 0x61c50a8892975b))) (q (q (w 0x3b5c4f94a159126 0x28044494bb59aaa 0xb343c48df698a7 0xd244594cd7859e) (w 0x1fe47a080f702e2 0x20646dc8a2f085e 0x254c2a484ed09be 0x2274629889d0806)) (q (w 0x254c26f8b4292a7 0x253c4a24953942a 0x4041b2888a942b 0x10b42148a149687) (w 0x338e0c38eb4942b 0x1b4053802d0249 0x141c4c38ef8805b 0x12fc23a84b0814f)))))) (q (q (q (q (q (w 0x13947b24d1f8d76 0x34a60808ef89a4b 0x36e210ec61b0439 0x207a6a4c5290a5e) (w 0x1546a04d4d8216 0x2e463608b909aa3 0x1d026d1c6350a5a 0x107c1e847418b7a)) (q (w 0x107e284843f0e32 0x14e210cc18b0431 0x15a26d3c509087e 0x36ce0c3840d1bfa) (w 0x36ee2ac85c11ab1 0x1fca6f0c9530aa1 0x2cea3f9c4c9017e 0xb0c67a4df990ba))) (q (q (w 0x339e1dd8ce699eb 0x2a626fec18719f9 0x2b724b1c89d12c6 0x29543fc4a999372) (w 0x171c580889494ab 0x1bd444e886f0b9a 0x1bd44da8d1f0746 0x26d64da86f495bb)) (q (w 0x22745698d070325 0x1bd456e84ff136a 0x26d428f8754936b 0x2b4e0c9870f0dee) (w 0x214463484091365 0x20ec2b78ad3043e 0x26d43aa86a708ea 0x26ce38781930dee)))) (q (q (q (w 0x21bc17389831115 0x26cc47181930dba 0x2b4e27f89f09367 0x26d44d9874f1126) (w 0x2c060778d7e95bb 0xec0208bfd14a9 0x64c37b8db917f2 0x26cc3a78893030e)) (q (w 0x1a9c24880cf136a 0xfbc6b84a5588ea 0x35c252acadd14aa 0x29546bfcb0109fa) (w 0x64c37b8add1a0a 0x29564da89b30e9e 0x341442880c70711 0x34146bf4add9a3e))) (q (q (w 0x64c37b89f109fe 0x26d44d9874f1126 0x214408583889aff 0x352441d8d1f1a0a) (w 0x35fc0678491073e 0x295652a86a708ea 0x11d46bfc11119cd 0x397e3ae88189cab)) (q (w 0x1d3c4498e551602 0x13fc4d98a55136a 0x34145808f649367 0x36e24d9c1931366) (w 0x64c68f83b51a4a 0x29544d980cf1a92 0x397a4d9c4750d4e 0x13fc6a489b589ee))))) (q (q (q (q (w 0x224c28d8c5c94ab 0x353252ac4cf14aa 0x4d45a44c5d8222 0x32c422689629a4b) (w 0x228427c8f1b1032 0x172c77849638aba 0x353637b870f051e 0x17bc28182551ae9)) (q (w 0x238c6838d47187a 0x179c11d8d4d113a 0x1fe44b189ab13da 0x225c5e18da710de) (w 0x330c44c888d0086 0x254c1c789b3113e 0x62c59140439126 0x2dc147886e92c7))) (q (q (w 0x1fe401d804112c6 0x26ac1c78bc30742 0x225436e8a41113a 0x2eac6d98b8a92c7) (w 0x113444e8bdf112e 0x32c40bd8b51088a 0x228427c8f1b1032 0x2f0c6d387f912c6)) (q (w 0x22344a98043112a 0x26cc44f88931986 0xa645fd4043871e 0x26244bf82cd05a2) (w 0x14244a9c9870a06 0x17d4089888b130e 0x26ac4f680f70476 0x1ac425a88a1112a)))) (q (q (q (w 0x10c24886830d5a 0x11d444c888d1126 0x3d94450404394aa 0x10e02184ed09d6) (w 0xcc411dc95316ed 0x20644da89ab0a12 0x3dc27484f71126 0x1a0c35684b51142)) (q (w 0x295402183f9019e 0x10e23a8899111a 0x226444680f70475 0x225c6b7888a8477) (w 0x8ec25a86c50d92 0x14ec5db8b5109fe 0x5ec4d5831f0662 0x224c45088190dba))) (q (q (w 0x223427484f509ee 0x8ee1fc84751132 0xc7e4d98cf5113d 0x25e41308d4f0825) (w 0x36e2198c6dd0e3a 0x12cc1db841389ca 0x10c5808d490222 0x5c2c646838476)) (q (w 0x1b2418f888a8b1b 0x47c07b8475096a 0x20640bd804301b2 0xc7e11d8d490d06) (w 0x1a0e28a851b1b71 0x1fe451780970079 0x4840ba817700ce 0xf20bbc0d9023e))))))) (q (q (q (q (q (q (w 0x19c03887f9031e 0x32a201ec4350852 0xf409281750e06 0x5dc07b84b3086a) (w 0x10c6dc813d01b2 0x8ec18f88930d06 0xf618f889309be 0xf4021c4ed1031)) (q (w 0x224a01ec31f1126 0x5de01e84bd14f6 0x2c0440f81b5008d 0x44c4cd8b6f0102) (w 0xda211dc83b0432 0x5ac0b8843b0262 0x62c36484ab094e 0x19c057431f812e))) (q (q (w 0x3dc62e812100fa 0x311458143698316 0xedc40f807d006a 0x5ac25d812f0262) (w 0x20ec04b831f06d2 0x62c01e870f08ea 0x113444e843d0826 0x224c0bb844f0ff2)) (q (w 0x393a1b4c03d097a 0x12ae0ef85c51972 0x23c04b881f0782 0x1e40a146839076) (w 0x222c52d86830162 0x1d8459d80b90182 0x12c033806f051e 0x4943da886f01ee)))) (q (q (q (w 0x20640bd8b51023e 0x11d444c888d06d2 0x227421f8445087a 0x5dc22787f9089a) (w 0x50e01e84bd1126 0x37f40bbc22f06f1 0xda60c383511732 0x222a38ec18512a1)) (q (w 0x3dc2548a5b06d2 0x224c23a8899111a 0x30d2254c03d097a 0x25460b8816d012e) (w 0x2d3c44584870475 0x19c43789510692 0x1ac44687771032 0x1fe40c380270246))) (q (q (w 0x12f444984a90e3a 0x20640c58143007a 0x12f4449871d0ff2 0x305c29d423b807a) (w 0x36c29a876112a7 0x9c091806b0476 0x50c44c888d030e 0x8ee01e84bd1126)) (q (w 0x4de15281371691 0x4dc40f84ab10dd 0x216444b83b51b72 0x296c22681f3113a) (w 0x14c44583d507a6 0x1d8459d80490ad6 0x22644468c170f52 0x12a406c84751076))))) (q (q (q (q (w 0x45c08c85350176 0x12f444981430476 0xf425f889f1986 0x12f429d8892826f) (w 0x14c72b44ab807a 0x305c09b87610ff2 0x226444680df0956 0x45c08c85350176)) (q (w 0x12f444981430476 0xf425f889f1986 0xf5402989e6826f 0x1ed2255c44f1786) (w 0x254421f83491342 0x3941ea87750316 0x2264446800100a6 0x254640c80bb0232))) (q (q (w 0xe8c25d831f0825 0x279c1eb83d3087a 0x206425587f912a2 0x46408b8535026e) (w 0x22340a184a90476 0x224c661870f08ea 0xf425f889f097a 0x50e27b8818826f)) (q (w 0x4dc27a8c891141 0x224a09bc1370286 0xf425e814393e2 0x30e201ec13709fe) (w 0xae439d41378dde 0xae61178b988477 0x144a18fc9911ab9 0x312c52e44a98222)))) (q (q (q (w 0x144e13786448957 0x34da4a8c5b71981 0x258e2aa8ba3009e 0x26262ac85c114d5) (w 0x25d24c8c0e31931 0x8fc7724417882e 0xa44c543038606 0xb82014ca9101c6)) (q (w 0x77c4a4846b095e 0x2082257c6c70b8a 0x15f43b7497581c2 0x126c33d8dc48edf) (w 0x10c4610449b8942 0x1ec46e499b93e6 0x11fe23f89ba9367 0xb823b5c2dd0ed5))) (q (q (w 0x7940cb826f84de 0x4344f941978d8e 0x223c2ce82e10866 0x11e4350830d002e) (w 0x1acc3638559053a 0x26d4075876a936b 0x1564363847914be 0x3ac160476b8d66)) (q (w 0x7042b9824b136b 0xa742ac81e50452 0x26ee3b5801d0d66 0x1cbc2b986050a25) (w 0xb843508229057e 0xa7406380cd032e 0x10cc3b5801d0d66 0x15644dd859d111e)))))) (q (q (q (q (q (w 0x92c16040c78d8e 0x33635981c10ae6 0x3341148109032d 0x156400e876b018e) (w 0x1acc63e40c7853a 0x3c04702801a857f 0xb8418686a108ee 0xa742cc89f300c2)) (q (w 0x2fa415f82290d66 0x18c4363819d0ab2 0x15dc4d183868b33 0x70c4f587ce8ed7) (w 0x16642d081e90ed6 0x6742ac86b3018e 0x70c3b545998d8e 0x16742cd81e90712))) (q (q (w 0x67406386b30ab2 0x6a43f249bb8d8e 0x1dac517c1c313cf 0x12142bb4a558d66) (w 0xd8c35081c1019a 0x65c1708a0d0e5e 0x29540f4888f00c2 0x31c359829d0ab2)) (q (w 0x16644dd86c7033a 0x6ec50b40cd9376 0x1acc2ac80c70ed6 0x65c0098e82832f) (w 0xeec62740c7818e 0x33406381978d8e 0x69443040c78ab2 0x18341b182a8819b)))) (q (q (q (w 0x12161f4830d0c22 0x3db22ccc47b13dd 0x1acc0e18015073a 0x1dae07680468e5f) (w 0x31c2e085bf1109 0x223e084838890c3 0x7041ad82e100c2 0x28da4ddc29d0386)) (q (w 0x4241c4839f1af6 0xaec03089f307ca 0x15641b082e1057a 0x164c36385bf053a) (w 0x1acc06385bd019a 0xf9451b888e86c3 0xb8415e806113e6 0x164c36385bf053a))) (q (q (w 0x3341b089d50d66 0x205a15ec0c70b7a 0xaf41a488870622 0x17041b08a6513aa) (w 0xaf606385bd019a 0x205c1b0c9bb0e45 0x1c8e359829d02f2 0xdd466d836111bd)) (q (w 0x221c359829d0586 0x1bfa1b0c72300f6 0xdac17080f70f86 0x1ec44383610692) (w 0x17042df829d110a 0x16f406685930746 0xd8615e86c7018e 0x127c013806b1e79))))) (q (q (q (q (w 0xb8407b8123023e 0x221c1bc8ac30692 0xa7415588730e46 0x164c2e0807b0746) (w 0x1b1c06385bd019a 0x16fc4428361057a 0x170443b80c70b82 0x103c00a42bd818e)) (q (w 0xd8635981ff09a6 0xe6424289bb0af1 0x4346208a33136e 0x11d435083610712) (w 0x164c15e83bb076a 0x1acc14e85590d8e 0xaf606385bd019a 0x137427a85310551))) (q (q (w 0xd84297801e86c3 0x310451d84bb09ba 0x11d435082bd021a 0x1acc3638559053a) (w 0xdae12087e486c3 0xb04382840f12b5 0x121635981c303fe 0x28cc21b872d0a25)) (q (w 0x4540f484bb0b4a 0x3cc24244d38d8e 0x12141b0836a890b 0x1b1c23a86a109a6) (w 0x16f4359829d0ab2 0xb021b0c2bd018e 0xcf635981c1067a 0x8a472e81e504dd)))) (q (q (q (w 0x16f4066829d0d8e 0x1fc2137c2bd018e 0x3c941bd8aa502f2 0xdac37f893286d7) (w 0x1d642a3854b016e 0xd9431d85330e6e 0x92403b85791e02 0xc54125833b047e)) (q (w 0x70419e82c10552 0x310451d84dd04de 0x17042df85bd053a 0x3ac00b8011018e) (w 0x1b1c3598a570db6 0x2b42008c1090ab2 0xfbc322423f8de2 0x1bbc78742498552))) (q (q (w 0xe1c0f485a50492 0xcec125873903fe 0x85c10d81c10582 0x1acc14e85590d8e) (w 0xaf406385bd019a 0x28dc69c436b8022 0x170411482a907d2 0x156414e86a1019a)) (q (w 0x16fc2de86b30d8e 0x43c1f64485818e 0x191416082e10386 0x12141108307061a) (w 0x16f406685a5047e 0x1a8400882bd018e 0x1acc3638559053a 0xc1c51782c0861b)))))))) (q (q (q (q (q (q (q (w 0xc342c881e91cba 0xaf406385bd06d6 0x156414e86a10022 0x2fb2183c6b30d8e) (w 0x3974114863f09ea 0x1bac376833d00f6 0x31c2de80cd060e 0xa743508361057a)) (q (w 0x218435986c70ab2 0xd1c27b895a860f 0x1cbc7708544861b 0x1acc15d8579061a) (w 0xaee23b8f01019a 0xaec16081c31301 0x397413782290c7e 0x1acc14e85590d8e))) (q (q (w 0xaf406385bd019a 0x2fba15dc3070022 0x2b0c66d827904fa 0x2de4441881702f2) (w 0xcd42f388871b32 0x15641608579062a 0x1ec1cc82f30d66 0xc363638d3e85e7)) (q (w 0x70c16182f310ed 0xc341c583610b82 0x3341838011053a 0x331a179c0c70b7a) (w 0xc32183c6b30382 0xbca19ec64506c6 0x33415d886106b6 0xe6418380c70b7a)))) (q (q (q (w 0x88419e42f38ab2 0x9ba19ec0cd053a 0x7a42d2833d021e 0x1b1c17980f307ce) (w 0xaf406385bd019a 0xe6418383e50022 0x2d74289426f8ab2 0x25fc44342f38036)) (q (w 0x1ec43b43079112 0xbcc31d8885060e 0x1704359829d0692 0x169430c826f0b7a) (w 0xaf42ac86c703d2 0xc3406385bf06c2 0x2d7400d42bd853a 0xcdc15d42f38c76))) (q (q (w 0x7fc51b82c10c1e 0xaf44f380f30386 0x1acc14e855904de 0x4406385bf0b7a) (w 0x39c07689e68023 0x7a456782f0818f 0x7fe4f389eb0022 0x8a2137cf010ae1)) (q (w 0x136c74381b714fa 0xbc415dc6c70b82 0x18400886b11e02 0x7fc06684c303d2) (w 0x33a464242bd93ce 0x13141738f010bb6 0x7fc1dd8011057a 0x31fc44241ff93ce))))) (q (q (q (q (w 0x9be358826e857b 0x1632183c33f10ed 0x3212186c68b09ee 0xb841b182f10c22) (w 0x443638f01061a 0x7fc00d81e9019a 0xaea186c9e700c2 0x18418686b11e02)) (q (w 0xaee4f381e9019a 0x3c041378cf10bb5 0xbc2186c5bf0ab2 0x370219ec2e1053a) (w 0x263a1a3c4df09d2 0xdd4380825507fa 0xd865cd8b9d06f6 0x225444e8b751141))) (q (q (w 0x12163a78d0a86d7 0x134e34a86f11cc9 0x3dfa1dfc5bf077d 0x154c24f83a3078a) (w 0xf162b485630cf6 0x2f6426dc6b51075 0x136a26eca0f1422 0x1fa226dcbd9064a)) (q (w 0x4c00e807b16fa 0x16cc6d245138032 0x25922a2c1a50b72 0x822a3c8591492) (w 0x15a60bc854b89da 0x136c26e8375109e 0x4c00c851310d2 0x33322b8c349003a)))) (q (q (q (w 0x252c168802700aa 0x32822c6c1011b2a 0x45c1ba45918d62 0xb346fb82ce8b27) (w 0x18460e985888b4b 0x1a2e44d844712cd 0x1c163148b69173d 0xca41b982330df9)) (q (w 0x27b41fe87c68e47 0x137c27488748e5b 0x1ce6098816e8e5f 0x3320d2c1a51b49) (w 0x2bf406647c79d1e 0x1aae35580cc8fcb 0x3cfa430c6a31d45 0x170477b488f89d6))) (q (q (w 0x237e2928df09137 0xefa17dc57d05f5 0x1d0c36943bf8afa 0x26061538d248da7) (w 0x2a5a4dbc18f1db9 0x14b450a49bb8a42 0x28563648bcc93df 0x39e2389c0ef0e25)) (q (w 0x1b141ed4a17876a 0xb4e18182d287b7 0x2f9211fc695047d 0x3346624a2f8bb2) (w 0x1a363468e749467 0x1e6a51bc18b1485 0xe94733479b8b62 0x218e1a788629477)))))) (q (q (q (q (q (w 0x3d9a521cb4d1d89 0x30ec19c46518ca2 0x13e2d5804e8673 0x1122198cbaf0661) (w 0x2d341b044498302 0x258e2d5896286c3 0x7aa524c5b31239 0x2976336859d04ca)) (q (w 0x29ee3a386ef1e71 0x2ffa53ec3631635 0x1b0c53e4a978652 0x2bf62b8836294fb) (w 0x1a5451082650b39 0x16cc41342658d7e 0x5c00782ba9603 0xf942ac89eb106a))) (q (q (w 0x16ec49949eb87d2 0x1cdc0a0859c9607 0x544f341418d7e 0x34cc2ab86809693) (w 0x2d366b989ec8aaf 0x35ca4cfc217133d 0x14342858d991db2 0x8b42b14b5d8dba)) (q (w 0x26b413e8b9896df 0xbd41664b7786a2 0x14740a642f785ee 0x172468d4ba38d82) (w 0x2f362018ae4975f 0x1e525ecc6c9115d 0x10644bc4be5961e 0x36f41144bfb8836)))) (q (q (q (w 0x5ba610c69d0546 0x1c0c09781590606 0xbee17d88308e07 0x162261ac07b110d) (w 0xf4a61dc25904c2 0x29da0f9c3d503e6 0x310630c85871cfe 0x32d439b815d0bbd)) (q (w 0x2c2410f814d18ce 0x130428e87450d6e 0x11d43538ded0b8e 0x87e15582c305d6) (w 0x29c22efc9ef0aa1 0x87e4fd88b9043e 0x22e24f7ccbb15fd 0xe8c10e4a719012))) (q (q (w 0x16c465980f70966 0x2da622c8a106a2 0x19146d78a1d0822 0x34c434d83b51092) (w 0x63c26c84b50966 0x391443483db00ea 0x1924622891d0b8e 0x147c26086bb0526)) (q (w 0x24ec1a882e91142 0x221c17388b9043e 0x21262e78d1a8823 0x24cc20888b3101d) (w 0x87c49d83511092 0x221c17388b90d4e 0x10462768830843f 0x40417488a1194e))))) (q (q (q (q (w 0xb9c45c821f11e6 0x360c5a7421f910e 0x1d943ad8299017e 0xbc11b8c5f0f02) (w 0x2fe2aa8ddb1756 0x2e624bdc58112f5 0x83e109820f0696 0x2af2109c99b15a1)) (q (w 0x18bc57c4a1d9576 0x14ac39a4abd8e86 0x356c29d4ad18dde 0x2d846c34af98ec2) (w 0xa0473e8448988b 0x2d843ce812500da 0x2da476a87650ece 0x3f407c89ad1342))) (q (q (w 0x37f41b48319064e 0x39ea193c351030e 0x112616180050052 0x3f416180051a69) (w 0xeec73784ba989f 0x186462780230faa 0x184c05181cb09fe 0x20c41998b4b1866)) (q (w 0x24a41178351169e 0x228407b891d0d8a 0xda407e8449064e 0xb0c002892911e6) (w 0x2da41a88b4f1bfa 0x313e6c58187135a 0xc9e1618005064d 0x18a4221c4430a7d)))) (q (q (q (w 0x2f4c0ea878f0fce 0xccc17c8c330146 0x3f4224822f1342 0x2da4161800506d2) (w 0x37f41a88b4f135a 0x319e2be8327030e 0x2f4c3828d730df5 0x1c1636e897f0636)) (q (w 0xb0c002857d18ce 0x8bc1a889a116d2 0x319e6fe8187135a 0x2da416180050e09) (w 0x1c1611783511342 0x9fc1db893f100d 0x1f9c1fc86291b62 0x1e243c787ed0f2e))) (q (q (w 0x72c69a81d50046 0xbe461980a317a6 0x1c14627833309ce 0x225c413887d1696) (w 0x8bc4d08d8b11d2 0xda407e844901ee 0x26b45b482c3000a 0x61c6fe8351169e)) (q (w 0x2eaa17ccc67064e 0x140422143698b56 0x26e46cc44438a76 0x7dc3f344498bee) (w 0x1c1633d8f4a83ef 0x1bec44586db14ed 0xf4401583ff0206 0x1f8c3cb844507aa))))))) (q (q (q (q (q (q (w 0x13fc44688990fc2 0x141c45185010a0a 0x36f442c88948207 0x1d0c0e5889f05e2) (w 0x1a1434a8a211d36 0x222c1b28a770e6e 0x228c27f883b1512 0x9441d4889d0a0e)) (q (w 0x30821ffcaf501ee 0x2254170886f0d62 0x18642c48c810396 0x227441d825107fe) (w 0x228c36185b30752 0x308417843ff8a0e 0x72c44a82e10d62 0x186431b85891902))) (q (q (w 0x3dc2d986cd1076 0x222c361836515ea 0x141c45183a91512 0x18ac1f88e9a927f) (w 0xffc49f810314ee 0x2bd444580f706ca 0x22842d9889d1512 0x13fc1d484931e8a)) (q (w 0x40e28388a30a0a 0x1e5c587844507a9 0x40c38287e10fc6 0x226428385050a02) (w 0x30741d485b3111a 0x1ed43c5849a8207 0x40420b844507e3 0x24f4250846f0236)))) (q (q (q (w 0x16cc44688990206 0x18941f841038752 0x223444c872d0c72 0x11bc2498f451142) (w 0x16cc33d83a90b06 0x2c3c78383d48237 0x18ac3f087e30f2e 0x1e247aa8c9a87e3)) (q (w 0xf54015806b0ebe 0x1d1c1f8841b0cce 0x223444c811b1146 0x11c42378893113a) (w 0xea42c3858304ba 0x5f2015c5b30cf6 0x1b744c1411b84fe 0xffe13c8d9082fb))) (q (q (w 0x37744e584250885 0x22340c983ff030e 0x134502441b9132 0x752026c1010246) (w 0x9e43ca878b0752 0x22640268ddd06f2 0x2d640c983291116 0x404168888b0202)) (q (w 0x10a026c3751116 0x224c026804382f2 0xb6a026c9a90836 0x1ff440c42db9c4e) (w 0x4041a783b109da 0x13444682e71116 0xb6a20dc899112e 0x106c2e3804d0d4e))))) (q (q (q (q (w 0xdd2026c86f0986 0x37840c681751646 0x228c1a8898709fe 0x130c1738c4b1116) (w 0x173c3a781930d4e 0x39b2026c04d113a 0x134437418d851a 0x22442608190809b)) (q (w 0x1a945d74191809a 0x106e34489ee85b7 0x1d1424dc03d1145 0x13602688910322) (w 0x2eb20c8cc5d0969 0x1a242554705809a 0x2862255c04d1126 0x3dcc35283e50c6a))) (q (q (w 0x12ac2588c4b0782 0x3c35d81930dee 0x173c36987430e0a 0x224c29889ff113a) (w 0x1c1401e88a3009a 0x11d456e8bf88957 0x24fe2e78c4a8e0b 0x126a4dcc04d18a5)) (q (w 0x126e4dc889d127e 0x1a2425586bb0321 0x1340a141918936 0x50e437819109fe) (w 0x24fa0c8c9b91139 0x222c69188a30d4e 0x50c448804d1126 0x21bc17381930322)))) (q (q (q (w 0x64619589a68287 0x50a053c0a71145 0x3a2c55e449b897e 0x222c69188a310ce) (w 0x224c0c988911352 0x126c44e85c3009a 0x217462f44ab9372 0xf8c3c385ad0aaa)) (q (w 0x223444c87f518b2 0x61c64b85ad0aaa 0x1e1e02688930326 0x48a3fac5050a75) (w 0x150c60e893f961e 0xe543fa83e30f6a 0x226464b87870722 0x1344498187111a))) (q (q (w 0x225424d889111ae 0x2c6a24dc4ab112e 0x2b447808dbf1ea6 0x1e1e3a1883b19d6) (w 0xbac3c3834916b1 0x26e444e89a91116 0x64c46b80a71a52 0x126c255804d1126)) (q (w 0x29c25f8890814f 0x348c44840a78286 0x1adc35d888b1146 0x224c0c980a70d7a) (w 0x10346cc404d809a 0x50e3588c82814f 0xc120c9ceff1145 0x25c224dc8191646)))))) (q (q (q (q (q (w 0x322440c44ab8102 0x224c19f88a109da 0x22420c9c8a30326 0x64e4518193007a) (w 0x250429d836d1355 0x17a445046bd8a0e 0x227c4488f45078a 0x42415643c5809a)) (q (w 0xd8c7348a148f0f 0x20660ef81931076 0xde413082f517dd 0x9fc0c18951154a) (w 0x20641158cb90ff2 0x77c0c9870f1132 0x8e45f748198586 0x2a41bc826105ea))) (q (q (w 0x9fc0c18951154a 0x1cea054c45100e2 0xd9429882399d36 0x1a7c2c784ba84ff) (w 0x1b1c29882ad04fe 0x227440c819303be 0xab213fc113112a 0x9fc5b585671bde)) (q (w 0x226444e80a90ff2 0xb0c0ef81930e1e 0x13dc209427f912a 0x1cea17ac3490936) (w 0x228417a8413895e 0x36d442a8695076a 0x1b1c13f89e50c5e 0x358a13fc1df0326)))) (q (q (q (w 0xbd65b5881f054a 0x1d41068e6903e9 0x20ec17a81bd1972 0x33043fc8dbb0b82) (w 0x15746ce8d650c32 0x77c0c9870f04fe 0x7d60c983650afa 0x227c7618d691649)) (q (w 0x6dc106427f809a 0xa8c73487f91c92 0x186457b82f31982 0x27ac3588d9d106a) (w 0x15645978d650b82 0x1b1c2be883b0aba 0x77c13f81f50e1e 0x10f458a42f58326))) (q (q (w 0x2bdc02e8655041a 0x252441a88a70c32 0xa240ef86c70d3a 0x2d0c0d383c488a3) (w 0x18457b8d63041a 0x22443638835114e 0x2a43fc84510512 0x22542f488990e1e)) (q (w 0x3d1445082c305ea 0x9fc0fa804d113e 0x207a1e2c19303be 0x69c10680730f0e) (w 0x11441e285530ac6 0x22842f48cb90512 0x77c13f81f51e8a 0xbd444a80a90ff2))))) (q (q (q (q (w 0x227c16181930e1e 0x333a1e2c899009a 0x2f2411d85370882 0xe5419c84ff1862) (w 0x223444c8c5b06d6 0x17a4026889f0e1e 0x8ee4508895113a 0x8ec33d85531b6d)) (q (w 0xd8c73482e101ee 0x1b1c41d83c509a6 0x9fc0fa88911e8a 0x13444f819303be) (w 0x29021b5c89d05ea 0x2644f943c58cea 0x28842c7806104e6 0xf1411d4099847e))) (q (q (w 0x1b1c17080f70132 0x7d47a288a11122 0x2a43fc81df04fe 0x1c3c17a8895113a) (w 0x2264026889f0586 0x20ec1b1836b0412 0x18f413940998326 0xa8c10982290122)) (q (w 0xd8c04c86990d3a 0x9fc0fa86c71076 0x227405487f903be 0x64c38782f5112a) (w 0xdac10488990586 0x126c0428a788123 0x1e8c26383591b72 0x111c13c8215131e)))) (q (q (q (w 0x195432b843d0882 0x223444c86190c76 0x1d62042c22b0e1e 0x1b1c39d8d7d0a4a) (w 0x8241058091010a 0x2a43fc892706d6 0x22542f488990e1e 0x3d14450889d05ea)) (q (w 0x9fc0fa804d113e 0x266161819303be 0x20421484350161 0x2ba40308b2313e6) (w 0x26436d8e9b1e3e 0x8241058091010a 0x2a43fc892706d6 0x22542f488990e1e))) (q (q (w 0x3d14450889d05ea 0x9fc0fa804d113e 0xd94161819303be 0xd9420940858326) (w 0x2144f2862f0d2a 0x2102042c1930d8e 0x1d62048c2291442 0x21443740998dd2)) (q (w 0x2d741a6879a810b 0x22342768b23159a 0xf47a288a11122 0x227444b804d113e) (w 0x64e4718b528153 0x22440c980a91125 0x227c01e8f451142 0x348469740a9809a))))))))) (q (q (q (q (q (q (q (q (w 0xd4c75888d70e5a 0x226405189790e36 0x228436e8891111a 0x13444f803d1e8a) (w 0xac49e4193810a 0x26aa015c04d113e 0x235c396802b1d2a 0x192444688991d62)) (q (w 0x227c7a288a10a6e 0x189c01e8891009a 0x64c015c085112e 0x2242054c0850152) (w 0x224a01ec03d109a 0x14fa054c03d0152 0x7d6195819386c2 0x2840c5868302e1))) (q (q (w 0x228437f8b2310de 0x296c54e8b950996 0x223444c83650226 0x14ec27f80a91146) (w 0x38643fc8a01113a 0x224429f843f088a 0x40a104c893030e 0x227c44982091402)) (q (w 0x40e0428897009a 0x306c79340438086 0x1bfc38082790cea 0x10946ea420986f6) (w 0x365a105c279131e 0x82c32d8657088e 0x19d436f86f91836 0x84e44c8bee8417)))) (q (q (q (w 0x30ec46b88091121 0x2e6c5ce82c30426 0x40c27588a10086 0x21444b85b30152) (w 0x2242109c04d113e 0x8ee1d188d716e2 0x9e432887a91485 0x1bec2f7821306f2)) (q (w 0x223444c82090416 0x10c5cd8b9d0a6e 0x225c2d984eb1142 0x13fc11d804d113e) (w 0x2a445186c30206 0x95c2c44209810a 0x2e9c2a3420b84a6 0x333a109c5b30aaa))) (q (q (w 0x17ec5c68c310832 0x10943f382130fbe 0x290c3d48b9d1736 0x10943e883d90b66) (w 0x2e7429b888d1132 0x84e026889f1736 0x8fe61d820b06f1 0x13444f85b30426)) (q (w 0x13ac45080430412 0x40c27f823b112e 0x21405488a30d86 0x82640481028087) (w 0x3dc5a18c4118c1 0xea449e8aef0cf6 0x227c04288970b66 0x72c11c4213809a))))) (q (q (q (q (w 0x1b0c2c185870c32 0x2a410988a28473 0x149410488910086 0x10e08180a91146) (w 0x21444b82fd1121 0x2c8a054c04308ea 0x179c3fc86fd0e26 0x6f41cf857900e2)) (q (w 0x379433a889503e6 0x1a6c34482c315c6 0x1d7c3c488d71d62 0x2234011875b0f4e) (w 0x11b457a80ff183a 0x3d144508085112e 0x11d4448804d113e 0x40e02682f10086))) (q (q (w 0x1e6c4bf802b1139 0xb8415683491146 0x225c054869f0d22 0x227c7a288a1010a) (w 0x10c23a8891009a 0xe7c0fe85768057 0x207c44a8103037a 0xac0e581dd150a)) (q (w 0x1a24042889710de 0x11d444884790d36 0x72c570402b8086 0x228c27f82ad14ee) (w 0x2bd407b803d127a 0x21444b85b30752 0x2244236869f0d2e 0xac449804308ea)))) (q (q (q (w 0x1bea015c04d113e 0x1d9201ec53907fa 0x14040fa4043869e 0x2a60c081f4810b) (w 0xbb2081cc7b0451 0x38a2015c04d0056 0x156434286f31b7a 0x12742238cce809b)) (q (w 0x1b7c3e1865b1a76 0x28b42f8827d0cee 0x17bc72c86fc83fb 0xfbc09b4209888e) (w 0x84e54f8ed4826f 0x239a11dc4350bd9 0x3ac5e5427f8b72 0xbb607c8b2885c3))) (q (q (w 0xafe2ac85bd057d 0x1b9414c83550601 0x22b4691891285e3 0xbf62728bc685eb) (w 0x43c3e94355812e 0x14cc5e343598142 0x362c456436189ca 0x148c5e3436386b2)) (q (w 0x44462a436b8a32 0x14bc2948bc6878b 0x104e691891087b3 0x23dc1ec8d8b11cd) (w 0xf140b5445186d6 0x20c0c583d902a2 0x22b21e2c09500fa 0xd6417a446d9a46)))))) (q (q (q (q (q (w 0x2f1c47b816b1592 0x139427681511222 0x1f4041818b09f2 0x5461e288e7012a) (w 0x62c13383630ef1 0x23dc48988e700fa 0x164576846c84cf 0x99c05a40598156)) (q (w 0x25427c891100b2 0xd8448983c511ce 0x10ac21b836b11ee 0x20c0c584e5178e) (w 0x13e4209405982a2 0x1643e980a1115a 0xd841b5891311ee 0x20c1e288e702a2))) (q (q (w 0x14cc0b7405980fa 0x26045f040ab9b86 0xd6c4568d2311ce 0x4c4429873902d6) (w 0x214c1ad846c82a3 0x5a41ac846c84cf 0x5441ec88e704ce 0x244447b80ab1226)) (q (w 0x8a409884f909da 0x1f4040885300b2 0x62c2728bc7012e 0x32cc45640598106) (w 0xd8407b83591226 0x20c0c5816f02d2 0x23c078802b029e 0x1f402c80e90fa6)))) (q (q (q (w 0x1144723816a8157 0xac0a780830316 0x3a43e9808f01e2 0x244c1a4807d00b2) (w 0x2ac1ad88ad1b86 0x2f8a02cc08110a6 0xbf2055c98f04f2 0x2f1a0a7c09709ee)) (q (w 0x133c05984030856 0x3a442981590606 0x1640c5814f02d6 0x116470f414f825e) (w 0x54478588f682a3 0x1c0c05680b300ce 0x53c07b816502ce 0x53e02c818b10a6))) (q (q (w 0x62c304835502dd 0x2a2c1a8891309ee 0x25c291816e82a3 0x22b40a888f71c3e) (w 0x53c097818b0212 0x133c27b8bc682a3 0x4bc0b4809702da 0x53e0a781510316)) (q (w 0x4bc0a780e902b1 0x23620a7c0590316 0x14b45ab40d381a6 0x3bc07489e682a3) (w 0x59e32f8e7282b3 0x98a0b4c8c71151 0x96c31381cd13c6 0xa459d425b86ae))))) (q (q (q (q (w 0x99e18e8b8084c7 0x390a17aceaf0e75 0xa4c4ac82cf04b2 0xc0e03d893285fb) (w 0x45608a810d13cd 0xad21aac40f0c2d 0xcb46cc8359846e 0xd8e03d88e886c3)) (q (w 0x239a1b5c07b11c9 0xba443843c580f6 0x104e36e8abe87b3 0x15cc45c85e71b91) (w 0x156435281b714d6 0x10ae174802b0b7e 0x176c2b983990c29 0x10de2df85590d4a))) (q (q (w 0x1a947138a011155 0x1d52228c8b50b7e 0x11b62288d0b09be 0x1b7423686cf04dd) (w 0x22ec174802b1172 0x1674567843308a2 0x156435c85bf03e2 0x11b6207826e88a3)) (q (w 0x35640d480cb1b5a 0x10cc228833f1152 0x1ae40f88acf0b3a 0xba441f85bf0ab2) (w 0x10da228c89b116a 0x1a9422885730e12 0x10ac68585bf0ab2 0x11dc5af86a08857)))) (q (q (q (w 0x15cc13781a7009a 0xc94435865d0c62 0x1d243a788b91156 0x1ae4174802b0856) (w 0x20fc2df85590d4a 0x71421b404d9a16 0xeec1438ce68857 0x1360268870850f)) (q (w 0x22a41ecc3d9067d 0x22aa21bc04d097e 0x1b5c02644518986 0x1146228804c8937) (w 0x179c45c8dc90055 0xbcc1848ad0898f 0x6c5a988bb1cca 0x7c45678e0f0866))) (q (q (w 0x1d8c2b98399036e 0x22a424d82e9098e 0x20fc35286b9097e 0x186421b88b9009a) (w 0x16fc2ac845110d6 0x28fc52b404d90e2 0x4245d2848b0902 0x15cc3398bc10802)) (q (w 0xb9c0b386310d72 0x16fc2ac886b0022 0x11fc00f41f18d4a 0xc241cf83868613) (w 0x7c430286030452 0x18c45f486a50d72 0x7c62df855910d6 0x7a464780611dc5))))))) (q (q (q (q (q (q (w 0x61c19286b903e2 0x7c636b80110056 0x176c2f384130019 0x156441c81f1190a) (w 0x20820f8c0110056 0x2d4c4de80ad0316 0x119c0cb8af700ba 0x2f040d3800d0802)) (q (w 0x1d8c2b986731c82 0xb541148acf0c0a 0x7c414882a50546 0x186429b86b90dae) (w 0x59c3188be91072 0x16fc2ac886b05ce 0x176008802b0d4a 0x1ae402e84bf0339))) (q (q (w 0xaa202ec9fb0b7e 0x11f456f84b509ae 0x65c7488bc1054a 0x86c0068b5310ee) (w 0x15cc4e8819f008a 0xb9c685865d0ec6 0x1ae441c89fb00ba 0x21ac30c80110d4a)) (q (w 0x321202ec5bf0ab2 0x15644ec839f081e 0x7c602e81678b7e 0x21cc15880dd0af5) (w 0xa44184c3250aba 0x7a464780611ac6 0x295c11589e70092 0x1a9435c81f10856)))) (q (q (q (w 0x1ca4008802b05ce 0x16fc2ac886b0e42 0x14dc02e8d0b0eaa 0x295c0b389e6881f) (w 0x104e2ac86a50d72 0x103e173840f110d 0x1bbc750830d003d 0x1a9435c8a570492)) (q (w 0x10ac10d82170ab2 0xc24443430d8022 0x7fc1f482f30522 0x12464783b9141a) (w 0x85c115830d13ce 0x1a9435c82e70856 0x156443580110056 0x126207805d0b7e))) (q (q (w 0x119202ec61513a1 0x7c402441ff885a 0x7c617388768093 0x191410b870913a1) (w 0x12fc37a8475142e 0x16fc00882e70d4a 0xcfc0f842f38ab2 0xbca0f8c0110092)) (q (w 0x156443581f1102a 0x66c02680490b7e 0x2b7a024c04d0092 0x65c5e082a508fa) (w 0x12da0cbc5bf0ab2 0x130443c419b85ba 0x91c21381c483e3 0xbce2ed8011190a))))) (q (q (q (q (w 0x1664506821700b9 0xed425680150e4a 0x342c16b82dd159e 0x16fc2ac86a50d72) (w 0x7c46c481150022 0x156435c8115073a 0x1d5208ac2f30b7e 0xb54780859909b2)) (q (w 0x45417986a51a16 0x166c1da8c630b3a 0x7c42ac85bf0d72 0x2d043908a0c85ab) (w 0x15cc4e88197042e 0x442df85590d4a 0x85c50641979a16 0x1d2c713805d04da))) (q (q (w 0x3e0c0cb840b10f2 0x45416a81f11a16 0x156435286b905e6 0x13402480110b7e) (w 0x9246478412822b 0x65e10b821b141a 0x1564352874b00ba 0x7c668580110b7e)) (q (w 0x926472833f0ea9 0x27420f8c40b03e1 0x9243a581f1032e 0x16fc68585590d4a) (w 0x1d1443c41978022 0x7120cbcd0b032e 0x44642824702ce 0x1d2c47241c58bb6)))) (q (q (q (w 0xaa420941f1867e 0xf941f7805d0436 0x166c63181e913e6 0x7c40e281970b3a) (w 0x156435286b91a16 0x21e2008c0110b7e 0x46008805d8986 0x420cbc21f1205)) (q (w 0x460268049022a 0x45637984d115bd 0x4402e8f5b10f1 0x13417380490d4a) (w 0x4463788ac8023 0x22d445c82e90056 0x38c0d6404985ce 0xba419f404d8b6e))) (q (q (w 0x6b625f88a880bb 0x126173804900ba 0xb9c02ecaaf1155 0x22ec71788b8838b) (w 0x1a9c67c8e270e96 0x1240e282e90056 0x171c17388ad116a 0x101c0ff40498022)) (q (w 0x7fe0248870838b 0xaa123c3290849 0x13ac10f424985ca 0xaa60248882843f) (w 0xb6416acc6f110d 0x124008887b10ee 0x7fc172802b0552 0x26346798aa085af)))))) (q (q (q (q (q (w 0x12fc17280490d72 0xb5e0ff82d708ea 0x12400882d510f5 0xb5c172802b0552) (w 0x17a44ee404983fe 0x22ac173887883ff 0x170c3a7896a8553 0x35f216ac6b90092)) (q (w 0xb5e41c862f0d2a 0x3b2a16ac2d50551 0xb76192837506a6 0x3743b382271421) (w 0x61c3d282dd01c6 0x3e2455e42dd9246 0x170c16e82f39176 0x22b445880050092))) (q (q (w 0xba401582d50022 0x1b74179430990e2 0xb5402485c30612 0xbce43882e90056) (w 0x13fc074875d1035 0x20fc1ed8bf90fd6 0x832184c4751afe 0x1fec044828f00ea)) (q (w 0x14fc27f844f1a3e 0x12fc18484270a76 0x61c35382f31152 0xb5402485c310e2) (w 0xf6445c42f38022 0x22e443081ad05e6 0xb9c0d6c04905e6 0x1ae4044819a85e7)))) (q (q (q (w 0x3422044c1ad05aa 0x66e02486a7097e 0x6b417982e5060d 0x66e179819b110e) (w 0x342425f82f310ed 0x2af2183c0490d4e 0xb5402485c306ca 0xb7443d4309835a)) (q (w 0xbcc008887f10e6 0x66c18382dd8dba 0xb540d682e50056 0xc1e17988888337) (w 0x11aa0cdc3090336 0xe22184c631076a 0x1d7440b80a101de 0x214425b8c0909fe))) (q (q (w 0x2b5c18481130946 0x1a9c25f84750112 0x170c00886b9106e 0x21dc0d682d50092) (w 0xbcc443401185e6 0xb74024819b0e92 0x6b412482d50022 0x1240cd8743060e)) (q (w 0x12655288108023 0x7d2044c2e90055 0x92c30b419b8baa 0x7d615089b4835b) (w 0xba401589fd0021 0x61c1928a348493 0xb5603381228497 0x92c16781cb041a))))) (q (q (q (q (w 0xac19f82931276 0x1404790424b85d2 0x137c2b78c0885bb 0xed42978d1e85e7) (w 0x1d542718c09060f 0x120c24786a705e6 0x31bc49d42f3890e 0xc36174802b067e)) (q (w 0x255219fc5e914c5 0xe7649d87550656 0x23d4186c30d1111 0xbce49a891305e6) (w 0x7e41ce80b10091 0x191456784391112 0x85c1218c4d141a 0x15cc384824d0c2a))) (q (q (w 0xbcc2ac85bf077e 0x24d420486a7001a 0x7e62e388888093 0x1a9c02482f399f2) (w 0x9244444049890e 0x1243248d0914d2 0x15ca024c4870d4e 0x342ac83bf0cba)) (q (w 0x1db2124c5c30d4e 0x1bfc2fb85f50dbe 0xc9416180051b92 0xf3e1a783ce877f) (w 0x20cc2448415077d 0xba4015818701c2 0x9244898bf91112 0x3d6c684890514d2)))) (q (q (q (w 0x1a9c49680110c92 0x1242478483090e 0x1bdc50487548493 0xefc786893a877f) (w 0xbcc53782490092 0x2222024c6a7090e 0x4040c3800d0496 0x1ae44b589050022)) (q (w 0x9262e186f511ea 0x1242ed830d1225 0x9261248935001a 0x92447a81f90de9) (w 0x92625f8e5483f3 0x1f64074875d1065 0x13fc2a089050492 0x176c353886d0e0a))) (q (q (w 0x12477581f9001a 0x1d744824249897e 0xbce42884ff0a82 0x20cc17980f7195d) (w 0x924079802b01de 0x9260fc80491dd6 0x24142b784df1ebd 0x92623a84bf0492)) (q (w 0x24d42f4839d0e01 0x1d2c49d86a71eb6 0x1242ed891303f2 0x171c1254049801a) (w 0x440808187001a 0x92447a8049120a 0x1b5c0fc40499112 0x12245fc40498092)))))))) (q (q (q (q (q (q (w 0xd3c51882ce83f3 0x40416180051ac2 0x38c06e8293030e 0x2db2124c0110afa) (w 0x92465b424b812e 0xffa124c0110202 0x142218425069e 0x61c01f81870586)) (q (w 0x926124808885e7 0x2e742f485ef0155 0xf6a186c27d0e02 0x32b4258439d8a62) (w 0xa9c56f43bf86a2 0x18ec66f42a78dda 0x18ec2148b3487b3 0x2ef42af81fe87d3))) (q (q (w 0x18ec0fc43ff8bd2 0x7e634e869f18c6 0x51a203c14f13cd 0x287c2ed4147824e) (w 0x104e2958866881f 0x5ba213c4f91041 0x20f20b7c09506ce 0x5bc215c37f14ca)) (q (w 0x10aa073c0e7025e 0x5be377813319ee 0x1f92215c0151e9d 0xe243f787e9144e) (w 0x374c44344378746 0x21fc79d88828873 0xd7c182881688a3 0x4416184678872)))) (q (q (q (w 0x1d1427682e908ff 0x18ec233448189d6 0x5aa241c0110586 0x15241f4842f00be) (w 0x230c1ec8f570616 0x120c35c83b908fe 0x15b434c8a448617 0x65c35c89bb0e62)) (q (w 0xba42418cf90a6e 0x342c2cf89e701e6 0xb0c23386a91eb6 0xc2c29182e90022) (w 0x13b427484df05d2 0x1204685859f09d6 0xee600d8b488617 0x1204685859f0616))) (q (q (w 0x13a426f86a91eb6 0xc2c52888788617 0xadc08a43d985d2 0xfd4641826f0452) (w 0x170c35486330cba 0x26aa08ac2bf0ab2 0x11fa15bc8870872 0xf644308d090e86)) (q (w 0xf6601582e90d52 0xed429d84ff1a3d 0x61c09f88771b82 0x1242e182e90022) (w 0xfa63548d090e86 0x10a410b835514b9 0x7ae318859b03d6 0xb045fc804502ad))))) (q (q (q (q (w 0xc540f5869d0d36 0xfa40cb8d4b1356 0x4416182e90616 0x1d0c02486b90b86) (w 0x4520f5c6a91a12 0x7ac43c8c910c62 0xc2c17486a91a12 0x1d547508f00822b)) (q (w 0x15642df8d0b13a6 0xb047128a6483d7 0x1a6c5fc8157008a 0x7e431d8c630d2a) (w 0x1aa435c8cf90eaa 0x1b54022c0cd01e2 0x1aa40f5859f0772 0x3c427284f7022a))) (q (q (w 0x2b220fcc30b09f2 0x15b4160815302aa 0x1ae471286970d32 0x7ac2cf83b9008a) (w 0x139427b80f1022a 0x54e18586a909f2 0x253c34c856d0581 0x299429981558e62)) (q (w 0x11406686b902a6 0x167c1dc81f90c76 0x13dc078811503d6 0xc2c35484f909ca) (w 0x21dc4268878808b 0xee40228049060e 0x13dc08a81eb0b3e 0xf6427c80f109ca)))) (q (q (q (w 0xac17486a90616 0x45600f83b8808b 0x2b920a9c7710119 0x259a0f5c4e11a62) (w 0x156420741f98dc6 0x66409142e98b7e 0x1dda0ccc59b0d36 0x1433f829b020a)) (q (w 0x130c56241058586 0x10aa185c0450056 0x13e444343b98036 0x15f4003893e87b3) (w 0xc2c0c382c3000a 0x1ed43c580110202 0x21fc00882c3000a 0x40451d8c970a6a))) (q (q (w 0x21dc18581870022 0x1160448045097e 0xc2e129825d1a8d 0xb64008895f084d) (w 0x16421f4c0450556 0x2fb2207c4770dd6 0x9ac207826f0c1a 0xa9e23c82a684d7)) (q (w 0x103e27384fb0229 0x1141558ef30021 0x2d3c07e8d348857 0x12fc1f4442f9966) (w 0x2784185842e87d3 0x33e42e382ea8617 0x11415580110586 0x452217c3e90d46)))))) (q (q (q (w 0xc2a233c4e309ea 0xb0c00285b71dce 0x15f44af882d06a2 0x10bc39e8049030e) (w 0x1141f4886109f2 0x257c766430b8022 0x44185842f0e96 0x285c233430b808a)) (q (w 0x11d42ac85bf08ff 0x10bc3a581f111ee 0xfa443080450556 0x444af804483e3) (w 0x120427c88248903 0x88400b826a8907 0x1564136864513e6 0x78415387e884d7))) (q (w 0x9ac31f8e110452 0xb6400882c30d72 0x218406680450556 0x26242df855907d2) (w 0x26b9136 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17282053283485685419283147776415940627),(2,1491011),(3,1324114371378864147),(5,2292174748450272631196984434376710),(6,17047003262),(8,16711999542),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(18,270233571774644229),(19,2147663877),(20,30240126795781),(21,1474612),(22,360305563516649477),(26,7674638256168252850309),(28,1040433780048076967),(30,563017030140936269),(31,68723436609568),(33,14352044305545041469484),(34,16711999540),(36,139654688727166),(38,508966138299195397),(39,4464575992131244785671),(44,1026907036435193956),(46,131956429209654),(50,7305658333200229924999),(52,17593662578695),(61,16979533911),(66,309514329777743953540046651421),(68,16711491636),(69,3691249671),(72,5172618633494152180603390147264674),(73,53330475188253),(76,9482775009797043257568),(77,837764099563708551),(80,12282208403),(81,8523726907),(82,77380661380308926557970608),(83,572025876179689504),(84,4612122917074501124125),(85,18112881625602677411431079099358388268),(94,2292174748450272631196984434417670),(95,144297005627761386033050434917945397387270),(98,459414994439020564),(99,1080963426908545158),(100,9445881507353825247377),(101,571997517233665424536315781252),(102,1966243),(103,1098997070428741780),(105,16644776003),(106,436896996301971476),(115,631416522096983577911708770449),(129,4219201764453317869295736454258824),(130,26296165952681512649531396),(131,25994340335139282386731012),(138,131956026753228),(141,68727060275217),(149,4685932413567103328260),(155,77380661402831324217852123),(159,8560329651540653170743),(160,5192928279894509769247105644683286),(161,1085497268072390820),(163,698090929738981388),(166,9076798002144061571207),(167,1026907036569444452),(168,9408956492909435781240),(169,1765453937969848326),(170,348491517859483579957110046452013369565332),(171,1121515068565520532),(172,131951932645510),(173,8560329707622524969126),(175,68727060406301),(176,77078319244940828349309135),(177,631423777459952433327488295118),(179,9298280541413728624773),(180,7896026165962896482324),(183,42373828151974209794460550657968603281),(187,34088954470432),(190,69827377872951),(191,6509797393),(198,1085469776657268881),(200,68727060865053),(201,37782510936674313209085984),(202,2150098844208105591415719610859524),(203,138555176222816),(204,4990062092083231698629749809348616),(205,37782510882624520207990813),(206,1108013067185864867),(210,89618654216292),(212,80273342496881),(213,3984965149814423920645),(214,1135037413527748797),(215,1315079681447600132),(216,1315106069726666756),(226,1080995317242536077),(227,5172633490890096238072543470485671),(228,1026919682631049348),(233,1324087980348203014),(234,1324114368627269638),(243,75264192600716641195188359),(245,633893310161429825373307281541),(246,1035923583082487942),(247,1035927981531652230),(248,1139547610425360480),(249,11953958589105315053572),(250,1098981675319459987),(251,13540410107939457957927),(252,2576170584953502769928000296812610),(254,20937876514619370707108845135157633046),(255,4612194982366663901220),(256,53330944720905),(260,4612235519711314026529),(261,468430990793383983),(263,297270014690721814),(264,16979918935),(265,262463237855234219829553676294),(266,1806001728584532012),(268,67103315912816914985099409),(270,4685981958661636407358),(271,16711950460),(273,572019281995743291),(275,1819524075560099884),(276,102266259734690),(284,5172564151739347282571593406758982),(285,15436669071),(287,468430990793367584),(288,968354193227153521),(291,15089999660526044921902),(292,1121523312150454359),(293,62568405198181712555810952),(294,138554573168781),(301,4685941425712012869679),(303,136905774579798),(305,14647012062340917231639),(306,631425288912419899384035377314),(307,8389091381),(308,9408970012502665863330),(309,628950013702618840971316215977),(311,8707908163813708087502),(312,218262923657225),(317,14905446627756126642193),(319,1026938370905677910),(323,40878466961410820707946165641032302727),(340,136904230830134),(342,1148518522240155798),(347,138549740667007),(348,262463237892195274617109348374),(349,42374010715946587046437488984683856004),(350,136355549347945),(351,1085494519158710445),(354,609136020754362200886062203014),(361,77380144830929270763659426),(362,9194176534),(363,9445881520549642690750),(365,1121528813736173783),(366,53332421566486),(367,572025879736582199),(368,1135006621899997308),(372,9187577554025397723300),(374,17614360195764928077450771906454282244),(375,1130525566757953671),(376,571990141984759834),(377,37783101304552712722374700),(378,631423777755140872551546732710),(379,33539064520726),(380,572015433638223927),(381,5755942663878540451868),(382,17614360195764928077464281604348329988),(383,468430992873742368),(385,1080932088410931287),(386,4161241117),(387,136904701567183),(388,8892375605649576943782),(389,139104932913253),(390,309519165886864292477237952561),(391,1148557009711145135),(392,8389115933),(399,631424986791600399434116333730),(403,572015433302335517),(408,314474552378742799696000467005),(409,307041168527758110209454997532),(412,34156065568772145859969028),(414,74962477469975819721162902),(415,563012082808430660),(417,5152328798668263857952305454391436),(418,139654083887201),(419,15101182120),(426,138554371768492),(428,490925348289355796),(429,105015642783906),(430,6979977283),(431,139650191917119),(432,572025875709927444),(433,1139537163924217958),(436,544994935452770372),(437,1139533865389334624),(443,3837386693622570016800),(446,80273342496835),(447,9408654724793481052317),(451,887298196832829572),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(459,1459221259950268420),(462,9408879927867479441540),(464,125358017388676),(472,56630687752199),(473,98531291680774055686422596),(476,981900731069595794),(478,126458200178887),(479,609131789255712101702833127479),(480,126457663250566),(481,126458200121478),(482,1139536064412590180),(486,77077913146324988097437841),(487,33853833942710259699515408),(492,11275575420),(493,8523395679932774629508),(496,1157564758855778429),(497,15053020595190753755202),(499,923326993851793540),(500,139104932913369),(501,1040455223880638614),(502,932334193106534532),(504,171520924371703915136817448353763143565330),(505,986377388634980484),(506,129757943210147),(507,119860593524899),(511,563012082808430652),(515,72543961599320227121758308),(518,7315234848),(519,139104328728733),(520,138553565610012),(521,9408961006405741666401),(523,468430991934496847),(525,74357977846845786507894990),(527,4686022491057880162372),(528,38387453479846891496267846),(530,1842030525603495980),(531,139102582915100),(533,16711999656),(535,140754468937959),(539,4706091024053079385222146354610231),(540,138549740666941),(545,123314603042287726832926752),(548,4686036001857030864941),(552,14906050167830890340384),(553,14905478176593018093597),(563,16980508878),(564,131956429430928),(565,1071984270166769830),(566,8560320698775345152205),(569,1751949738842415122),(575,626470203987909002823904977106),(576,16711999517),(577,1139547610426409060),(578,9187564043226515775704),(580,13825712261),(582,32040297747422117519310892),(586,69825901289527),(594,103910358892573),(596,9076798001593970188423),(597,72845455256526777952116878),(599,72846562322414615743881385),(601,999917878962077846),(604,32988906012701),(617,77078282310919730769502370),(618,77380144857966262831538351),(621,10939768893),(622,89618587066430),(631,7181353014),(638,138553499181212),(649,140204712419449),(666,6510190624),(673,1842020080779714564),(674,89618654371945),(675,7423673912400549873440004898406470),(677,1013390189500858396),(678,1002768005627685544232784904196),(679,32040297616812779986280454),(683,2474706541639984282934696663859250),(685,122604070322231),(690,18611342091828325623268568281328533508),(691,1040449722765156487),(692,1013390189500858401),(693,2617507847),(695,8523409190731657134287),(696,140200551669881),(698,1062977070777794724),(709,122609573044256),(710,391847256132943900),(712,9224480049372071608498),(713,34088887181333),(714,5192928265382676990855906528378902),(715,8301953676907440742550),(719,125358822563987),(721,9408979020803177095330),(722,10847144912743133528070),(744,139103723774005),(745,62128917274711),(746,8389353532),(751,633902377437149884406499500192),(752,8560329651539981877303),(753,508967238012370989),(754,554003234286264358),(757,279807395833728110513388732462),(761,4649047937567345532983),(765,13429734148748914294828),(766,13429788193594314162220),(767,9445881440825787473975),(776,727941992397229680522726588422),(777,69825297080375),(778,1135039063399170220),(779,1135037413527748780),(783,4169432591651031146543),(788,13503521126143398363185),(789,13503584177088541343790),(790,13503584176538181550126),(796,4685941425714160517175),(801,633902377990552206066352316566),(803,604183655912922902744521695364),(807,5172635970095348083144870864814295),(817,3837386691975785865248),(818,20856405592772658119983110),(819,468430992672677956),(820,1031446924644434117),(823,77380144848943670346965168),(837,18777495633400469678147806670021476400),(838,626473528865958842727098843298),(853,139103590449315),(862,69827377766487),(869,68723637919792),(872,3173137251242355195924),(873,1148554810352263384),(883,105009199374389),(890,140754200363223),(898,616567892451831084769938260100),(901,9445881516149313994914),(902,553977392339886100),(904,69825901322327),(906,495453140528324615),(910,6509740049),(913,68727664525357),(914,77682892848727232232439986),(918,572025879132741702),(919,136354543026296),(923,1153061708313116862),(928,1085494519158989007),(934,77077913371531361771659426),(939,4169432591651232735311),(941,1751936540138848260),(942,6510329885),(944,1787965337157812228),(946,1751958533056086060),(947,1823994134176776196),(948,1842008532686258180),(949,59244043621148172366184581),(951,2555860939762476901350322098241602),(953,3350799),(954,3252501),(955,19949194611137382822494212),(957,131948576833633),(958,3219739),(959,3350811),(961,3252517),(965,3252519),(967,3350823),(968,1769972931565568044),(969,14352044320389790793794),(970,1783483730447679532),(971,14499618272979467206722),(972,1819512527466643500),(976,8191322747111268819079),(978,5838733319),(980,3252549),(981,3318085),(982,1463717712080592900),(984,14794766178158820032578),(985,14942340130748496445506),(986,14610298737421724516418),(987,1801492083522560018),(988,1837518131762454546),(989,224307217989731),(990,2271892347914856037619194541916176),(991,1107986124787589149),(992,3318097),(993,67625804152854),(994,3318111),(995,140204443983974),(998,80273342496875),(999,92368775725188),(1001,1026900988382969956),(1002,1134987379439861884),(1004,1143994578694602878),(1010,127558852305022),(1012,963850593599782998),(1013,819735405523927094),(1014,1035908187637710950),(1015,1008886589873487968),(1017,262472003489930288054682533909),(1018,53332153065504),(1022,279806487847933670800211755014),(1023,657604719426961424),(1028,15101255863),(1033,6510051376),(1045,10883876258658174255110),(1052,1148554810352263394),(1056,75566866777478066511241399),(1057,29140346839060),(1058,34088551882759),(1059,756691059061342340),(1060,9187577559522687508649),(1062,8523620439),(1064,136904097587350),(1067,54981420294173),(1068,544992186539229222),(1069,1148536114761842854),(1070,57181383213061),(1071,544996034964398118),(1072,1139547611097522392),(1073,30239724142614),(1075,9408961006405741690977),(1082,1117012568181407864),(1088,31435871780660139377737737),(1095,16980230240),(1101,127008962322565),(1106,468412845562855429),(1113,7583809553),(1119,77380144857964065217847501),(1123,32989040254996),(1125,9408924972660920205478),(1126,270245116848013317),(1127,2555893127714840090222488850104386),(1128,68727060865041),(1129,77077913376038260135559344),(1133,1116972980930379896),(1135,140202699489376),(1142,140204712927415),(1150,77076990962235442539315332),(1157,123616465476733269268643844),(1163,1157557610486235262),(1169,68727664844845),(1171,8389492795),(1173,468429893093924934),(1175,122105677222650005162295325),(1184,69827377741886),(1185,70126220757660545743331415),(1186,9408812373322977894598),(1187,3837386676579804168214),(1188,1071984270166614182),(1189,47832447057940),(1190,572024230469492798),(1193,119688342092277902438055968),(1194,139653077254172),(1195,51682885484599),(1196,34088551882774),(1197,1135039063399170237),(1198,391851654179504150),(1199,3691421725),(1200,13429734148748914237484),(1201,164714279950016639465063052577125869699076),(1202,495453140528439366),(1203,262472306053458114634320543810),(1204,9335174030110970544343),(1205,1153058410315186401),(1206,77380661380308377741394082),(1207,57180443664405),(1209,4464621033075656753200),(1210,963856087936049173),(1211,9335137996365948010692),(1212,69827377872990),(1213,38387195225429858958237718),(1214,59848580340445931772117127),(1215,69827377872958),(1216,118210050556051),(1217,69827176546359),(1218,4095641094161963606038),(1219,69827377741879),(1221,30240126828564),(1223,262470492037476332793191841836),(1224,1769950940997263366),(1225,1108009218291196054),(1226,572019281996005438),(1227,1148554810687815905),(1228,277318517883936931955645480969),(1229,77078245480472634096861318),(1230,8781695141206178586793),(1231,138551150108828),(1232,69825498669118),(1233,1044961022799282309),(1234,1026906485068472348),(1237,8523849788),(1238,69822679744544),(1239,69822679760934),(1240,8523849781),(1241,68177841807427),(1243,1013423728363749521),(1247,62128917299232),(1248,144296838723706290810587421937615167987716),(1249,8389607477),(1250,2271904730338006202848682145497134),(1251,62126568210477),(1252,4685981958661636546582),(1254,34088551882790),(1255,9445881522749001547998),(1258,1139514621721690274),(1259,10133700616),(1261,32989040255012),(1263,8301692432391032774709),(1264,69822679785510),(1265,468430989786751023),(1266,9408924972110828724393),(1267,131951194325124),(1268,88859885128367218314625030),(1270,8523849836),(1272,794718),(1273,117661570228358),(1274,6308945939),(1275,9445854497302007029976),(1276,8855464076159572877366),(1278,68723168157716),(1279,7584096288),(1280,925793),(1281,633898146676441616215547707565),(1283,9445818464106941382829),(1284,1144038008866381845),(1285,9445818464106941358256),(1287,6510067772),(1288,68725986803765),(1289,68723637919776),(1291,70126220951342823417462991),(1293,563017031214342189),(1294,17614360247760827874246398087079804932),(1296,1148555905367113890),(1297,68723033899040),(1298,51682885550135),(1299,572010484829044791),(1300,1144014369299284021),(1301,47833453879334),(1302,68727664943149),(1303,33854018585804027250196524),(1305,77380661375799826956157078),(1307,67102135271651103778979985),(1308,30240126844950),(1309,53332153065494),(1310,3763527640491904901152),(1313,217711691284512),(1315,74357940935341591244529842),(1316,1135033558257049705),(1317,2150175605558407359385858518384672),(1318,68727664648261),(1319,2064491),(1320,16107503713),(1321,131952670416977),(1322,594281345004146879235148103814),(1324,8389484597),(1325,999917328870719671),(1327,9076897086833086128283),(1328,72845344589573134576918664),(1330,851279847053607069),(1331,8389287996),(1332,1157562001888608368),(1334,136901345738806),(1336,1135030815584911414),(1337,16845348893),(1338,8301602343903864479799),(1339,1148555359906676919),(1340,7674638254518985392264),(1341,1148550411634614491),(1342,77380661380303427321823394),(1343,14905541230839514759200),(1344,68727664943181),(1345,11275468809),(1347,69825297104947),(1348,47834259308599),(1350,69827377897573),(1351,1148553160883396798),(1352,29139205685253),(1353,14966071328),(1354,47832447033364),(1355,8388976657),(1356,17614380564842423958690922368594124804),(1357,314473646348514929019759984672),(1358,311992929939422362203222278210),(1359,14942159954874275610630),(1360,16980230312),(1361,12818284576),(1362,7583793169),(1363,62870636653085369849487502),(1364,68723503702045),(1365,68723503702036),(1366,1080963972637048864),(1368,8389042205),(1369,1148553160883421371),(1370,4058752127208035762198),(1371,16845348924),(1372,1144031964371361887),(1373,56628540227631),(1374,77078208564476386293039201),(1375,68727664902197),(1376,1098997070764212372),(1377,8389001245),(1379,508963937195270152),(1381,8892267488468502978696),(1382,572019281996005463),(1384,1153061708849963198),(1385,1826913),(1386,77379738971042150021128352),(1388,314470321470415540720478142508),(1389,69826572509201),(1390,9187478466033005797508),(1395,77380144799408473029337248),(1396,563017031214735420),(1397,69822679760918),(1399,56631157776406),(1400,896273507364388902),(1401,1080981565830127687),(1402,56630687973398),(1403,9076843046387410083975),(1404,2150175604651639207684296268627972),(1405,62129386848273),(1406,1148522920622260345),(1407,1103503968993730758),(1408,1035913684323213340),(1409,1135039055815188585),(1410,62126567981073),(1411,495453140528439334),(1412,9408852906269715611798),(1413,4686017992406793510960),(1414,1144039658134380649),(1415,218257487446025),(1416,1026920778719633462),(1417,8781650092566125265041),(1419,5192928280801130306443336580513926),(1420,1135007172124975158),(1421,633902378211998707192077582498),(1422,1135033560404377661),(1423,77380661402831873436385442),(1424,1080990369707925609),(1427,1135032458745421929),(1428,17614360195764928077450771906454241284),(1429,47832446869511),(1430,572019281996062790),(1432,47832917008403),(1433,6493974569610130817105),(1435,508963939007627272),(1436,9445881522749001416894),(1437,1787965339640979460),(1438,4685972948162437439538),(1439,1270064574820999191),(1442,4685972947612547407904),(1443,140202699489448),(1445,118209647976595),(1446,314474553079719074496292274222),(1447,4161200147),(1448,69825498669088),(1450,4058752127208975163439),(1452,391851654649405462),(1453,468427692862636064),(1456,1823994134915096582),(1457,1080933736537448515),(1458,544994935452770340),(1459,77380144857964063606808745),(1460,69822679752751),(1463,3984965149814423953453),(1464,1108009218291196102),(1465,4685981960860727042128),(1466,4612231016111485501508),(1467,38387564214342982731825174),(1468,16912310332),(1469,572025879736918076),(1470,140204712845475),(1471,441397847553171511),(1473,9408965508355497582782),(1474,1117010915222388856),(1475,69827176046639),(1476,74962403673991226116571284),(1477,307042983687519092713074475052),(1479,13429788193594314162225),(1480,9408979020804720935127),(1481,123706333732873),(1483,9298127387684947132540),(1484,32038969469258819210313750),(1485,8388976672),(1486,1024059),(1487,1652879341253935148),(1488,468430992672219143),(1489,9408852906269715611783),(1491,468430992672809039),(1492,563012082741321796),(1493,486445941273698372),(1496,8523595835),(1497,468430992873545735),(1498,9408924972111030304974),(1499,572024229395554336),(1500,563007134804353069),(1501,69827377455136),(1502,4612172464368527114300),(1503,19949194611138482535448580),(1504,108312969494662),(1505,57181114761233),(1506,77077913394052657503928489),(1508,631425591586668718407550746814),(1510,9445746394417134674080),(1511,972895727079120967),(1512,4665486585927598045061330173493350),(1513,572024229395554366),(1514,4686036006805034360880),(1515,623995532539951399430811517076),(1516,1112515566226948150),(1517,9408947493957323702462),(1518,8892262985418631422092),(1519,1085494518219399313),(1521,2271899778577775274351287710793772),(1522,32038969451239472898392073),(1523,69822209974304),(1524,8892375605650314944687),(1525,1148557009375109293),(1526,981902380337037398),(1527,38085074311363111413989420),(1528,1108007568553853078),(1529,2576128491365168170659189658861612),(1530,125351036895284),(1531,15302434948),(1532,9003038047446651535492),(1533,69827377635407),(1534,76171218975285291726766216),(1535,4026900497),(1536,68727060406304),(1537,108308875231240),(1538,9408979023553500029150),(1539,1026940575633998021),(1540,73752887693693471329730708),(1541,5839044627),(1542,633902378211985201893505482950),(1543,33853833920188962826453008),(1544,5192928282312693409316950403989661),(1545,8389607453),(1546,122408425186410819356295234),(1547,119688342092277903713206338),(1548,1148554810352271575),(1549,62129319985231),(1550,6912925715),(1551,4612194982366664065072),(1553,53331481591825),(1554,53332622442513),(1555,17614360195764928077464284904494039061),(1556,6509723656),(1557,609133602644441471966393925640),(1558,99515802632220),(1559,896315842521899142),(1560,8389492827),(1561,33539064520742),(1562,92367299223639),(1563,15436906723),(1564,633902378359595187678180262094),(1565,468430990793498671),(1566,572025879736934462),(1567,139654890217658),(1569,131956831363177),(1570,122406174453914507237548038),(1571,33249297426088228964261943),(1572,6493974569610130817159),(1573,9408961008055680303320),(1576,3689646084756466712582),(1579,3557007368),(1581,563007134804754509),(1583,88255422209552704338296836),(1584,495453140528414807),(1585,9408961004756541432034),(1586,131407076188294),(1588,4949465081598428824118705165451415),(1589,6510329873),(1590,139652339400801),(1591,68727060865077),(1592,1080989266169765993),(1593,508966138500882449),(1594,74357424381469331744276614),(1595,139104327958556),(1596,126455112474729),(1599,131952670613609),(1600,60480052568151),(1603,100616589467780),(1604,8523849757),(1605,73753367367593330296340685),(1606,99517077823622),(1608,1121527164602982497),(1609,1148557009912316094),(1610,62129386864657),(1611,53332421566496),(1614,5839020087),(1615,1135032458544029763),(1617,66527634972742),(1618,1946337300),(1619,3557007382),(1621,69826572509251),(1623,53329870954518),(1624,6510215197),(1625,69822679785494),(1627,6509740052),(1630,7584096285),(1631,69824827285557),(1632,62129789796369),(1636,68723033915437),(1637,131957436235919),(1639,311992929976338370547801489474),(1640,16979091484),(1641,2147647505),(1642,9445881521099398504670),(1643,14462706751190205644806),(1644,32989308690452),(1645,68723637747741),(1646,5839020054),(1648,9445881516150522241214),(1649,309517049934625056153189933073),(1650,1044962115666501687),(1653,1153061708514320574),(1654,69826370822199),(1655,131956697145449),(1657,9076770979996205965462),(1659,1148555359436914863),(1661,140202833797270),(1662,69823015346208),(1663,32038969464750270773895174),(1664,468418343120994309),(1665,9335137996365948010660),(1666,136904097587335),(1667,572025879736934494),(1668,9445854496203099398360),(1669,1153058409308528856),(1670,999917878962151559),(1671,981897982155816976),(1672,1148557009912447198),(1673,508963937866604583),(1674,72846340682231216505757705),(1675,572024230469492791),(1676,9076838537839242788999),(1677,9187577559523157352663),(1678,572025879736934455),(1679,136904097587398),(1680,8389607469),(1681,572025878663061559),(1683,1040455223477985427),(1685,69826371084375),(1686,572017629976780822),(1687,2576128491667288936085707345477676),(1689,7181320242),(1690,30830043577577798159613956),(1694,1747451633954234372),(1696,32038674285319895036256262),(1697,136349911810081),(1698,572017631654699070),(1699,508967238012510256),(1701,1008926177124515936),(1704,32039153918684608174850087),(1705,4686022496006420889679),(1706,1148550411634647238),(1707,74357498236005668642668679),(1709,119687567288493311217205314),(1711,126457663250599),(1712,47832917008437),(1713,9408695262138332397718),(1715,117661570228361),(1716,1148550411634647206),(1717,9076870068535266394247),(1718,1139536065150615580),(1720,1121522765952377038),(1723,16912310325),(1724,68723436593188),(1727,1040450275608510599),(1728,51682885427238),(1730,1144040757646008425),(1733,69825498636343),(1734,90713736257586),(1735,3173137251242355195933),(1736,6510067760),(1737,56630687809591),(1738,47833453936695),(1740,69827377856572),(1741,9003096605238333579460),(1743,572024229798355023),(1744,20856405592772658254225414),(1745,1148557009375387855),(1748,1819512527802261548),(1749,17614218290707897049534109230584750124),(1751,1135026966690889852),(1754,9408924972108949561510),(1757,1040457422433755271),(1758,9003096601389706879145),(1760,119860593524904),(1761,140200551743650),(1762,88859885128367218314625047),(1763,59243416400319521383055493),(1765,67623992074276),(1766,5192928284126082183797983338430668),(1767,247607957420766206619247853574),(1768,1819512527668027438),(1771,68723503702052),(1772,85771570913308),(1773,468430992873914404),(1774,68723637968928),(1775,633902372972501819284898897942),(1777,1085469776657326242),(1778,88859885128368867582066694),(1779,118478567708927282362368006),(1780,77380661420849020725223623),(1781,981897982155915292),(1782,9408961008055076266199),(1785,7637744768020833730696),(1786,62126098341920),(1788,119989724974421326877351959),(1789,29140078297108),(1790,69825498415159),(1791,572024230469156911),(1792,14905541237437054664757),(1793,4686022496006420889647),(1795,10773348928149528936452),(1796,1126035163149123747),(1797,1148518522240155671),(1798,1116993323036344440),(1801,74356280566225577106915463),(1802,136349106503689),(1803,74357830281905344559308966),(1804,794641),(1805,77380661434360917910806648),(1806,9335137994716478775460),(1808,508966138500735024),(1809,180241),(1813,563009331076177940),(1814,68726724927508),(1816,1044962114592628775),(1817,139102583545977),(1818,9297978738109106020405),(1819,9408915964910768808070),(1820,1580799754298769412),(1821,16644489269),(1822,1112516666678870180),(1823,1135007721545826428),(1829,9150661540731674001528),(1830,9445881522748867059900),(1831,596757225156310956348273868950),(1832,468430990323638319),(1833,8264961069979492081717),(1835,468427692258238472),(1837,1148540514217672758),(1840,1117024664285020265),(1845,8892407130847169839230),(1848,123155772080161),(1851,67102135271651103980306574),(1853,262463237855265752722788368388),(1856,32988905766931),(1858,38387564205351728073662512),(1859,9408884439714383716527),(1862,9408884439714182652111),(1865,2535581007851001123897026340339718),(1867,163857),(1868,75264635327077459491618942),(1869,1130507972356915350),(1870,4169459613796068098093),(1871,1116978477548412981),(1872,1148554809681158351),(1874,1842034377115516977),(1875,125355600846953),(1877,126459139006569),(1878,1035951067718557792),(1881,1035927977974374454),(1883,1026943868463816800),(1884,1035953269560516713),(1885,125355265302633),(1886,124809201172684),(1887,68723168157732),(1888,1080963974248079414),(1891,83021651173429),(1893,262473816140686350512724017158),(1894,139103254085660),(1895,139104865599608),(1896,1842008535035191302),(1897,16979877916),(1898,1819512527667970077),(1899,1148550411634647175),(1900,69827176570927),(1901,8191286718314249896081),(1903,14647012048045118373892),(1907,3557031941),(1908,69825498636320),(1909,136903627669652),(1910,16980230172),(1911,609133602681357510002217107588),(1918,16979329052),(1920,125908712800453),(1921,70126220757662195010773079),(1922,139100435169308),(1924,139646433460252),(1925,6509740040),(1928,1148557009912471759),(1929,252559717245803276298761584644),(1930,139102045773845),(1934,68916446482411162749247630),(1937,69825095983126),(1940,9150404781666373705748),(1941,1139543212379906212),(1942,436896996302168093),(1943,1035907085978312785),(1944,57181114777617),(1945,1144032512986611838),(1947,1148553161286049955),(1949,14905478176593353826336),(1952,1946337297),(1955,3006759),(1956,3557007377),(1960,131956831748201),(1962,77380660763244850986926135),(1964,16644374581),(1965,9187577559523090243800),(1969,1139548161188749475),(1972,572010483016982557),(1973,69826370789398),(1975,1148557009375502524),(1976,495453140528062471),(1977,126457864577158),(1982,1108003716772913215),(1988,105011749855285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac135847508fd 0x120c2ac85bf1922 0xb0c0f8842f0e7a 0x218402282ab0022) (w 0x352a0f8c30b07d2 0x3c04603426b8a52 0x264c63484df09d2 0x3d6c06686b916e2)) (q (w 0x147c23a856f0d4e 0x2144068824084db 0x342c39287271a0a 0x7c42ac81671922) (w 0x192423a84bf0d4e 0x1974065826e81a3 0x32443a08dbb0faa 0x7c443485591136))) (q (q (w 0x4416182eb1a12 0x12fc2e180450556 0xc1c24441678d4e 0x3a46bf87d48483) (w 0x12fc35381f117f2 0x1d52153c24108ea 0x342c0b3893301a2 0x14dc0f884bf054e)) (q (w 0x7a068c1f11062 0x39aa0b3c0cb09ee 0xe241f383f3077e 0x11d430c816713ce) (w 0x33432e83f482cf 0x32c2368dea854f 0x285c15381670042 0x12fc23a889b0dea)))) (q (q (q (w 0x16fc2ac80110d72 0xbac64880cb9b76 0x4402282ab0586 0x9041ce42a78902) (w 0x15f43e3882d05b3 0x112183c4bf0da6 0xb64412430b98de 0xc2c2be87c7097e)) (q (w 0x441a88049060e 0x3441538a1101a2 0x9b2068c0450902 0x156c382426d8982) (w 0x4435384bf0482 0x65c42780490dba 0x72c46542a783e2 0xa9c25f82d8860f))) (q (q (w 0x9b6136884f1046 0x904065828702cd 0xb0c35c84bf08ea 0x318c2df85590022) (w 0x9b42df85591d42 0x122065c823109e 0x65c19280cb1356 0x279a065c04503e2)) (q (w 0x15640f384851a4e 0x1bf20b3c5bf0982 0x59c0de85730bce 0x1b742ac8045064a) (w 0x1a942df8ded0092 0x65c13680cb05d6 0xaac00882c301a2 0x32e24081f1008a))))) (q (q (q (q (w 0x32c24084ed1041 0x2fb46c682e881a3 0x1204410829309ca 0x1243528ea1064a) (w 0x23cc648861902fa 0x2394008804503e2 0x3af20b3c0cb01a2 0x14cc6e182eb16ce)) (q (w 0x219c55e87430826 0x4416188390c5e 0x239442580450556 0x5f62e180cb01a2) (w 0x61c0f3c32519f9 0x1140be80490483 0x23940f888f30022 0x1120bec0cb01a2))) (q (q (w 0x23cc02480110482 0x32c06888e503e2 0x9b61ab8dfe8483 0xa1e0088a390089) (w 0x98431684230a79 0x1459d87e3089a 0x19542f4804d0586 0x17a42be8287139a)) (q (w 0x7c447982410e1e 0x11340b388e70b6e 0x344472817d11de 0x90600880450196) (w 0x153c69a80dd1085 0xa1e04582c3000a 0xa1c18e8f13118d 0x344c04582c3000a)))) (q (q (q (w 0x23ac2be82410cb6 0x17a402685b7089a 0x59c47381f111e6 0x1140be88ef0022) (w 0x61c06580d111ca 0x13606580d111ca 0x47c035899119ad 0xa4c16180050246)) (q (w 0x44026857d0202 0x3460c380cb808a 0x59e0088cbf0089 0x265c024417d809a) (w 0x21ec47b85c702fa 0x265a0bec0d10d72 0x452120c5bf0d72 0x208c143c4e509ee))) (q (q (w 0x32fc0248ea10482 0x44068817d02f2 0x1340658649008a 0x171c21540cb8616) (w 0x134124888682fb 0x32e0f880cb032e 0x12602681670091 0x1143a186e705ad)) (q (w 0x4602680490022 0x344008899711fd 0x12406586b902fa 0x1cd432787368023) (w 0x147426087450d6e 0x2bfc6f4841a808b 0x12d2024c51d0d0a 0x1b62026c47d0216)))))) (q (q (q (q (q (w 0x3762065c6a30e96 0x3a6443c40d182f2 0x10e1a5804282cf 0xbdc19981d10ff9) (w 0x32cc168827904fa 0x21c41af837906ea 0x21fc43981870226 0x220c3a5887901ee)) (q (w 0x2224008887d0e92 0xd20bec8870e7a 0x2a0c72b41f1831a 0x168c01542418fee) (w 0xa9e54181228493 0x13040088ad51a3d 0x1adc28b813685af 0x2e1c32c41378022))) (q (q (w 0x251421989ce85b3 0x352174c6c10a5a 0x14cc76d430b81b2 0x1bc071812086bf) (w 0x154429083468243 0xe7422b8346873b 0x14341ab8b4c873b 0x34ac4bc897f19da)) (q (w 0x37e06f8b3a87d3 0x104e63c87411d4d 0x8643e7821b03e1 0x7c641b80a10316) (w 0x24c1bc820b1da9 0x7cc138813a8417 0x49c01288590442 0x5cc76a81cb03da)))) (q (q (q (w 0x82c1a48353067a 0x1e4c3d987b50f4e 0x21cc0c3853516a2 0x10541f786cd10fe) (w 0x7c4093c81710fa 0xedc21484350482 0x44c52d83a3076a 0x7b623a852f0d92)) (q (w 0xd605a803500ed 0x2a9c056805b1ee5 0x89a0f8c23b0102 0x162c0b840a7814e) (w 0x23c02d8061016a 0x10a421a80348437 0xd2413a821b13e6 0xd60c38a111446))) (q (q (w 0xf4c092803101c9 0x302c6ad8775161e 0x2d2c24487ce81cb 0x39443b83b50776) (w 0x111429d887f10e6 0xe8c09e81870a7e 0x63408140e58056 0x1f3c03b89811596)) (q (w 0xeec244818b106e 0x30d203bc43d076a 0x211a01ac877006a 0xd41dd807701de) (w 0xe8c120818b01ca 0x61c29f8a011106 0x363a01ac011110a 0x2a8444340778646))))) (q (q (q (q (w 0x3960c388730336 0xd41da8aa10871 0xd440b83b501ca 0x3960c3853f087e) (w 0x39443b80851869 0x14ec4398035102e 0x22140c3853f087e 0x1c5c10540358022)) (q (w 0x21629a87b3153a 0x21c2072c1870401 0x22241db8327024e 0x2b042d184a71542) (w 0x113406c80f71106 0x3941ea81250246 0xe8c41b887f071e 0x13fc43b80350476))) (q (q (w 0x205c03b802b0d5e 0xf644438873186a 0x8fc30840e5830e 0x305419380850f1a) (w 0x294c2d188890a06 0xf4c1e88b5b00d6 0x14d403b802b01ca 0x21fc43983d9102e)) (q (w 0xd443e8187106e 0x30d443b88870746 0x258203bc1870a76 0x1d8461887df1766) (w 0x2e6c521898f084a 0x10fc01880bb173a 0x4940918535089a 0x61c11f83d307aa)))) (q (q (q (w 0x1f7c00185fa810b 0x2c3c5b084c91862 0x11143cc898f084a 0x2e745cd8a43087e) (w 0x1ac0c38a010a7e 0x2140c3823f0232 0xe8c01a887d00ee 0x17ea05dc87310fe)) (q (w 0x2cec61887df1bca 0x11144c784250f16 0x2e745cd8a43087e 0x2ec08f8a010a7e) (w 0x1ac0378187047e 0xd443e8077010a 0x14ec439887f0746 0x17542884035830e))) (q (q (w 0x299c24f849d074a 0x1c587812306da 0x36a43ca87c50f16 0x131415e853703fa) (w 0x21fc439857d0022 0xd2c43b81011106 0x21e203bc34f06a2 0x21f47a88a751402)) (q (w 0xd4443b888300ee 0xc946e58abe80ef 0x2ee078802a810b 0x39637b8439064a) (w 0x5d40808b930245 0x49e67583468207 0x1354399418d86ca 0x14c458f41fd8c6e))))))) (q (q (q (q (q (q (w 0x442988d708417 0xf945498d708437 0x21c2120c1870022 0x3c440b82e50616) (w 0x29e2078c02b10ee 0x22240918067079a 0xac41b81011b16 0x20c5368817030e)) (q (w 0x113463588830fee 0x1d7429e8817087a 0x9c643b81870056 0x36a43a1822b1635) (w 0x10e418284510692 0xb9443884f7102e 0x2ae428286b70f66 0x61c64b827109fe))) (q (q (w 0x21dc41b887f10e6 0x9061fc82410056 0x2aa4138c4f7102d 0xc9455542bd864a) (w 0x221c15e82408617 0x33cc2948dc08483 0xaf623a86bb10a2 0x323443881e70055)) (q (w 0x61c15e81110226 0x44c64682ea857b 0x222429888511a0a 0xaf64438241057a) (w 0x139440b8aa901e1 0x52c0b843a581ca 0x3584438414b82e6 0x2740a5834906ca)))) (q (q (q (w 0x205c07780e90f9e 0x370407885331552 0x2760728877074a 0x274072cee91111) (w 0x36443b811f01ee 0x12fc15e409d830e 0x2764438241013a 0x58a074c2751359)) (q (w 0x3702078c3ef0a4e 0xa9a0a5c4cf0a5e 0x294401d804117fa 0x35c407b810b0f9e) (w 0x440a588511a0a 0x3bac12081870a6e 0xa840154163813a 0xaf660e8b0e8543))) (q (q (w 0x3702179cc0105e5 0xbcc43843a589ca 0x33aa179c87f05ca 0x300444183ef8e86) (w 0xd2407180dd143a 0x4041498d61023e 0x4443e887f10e6 0x9041d28ee91112)) (q (w 0x61c443816310ee 0xd941f78a508837 0x3ba4444841b10e2 0x21dc0c38241074a) (w 0xbcc015441b82c6 0x21dc44381870836 0x62c5ee42f382c6 0xb043fb823d048a))))) (q (q (q (q (w 0x370c438869919c6 0xb943988c110692 0x1adc31a874307de 0x31b441b887f10e6) (w 0x106c01582f31106 0x2b4c12083a50d4e 0x221c04e816310ee 0x1d0c5398730813b)) (q (w 0x14ec55c86b70c6a 0x1cd41a48092847b 0x39435b86ef0e86 0x220c43b823d1b82) (w 0x27421c89ff102e 0x9040b18ad3030e 0x1ac4645409d910e 0x8f631182d881cb))) (q (q (w 0x24a2120ce8506f1 0x16cc31c424580f6 0x8dc58542d98752 0x5e40708dfa85cb) (w 0x2afc1168dca85e7 0xe96190840d06f6 0x106e6f5832b1b5d 0xaa19dc33b0055)) (q (w 0x6cc01541bf837e 0xb06160802a8367 0xaa07ac2ab01e9 0x3ac01540ed81da) (w 0x3ce079802a81d7 0xaa212c6a90055 0x1ad4015442b8d5e 0x10d6359802a885f)))) (q (q (q (w 0xaa0dcc1b90055 0xa7401542e385c6 0xa7e14f802a853b 0xaa19ac3350055) (w 0x6ec0154337866e 0x7060e0802a8377 0xbaa0e1c1c30055 0xaac0e442eb8556)) (q (w 0x1146532802a8393 0xaa236c9d50055 0x2fac015447f9696 0x120e5c4802a8903) (w 0xaa242c59f0055 0x2f44015448b985a 0xf361e6802a8937 0xaa251cc2f0055))) (q (q (w 0xaac323437f86fe 0x129e3b5802a8557 0xaa256ca550055 0x7d401540c7818e) (w 0xb86170802a83eb 0xaa15fc2bf0055 0x5bc01540e781ce 0xae0aa802a82df)) (q (w 0x26b45b48ed50609 0x259a0aac17906a2 0x1b7438d89410846 0x43c08487e8896f) (w 0x19cc20085748213 0x25d415844018c06 0x131e0e689ae8983 0x2cda267c4eb11e5)))))) (q (q (q (q (q (w 0x2ca44c7806f0726 0xa4c2d88b4f19da 0x186c38f85030a12 0x16c42638d4704fa) (w 0xe4e14983510c36 0x1afc39d80990e6d 0x1a6c0e3846a8133 0x3a3431d899d0d2a)) (q (w 0x1a820e3c3b50a5a 0xb02235c6f1053e 0x2fc219ac29f066a 0xc6c12344c78d82) (w 0x13461618e3a848f 0x246226ac61b1ed5 0x247448f8907151a 0x1d9c42e85fa89af))) (q (q (w 0x1d943cc8c310fae 0x74414c872d15b2 0x189c16882cd0b02 0x13662d98b4f12fe) (w 0x1cc227dc23316dd 0x145e36086ef0a4e 0x23ca28cc1170a75 0x177a296c90314e2)) (q (w 0x112c01645398a3a 0x153a046c281011a 0x112e6288dcf0642 0xc94191842711e5) (w 0x152660a853a8a83 0x27322adc0431a79 0x66a130c25d04c2 0x10e440b853b0a0a)))) (q (q (q (w 0x1bf20cdc87710f2 0x13ac1b5455f8cf2 0x11e423b83b88adb 0x2acc04f82288773) (w 0x15ee31a85330876 0x15d22c5c0611c25 0x4aa2c7c6050382 0x4046c08a2712f6)) (q (w 0x2f6a095c0e30a0e 0xf419845998d1e 0x21cc0cd88868663 0x4f443c88170302) (w 0x13d45a3419b8a6e 0x1bdc61a88851926 0x6322cfc87706ca 0x167c0cd88790e8e))) (q (q (w 0x1c5441586108b3f 0x49e3a381268b47 0xdd42dfcb9d17dd 0x5e41bd827d04f2) (w 0x1c3c19582c310fe 0x170e47688871106 0x170a2e3c4ed102d 0x167e2e388090b3e)) (q (w 0x3d6422881bf0905 0x28843e7868501de 0x20dc0f281e91792 0x1ec0cd88170142) (w 0x167c43c888510ee 0x7963618365067a 0x18ac3f08b9d0f21 0x1b6c3ac89230c92))))) (q (q (q (q (w 0x198c30c873b0e6e 0x21f42aa885f05fe 0x1ec61a887f03ca 0x21e40c3888510ee) (w 0xd9419e81cb0b3e 0x9c20f4c70f0d86 0x2d1c43b807b0336 0x167c43c88850a62)) (q (w 0x22142d581e884e3 0x1fda0f2c1e510fa 0x20dc1158a97146e 0x95477485be83d3) (w 0x21fc0c3881306ea 0x21e2241c2c3186a 0x10e435e85c389da 0x36522edcc350dee))) (q (q (w 0x26aa2efc983130a 0x1bfa2edcc350bb6 0x17b636e86f70872 0x30d42f685070b85) (w 0x29e05383748b87 0x2a7c05381271111 0xcac1ba87a50692 0x27d4439887f02f2)) (q (w 0x205c61a875d10f2 0x104c0728dc0824f 0x205a072cc791d4e 0x2f92209c4ed194a) (w 0x2b0c5cd812304aa 0x36c0bc8b9d19b6 0x13ac443887310fe 0x104e07b84130b8e)))) (q (q (q (w 0x222427584ed056d 0xc3215bc41319f6 0x10e456186ff0dbe 0x205c443887310fe) (w 0x26ac48b8882861b 0x148c2a88439061a 0x1ec22c84ed031e 0xadc43b8c35082a)) (q (w 0x104e2f68c34861b 0x22242e3c74719c1 0xc4444183490826 0xadc43b8c350236) (w 0x13b418688170fee 0x26ac444430d868e 0xdd403b88710b3e 0x21dc61a830d02f2))) (q (q (w 0x30742d14077856e 0x21f463c83a9188e 0x1d1c39b86190c5e 0x49c27f85c31112) (w 0xdd41a4825500ee 0x205c21c8ac302f2 0x21dc61a807b10e6 0x1fd203bc4ed056e)) (q (w 0x49e03b8879030e 0x70616081c106fd 0x10bc14e80bb08a2 0xcf47ac887b03c6) (w 0x28413881e50f9e 0x21c401186c306ca 0x20dc07b81010a86 0x21e2138c49310e6)))))))) (q (q (q (q (q (q (q (w 0x7fa15bc07713e2 0x220c6388443048e 0x61c61a887310fe 0x10f42bd430d90f6) (w 0x70c18684890a7e 0x9443618187034e 0x205c444883706fe 0x1ec24985db0336)) (q (w 0x1d620e1c07710f2 0xc5455b8735063e 0xdfc11081c30582 0x205c61a86cd106e) (w 0x13fc03d84930336 0x21e415b83650d86 0x10bc2ed888900ee 0x6fc16041c3853a))) (q (q (w 0x205c0e181bf8676 0x1dc43c84930336 0x70e14e842f00f6 0x120c0f183150381) (w 0x7a40f2833d10f6 0xe8c0e18c870f9e 0x10bc14e87771816 0x30d43668873106e)) (q (w 0x47c06c802709fe 0x1b0c0c3812300d6 0xadc050888906ca 0x124c2ed819b102e) (w 0x70603d807710f2 0x9540e1c7611485 0x7045088a2301ba 0x47c61a887310e2)))) (q (q (q (w 0x61c091806b004e 0x153a0e0c07710f2 0x28e41d280dd1652 0x78e431820f0526) (w 0x302c5cd83a90919 0x7040f187770536 0x47c013812300d6 0x66c61a887310fe)) (q (w 0x21e40c3807b0926 0x14d41f141c180ee 0x14040e0827103c7 0x61c40b8127056e) (w 0x21fc2ed88890336 0x1ec24986cd10e6 0x2f72093c07710f2 0x31fa0cdc3cd00fa))) (q (q (w 0x2e1c6c841c181ca 0x34841fe898f06a6 0x2eec5a889ed0a7e 0x61c439887f0dba) (w 0x10ec04b87f683cb 0xd429f843d089e 0x280444180e50c6a 0x52c03b8879030e)) (q (w 0x22246e0812710ee 0x105403b887903ca 0x39627284f71b82 0x52e09381c110ed) (w 0x14fc05484190eb9 0x10e40e0c6ff0dbe 0x21cc0c380e5102e 0x39637b807710f2))))) (q (q (q (q (w 0x368c55041e587b2 0x1ac740810683d3 0x7a4528420f80de 0x394443812710ee) (w 0x21c20f4c07710f2 0xc9c01a84ff14b6 0x5ec43f85bb137e 0x221c271814a806b)) (q (w 0x7b4550414b81ca 0x220c0a5832710e2 0x21fc0f48889006a 0x221c093887708ea) (w 0x205c03b887901ca 0x14bc550403583ca 0xd44428d1f00ef 0xa9c07480b081cb))) (q (q (w 0x3cc77580410076 0xbac43c81871112 0x13ac17487cf10e2 0x3dc0be810b0226) (w 0x53425a8d711ee6 0x44072823b00ee 0x221435d84bf08ea 0x119a03bc6f7006a)) (q (w 0x57416b40b185d2 0x14743a28cfb008a 0x12fc353888902ce 0x221403b816310f2) (w 0x26ac4434045806a 0x21e42768439008a 0x1dc01a888502c6 0x26ac2768438808b)))) (q (q (q (w 0x46c3fb40778dee 0x634081887081cb 0x21dc0c780e51106 0x13b440b8745008a) (w 0x3a601a88851112 0x1544441845901c9 0x205c1a380e9073a 0x1dc444874509da)) (q (w 0x87c01a88850986 0x27203bc035110a 0x21dc01a88850422 0x1de03b8879008a) (w 0x116022821110ed 0x21e403b8523068d 0xd44428045013a 0x5e454f8154806b))) (q (q (w 0x8f468985e4808b 0x5dc1ba40778c36 0x2e1c12985e4813b 0x3a6313897e81cb) (w 0x1b2423e810d0975 0xdec12a8eca8207 0x21d2086c187141e 0x212401a411b8a2a)) (q (w 0x68c0cf82c0824f 0x22c5a780448297 0xc12022c35102f2 0x20ba0aac82f06a2) (w 0x21142a74163994e 0x5de279882082cf 0x82a0bec1011391 0x1cc46d418d8d82)))))) (q (q (q (q (q (w 0x34ba0f2c03500ea 0x341c54080a306a6 0x1b74516861b187a 0x7b6171803483d3) (w 0x2fec312850d0841 0x6de0db80348417 0xd201bc0371581 0x8f62ac86b11b7a)) (q (w 0xd2138c5cb0069 0x1d3401a429b83be 0x38dc2d0429d8a3a 0xb9c01a42a78b3a) (w 0x14e0298106856f 0x14d40378b3b12a5 0xd216bc125023e 0x150426042e98112))) (q (q (w 0x13e417388a90526 0xbae01a8089006a 0x2f9a186c5c50069 0xf8c0538247170e) (w 0x6246118b510f66 0x6e401a40a78dba 0xcee0d980348313 0xd219ec5cd0069)) (q (w 0x6ec01a41e183c2 0x76e0ed80348377 0x12840e583a31b69 0x14c447281011b02) (w 0x4471d434789fe 0x2cec7118802873b 0x16e45e2885d08c2 0x352c47b85e70f2a)))) (q (q (q (w 0x36f437e822b0746 0x1bbc269859b1d1a 0x2f242cc86850db6 0x23ec1a4834f0696) (w 0x378c00889011182 0x17145c889031566 0x213c31786bf068e 0x5bc5308c06879b)) (q (w 0x6e407680751b8e 0x159c3f7889b02df 0x208c401847f17be 0xdd418281750306) (w 0xd1c5598de3079a 0x6e6427862f0d7e 0x62c2b3816f0fdd 0x1afc5598de317be))) (q (q (w 0x5be23f884f0c5e 0x9dc1d18df90f29 0x1c471183790332 0x16e40b788030306) (w 0x1afc46088fb11ee 0xc6c2e280111202 0x6e419588230652 0xd1c3178b911206)) (q (w 0x35a415f803882df 0x1afc1a38ab302de 0x3b416040398c5e 0x134c6b581b30fde) (w 0x2f242cc86850d32 0x208c23f80390692 0xe740dc83150656 0x18bc4278b911206))))) (q (q (q (q (w 0xd1c2e280110d7e 0x72c4ae40399156 0x4042cd859d0746 0x6661d1830682df) (w 0x16641a48d9505a2 0x1afc317810102de 0xd1c01c88e50367 0x2bf201cc8ab0b8a)) (q (w 0x12bc6a5872b16ce 0x18bc00889010a4e 0x29dc01c85c5038e 0xe44f286950c5e) (w 0x1a543178a768373 0x12820e3c03913ca 0x23940e384ff1c16 0x26744a483a30372))) (q (q (w 0x18bc2e2803903be 0x14bc1354039806a 0x260c2118a2e8373 0x6520e3c679150e) (w 0x12c1ba82f304aa 0xc8c092811f06f6 0x17a45b941df81c2 0x246a135c5b1089a)) (q (w 0x39c2179c5b10b76 0x25f401a4307830e 0x61c4014347811e 0x7760ee8034873b) (w 0x143a1e6c07b1041 0x29341b443d987ba 0x1ec45443dd8bea 0x10862e589768827)))) (q (q (q (w 0xfd42f384db1b31 0x171a21cc7d9070e 0x1ac479b8f010ae2 0xb6c46d83870d82) (w 0x10e43ea444393ce 0x2f041c689e71a06 0x10e64f382710886 0x10e621c84e90741)) (q (w 0x13ac3ea84db1355 0x83401a4443870e 0x11f613889e688c3 0x1d1c2e486b712d5) (w 0x3d54361883e8907 0x15c42e383f71e6e 0xea424188db0a8a 0x110c43681a50e8e))) (q (q (w 0x10245fb855d0d62 0x10e43f4838713ce 0x140c5d88764834b 0x10262fe8b8b0fae) (w 0x198c20483fd0a7d 0x1f340d4818705fe 0x376c11b855506fa 0x1f4c1c787ed06d2)) (q (w 0x1fbc3f48b7d0fb2 0xda61c38869034a 0x1c6c4d08b871389 0x107c1fc8f7d1b22) (w 0x1b147b183a10db6 0x1f340d483690afa 0x2df43ec838f06fa 0x21a40d287ef0fd2))))))) (q (q (q (q (q (q (w 0xda61c38ebb070e 0x1ffc01a8d1507a5 0x279c2d08bc30746 0x6845e0838f071a) (w 0xc340d287ef070e 0x3aec3f489e70d8a 0x17543cb43a1870e 0x136c1bd82810f3e)) (q (w 0x199c5e1818705fe 0xe1c1be87cd0352 0x17d46ed82370aaa 0xe3c0d287ef1756) (w 0x3aec1d087d30fda 0x30fa11bc38706d2 0x8944f385cf1896 0x11d43538e09097e))) (q (q (w 0xd437b83870d76 0xe1c3f4823710ca 0xda62e78034844b 0x89443483a192d2) (w 0x8dc43284bf13ce 0x2fca112c7e9070e 0x1b742838bb716a2 0x4046b1883e846f)) (q (w 0x68e0d081a301ee 0x1fb42aa86670edd 0x48c033820d0b8a 0x8dc43681a305ba) (w 0x9d411982550bea 0x13744098bbd0692 0x1ec3ea818709b6 0xdf43e681a913ce)))) (q (q (q (w 0xe1c0d08bc1071e 0x8940d287ef0fa6 0x1c43ff41a3806a 0x2f04033820d051e) (w 0xd44f385cf0342 0x8de1c381a310ca 0x1fb41c783a907a5 0xe1c0d188650022)) (q (w 0x1fb20d1c225046e 0x1f4c3f282378b5a 0x4411b43f98b4e 0x20fa11bc1a30fa6) (w 0x3ae401a813f1e06 0x169c1fc823711b6 0x1fbc1c382250346 0x387401a413f834a))) (q (q (w 0x136c1c341a390d2 0xfd20d2c5e70e02 0x4fc4f381a504e2 0xe344f381a3070e) (w 0x4fe09f83871782 0x15820d1c40d0811 0x198c29a81a30402 0x17143f6855505fe)) (q (w 0x1ffc033828f041a 0x6a44f38e97024a 0x61c75d81a1033e 0x1f643e684eb0fde) (w 0x1f4c1be80350a26 0x6863ea813f0d56 0xc9c07082e3107d 0x13ac3f781a11da6))))) (q (q (q (q (w 0xd43e685130fb2 0x173c37a41a18faa 0x279c0d088650e92 0xfda0d0c0350faa) (w 0x1adc27a8f371e22 0x362c27587ee8347 0xb9c3f581a30fb2 0x1fa471988650d5a)) (q (w 0x1f544f380350342 0x21d404482108343 0xf9c1f683f300f6 0x3d2044c7d50342) (w 0x3bb207ac15709f2 0x3d426187ef195e 0x84417387eb0202 0x4fc03d88750112))) (q (q (w 0xf9c1f983ed0716 0x1faa044c7d50342 0x12ec3ec86c9064e 0xe2c1c487cd098e) (w 0x32dc07b8a9301eb 0x13ac3f781a1030e 0x1fa43ea84f90042 0x9243ec41a38112)) (q (w 0x3dc0918b0f182e 0x111429d84ff01ea 0x61c1be87cd0a7e 0x36c27587ef13ce) (w 0x2243f484f90042 0x860d087d50346 0xe344f384210069 0xc8c7764089827e)))) (q (q (q (w 0x49408f804b021a 0xdf43e680890fa6 0x3c5427587ef030e 0x1f540d083ed0042) (w 0xc8c0bc86d08043 0x3d655d8dd08113 0x4da086c42f03e9 0x14bc68641378e8a)) (q (w 0x42608981088343 0xe720d1c51f0371 0x446b841a58306 0x7d62d487568373) (w 0x2f22078c6c101e1 0x189c5aa42018022 0x84606684ac841b 0x2f8a112c3830fe5))) (q (q (w 0x63c0f542378bae 0x39e00e80e683d7 0x392024c6c10091 0x4404c40e584ae) (w 0x92635f82a68133 0x66a153c5ab0a8d 0xebc105419b8026 0x2ae11980aa8417)) (q (w 0xd2027c555009d 0xa2c01a42338512 0x6d60da80348513 0xd2145c5c10069) (w 0xa1401a428f851e 0xa0e1418034850b 0xd203ac0750069 0x81401a407380e6)))))) (q (q (q (q (q (w 0x7ee0fd8034840b 0xd20ebc1d70069 0x6f401a41d983b2 0x81e1038034837b) (w 0xaa01ac2030069 0x17641f8402b885e 0xde415c83748407 0xb8e0f687ea8573)) (q (w 0x15da173c531098d 0x2121c1c4350376 0x9bc2bb85e7034e 0x841f683f30d62) (w 0xe3409f847d0706 0x9be14d85a0810b 0xe1e13886b10aed 0x2a424584c50921))) (q (q (w 0x61c29d85050a02 0x841c5842f06fa 0x67c3f78493027e 0xe761f080208153) (w 0x175420d818b1595 0x2e745cd8207131e 0x113c222866d1a1e 0xa1431b843d087e)) (q (w 0x61c114853f04a2 0x185c1ce86c108d6 0x2a43f480850676 0x279c3e6837d085e) (w 0xf9c1c586f7071a 0x1fbc0cf83ed07e6 0x35e45f740a98042 0x8ac507837b04aa)))) (q (q (q (w 0x61c19287cd0392 0x2140d380211d7e 0x67e387819f0fde 0x69c2bc85e70e01) (w 0xe0a0e4c6b11bae 0x1b1c137420784e2 0x9be2dc87d284a3 0x18bc3f283890b35)) (q (w 0xe2e3ec838d13ce 0xda460c89b10fb1 0xe2a1cec9e70042 0x64a1c5c9e7061a) (w 0xe2c3f685550cc6 0xe1c3e9826f0baa 0x26c43ec86c1033e 0xdf429b8187064a))) (q (q (w 0x841c6813f13ce 0xaaa1cec39d11b6 0x1d1c584804909da 0x1f62024c4bd08ea) (w 0x279c0e480491356 0xe743f7838d027e 0xe2a024c021064a 0x8402486c51362)) (q (w 0x7264ef80208093 0x1c02155c6b10af1 0xf8c6d4839d8bf2 0x22c51d87690ece) (w 0x325c1d7c0e301ba 0x1fac08083751296 0x61c3e6837d056e 0x840e487ef064a))))) (q (q (q (q (w 0x70a024c0490fd2 0xc9476580e301ba 0x70e5088255030e 0x1fb41f0c6bf0715) (w 0xe1c3e981c3009e 0x26c451187d9033e 0xdf40c3804911b6 0x4fc4f380210f9a)) (q (w 0x1260e487ef071a 0x2c5a0cfc8db05d2 0x1f643a387370c5e 0x48c07b851f06a2) (w 0x152a0e1c9e70692 0x70c01083750656 0x303a0e1c04905c6 0x1240f641c9970e))) (q (q (w 0x1d1c25e80c8870f 0x70c03887ff08c6 0x248c0e443e793ce 0x1f6436e89ad1776) (w 0x1f341c387eb07ce 0x1f4c03880210352 0xe3402481c3040e 0x71a0e1c9e7027e)) (q (w 0xb34168829904ba 0x70e2b481c2838f 0x8943bb80030a9d 0x47c4318027059e) (w 0x1a4c14884bb01ee 0x19ca001c4ff0926 0xb0419d820506aa 0xdf40a583890006)))) (q (q (q (w 0x2e6c5ce86f70f9a 0x14ec29f8419087a 0x38643ff828f0a6a 0x81c137808b0fa6) (w 0x1fbc0c389e7071a 0x4fc024842f0386 0x52e0cf802108ea 0x14fc20c85d50325)) (q (w 0xcac245814a840b 0xdf429d8205062a 0x1fbc0c380210092 0x136c102414b8386) (w 0xdf427f8a5b0712 0x1fbc0c384750042 0x1fbc0c3853b0386 0x14d400143558386))) (q (q (w 0xb0413787d30116 0x122c1c480850832 0xcac19484db0a7e 0x81405483150636) (w 0xd543f5853b0296 0x1b343e6837d030e 0x67c0e187ef0042 0xe23a8049085e)) (q (w 0x67a042c3e10fb1 0x6741c440a98b72 0xc1c686c704a2 0x1faa0a5c9e7061a) (w 0xc34042814b19ca 0x21600187e913ce 0x1c5c2378ba70edd 0x4045ac8a890942))))))))) (q (q (q (q (q (q (q (q (w 0x52e2aa8c610752 0xa9c237890b0fcd 0x67660e83a90ede 0xdf462d814b05c5) (w 0x1fb42aa80490352 0x1fa401080a9010a 0x248c0e340038006 0x21636e83511306)) (q (w 0x12410380030fa5 0xe4f3813f071a 0x2a6412814f1009 0x34d209fc85f1221) (w 0x52e02a83a90242 0x53e14d830d08c1 0x56c52441a9851e 0x6dc23041c3964e))) (q (q (w 0x393c102c289038f 0x70c030805b04a3 0x2c0c0ee8b271492 0x21a4128406190d2) (w 0x18140a141dd8226 0x77408980351c9e 0x15642ce843313e6 0x2c9c52481c30d8e)) (q (w 0x2da01ac8691606 0x70e03f823300ea 0x7b20eec1790249 0x84050883118ae) (w 0x63c05981c3011e 0x35c06c81dc8043 0x20c40108229026a 0x1f5415284790142)))) (q (q (q (w 0x25443480751c7e 0x2dc03380b3011e 0x10bc1604021831e 0xc8c46681de8167) (w 0x18401a40d781c2 0x1860bc80d6806b 0x6fa09ac8dd1252 0x3b634c868501da)) (q (w 0x25920dfc2710cd9 0xa1411441dd8c4a 0x146c08d41df8512 0x180c1cc85748237) (w 0x203470a8ac684a3 0xa960f688b684df 0x404544857f1471 0xa4405942e38cf6))) (q (q (w 0x1564145857286ab 0x137c08a437d8d62 0xe1e19089c6822b 0x21421c4c3691895) (w 0x3bc56e438d8a62 0x31bc1c488fe87c3 0x42c47e839f11ee 0x14c40a683e11582)) (q (w 0x11d435386b7109e 0x53648082e9071a 0x802058c4750161 0x6f44d143898692) (w 0xf861458559071b 0x8721f3c39f1581 0x153a1f8c995179e 0xe8c59643f384ba))))) (q (q (q (q (w 0xfde23a8c7487eb 0x67a01bc03b006d 0x5c409781310136 0xfec3de409b82da) (w 0xcc018898a825f 0x5b618e8cd88263 0x67e24f841d0939 0x56a18eca811b55)) (q (w 0x31220adc29b0516 0xd4c07443f980e6 0xfee214866e81d3 0x3934236840303f9) (w 0x7f621586e90c0e 0x240c1b58da3111d 0xf061e084c68813 0x106618681db1c2d))) (q (q (w 0x15d21fdc3fb0961 0xb1220dc2710376 0xb16360851d1746 0x21741ea84170339) (w 0x16cc1d4888118b6 0x180c20d419d8aaa 0x7dc15344179e02 0x22fa0fbc85912ca)) (q (w 0x281c13242a78b7a 0xb12132c62f11a6 0x12f45b887370866 0x45220ec51d08ea) (w 0xa067c4a3019e 0x5600f801b002a 0x64024401b88ae 0x5200fc01d0026)))) (q (q (q (w 0x12f45e684df15ce 0x2d40e280ac8093 0x1864665897304ea 0x204119824e822b) (w 0x6dc2b941c5836e 0xd940898642836f 0x3a941f1441f8a62 0xa440c482c08843)) (q (w 0x44416680c70006 0x12c2063c47f01ee 0x1cdc34b82ef18ca 0xbb2177c6c10e6a) (w 0x7b445c42ed9bf6 0x370c32e8b828857 0x106c2c78695031a 0x63613885310706))) (q (q (w 0xbf221cc4fb1b51 0xd2c6d4855b0a9a 0x3afc19283a506ea 0x4d609a88308887) (w 0x38b2222c4f3104d 0x2b4400a435986b2 0x120e3a385c708fb 0x292246c0970029)) (q (w 0x6ec200801508ae 0xa02052c74704e2 0x10063ce8b611d2e 0x47a248c25d1a81) (w 0x98e161800504c6 0x270220fc759083d 0x204c463834b04fa 0xa46fa8293141e)))))) (q (q (q (q (q (w 0x99c5f7449d830e 0x204c1ba8255093f 0x12b61928187074a 0x1c520e2c60f0389) (w 0x39445f744af8c9a 0x1442258c16d0562 0x187c54c44c1833e 0x2d942aa8b750066)) (q (w 0x101423244d38bd2 0x20405b8df3049e 0x216a26dc233080b 0x5226ec29b1292) (w 0x368c39f81fd0a2e 0x20411980b683fb 0x1afc60644e98316 0x106434a8cf68a07))) (q (q (w 0x44403245138d7e 0x1961dd81e100e6 0x1d82125c2330495 0x26fa003c78b000e) (w 0x13721ddc5351ab6 0x280a26ec30d0c5e 0x2acc4b6850303be 0xc3431786bf0a4a)) (q (w 0x2cca281c74714f6 0x145632b865504ea 0xd9c04a828304e5 0x1ff204ac63d03b6) (w 0x256a141c7951676 0x2e8408345178816 0x149e23582288a47 0x22e22a1c29f148d)))) (q (q (q (w 0x1bbc00a454586ca 0x1b043a385c70e6a 0x18dc23645478a3a 0x152e3608f6f03fa) (w 0x1d1c53d82a70029 0xbb465b42a78c5e 0xbb60c382931576 0x131a2a6c6cd1c75)) (q (w 0x131e1d183c913ae 0xaac21984871289 0x154c38484670376 0x131c4b28583121a) (w 0xd2439d86190a7e 0x61c37484750d82 0x2662155cc431232 0x33fc332455180e2))) (q (q (w 0xe8c2a8812507a6 0x2e6407b80fd0976 0x283c6c8809d13c6 0x280448c82ab169e) (w 0x1423a86c1030e 0x1b343ac805d0a9a 0xaae2988c430ef6 0x13e42f182831045)) (q (w 0xd2c1a7873b0c32 0x23ec37486c10692 0x3b32141c53111fe 0xde43b38279125e) (w 0x1ac0378283169e 0x23ec23a86c11856 0x1ff2141c53111fe 0x3dc42c488230592))))) (q (q (q (q (w 0xd3c39d861909f2 0x23ec37486c10692 0x3b322b3c53111fe 0x2e6413c80fd0016) (w 0x159c5a7809d06f2 0x14c447f8283098e 0x13e4183400b91f6 0xaac47c800b0507)) (q (w 0x1d6402e8c43000a 0x8cc553405d8d9a 0x1cc404b842d1b86 0xaae0668c390e6a) (w 0x10b6039807513cd 0x2a7c2b3c9e31da9 0x2d3c5078d911ee2 0x13e41a48619105a))) (q (q (w 0x15a60c38b39139e 0x204c2ea80ab0df9 0x32dc06c82c1062a 0x162448682c90376) (w 0x1a6436d861912ca 0xd241a587350e6e 0x377460740ab885e 0x2ac11f8d91013a)) (q (w 0x14fc227843f098e 0x15342b489330a6a 0x280448c88b50a62 0x17400286c1030e) (w 0x208a055cc430ef6 0x45459d818b0ffa 0x23ec615806700de 0x1864660880311f2)))) (q (q (q (w 0x2d221fcc4311fe 0xb040c5826984d2 0x1ff403380d91046 0xb240dd8123023e) (w 0x131c4b2858911ee 0x1e54401843f087a 0x18646658a2d1982 0x1cd439b86990db6)) (q (w 0x11d436083490696 0x10bc47d8531019a 0x240c04588ff1bea 0x22ac00288f90016) (w 0x101451942c19886 0x11fc0c581bb085a 0x200c41180f711ee 0xae418a84d304ea))) (q (q (w 0xde45828cdb1bba 0x2c48182c106ea 0x23fc02e80050a9a 0x23ec455853111f2) (w 0x2562005c0ab1886 0x2ba408b80e30ab6 0x28b419289fd1d7e 0xb261b686fe8583)) (q (w 0x370c228833b09b5 0x31a1b3c0cd06ce 0x4540b8843d04d2 0xb241b387371996) (w 0x240c16080e7085a 0xaac34286db0dd2 0x2c0ba8307034a 0x23fc47c88ab0a62))))))) (q (q (q (q (q (q (w 0x33436080ab11f6 0x10cc233400b80ba 0x1ba423a8a5b14ee 0x2c366841f0016) (w 0x138c00a400b8a62 0x2ae27a8da300bb 0xfe2063c32b0381 0x122400a80030106)) (q (w 0x231c18b82ec819b 0x36a208ac1870052 0xdec4ed81c1845a 0x3743b38dd1141e) (w 0xa4c0148abb022a 0x1448e88b90116 0x22c3b34269830e 0x27f40148da901ba))) (q (q (w 0x9a450883a5095a 0x35dc002870f030e 0x1cec2558a2084d3 0x18d422d809704e6) (w 0x28e400a83490396 0x45c14784f712b2 0x13942218175034a 0x27f441180dd01c6)) (q (w 0x23e4455890312be 0x7c0558d7704d2 0x7e002800b0d82 0x155431584fb173d) (w 0x7ec4d18911027e 0x27c13988130396 0x3b4059837f062a 0xd2c39d85990d32)))) (q (q (q (w 0x2ec3878349069e 0x27e0c48929082a 0x1ddc4f185510249 0x27c5a7809d06f2) (w 0x77c25480030046 0x13dc00a86351566 0x1b0409e84e508fe 0x61c045864908ea)) (q (w 0x8a41028910813f 0x18dc330813912ca 0x1cec0b98ad10c32 0x84c50740ed8dde) (w 0x30da09cc187169e 0x4ec00a8a5f082e 0x4e41a4817301da 0x8ec02d8063047e))) (q (q (w 0x5c08884bb0746 0x24a421784750d82 0x27c41881870116 0x14524891d1172) (w 0xe7c0c6405b8156 0x8b45b2891101db 0x1f746d48813171e 0xae40018b6119fe)) (q (w 0x3dc085811f10c6 0x24a4324805b0782 0x27c41885350116 0x61c002891d1172) (w 0x27c27e80ab1492 0x292445c891d000a 0x16e005801f0156 0x27e6af805f0975))))) (q (q (q (q (w 0x4ee0dd827108c1 0x14fc5cd84c703ed 0x1c3c2aa8663173a 0x4ea09fc5b3030e) (w 0xedc25d805f00ae 0x2efc26388a480af 0x1b0409181251856 0x13dc00a405f88ea)) (q (w 0x7ee40d81f789ca 0x1fec102c18b0335 0x22b4027805f00e2 0x7ec254800301da) (w 0x22bc759881b08fe 0x7ee00284750d82 0xa3c109c18b0199 0x5420b880504d3))) (q (q (w 0xa139c4e508fe 0x357c04f82e70216 0x209414780ed0276 0x11d436082730fe2) (w 0x4fe527813e813f 0xc07682051009 0x27c25484fd08fe 0x17c0338071027e)) (q (w 0x11d436085b30116 0x31c0fd80ab0c92 0x209a04fc187000a 0x116c24d413f83ee) (w 0x17c0338071100e 0x77c0768eab0116 0x18d42548ab30006 0x27c413847f027e)))) (q (q (q (w 0x61c02d80c703f6 0x1400584750d82 0x9a4401405b803e 0x139423f805f00e2) (w 0x121c078409f827a 0x1e6209fc18d1e02 0x23dc5dc87650802 0x336c4f1834b027e)) (q (w 0x22c04f88231586 0x240c47d88f90c92 0x3ab445580050156 0x139414780cc813f) (w 0x5d418381a501ce 0x814401409f813e 0x11fc02f800300e2 0x1b0423a84a9027a))) (q (q (w 0xd2455b8b82827f 0x4fc411832b19b6 0xa09fc6350116 0xc1c0d280e70336) (w 0x27c254813f02ea 0x16c75688ab1206 0x7c00284750d82 0xa00fc00b0156)) (q (w 0x4e00e80130032 0x6645c895f0821 0x762768ab11035 0xd245c186db1385) (w 0x33ec07b801d12b2 0x2dc42198c050032 0x12f423a82c50d82 0x7600588090016)))))) (q (q (q (q (q (w 0x20c44a381cd0ff9 0x1445c891d1252 0x20140c78f1c80b7 0x27e08589e7073e) (w 0x2bec035805b067e 0xe3c27680f707a6 0x10bc0f684bd1582 0x2fc04f405b9886)) (q (w 0x388c65281cd03a2 0x246445a882d128e 0xe3c002805b1242 0x13b42518ac103da) (w 0x10cc602801d085e 0xf941d1823b0852 0xb145d18b7101ee 0x1b040058cfb097a))) (q (q (w 0x2e0098c4308ea 0x206a00ec18519a5 0x31a02dc00501ae 0x45c4ac409f8302) (w 0x72c17a40bf9426 0x3dc4ac8a390692 0x1b0431d83b50976 0x5e402d40c788ea)) (q (w 0x119c20f405b9036 0x296a09fc54d0d9a 0x2c23a813f076a 0x4fe2a688090a9a) (w 0x37d405ec0bd0ff9 0x23ec45588230116 0x63618380051402 0x20b447f809f1265)))) (q (q (q (w 0x119c0028287031a 0x1fc11980ac831b 0x10ec1c5846900ea 0x5740b28dc30216) (w 0x12ec31d870f0952 0x26400986c1076a 0x2c23a818d0c76 0x2dc42b780ce8133)) (q (w 0x11d436084bd1746 0x355a056c013085e 0x2b404c40cf83c2 0x2e005813f03da) (w 0x2a3a00fc013003d 0x2cec51c40999f12 0x166420c8a208217 0x4fe009862f0402))) (q (q (w 0x3a320b2c3550595 0x13dc05980150d3a 0xc340c6c4e508a2 0x311454f41fb8026) (w 0xc5412981648403 0x36a41ba83790272 0x22c0fd88310402 0x22e449482e1030e)) (q (w 0x122c0c64139800a 0x3464002809f1036 0x59600986c108ea 0xb2a0c6c0130319) (w 0x7ee14886990712 0xc5450783cf1025 0x11840e581fb0166 0x22c02f806700e2))))) (q (q (q (q (w 0x27c245818d1052 0x11d468c8649030e 0x8a419d822b03be 0x144c31786c11566) (w 0x4c00580ab061a 0x63605d818c80bf 0x1409c805f02c9 0xcec11584751a32)) (q (w 0x18bc3608ab30452 0x153400f830d0a26 0x17e009800b0156 0x36a409cc08b0401) (w 0x22ac481831102f2 0x63402f882311f6 0x2acc114822b0676 0x7c317830d0a26))) (q (q (w 0x2c05586c10a9a 0x19b202fc013000a 0x26400a860b0806 0x2c9c0ef85a7018e) (w 0x8a411e8b110156 0x144c31786c11566 0x4c00f805f0016 0x2acc114823d1d6e)) (q (w 0x18bc02f86c10a26 0x266009801f0016 0x156415f81db0a4d 0x3ada063c0131ad2) (w 0xcec0c689a5013e 0x2c9c2898ab30452 0x18bc04c842f018e 0x1402f85a7003e)))) (q (q (q (w 0x2c05584750d82 0xe345cb401f8026 0x75c18f85991d36 0x9c405582210c6e) (w 0x154c2c1405f8026 0x1cec15186190e4a 0x29f402f8a210452 0x2c23a86c115fa)) (q (w 0x6da02fc0130d62 0x1ac4138805f0c0a 0x8e42a985551222 0xd9400580ab123a) (w 0x11d40898a5b0746 0x9541d2849e80bf 0x266192837b06ea 0x13bc0ba82c30e1e))) (q (q (w 0x8ec0b884930586 0x44c1b2847514b6 0x2c26e801f00be 0x12b4756405f803e) (w 0x2c055870f1492 0x124c00f82c309de 0x284401c416580be 0x167401a85990692)) (q (w 0x169c0b2862f0536 0x2c05586c100be 0x7e00f81ed003e 0xa7201cc15d0839) (w 0x12401c805f8026 0x2c00f874719f6 0x1ac41f3400b8d82 0xe60f88a5a803f)))))))) (q (q (q (q (q (q (w 0x232a005c5310015 0x29c0e440498536 0x123405a415d9776 0x5205ac18b14c2) (w 0xa3c53080b508b6 0x17644c184ee82cb 0x98438f41718bba 0x1c3438f418d86ae)) (q (w 0x14bc73b41b78e32 0x44c22d80970956 0x26a04bc0130316 0x4c03e80811b86) (w 0x5960c581648137 0x3a5c09287fb00ce 0x1c7a0ebc18709ce 0x84a0edc5090c4a))) (q (q (w 0x25e050828f012e 0x28ba0fdcc251019 0xadc45a420584ae 0x88603983468427) (w 0x19a20dfc601037d 0x13cc47c42398a5e 0xd4476383f084af 0x7161a081c484d3)) (q (w 0x11ec29480390431 0x5201cc0130316 0x10b2139c45908be 0x8cc27481f10206) (w 0xa081c0130432 0x202479441f180e6 0x2ba10cc82f01c2 0x7ea057c23b1ee6)))) (q (q (q (w 0xf8400141fb830a 0xa7623a86c51a32 0x143a151c6c51a31 0xc2c49b42ab874e) (w 0xb2650089308583 0x2ac16042e19202 0x3841918f691272 0x368c76740ab905e)) (q (w 0x3294107812485cf 0x83e0708323030e 0x124c08380c10289 0x494025806f11b2) (w 0x3841918187194a 0xb84480882f0156 0x30627c89368157 0x26c5ee41459362))) (q (q (w 0x13dc03a8015170a 0xa3c272818b016a 0x14fc40684ff087a 0x24e40c38e190a76) (w 0x2d648081450137 0x2aa04bc4e7012d 0x8a2055c2e1016a 0x4c22840b58026)) (q (w 0x8a6009846c828b 0xd6a170c01307d9 0x4c1bf42ed8026 0xc7e0098e4e85eb) (w 0x28da19fc0130d19 0x4c77743418026 0xd5600983da868f 0x370a169c01305a5))))) (q (q (q (q (w 0x4c04843578026 0xd6e009870a8123 0x9920efc01303bd 0x4c0fe42658026) (w 0xdfe009850283fb 0x3b21c4c0130a95 0x86405540138026 0x3b427680aa81db)) (q (w 0x11d467984668157 0x86625f80aa81db 0x9ae45d826b1159 0xe2e0088a011231) (w 0x17742778d171259 0xc8c7b4820e871b 0x235424984f9105a 0x27da107ca01126a))) (q (q (w 0x9ac45c43b5867a 0xe346558393056e 0x31bc489426b8926 0x9ae135893b071b) (w 0x9ac49a89b11265 0xe2c1078755076a 0x14dc10c80ab0d76 0x2c639e80b0841f)) (q (w 0x9ae10782190156 0x3414026801f068d 0x13f4077801e868f 0x13468281b913ce) (w 0x3be29b86bb0a62 0x388c405818b015d 0x3c4a28cf301ee 0x2f5c604803b0082)))) (q (q (q (w 0x2aac06c815717f2 0x3bc23a86a7064a 0x1aec1358a011266 0x86410780f10a6e) (w 0xb8201dc0ab0022 0x13611c804d0342 0x241465980f701d9 0xcf415b80cb1156)) (q (w 0xfd41df40af8d76 0xaa430d84750d76 0x13ac47b88f9120a 0x13ac47f8011015e) (w 0xec10c80ab0162 0x26c450489fc815f 0xed415b87551452 0x26c41c640b18d76))) (q (q (w 0x24d2058c1970162 0x2c60cb80b11362 0x65c0a684fd0435 0x5d455140cb8156) (w 0x1d1429c82ef064a 0x4406582c50a3a 0x2bc0588475032e 0xee05582190076)) (q (w 0x2472057c23910a1 0x3d2058c91f1362 0x3e40378dfd0ece 0x24ec494811f024a) (w 0xc2c14981870116 0x13940268f008197 0x2ba026c01f1062 0x3bac02689b11e66)))))) (q (q (q (q (w 0x32c06c80e1003e 0xd1a026c4bf0d76 0x14ec55584ff01b2 0x1aec02688b9064a) (w 0x4425f80b1000a 0x26c40cb404d830e 0x134076c905015f 0xb6c25f83a1056e)) (q (w 0x37440e689e0809b 0x3b9c06e8dfd0ece 0x22e4494808b0196 0x440588005030e) (w 0x388c40840ef9362 0x12241fb8bfd01ee 0x20cc020800f006e 0x3640708eeb17f2))) (q (q (w 0x2c407788bb0196 0x1a9c1d082b7000a 0x1aec0088475097e 0x3b2007c04d0a6e) (w 0x12fc35383a11a36 0xec055800f06d2 0x3c1b48c18801f 0x371a007c0ab0076)) (q (w 0x38340ac839f037a 0xde050842d021e 0xde01b81c50681 0x13fc01b84b9105d) (w 0x2b34179817d116e 0x174448d8adb101a 0x3a7c00788f11262 0x243c2c1867d006e)))) (q (w 0x22dc27f83a90c36 0x203456682f302fa 0x24dc2e8891b15b6 0x3c47889311272) (w 0x174448d861b1902 0x24c400788f1126e 0xde49c89b11272 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,9798992004),(2,1491011),(3,119989651124392437494104068),(5,17114521721),(6,17047003262),(7,14429388853),(8,2040039),(9,9408924971010578489396),(10,14631420108),(12,1135030813370318901),(13,1085491219885859020),(14,6509723665),(15,1031443076353261701),(16,623989789551854771601973280892),(18,270233571774644229),(19,2147663877),(20,30240126795781),(21,42540468488704678120736754390113878068),(22,360305563516649477),(26,76170886749221838834835561),(27,1144050660901060661),(28,69521315270119999340257425),(30,563017030140936269),(31,68723436609568),(33,1751958533391704108),(34,572015431221960733),(36,9408924972660920205495),(39,544992186538917895),(41,25994524856640257776566276),(43,40878649498144284453102837642296352820),(44,1026907036435193956),(45,819740901202378805),(46,16980230348),(47,1148550411634614487),(48,58278545891357),(50,127008022601863),(52,17593662578695),(57,9731907719),(58,9731907717),(59,4685981958661636489263),(61,16979533911),(66,38388006963242143821783062),(68,387345855394586644),(69,3691249671),(70,3390080793744088858916265813238012479551881221),(72,631423173033954123608812273836),(73,53330475188253),(74,140203236122769),(75,9335137987017011601553),(76,4649142514805968904224),(77,74962293115110776839798881),(78,4161118240),(79,68725986836509),(80,12282208403),(81,8523726907),(82,77077913362524162248540212),(83,38388006936217795735076881),(84,1026901535856230416),(86,77077876478043214352932916),(87,1135044003818635317),(89,846774597487591476),(90,12483674284),(93,10537312308),(94,279806487847933670800413138950),(95,562984041973194773),(96,136349978951800),(98,459414994439020564),(99,631423777976546842382217920564),(100,9445881507353825247377),(102,65894058020277164241469585),(103,9076843046387410722951),(104,10470162465),(105,16644776003),(106,436896996301971476),(107,477417847942021149),(111,14647012062339306545173),(114,572014334193311791),(115,77077212075463598836686900),(116,69827377815599),(117,10000425012),(120,1148544363515281623),(121,10000310324),(129,4868347824397788202086746754883729),(130,26296165952681512649531396),(131,25994340335139282386731012),(132,100615448461398),(133,14647012062340917280772),(134,103365100068916),(138,32040334685952308727422996),(141,9150598493086072537208),(144,3556950021),(147,1121530463808921815),(149,4685909891718528278549),(151,2271892347914856037619194072154128),(152,37936842579973),(154,138548935098421),(155,1148554810285105371),(156,1823994136660017181),(157,8892362064610836152372),(159,5172638445068806067162994609471660),(160,5192928279894509769247105644683286),(161,1085497268072390820),(162,103915527053364),(163,698090929738981388),(165,215423027704163261301594963986),(167,8892371075659052908680),(168,9408956492909435781240),(169,1765453937969848326),(170,9150287691928849317943),(173,127008962560183),(174,172884214058002181004325378918828082561056),(175,68727060406301),(176,77078319244940828349309135),(177,1116978477548347414),(178,1085487367500996744),(179,2150187976495581556580910224474151),(180,7896026165962896482324),(182,68723436593172),(183,74357719601440902301278263),(184,8523702358),(187,1139534415144861724),(191,6509797393),(196,11074052148),(198,572008833413980207),(200,68727060865053),(201,37782510936674313209085984),(202,2150098844208105591415719610859524),(203,138555176222816),(204,9408924972660919164967),(205,631422265453848430383857705012),(206,2555893131644070396427414712893494),(207,47834259382294),(209,122609976574048),(210,15033565217),(212,8892371075658247446664),(213,3984965149814423920645),(214,1135037413527748797),(215,1315079681447600132),(216,1315106069726666756),(217,77077913376038259933241399),(218,11611185285),(219,4685968442361840410644),(221,15369281588),(223,9335137999664482746544),(224,14905446627756126642213),(225,936843840987472005),(227,8560320671284534231176),(228,314473646348532921974772826128),(233,1324087980348203014),(234,1324114368627269638),(235,76473450241010273658257428),(236,11745419399),(237,572013784035090494),(238,4685941425715100115014),(239,16174760113),(240,15503515783),(241,123314344747334449358192672),(242,1116972981668618360),(243,572025875844210720),(244,38388006967747942606889026),(245,77379554463065164028715141),(246,1499188),(247,1035927981531652230),(248,80274080735364),(249,11953958589105315053572),(250,508963389520404559),(251,1687709),(252,2576170584953502769928000296812610),(253,9150233644883486949393),(254,77078356160951922378596404),(255,4612194982366663901220),(256,14942159967518860746758),(257,20937612838342158098752097203698122770),(258,33854018585804027250221100),(259,1085493419445878836),(260,4612235519711314026529),(261,572025879065714767),(262,4685941425715099918383),(264,72544109497576520995094580),(265,136905304703030),(266,1806001728584532012),(270,4685981958661636407358),(271,16711950460),(272,891813341600817287),(273,572019281995743291),(274,32040039488516880866050069),(275,1819524075560099884),(276,139100905914420),(281,11879686289),(283,277331515718263861816842534956),(284,125909048418501),(285,15436669071),(286,132506655170733),(287,468430990793367584),(288,38387564205351728073539616),(290,68177841971287),(291,1842040974185308206),(292,77077581330138584218648710),(293,7637731257222756966536),(294,138554573168781),(296,1085495068914720932),(299,1139537160098857056),(301,4685941425712012869679),(303,136905774579798),(304,61026586763311),(305,1787959292192882708),(306,633902378396466153429483135184),(307,8389091381),(308,534855081420070523736198406197),(310,572024230469099567),(311,9150233644884560773190),(312,16175145189),(313,123709689569425),(317,14905446627756126642193),(319,1026938370905677910),(321,16980377633),(322,16174686383),(323,16107815069),(324,16174686381),(325,15638257893),(327,16174686353),(333,15503646887),(334,1040457422903894162),(335,12550823988),(336,12013690932),(337,1040453574143393927),(338,136347495350324),(339,9408924972111030395086),(340,136904230830134),(341,105784809677957034024812615),(342,1148518522240155798),(347,2039991),(348,3911007015290383106070),(349,42374010715946587046437488984683856004),(350,1787985682753929225),(351,1085494519158644788),(352,1135043453592707092),(354,77077507516135194125549774),(356,136355548954721),(361,9445818460806795747517),(362,9194176534),(363,38387305919393554151768084),(364,572023680042459191),(366,53332421566486),(367,572025879736582199),(369,463925193283657781),(370,38387859393793699971702821),(371,9408979024653212901496),(372,2039860),(373,139104932773974),(374,12819292332),(376,571990141984759834),(377,136354877808745),(378,1148513574035103796),(379,33539064520726),(380,572015433638223927),(381,5755942663878540451868),(382,17614360195764928077464281604348329988),(383,468430992873742368),(385,1080932088410931287),(386,4161241117),(387,15033663521),(388,8892375605649576943782),(389,8389042196),(390,16175145191),(391,1148557009711145135),(392,8389115933),(398,1393962651480716977909279152454272982404489260),(399,72846340961463739788607638),(403,572015433302335517),(408,2576175541549400078894363407040573),(409,307041168527758110209454997532),(410,9002853371271070253108),(411,139100906020916),(412,34156065568772145859969028),(413,11611185204),(415,76473819441645366543835308),(417,5152328798668263857952305454391436),(418,139654083887201),(426,1040453574210543748),(427,17114325164),(428,562982942327283732),(429,1153061708514320556),(430,6979977283),(431,9408771827179080302737),(432,572025875709927444),(433,1139537163924217958),(435,5172608727856926215956153263783988),(436,16712081641),(437,1139533865389334624),(443,3837386693622570016800),(446,129757876101284),(447,140203907670241),(449,1044961022799544372),(451,62126568153133),(452,9408979020804116897844),(459,1459221259950268420),(462,68724644610093),(466,68723033874464),(471,11419163613187715116502555921700439993246915149845),(472,56630687752199),(473,98531291680774055686422596),(474,1153058410315161816),(476,14161658060),(477,119687825583443839308808224),(478,126458200178887),(481,126458200121478),(482,1139536064412590180),(486,1139528363938881564),(492,12913153249393488019533),(494,4612235524109293625421),(496,15504023685),(497,15053020595190753755202),(500,38388006967750140556230711),(501,1040455223880638614),(503,1148554810352066750),(505,33551602663448636805144582),(509,42540285934638239994083937033620414640),(511,563012082808430652),(515,72543961599320227121758308),(516,9408924968255692415072),(518,7315234848),(519,139104328728733),(520,138553565610012),(521,1139528365683712054),(524,1108018014988288175),(525,1085497267937902644),(528,279806488733480985624857493553),(530,16712114228),(531,139102582915100),(533,138546787041332),(534,131951194415241),(535,2007092),(538,16443547700),(539,4706091024053079385222146354610231),(540,1000287592114184734565871312945),(546,1139537164662259740),(548,4686036001857030864941),(549,144296673259828553376508853785938282823686),(553,14905478176593018093597),(560,1044931881714614408),(565,77078097897519442973646900),(569,1751949738842415122),(574,9445881518898026217662),(575,118208037281844),(576,1148557009375043636),(577,9408947495606456778942),(578,125358822285364),(580,13825712261),(581,81922609283100),(584,33551602465288054177587206),(586,69825901289527),(590,279806489213181894436265058357),(594,103910358892573),(595,59243416400315122732539956),(598,4649142514808854593589),(599,34156176262752334801936391),(600,171523084265780065543467763242172378611732),(601,999917878962077846),(603,2576175536713659888931101622157374),(608,866596112205286806849086701590),(615,123709420437590),(616,16643448885),(618,572019281995685910),(619,9372081028507381825638),(620,172884214037719771400895015378371196846102),(621,4868332958839897586125880188608648),(631,7181353014),(637,468429893160804397),(649,1148550411634589871),(650,396184641297983610593089519720),(651,1135039063399112893),(652,53332622368789),(657,2109625644049722230233499940569092),(662,1134975282261442614),(666,6510190624),(672,117653516034101),(673,74357940935341591244529716),(674,1148556456263385142),(675,9408924968811555815614),(676,122408425186410818081144864),(678,12214804533),(679,32040297616812779986280454),(680,33852358140129020014116873),(683,2474706541639984282934696663859250),(687,68726724984883),(690,18611342091828325623268568281328533508),(691,1000287592114193721423624019997),(693,2617507847),(694,139102583201888),(695,8523409190731657134287),(709,9076694405056833142919),(710,391847256132943900),(712,9224480049372071608498),(713,34088887181333),(714,5192928265382676990855906528378902),(715,8301953676907440742550),(722,10847144912743133528070),(735,38085775481295445132951596),(739,1148550411231813822),(745,62128917274711),(746,8389353532),(751,38387896242237055963684886),(752,8560329651539981877303),(753,508967238012370989),(754,554003234286264358),(757,279807395833728110513388732462),(761,4649047937567345532983),(765,13429734148748914294828),(767,9445881440825787473975),(777,69825297080375),(778,1135039063399170220),(783,4169432591651031146543),(788,13503521126143398363185),(789,13503584177088541343790),(790,13503584176538181550126),(817,3837386691975785865248),(819,468430992672677956),(837,18777495633400469678147806670021476400),(869,68723637919792),(872,3173137251242355195924),(904,69825901322327),(906,495453140528324615),(910,6509740049),(913,68727664525357),(918,572025879132741702),(919,136354543026296),(923,1153061708313116862),(928,1085494519158989007),(941,1751936540138848260),(942,6510329885),(944,1787965337157812228),(946,1751958533056086060),(947,1823994134176776196),(948,1842008532686258180),(951,2555860939762476901350322098241602),(953,3350799),(955,19949194611137382822494212),(957,131948576833633),(958,3219739),(959,3350811),(961,3252517),(965,3252519),(967,3350823),(968,1769972931565568044),(970,1783483730447679532),(972,1819512527466643500),(976,8191322747111268819079),(980,3252549),(981,3318085),(982,1463717712080592900),(984,14794766178158820032578),(985,14942340130748496445506),(986,14610298737421724516418),(987,1801492083522560018),(988,1837518131762454546),(989,224307217989731),(991,1107986124787589149),(992,3318097),(993,67625804152854),(994,3318111),(1018,53332153065504),(1022,279806487847933670800211755014),(1028,15101255863),(1033,6510051376),(1045,10883876258658174255110),(1056,75566866777478066511241399),(1057,29140346839060),(1058,34088551882759),(1062,8523620439),(1067,54981420294173),(1070,57181383213061),(1071,544996034964398118),(1073,30239724142614),(1082,1117012568181407864),(1088,31435871780660139377737737),(1113,7583809553),(1123,32989040254996),(1125,9408924972660920205478),(1127,2555893127714840090222488850104386),(1128,68727060865041),(1133,1116972980930379896),(1135,140202699489376),(1169,68727664844845),(1171,8389492795),(1173,468429893093924934),(1184,69827377741886),(1185,70126220757660545743331415),(1188,1071984270166614182),(1189,47832447057940),(1190,572024230469492798),(1194,139653077254172),(1195,51682885484599),(1197,1135039063399170237),(1199,3691421725),(1201,164714279950016639465063052577125869699076),(1205,1153058410315186401),(1207,57180443664405),(1210,963856087936049173),(1215,69827377872958),(1217,69827176546359),(1218,4095641094161963606038),(1219,69827377741879),(1221,30240126828564),(1223,262470492037476332793191841836),(1224,1769950940997263366),(1225,1108009218291196054),(1226,572019281996005438),(1229,77078245480472634096861318),(1231,138551150108828),(1232,69825498669118),(1237,8523849788),(1238,69822679744544),(1239,69822679760934),(1240,8523849781),(1241,68177841807427),(1243,1013423728363749521),(1247,62128917299232),(1261,32989040255012),(1264,69822679785510),(1265,468430989786751023),(1268,88859885128367218314625030),(1270,8523849836),(1276,8855464076159572877366),(1278,68723168157716),(1279,7584096288),(1280,925793),(1284,1144038008866381845),(1285,9445818464106941358256),(1287,6510067772),(1288,68725986803765),(1289,68723637919776),(1293,563017031214342189),(1297,68723033899040),(1298,51682885550135),(1301,47833453879334),(1302,68727664943149),(1303,33854018585804027250196524),(1308,30240126844950),(1309,53332153065494),(1310,3763527640491904901152),(1316,1135033558257049705),(1317,2150175605558407359385858518384672),(1324,8389484597),(1327,9076897086833086128283),(1331,8389287996),(1332,1157562001888608368),(1339,1148555359906676919),(1341,1148550411634614491),(1343,14905541230839514759200),(1344,68727664943181),(1348,47834259308599),(1350,69827377897573),(1352,29139205685253),(1354,47832447033364),(1355,8388976657),(1357,314473646348514929019759984672),(1359,14942159954874275610630),(1362,7583793169),(1366,1080963972637048864),(1368,8389042205),(1369,1148553160883421371),(1370,4058752127208035762198),(1373,56628540227631),(1376,1098997070764212372),(1377,8389001245),(1388,314470321470415540720478142508),(1396,563017031214735420),(1397,69822679760918),(1399,56631157776406),(1400,896273507364388902),(1401,1080981565830127687),(1402,56630687973398),(1403,9076843046387410083975),(1404,2150175604651639207684296268627972),(1408,1035913684323213340),(1409,1135039055815188585),(1411,495453140528439334),(1414,1144039658134380649),(1415,218257487446025),(1416,1026920778719633462),(1417,8781650092566125265041),(1420,1135007172124975158),(1422,1135033560404377661),(1424,1080990369707925609),(1427,1135032458745421929),(1428,17614360195764928077450771906454241284),(1429,47832446869511),(1432,47832917008403),(1437,1787965339640979460),(1438,4685972948162437439538),(1439,1270064574820999191),(1442,4685972947612547407904),(1446,314474553079719074496292274222),(1447,4161200147),(1448,69825498669088),(1452,391851654649405462),(1456,1823994134915096582),(1457,1080933736537448515),(1458,544994935452770340),(1460,69822679752751),(1464,1108009218291196102),(1467,38387564214342982731825174),(1468,16912310332),(1469,572025879736918076),(1471,441397847553171511),(1474,1117010915222388856),(1475,69827176046639),(1479,13429788193594314162225),(1484,32038969469258819210313750),(1485,8388976672),(1489,9408852906269715611783),(1491,468430992672809039),(1492,563012082741321796),(1496,8523595835),(1498,9408924972111030304974),(1499,572024229395554336),(1500,563007134804353069),(1501,69827377455136),(1502,4612172464368527114300),(1503,19949194611138482535448580),(1505,57181114761233),(1513,572024229395554366),(1514,4686036006805034360880),(1516,1112515566226948150),(1519,1085494518219399313),(1523,69822209974304),(1524,8892375605650314944687),(1526,981902380337037398),(1527,38085074311363111413989420),(1530,125351036895284),(1535,4026900497),(1536,68727060406304),(1537,108308875231240),(1540,73752887693693471329730708),(1543,33853833920188962826453008),(1545,8389607453),(1546,122408425186410819356295234),(1549,62129319985231),(1550,6912925715),(1551,4612194982366664065072),(1553,53331481591825),(1555,17614360195764928077464284904494039061),(1556,6509723656),(1557,609133602644441471966393925640),(1560,8389492827),(1561,33539064520742),(1563,15436906723),(1565,468430990793498671),(1566,572025879736934462),(1569,131956831363177),(1571,33249297426088228964261943),(1573,9408961008055680303320),(1581,563007134804754509),(1583,88255422209552704338296836),(1584,495453140528414807),(1589,6510329873),(1591,68727060865077),(1593,508966138500882449),(1595,139104327958556),(1600,60480052568151),(1604,8523849757),(1610,62129386864657),(1611,53332421566496),(1614,5839020087),(1615,1135032458544029763),(1617,66527634972742),(1618,1946337300),(1619,3557007382),(1624,6510215197),(1625,69822679785494),(1627,6509740052),(1630,7584096285),(1631,69824827285557),(1636,68723033915437),(1639,311992929976338370547801489474),(1640,16979091484),(1642,9445881521099398504670),(1645,68723637747741),(1646,5839020054),(1650,1044962115666501687),(1654,69826370822199),(1655,131956697145449),(1661,140202833797270),(1663,32038969464750270773895174),(1664,468418343120994309),(1665,9335137996365948010660),(1667,572025879736934494),(1672,1148557009912447198),(1673,508963937866604583),(1678,572025879736934455),(1680,8389607469),(1681,572025878663061559),(1683,1040455223477985427),(1686,572017629976780822),(1689,7181320242),(1690,30830043577577798159613956),(1696,32038674285319895036256262),(1697,136349911810081),(1698,572017631654699070),(1704,32039153918684608174850087),(1705,4686022496006420889679),(1706,1148550411634647238),(1709,119687567288493311217205314),(1712,47832917008437),(1715,117661570228361),(1718,1139536065150615580),(1728,51682885427238),(1730,1144040757646008425),(1733,69825498636343),(1736,6510067760),(1737,56630687809591),(1738,47833453936695),(1740,69827377856572),(1741,9003096605238333579460),(1743,572024229798355023),(1744,20856405592772658254225414),(1748,1819512527802261548),(1762,88859885128367218314625047),(1763,59243416400319521383055493),(1766,5192928284126082183797983338430668),(1768,1819512527668027438),(1773,468430992873914404),(1774,68723637968928),(1775,633902372972501819284898897942),(1778,88859885128368867582066694),(1779,118478567708927282362368006),(1785,7637744768020833730696),(1786,62126098341920),(1789,29140078297108),(1790,69825498415159),(1791,572024230469156911),(1792,14905541237437054664757),(1793,4686022496006420889647),(1795,10773348928149528936452),(1802,136349106503689),(1804,794641),(1805,77380661434360917910806648),(1808,508966138500735024),(1809,180241),(1813,563009331076177940),(1814,68726724927508),(1816,1044962114592628775),(1818,9297978738109106020405),(1820,1580799754298769412),(1822,1112516666678870180),(1823,1135007721545826428),(1829,9150661540731674001528),(1833,8264961069979492081717),(1837,1148540514217672758),(1840,1117024664285020265),(1853,262463237855265752722788368388),(1859,9408884439714383716527),(1862,9408884439714182652111),(1865,2535581007851001123897026340339718),(1867,163857),(1869,1130507972356915350),(1870,4169459613796068098093),(1878,1035951067718557792),(1881,1035927977974374454),(1887,68723168157732),(1888,1080963974248079414),(1894,139103254085660),(1896,1842008535035191302),(1898,1819512527667970077),(1899,1148550411634647175),(1900,69827176570927),(1903,14647012048045118373892),(1908,69825498636320),(1910,16980230172),(1918,16979329052),(1920,125908712800453),(1922,139100435169308),(1924,139646433460252),(1925,6509740040),(1928,1148557009912471759),(1937,69825095983126),(1941,1139543212379906212),(1942,436896996302168093),(1943,1035907085978312785),(1944,57181114777617),(1945,1144032512986611838),(1949,14905478176593353826336),(1952,1946337297),(1955,3006759),(1956,3557007377),(1972,572010483016982557),(1973,69826370789398),(1975,1148557009375502524),(1977,126457864577158),(1988,105011749855285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203201dc63b050d 0x3b44614404183f6 0x14146ad83e3161e 0x2402026c187192e) (w 0x2c60b180ab89da 0x22dc08080cb8592 0x27f2076c00f11e2 0x175428887c91322)) (q (w 0x350a077c3b1064a 0x43e48080f589da 0x156414d828b0b39 0x29dc31d872e829b) (w 0xd94292829b1d36 0x240401b80cb01ee 0x32e48d80ed0592 0x1cba0abc4ed105d))) (q (q (w 0xd9405880f7136e 0xea4137803701da 0x32c2be82f311e2 0xb244808931001e) (w 0x19cc2018e4a806f 0x386a058c4e30cd6 0x213449c873f09ea 0x329c08088b7006e)) (q (w 0x384160800f11e2 0x4041d78a128197 0x61c64b832513fa 0x2364492800f11e2) (w 0x19c0b28e1481db 0x56641784e51e16 0x58e01b89010196 0x23640bec5350099)))) (q (q (q (w 0x61c00788f1124a 0x1040f281648343 0x58c07f80fb0342 0x139407688b70142) (w 0xdc065882f0182 0x10600788f11202 0x266a065c29b1285 0x16744a4858b0d2a)) (q (w 0xa6c076c3651196 0x24dc275804082c7 0x1e419281488343 0x63c231828f016e) (w 0x3d24092880d00ce 0x20bc0708041006e 0x10201bc1a11a86 0x13c4241404189da))) (q (q (w 0xda03cc6c306ca 0xa6c18f40378082 0x2de03687668083 0x5261ba8bff044d) (w 0x11920d0c38f1c79 0x6d46f980470736 0x11e11981c300fe 0xc94509827b06f5)) (q (w 0x6d60808ca680ff 0xaa20dcc2b7006d 0x23ba0dec823036a 0x70e796800f197a) (w 0x6e40e18cbd1169 0x70c500882c8387 0x3c0de88e48387 0x3220dec1c3006e))))) (q (q (q (q (w 0x3263a2813704e6 0x384191800f02d1 0xc8c54f8a7e826f 0x329c07f80fb02f2) (w 0x5a406488ba82d3 0x2a9445887fb0986 0x5e407083231296 0x6f409b8037000a)) (q (w 0x23bc0da88b48193 0x3260dc800f0192 0x4de0de821f006d 0x1d141da83ff1049) (w 0xc9468e88330d6e 0x4441385b10986 0x4dc01b82b71036 0x326064882d037a))) (q (q (w 0x32209bc2eb11e5 0x28040cb416989f2 0x24ca0dac03702d2 0x311a0b4c1b502d2) (w 0x34740778d610c3a 0x23e42d883a91182 0x23940b482a90022 0x3be01b8a01001e)) (q (w 0x3bc1d48a250551 0x239401b801111f2 0x1e52077ca01001e 0x3743b0804d073a) (w 0x22c55d803f01c6 0x61c19282931296 0x24840b48213009b 0x23bc01b80111232)))) (q (q (q (w 0x84a0b4c8d5001e 0x24645798169144a 0x3c47780370022 0x32427680ef11fe) (w 0x1d427281648193 0xdc4d8813681df 0x27f409b4169801e 0x2c4a0dac00f006e)) (q (w 0x5431a845b0a66 0x59403984f70786 0x13943b3807f1002 0x6d44ba80e301ba) (w 0x239445481870116 0x97c3a1896b056e 0x3241b4816911ea 0x4dc00888eb117a))) (q (q (w 0x78a007c037001e 0x1fe0808a3b192e 0xa09bc07503e1 0x32fc00740ef81de) (w 0x4046538f0882d3 0x3c4423e41b5801e 0x3c0648d610692 0x203a0dcc4f5006e)) (q (w 0x48c033807102ca 0x20c40c3810109ca 0x3240da81b9032e 0x40401b8169194e) (w 0x1adc0da41b9801e 0x6d601b81690372 0x24141d4804d1449 0x136002891f125a)))))) (q (q (q (q (q (w 0x22c7688a5900fd 0x1fe0078005030e 0x19c03881651005 0x208c08084e50246) (w 0x116c33841b981c2 0xa3c27b80150c6a 0x208c0dc81a509ca 0x1344fe80e100fe)) (q (w 0x4400780c906d2 0x1fe0b481b5006e 0x3c0b4c84d1155 0x344431a805c836b) (w 0x22ec27a8e5b09ea 0xdc06488b9036a 0x213400741b580fe 0x3ec07f817c8373))) (q (q (w 0x7da0bec187196e 0x38440d8f8907de 0x22c4002800f02fa 0x32401b81b91176) (w 0x22ac0c381b50a76 0x329c4aa407f80fe 0x1a9c2618c4b197e 0x40401b80c906d2)) (q (w 0x2ba0bec07f001e 0x312c45d853709d6 0xdc26183690d4e 0xadc03f817d0192) (w 0x79c0b4407f806e 0x1fc3a4874f1c6a 0x2be01b800f0192 0x1d3c05781871ca5)))) (q (q (q (w 0xdc00780c900fe 0x29a402688ba815f 0x1d0c3248011015e 0x32401b807f0e9e) (w 0x3e01b82b7001e 0x181404083430cd5 0x161a01bc217051a 0x5ec16b404d84ba)) (q (w 0x2be09580c480ff 0x143ca854f0215 0x42e04580c98586 0x9541a8834b125a) (w 0xdec4ed8375045a 0x2da40b3412b8052 0xd444f08171135a 0x3220b3c187197e))) (q (q (w 0x24d4496808b1bea 0x4ac190831702ce 0xac2064c1870052 0x132c34541678b26) (w 0x3b645b4818d1a26 0xe1c0b383170a9e 0x2bac65f89e1108a 0x241447d85bb06a2)) (q (w 0x1414980c911fe 0x1fa064c00f0586 0x1fe161800501c2 0x374424e8dfd1269) (w 0x38c06e808b0ece 0x1dec08a8abb030e 0x16cc16180050526 0x8bc74e4169801e))))) (q (q (q (q (w 0x63627c890282fb 0x24144af8d1d1046 0x326064816911fe 0x5a663584ff1855) (w 0x31dc49941b580e2 0x280446a89b101ae 0x20b20dcc1870ef6 0x35c2198933081e)) (q (w 0x1b1c0a6815b1362 0x33bc76088d51242 0x61c0dc85bb1886 0x6e61a2800f0192) (w 0x6f61d6806b07a9 0xa6c36387bf1d99 0x7164d889028387 0x32445588f90386))) (q (q (w 0x3b32064c1b9120a 0x71447d88c101ae 0x6360c683068387 0xdbc3e28bd50a1d) (w 0x7a46838e010baa 0x70c0c68325187a 0x23ec46085bb0192 0x3c0dc88ff120a)) (q (w 0x1c7424c8f308193 0x34d40c3856a831b 0xb3c07180dd04b2 0xa4c06281011ac2) (w 0x248438784ac8373 0x1ec0dc89330192 0x2c50088d511de 0x24720e1c00f0192)))) (q (q (q (w 0xf3441841c586c6 0x23ba0f2c4f903c7 0x2a440f941e79402 0x1ed43b787a9057a) (w 0x16cc29a87f5192e 0x61c50083a9001e 0x1c3c0f38a0111aa 0x16cc3bd80c90016)) (q (w 0x2620e1c00f0386 0x230447d870f147a 0x2c1b5890311ca 0x11bc6674099801e) (w 0x2a242508441088e 0x28e412c814b07aa 0x4046b080dd023a 0x52e00785bb018a))) (q (q (w 0x7da01dc03b0e6d 0xc1c1b2803b0a66 0x2640a588ab0eb2 0x23ec47f86cd0e1e) (w 0x2c1b588e51182 0x70c47c800f0192 0x11bc54083e28077 0x2a2476887c31836)) (q (w 0x22c080894b05c6 0x12bc74940998752 0xdd45f78295124e 0xc9451183a5047e) (w 0x230447d870f0132 0xea460e836b1206 0x23fc2dd800b11ca 0x286c18e4099801e))))))) (q (q (q (q (q (q (w 0x2bbc3e18c1b08de 0x4046b082e31512 0x165457741e78752 0x88400141e98752) (w 0x3dc1af83bd0912 0x1d64050836503d2 0x1b3404c8175060e 0xea464a88030afa)) (q (w 0xec0f388ab0b76 0x2c472836b1206 0x23fc47d88c10192 0x2f6201dc1c3001e) (w 0x13ac29640998d8a 0xb0c27580188193 0xec29b80c90076 0x70e27588dc8033))) (q (q (w 0x176427789831259 0xcbc36841e78bba 0x202440d41e981c2 0x36620fdc1e909da) (w 0x7ec470835d0ca6 0x16ec192812b06f6 0x7ac1aa412b801e 0x247c40888330a3e)) (q (w 0x5e40c187511356 0x1bdc00786cd064a 0x23d2095c12b097a 0xec00c812b1362) (w 0x13ac134852c8033 0x12f400785bb0a6e 0x111c0fc89948257 0x1dc1a98ed90882)))) (q (q (q (w 0x1bc0ca40778b76 0xad20cac12500d6 0x7ae007884305ca 0x7ac07084eb0821) (w 0x186c00785bb02fa 0x23cc06b817682fb 0x16ec5b1803b0256 0xaaa06bc019001e)) (q (w 0xd444c1821d0dc6 0x35442c2412b8c36 0xdb44a641eb8b06 0x7ac33e86750562) (w 0x6dc3cc87c50256 0x1dc30d85bb0146 0x32203bc00f0a6e 0x14dc03b81171966))) (q (q (w 0x16ec5b1803b02fa 0x1de06b8019001e 0xec03b84eb1275 0x23840f4895480ef) (w 0x138413940a39362 0x20cc40888bb0206 0x147c0bc818313fa 0x28c0ba857d1412)) (q (w 0xec03b89b111ea 0x133a00cc1e70032 0x42203bc00f0016 0xa4447382ad07c2) (w 0xc9471682b10bd2 0x2c4fe88a90536 0x6401d8077001e 0x32627689748147))))) (q (q (q (q (w 0x64007800b0146 0x6400588e90076 0x19340f540a3801e 0x19f425886cb04f2) (w 0x27f471682b10be2 0x23ac38785bb064a 0x3c03b816d0016 0x1de05180190076)) (q (w 0x3c03b800b0191 0x4d200cc03b0032 0x6403d803b09da 0x1ec49d4077801e) (w 0x32618580768147 0x255206bc14b1479 0x1dc070803b1362 0x1eb40f940c98192))) (q (q (w 0x4ae42b88268207 0x4ac1be88571049 0x69c57486fd0bce 0xc9415882b50cf2) (w 0x24411981c68257 0x359c00b82bb08ee 0x56c1248e870c76 0x1ac41f0828b029a)) (q (w 0x5e14d86bf0ab2 0x6401d84ed0255 0x2a943f8409180ee 0x206a095c4ed064a) (w 0x1c3c52c80d709da 0x31bc41240d78a6e 0x13b42498827002e 0x3844b7812b01ae)))) (q (q (q (w 0x3242dd803b0122 0x5e03b800f0032 0x40a048ca6715e9 0x38c04880c98232) (w 0x215a048cc6f0616 0x35e0708e2b0bd2 0xc9406b881d0121 0x13b400783a90b76)) (q (w 0x5c03b80190076 0x60c1338564802f 0x13b44164019864a 0xec49088d500c2) (w 0x30ec4bf4017802e 0x1cb41b08ad9131e 0xea42d9820b0e22 0x5a201dc00f02da))) (q (q (w 0x3a03bc185089e 0x75c02d40918a9a 0x1114070808880b7 0x2c4744089923a) (w 0x2c45d40d7923e 0x13cc41941039152 0x133c005893b00c2 0x3cbc0da4119801e)) (q (w 0x61c4138097100e 0x23e4464891d00c2 0x4ae23a82c30132 0x14e091805307a5) (w 0x2640a5c7bf1dd9 0xc3414d83090586 0x7dc09a415b8256 0xc3414d830902b6)))))) (q (q (q (q (q (w 0x4ae04880170256 0x22f4007806103c9 0x222095c12b11e6 0x202409540899192) (w 0x1efc0bb415b8122 0xa6c0ad86c711e6 0x226048812b0112 0x79a048c0971021)) (q (w 0x3c04488eb0016 0x2114129844a8113 0xd444f089ad169e 0x13e4413412b8526) (w 0x3c52488c900c2 0x16e02d88aa82b7 0x5c02d82830255 0x45c095405b800a))) (q (q (w 0x16c782812b9966 0x22400785b900c2 0x7dc418405b800a 0x22e4593807f0e82) (w 0x56c007805b1206 0x52a02dc0170112 0x16c14d80350612 0x56c00785a70d8a)) (q (w 0x262a01ac0170112 0x210202dc8bd0256 0xcfc31880b50772 0x22a4363814d17d2) (w 0x366c0d3839900b6 0x15643008f2b047a 0xd447988e70d5a 0x56c00785b90b4e)))) (q (q (q (w 0xa7201ac0170112 0x2c9c25e851f1a4e 0xd400784eb11e6 0x3caa01ac08902b6) (w 0x355202dcb0d001a 0x239c66a8bb50862 0x16c00586e90e7e 0x24ec00588f280b7)) (q (w 0x3c2dc805b00ff 0xd202dc00f01ae 0x5c044805b02e2 0x2bc06588b8806b) (w 0x16e0078493038a 0x1f40408e3f0081 0xc34231828f0042 0xde413b8dd08113))) (q (q (w 0x1d9c11582270292 0x37407b80ff0082 0x3a5c0c18e231522 0x203a057c30d00e2) (w 0x38d409a80af0112 0x91403d805b1206 0x124c0e2830d1366 0x16e0078035002e)) (q (w 0x22600789b30371 0x1a542a2858b1335 0xa6c024859d1292 0x1afc31780891172) (w 0x124c0e2830d1276 0xdfc4814049801e 0x71402d893b0092 0x5c01a849300f6))))) (q (q (q (q (w 0xa40854035801e 0x1264d880348053 0x8f41f081090081 0x1c403b405b861a) (w 0xd2c1a7802880ef 0x204c1168a1114b2 0xa60c383251d7e 0x1dc0a781371021)) (q (w 0x2c3402080a10512 0x11d40898833001a 0x106363830d0016 0x10447a862f01d9) (w 0x40c363829b00b6 0x35c1868ab10052 0x2c4824041801e 0x3c020805b91ca))) (q (q (w 0x238403089548083 0x35c020837f125a 0x12401a8017001e 0x1a6c2ac8c088083) (w 0x364299852b0d0e 0xc3406281b302de 0x64a044c62f0d7e 0x2be0c38c970fea)) (q (w 0x31619288c911f2 0xc9447080af1209 0x296401484ac815f 0x2240b188aa8053) (w 0x2bc35f862f0052 0x1b3426280c5061a 0x12401a800f002e 0x209a014c0410926)))) (q (q (q (w 0x226464806109da 0x2be00786cd09a1 0x62062c1370351 0x60c54b8a9101ba) (w 0x31440880711d2e 0x20cc05788bb0142 0x1924470800d00c2 0xd452c80290112)) (q (w 0xdfc00b80490082 0x296400b80290112 0xa4c613400d806a 0x6e22e801a8033) (w 0x14d43ed85fb0df5 0x45c59d85e5160e 0x2ca417e81cd04c2 0x374071800f0b66))) (q (q (w 0xa4c66482670526 0x11541ec81b68053 0xf5c1e983a70b02 0x1f141318b0f0262) (w 0x4543ca8b290f82 0x2d3c11a83171ba2 0x262c46389e1000a 0xb0c149825b06a2)) (q (w 0x3c74b81710b66 0x217c59e8d90806b 0x1e7c70382810aaa 0x1e543c88d410f06) (w 0xd4c6c84041801e 0x30c020404981ca 0x6540838317052e 0x47c01a8e9702e2)))))))) (q (q (q (q (q (q (q (w 0x494037806b1bf6 0x3c2d98049030e 0x350427f8bb08083 0x1b242c38475096a) (w 0x141c280d3117a 0x1ac02480410702 0x47c0928dfb01ee 0x5c42d986cd030e)) (q (w 0x208a020c035001e 0x5c40188ab012e 0x3a5c044c52d09d6 0x5c3248041006a) (w 0xd6006817100c2 0xd4479817711c9 0x18400b86490082 0x22f201ac00d02e2))) (q (q (w 0xd400288c11012 0x3400b86490082 0x37f40458e7a806b 0x1240c380dd01c6) (w 0xe5a020c00f0b66 0x14d402989630f56 0x283c2a8834d044e 0x61c06e80e31026)) (q (w 0x5c402085b30092 0x13c0f94097801e 0x1eac3b38b0f075a 0xc5c6e880af8f2a) (w 0x3740718171012e 0x3c2d98049030e 0x16141e48b44812f 0x26443c481d313d2)))) (q (q (q (w 0x30e00785b300d6 0x19f406185230245 0x274409822d055e 0x5c402080970642) (w 0x1240c380dd01c6 0x2372020c00f0b66 0x106070804119a2 0x2bac4228e7b02cd)) (q (w 0x38c149825b06a2 0xeb40f9404981ba 0x15444b187ab0ece 0xdec1a9834d044e) (w 0x4a204bc5b306ea 0x2ec43728301099a 0x1e7c3be8791052a 0x1152061c3730502))) (q (q (w 0xf4c0f9839103ba 0x1f043b383ad037a 0x39406140c58f56 0x474062822706e6) (w 0x3c2d980970306 0x30e06e80e101c6 0x2be2d980af0f31 0x16cc05780e517cd)) (q (w 0x38e428740cb801e 0x1b8c2f28ba7039e 0x189c38f871b0cea 0x4741b680c51ba2) (w 0x30c18b80cb0306 0x38c00781710b66 0x32a061c04101ba 0x2242b640c5862e))))) (q (q (q (q (w 0x30c1908bff0a5a 0x3c0b885b30092 0x3401a804101c2 0x2302024c0170c92) (w 0xd402080490386 0xd600680170c92 0x2ba020c78b1bc9 0xd2024c0e91776)) (q (w 0xe40b240359362 0x2c4088833051e 0x49403386d10a82 0x61c08a8103001e) (w 0x3c0308e970afa 0x3c20489048073 0x5c01c81190113 0x24b201cc035001a))) (q (q (w 0x2412057c8eb0016 0x2c061c83309da 0x239403c88208197 0xc2c01c40d391ea) (w 0xe60078035015e 0x36645e800b11c1 0x276c40981c1141d 0x61c04587671ba2)) (q (w 0xa4c08c8abb0112 0x38600780d9015e 0x11d441980770121 0x40c213800b0d92) (w 0x1fc07180dd01c2 0x16cc05780d900c2 0x13ac0444091801e 0x226007807f0122)))) (q (q (q (w 0x36405780290959 0x332400c4029801e 0xa4c55d80bf0696 0x40c06580d28033) (w 0xe404480290032 0xd405780d900c2 0x3c00680170c92 0xa603d89028033)) (q (w 0xd6283851915dd 0x88201cc4131171 0xbb471f80030b2e 0x84040807d0106) (w 0x203c050828f08c6 0x2134014803900f6 0x124c01d8e9705f6 0xea4651806105b2))) (q (q (w 0x31404b4021801e 0x32457a403b801e 0x8b41578b650cfe 0xec190840d06f6) (w 0x328c2d980e3183a 0x4ba01dc00f0752 0x2bbc1e983d50a1a 0xec0c18117023a)) (q (w 0x19243888021006a 0x3c1d48ca30b66 0x15543c28e068043 0x1bc44087670cfa) (w 0x252c08f812501fe 0xd60078c1d0b66 0x1d6c3d5806b03e5 0x124201dc7810f0a)))))) (q (q (q (q (q (w 0x31842c38af500a2 0x6c4159867d0cfe 0x3c1d48ca30b66 0x48411a82fc80a3) (w 0x3074080898b118e 0x3c0b683a91946 0x3184248858680fb 0xad4159832d0cfa)) (q (w 0x403783d30066 0x5b41d48ca30b66 0xcb41ac406f801e 0x674037803b00a2) (w 0x16cc1d4816d00fa 0xd201dc00f183a 0x1e401c4035830e 0x1842f980a305f6))) (q (q (w 0x192401d80350052 0xea465185b30926 0x80a01ac021001e 0x2ad461d846f174e) (w 0x35841718a8915de 0x30741d485b30202 0x134101403b801e 0x2ad433d846f0846)) (q (w 0xea42d98aef15ea 0x379a026c00f183a 0x13407f80c91322 0x8401a80e30076) (w 0x3c2d983a90c92 0x1f9c1b0862a8043 0x5b412e878f1a82 0x25bc63085871b8a)))) (q (q (q (w 0xe1464e89b319ba 0x328c01083df0012 0x5c32480190752 0x26007800d0b66) (w 0x360c085350a91 0x540d6851b07f5 0x5e27a805c801f 0x6648e8257104d)) (q (w 0x8608f804b0249 0xd6489800b11cd 0xee477800b1269 0x23aa025c24509dd) (w 0x3ec05b404d848a 0x8608f81250042 0x146419800b1041 0x20cc413837f1059))) (q (q (w 0x14841328cd480bb 0x1863a382a708ae 0x8f42188357027d 0x1be35f8d55176a) (w 0x1e64ca84990439 0x1f64898143123d 0x206640871115b1 0x300a041c7471b99)) (q (w 0x81c2a88ced0b02 0x1a745b48333135e 0x26b404e8b4f0522 0xc9c1ba83150166) (w 0x61c49488dd0b66 0x6ec03f83510c92 0x242a140898012 0x10641038f01016a))))) (q (q (q (q (w 0x1b142ac82bf0e82 0x20c2048c009086a 0x247419380890176 0x1fc47989290122) (w 0x226004842b0012 0x37f417c82230665 0x25e0048351064e 0x90413e82790856)) (q (w 0x2c0c499844d137e 0x61c494807f0112 0x7b401c40898012 0x242498d8b0143) (w 0xb7410140a38112 0x36541a78c47183a 0x40451d85b30752 0x31c23c8436816f))) (q (q (w 0x1afc21a827107c2 0x2fe0048ed71aaa 0x14dc46e80b7038a 0x28c49d80890926) (w 0x22424980a10c92 0x280449940898012 0x11421540898112 0x237403f84ed1062)) (q (w 0x2404489031252 0xb642f081c48147 0x28c1a8849304e2 0x7141458ce4818b) (w 0x124c062893309aa 0x17fa062c0a30202 0x1d1c03081c51492 0x124c044890304e2)))) (q (q (q (w 0x186062893b0146 0x1182063c5af0be5 0x844064c1e115ee 0x18544ad8243021a) (w 0xdf435f83830816 0x31c0e285590516 0x31449d80611266 0x28c24980890376)) (q (w 0x28c24980a10012 0x159c1bc40618012 0xd44183800d1ed2 0x28e24780b28113) (w 0xa8408687070b21 0x28e00480a2818b 0x13ac1a8830706e9 0x1a74051831509f2))) (q (q (w 0x180420d82711a06 0x6fa063c0090376 0xf442c1843d0c32 0x8e479984bb0746) (w 0xa14063807d1b0a 0xe3c1cf80a30452 0x106c347869d0aa6 0x180413880911a06)) (q (w 0x2c23a81bb0aba 0x25c416407d8012 0x364404e89e309f2 0x5c41a8818705f2) (w 0x5c40228efd00f6 0x31e161800500f6 0x842062c0090189 0x15641be80c5019e))))))) (q (q (q (q (q (q (w 0x6ec2d38c430d8a 0xea062c00908ea 0x33e03d80cb9402 0x31c06784eb1209) (w 0x18403e80c50016 0x31600481ec80fb 0xa140ec80730275 0x9402940cf8012)) (q (w 0x1ed43bf8b0f025a 0xd3429a8b5107c6 0xc05c8307141e 0x1dc3fd8667019e) (w 0x40c40d88ab1d66 0x8a40628005115e 0xe7c27c80a3062a 0x1a3c34e8553071e))) (q (q (w 0x9c40488d030836 0x6ec03d84eb0c02 0x29fa012c00908ea 0x206c13c800d1daa) (w 0x61c29e84f90482 0x14e45a8005089a 0x40c02984eb1155 0x940628ec100f6)) (q (w 0x96030807d0096 0x8a4044830f11e9 0x13e42d980a31042 0x106c0e2868f0d3a) (w 0x9c47958d0311ca 0x1340dd84eb0c02 0x18403d8025117a 0x28042b6404b8012)))) (q (q (q (w 0x184025807b11de 0x2401280a1004a 0x12e00482e8804b 0x20ba026c025126e) (w 0x1a7427c80a3094a 0x1804138841b1a06 0x240dd893106a2 0x22dc49883891272)) (q (w 0x18600480c50096 0x18200fc0f3003d 0x186012804d1402 0x18403ec4eb1201) (w 0x13602680250096 0x1f40048d8b0549 0x9449b804d11e2 0x2c419b81de809b))) (q (q (w 0x1804138873f1ede 0x24e449b82c90012 0x24dc03e8025009a 0x155a012c04b004a) (w 0x2d3414c82cd092e 0x142c36e82c3000a 0xdf428b8576809b 0x9437b84350516)) (q (w 0x28b2030c0090376 0x1f63da87950dbe 0x1c8c0538ddd0391 0x141a88d91030e) (w 0x2f0a044c6dd0586 0x371a050c0770342 0x33c001839f00ea 0xcd40c58037016a))))) (q (q (q (q (w 0x6ec21a80bb08fe 0x9201bc00904e2 0x1b746cf81710112 0x10f46804075804a) (w 0x19c40388e970092 0xdc0ef8803034a 0x186441180bb066a 0x260c3918045169e)) (q (w 0x1bdc21a875306a2 0x1c3c0dd82c3000a 0x23ec2be80250dba 0x1d447f800904e2) (w 0x23946cf80888093 0x9436e804911d6 0x24448a82f88093 0x248417c40758092))) (q (q (w 0x23fa03ac04900ea 0x1d4044c8f90122 0xbe447240758092 0x126024807511d6) (w 0x1c8c5e9815d1b21 0xb0c0028351030e 0x24448a80758dba 0x1d2051c5b3004a)) (q (w 0x22401280a31242 0x1d447240898b66 0x94024808911d6 0x27c01b80508093) (w 0xb0c00286f70ea6 0x244005805b004a 0x28440880490076 0x9c402d84750016)))) (q (q (q (w 0x240dd80490076 0x1c746d0801c8113 0x7c2050c0091786 0x62c0b2819b01ce) (w 0x2fb429980a11002 0x27c045805109ca 0x1404488f5030e 0x94402d80250586)) (q (w 0x6ec024803b04e2 0x2fc47a40898012 0x2242d980d70122 0xbe2024c0490076) (w 0x943bd80899a3a 0xa72051c5bb0c92 0xe0c205810d0346 0x1564145837d00c2))) (q (q (w 0x6ec0518d1d11f2 0x28e0048649004a 0x28c475808911c9 0x16a051c049004a) (w 0x12602480a31402 0x9c416c8ce511f1 0x28e0128d2311fe 0x1c2388d330f69)) (q (w 0x9c03581050eee 0x32dc29a87f50246 0x1405b8187013e 0x2408082dd0586) (w 0x12401280a300d7 0x3ab42f988f88163 0x2c448288ff017e 0x28e02484930146)))))) (q (q (q (q (q (w 0x1564145863b0281 0x2e650080a28163 0x2ddc31182090099 0xb641f48351130e) (w 0x40416180050dba 0x2c447c404d8b76 0x13448285f311be 0x139427b8015082a)) (q (w 0x16ec47d81010aba 0x2d8479d404d804a 0xc1c54a832b0116 0x1bdc3ac804d1046) (w 0x23ec32482c3000a 0x28c05c80250092 0x179c61884b68093 0x1a3c1d185730e5a))) (q (q (w 0x208425e89930966 0x13fc26c80f709da 0xd440b889870e46 0xb0c00284350dba) (w 0x9c401285370376 0x13b4028404d8012 0x209c03280d08147 0x2cc05d848b1042)) (q (w 0x9744d682cb0522 0xc5418d8a2f040a 0x1c8c0dd804d1356 0x1b744c1842306a2) (w 0x2401280a3130e 0x20840488b00809b 0x3a5a026c04d09da 0x1e741408f4101be)))) (q (q (q (w 0xd2c5cd80430f2a 0x2b0c5bc830504aa 0x1bdc026832b02f2 0x10e01282c3000a) (w 0x248427680451059 0xb0c00280430076 0x2400f40438092 0xa641d583f2803f)) (q (w 0x2d6439182d10bb2 0xb641a8898315d6 0x17ca026c1010dba 0x157c2d240b18b66) (w 0x22c2a8882b081a 0x2b0c06d812310c6 0x17454a832b02f2 0x404161800509da))) (q (q (w 0x9402685370162 0x2c72021c0490086 0x179c059837d0176 0x143c3408c310522) (w 0x8543e887bb0f6e 0xc5418d82470c42 0x28b461e8b4f1bfe 0xd4416f89871306)) (q (w 0x1bdc2ae86dd02e2 0x2e600480250376 0x5e4067c1391e75 0x2bc27680510656) (w 0x9416180050172 0x10b428a40b98a6e 0x179c1268619021a 0xa2c1be816f00c2))))) (q (q (q (q (w 0x209c35f818f0ab2 0x1bdc27688330fe2 0x2c40808e230b76 0x94324804d0376) (w 0x2e600485370172 0xcac0bc8b79019d 0xb0c00286f70172 0x10e0248043004a)) (q (w 0x54a024c0371c29 0x2a5c01682770f22 0x745df89ad1776 0x3f401b880d089e) (w 0x1c3c49282c3000a 0x246c36e81871b3e 0x10c41780250122 0x10c024401d8012))) (q (q (w 0x48a016c70f0122 0x20bc0168187003a 0x1bdc3a98c130086 0x240401286dd0e1e) (w 0x15c43a401d8086 0x11fc00984e511b6 0x20bc05d833503be 0x5443608475086a)) (q (w 0x10c0dd827104a2 0x8c40a3402d8012 0x2b0c1a48da902e6 0x8ec19581870126) (w 0x3e407e84bb153e 0x2494161800501ee 0x544360809108ea 0x61c0dd827104a2)))) (q (q (q (w 0x940218931005a 0x267c08640498012 0x12ec03188db03de 0xb0c37b8013170a) (w 0x544360809108ea 0x10c0dd827104a2 0x4e0048025027a 0x19c70a828f0275)) (q (w 0x12409140578012 0xb40098057030e 0x7449c80431262 0x280402189011262) (w 0x552009c0431202 0x20bc012801d8656 0x10c478801309da 0x3dcc169810c805b))) (q (q (w 0x1b045d18b7111b6 0xb449c87470a8e 0x9c412880910236 0x7c23a81bb1262) (w 0x10c4788013097a 0x15bc397402d8012 0x1b744c1861b1236 0x12601284bd08ea)) (q (w 0x12449c8b8519f5 0x23c400984bd003e 0x562009c02d0086 0x48a00fc9010202) (w 0x61c51581cb00ae 0x2fc48d83a90202 0x348c49c84931262 0x10c4808013004a))))))))) (q (q (q (q (q (q (q (q (w 0x246c1d48dde805b 0x32446d404985e6 0x102c30a810d0486 0xf8435f80610706) (w 0x1242ac828b06fa 0x24e401686490eb2 0x6ec01286f71a46 0x10c48080130202)) (q (w 0x171c397402d8012 0xd241a880499272 0x15c6c9801280af 0x1682031c043005a) (w 0x2ec0f080b30d26 0xcac086882f11b6 0x36541ba83a3062a 0x15641f080f50012))) (q (q (w 0x9c402b80631236 0x10c00981bb004a 0xb202bc009005a 0x1e62031c04302ae) (w 0x18c54a8b6102be 0xec41d48a2b039a 0x249416180051236 0x10c02b803f1262)) (q (w 0x1182031c013004a 0x90c10881e105aa 0xe0c2058615021a 0x1564145837d00c2) (w 0x6ec01286f700c6 0x2402b80130202 0x4e016804301ea 0x27b469083fd046d)))) (q (q (q (w 0x1b745db8cb116a2 0x2ab40488036805b 0x61c5db80a70ff6 0x22c400286f70ea6) (w 0x22a436e870f1156 0xde01280130206 0x206c0bd89ff0059 0x942ae8103006e)) (q (w 0xb600988ab000a 0x1e342c4871503a5 0x8fc64b87b30406 0x1bc45783a9183a) (w 0x124c45886f7116a 0x61c77488bb0a6a 0x280401280051156 0x13dc2728015082a))) (q (q (w 0x1bc75940379156 0x3ba445d80371d82 0x9424986f7030e 0x27c40d40379156) (w 0x14012802d006e 0x26aa016c0131156 0x9437b80379632 0x9d426f80a48087)) (q (w 0x22ec40d80251586 0x15e00484ed0086 0x9f418888b10b7d 0x22d440d8ac304f2) (w 0x94276804300ae 0x96062802d0026 0x2401280130549 0x2a5c4c740138096))))) (q (q (q (q (w 0xb600480ba804b 0x3ca021c00901d5 0x240d740578012 0x18e004842480c3) (w 0xa7a037c009085d 0x240a240918012 0x2e60048228814b 0x120205dc00908fd)) (q (w 0x2424240bf8012 0x33e00483328193 0x2efa068c0090eed 0x245fa40d38012) (w 0x37600482f481b3 0x317a06fc009094d 0x2401540e18012 0x38e004846a8057))) (q (q (w 0xcea072c0090311 0x2405940e78012 0x3ae00483668167 0x2b2076c00903f9) (w 0x11441840098012 0x3ce0258930815b 0xbc43bf8b3f15d5 0x263c1f182990636)) (q (w 0x3e60cb893681eb 0x240207dc5e50e35 0x4cc0b2410580b6 0x444047807302d6) (w 0x8945bf40738316 0x14d42aa86630c26 0x154417c80cf024a 0x1d44888b27008a)))) (q (q (q (w 0x2d3c5b48171045e 0xd440c38d9106ea 0x1ec43db408f8026 0x14d40ed861316fe) (w 0xc9c41280cf0aaa 0x2da40b889a105f2 0x37f44d6809d169e 0x41e0098351030e)) (q (w 0x33fc140806d0249 0x1d9407e8b3b0f3a 0x8bc18c8b990f2a 0x26b41ba8b6902e2) (w 0x2f4c102406d86a2 0x1bdc27c81068213 0x1524113408f811e 0x2edc05381c906f2))) (q (q (w 0x1b7429a8bbb1246 0x158c1ca8060814f 0x3b545c386750ac2 0x36441ba809d171e) (w 0x1f743c281870a6a 0x1bb452f8312813b 0x106405c80b50122 0x154c2aa88af0132)) (q (w 0x3b54115881309f6 0x2741a48353044e 0x22e427c881b001a 0x22c445a8b11014e) (w 0x61c002808f115a 0x23e009847500de 0x113c038839107ad 0x1e7429d8281182a)))))) (q (q (q (q (q (w 0x1c610687650f32 0x24636e810912fd 0x26629a85490f31 0x2eec11780710121) (w 0x24940c389ad06ea 0x1c60098351121e 0xdd45dd822f0121 0x16b41a88187135a)) (q (w 0x1c6009890f00e2 0x2a7c09180011675 0x2da476a85510f2a 0xc644d6822f169e) (w 0x61c000c35106ea 0x1c449280c1105e 0x1c6002808f116e 0x1dcc3b4808d0f61))) (q (q (w 0x11cc3dc87b70f3a 0x3d1c314408d830e 0x2345bf855503aa 0x30cc6768613176e) (w 0x3f411780cf0dca 0xdd45a78b691342 0x1d46c8806d0572 0x22a447388eb06a2)) (q (w 0x4c002818700e2 0xc151801880e3 0xc427f80231bb6 0x2ec30980d3005e) (w 0x154441180cf024a 0x2d3c23a85b90002 0xde41ba822f16d2 0xd4447d82b901fa)))) (q (q (q (w 0x376a000c01311ee 0x15441ca8125005e 0x108c3b38a2f0b56 0x2eec4c3897f0f32) (w 0x2da411780fd0002 0x23ec1bc83750572 0x4c47b8351169e 0x2ec03980ee8003)) (q (w 0x240c4c384ff0033 0x418381a509f2 0x22ac48088e511fe 0xa000c00500e2) (w 0x2011c04300ae 0x22404b4001818a 0x22e45dd8098805f 0x9e40b8802f00a6))) (q (q (w 0x16ec4df824104fa 0x143248187089a 0x34229402f8002 0xca404c400d830e) (w 0x1b741ba826d0636 0x3441784f9126e 0x22dc4928351030e 0x360008005005e)) (q (w 0x1147668a8d1205 0x3447b88ab11f6 0x31400980050002 0x3609b81648003) (w 0x2017c0c51151 0xc66c580018096 0x202021c0c5116d 0x25041a68449007a))))) (q (q (q (q (w 0x1b7428385ab0aaa 0x14e00980d8807b 0x124c02bc0c50071 0x1c600080310086) (w 0x61c01e89231535 0x1b742838005115a 0x401880c50026 0x12c018804300e2)) (q (w 0xf601c88b68063 0x2442039c3031261 0x1d6009890f078a 0x2060388d230001) (w 0x354c5bd8c310661 0x1bdc2838c9f0b6a 0x10c00985e90dba 0xc4000808100a6))) (q (q (w 0x23e2018c04b00e2 0xa44808011092a 0x240415480310002 0xa601880010052) (w 0x3dac5ac89850109 0x23dc038c10106a2 0x20600980010062 0x204044c0c51155)) (q (w 0x177a040c0310052 0x2361a880010202 0x40479182f71699 0x380c5bd8d531182) (w 0x2042da80010bd2 0xa436e803111ee 0x601880890026 0x4447c86dd0119)))) (q (q (q (w 0xa401880011202 0xc400089010552 0x460098d6c8003 0x44014c17900d9) (w 0x3640098001118a 0x1d2008c0131222 0x4600884930096 0xd4427683111049)) (q (w 0x4600980110002 0x14a018c063024d 0xa441840118022 0x1400084ed09d6) (w 0x1405640298586 0xb1c57840538586 0x132407b86810966 0x3a41ee80f509b2))) (q (q (w 0x108c27f85551912 0x144bf85d91282 0xd4436e87230586 0x18e00084bd0022) (w 0x21458e80f707d5 0x13fc27680631356 0xd4400880011282 0x4401485b90dee)) (q (w 0x13ac06288b88053 0xda031c0290002 0xde37b800109da 0xa60148063018a) (w 0x18e16180050271 0x2036c4cf0001 0x114410808189da 0xbc01488eb117a))))))) (q (q (q (q (q (q (w 0x31445a40298052 0x8c26f8c08805f 0x1bc28f82a30ade 0x21600984bd08ea) (w 0xa429b84eb01f1 0x12c47840898002 0x20bc6a18cda811b 0xd4404480290102)) (q (w 0x10a044c0010062 0xa400080890062 0x22dc00e882e8063 0xc4014808c803b) (w 0xc401480f28063 0x7141868ce48053 0x34b41688d950b02 0x124c01c810106a2))) (q (q (w 0x4403880288063 0x2d8407f80688073 0xd3411381c90042 0x206c18881791586) (w 0xa436e8923000a 0x20401c88b10022 0x4606280290062 0x861a88d930051)) (q (w 0x2d641688e3112fd 0x404010891b061a 0xa4275893706a2 0x4406288b70002) (w 0x16b402040118096 0x1cc01c802e8043 0x4602580110052 0x22b448880451ad9)))) (q (q (q (w 0x4c00280011212 0x427680528053 0x4432480c6805f 0xe604280008063) (w 0x16d40f38031005d 0xa6008870f0052 0x22e4017c4eb0001 0x350c05e40298052)) (q (w 0x249400284f3105e 0x734000853701f2 0xd4430d80fb03a2 0x246a018c8b70022) (w 0x16dc01480310072 0x4c014890f0022 0x101c07280de8053 0x19402c842d071e))) (q (q (w 0x201441280a90766 0x30c42f4864b09ae 0x91c3d787d10a1e 0x188c31089ab0656) (w 0x25044bf88b30bb2 0x1c3c1a88d1d0b76 0x4432480010a6e 0xdc00980290dee)) (q (w 0x20400e40318052 0x3140148031003b 0x2a3403680298096 0x4c01488e70022) (w 0x1d943c080608053 0xd4403c40318066 0x186c2da80291ed6 0xa424980750022))))) (q (q (q (q (w 0xa424980570d9a 0x443108d44806f 0x17ac0d540398052 0x19f414c854f1a6a) (w 0x2bac16880550c46 0x4046ca8f231ed6 0x2cc401b82451366 0x1d400885b50072)) (q (w 0xd4436680290926 0xde014849300ae 0xa601b804d0051 0x192401489f913d9) (w 0x31400980370022 0x3e4025801c8023 0x429b8011005e 0x308c0124001818a))) (q (q (w 0x5942388805033e 0x19c59580d109ca 0x48c01f8027104a 0x27c64b8cb710c6) (w 0xd44848101030e 0xd405880010026 0x17ca008c0010026 0x444868b211402)) (q (w 0x244c01a800b00ea 0x142be890f115a 0x283a008c0010026 0x80476a88130872) (w 0xbfc02784f900a2 0x2bc2d58555030e 0x13ac02d401d8002 0x5a00ec001003a)))) (q (q (q (w 0x9639f80bf06b6 0x4002801d0205 0x2be200ec00100fe 0x307442e892b030e) (w 0xf41d883a90162 0x1400e8493048a 0x7600080110b56 0x22c0c3861f0179)) (q (w 0x16a427c882f030e 0xb9c2758931020a 0x24940088555000a 0x24e447888b7126e) (w 0x352014c001003a 0x20bc0c3845316c2 0x2404012807309f2 0x24dc01484eb0762))) (q (q (w 0x744928939116e 0x33200ec001000a 0x62c00c85290a5e 0x2804408803b051e) (w 0x66000800b0176 0x32409b81650195 0x64262880109ca 0x13c04f80510142)) (q (w 0x740028537030e 0x4c00080110b56 0x409e80a28053 0x18c21c8310805f) (w 0x16c05181791586 0x16ac08180af0052 0x400e80110aaa 0x24c404d88f08053)))))) (q (q (q (q (q (w 0x37201ac0010052 0xc24480470c82 0x62c07587a10e6e 0x2ec298802d085a) (w 0xdc639880c806f 0xd432485e90eb2 0x24e4478801d0dee 0x14dc00880290b5a)) (q (w 0x13ec60740358002 0x2b0c01f8e19069e 0x22dc49285550126 0xcac65e81870b5a) (w 0xa401a882f0022 0x3c0154035803a 0xf943a381df02c2 0x1b0428e8b710866))) (q (q (w 0x12f423a8ba30046 0x2ea4498400f8026 0x8c560838f001e 0x38c1628ba301e2) (w 0x30dc0378475097a 0x7437b80110afa 0x23c401a81050d82 0x4c00080291272)) (q (w 0x450080b6801f 0x8e00080050162 0x6741d480210775 0x22c40028187009e) (w 0x22aa010c0010046 0x8c010802989da 0x1b84574819c8043 0xc441bb84fb17de)))) (q (q (q (w 0x206c58c81791586 0x16ac01188b10042 0x7437b8555000a 0x86000800f0022) (w 0x1dba011c5050eb9 0x8c0c8850118b6 0x42d685550eba 0x263c60089308047)) (q (w 0x325c62d8a3b003e 0x28ac0e685550a6e 0x249401f85ad0752 0x4409e8005003a) (w 0x3c01088b70202 0x122015c0210156 0xcc76f40358002 0x2ef462d807d152a))) (q (q (w 0x24c42f481f503fe 0xcac0118901006a 0x364c1a4802b105e 0xec44928555007e) (w 0x16b41d48a2b039a 0x4400e800f116e 0x43a007c021000a 0x314010800f030e)) (q (w 0xec5ef8016801f 0x13e4028806308a6 0x4140c380771022 0x1b1423a8b0d010a) (w 0x24b4007891f11ea 0x142008c0130002 0x41404f80770032 0x247c3628b0d010a))))) (q (q (q (q (w 0x447a8475001e 0x4008893b0026 0x4600088bb000a 0x5e0008a0100d5) (w 0x159200cc0010185 0x9c06d8bb90ffa 0x2b0c045803f10c6 0x4040bc832b152a)) (q (w 0x24ec58680170032 0x24b4489801100f6 0x4c00080051176 0x18bc147866c8023) (w 0x22d421e85e7061a 0x64429f87010ff6 0x22b4195818102fe 0xc45de40198026))) (q (q (w 0x2ee413c81ff003b 0x2b0c01f85e90656 0x39c26d402182f2 0x2540b280dd014a) (w 0x284400818b026e 0x13140c380c90116 0x14401784e511ca 0x2c13f800f01ae)) (q (w 0x2392011c0010026 0x941bf88f3013e 0x5e403184530076 0x22a405780d70046) (w 0x440058005001e 0x13b447c40238002 0x2c0e28827002e 0x36040cc84a08057)))) (q (q (q (w 0x40418681b309fe 0x113431685e2805f 0x1c49987e30f2a 0x218c01380170696) (w 0x1dec04587f50b1a 0x46778101030e 0x92c06e40178026 0x62c09b809503ee)) (q (w 0x208c71180c91006 0x4c008800b098a 0x1f2c61884c08063 0x344003833908e2) (w 0x404045894b004e 0x233a003c0010bd2 0x196c7108957088e 0x1c04000837106da))) (q (q (w 0x20a402e85e9000e 0xc427681e3104a 0xac0178cef002e 0x1ec0058005001e) (w 0x401181010022 0xbc48640078026 0x3844848907017a 0x19fc54483cb078e)) (q (w 0x34d43c282cf0cfa 0x9c06d8b2b16c2 0x5e4652812310c6 0x140078101000e) (w 0x1e00980110046 0x343fd818d18d5 0x14dc26280c909ca 0x2c01480131622)))))))) (q (q (q (q (w 0x11342108c1e801b 0x61c2e987f50a6a 0x22d44fc89270052 0x8c002881b001a) (w 0x2c01e88ad1162 0x4c0038b110022 0x6c5058082801b 0xc34317874714f6)) (q (w 0x249c00e40178026 0x5c45a89f903fe 0x22ac13a8bb904aa 0x64561832b19b6) (w 0xf4588800d02f2 0x1c45888ad115e 0x44005802300f6 0x52003c013001e))) (q (q (w 0x93c34e860b1d1a 0x77c07280870166 0x2acc00180dd014a 0x139405d82a30a26) (w 0xc3435f802d0a62 0x24e4007891b0c5e 0x400388f108ea 0xdec1a78c0e8007)) (q (w 0x5fc1958093007e 0x144c55980b50456 0x2494001882f0a62 0x24dc0c38649116e) (w 0x41435f862f01da 0x246c49c88f100be 0xe000800f000e 0x1d6401b88d11019)))) (q (q (q (w 0x243c27684f9126e 0xc49888f11272 0x2e0008013000e 0x22006cd4313fd) (w 0x2c00681050a3a 0x24e447880031262 0x400780071236 0x1c00f88b68007)) (q (w 0x292a004c5370006 0xd3c27f813f0456 0x2466d853b0692 0x24dc01f8c971476) (w 0x1afc4928005004a 0x14dc49c800f1236 0x61c00388b70202 0x1c16480010006))) (q (q (w 0x3c1bf891a8007 0x1c00189011272 0xc05540018002 0x844174005800e) (w 0x24dc7308925000a 0x22dc001890109d6 0x1c48780011262 0x2580c50026)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h106 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u101 Z1932 101),Z2790⟩,⟨⟨Z287,(R Z4029 u20 20),Z287,Z287⟩,(R Z1205 u20 20),(R u106 Z2145 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u12 Z522 12),Z4138,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1470 u157 157),Z2383,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1672 1) 37),Z2613,Z3488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3951,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z2814⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4154,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u32 Z1511 32),Z2416,Z3239⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),Z2644,Z3602⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3989,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),(R u36 Z2017 36),Z2852⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1339,Z2255,(R u121 Z3037 121)⟩,⟨(R Z692 u142 142),Z1546,(R u110 Z2464 110),Z3293⟩,⟨Z927,(R Z1814 u100 100),Z2677,Z3694⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2053,Z2890⟩,⟨⟨(R u12 Z471 12),Z4101,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1393,(R u110 Z2359 110),(R u57 Z3112 57)⟩,⟨(R u79 Z762 79),(R u79 Z1596 79),(R (R Z2562 u58 58) u178 178),Z3321⟩,⟨Z972,(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3913,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u92 Z1033 92),(R u110 (R u101 Z1936 101) 110),Z2794⟩,⟨⟨Z292,(R Z4033 u20 20),Z292,Z292⟩,Z1220,(R u110 (R u106 Z2156 106) 110),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u85 Z1484 85),Z2390,(R u110 Z3198 110)⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u59 59) u179 179),Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),Z2829⟩,⟨⟨(R Z379 u136 136),Z4055,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1282,Z2205,(R u121 Z2976 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4158,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u32 Z1515 32),(R u79 Z2421 79),Z3246⟩,⟨Z901,(R u36 Z1773 36),Z2648,Z3635⟩⟩,⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u85 Z1110 85),Z2025,Z2859⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1358,(R u37 Z2287 37),(R u121 Z3041 121)⟩,⟨(R (R Z697 u46 46) u142 142),Z1553,(R u110 Z2476 110),Z3301⟩,⟨Z934,(R u36 Z1825 36),Z2684,Z3752⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4014,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1159 85),(R Z2062 u100 100),Z2906⟩,⟨⟨(R u106 Z492 106),Z4126,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u92 Z1435 92),(R u110 (R u106 Z2366 106) 110),(R u121 Z3132 121)⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),(R (R Z2567 u58 58) u178 178),Z3327⟩,⟨Z982,(R u101 Z1891 101),Z2764,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u110 (R u101 Z1940 101) 110),Z2798⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,Z1235,(R u106 Z2167 106),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z556 79),Z4146,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1493 85),(R Z2406 u15 15),Z3225⟩,⟨Z818,(R u36 Z1724 36),Z2627,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R u101 Z1995 101),Z2838⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2217,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u79 Z647 79),Z4162,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1520,(R u79 Z2427 79),Z3258⟩,⟨(R Z906 u20 20),Z1785,(R u36 Z2653 36),Z3661⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4001,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u36 Z2030 36),Z2872⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 (R u101 Z2307 101) 110),(R u92 Z3087 92)⟩,⟨(R u110 Z706 110),(R u32 Z1560 32),Z2486,(R Z3312 u96 96)⟩,⟨Z956,(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2697 u100 100),Z3757⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4018 u20 20),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z2910⟩,⟨⟨(R u106 Z504 106),Z4130,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u110 Z2370 110),(R u121 Z3144 121)⟩,⟨(R u79 Z775 79),(R u32 Z1620 32),Z2588,Z3384⟩,⟨(R u92 Z1017 92),(R u101 Z1896 101),Z2768,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z2806⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,(R u57 Z1248 57),Z2188,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z567 12),Z4150,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u32 Z1503 32),(R u79 Z2412 79),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1755 106),Z2639,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),(R u101 Z2000 101),Z2842⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,(R u92 Z1317 92),Z2221,(R u121 Z3027 121)⟩,⟨⟨(R u79 Z660 79),Z4166,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1536,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3262⟩,⟨Z923,Z1810,(R u36 Z2661 36),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),Z2046,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,(R u92 Z1372 92),(R u101 Z2317 101),Z3099⟩,⟨Z718,(R Z1579 u15 15),(R u121 Z2516 121),(R Z3316 u96 96)⟩,⟨Z968,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z3811⟩⟩,⟨⟨⟨Z247,(R Z4025 u20 20),Z247,Z247⟩,(R u32 Z1191 32),(R u121 (R u106 Z2100 106) 121),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z515 12),Z4134,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u21 Z1456 21),(R u110 (R u106 Z2374 106) 110),Z3167⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2592,Z3418⟩,⟨(R u92 Z1023 92),Z1905,Z2773,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1029 92),(R u110 (R u101 Z1933 101) 110),Z2791⟩,⟨⟨Z288,(R Z4030 u20 20),Z288,Z288⟩,Z1214,(R u110 (R u106 Z2148 106) 110),(R u121 Z2930 121)⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,(R u85 Z1475 85),Z2385,(R u110 Z3187 110)⟩,⟨(R u32 (R u12 Z794 12) 32),(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u59 59) u179 179),Z3491⟩⟩,⟨⟨⟨Z35,Z3952,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z2815⟩,⟨⟨Z353,Z4049,Z353,Z353⟩,(R u121 Z1274 121),(R (R Z2196 u59 59) u171 171),(R u121 Z2973 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4155,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R u32 Z1512 32),(R u79 Z2417 79),Z3241⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2645,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2019,Z2855⟩,⟨⟨(R u1 Z421 1),Z4086,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,(R u106 Z2261 106),(R u121 Z3038 121)⟩,⟨(R (R Z693 u46 46) u142 142),(R Z1547 u96 96),Z2469,Z3295⟩,⟨Z929,(R Z1815 u100 100),Z2678,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u151 151),Z2057,Z2894⟩,⟨⟨(R u12 Z473 12),Z4102,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1422 92),(R u110 (R u106 Z2361 106) 110),(R u57 Z3117 57)⟩,⟨(R u79 Z765 79),Z1597,(R (R Z2563 u58 58) u178 178),Z3322⟩,⟨Z979,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u92 Z1035 92),(R u101 Z1937 101),Z2795⟩,⟨⟨(R Z298 u69 69),Z4034,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,(R u106 Z2158 106),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z551 79),Z4143,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1487 85),Z2394,(R u110 Z3204 110)⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2620 u59 59) u179 179),Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1986 101),Z2830⟩,⟨⟨Z391,Z4056,Z391,Z391⟩,Z1288,Z2206,(R u121 Z2977 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4159,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u32 Z1516 32),(R u79 Z2424 79),Z3247⟩,⟨Z902,(R u36 Z1774 36),Z2649,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3998,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),Z2026,Z2862⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3050⟩,⟨Z698,(R u32 Z1554 32),(R u110 Z2477 110),Z3302⟩,⟨Z936,(R u36 Z1828 36),Z2686,Z3753⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4015,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1166 85),(R Z2063 u100 100),Z2907⟩,⟨⟨(R u106 Z495 106),Z4127,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),(R u110 (R u106 Z2367 106) 110),(R u121 Z3137 121)⟩,⟨(R u79 Z772 79),(R u32 Z1608 32),Z2577,Z3328⟩,⟨Z983,(R u101 Z1892 101),Z2765,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3941,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u101 Z1941 101),Z2802⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u57 Z1239 57),Z2170,(R u121 Z2938 121)⟩,⟨⟨(R u79 Z557 79),Z4147,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1496,(R Z2408 u15 15),Z3226⟩,⟨(R (R Z829 u76 76) u96 96),(R u36 Z1725 36),Z2630,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z2839⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2218,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z648 79),Z4163,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1525,(R u79 Z2428 79),Z3259⟩,⟨Z920,Z1791,(R u36 Z2655 36),Z3663⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),Z2031,Z2875⟩,⟨⟨(R u65 Z449 65),Z4094,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1368 92),(R u110 (R u101 Z2310 101) 110),(R u92 Z3093 92)⟩,⟨(R u110 Z707 110),(R u32 Z1562 32),Z2488,(R Z3313 u96 96)⟩,⟨(R Z957 u20 20),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2699 u100 100),Z3773⟩⟩,⟨⟨⟨Z173,(R Z4020 u20 20),Z173,Z173⟩,Z1180,(R Z2086 u42 42),Z2911⟩,⟨⟨(R u106 Z505 106),Z4131,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1447,(R u110 Z2371 110),(R u121 Z3150 121)⟩,⟨(R u79 Z776 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2589,Z3390⟩,⟨Z1018,(R u101 Z1898 101),Z2769,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3945,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z2811⟩,⟨⟨(R u79 Z343 79),Z4045,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1251 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z570 12),Z4151,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u32 Z1504 32),Z2413,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1756 106),Z2641,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z2009,Z2849⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1325 92),Z2222,(R u121 Z3028 121)⟩,⟨⟨(R Z669 u69 69),Z4167,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1543,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3263⟩,⟨Z924,Z1811,(R u36 Z2664 36),Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),Z2047,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u12 Z460 12),Z4098,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1373 92),(R u101 Z2320 101),Z3105⟩,⟨(R u79 Z752 79),(R u79 Z1591 79),Z2537,Z3317⟩,⟨Z969,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37),Z3813⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4026 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1196 32),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R u12 Z516 12),Z4135,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1458 21),(R u110 Z2375 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u12 Z790 12),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2593,Z3427⟩,⟨(R u92 Z1024 92),(R u37 Z1906 37),Z2776,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3910,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1030 92),(R u101 Z1934 101),Z2792⟩,⟨⟨Z289,(R Z4031 u20 20),Z289,Z289⟩,Z1215,(R u106 Z2152 106),(R u121 Z2931 121)⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,(R u85 Z1481 85),Z2387,(R u110 Z3192 110)⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u59 59) u179 179),Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3953,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1069 85),(R u37 Z1974 37),Z2823⟩,⟨⟨Z369,Z4051,Z369,Z369⟩,(R u121 Z1277 121),Z2201,(R u121 Z2974 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4156,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R u32 Z1513 32),(R u79 Z2418 79),Z3242⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1770 36),Z2646,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u36 Z2022 36),Z2856⟩,⟨⟨(R Z429 u137 137),Z4087,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1353,(R (R Z2274 u76 76) u100 100),(R u121 Z3039 121)⟩,⟨(R (R Z694 u46 46) u142 142),(R Z1549 u96 96),(R u110 Z2474 110),Z3296⟩,⟨Z930,(R u36 Z1819 36),Z2680,Z3703⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,(R u85 Z1156 85),(R Z2058 u100 100),Z2902⟩,⟨⟨(R Z484 u42 42),Z4124,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u92 Z1424 92),(R u110 (R u106 Z2362 106) 110),(R u57 Z3118 57)⟩,⟨(R u79 Z767 79),(R u79 Z1598 79),(R (R Z2565 u58 58) u178 178),Z3323⟩,⟨Z980,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u101 Z1938 101),Z2796⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4036,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1224,(R u110 (R u106 Z2160 106) 110),(R u121 Z2935 121)⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,(R u85 Z1488 85),Z2399,Z3206⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1704 65) 101),Z2623,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3957,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u101 Z1987 101),Z2832⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,Z1293,Z2211,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4160,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1518,Z2425,Z3251⟩,⟨Z903,(R u36 Z1775 36),(R u36 Z2650 36),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3999,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u36 Z2028 36),Z2863⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3052⟩,⟨(R u110 Z701 110),(R u32 Z1557 32),Z2478,Z3304⟩,⟨Z954,(R u36 Z1830 36),Z2688,Z3755⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4016,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1168 85),Z2064,Z2908⟩,⟨⟨Z502,Z4128,Z502,Z502⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),(R u110 (R u106 Z2368 106) 110),(R u121 Z3138 121)⟩,⟨(R u79 Z773 79),(R u32 Z1609 32),Z2583,Z3372⟩,⟨Z985,(R u101 Z1894 101),Z2766,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z2803⟩,⟨⟨(R u79 Z334 79),Z4042,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1242 57),Z2181,(R u121 Z2939 121)⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,Z1500,Z2409,Z3227⟩,⟨Z830,(R u36 Z1728 36),Z2632,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3981 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u101 Z1997 101),Z2840⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2219,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u79 Z656 79),Z4164,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1532,Z2429,Z3260⟩,⟨Z921,Z1808,Z2658,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),Z2035,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1369 92),(R u110 (R u101 Z2311 101) 110),(R u92 Z3096 92)⟩,⟨(R u110 Z713 110),Z1566,(R u57 Z2490 57),(R Z3314 u96 96)⟩,⟨(R Z959 u20 20),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2700,Z3774⟩⟩,⟨⟨⟨Z179,(R Z4021 u20 20),Z179,Z179⟩,Z1182,(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨⟨(R Z506 u76 76),Z4132,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u21 Z1449 21),(R u110 (R u106 Z2372 106) 110),Z3155⟩,⟨Z777,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2590,Z3415⟩,⟨(R u92 Z1020 92),(R u101 Z1901 101),Z2770,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),Z2812⟩,⟨⟨(R u79 Z344 79),Z4046,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1265 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z576 12),Z4152,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1507,Z2414,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1757,Z2642,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3985,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),Z2011,Z2850⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1326 92),(R u106 Z2250 106),(R u121 Z3029 121)⟩,⟨Z671,Z1544,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3291⟩,⟨Z925,(R Z1812 u100 100),Z2674,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2051,Z2887⟩,⟨⟨(R u12 Z462 12),Z4099,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1375 92),(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨(R u79 Z756 79),Z1592,Z2541,Z3318⟩,⟨Z970,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩,⟨⟨⟨Z284,(R Z4027 u20 20),Z284,Z284⟩,(R u32 Z1197 32),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z520 12),Z4136,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u21 Z1461 21),(R u110 Z2379 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u32 Z791 32),Z1659,Z2594,Z3443⟩,⟨Z1025,(R u37 Z1908 37),Z2777,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3911,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1031,(R u101 Z1935 101),Z2793⟩,⟨⟨Z290,(R Z4032 u20 20),Z290,Z290⟩,Z1218,(R u110 (R u106 Z2154 106) 110),(R u121 Z2932 121)⟩,⟨⟨(R Z538 u15 15),Z4141,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u85 Z1482 85),Z2388,Z3193⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u59 59) u179 179),Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R Z1983 u167 167),Z2824⟩,⟨⟨(R Z375 u136 136),Z4052,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1280 121),Z2204,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z618,Z4157,Z618,Z618⟩,(R u32 Z1514 32),Z2420,Z3245⟩,⟨Z883,(R u36 Z1771 36),Z2647,Z3632⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,(R u85 Z1109 85),(R u36 Z2023 36),Z2858⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2276,(R u121 Z3040 121)⟩,⟨(R (R Z695 u46 46) u142 142),(R Z1550 u96 96),(R u110 Z2475 110),Z3298⟩,⟨Z932,(R u36 Z1822 36),Z2682,Z3706⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,(R u85 Z1157 85),(R Z2059 u100 100),Z2903⟩,⟨⟨Z491,Z4125,Z491,Z491⟩,(R u92 Z1429 92),(R u110 Z2365 110),Z3129⟩,⟨(R u79 Z769 79),(R u79 Z1599 79),(R (R Z2566 u58 58) u178 178),Z3325⟩,⟨Z981,(R u101 Z1890 101),Z2753,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3916,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u110 (R u101 Z1939 101) 110),Z2797⟩,⟨⟨(R u79 Z331 79),Z4037,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1227,(R u110 (R u106 Z2161 106) 110),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z555 79),Z4145,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1490 85),(R Z2404 u15 15),Z3211⟩,⟨(R u79 Z812 79),Z1712,Z2626,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3958,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1988 101),Z2837⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2214,(R u121 Z2979 121)⟩,⟨⟨(R u79 Z645 79),Z4161,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1519,(R u79 Z2426 79),Z3252⟩,⟨(R Z904 u20 20),Z1782,Z2652,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4000,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u36 Z2029 36),Z2869⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 (R u101 Z2304 101) 110),(R u92 Z3085 92)⟩,⟨Z702,(R u32 Z1558 32),Z2481,Z3307⟩,⟨Z955,(R u36 Z1831 36),Z2691,Z3756⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4017 u20 20),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1170 85),(R u57 Z2076 57),Z2909⟩,⟨⟨(R u106 Z503 106),Z4129,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R u110 Z2369 110),(R u121 Z3143 121)⟩,⟨(R u79 Z774 79),(R u32 Z1614 32),Z2586,Z3380⟩,⟨Z988,(R u101 Z1895 101),Z2767,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3943 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z2804⟩,⟨⟨(R u79 Z335 79),Z4043,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1245 57),Z2183,(R u121 Z2940 121)⟩,⟨⟨(R u12 Z566 12),Z4149,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u32 Z1501 32),Z2411,Z3231⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1737 u42 42),Z2636,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3982 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z2841⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,(R u92 Z1316 92),Z2220,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z657 79),Z4165,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1533,Z2435,Z3261⟩,⟨Z922,Z1809,(R u36 Z2659 36),Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4004,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),Z2045,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,(R u92 Z1370 92),(R u101 Z2316 101),(R u92 Z3097 92)⟩,⟨(R u110 Z715 110),Z1571,Z2511,(R Z3315 u96 96)⟩,⟨Z967,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z3810⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4024 u20 20),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u32 Z1190 32),(R u121 (R u106 Z2096 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,(R u21 Z1452 21),(R u110 (R u106 Z2373 106) 110),Z3158⟩,⟨(R u12 Z788 12),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2591,Z3417⟩,⟨Z1022,(R u101 (R Z1904 u69 69) 101),Z2771,(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),Z2813⟩,⟨⟨(R u79 Z346 79),Z4047,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4153,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1510,(R u79 Z2415 79),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1758 106),Z2643,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u36 Z2016 36),Z2851⟩,⟨⟨(R u1 Z415 1),Z4084,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 Z1328 92),(R u106 Z2252 106),(R u121 Z3036 121)⟩,⟨Z674,Z1545,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3292⟩,⟨Z926,(R Z1813 u100 100),Z2675,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),Z2052,Z2889⟩,⟨⟨(R u12 Z470 12),Z4100,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1384,(R u110 (R u106 Z2356 106) 110),(R u57 Z3111 57)⟩,⟨(R u79 Z759 79),(R u79 Z1595 79),Z2560,Z3319⟩,⟨Z971,(R u37 Z1878 37),(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩,⟨⟨⟨Z285,(R Z4028 u20 20),Z285,Z285⟩,(R u32 Z1202 32),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z521 12),Z4137,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1462 21),Z2382,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z792,(R u37 (R u1 Z1666 1) 37),Z2610,Z3449⟩,⟨(R u92 Z1026 92),(R u37 Z1911 37),Z2778,Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
