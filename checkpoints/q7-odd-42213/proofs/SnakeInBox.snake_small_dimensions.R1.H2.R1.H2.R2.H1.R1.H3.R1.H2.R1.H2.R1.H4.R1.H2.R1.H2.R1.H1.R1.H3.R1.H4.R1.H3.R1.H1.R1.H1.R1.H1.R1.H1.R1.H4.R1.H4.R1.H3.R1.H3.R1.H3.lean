import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s2752633 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 123709085573265) (lf 3227907)) (node (lf 1122437) (lf 32988906012692) (lf 123709890978005) (lf 3277151)) (node (lf 12282159239) (lf 1564735) (lf 468429893160960036) (lf 16912449571)) (node (lf 55528088969221) (lf 13960265864) (lf 140753327751344) (lf 123159530176596))) (node (node (lf 1597587) (lf 15906250925) (lf 1744981) (lf 3293463)) (node (lf 13892706439) (lf 34638307581975) (lf 69825498701911) (lf 3162491)) (node (lf 1269787) (lf 4228259873) (lf 468430992672604198) (lf 138549740404776)) (node (lf 8412526037914533249156) (lf 1794255) (lf 1892535) (lf 125359358771296))) (node (node (lf 11074183301) (lf 11879702695) (lf 51682885648406) (lf 3244331)) (node (lf 3025491222364862709779) (lf 4094124083) (lf 14967070935) (lf 123154966773776)) (node (lf 414364153214566412) (lf 55531042086981) (lf 68726792429645) (lf 13087719478)) (node (lf 100616656707719) (lf 15906480325) (lf 141304224653533) (lf 138553901154406))) (node (node (lf 11208351879) (lf 11215841098488869093392) (lf 53332555817045) (lf 3211591)) (node (lf 117110136283283) (lf 4094074925) (lf 1013431976714698912) (lf 1597603)) (node (lf 1319057) (lf 12027664488512300269574) (lf 13503584176538449985582) (lf 15033983072)) (node (lf 97318121808009) (lf 14966989007) (lf 572024230268092478) (lf 97318121808009)))) (node (node (node (lf 155655) (lf 1925307) (lf 15101206733) (lf 3318163)) (node (lf 1384585) (lf 103916265447573) (lf 139103322218709) (lf 3309923)) (node (lf 12282159239) (lf 8523341879) (lf 15839568036) (lf 98967321215016)) (node (lf 88253503491431971867082756) (lf 745549) (lf 811091) (lf 15772319828))) (node (node (lf 2483101701) (lf 15906349229) (lf 46734747664404) (lf 3195173)) (node (lf 44533509398541) (lf 34088551759894) (lf 12913153249393756520526) (lf 3277179)) (node (lf 14698373275) (lf 4161241120) (lf 66527500755045) (lf 13087703092)) (node (lf 56628003282983) (lf 1053962173398220994) (lf 8523849851) (lf 136354475212896))) (node (node (lf 1105927) (lf 11745419407) (lf 1794139) (lf 3211569)) (node (lf 84672462880915) (lf 4501284810151336230938) (lf 17114587343) (lf 136349106503696)) (node (lf 10403111055) (lf 14295867589) (lf 16980484325) (lf 125356540198966)) (node (lf 8486322024707362447522) (lf 8707854109071898083468) (lf 140754468831420) (lf 16912449643))) (node (node (lf 13356032135) (lf 11879686289) (lf 6241869909) (lf 3342663)) (node (lf 117110136283269) (lf 8389107757) (lf 1153045214430625952) (lf 14362632278)) (node (lf 1335331) (lf 13893165191) (lf 17114718415) (lf 15436636262)) (node (lf 828755251310133384) (lf 13893165199) (lf 17249067257) (lf 828755251310133384)))) (node (node (node (lf 9518817198302440767492) (lf 4094042157) (lf 15101206673) (lf 3326217)) (node (lf 95117487743109) (lf 103366442524836) (lf 1135030266232520916) (lf 3342701)) (node (lf 12416458901) (lf 12819325111) (lf 1892455) (lf 116559507521576)) (node (lf 95119098552453) (lf 876623) (lf 2089209) (lf 123159664394326))) (node (node (lf 4630814725) (lf 4228259887) (lf 14765695172) (lf 3162407)) (node (lf 7674638256168252850316) (lf 12416639145) (lf 140202833862875) (lf 10939924496)) (node (lf 6241624091) (lf 1597507) (lf 1925227) (lf 125356405981236)) (node (lf 56628540203047) (lf 7315529805) (lf 8523833403) (lf 15301697636))) (node (node (lf 2617434119) (lf 1450033) (lf 6376087635) (lf 3162431)) (node (lf 46732801122323) (lf 104466222637210) (lf 53332689952801) (lf 11275624488)) (node (lf 999903581619568782) (lf 15369543813) (lf 16980484269) (lf 136351656640566)) (node (lf 26940786663461) (lf 7449747535) (lf 2089087) (lf 138555109113976))) (node (node (lf 1188959098322862084) (lf 3959857203) (lf 6510321749) (lf 3260747)) (node (lf 1252030384766599174) (lf 8389107765) (lf 59930162520133) (lf 15302156388)) (node (lf 811043) (lf 127008023109831) (lf 16040960209) (lf 1925315)) (node (lf 483373) (lf 1712209) (lf 141304224751841) (lf 483373)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 6107603027) (lf 3293461)) (node (lf 9731956871) (lf 1499191) (lf 1826911) (lf 3285391)) (node (lf 101165808402580) (lf 17114325167) (lf 61029808365639) (lf 126455112319016)) (node (lf 125906229502117) (lf 1695949) (lf 2089191) (lf 15772336214))) (node (node (lf 13221568645) (lf 7449468967) (lf 120960574849172) (lf 3309863)) (node (lf 1543675923) (lf 16711622837) (lf 15101321431) (lf 9664225296)) (node (lf 6241624085) (lf 811075) (lf 1007723) (lf 136351522422836)) (node (lf 88859811120685952352403462) (lf 7315628109) (lf 68727664902236) (lf 139653278580836))) (node (node (lf 10134560903) (lf 3288703017) (lf 14832853147) (lf 3227973)) (node (lf 46732801122309) (lf 8389107771) (lf 53332622835744) (lf 12215148598)) (node (lf 270353) (lf 1630279) (lf 1957999) (lf 14228676692)) (node (lf 468400752277356552) (lf 7449862223) (lf 69827176546398) (lf 468400752277356552))) (node (node (lf 1122439) (lf 92484965266054652776169490) (lf 68725718556749) (lf 3293521)) (node (lf 14429642899) (lf 103916332548268) (lf 57731139018789) (lf 1335403)) (node (lf 29140078370853) (lf 13960265924) (lf 140753462198448) (lf 16913031292)) (node (lf 876603) (lf 15101206735) (lf 3162371) (lf 876603))))) (node (node (node (node (lf 155653) (lf 1925293) (lf 14027448465) (lf 3252619)) (node (lf 11342585993) (lf 29140413874196) (lf 139103322218715) (lf 3293535)) (node (lf 14429642887) (lf 4228341815) (lf 486444291670442020) (lf 16912769148)) (node (lf 55528894341157) (lf 13960249480) (lf 1007715) (lf 125358553464916))) (node (node (lf 873787397950718084) (lf 12684992677) (lf 51132995510293) (lf 3326231)) (node (lf 13892968591) (lf 34088551858214) (lf 69825498701903) (lf 3187075)) (node (lf 1270064576834265106) (lf 4094042145) (lf 495453140528185382) (lf 139649252048936)) (node (lf 8412526040113556504708) (lf 1925327) (lf 1761463) (lf 126458870415456))) (node (node (lf 13221666949) (lf 12819243183) (lf 47834259308566) (lf 3260715)) (node (lf 10134659219) (lf 8254890043) (lf 17114587355) (lf 125353990062096)) (node (lf 12819112091) (lf 55531042021381) (lf 68726792429613) (lf 116560447045686)) (node (lf 127005875314855) (lf 13758931085) (lf 141304224522429) (lf 139653412798566))) (node (node (lf 13355835527) (lf 11879702697) (lf 68725987057755) (lf 3227975)) (node (lf 12147925125) (lf 499765) (lf 1153045214564941984) (lf 14227767331)) (node (lf 1843361) (lf 12027736546106338197510) (lf 17114718439) (lf 15301640259)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 1153061708313116862) (lf 6789194545579406164104)))) (node (node (node (lf 286727) (lf 1053944579064430754) (lf 123709085556881) (lf 3326211)) (node (lf 1140957189) (lf 101716973625493) (lf 139103322218701) (lf 3342691)) (node (lf 14429642887) (lf 8523341871) (lf 129757741613220) (lf 100066832859176)) (node (lf 88255274378863047984037892) (lf 876621) (lf 811059) (lf 136353669906516))) (node (node (lf 4630585349) (lf 8707709976289488437388) (lf 414377900465750036) (lf 3227941)) (node (lf 6493974569610265067656) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3309947)) (node (lf 119859250946194) (lf 34088887386144) (lf 57731273498665) (lf 116560312827956)) (node (lf 30239321546759) (lf 1679437) (lf 8389615707) (lf 138553498501216))) (node (node (lf 1543577607) (lf 16040452263) (lf 6376104027) (lf 3227955)) (node (lf 1220629) (lf 12819341499) (lf 9371954918371161194702) (lf 138548129792016)) (node (lf 14966513807) (lf 15369609413) (lf 15906676941) (lf 126456051843126)) (node (lf 8486285992611741450374) (lf 1695823) (lf 140754468700348) (lf 16913358972))) (node (node (lf 7305658333200028598407) (lf 11879653521) (lf 8389369947) (lf 3162443)) (node (lf 1237015) (lf 1024061) (lf 6913040483) (lf 15033172003)) (node (lf 303139) (lf 15503909063) (lf 17114718383) (lf 876611)) (node (lf 828759099802173576) (lf 16040845519) (lf 141304358969569) (lf 828759099802173576)))) (node (node (node (lf 1106053) (lf 7315267629) (lf 1712273) (lf 3178765)) (node (lf 112709673787525) (lf 103366442524820) (lf 1135030266232520908) (lf 3211631)) (node (lf 12416458889) (lf 17114325179) (lf 61029942616135) (lf 117659019165736)) (node (lf 99517145063557) (lf 745539) (lf 2040039) (lf 125358687682646))) (node (node (lf 9463472261) (lf 7449485359) (lf 14765695124) (lf 3211559)) (node (lf 7674638256168252850312) (lf 16711622839) (lf 15101321435) (lf 92368640737296)) (node (lf 4093911061) (lf 565315) (lf 893035) (lf 126455917625396)) (node (lf 56628540137479) (lf 6241755205) (lf 114248139091603012690067514) (lf 15772450916))) (node (node (lf 4764917767) (lf 3288719401) (lf 8255168603) (lf 3277119)) (node (lf 3556941829) (lf 1548349) (lf 53332622934096) (lf 12080021539)) (node (lf 999903581619536014) (lf 125908377247941) (lf 139104127590605) (lf 138550679928886)) (node (lf 468400752277372964) (lf 6375989319) (lf 69827243663423) (lf 139654620758136))) (node (node (lf 9731907719) (lf 3557187603) (lf 68725987057741) (lf 3293515)) (node (lf 1252047976952643590) (lf 8389107757) (lf 59930162520101) (lf 15435874339)) (node (lf 1351843) (lf 8486466157489704943750) (lf 17248919729) (lf 16643981379)) (node (lf 385059) (lf 53331750412305) (lf 17249050849) (lf 385059)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 5704933395) (lf 3211543)) (node (lf 11745239183) (lf 34638307680295) (lf 53332690034775) (lf 3309935)) (node (lf 101165137297544) (lf 1144019321196298414) (lf 61029808136231) (lf 11275165736)) (node (lf 125906229436549) (lf 1679555) (lf 2089175) (lf 136353804124246))) (node (node (lf 10000375941) (lf 4228243471) (lf 1761367) (lf 3326247)) (node (lf 3422724115) (lf 16711622825) (lf 140202833862863) (lf 13087408144)) (node (lf 270233571573268492) (lf 1614019) (lf 1941739) (lf 138550545711156)) (node (lf 100617059377319) (lf 14027432133) (lf 68727664902204) (lf 15435915366))) (node (node (lf 11208302727) (lf 26941055115281) (lf 14967070875) (lf 3293509)) (node (lf 10182981059645083369476) (lf 4094124085) (lf 53332488618016) (lf 548899)) (node (lf 6509830161) (lf 56630687948871) (lf 69826438291535) (lf 14362001475)) (node (lf 97318121824421) (lf 7449731087) (lf 69827176546366) (lf 97318121824421))) (node (node (lf 11342520455) (lf 1482805) (lf 6241820749) (lf 3342673)) (node (lf 1237127) (lf 138551150198964) (lf 59930162274341) (lf 1925283)) (node (lf 55528357437477) (lf 114362498449544) (lf 130857723101360) (lf 17046683715)) (node (lf 10994736881380318609442) (lf 1712335) (lf 3187075) (lf 10994736881380318609442))))) (node (node (node (node (lf 286725) (lf 1925295) (lf 15101206733) (lf 3260675)) (node (lf 1187977) (lf 32988905898004) (lf 139103053766869) (lf 3318163)) (node (lf 14429905047) (lf 8523341883) (lf 486445941139210276) (lf 17046683683)) (node (lf 55528357404677) (lf 647245) (lf 1007699) (lf 126458065109076))) (node (node (lf 1089541) (lf 11611185293) (lf 50583239802948) (lf 3244315)) (node (lf 927837190414786694) (lf 34088551858198) (lf 69825364451415) (lf 3195259)) (node (lf 12550627475) (lf 34088887386144) (lf 495452590436827174) (lf 100067638165556)) (node (lf 1368103) (lf 1794243) (lf 2039929) (lf 15033262176))) (node (node (lf 13221798021) (lf 16040468655) (lf 51682885550102) (lf 3309867)) (node (lf 10403094675) (lf 4228341811) (lf 14967038159) (lf 126453501706256)) (node (lf 10805764239) (lf 11953868503918561476612) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 127004935774343) (lf 15906611405) (lf 139104127525053) (lf 16643981419))) (node (node (lf 11208417415) (lf 11879702673) (lf 6510321755) (lf 3260743)) (node (lf 14295408773) (lf 8389107765) (lf 9445746397716005126304) (lf 14228414548)) (node (lf 15100813457) (lf 14430101703) (lf 16040911055) (lf 15302418532)) (node (lf 828759099802173604) (lf 14966972615) (lf 17249067261) (lf 828759099802173604)))) (node (node (node (lf 548871) (lf 1417261) (lf 14027432081) (lf 3350935)) (node (lf 3020038157) (lf 103915996881045) (lf 139103053717709) (lf 3178861)) (node (lf 12416376981) (lf 69823216672815) (lf 15369535652) (lf 11274838056)) (node (lf 88255274414894044026257412) (lf 647235) (lf 679987) (lf 138552693194836))) (node (node (lf 2483200005) (lf 1433647) (lf 50583239688212) (lf 3309861)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 12913288357382577635406) (lf 3342715)) (node (lf 2214813717) (lf 4161142816) (lf 66527500754985) (lf 117659824472116)) (node (lf 56628540153895) (lf 5436448837) (lf 8389615675) (lf 139653010145376))) (node (node (lf 2617319431) (lf 12819226767) (lf 6241869907) (lf 3277107)) (node (lf 3556941843) (lf 12685107355) (lf 1843297) (lf 139647641436176)) (node (lf 999887088542466190) (lf 15369674949) (lf 15906676909) (lf 12214689846)) (node (lf 8486322024707295297670) (lf 5436465223) (lf 139104060407996) (lf 17046683755))) (node (node (lf 1122313) (lf 797232803100295312) (lf 53332555767885) (lf 3195211)) (node (lf 47832446984211) (lf 4094074925) (lf 106993846205060452603936802) (lf 15033720928)) (node (lf 319523) (lf 14430036103) (lf 16040714415) (lf 1925187)) (node (lf 828759099802157192) (lf 14966972559) (lf 17249067233) (lf 828759099802157192)))) (node (node (node (lf 1335429) (lf 4094009381) (lf 15101206673) (lf 3293453)) (node (lf 112161729937549) (lf 101167217803412) (lf 1135028616763703500) (lf 3244399)) (node (lf 828750302433935496) (lf 12819292335) (lf 61029942616103) (lf 123156577386536)) (node (lf 125906229469349) (lf 876635) (lf 2040023) (lf 126458199326806))) (node (node (lf 10000343173) (lf 4228243495) (lf 14295793812) (lf 3227943)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 123710025162959) (lf 98965710602256)) (node (lf 6241394709) (lf 581699) (lf 909419) (lf 12080472116)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 2072701) (lf 136354743648356))) (node (node (lf 4765048839) (lf 26941189333009) (lf 4501428942933745877018) (lf 3350935)) (node (lf 5704425477) (lf 4094124085) (lf 53332622934048) (lf 12080930868)) (node (lf 999903581216882830) (lf 125908377182341) (lf 139104127590573) (lf 139650191573046)) (node (lf 468396903785332744) (lf 7449731143) (lf 69827243532351) (lf 139654889193596))) (node (node (lf 9731907719) (lf 3959873587) (lf 6510321741) (lf 3342667)) (node (lf 1237139) (lf 139100906021045) (lf 55531981545509) (lf 15436374118)) (node (lf 1368227) (lf 13356277897) (lf 17248690353) (lf 16644595832)) (node (lf 483375) (lf 53331750395921) (lf 17249018081) (lf 483375)))) (node (node (node (lf 1597575) (lf 12685025453) (lf 5839151123) (lf 3227927)) (node (lf 13892722831) (lf 34638307680279) (lf 69825498701915) (lf 3342703)) (node (lf 101165808402568) (lf 4228358193) (lf 495453140528414790) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 1794253) (lf 2089143) (lf 138552827412566))) (node (node (lf 11074117765) (lf 7449600047) (lf 52232641372183) (lf 3162411)) (node (lf 5570207763) (lf 1116994424628740264) (lf 15101321423) (lf 116557896908816)) (node (lf 414348759649124364) (lf 1630403) (lf 1958123) (lf 139650057355316)) (node (lf 96218610196615) (lf 14832771277) (lf 68727664771132) (lf 15772467302))) (node (node (lf 13355786375) (lf 3288702993) (lf 122060556427418) (lf 3342661)) (node (lf 12147925139) (lf 68723570860085) (lf 141302345490653) (lf 1597475)) (node (lf 794657) (lf 56630151012359) (lf 69826438291503) (lf 14362894422)) (node (lf 101716705222823) (lf 4058707078566841466894) (lf 69827176415294) (lf 101716705222823))) (node (node (lf 9731907717) (lf 33538661720085) (lf 8389369941) (lf 3277139)) (node (lf 1499287) (lf 138551150198956) (lf 486445941139456068) (lf 16643981347)) (node (lf 29139809902597) (lf 114362498449544) (lf 1153052362329948336) (lf 17047249022)) (node (lf 1433773) (lf 14027448465) (lf 3195139) (lf 1433773))))) (node (node (node (node (lf 548869) (lf 1532067) (lf 1712333) (lf 3293443)) (node (lf 11342585993) (lf 103916265447589) (lf 123709890928845) (lf 3195235)) (node (lf 14429642899) (lf 4228309039) (lf 15839568068) (lf 17046986878)) (node (lf 55528894275589) (lf 630851) (lf 1007667) (lf 14227955796))) (node (node (lf 1409359877) (lf 15906218149) (lf 50583239802900) (lf 3178789)) (node (lf 1187857) (lf 30239925518358) (lf 69825364418639) (lf 3219847)) (node (lf 14698111123) (lf 4161241136) (lf 130857387475110) (lf 12080144436)) (node (lf 30239724216359) (lf 1925339) (lf 17181909176) (lf 15772418144))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 122060220711062) (lf 3326251)) (node (lf 10403111059) (lf 8254906427) (lf 17114587351) (lf 15771762704)) (node (lf 14966841505) (lf 11953940561512599404548) (lf 13429788191944845393964) (lf 123157516910646)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 140754468831452) (lf 16644923512))) (node (node (lf 13355901063) (lf 11879686313) (lf 68725718605909) (lf 3293511)) (node (lf 14295670933) (lf 499757) (lf 1153045214564843680) (lf 14362001443)) (node (lf 15100813457) (lf 15503843527) (lf 16040911023) (lf 15435874371)) (node (lf 792726454291169416) (lf 16040714439) (lf 141304359002337) (lf 792726454291169416)))) (node (node (node (lf 548883) (lf 3288703013) (lf 1843409) (lf 3178761)) (node (lf 9887797121270329483268) (lf 846777897163456660) (lf 1008927827197329612) (lf 3309933)) (node (lf 12416376969) (lf 11732696719070832541742) (lf 129757741613220) (lf 13087604776)) (node (lf 99517413531813) (lf 745551) (lf 67076786634802) (lf 139652204838996))) (node (node (lf 4630683653) (lf 3288719399) (lf 121510330671253) (lf 3326245)) (node (lf 7674638247921714299016) (lf 12416639157) (lf 123710025195735) (lf 9663963152)) (node (lf 4093861909) (lf 4026925088) (lf 66527500738601) (lf 123157382692916)) (node (lf 56627600613383) (lf 6241787981) (lf 8523833435) (lf 126459138850916))) (node (node (lf 4764803079) (lf 16040452239) (lf 8255152219) (lf 3309875)) (node (lf 5704425491) (lf 12819325083) (lf 53332690051105) (lf 11274616867)) (node (lf 999903581619568790) (lf 14295801989) (lf 16980484301) (lf 15772074038)) (node (lf 1384489) (lf 6376005711) (lf 1153060608667254972) (lf 17047576702))) (node (node (lf 22541129293829) (lf 3691421747) (lf 68725987057749) (lf 3244363)) (node (lf 47832446984199) (lf 68723570810925) (lf 1876069) (lf 15301640227)) (node (lf 417827) (lf 15503777927) (lf 9372022478413690945710) (lf 1597547)) (node (lf 385069) (lf 8781650092566125265038) (lf 17249050873) (lf 385069)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 5839167571) (lf 3178773)) (node (lf 112161729912964) (lf 103366241058964) (lf 1135030266232471756) (lf 3260783)) (node (lf 87970997764232) (lf 17114325175) (lf 57731273252903) (lf 125355600674856)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 2039991) (lf 14362173526))) (node (node (lf 11074084997) (lf 3154436111) (lf 120960574849172) (lf 3260711)) (node (lf 1204243) (lf 136901614280873) (lf 140202833862871) (lf 100065222246416)) (node (lf 6241624097) (lf 680003) (lf 876643) (lf 15772057652)) (node (lf 88859811084653856798556166) (lf 5167947789) (lf 68727732019293) (lf 138553766936676))) (node (node (lf 9597689991) (lf 3288719377) (lf 14967087323) (lf 3178821)) (node (lf 5704687637) (lf 499771) (lf 436900847076114464) (lf 12214255651)) (node (lf 1318945) (lf 8412670172895966150788) (lf 9298226494919463764140) (lf 14227767363)) (node (lf 468400752277372936) (lf 5302181903) (lf 69826438225983) (lf 468400752277372936))) (node (node (lf 11342520455) (lf 3691405331) (lf 8389402717) (lf 3178833)) (node (lf 12282159251) (lf 139100905971885) (lf 59930430971973) (lf 1925155)) (node (lf 1351717) (lf 14027366537) (lf 140753462198480) (lf 16912449603)) (node (lf 876591) (lf 1513254010252525584) (lf 1157564759124410592) (lf 876591)))) (node (node (node (lf 1335443) (lf 11879686285) (lf 102157552558725185994768402) (lf 3277079)) (node (lf 11745222791) (lf 30239992635415) (lf 53332690001999) (lf 3252619)) (node (lf 101165808386184) (lf 4228358177) (lf 495453140528414758) (lf 136350717116456)) (node (lf 8412490009117514285188) (lf 1695939) (lf 1892567) (lf 139652339056726))) (node (node (lf 13221601413) (lf 4058562945784431820814) (lf 51682885648454) (lf 3195179)) (node (lf 3422740499) (lf 4228358203) (lf 17114603743) (lf 117657408552976)) (node (lf 414364153214615564) (lf 1613893) (lf 1941613) (lf 12214362166)) (node (lf 127005338443943) (lf 14832738501) (lf 68726725247036) (lf 136354877866086))) (node (node (lf 10134610055) (lf 3288670225) (lf 1810525) (lf 3162439)) (node (lf 14295408787) (lf 8389107771) (lf 1153045214564942032) (lf 1335363)) (node (lf 6509830161) (lf 56630687883271) (lf 13503516619794991923246) (lf 15033172035)) (node (lf 97318121824393) (lf 14027448519) (lf 69826371108926) (lf 97318121824393))) (node (node (lf 11342520453) (lf 32988906012708) (lf 8389369933) (lf 3211615)) (node (lf 1761431) (lf 138551150149804) (lf 486445941139456036) (lf 16644333688)) (node (lf 55528894308389) (lf 13289160840) (lf 140753461969072) (lf 117661971955796)) (node (lf 1417379) (lf 15101206735) (lf 3219847) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10fa2d9c5390b65 0x17723ebc35b093e 0x105c22047d98b52 0x16e42c284248fb7) (w 0x1f7e2c285dc8fbb 0x1f86290858b054d 0xea23f1c5870549 0xa923f2c4bd0966)) (q (w 0x105c21347e784de 0x3d407d80228fd3 0x12d41b284468fd7 0x1fbe1a784348fdb) (w 0x1a6431b47f181d2 0x1cec2a487308c6f 0x1fd60b1811c8fe7 0x10ca3fbc4eb0a39))) (q (q (w 0x1a9c33647f981ce 0xad415c871e8ff7 0x1ffe0b181168ffb 0x1cb4400c59b0e79) (w 0x20161b6806a9007 0x141a18bc3170555 0x20261a688078a92 0x202e21f85850bb1)) (q (w 0x1ce2406c3490861 0x1ff63fe87090576 0x63c0ca87b30415 0xdb4223480f82e6) (w 0x204e18485dc9023 0x1e8240ac5e70b95 0x186c07848178a52 0x206e30d80f29033)))) (q (q (q (w 0x8de11d82370545 0x13a211dc3490871 0x9bc141481d881e 0x16442ca879e903f) (w 0x1c4407387089043 0x1ce4073878a9047 0x18263048620904b 0x188639e80e70f1d)) (q (w 0xe5c32286850ce5 0x384149482783f6 0xf5c1ed880a9053 0xf6e1b6802287af) (w 0x191e0fd860d0c8d 0xaaa405c7df087d 0x162c280482b8382 0x1c4c15a872c905b))) (q (q (w 0x187634f861c905f 0x20c638482b10e49 0x20c415a82af0e15 0xdfc1dd83809063) (w 0x188e30686228777 0x8a419c21b0415 0x1d323bac6ff0eea 0x173a41ac71b0562)) (q (w 0xcf41ed48378a9e 0x5cc0ba81e887b7 0x173e29f85ce9073 0x204241dc4170851) (w 0x12fc0a9483d895e 0x210625c8446907f 0x15da421c5af0bb9 0x122c26f48458a92))))) (q (q (q (q (w 0x191632281fa908f 0x21260b184bf09cd 0x15ba0e2c1c503d5 0xf042bb484b87ce) (w 0x115c1df83a8909b 0x213e27384e907ca 0x1faa428c7df0881 0x214e07f86e90eba)) (q (w 0x1fae3ac86e50fd5 0x8a42ac5a30db1 0x1df43aa810101ee 0x216617885bc90af) (w 0x9bc140485b88ee 0x217e0bf828490bb 0x16f2430c085022d 0xae439548638b52))) (q (q (w 0xacc15c872490cb 0x21a618482a290cf 0x1432435c6a30c79 0x21ac309486d869a) (w 0xe0a309c08f03f6 0xd261a4886b880e 0x16f2437c2f104fd 0x163414048718b0e)) (q (w 0x21d618082a290e7 0x21de1cb87fb0d25 0x5dc0e948798abe 0x21a42c3881290f7) (w 0x180243fc4a110fb 0x4432088818d3e 0x221617b820a9107 0x2212443c45f086d)))) (q (q (q (w 0x2204337488585ea 0x752440c3970022 0x17fc40c48898062 0x9fa2ffc0110bfa) (w 0x1a7c337488b84de 0x223e2c184fe911b 0x136a448c4a1087d 0xc24196489382be)) (q (w 0x154e2a98506912b 0xa8a44bc58b0545 0x5fc280489984de 0x182e306860a9137) (w 0x654284857303d9 0x162427e4573856e 0xcfc283460d884a 0x5fc0e9489d884a))) (q (q (w 0x22862d485b8913f 0x109a451c3091131 0x229e23888a581ae 0x16a42dc853f0aed) (w 0x15fc11085769153 0x155e2bb85570443 0x2162455c3f109b5 0x180400848598b52)) (q (w 0x105c44846018c06 0x22b607582a88c07 0x16e2457c6470d39 0x220c0fd48b1876a) (w 0x22ce2c382809107 0x13f2320c64103f5 0x19bc1cb48b58b06 0x22de2c285bc8cdf)))))) (q (q (q (q (q (w 0x17bc3ea48b9884a 0x11c421648bb8bd2 0x22fe1118292917b 0x21a4460c5870bb9) (w 0x17ec2fc80109187 0x17ee23884268bf3 0x1352462c4710fd1 0xbac2de48c788e2)) (q (w 0x232e20b84429193 0x1432466c26f054d 0x128426a48cf86aa 0x234e17285ba91a3) (w 0x216a46ac8710501 0x117c2de485b8b52 0x1c4c250872291af 0x236e06b88c491b3))) (q (q (w 0x2ca46ec0fd0229 0x17bc2bf48df8106 0x238e15d85a691c3 0x214472c1610239) (w 0x23a606b828091cf 0x16f2475c8a30f1d 0x1fec33f48ed88de 0x12b625687fb872e)) (q (w 0x110a477c089023d 0x97c19748f181d6 0x23d62c2843e91e7 0xbfa46fc26b11bd) (w 0x204a100c2fb0402 0xbfe25082fb8b52 0x10e247bc4b909c1 0x55c19448f9867e)))) (q (q (q (w 0x23f623e85bc91f7 0x23fe141858b09fd 0x1782480c47d0fd1 0x2ca2f0c51d0b06) (w 0x11f421349038136 0x241e2d488fc920b 0x24262ad855d104d 0x472485c5890a41)) (q (w 0x1014274490d80b6 0x1722488c48b121f 0x1cdc3f249138a7e 0xffc27347e58e52) (w 0x245e25c84e6922b 0x24661ff84b509cd 0x246e08e80350231 0x110a48ec5f50b4d))) (q (q (w 0xcfc280490b9216 0x24862a485c8923f 0x2412419c2431065 0x39c21a49238196) (w 0x182e3058010924b 0x16fa493c4af088d 0x66c14a492988fa 0x24b6275851e9257)) (q (w 0x148245fc8bf0529 0x2741f7492f89d6 0x10d41a6819e9263 0x103c1c04933852a) (w 0x215614c8854926b 0x141a49bc4890865 0x241249cc54b0696 0xe421a490581ae))))) (q (q (q (q (w 0x24f62d485da9277 0x1d4a49fc36f1269 0xbac3e0494185d6 0xe5c44686589287) (w 0x67a446c3470cb3 0x25160b9803d044a 0x15ba0e4c1750391 0xcf41b9456f8a7a)) (q (w 0xd5e19d835686e7 0x7320e3c175038d 0x5d40e541cd82ea 0x67e0b9819e8397) (w 0x6820cec1730339 0x5cc0d141a182e6 0x212e29e884a8347 0x151a419c1731065))) (q (q (w 0x14cc2a245478a66 0x6d60b681b48a8b 0x6da0dcc16d0371 0x5bc13c41b782da) (w 0x107e19b841e84f3 0xd821a3c333068d 0xcd41b14361866a 0x6260b5818886c7)) (q (w 0xd122b0c5350ac1 0x14d42af43458666 0x13b629b84ec8abf 0x6320c5c16b0315) (w 0x1ec0e2418d82d6 0x716383885680f7 0xf5a427c33b109d 0x14d448443d7894e)))) (q (q (q (w 0x181e303801090af 0x422fec5fd0021 0x18f40fd40118c0a 0x18f631f81fa8c0b) (w 0x9e20fdc64303f5 0x193413c463f8c96 0x9e632782788c87 0xe5a325c66b072d)) (q (w 0x19c41cb464d8cda 0x19ae33983968c9f 0x107a1cbc675072d 0x1a2c276441f8cfa) (w 0x19c634384ec8cdb 0x16ca276c68909d9 0x1ab42d946738d52 0x19f635285b28ceb))) (q (q (w 0x16ca343c6ab0b65 0x1a8c32845b38d42 0x18c635186308ca3 0x181232fc6a30cbd) (w 0x1a8c32546058d46 0x16ce35185b28c97 0x17f2314c6a70c51 0x1a9c31e45fd8d4e)) (q (w 0x1936353864c8c7b 0x19f2338c6a70ce1 0x1a7c315467d8d4e 0x18d634f86348c57) (w 0x18fa331c69f0cc5 0x1a6434b463f8d3e 0x199634c86648d13 0x7ea008c6990021))))))) (q (q (q (q (q (q (w 0x1a6432741fb8d32 0x185634286148c9f 0x196a30cc6850c31 0x1a14333465b8d0a) (w 0x19e634286788ccf 0x181a341c6850d05 0x1a1433546078d0a 0x18be32a862e8cd7)) (q (w 0x184231dc6550c75 0x1dc401146118caa 0xe7e1cf80228cab 0x8a19dc33b0045) (w 0x1dbc01146858dba 0xcc619880228d17 0x8a19ec33d0045 0xe94011439b8736))) (q (q (w 0x1a5e3878022874b 0x8a34cc7650045 0x1de4011469f8eb2 0x1a8e3be80228d43) (w 0x8a352c75d0045 0x1da401146a78e82 0x1aae3b080228d53 0x8a356c7290045)) (q (w 0x841d440238d76 0x1aee37083a88043 0xea200bc0170751 0x1bec35d401d803a) (w 0x195637d86548753 0x1a2a342c1690d09 0x1b7c198468b8df2 0x19b60b8866c8663)))) (q (q (q (w 0x19c2276c17109d9 0x1b4434b467182e2 0x1a6637886988d2f 0x1a8234fc6e50d3d) (w 0x1c1c35146a18e06 0x1a9637486a48d47 0x1aa2353c6d90d4d 0x1bb435546a98dea)) (q (w 0x1ab636a86ac8d57 0x23fa011c6b10045 0x14fc28746b182fe 0x20b413f46bb8b7e) (w 0x1e449f46dd82fe 0x9cc13888828dc3 0xa14140817d0e1f 0x103c1a683828e53))) (q (q (w 0x22fc01b819e8e83 0x843ba4759852a 0x1d763e38017003a 0x1d8620783510705) (w 0x1d9608080f70675 0x1da625884bb0039 0xcba3b7c2290b95 0x35c214477185c6)) (q (w 0x37c07286968ef3 0x84c1da88268efb 0x20b627f85010a66 0xdfa47fc5630af1) (w 0x3dc0808765067a 0x24fe0c982949213 0x5024a3c3ff09bd 0x117c26a408b8116))))) (q (q (q (q (w 0x252e2d888129293 0x22024a6c0410521 0x1402440c41b0832 0x32c2c4828f02ee) (w 0x220a4a7c42d084a 0x210a0d4c1a9035e 0x6b44964843893a 0x5b40b581d292a3)) (q (w 0x255613b82a492a7 0x10924abc0cb0851 0x127426a495988c2 0x74a4aec46112b7) (w 0x11944ad495f8372 0xf0e1e1809692b7 0x13ac4b0c1ad0a41 0x384074833092c7))) (q (q (w 0x259e217838292cb 0x20324b4c3c50b95 0x13043ae496b891a 0x161c151496d898a) (w 0x25c60d582a692df 0x1f3c00b801d0d45 0x25d622f842692e7 0x13fc37749778b9a)) (q (w 0x221a4bcc16b02e2 0x42c40848878196 0x14e42dd87c892f7 0x14e42dc497d8a66) (w 0x260613a858e92ff 0x16f24c1c4c5088d 0xb7e16f89858b5a 0x42e083810b0ee9)))) (q (q (q (w 0x261e11882330bb5 0x262619b83330849 0x262e29c85350bb5 0x14cc325868d0a8d) (w 0x261a4c7c213131b 0x25be118822f12de 0x19da4c8c02f0a09 0x151a33bc3f70c96)) (q (w 0x182c32e49938426 0x2656199802f068a 0x14824cbc53709fd 0x8bc15449998b16) (w 0x14cc4bf499b8462 0x2676275858e92ff 0x267e0b6816b03a9 0x18324d0c2110b7d))) (q (q (w 0xfda4d1c5410682 0x14c29049a58cf2 0x8cc117892c934f 0x26ae27584fe9353) (w 0x109c21683411101 0xf6428e49ad9312 0x1444d349af87a6 0x26c61d68344934f)) (q (w 0x26424d9c4eb09f9 0xee428249918302 0x191c34845058766 0x17624dac5331326) (w 0x17724dbc5390a6a 0x26ee18289b98b62 0x13f24dec4231329 0x158c2f149bf8772)))))) (q (q (q (q (q (w 0x270e27589a69383 0x128c26c83d10bb1 0x265e2998996938b 0x163a4e3c3050651) (w 0x16de2db84f389e6 0x75245ac8b50b75 0x7434c49c9805a 0xe5a4e5c0170042)) (q (w 0x84c4d049cd876a 0x273e1d684249343 0x111a4e8c5e50b95 0xec430649d38932) (w 0xd644e9460d875a 0x14cc29b84fc93a7 0x275e2d885da93ab 0x276621a83bf0925))) (q (q (w 0xbdc4edc5510b91 0x277e19d843493bb 0x1f724f0c0210679 0x157a4f1c3ad0762) (w 0xb644e349e58d3a 0x94c12c8644938f 0x27a6185832c93cf 0x1a924eec5e513b9)) (q (w 0x1e640108017003a 0x27b62d585bc93d7 0xc3a4f7c5410b7d 0xc1c19646538ca6) (w 0x38445f893293e3 0xb5c19449338fe2 0x27d64dd882693e7 0x111a4fbc4190849)))) (q (q (q (w 0x14024fcc10b12da 0x1a6c2af49fb89d6 0x25441ea852093fb 0x27fe0d684eb0a56) (w 0x51605a8145015d 0x28060758359088d 0x276a501c36b0701 0x23224edc20b110a)) (q (w 0x127433548c988ee 0x10644ac449d8946 0x1f3c01089728833 0x131e263877a92b3) (w 0x136a4b9c52b12c5 0x281e2368a0587ea 0xa42504c47709a9 0x11bc3a94a0b82e6))) (q (q (w 0xd941b689e0941b 0x283e2d488c893c3 0x111a508c2eb0651 0xd5c1bf4a1386d6) (w 0x104c1c043bb8776 0xde250bc075142b 0x10d250cc3810072 0x25341494a1b81c2)) (q (w 0x28760d681d2929b 0x1762489c2d31225 0x86c0554a1f8b52 0x28862b485568157) (w 0x288e2a7848d0b8d 0xcba512c3590701 0x13dc2124a2785d2 0x6c445785609453))))) (q (q (q (q (w 0x28ae4c48756915f 0xd824d7c9af09b1 0x196c3474a2d80aa 0xbc517c545068e) (w 0x27da518c4270432 0xd043ee44f789ee 0x6c415147dd8a82 0x6cc1534a33860e)) (q (w 0xf441e6851c946b 0x2c24d7c9af146f 0x148251cc0b30066 0x16fa1aec35d0366) (w 0x85c0c44a3b8a7e 0x125c1ce84908313 0x12461a6819e873b 0x2c40598033012d))) (q (q (w 0x2c60ae88c68067 0x245224bc0970169 0x9340524a3d897a 0xe84259814f029a) (w 0xec1e38096814b 0xee05680b3043e 0x47a10fc3e506e5 0x171a126c08101c6)) (q (w 0x126421f4a3f8be6 0x290e2a485c69483 0x472522c5e90b4d 0x1cc0b08a4781f6) (w 0x93407a869680e7 0x292e24c897a9493 0x293608c8059023d 0xdf2248c34f0921)))) (q (q (q (w 0x195c1a34a4f87e2 0x22fc0cf4a518bf2 0xd8a52ac29514a7 0x6642844a5787aa) (w 0xf5c1ee4a598a9a 0xf761a6843087af 0x118e231849b09a9 0x296e17489a1065d)) (q (w 0x109a52ec40f09cd 0xa8a52fc44b08a2 0x163a530c16d02de 0x10c2194a638b52) (w 0x6b41534a658862 0x29a6175890694cf 0x1d5a535c46f1311 0x17d426f4a6d8852))) (q (q (w 0x29c6062833094df 0x218a539c16309c5 0x57426a4a7585d6 0x29e625080b094ef) (w 0x178a53dc47d1311 0x93c0a94a7d8ad6 0x3945384a7f8bc6 0xcc2540c43314e3)) (q (w 0x11c45154a8381c6 0xd343b14a858eae 0x11645408a84950f 0x2a2e17182809513) (w 0x2a3e3938a8d84de 0x19ca4b2c0cb12ca 0xc24181820f03f6 0xca413f832f060e)))))))) (q (q (q (q (q (q (q (w 0x1dac36d82e302ba 0x10ca548c26f0726 0x594270496592ca 0x2a5622c8a809527) (w 0x13962f9841509c9 0x116c22c85f314e5 0x116e3bb8a890ebe 0x116c54a8a7b0ead)) (q (w 0xcbc054861288b7 0xbac26d813f14b6 0x1dac36d847702ba 0x1d9a054c387000e) (w 0x158429286138b32 0x1dec19c838d066a 0x2a56323869d1513 0x2a254bc07d022d))) (q (q (w 0x2a6618183070242 0x2a6e19b833511e1 0x36c04682e70275 0x16cc339861703f6) (w 0x110c14e858f1522 0x1dac36d8337066a 0xe4c19c800f000e 0xc2418381210277)) (q (w 0xc1c09d46178606 0x2a5209dc3030612 0x2a563b586db04ba 0x259230bca990c2d) (w 0x25963b68021091a 0x2744b28a970661 0x185c35c816102a6 0x2a643bb8a9b0602)))) (q (q (q (w 0x29040ae875714e2 0x2a2230bc337066a 0xa842c786730d12 0x185c5358443053a) (w 0xcd418383090606 0x185e1c98339066e 0x14024b2c0a302a5 0x36c09e4a898a5e)) (q (w 0x97c30a8619011e 0x1c3b586db13ce 0xa4a003c387001e 0x1c047c70d056a) (w 0x117c17182d70e4e 0xcb4169821113a2 0x29c421081210652 0xcdc19a889081b7))) (q (q (w 0x1dec06d8a84827b 0x116c0ae8617027a 0x57419440db8e7e 0x284230ac2e5070f) (w 0x36c3bb861982ba 0x36e39f845b0c2e 0xb54079861d0c81 0x343b586db0fce)) (q (w 0x2a043ab400d801e 0x23a007c45f08e2 0x1094515800714e2 0x4841998337001e) (w 0x25bc006872705a6 0x1e194832d0422 0xcdc006c2c31301 0x1e19480070672))))) (q (q (q (q (w 0x1c007c59b0ef5 0x11c44c440078eb6 0x1c184800e811f 0x1e3ad875f02ba) (w 0xcdc30bc26f0b1d 0x36c00349818672 0x5a003c73f0ebe 0x12e43f684e1080a)) (q (w 0xfe427040db81fe 0x36c1984a71896a 0x101447b40db8eda 0x1db453880db0042) (w 0xcd422140db82c6 0x20ec3ab4a71866e 0x20408b80cb01ca 0x58c53880eb0666))) (q (q (w 0x116c00380db0eb6 0x163c34186869503 0xc24181829d0956 0x29ec09c81350652) (w 0xcdc1c6883b1456 0x1d5c1c983390666 0xcdc19a8393887e 0x22415e4683899a)) (q (w 0x1fe453dc1170232 0x2a0419880c50d06 0x1d6c2d28a7101d6 0x116c003816301b6) (w 0x12ec2f140db8e7e 0x5c19846838ad2 0x2a5e1ff8a818042 0x212254cc76d077a)))) (q (q (q (w 0x29d43bb4a9d8bda 0x2a743bd845f0912 0x116c00380db1532 0x2a7e06b8a8a9533) (w 0x117c4c44aa184de 0x36e06d8a990eae 0x1c9a54cc34d0869 0x5fc5444aa39542)) (q (w 0x46a544c3390666 0x102454b4aa58112 0x2a0e0628a82952f 0x1d9a4b2c4bd12c9) (w 0x12fc2f14aa7925e 0x15a426485e29553 0x2ab620784e09557 0xcc2557c2cd0255))) (q (q (w 0xcc40728435069e 0xcdc06b842a9563 0xae44a64ab38666 0x11c41668ab30e4e) (w 0xc241934ab38256 0x1d5c5598330956b 0x116c06d87731562 0x2ace0b18a3c9563)) (q (w 0x2abc2e5848b002e 0x1db4558875f0be2 0xcc406d877308b6 0x2ac62f785ca955f) (w 0xa4a55bc16110c1 0x16443bd4ab98572 0xcdc19a88911577 0x1d5c55c8aa2957b)))))) (q (q (q (q (q (w 0x31455e875f0912 0x2a8e2ca875b1562 0x2ac60b080830229 0x58c55fcabd0ebd) (w 0x31e06380c50232 0x31449b813d0ebd 0x2b0447487569583 0xae4393826f05a6)) (q (w 0x1d6a063c0c71576 0x31e55180c70b2a 0x2aba551c3090651 0x36c3b9873f018e) (w 0x10cc1df8434818f 0x27664ec8432877f 0x982557c26b0169 0xb941944abb8c92))) (q (q (w 0x2b0e535875e9583 0x2a5a562c25f0659 0x2b1e4248a978eda 0x1c9a564c43f0eb5) (w 0x2b2e2d482b91302 0x2b1a566c5a91301 0x2b3e3bd8ac78bd6 0x2b3a568c2fb0ef5)) (q (w 0x2b1c0034acb9596 0x2b1e22d80db0ee6 0x2ae445f82cd05f9 0x1dec56687271506) (w 0x1ddc0038acb158e 0x116c06d8773018e 0xc242ed40078e7e 0x36e2438438818f)))) (q (q (q (w 0x116e24c82fb098d 0xa92541c5490a11 0x2b1e1378ab98612 0xe0a565c2b91239) (w 0x1e40b18381109e 0x17d4003876d081e 0xd342834acd8ebe 0x2b4e0d6887e959f)) (q (w 0x2b342ca8abd0eb5 0xa040658434957b 0x2b560658280959b 0xcbc19682eb0275) (w 0x11dc16f80a88277 0x4ec12b85e50eee 0x45c55b81570d72 0x29c4075813d0ef6))) (q (q (w 0x39c54740a98842 0x2a60548a8f8196 0x1d5c53585e50eed 0x4f43bd81210152) (w 0x2a600380790e7e 0x10cc22f8a4b09a9 0x116e22d87769497 0xb8c39380e71495)) (q (w 0x23c3ab83090652 0x1dec525c15d0eb6 0xdb4263844695af 0x1d6c56b85d10206) (w 0x2a639f80070152 0xd5c263c3fb0705 0x3c21d8a4a95af 0x29f2007c73f000e))))) (q (q (q (q (w 0x2a3c08b4a4b8602 0xb8c3934a8f81f6 0x1d8c0f38329032a 0x149429481a50542) (w 0x1c342b187670a3a 0x156409d825104be 0x50c0b085e30d72 0x48419c8a8f02ae)) (q (w 0x1dec03c8a710eae 0xcd421f84991122 0x11642194121866e 0x1d6c04781208277) (w 0x2af43b98007001e 0x134a007c0a90e7e 0x13144bd408f87e2 0x8a43fc82f88153))) (q (q (w 0x12242e585c7059a 0xbe61b7837e8243 0x3c3af85f30241 0xcd41c98a708243) (w 0x3c39f8121066e 0x40c25c88108243 0x1c090875b0727 0x2a62090c00f0ebe)) (q (w 0xbac42e45258196 0x1d5c0738727151f 0x1d6c19980cb1076 0x3ec08b4abd8726) (w 0x1ddc0b18079157a 0x1c007875f0242 0x29c43ad40078e7e 0x10141a5837a801f)))) (q (q (q (w 0x2af60ca82948243 0x1dda56cc2450aed 0x12642f985ed15a2 0x2a5a568c4e109d2) (w 0x103c5684a97803a 0x13a2568c73f02c6 0x32256dc40f02c6 0x7256ec0f901ba)) (q (w 0xe0a41ec7ed107a 0x745404adf8112 0x2b860ac832e9503 0x2a5e1ff876d152d) (w 0x2b8e22f84811455 0x1dea54bc3bd152d 0x17cc2f6877714ea 0x116c3ad4ae588be))) (q (q (w 0xcd4515843f0912 0x139c24c845f066e 0x1cfc5718a9715ca 0x2a0222dc16315a2) (w 0x2043b04a2b8eda 0xdb4090883c8ec3 0x1382090c0790206 0x3fc007483d897a)) (q (w 0xf8c2f1400f81d6 0x12e456443e187c2 0x2a0619b83350932 0x298e19c833714c5) (w 0x1d6254bc2e50b7d 0x116c55f4ac98112 0x15fa55fc5950eb6 0x32c42e4ad187f6))))))) (q (q (q (q (q (q (w 0xde2572c2e515c7 0x2b9e1b283fb069a 0x1dc2574c1770a15 0x2b9c5154aeb82ba) (w 0xcc2576c48d090a 0x2a243938a1915ba 0xe0403c80890e1a 0x1dcc003836507f6)) (q (w 0x28ac5768763157e 0x15da576c48d090a 0xe02577c5e50ad2 0x1d9c0448af186ce) (w 0x1dcc29785290e1a 0x2bbc3bd4af3957e 0x2bcc27e88910a7e 0xcd41fd88090ec6))) (q (q (w 0x1d7c19c8333066e 0xc041c34aef88b6 0x2bb4577875a95e7 0x28ae24684851456) (w 0x2bb608180f90661 0x24bc28e8183115d 0x298c2c785010b5a 0xcdc1c683350a52)) (q (w 0xce4199876b0db6 0x1cfc1378abf0ee6 0x18561808614871b 0x16a43bd838d0c25) (w 0x28ac3bb873f1302 0x116c30a875e8c27 0xbc429282808c2b 0x28ac3bb873f04de)))) (q (q (q (w 0x45a309c6130ec6 0x1e419846db81fe 0x2b7449286db0072 0x10fc26a875b02ae) (w 0x1d7c0038337066a 0xcc236dc0e708b6 0x2b743f88aed1022 0x204636d8499000e)) (q (w 0xcbc18382a11529 0x1ae416f82eb0652 0x2244538815702c2 0xcdc19a845b0ebe) (w 0x32419848af8e7e 0x53408b80570102 0x1d6c53880eb115e 0x126407380071022))) (q (q (w 0x184c39380578db6 0x184e515877708be 0x1d5a1f0c3e10af9 0xcdc22f8613084a) (w 0x11bc21246138666 0x204622d8ac28db7 0x11dc40880570ead 0x15e3bb845b0ebe)) (q (w 0x1d9c1a6838d0ec5 0x1d5c309859f0862 0x1ddc02b872714d6 0x22ba1c6c45b0ebe) (w 0x126430a814f08ee 0x1d6c538843f01d6 0x1ddc02b8727071a 0x1d7c0038337066a))))) (q (q (q (q (w 0x2a444c0400788b6 0x1d7c00385b50e7e 0x184c3fc400788b6 0x1c9c22d875f150a) (w 0x9bc4744007800e 0xe362d1800680af 0x1de222dc0e714d9 0x1d5c309c333066e)) (q (w 0x1cfe20783828c2b 0xb8c14281770a19 0x1d5c21a88118196 0x1c15787270c26) (w 0x22442ce877a915f 0x1d6c0038337066a 0x26063af88e9871a 0x1fd2515c2e30651))) (q (q (w 0xe343ad88af1536 0x204408c4a639302 0x2046457898102c6 0xccc19b80cb08b5) (w 0x1c3412f86b888b7 0x6540ab8167065e 0xa4c14a811905a6 0x22bc408872708b6)) (q (w 0x20419846b99302 0x298c35c805901ee 0x37c54c46b9800e 0x22be03c811c9023) (w 0x165c3b949818202 0x15242f285c694c7 0x29b611c856094d7 0x2a160d281c3154d)))) (q (q (q (w 0x2a463b385a1000d 0x1dec07581a5062d 0xcd44488443125e 0x2a442948007066e) (w 0x1dcc2cb8006862f 0x1ae43b183171523 0x2a6e544870c952b 0xacc15887270ee6)) (q (w 0x1d8c0038a95055e 0xe343ad4a958d72 0x22454d438d952a 0x2a6e04487f4952b) (w 0x1d7c00382b31239 0x103c56f4aa7871a 0x1d8c297870d157f 0x1dcc1c6875f0d72))) (q (q (w 0x2a543b94ac3954e 0x1cfc35c8763154e 0x1b721c6c38d0ebe 0x2a5638682e50a5e) (w 0xa52553c0e70529 0xccc22d850102ee 0xabc35c87630672 0x2b0c003838d0e4e)) (q (w 0x116e0b18118871b 0x39c55380450eca 0x1ae6003838d0dbe 0xe601c80430235) (w 0xac43938a950ee5 0x1c19982af0566 0x1c5448a62952b 0x1c19a8a8494c7)))))) (q (q (q (q (q (w 0xc041288326950b 0x5dc54282ab03ca 0x1c19c83330a02 0x14a42d08766950b) (w 0x1c342cb8773150a 0x1d9e54a800714c6 0x1d6c18b86b90ebd 0x1c9c2cb85a30ee6)) (q (w 0xbac54a80070ece 0x1c3218bc38d150e 0x1d8c08e8a890562 0x58c270834d06ee) (w 0x2a04244838d000e 0x1ae218bc3170eee 0x1c9a1bbc007055e 0x1d6a18bc377062e))) (q (q (w 0x16743bd88910b46 0xcdc19a83170ebe 0x1d9218bca91000e 0x1c36f8317069e) (w 0x37414a4317871a 0x22408e4377832a 0xccc19b89568d73 0x1d9422d83170eae)) (q (w 0x1d7c1c680070dbe 0xd441c6476791d2 0x2b2408d47678ece 0xcc403c87f492af) (w 0x3c01c895701ba 0xe343b388e90ebe 0x1c9c18b8614801f 0x184c393400f801e)))) (q (q (q (w 0x1d5c003800f055e 0xb1c193400f862e 0xe36112819c862f 0xca2309c0d71075) (w 0xab41494615858e 0x23a61568abc8ecf 0xde450c83c106ad 0xe641ff8a2086af)) (q (w 0x8434f43c18bda 0x28663c4801d002e 0x288606e80e30d3d 0xa9c18180b91105) (w 0xa42531c2a31466 0x98c0f54a81832a 0x112c1cb41bf837e 0x1140ce4a858772))) (q (q (w 0x7b412081e8950f 0x148411c81b49523 0xff44984a958a3a 0x34406c860a9263) (w 0x2b2623788b89587 0x72070c0e10191 0x82a56ec3f9080a 0x172c2e382290596)) (q (w 0x1c3e38782808453 0x452576c2ef0b79 0xc42ff4aef810a 0xa04142826f04e6) (w 0x121c40645ff8846 0x3bc4b8818a95eb 0x191432086070c56 0x9fc10b85be92e3))))) (q (q (q (q (w 0x1542214af785de 0xd8a57cc0ef054e 0x12844284afb879a 0x58408a48518612) (w 0x2bfe335868695fb 0x218a580c64d1031 0x3a449f4b0388be 0x196632c89b081d3)) (q (w 0xab449fc0e3127d 0x40407b86849363 0x7a41888832960b 0x70403b82ab03d6) (w 0x1bdc06e80e30d0a 0xab44ab4833855a 0x2c12419c83311d2 0x20ce1568833127e))) (q (q (w 0x1a1249fc08903d9 0xaaa582c0dd01c6 0x15ea583c1bb062a 0x14fc27f4b09881e) (w 0x14b42d086f29617 0x165c37e88330d9e 0x10540b380b2961b 0x97c50a86ae961f)) (q (w 0x1684379852106b2 0x754036895302e2 0x1b3c586816b02da 0x5b443448339066) (w 0x20cc36b8a1582de 0x2c462f885a6961b 0xa9a589c0eb0fe9 0x267a58ac16f02da)))) (q (q (q (w 0x1b3c58a8b1300da 0x46258bc8330dae 0x2c4c03b8163160a 0x2c5436b4b1381d6) (w 0x2c5658b8b131066 0x1b844428b050525 0x14a43798089037e 0x2c4437e86f702d2)) (q (w 0x6545414b17962a 0x2c5c58dc6ef1633 0x159c4428292962f 0x1b842a48577160a) (w 0x14bc37986ef081e 0x2c5458b86cf0a5a 0x2c4437e86f702d2 0x8434241698be6))) (q (q (w 0xf1c22b8017003a 0x2d427384e907da 0x1abc0b38415161e 0x254c036825104be) (w 0xfb62f986f7133e 0x152428482871241 0x17cc1f6852f0dde 0xae415a86fd0d9e)) (q (w 0xae42d3416982d2 0x1a74308807087db 0x7544a9856104be 0x14b428f852106b6) (w 0x5ac005800502da 0x1aba002c1f302e2 0xfc420984d902be 0x14fc2a489788017))))))))) (q (q (q (q (q (q (q (q (w 0x156421e800b0aee 0x5c40b6851f0a42 0x2c2948b1a8017 0x166c37380050d9e) (w 0xa9c38281690dd6 0x20cc36b83ed0dfa 0x1bca005c16f02da 0x2c34382800b0b32)) (q (w 0x5a616985cc8017 0x1c120b8c64f083d 0x2e00585e5161a 0x1c120f9c4990bc5) (w 0x20cc36b859105fe 0x2b2c37585950dce 0x1fa2342c00b0e02 0x39c37186af88de))) (q (q (w 0xad455846e38196 0x166400286f28ddf 0x1a1437e8a150e0a 0x255a37bc8330dae) (w 0xa9c0758295032a 0x1b3c15a816d02de 0x1b8c41986d70dee 0xa9a005c00b0e02)) (q (w 0x5bc0b682b51626 0x2c37588330dae 0x17b44e086f282db 0x1c141808005097e) (w 0x5b43678a1514c2 0x20cc36b86850dfa 0x1c12002c00b0dd6 0x20cc36b8a150b36)))) (q (q (q (w 0x2b42002c0050dce 0xd64478400b8ad2 0x1a16171827e82db 0x14369816b02de) (w 0x5ae22f88a4800b 0x4520b7c2d30b9d 0x19841b145cf8112 0x1b4e06588f88d9f)) (q (w 0x224236bc089022d 0x1b8e4e283cd0b0a 0x15ba373c3f109b1 0xf8e2bc858107c6) (w 0x1bae2a784090b01 0x1bce0b3841509cd 0x19b2276c33909d9 0xce4338466d8672))) (q (q (w 0x19c60738a208673 0x24b237bc529125d 0x14a44e146fd8a52 0x1c162998a848e03) (w 0x2a9a1bbc2b506ed 0x14a44d548338572 0x23e600f893291e3 0xf023eec4790fb9)) (q (w 0x35404543c18746 0x24be29589508117 0x1832499c4791345 0x11e44f1460d875e) (w 0xdfc02183ba92a3 0x14b429787ae92a7 0x1b0c29486c492f3 0x268e0bf881e933f))))) (q (q (q (q (w 0x2706230846d072d 0x14a444dc4eb1135 0x2e44d38882938b 0xa0c13f8231057e) (w 0x9bc44c82a703a6 0x9fa441c005035a 0x9bc44181d30422 0x9c1414211835a)) (q (w 0xa64003826f0422 0x220e0c382828423 0x171a4f1c00514a1 0x225c28f4a1592ea) (w 0x272a44bc2330462 0x16743ea49cb8f66 0x7a2528c7531443 0x1a8a530c0770382))) (q (q (w 0x1c8a542c10301f2 0x19fc2554acb8a5e 0x1dec3e68ad18c9a 0x5560958154960b) (w 0x2c360768277054d 0x22c623c88b10849 0x6322e7c2b50b9d 0x189c0c64b13841e)) (q (w 0x3e406e8118962b 0x39c5298aa6962f 0x3ec07a86aa94a7 0x13f410b85469637) (w 0x3ca58ec5890a02 0x2c7e15282a300a2 0x2c8602c805d088d 0x2c8e2d784a50bb1)))) (q (q (q (w 0xd8a3f1c7e30bb5 0x25d42704b258cd2 0x12942538826964f 0xebc26a4b29800a) (w 0x1442b43af89b2 0x1ca6002872890af 0x20b20d4c0050351 0x142fc482d800a)) (q (w 0x4600280108bf3 0x22022fec0050bf9 0x143054881800a 0x180600286008c17) (w 0x1912303c0050c0d 0x143234645800a 0x190600286408c8f 0x18f2302c0050c09))) (q (q (w 0x140fd463d800a 0x26b600289ac83f7 0x209a4fac00513e9 0x144f34827800a) (w 0x26f600289bc93cf 0x26d24cac0051329 0x1453149b5800a 0x17fe00285fe94c7)) (q (w 0x2b0a387c0050e1d 0x144b84ac3800a 0x1dc0e081ea800b 0x2cae2f7878c92e3) (w 0x2cb63038639036d 0x2cbe3a485290e95 0x1912598c2b10ea5 0x180434a4b338c0e)))))) (q (q (q (q (q (w 0x19dc12e88268d2b 0x2cde26c83af166b 0x15ea0f1c08303c5 0x183a59cc2270436) (w 0x181c316460f8bf2 0x18d40da4b3b8316 0x129c2ef4b3d8c82 0x26b42278afe967f)) (q (w 0x7435549ad8b1e 0x2bfe3d38021002e 0x2d062a784070aed 0x279a5a1c60b072d) (w 0x2d16194832f0606 0x16025a3c15d1411 0x5fc1414b498a92 0x16ac2a088269697))) (q (q (w 0x2d362de85bf0b5a 0x9fc140802d1675 0x20662fe88189677 0xa42329c1fb0ca5) (w 0x126c3374b4f855a 0x8cc2af4b51893e 0x11f406b88d496a7 0x38c157892a96ab)) (q (w 0x2d5e29d8ace9257 0x2d66337866306c5 0x47a5adc0cb1201 0x2262061c11d0186) (w 0x3bc5a14b5d835a 0x2d8606f865496bf 0x293a5b1c1ad03ad 0x39408f4a4f86b2)))) (q (q (q (w 0x2c963058b2496cb 0x2a1e2848a870a0d 0x11025b3c53b0406 0x117c26d4b6981da) (w 0x374071865496d7 0x2dbe1b788ef16db 0x64033806302a9 0x194030815496e3)) (q (w 0x1944864b738032 0xc24175832680cb 0x9442d0874f121b 0x17b43e785f30f96) (w 0x14f429d84150aee 0x2dd6102820304da 0xc6c0e384cb16e5 0x149c2cc85a10b3e))) (q (q (w 0xe9c1d182090a7a 0x2dc25b9c20516ea 0x814104831b074e 0x9440ab889496ef) (w 0x10c062833c912b 0x2de625084448087 0x3ac0a78043156d 0x2254042838316f2)) (q (w 0x10ec2658b770826 0x1e9c1d383a30df6 0xd64101826d16ea 0xc6c3a787cf16e6) (w 0x1e6237dc2050412 0x16642d086fb0b3e 0x22561578a528df7 0x8143d9880f0a11))))) (q (q (q (q (w 0xcb2407c53b0412 0x3140954a5382ba 0x55c075828f029e 0x2ad419682a905a6) (w 0x16643e7831b0612 0x8140d281dd03b6 0x1bec12883a70412 0xad45b740c58532)) (q (w 0x1f3c184832d02ae 0x14f406285270b32 0xc9a062c6fb04a2 0x1f3a095c25105c6) (w 0x2dbe18486fb8b32 0x2dbc062812b0e6d 0x3142d0874e818b 0x1f3c184880a818b))) (q (q (w 0x14f4293412b8b32 0x166443e87ce9017 0x16843a7880b034a 0x2d82405c0c50932) (w 0x4ac3a7487d81ca 0xd641b585a10f32 0x31606284991016 0x224095c0fd0fe9)) (q (w 0x2d8613586c69017 0x5643634b7382be 0x944184832d04d6 0x2dde0ac832c96eb) (w 0xaaa5b0cb6104a2 0xc045bcc2b101fa 0x2dd65ba874f16c2 0x1f2c4bbc41712ed)))) (q (q (q (w 0x32c07382eb0f12 0xb4c29d82b50526 0x2df62ba837c96f7 0x7a40bb8501067e) (w 0xd6424c80890bc6 0x14a429e84430882 0x2dfe06287bd09d6 0x39c0bb891f086d)) (q (w 0x22dc3c4845f154e 0xad42758b7f082e 0x203c294830116f6 0x2dd43e7859b0f32) (w 0x195245bc0c50f7a 0x78408a80fb01ea 0xad455380e701d2 0x12642f285e283c3))) (q (q (w 0x14f445b87cb0fb6 0x55c18081e10f12 0x1e641288b7b065e 0x7865ba87cf0b36) (w 0xad40f080eb0d71 0x9445bd832f02ae 0x2dd43e7859b0f32 0x7845bd832683c3)) (q (w 0x1f3c2cd879904a2 0x133c5a641e196ea 0xd6c22986730956 0x107422184410b1e) (w 0x1db415381b30c02 0x19fc0fd864109d6 0x298a0fdc5310c7a 0x61c0fd80ef0542))))))) (q (q (q (q (q (q (w 0x9fc14083030306 0x1db42988327065e 0x1ef41378a3304a2 0x1a120fdc2e3018a) (w 0x7ec3d9850902ee 0x1d3c0f0873704de 0x1f3c2cd859d0f32 0xcba0f0c53b16ea)) (q (w 0x10f415441fb82ba 0x13fa339c6f708a7 0x1f3a342c2150432 0x1eca45bc3090b36) (w 0x1f1a48fc52916ae 0x191a0f0c1e10b22 0x1e9a5bdc2d505c2 0x9441964b7f8bea))) (q (q (w 0x2e0e2f785a69703 0xb9455a4b858576 0x2e2617e8290970f 0x7860f08b750f9d) (w 0x2dd629581ad113d 0x1e625c5c0850701 0x17d42ca87a710fe 0x1cdc43fc2b90b4e)) (q (w 0x6b412887b316ea 0x2dd638e80c50f7a 0x6b45ba887f16cd 0x21fe38e80c50f7a) (w 0x78443f85970e9d 0x2dd6209857690ff 0x1cdc172817d04fd 0xaac15789a71032)))) (q (q (q (w 0x1d3c2c68589083a 0x111417d843f0602 0x1ef4296876d0fb2 0x117c53a4b8d818a) (w 0x12645c7c4e114eb 0x1c740b08415171a 0x2e36102820304da 0x26660d6899910d1)) (q (w 0xd845c8c60b0cd1 0x9dc21e83d51727 0xaa42ed804b0052 0x2d8c434899903a6) (w 0x16a40d6830905f6 0x168c3a74b958a5a 0x17cc3e58b95172f 0x14ec13684150aee))) (q (q (w 0x1e9c10282030a7a 0x78438e887f0f8e 0x1db412880c50f7a 0x2e6e042837c9733) (w 0x3141d183731715 0x2e7e44a8736973b 0x26403583591719 0x1e645ce810900ea)) (q (w 0x1f2c5ca874f1732 0x1e9c20a85770be6 0x9443b6853b0a7a 0x1c74102820304da) (w 0x1f1c06287bd03c2 0x10740d44b8d90fe 0x1db429888910dee 0x424428874e972b))))) (q (q (q (q (w 0x1d404c806b01d6 0x24b42ae864080eb 0x195405b81a90c02 0x2e541ac807506be) (w 0x13ac280817b0302 0x14c45ab834f0f66 0x814101826d0eda 0x1c7429684a11376)) (q (w 0x1f1c0f080c50f7a 0x1d619f8b8d10fe 0x2e3403a8a790f11 0x4262098b9a80eb) (w 0x784102820304da 0x55203ac79900ea 0x6404c87df0602 0xd641b980671122))) (q (q (w 0x1e6426584a100ea 0x9b41d383a30412 0x7842e882050406 0x1d65c684cd018a) (w 0x1c742968999172d 0x21fc3e380c50f7a 0x2e2a03ac07503c2 0x9b4209807506b2)) (q (w 0x1d60f082050406 0x9dc0aac5fd1035 0x132e0be81d88747 0x14f420a85ed0aed) (w 0x22dc529481b8a76 0x183c038487f84a2 0xd7c077890a8c1f 0x1e64586860f1217)))) (q (q (q (w 0x1ef4053876d10fe 0x1d3a053c029018a 0x75c053887f8b3a 0x1c74296825103a6) (w 0x206c3d380c50f7a 0x78413680750f9e 0x21fa053c2050406 0x3143de80a7035a)) (q (w 0x78403a87cf0e3a 0x1f1c2f48b74814f 0x9b403a87cf014e 0x81429e820303c2) (w 0x18ac32040758a76 0x16ac23385b8814f 0x206e07f844683c3 0x230a43fc3091701))) (q (q (w 0x6b44cc89d393a6 0x34440c4b7581fe 0x266422988c29703 0xdca229c1ad0612) (w 0x77c0e54b8d80d2 0x76c28441df80b6 0x2e7a5cac0750a76 0xcfc1a687b3138a)) (q (w 0x104c0e481df06f6 0x1a4009820304da 0x1c7403a82050396 0x24d25cbc0c50f7a) (w 0x77c0d286f706b2 0x3143de8075040a 0x2e5c5ca87b31733 0x2e76323869c9737)))))) (q (q (q (q (q (w 0xafc342823d0ac2 0x1b1c0af832f065a 0xf5427582510a62 0x2e6c3d386f7125a) (w 0x2e5c5ca87b3123e 0x1d40d280c50f7a 0xcaa5cdcb9704d6 0x175c42b898d05b2)) (q (w 0x136410b844b0772 0xfc428084fd09b6 0x57c1bf8381067e 0x8140ef82510eda) (w 0x1bdc1ac855b09d6 0x247c496826b0d8e 0x2e543d98075034a 0x2e5c06287bd1736))) (q (q (w 0x2e6c49a87a69737 0x2e543d986f706b2 0x1d40ef81a5172e 0x2e5e06287bd040a) (w 0x203c21480d70e6d 0x1a429081cb0b12 0x1cfc1c0833f06b2 0x77c0d2840f1732)) (q (w 0x3143de820500ea 0x1eca5cccb970f12 0x14b4294871d172a 0x1e9c06287bd1732) (w 0x1c7443d85089733 0x694128853b101e 0x2d9a407c4ef00ea 0x1c72407c80f172a)))) (q (q (q (w 0x1ef4407852d172a 0x2dcc197480f818a 0x1c745cc825105c6 0x1d40d28251113e) (w 0x1ef440787b30a52 0x77c4a9487b818a 0x1bdc1ac8b97040a 0x3143de880f0f66)) (q (w 0x21ec39b828f034a 0x76e03a81dd03b6 0x9440ed82d303f5 0x175c26a41db9732) (w 0x191c34e89c10ac2 0xcbc196823d057e 0x1c740e9817b02ba 0x9443b6853103b6))) (q (q (w 0x24b41ea8b970f12 0x1ecc5cc85290dee 0x69406287bd101e 0x165c0e641db80ea) (w 0x76c3e380c5040a 0x16443e741dd80ea 0x7043a78b610612 0x76c3e3807503ba)) (q (w 0x72c039826c83bb 0x7740e482030566 0x1f1c0628075040a 0x16a42dd407583b6) (w 0x14f403a8578818b 0x72e2f781c98a76 0x1d3a0edc5e90391 0x72c3e5859705f6))))) (q (q (q (q (w 0x1f3c2ca87990942 0x7260e48b7f03b6 0x9fa0e5c8ab0af5 0x5dc14241db82fe) (w 0x77e3fc878883bb 0x2dc23d9c4930861 0x62427e431b8636 0x9d415141898a02)) (q (w 0x21ee302868c901f 0x7620d4c1a90a41 0x140244fc17b04b2 0x1bda5b0c1810686) (w 0x19220d7c1af06be 0x8e432346498bfa 0x19040d5860096cf 0x2dce18085e296e3))) (q (q (w 0x2dfe250859d0f9d 0x2e560db863d0c65 0x2e5e18583050c89 0x1e225ccc4171161) (w 0x1ef25adc0e716b6 0x4d41944b9b8b3e 0x2e861ea8396973f 0x2c225d1c63b0369)) (q (w 0x1e9c03a853b0a7a 0x2cec107827e8f4f 0x13640af86c69613 0x15ec3d383f10826) (w 0x2e9603a853b0a7a 0x1f3e3e787a70942 0x147a5d3c25f0ee1 0x2dfc5d24ba98b06)))) (q (q (q (w 0x57426d4b7f8f4e 0x171c1f8845f1757 0x14ec29e85e50afa 0x2eb63d387cf00ea) (w 0x2cca5d7cb470f4d 0x74c2df8029042e 0x14c419084cf16c6 0xc1c18187a70eda)) (q (w 0x2ec65b787bd035a 0x11cc26d83b10b7d 0x2c345d88b450cd6 0x2dbc3de81ad1216) (w 0x14c45d7849f0936 0x1e9c5bf874f0eda 0x2ebe1c387a696df 0x1c745d687cb16de))) (q (q (w 0x2dbe5d687cb05d6 0x14ec29e85e50af1 0x64c0f64bad80ea 0x1e9a32ac0fb0caa) (w 0x3d432a4bb182ba 0xad403a80830dde 0x1bbe2398a048cab 0x8c412e8303104d)) (q (w 0x1db4298832f0652 0x27c2502cb7f0e9e 0xb64174864704ae 0x126c3778397140a) (w 0x19543638ba5093e 0x2eb43e58b5b1762 0x1e9c3b6853116de 0x1cdc5bf874f0f9e)))))))) (q (q (q (q (q (q (q (w 0x7ce18081f28cab 0x1722377c0ef0c01 0xb4c17287cb0bca 0x28160d9890a93e3) (w 0x11cc3158b4d0315 0x1db429888270c82 0x133c19744738f4e 0x1f2c239820f15ee)) (q (w 0xc0c18385e30bca 0x1264137853d0602 0x192413044738f4e 0x83c0af80ef01da) (w 0xca444c82a5045e 0x9fc0168473064e 0x9bc3e7876d0502 0x73c32a8b7f0e9e))) (q (q (w 0x2e9424d849f16de 0x1f3c29d89f10f4e 0x8f428f42618caa 0x168c3cc4473846a) (w 0x39408d453184c2 0x1e6445b8bae8c93 0x1956298874f04c2 0xc9c44c81d104fd)) (q (w 0x4430f476d84de 0x2ec446347cb963e 0x1f3e3d380e70f12 0x1e9a4f8c1ad1735) (w 0x21843634b4d918e 0x1b1e3d3815702be 0x13545a6845f03bd 0x1cdc3e787a70d8e)))) (q (q (q (w 0x77e130879901fe 0x77e0ef82e30ca9 0x5fc275821103a9 0x162c29087bc8423) (w 0x111c151835906d6 0x1264130879913e2 0x14c43a788b703be 0x14c638e82610f32)) (q (w 0x229a32ac15f1589 0x532363ca9f0b1a 0xdb41bd471d80c6 0x2db42168077067e) (w 0x2a9413087990196 0x14c415a84db07e2 0x1d3e3d3847102ba 0x1e9c3a786c70e6d))) (q (q (w 0xad40d181e68e6f 0x2245528b57069e 0x80c43e81cd086a 0x167c18d8075040a) (w 0x1e242d184470b36 0x82410285310e6e 0x12641308799074e 0x9843cc80ff03be)) (q (w 0x57423881ca83bf 0x1e9c03a853b0a7a 0x2e9425086fa80eb 0x1d43c4891f0f7a) (w 0x7243e387a703be 0x247c3de859f0f32 0x1f1c0ef80750f12 0x1540eb40758392))))) (q (q (q (q (w 0x2e5a0e4c363009e 0x7620e5c32f05ce 0xc9a0c0c0270302 0x2bea099c32d0266) (w 0xd7c22141df9722 0xd1c22589f68407 0x2cfa102c65d072e 0xd1c446865b172e)) (q (w 0x26fc21242098666 0x190c2c742618682 0x1ee218dc53903f2 0x147a1d3c7490b3a) (w 0xf5450f45318ac2 0xdca29dc4a7087e 0xdf405983e90132 0x14f657d843e87d3))) (q (q (w 0x275a321c5ed0e45 0x1bee5cb84a716a6 0x119c4f647378c82 0x1e2630684da8e9f) (w 0x10923ccc5430b75 0x14d45a147a78682 0x1ef60d6892f161a 0x6e2162c2c504f1)) (q (w 0x1f1e0ea81d9045e 0x9e23e7c05503a9 0x16ea43ec18d03e2 0x7bc0dc48b78b5a) (w 0x1f1c589818d03ae 0x8541878324923f 0x2c4c0c681f103de 0x7c619989e283df)))) (q (q (q (w 0xc3e2d8851b0bb5 0x114c15481ab1649 0x110c1e98a710612 0x2c4c0ea49bf882e) (w 0x2c9431681ad16c6 0x2c4c0eb49f18c0e 0xecc4f14a7183aa 0x2bee01589e2958b)) (q (w 0x1cf2589c3ad09b5 0x16743e14b4d8b3a 0x234a5adc5a116af 0xcb25b6c5330a72) (w 0x2dbe4f381cb8396 0x2d343924b7f9376 0x2e6e17182849723 0xd6c4134ba582fe))) (q (q (w 0x2ebe3038278975b 0xe5a272c4e50d69 0x129425385a91732 0xb840c182849763) (w 0x177c2278ba09767 0x2e863038b970bba 0x27f61b1866713f9 0x206405f858f09d6)) (q (w 0x177459188130616 0xe3c21f8053001e 0xd0c3ed8417089e 0xc9c44f8b96976b) (w 0x2dfc0ac813700e2 0xe5c335861113ce 0x1e625dbc9bb001e 0x2604354479985d2)))))) (q (q (q (q (q (w 0xabc2d081631236 0x2eee0bd81d29773 0x1d4c5dec5f31039 0x1e8a5dccbb902c6) (w 0x2ee43a38bbf8b42 0x2cfc1848819016e 0x3c5db83d506b6 0x14c1d9845f01d6)) (q (w 0xd0c3ed8417087e 0x2fc4ce8362976f 0xe5c337860b0cc6 0x14c50f85a907aa) (w 0x2ee60b18bbc933b 0x26745db872f0e76 0xecc22f800f176a 0xd0c3ed843f084e))) (q (q (w 0x24b24cec4170852 0x263c2b088f103a2 0x2ede2ce87ac976b 0x2ed41934bc18e8e) (w 0x26b40fa82d7058e 0x2fc1b184eb0b1e 0x193430586630d26 0xecc00783970cde)) (q (w 0x10a41a18053084e 0x16843e14bc3882e 0xde25e3c755178b 0x179c56d4bc9881e) (w 0x2f2e25f8aac95b7 0x2f3e3ea8bcd82c6 0x2674213845f1772 0x16643d14bd1882e)))) (q (q (q (w 0x2f445eac7ad17a7 0x10fc3ed8bc306b6 0x105c213899d08d2 0x1e4350499d9202) (w 0xc6c3de8b249787 0x14dc2c780bf0022 0x267429c8391072a 0x10a41d9800f0686)) (q (w 0x105c21f8053084e 0x14642c7431b8fb6 0xe3c2278b2306c6 0x247c0ac8070933b) (w 0x2674446835b16fe 0x18c432f862f0c22 0x2fc32b865d0cb6 0xecc00789e3068e))) (q (q (w 0x278a5bfc43f00a6 0xecc0078b7f01da 0x1f6c20b843f00a6 0x2f462f38a4296ff) (w 0x18fc0dc899d1759 0x6e631e86330c82 0xc242298a570bbd 0x9644f386670372)) (q (w 0x7640ea822f1376 0x2dfc001802b0062 0x10fc02983b3001e 0x22320dcc7db082e) (w 0x26761d9835b08d2 0x16cc0f781f512bd 0x1c42c7825f02b2 0xd8c48f84ed071e))))) (q (q (q (q (w 0x196c05f8417133a 0x3c02989e301da 0x195c32f86310ca2 0xd1c32e86110c5e) (w 0x3c58041ef8766 0x18c630480f08b67 0x16cc1ad87c70c72 0x2f522d9c05308d2)) (q (w 0x7542d981ad1792 0x7bc001802b0062 0xd641d9833f0fb6 0x6e60dc8417087e) (w 0x278a0f7c2d9116d 0x16ce57d81ad1112 0x109c21489010371 0x1f220dcc31b082e))) (q (q (w 0x1f342f68a431202 0x105c213845f136e 0xc6c0dc87a50f62 0xc6e3058ba08373) (w 0x2ed2328cbbb0c81 0x94c3358b590d36 0x1a1c16183168cbb 0x160c0e884fe862f)) (q (w 0xc8c13a82c90546 0x163a164c9e70642 0x13d432283270586 0x7640d382a1053e) (w 0x227c2a382c903ae 0x188c00180f08593 0xecc00789c1111a 0x11c40dc488988c2)))) (q (q (q (w 0x2d0a0dcc417084e 0x227e06a846908f6 0x76245bc0271391 0x227a48fc027005a) (w 0x3c18485df07aa 0x105c21f80530172 0x1d4a4afc9b70fb6 0x18c44f3499d855e)) (q (w 0x14c05c891f0c63 0x26ec4af89c99032 0x6e405c800f136e 0x1f6c20b843f00a6) (w 0x3c06a881894af 0x10fc0298b018172 0x163a5bfc7db082e 0x2d125d0c5390a6e))) (q (q (w 0x181c09c81350f9a 0x117c5e54bad81aa 0xd6c3364bb582c6 0x163c44f864102f6) (w 0xa843438ba103a6 0xc941818307053a 0x11a409c8135082e 0x181c300860b08fa)) (q (w 0x11a602980b901aa 0x2eb45da87a51689 0x3543038139026a 0x105c21f80530172) (w 0x295c5bf800f0fb6 0x295e13d866d8372 0x3c21f80531031 0xc244f38132975b))))))) (q (q (q (q (q (q (w 0x181c5d689b71376 0x295c212802f0172 0x105c21f8053001e 0x295e13d81b90fb6) (w 0xa1212ac2550c81 0x23025dac17905c2 0xa0c14281d9063a 0x2e025ddc02b0062)) (q (w 0x2f2e0078b8181b2 0x2ed41d98bbb0635 0xb8455a431b8852 0x1804303864113ce) (w 0x14c00789c89777 0x2c924e4c9bb0172 0x177c21283d5005e 0x2724184845312be))) (q (q (w 0x3c0dc87350172 0x105c21f805314ae 0x16bc1cb495f8fb6 0x16be2ef85dd07aa) (w 0x278a4e4c65b068d 0x14c076881f02fe 0x10a41d987db087e 0x2eea52bc417084e)) (q (w 0x3c4dd88a3034e 0x1f6c20b843f00a6 0x257c06880d9136e 0x207c0be8a569777) (w 0x2f5e007881894af 0x105c5d64bd980a6 0xa0c1398bad8fb6 0x105c214817f0686)))) (q (q (q (w 0x2f761398a9e97b7 0xc6a5d6c17d175a 0x2eb418dc28304e6 0x10fc029800f136e) (w 0x2eb620b84270fb6 0x3c5efc0531701 0x105c21f8bad17c3 0x2eec52b4bad8fb6)) (q (w 0x257e007895f175a 0x56c1e683ad07ed 0x231c33d842509a6 0x14c007860b08e2) (w 0x1f6c05c8417087e 0x19ac34d8b528cf7 0x6b423685df07aa 0x75421284190542))) (q (q (w 0x9c017802d123e 0x3c0dc8b7f0cf6 0x26dc20b843f0fb6 0x1f5c446402792be) (w 0x16c415f85dc8cf7 0x11844db8b588b63 0xf541044bad88da 0x5f40bc867b175a)) (q (w 0x1f6c21f8053001e 0x2f6c23684610852 0xc6c4db8417084e 0x14c4db800f084e) (w 0x2e043ed8417087e 0x105c21f8053001e 0xf5459242098fb6 0x3641848b5d0bbe))))) (q (q (q (q (w 0x9c10480ed14ae 0x105c21f8053001e 0x2062013c95f0fb6 0x826029800f02fa) (w 0x2f64015863103b1 0x14c104828304e2 0x1f6c20b843f0852 0xc6e33584ec8413)) (q (w 0x1f22104cbdd0411 0x290c318c97d05ca 0x1f3435887b10bda 0x117c10485330f4a) (w 0x9c20b81b9084e 0x95612d82548413 0x75212dc5490a15 0x190412a822f0c1e))) (q (q (w 0x1ad212ac00f0c02 0x2e45eb467b961e 0x8265bf820892bf 0x295e0e981a70c81) (w 0x2b162138ac50851 0x19d25bfc1ad14c5 0x207a161c44f0586 0x2b12227c0d902fa)) (q (w 0x268e22784171346 0xb8416a89e714ad 0x268a52bc26f04fe 0x3bc076800f01ae) (w 0x2e062cc87ae9347 0x11a42124bad8f72 0x183c0ac813e9777 0xe141c489f10246)))) (q (q (q (w 0x105c234842513c6 0x3bc07686010c4a 0x4bc1924123801e 0x5642c3829d08aa) (w 0x2adc365412f96fe 0x1584497413f81d6 0xc96305869d164a 0xb1e15182c70b1d)) (q (w 0x115659289a90649 0x19041db82150245 0xc0c4f181d31742 0x1094150829d060e) (w 0x180420b84690266 0x10fc00780ef01da 0x278a091c7db082e 0x19b44f88425070a))) (q (q (w 0x3b4007825f0c1e 0x268c0dc812301de 0x8243ed8417087e 0x5ec0974123804e) (w 0x1ef40e985350c1e 0x2c940d6892f16c6 0x108c00780ed01de 0x105c21f89a30372)) (q (w 0x48c1a082090fb6 0xa760bd8640825f 0xa8418383030ca1 0x4bc1c883b78266) (w 0x268c0dc81230c02 0x8243ed80ed01de 0x268c0dc8bbb001e 0x1f6c20b843f004e)))))) (q (q (q (q (q (w 0xb22097c00f0412 0xc0c16b8329025a 0x181c12f89e70c1e 0xe44007860b0d22) (w 0x6e4091834108aa 0x105c21f80271346 0x8243ed80ed01de 0x2d12013c12f001e)) (q (w 0x10944ea8139026a 0x6e40918607004e 0x3b407784171346 0x9e00782090fb6) (w 0x11f44bf8601076d 0x1f6c076800f01de 0x11f44bf82df13ce 0x3c3038123004e))) (q (q (w 0x268c0dc80ef01da 0x6e406a82090fb6 0x9e10487db1346 0x48e4f18afb0995) (w 0x1cea096c4c30751 0x4be39e873114d6 0x9c53b8471004d 0x117c53583a6804f)) (q (w 0x6e45e687aa8373 0x9c44f341b988be 0x105c0dc84268413 0x29ac2ce87488373) (w 0x48c10482828593 0x2234001800102fa 0xb243e481238cd6 0x297c00781b9093e)))) (q (q (q (w 0x10a421383b308be 0x152451f41b9882e 0x1eb424f81228593 0x1f343ea87b90592) (w 0x297c22f83b30372 0x3c20b84270852 0x1d1a091c02701ae 0x58c52e41b98b3a)) (q (w 0x11a602787ce88ab 0x110c028804b03a9 0x35c5d2446988d2 0xc9a091c1230997) (w 0x2e5c1718a9f0412 0xb243e442098cd6 0xecc10487a50f62 0x109c2148bb508be))) (q (q (w 0x58c2f98a5c8413 0x129c06b82088c1f 0x48c01384a1094a 0x1e9a104c417001e) (w 0x34430583970a0a 0x2e944cb846901b2 0x1294253820902fe 0x9c00784170246)) (q (w 0x82601e838c8247 0x2b14060c0ed0181 0xa0457c844f0262 0x35c20b842704de) (w 0x295a1c6c123001e 0x207c06886070c02 0x2e8457c838d02fe 0x105c091826f089e))))) (q (q (q (q (w 0xed42a24123801e 0x2414091438d8b7e 0x6b42914123882e 0x12ac18784428a0b) (w 0x193433f861b01e2 0x3c33586390f8e 0x133c194430f83aa 0x9e416282c1061e)) (q (w 0xd1c00180310056 0x3c335864b0cae 0x109c21483b314be 0x18dc3e342c1882e) (w 0x206430f80310056 0x110c28e80bf01e2 0x3c16083d307b2 0xb0620b84290b16))) (q (q (w 0x11a44e4862d10f9 0xecc16080090002 0x9c20b84270852 0xb243d242c18246) (w 0x109c22f8471061f 0x1f3230fc7c9082e 0x187c3d846258b3a 0x17cc3d642c18582)) (q (w 0xe9c521861f8bca 0x194622f8a510c6f 0x72a336c5f30e5d 0x275a0e5c25f02b2) (w 0x9644f3851b172e 0x1f1c0ec81d50886 0xc018802b01e2 0x193430d888d0c72)))) (q (q (q (w 0x3c32884a70cd6 0x9c52f82c11742 0x105c21384290766 0xd1c32d862c8ca3) (w 0x12c0288a710c5b 0x1a4600083d30886 0x19443d3c001111a 0x109c2148a5f0766)) (q (w 0x9c00784171742 0xb0646282c10246 0x1d3231bc45f0c6d 0x201c1d346518c4a) (w 0x18dc2128a51067e 0x297231bca51082e 0x1cbc0b184990cda 0x1f3e007888c8f8f))) (q (q (w 0x5dc2344819805e 0xabc05d8baf052a 0x32c00781f91742 0x268e24c845490fb) (w 0x268c4d4c8070f41 0x3f422d49a3867e 0xcfc2f989a89393 0x275e2f987469353)) (q (w 0x227a4d1c9a91345 0x290c3d0489f819e 0x109422f849908aa 0x11a444f49a9882e) (w 0x105c157829502ee 0x1ec244fc0cb001e 0x26a44eb889f061e 0x105c4d1842508be)))))))))) (w 0xc3e3e38637094e 0x1d4c3d5899d1391 0x32c18786378e76 0xc3e1608123004e))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,140754602811568),(6,441397847553171511),(7,67),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(19,4464580491881843695657),(25,62871669684270893737582734),(28,108314244595845),(29,66800826099900788803485832),(33,7342691439533838475398),(43,46733271162933),(50,101166278246535),(57,12349218951),(58,235),(61,1040432680804884615),(69,3394583748518380445701),(71,114905475432540),(82,68010157747887788702957702),(83,1319612968828518444),(84,14430101639),(85,52292129844532700460974216),(88,6510329941),(96,26297162090371741957390355),(97,101165808377992),(98,69827377856572),(99,69827176546359),(109,1013427027905642644),(112,959366236768223379),(116,959367887847760005),(132,13289160849),(133,1117010915222388856),(144,1053968221987332231),(145,4464580488033418518569),(149,123707407655048),(150,1148540514352070819),(151,8117378109642684268596),(153,4161142805),(157,120410818699412),(158,69825498636355),(159,1134988478279507984),(162,7674638251220450508936),(170,3173137230899041058820),(180,139104060407869),(181,121501739794485),(182,109411541114962),(183,1153060607592603709),(184,2150158273189152981948456065581074),(192,3837377657284981858309),(196,722988418740655753939327975428),(197,10773348923201055662084),(198,10773348927599370608644),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(212,144297005627753958997277645950011090026500),(215,4464575992130506661895),(218,10846928735012546469894),(219,10847144907794660253702),(220,140202765713462),(223,1040432680737775752),(226,1143997327339405366),(227,819750800968704134),(228,98531291680769657035685929),(229,1819524075559919633),(230,1035927981531652230),(237,454896551270432809),(238,90713736257556),(239,30830597092504843537399812),(240,68726725238869),(241,6789194545579406164113),(247,8389492795),(248,3689691126247949647876),(249,1153061708312076351),(253,6510051376),(256,16912982196),(257,463918595878076423),(258,8275485591804860788177345702281220),(260,98967322140813),(264,262474724200294771623815618598),(271,1035950524204638342),(272,140753461969069),(276,77380587561800836117282978),(283,30239925592079),(285,120960574922900),(294,101167217770629),(298,17614380458364770611592071022116913156),(301,139103590449316),(304,3837377684775725842509),(316,14905230450026009223186),(334,119687567306487366009823269),(352,2515318403778075245250985649840148),(353,15053110685878018875453),(354,14905252968024146075666),(355,3615931166055800913958),(356,139103590686940),(367,8389361723),(380,127006747459719),(381,69827377741879),(383,572025878663061559),(391,2515318403778075285784483888283689),(395,14905536733288342437936),(397,262474119626695511910847709250),(402,171519096013803526668150402454281982623748),(408,80273342496835),(412,216060880781411),(413,887298196832829572),(414,896305396087570564),(418,1459212463857246212),(419,1459221259950268420),(420,14295867528),(427,1067478470241157318),(430,3837386691974577709063),(432,1468220762757849094),(433,1468229558850871302),(441,1035945575865442438),(443,125906229469331),(451,6510067772),(454,110016861721360227189096492),(457,15101255815),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295956),(463,932334193106534532),(465,25994340339658275512434692),(466,986377388634980484),(467,125352782102582),(468,119860593524899),(471,53332622811168),(475,8032096677770187788509008531480597),(477,1026937276561686660),(479,14295867540),(480,1148556458747240655),(481,108313439215748),(491,38387453479846891496267846),(493,968383332164452484),(494,15369732309),(496,77380661366800326631866544),(497,9445877009802451091630),(500,569517103277352646072343863432),(502,17181909173),(524,53332421550148),(527,14757800630218742456338),(551,382836208453361669),(553,4685941425714160394281),(554,17181712606),(557,123707407384724),(561,563003285842878496),(564,3837314625581896466439),(569,468430992672546863),(584,959375034069352613),(587,515044718053547161498277707908),(590,122408425186410819356295234),(598,311992929939422362203222278210),(611,13893140616),(613,55531041890345),(626,626465670147101001601880850448),(630,222108194734179),(633,4501496501875354517541),(635,4021863141561068118101),(642,4058752127206894788649),(658,15369674773),(664,906210193757602914019672703014),(669,572025877991931983),(670,98531217857769513719308294),(674,1639370194458083372),(675,1639378441399271468),(681,139103590523076),(683,77380550686334786272362700),(687,1648378493358686254),(688,1648386740299874350),(695,1144045712428351662),(697,9482747976100154253448),(727,1010197459362776192571587182654),(728,69825297096763),(729,17282053281004062463399841271317151750),(731,37782953708079925550268453),(743,815244452025254036),(752,38387453524891684802445374),(764,1751936540138848260),(765,53332018872340),(766,1769950938648330244),(767,230282539526695494737429979142),(768,1787965337157812228),(769,572010484829167686),(770,1751958533056086060),(771,1823994134176776196),(772,3318039),(773,1842008532686258180),(774,468429892288651341),(775,16980386014),(776,3350793),(777,47834460618805),(778,67623992123424),(779,549493036112338997),(780,8389402686),(782,3252503),(783,141304223744096),(784,1143996227424780340),(785,3350807),(786,12281954411),(788,3219749),(789,3252517),(790,1319609671501783044),(791,3350821),(792,16912310325),(794,3252519),(795,9297825614070628663348),(797,3350823),(798,1769972931565568044),(799,14646976032994075500562),(800,1783483730447679532),(801,1157548810567663656),(802,1819512527466643500),(803,1842030525603495980),(804,959367885767114885),(805,14352044320389790793794),(806,14499618272979467206722),(807,14794766178158820032578),(808,8456593462),(809,38085074311363111413989420),(810,53330475032593),(812,2150158272584579369157601102675972),(813,3318085),(814,94295721614519905073462063883724923224359065864183814),(815,3187015),(817,3252551),(818,3285319),(819,3318087),(821,14942340130748496445506),(822,1157564204535513140),(823,14610298737421724516418),(824,99515802632276),(825,299612623073587295913683378214),(826,15053110685878018850874),(827,32039854998555396720312336),(828,3318097),(829,68008718973901035385815056),(830,14499708363666732302394),(833,1153061707440578750),(834,468429893160902701),(835,14905536733288342437946),(836,3285359),(837,80273342496875),(840,141574081916102050948813710697742912004103),(842,1652857348336697348),(843,756685010740740136),(844,1026900988382969956),(847,954843394345042004),(848,1134987379439861884),(849,1143994578694602878),(850,963850593599782998),(851,819735405523927094),(852,1035908187637710950),(853,1008886589873487968),(854,810728206269186100),(855,563003285574426644),(856,3984965149811403989012),(860,101166412464278),(861,8449491581454282096700),(867,6510256181),(871,1765467134257324038),(873,120960573808661),(875,92919471194260),(877,563003285440184388),(878,3837377668281373466665),(880,15503990919),(881,4685909891720273322016),(883,114905475432480),(885,1153060607928934576),(887,119989097627488584571437060),(889,140752589668497),(891,544992186539229222),(893,67133437463521998369287479569699708972),(894,544996034964398118),(896,544992186538844167),(898,15053034108739421585474),(903,2150098844208105591415719610859524),(910,8191250673024153862279),(916,2150098844208105591415721020260358),(923,549962109153704294039309749282246177964076),(927,15101100168),(928,125909182619784),(935,68725584339004),(940,8412544059460069523593),(942,1117012568181407864),(944,15369773189),(946,887309742778802308),(947,846777347407683732),(948,9408893443614701092999),(950,279256165937225769),(951,1153060608734363821),(952,3557163040),(954,1116972980930379896),(956,46734747664437),(958,959359089606967336),(964,31435797989182994966487072),(972,68727664844845),(979,9683608122196288601960393816705640708415636709383),(985,9298167939327208292548),(990,140213118500505720982149428001397092171780),(997,212945636320753039272520499204),(999,32040223973969267557703684),(1003,463924093772251215),(1004,69827377741886),(1005,51682885672982),(1006,68726255427661),(1007,69825297276990),(1008,3837386676579804168214),(1009,572017629976780822),(1010,1013432525396541492),(1011,34088551882774),(1012,50583374045204),(1013,116558367064148),(1014,123709488226454),(1015,14295400581),(1016,14295670917),(1017,1067452076055625780),(1018,123707407384712),(1019,495453140528439366),(1020,14765695157),(1021,12950091770787864870978),(1022,101712879058984),(1023,123705125666952),(1024,118209580613684),(1025,98964502921268),(1026,7932847631706153353351),(1027,16980418756),(1028,16980418773),(1029,123707407655081),(1030,14765695181),(1031,34088820334630),(1032,15369674899),(1033,69827176415287),(1034,1148557008301686972),(1035,8412724170455587283040),(1036,32040223973969267557703701),(1037,14899929286),(1038,140752589652128),(1039,30240126828564),(1040,16711139414),(1041,756686656652083240),(1042,1116974629257904180),(1043,262470492037476332793191841836),(1044,959370087072440467),(1045,7010591510957722353799),(1046,17282012711237326575327518455906025508),(1047,963872030854643752),(1048,101708449873960),(1049,136903493329060),(1050,101712006660136),(1051,1153060607593390268),(1052,101166412488840),(1053,47834460618772),(1054,1013430876397756576),(1055,9408852891972372971662),(1056,123709488152726),(1057,69825498669118),(1058,1153060608801546448),(1059,9445872500154973159629),(1060,140754602959056),(1061,1144045712428294318),(1062,1153052360450875589),(1063,77379886544987041975279776),(1064,572010484828921878),(1065,10134519894),(1066,14429905059),(1067,314470321470415540720478142508),(1068,69827377725493),(1069,69827377766453),(1070,32989040254996),(1071,454896551270359060),(1072,87970997764241),(1073,69827377725500),(1074,1121512867863625780),(1075,136901613240372),(1076,69822679760934),(1077,13758922888),(1078,15369674916),(1079,68723033915428),(1080,68725651243059),(1081,45633759518740),(1082,105007051849766),(1083,13540387581146570522690),(1084,274854729019115366590001463342),(1085,1643872141999194156),(1086,249116768540006934392876841603570927312900),(1087,97315302334496),(1088,262468981064678267941168398340),(1089,454892702778163205),(1090,9335106447525834768546),(1091,117111142457365),(1092,17614299425298978765985462970919084038),(1093,32989040255012),(1094,262473514794756239832709087236),(1095,554002134774620196),(1096,572010484829143110),(1097,53332488618001),(1098,8412674664949647474820),(1099,3837386668333064380454),(1100,34088551882790),(1101,3837386693623106936873),(1102,1062975412315529298),(1104,69827377856604),(1105,69822679785510),(1106,50583239802933),(1107,53332018872373),(1108,9445804936808337743964),(1109,114905475416096),(1110,83017289097254),(1111,101165808402567),(1112,563017029335531597),(1113,67623992074260),(1114,4612172464368527114300),(1115,468396903785209861),(1116,563000536661000252),(1117,141303955308668),(1118,53332018757652),(1119,101167217877140),(1120,69825297104947),(1121,572008833883758630),(1122,53332153114644),(1123,53332622876704),(1124,8389607521),(1125,47834460635158),(1126,30240126844950),(1127,125908376912005),(1128,572010485164728352),(1129,68727664902197),(1130,563000534983155732),(1131,121504424476732),(1132,9371909852130196578344),(1133,53332153114677),(1134,828762947488743560),(1135,936841641964216462),(1136,1139547610896007344),(1137,17181909161),(1138,101165137272968),(1139,12349259921),(1140,1031424932129874068),(1141,9371900798748634554406),(1142,563017030140862524),(1143,101166412464276),(1144,544994935452770340),(1145,32988100558865),(1146,67626274054214),(1147,1013430876867526816),(1148,959367887847751827),(1149,10805035068),(1150,68727664713788),(1151,1153061708178972848),(1152,68725315903508),(1153,7674638264415596716168),(1154,68725181661237),(1155,69827377668156),(1156,824247802385203332),(1157,3837386685925653004295),(1158,69827377422384),(1159,1153045214430601376),(1160,1153060607928934560),(1161,140754467790909),(1162,1153045214564835488),(1163,1153045214095081632),(1164,1153045214095073440),(1165,101165808402565),(1166,16711950520),(1167,468400752277233669),(1168,140754468774076),(1169,81922005573714),(1170,14295793845),(1171,1013430327111630998),(1172,68726725189692),(1173,125906363785349),(1174,495453140528439334),(1175,495452590638030889),(1176,1071978770998018193),(1177,563007134804648013),(1178,15101116552),(1179,139103322153108),(1180,1876173),(1181,117107921592453),(1182,69827377872958),(1183,101166882300068),(1184,138550679412790),(1185,138553900974141),(1186,125355601207437),(1187,1153045214564942031),(1188,121502545199136),(1189,69825297080375),(1190,103366442524805),(1191,465521072037195040879723323460),(1192,68725181653069),(1193,1026937276561793160),(1194,34088551628819),(1195,1026921882258161812),(1196,1144034165945630846),(1197,69825498669088),(1198,572010485097603104),(1199,243207025671061508),(1200,3837386691973973729321),(1201,3837386693623241170985),(1202,8301967182757513920662),(1203,995412629597102216),(1204,1153060608734240956),(1205,16980287693),(1206,1117015317564457080),(1207,69822679752751),(1208,828762948562657415),(1209,463926291654434857),(1210,121501739794452),(1211,9335115454169024733204),(1212,1035953266741813289),(1213,14899929223),(1214,16912310332),(1215,8389484636),(1216,101167351988359),(1217,118211393142934),(1218,68725651243067),(1219,69827176046639),(1220,6174711875),(1221,8523702334),(1222,37480722203628425615786028),(1223,37480722203628425615786033),(1224,3984965149810598518789),(1225,1639378441399271473),(1226,3099395315889445421062),(1227,58830852235300),(1228,4685941425713019543593),(1229,30239858483222),(1230,1135008823070654518),(1231,8486529173794392449040),(1232,68725651152941),(1234,1824002384541089808),(1235,468430992672219143),(1237,486445941273698340),(1238,772470550095933517331647990608296416822087462681416089604),(1239,3837386691975785865248),(1240,100617462030469),(1241,486445941273698372),(1242,37480722140567033904218156),(1243,8523702366),(1244,69825297104955),(1245,8523595835),(1246,3431436709216217350150),(1247,21103604038919223993065111063061741572),(1248,123314344747336099095494722),(1249,468430992873545735),(1250,4464575992129231691817),(1251,69827377455136),(1252,123707407655060),(1253,1026940575633997924),(1254,123314455468331288261861442),(1255,414377900465856589),(1256,140204712886460),(1257,64985297399504620505980966),(1258,58830852235332),(1259,1157564204669730870),(1260,1135030266031153300),(1261,77380587561782143748522146),(1262,140204712566957),(1263,7859042639913562456196),(1264,70730204196258027511496836),(1265,30225949706249592599789572),(1266,1837529677708247086),(1267,1819512527466668073),(1268,69822209974304),(1269,981902380337037398),(1270,68725651497020),(1271,563005484933161020),(1273,4161232928),(1274,2576128491365168170659189658861612),(1275,50583642480708),(1276,9150553446643296927864),(1277,468430992873914404),(1278,4095636594411230838790),(1279,463926292258414633),(1280,122060219670551),(1281,127008023117960),(1282,468430991934283783),(1283,436895898266763281),(1284,68725987065888),(1285,103366442524835),(1286,9297978721614351212598),(1287,8523849825),(1288,8389115936),(1289,127008492937366),(1290,9445872506193092165652),(1291,13288743047),(1292,981901280825409620),(1293,117111143178387),(1294,3837386668332997222436),(1295,69827377872990),(1296,138550747054204),(1297,140754468643021),(1298,13959757895),(1299,68722698330144),(1300,4021863141561068068946),(1301,4161183776),(1302,1468220762757849127),(1303,4021840609817492029444),(1304,269901155104287026273338302525),(1305,56628540227631),(1306,463901001544548359),(1307,468430992672694351),(1308,7674638256168252850309),(1309,130300517253180),(1310,140752589545632),(1311,139104060448988),(1312,122601385640006),(1313,140754468774108),(1314,17114800312),(1315,101165808287879),(1316,55617266180320333357170728),(1317,1153061707238989887),(1318,101165808386183),(1319,107761266991175),(1320,138546921832502),(1321,6510067760),(1322,8412544059460069523588),(1324,15369412781),(1325,68725651120160),(1326,140752589668512),(1327,52232909922324),(1328,828762948092854407),(1329,17614360195764021198591594200123359236),(1330,14765695109),(1331,463901001544704022),(1332,8523849813),(1333,140204712960220),(1334,1648386740299874343),(1335,1121520017173348560),(1336,722988418703555085364703068164),(1337,140752589668572),(1338,14832099453),(1339,6510329948),(1340,69825498636373),(1341,9150404814658904178836),(1342,1153061707239112879),(1343,77380661294717441678770326),(1344,1031427681110368425),(1345,16980418724),(1346,1144032512986611838),(1347,1062975418221822120),(1348,544991084745760809),(1349,3557179412),(1350,3691421716),(1351,68723168157716),(1352,828758550046343304),(1353,1013431976714698897),(1354,727940178971584252433408524294),(1355,68726725247029),(1356,15369674900),(1357,123707407540374),(1358,17114603728),(1359,5704687666),(1360,5704704053),(1361,69823015346208),(1362,101166412382356),(1363,117110337872036),(1364,1153061708313141438),(1365,140754602811582),(1366,123709958095008),(1367,7674606730970861240456),(1368,828755250236260497),(1369,17181712591),(1370,69823015346224),(1371,10067542161),(1372,69822679760918),(1373,14462468055461750177808),(1374,1031425481885687956),(1375,15101100201),(1376,68723637919776),(1377,15089819494550180372486),(1378,247613700556306142509884555268),(1379,69822679785494),(1380,563003285440069692),(1381,9371702663459204046949),(1382,959374476796403762),(1383,15839568085),(1384,311992929976338370547801489474),(1385,4685936918815998140457),(1386,81917643235378),(1387,8412670174545702879364),(1388,1153051260939018415),(1389,140204712927452),(1390,1053966022494265479),(1391,13960249513),(1392,4026925073),(1393,81917643251765),(1394,81922005327925),(1395,125908511531215),(1396,129757741613093),(1397,6509994032),(1398,563017029805056045),(1399,828750302433935505),(1400,127007553347720),(1401,12818587708),(1402,15101239501),(1403,563000534513369133),(1404,391858251249369095),(1406,828744804741554312),(1407,1008926177124515936),(1408,382835656684118022),(1409,121504558719036),(1410,76771438557433324471173196),(1411,828762948495548566),(1412,2028404386586195586889184733970438),(1413,1067410293070250020),(1414,47832447107091),(1415,1013406682913554568),(1416,139104932864184),(1417,436899746557763616),(1418,14315123789751604518916),(1419,968375087102427283),(1420,139103590326441),(1421,123155436830816),(1422,110016824845891427021455428),(1423,10256777048639016419346),(1424,122060220211335),(1425,69826371084375),(1426,30830486412040401280090116),(1427,68010268644528307246350356),(1428,2576128491667288936085707345477676),(1429,1157562007659970644),(1430,252559716987521837668862312452),(1431,8486529194685113376822),(1432,1135008822265348150),(1433,262463237744553761983627837444),(1434,2150158271677774314969489413120046),(1435,17614238570641620622588732232777973792),(1436,130855843766437),(1437,2028404386586195586886435954900998),(1438,262460819745340580137078677510),(1439,572017631654699070),(1440,140754468847821),(1441,262470492037476332790507159556),(1442,14905446626106859135008),(1443,8389402718),(1444,1153060608197394608),(1445,454892702778335252),(1446,100617394569268),(1447,846777347407683748),(1448,119687567288493311217205314),(1449,1648378493358686257),(1450,68725181481013),(1451,126456119148646),(1452,262474119257666047147430658054),(1453,12281954406),(1454,463904850171043881),(1455,17614096576439607659654618920056406020),(1456,3837377684775725506565),(1457,3837386668332997222408),(1458,959367886438203525),(1459,15089936610131060293671),(1460,423386199232012307),(1461,121502545084448),(1462,8389484597),(1463,14905541226988002680864),(1464,17613609726801645310645872814238875652),(1465,1153061708313116735),(1466,64984448745712030623129641),(1467,4161142801),(1468,104465886945446),(1469,1842030525804879918),(1470,1157533969040154760),(1472,140203034198116),(1473,16980582584),(1474,16980582569),(1475,572025875844210736),(1476,9297996783847522795684),(1477,13960265873),(1478,1035945575865442471),(1479,8302034746646522224765),(1480,98964502659124),(1481,25994783133581884581265412),(1482,262474118076930293647676858374),(1483,1819524075560099884),(1484,563017029469773901),(1485,3557064724),(1486,1652879341253935148),(1487,51131451932693),(1488,7181320242),(1489,15089679871965743341574),(1490,55528894308372),(1491,29139809861649),(1492,554003234286264358),(1493,6510313552),(1494,125352782119012),(1496,1010197460063806521014512951362),(1497,55528894341140),(1498,29140078370836),(1499,123157584265312),(1500,16980386012),(1502,139103322210464),(1503,123157584068704),(1504,123153758814262),(1505,1134987379641188476),(1506,139650258681958),(1507,139646433280054),(1508,15101116612),(1509,3136189716049103593478),(1511,1135030815920472188),(1512,1148557008570163420),(1513,140202765762656),(1514,123153758863456),(1519,25692293401736602496196629),(1520,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e423e3c59d0e49 0xeb45d5489f8942 0x21f44d4c8191347 0x108c24d849f082e) (w 0x1d344d449f1805e 0x126c24f842313e2 0x295e238842493e3 0xc3c44f841713e2)) (q (w 0xb0609180270582 0xc3e33581cb09c9 0x2eb2272c5d50b1d 0x1ee22eac5e51486) (w 0xf6428285d5100e 0x2f443d2489f87a6 0x227c5828ad10f62 0x25560768954913f))) (q (q (w 0x76412c86fb13cd 0x1a6c30580310056 0x129c3d3866b072e 0x114c4aa898b0d37) (w 0x1bee19f889f0612 0x139613b84e512a9 0x182c018802b03a9 0x297c37d402b961a)) (q (w 0x109c21483b308be 0x1eaa37dc00f082e 0x139434d489f979e 0xe5c01581ad09da) (w 0x1e9c44f84a70cd6 0x117c1d986fb0f92 0x105c213842914be 0x13c53844e5801e)))) (q (q (q (w 0x110a37dc1ab0d37 0x17f407781ab0d36 0x15540ce46298c52 0x1a6e2ac85268aab) (w 0x197c4c5c1ad06c5 0x18bc32b86fb0056 0xe241ca8205068e 0x178a102c02f001e)) (q (w 0x14842ac858b10ea 0x278a317c1ad0a0a 0x81422180b901de 0x9c00784170712) (w 0x110a102c02f0246 0x240768b0d1316 0x19fc34086290cca 0x3c20b82050956))) (q (q (w 0x8160178123004e 0x1a4422180b913c5 0xbc102838507a6 0x816272800f082e) (w 0x197e01381230582 0xaa42c583070a61 0x2c12298c1ad054e 0x1a2429885d508f6)) (q (w 0xf4c21e84ab0d02 0x18a2298c44b08be 0x112c255867f01aa 0x109429884430172) (w 0x19962728417001e 0x14142ea8bb90f59 0x117c298866507b2 0xb0420b865f084a))))) (q (q (q (q (w 0x26fa282c0270246 0x176a298c30912aa 0x9645a987370a72 0x1804303813304a6) (w 0x18a4349853101de 0x129c0078417005e 0x1756229830912aa 0x109409cc139173d)) (q (w 0x139420b83090baa 0x48c160820509cb 0x117c44f4205804e 0x141410284250cbf) (w 0x48c160841709ca 0x1fcc2834205804e 0x1d410544e58e62 0x141603a884e8417))) (q (q (w 0x22122abc0750aad 0x1d400b466580ea 0x7603a801c802f 0x1da2010c0750041) (w 0x1d44ed468180ea 0x1a4603a89e08d13 0x8a2090c0750241 0x1d456e422980ea)) (q (w 0x1bee2da820480eb 0xe5a163c275058d 0x3c305815d1626 0xc840e44737805e) (w 0x110c15483ad09b6 0x1cdc07781ab0f4e 0x48c20b86290cc2 0x127c2da82c1001e)))) (q (q (q (w 0x108c37d80270936 0x19f42c74321805e 0x110c18186cf0672 0x2407680bb12aa) (w 0x16d416084170642 0x1bec24d84a1093e 0x16643dd4321804e 0x163a33ec7cd0673)) (q (w 0x279c343832d0536 0xc8452b400d801a 0x1bec250867d082e 0x340154321804e) (w 0x19ac3d384ed168a 0x10a4267846d1382 0x105c33e8321084e 0x16d4160800f0246))) (q (q (w 0x9c24d84a1093e 0xeb44f1400d8df6 0x11c40ae842509b6 0x16ca015c00f116e) (w 0xac213842908da 0x340d68b0d1216 0x105c2da82c10df6 0x25fc3e4400d801e)) (q (w 0x63610b818c8057 0xb0639a887d0e99 0x1bd2190c3630885 0x1a82276c7070b32) (w 0x17b452e45b381ea 0x1bee00b86ac8d9f 0x1da624d849f1351 0x11bc006802b004e)))))) (q (q (q (q (q (w 0x278a36dc4170db6 0x1d3c2df83b50f4e 0x11f417582c1084a 0x9c20b80cf01aa) (w 0x74a160c00f0246 0x279c0c681330542 0x17e430384430c4e 0x161c2558af907a6)) (q (w 0x1d3c2de85bf0cfe 0x11f416f82eb0c52 0x9c20b80cf01aa 0xb0436d800f0246) (w 0xa8623e897e831b 0x11f4212418d831a 0x63416085d50957 0x6360918027082e))) (q (q (w 0x2402160c3070c89 0x1e9c39b418d831a 0x109c21283ad019e 0x105c0ae847109b6) (w 0x127c3e4800f0246 0x63410280270936 0x3c568400d801a 0x8163678754831b)) (q (w 0x4cc0e982350c81 0x150c23482550c02 0x16fc06780d509f6 0xbac16f8901084a) (w 0x34007841708fa 0x1ef419042558542 0x1912190c00901da 0xaa40bd81c90462)))) (q (q (q (w 0x11a40d7844304ea 0x18040778af90356 0x2d4433586630642 0x1ef20d5c49f0936) (w 0x27fc0d7826116c2 0x34007841709d6 0x5a60b4832e8393 0x2d6427583170b1d)) (q (w 0x1cdc22180bb0cba 0xc5e007866b12be 0xc8634382d70c29 0x163c31f82c513e5) (w 0x11a427a815d0642 0x2d4433583170012 0x109c21283430682 0x340078123082e))) (q (q (w 0x126c250849f04aa 0x6aa004c471004e 0x105c21283430682 0x24006800f004e) (w 0x105c1a181aa858b 0x24006800f004e 0x264218bc2c508da 0x10a40d581811326)) (q (w 0x11b4335868f062e 0x127c24d8009058a 0x340078027082e 0x954528400984aa) (w 0x6ae2f38a728303 0xb1615780fd12ad 0x8435343178eaa 0x28f403a8321802e))))) (q (q (q (q (w 0x122c2ce81631092 0xc5c2f381ab0906 0x13bc01384991782 0x105c21380cb0012) (w 0x48c5c88181001a 0x4540b086c08303 0xabc07e87590396 0x139a18bc1cf0e8e)) (q (w 0x72c35b841113ae 0x129c335849902c6 0x3c25284250682 0x109c06581810c6e) (w 0x954004800d082e 0xc5c16280270246 0xd04253866b09de 0x60400784a5084a))) (q (q (w 0x3420b84270196 0x1ad22eac0270012 0x1c9407e8ab70396 0x1294253866b0baa) (w 0x109406583410302 0x48c0138417084e 0x8120c0c00d001e 0x2d6a102c49902c6)) (q (w 0x17561e983d90fee 0x112c007847b15a1 0x345e082050baa 0x81601380090302) (w 0x72c36580850fe9 0x267407e847b0cd6 0x48c39d87530f56 0x112c0048255001e)))) (q (q (q (w 0x81401384a70302 0x82c2a885cc8bab 0x54c18a83110cca 0x1b0435581610132) (w 0xc5c0e580dd01c6 0x1bb407e847b0cd6 0x23720e5c45f0e8e 0x72a18bc2af0eb2)) (q (w 0x13bc24c800f1772 0x112c22f8009001a 0x81401384a70302 0x11ec18741cb8baa) (w 0x17540e5872f02c6 0x117c2258205094e 0x126400781230302 0x6320c0c009004e))) (q (q (w 0x105c21283410012 0x63601383d3001a 0x5c0e5c0210d41 0x81620283f900ea) (w 0x1f540c68449153a 0x63600482550f56 0x4fc300825f076d 0x63422180ed01de)) (q (w 0x109c21280cb0686 0x604006800f082e 0x2412a865f04aa 0x6040e48bd2827f) (w 0x18ba0c6c0090f5a 0x1e8c11681af064a 0x2744187c5990cca 0x1eb4376800f0bca))))))) (q (q (q (q (q (q (w 0x179418785c8864b 0x33c192848f078a 0x1eb40c6838f0892 0x48c21086ed0e5e) (w 0x240138499001e 0xd0c213813f0302 0x6360068417084a 0x5c010801d0d51)) (q (w 0x9c24c860e861f 0x19ca0c6c18d027e 0x24bc0d6855916e6 0xe3e2f384e2864b) (w 0x2f521dbc5990f59 0x112c0e480091772 0x60409f818d08be 0x2d7c2984009804e))) (q (q (w 0x3400783430682 0x255401384a7094a 0x4fe0c080090612 0x4fc21281390851) (w 0x105c0c080090612 0x19f449786508013 0x4fe0048535001a 0x32c18b80c70e99)) (q (w 0x14d429c84ef084e 0x2ef20c0c7a502c6 0x1e940b1818108be 0x1cd43e4813f0942) (w 0x48c00682550012 0x2620b81cf004e 0x354067835f0c01 0x24cc213866f0886)))) (q (q (q (w 0x9bc57c400d882e 0x46a091cac3004f 0x4fe044893502da 0x1bea0b6c1950a19) (w 0x1aea0c0c021003a 0x6360ca828f05a6 0x72600b80210d2d 0xc6453e407580ea)) (q (w 0xa4c18bc66504ab 0x14c618c820a880b 0x266a091c4170245 0x2554196860101de) (w 0x296c32245d5860e 0x18a612e86768c2b 0x175430ac2df0c29 0x1946390870b0c7f))) (q (q (w 0x1c0432ec5990e95 0xdf41ac844312be 0xcfc20b87490112 0x3bc39b465f805e) (w 0xdf41ac84430172 0x19440b6865f0112 0x197e017833f082e 0x197a331c9a71529)) (q (w 0x13445a8866b0b3a 0x127c00483f1075a 0x10944c487e90936 0x62a32fcbab082e) (w 0x9fc57b862b09f6 0x16f41da858716a2 0x1c8438482e50b7e 0xcbc11883288ce7))))) (q (q (q (q (w 0x19fe172867d8c2a 0x1cea343c7250ea6 0x1a1c09185d50c2a 0x105c212802f1312) (w 0xe5c335859d0fd2 0x127c1d684d116a2 0x105c21289890936 0x1c9454b875289a3)) (q (w 0x197c2688baa8c2b 0x19ac0ae865089a3 0xbc24d849f16a2 0x262415a82af1346) (w 0x18fa328c417084a 0x5b43db463f82ba 0x1a1e2c3827e8cbf 0x127c5a8866b0c7d))) (q (q (w 0x1ee231fc02f0936 0x194431f8341031a 0x109419f89890196 0x6363ea8723082e) (w 0x1cf409189cd152d 0x13443ea8755031a 0x105c21287e90012 0x63624f849b1312)) (q (w 0x33c00687010e6d 0x23a43dc85a10f86 0x2452884d10e46 0x105c21287e90196) (w 0xa6424f849b1312 0x57c366400d831a 0x1cf407e867f1562 0x63406584d10faa)))) (q (q (q (w 0x1fa4017800d0ce6 0x2420b84251312 0x19ac1da8a968c7f 0x134431f87d50e7a) (w 0x63400686730562 0x1fa42128989005e 0x2420b849f0936 0x6362b18556801b)) (q (w 0x24385813f0e8d 0x134620b87e90196 0x116e004845b0e29 0x19f422d81570b9d) (w 0x2e407782eb0c0e 0x32c1e9844301d6 0x1fa420b8425005e 0x2b44175874e88b7))) (q (q (w 0x34268845b0b9f 0x58c477445b800e 0x18fe004872109a3 0x116c39084d10f55) (w 0x1fa4065800d0012 0xed417585be88b7 0x197c328c417084a 0x105c2128341067e)) (q (w 0x197c32887208cbf 0x1aca22dc00908b6 0x181c33e8159156e 0x3ac05c80ef05d6) (w 0x32c00483d30886 0x1fa420b8425005e 0x2441882b50b9e 0x116c13d8007001a)))))) (q (q (q (q (q (w 0xad4390465f8ca2 0x116e004845b0cbe 0x72e00b801d0395 0x5dc27d850b0e91) (w 0x14fc2de858704fe 0xcfc392861505ca 0x185620b845b084a 0x2bdc13f84fb1675)) (q (w 0x9c1378a9705ca 0x105c212842701a2 0x1ad404181168cbf 0xbac303867d02b2) (w 0x3ac05c80ef02c6 0x32c20b83d30886 0x1cbc2e780090e12 0x3400486150cbe))) (q (q (w 0x109c212802f000e 0x173e328845b082e 0x9fc59d820f064d 0xb5417086448c2b) (w 0x197e06b873a8ca3 0x105c22d84270b9e 0x173e2ce872288b7 0x116a339c45b0012)) (q (w 0x4fc3d6467d8b3a 0x32c00684170cfa 0x19cc22d82af0fd2 0x19f634385bc8ce7) (w 0x2a5c172867f89f6 0x1cba367c7090d1f 0xac43478417027e 0x2ba413f413f8d9e)))) (q (q (q (w 0x1a3e29f85bd0b0e 0x1b3e22d86731699 0x2bdc13f862d0315 0xb941da85bd0b0e) (w 0x19cc09f86cf152e 0x1fa40658425005e 0x116c0068009082e 0x4fe0448934801b)) (q (w 0x3622d800d1441 0x116e3fb8a6d0ded 0x1a14197820f1059 0x2be42c58275104e) (w 0x57406785d50e6e 0x1fa401780090e16 0xd045a8849b093e 0x18b60078417084a))) (q (q (w 0x1012339c35906f9 0x22441c86cf8bca 0x1b6e15a87e90196 0xb4c0bb882d065d) (w 0x162c13a8293052a 0x33c2ea873715f2 0x1fa401780cb02ba 0xd045a8849b093e)) (q (w 0x17560078417084a 0xad42ea86db0ea9 0x175600684990c5a 0x1fa420b87690849) (w 0x28f403a45d58baa 0x120c24581631092 0x1c542f381ab00eb 0x3424c80090e46))))) (q (q (q (q (w 0x2a6c3d6462d8baa 0x1c060b982948db7 0x1b3a3acc4d10f59 0x1da615a80cb0e02) (w 0x1d623d3c7010809 0x3424c80cb0ed2 0x1fa431682b50baa 0x59c20a8aae8bab)) (q (w 0x1d6618c8a7e8c5b 0x173c0dd831516f1 0x32c14987010cca 0x175415780090fd2) (w 0x1b1c39245cf801a 0xfc433984428bab 0x1cdc26d808901de 0x48c0ae80cf0e12))) (q (q (w 0x1c0048341072e 0x173c2138425067e 0x48e24d849f082e 0x175409186c70e61) (w 0xcfc00688070b9e 0x1bea091c417084a 0x244424180f501f6 0x58c51e84e30dae)) (q (w 0x1264384872f0bce 0x32c006800901ae 0x48c20b85cf084e 0x48e06b873c801b) (w 0x105c2e785d5884e 0x173c2ea859d001a 0xc5c4e8400d882e 0x11c400643178bca)))) (q (q (q (w 0x175603b87f48b9f 0x126437683170f55 0x1bee3ac86648ce7 0x1cde36883170e41) (w 0x179c40a87010df5 0x3ac39b82b50c7e 0x126420b83d30886 0x1754350463f8012)) (q (w 0x3ac39b82b50bab 0x2424c83d30886 0x105c31f80e301ba 0x2b443398163071e) (w 0x117c24c847d08f6 0x1c2e7800d0896 0x11f4006463f8b3a 0x18fc2e7872e8ce7))) (q (q (w 0x1d662258ad08df7 0x19cc39d81ab0df5 0x18fc006845f0932 0x18fe080882a8357) (w 0x1bee13182670415 0x9cc14082d51359 0x10a41a184eb0c02 0x2a842e78bc08ed3)) (q (w 0x189c0c547bd8356 0x205606586d68fe7 0x1ef21c7c38f0ea5 0x1674385482b82c6) (w 0x20ac2ce838e909f 0x3422f849908fa 0x13d40c5438f8f7a 0x17e433a86270b1e)))))))) (q (q (q (q (q (q (q (w 0x4c417680c10c16 0xa04214803105b6 0x1c06b847d103e 0xe3c14c802704de) (w 0x112c00484170356 0x6545a741ab801a 0xc54188820a85b7 0x173c3bd875885db)) (q (w 0xc460d5800d08f6 0xb6c5bc83150cc9 0x1fdc29187b9034a 0x1f0c1e983d90e0e) (w 0x1d5400487230b42 0x6ac33987d50622 0x162c4d38bc4871f 0xb8c3bc8a9f0bfe))) (q (q (w 0x1cf418883d30886 0x3420b8755071e 0x1b6a006c1ab0ef6 0xc441e9844301d6) (w 0x243918417056a 0x1cf2188c5cf0356 0x6ac00683111542 0x14c5e586ae801b)) (q (w 0x6ae3ed8417087e 0x182c27a82c30b1d 0xc462ac87f68587 0x17242c082450cc9) (w 0xe3e2a784071682 0x199437d856b0af9 0x171c2e483bd05ea 0x220c161447b8a9e)))) (q (q (q (w 0xb0e21482830502 0xdf40af84130d69 0x6f404f806a89eb 0x148e5f0843e813f) (w 0x173e33787691111 0x13fa339c00d0161 0x2c04213467582ee 0x8bc15146af882e)) (q (w 0x190435783070266 0xed42c389e30a86 0xbac30085bf0b7a 0x109416f80b901aa) (w 0x10fc029800f084e 0x1abe23e87db082e 0x11ec26184c915fd 0x1d6637685e50f4e))) (q (q (w 0x1eac15a84270196 0x1da600484170e2a 0x179c25f80750e6d 0x12fc20240758e42) (w 0x2a92202c5e70e02 0x32c03a8737856a 0x1da43ed80eb084e 0x19cc3578009082e)) (q (w 0xcfc55f4075801a 0x109c0b188148ed3 0x1c2439787db01d6 0x19cc004841700ea) (w 0xad43ac4075801a 0x1de600487150eb3 0x1dc04f866513a1 0x1de406e80e30d56))))) (q (q (q (q (w 0x1f6c075843f06b2 0x105c38a86ed0f56 0xc5a04fc45f0012 0x1de63688721097e) (w 0x2422f80eb0e6e 0x37407185d48f4f 0x3ac3bc82b50f4e 0x10122eac00908be)) (q (w 0x1da42144405856a 0x1de42ea84050196 0x2420b809f0fb6 0x117c00686730d5e) (w 0x2b6c39d409f80ea 0x1d422f809f0e5e 0x1d6339800d0d5e 0xa0c16180311589))) (q (q (w 0x9fa04fc429084e 0x1d2161c2e10306 0xb8c2ff440581ae 0x109c2eac053001e) (w 0x7222ffc4170852 0x19ce48881c9803a 0xc82357cb310d71 0x17fc21f4321803a)) (q (w 0x105c202800d0fb6 0x2c436d407580ea 0x1f6c07580090e46 0x1c8c15a8075001a) (w 0x48c202c0750012 0xd6c2e745ff80ea 0x10a41d980530ef6 0x6ac20b842708c2)))) (q (q (q (w 0x1d542d087c30bfe 0x1cf43ed8417087e 0x6ae03a800d080a 0x1c8c0d5813f0f59) (w 0x105c21f83590012 0x27a0d5c075001a 0x9bc076828105ca 0x10fc029877b0356)) (q (w 0x101439e87db082e 0x362ff800d00ea 0x292203ac1771615 0x27e0b18119149a) (w 0x2400684a10e2a 0x10160b189808357 0x1a5c2e7c0fb115d 0x58c0d580dd01c6))) (q (q (w 0x2400684a10e2a 0x18e433383628357 0x8e402a8363836e 0x110c3f182a90a36) (w 0x3418484a7082e 0x35448045ff8012 0x343868bb10c16 0x183c39046398012)) (q (w 0x128438a84990c72 0x17fc0778009001a 0x6ac418830912aa 0x320d5c009001a) (w 0x20c404f463994f2 0x146c11c8362813f 0xc242ef88c307aa 0x105c21f80530012)))))) (q (q (q (q (q (w 0x1a5a1b1c00d0fb6 0x27c06e80e3080a 0x1c541b188310e16 0x27e00481ab0c72) (w 0x13c42c780bb04f1 0x108c44682df1142 0x105c33585a9005e 0x105c25585a91732)) (q (w 0x3400784a7094a 0x13443a340bb9202 0x6ec1768b788357 0x1c043b388bf0cca) (w 0x2ec31b81ab056a 0x27c15a800d0942 0x2d3c0c782ec8177 0x1aba0d5c6650c7e))) (q (q (w 0x6aa13cc7ab02c6 0x1aaa0d5c2b50036 0xc540d544059536 0x3f413c84050c7e) (w 0x22452341ab856a 0x6ac3a386a702c6 0x32c06e80e31202 0xad400684a10176)) (q (w 0x3ac39b40bb813e 0x3ac39b809e84f3 0x1e82268c0bb0bfe 0x101403b87f502da) (w 0x182c1a1833f056a 0x1fa421483b3072e 0x134406580dd01c6 0x17fc4aa80eb01de)))) (q (q (q (w 0x129c00780bb0612 0x3420b84a1094a 0x1a1419540bb813e 0x177c2ae8857166e) (w 0x6d4496440589d6 0x163c202830b0ba6 0x3c444480bf09d6 0x1f6a078c4610766)) (q (w 0x6d604f80bb04f2 0x11f40d58a9b0e8d 0x29e43ed80eb056a 0x32c06e80e30fd2) (w 0x3405d809f036a 0x6ae2758260813f 0x27e05d8363013d 0x2438488311015))) (q (q (w 0x34250872f0e4a 0x20c455240bb813e 0x32c07580090e12 0x2ec20b87db0852) (w 0x32c55241b5813e 0x1f6c07580090e12 0x26ec27a80f084c3 0x188c31d808900a6)) (q (w 0xcfc09f872f1382 0xd642d0873306b6 0x9843f487270fb6 0x1c9420b843f1062) (w 0x2ec0da80090e12 0x2c9a05dc00d013e 0x58c36b80cb081e 0x12842ff872f01d6))))) (q (q (q (q (w 0x1c2405d83630932 0x340048417013e 0xc9a05dc613013f 0x202a078c5db16a6) (w 0x261c19341b58562 0x2ecc5cb8b2904c3 0x161c1388031068e 0x27c1718a9f050a)) (q (w 0x192c32b866b0846 0x3425284a70766 0x105c05d88a50666 0x2f7c21f400d813e) (w 0x105c00787db0852 0x10fa05dc00d013e 0x27c3ed84170baa 0x1f6a05dc0bb001a))) (q (q (w 0x105c213800d0a46 0x27a006c09f0176 0x31a006c00d1542 0x27e00685350a72) (w 0x1764250880b0f49 0x2438d85350a72 0x1cd404f874d055e 0x1d34312809f801a)) (q (w 0xa8400640bb801a 0x1ec40658abc84f3 0x278a150c9d50852 0x32c01782950cea) (w 0x1f3437c83168667 0xccc3f4845f0932 0x14cc13c87c90542 0x2438d876b0716)))) (q (q (q (w 0x163c13b809f0e6a 0x2ec00685370a72 0xd7c19c4279882e 0x1f3413c80ef0886) (w 0x3420b80bb013e 0x2438d8735056a 0x5b43d8409f801a 0x147c19f8b250686)) (q (w 0x163c14f843f0542 0x105c3ed80ed01de 0x14dc29a83910a72 0x2ec04f82b50ed6) (w 0x24006871b0e6a 0x1c6c405874c813f 0x5b625086248177 0x240b680bb0f49))) (q (q (w 0x14e42c7826f0e9a 0x3420b809f0a6e 0x2ec2ec86248177 0x163c137874d0a6a) (w 0x27c29b84170a72 0x9bc0048835001a 0x14dc20b85390b1e 0x2342004c00d013e)) (q (w 0x3ec3ba400d88de 0x6f40f5409f81ea 0x93404f40bb84c6 0x1d720b6ca9b02c6) (w 0x49c05241bd897a 0x9e6261875c814b 0x2a0214fc4c30bc5 0x7a40f682410cca))))))) (q (q (q (q (q (q (w 0xcce07a86a68543 0x182a19cc0770d45 0xd0e3eb8397140a 0x1b021b1c39915ad) (w 0x58c08f438b82b2 0x65441c82a08723 0x101618587d88543 0x181a268c0670e39)) (q (w 0xd2c285404d809a 0x132413c44f18a96 0x7ac12385e284f3 0xbd433286fb0ad6) (w 0x9e4123c2b50526 0x22437f847b0196 0x11ee2388417084e 0x60227ac3130df5))) (q (q (w 0x982291c4830916 0x3ec2d942618616 0xe0c1ef83728b67 0xd4428545d386fe) (w 0x3ec199450b832e 0x3ec07a86a28667 0x17fe23788588bab 0x7a4312c2410399)) (q (w 0x694153463783da 0x11e423388268c73 0x151643d854488f3 0x103c09f8505157d) (w 0x14f629e84d28c77 0x209a33ac2bb1239 0xd6c5a146858306 0x6cc59946af86be)))) (q (q (q (w 0x1a6e1ac869a8db7 0x10a238ecac70ea1 0x1da61418ac50062 0xc3b5c46d1119) (w 0x1de63b48429084e 0x62a3b5c0010ed5 0x122c3ae40a7814e 0x120c3ae47a78906)) (q (w 0x58c48884e3147a 0x1f5e48887a88f7b 0x1fa651e84b30eb9 0xb02405ca790fa5) (w 0x1ef43d442c18606 0x1ef43eb87e88f7b 0xc823dec7a902c6 0x80a3ebc4c30992))) (q (q (w 0xc245ae420381de 0x13ac0bf84fe8fd3 0x20ae24181c8902b 0x5be142816f0d61) (w 0x1cba358c5650a4d 0x15942bf4835923a 0x141c2aa850c90b3 0xd440cd850c8aab)) (q (w 0x14f4561866890eb 0x1e8229ec417084e 0x1bc243dc7150a5e 0x5cc368852f1506) (w 0x221656587b890fb 0x1c22444c0891071 0x77a446c7310a5e 0x134c05c80d500a6))))) (q (q (q (q (w 0x105c21388910fb6 0x30205cc4710942 0x109c3b482810262 0x306137841701ae) (w 0x20ea098c40f1691 0x77e004881f09f2 0x290a27cc6170e69 0xd9c358461788be)) (q (w 0x154e1a585528d63 0x17f23b4c3fb10b1 0x29e43de4859804a 0x16643e9489f8b26) (w 0x256244fc89f0b26 0x82a452c5630aca 0x99448148dd8626 0x1ea42f2880a91d3))) (q (q (w 0x227c2f789038be6 0x172429f8814913f 0x16443dc87c30a56 0x1cf2485c89f0bde) (w 0x26aa485c90b0b22 0x14ac40a49338a56 0x17bc0b585ca902b 0xfec0c0416b882e)) (q (w 0x165c569872492bf 0x2974089873e930f 0x148c21283e5067e 0x17242e5835708be) (w 0x261c3978835081e 0x1084485816b0e66 0x44e2f7889f082e 0x1d520b5c56d0aed)))) (q (q (q (w 0xb4c0bf85911116 0xf942c887b887cb 0x1ebc3f4874887cb 0x242c06b885e9217) (w 0xb4c44f859707ca 0x28f429141138226 0x1cbc1f2c163103a 0x44c2c8873d14f2)) (q (w 0x132c39c41138bde 0x1c2089c1130f6a 0x88c284407182be 0x152449084cb950e) (w 0x242e089889f8bde 0x261e2a484171429 0x2626543821b0a11 0x242c39c80d7130d))) (q (q (w 0x69434d41138226 0x262e40587a8930f 0x44e48589030225 0x20aa481c8db0e11) (w 0x58c40e8a3d1222 0x1c52485c5ef1057 0x44c38f890b1206 0x14c618985308227)) (q (w 0x2ada481c0fd022d 0x1dac214490b81fa 0x2e5a3b5c779084e 0x130c18747798cd6) (w 0x139c24587e49323 0x17c60b185f109d2 0x18fa1e1c03f0785 0x3f4199463f8562)))))) (q (q (q (q (q (w 0xece1d989bc8667 0x226a4c9c2b114c1 0x17cc375489b8a56 0x268e15d893e8dd7) (w 0x18b24b8c2b112e1 0x17cc098462d8106 0x220619b88808263 0x2d8a4d4c2131369)) (q (w 0x16d427249ab8a5a 0x6600c80a489cb 0x5b2052c33516b1 0xcd4357416d856a) (w 0x225e0d888968d5f 0x2d5219ac3350b5d 0x26dc19a45af85e2 0x26b61898688866b))) (q (q (w 0x137a4dac6f10632 0xfb24dec4b30906 0x1b124dfc1130bde 0x15b42bf48e791ce) (w 0x2e144df49c187f6 0x58c51e8672939b 0x6f625981bc8ce7 0x1ce420b88a70f51)) (q (w 0x229e08981b5139a 0x15a400584f50bc5 0x1d4455087388017 0x202a27ac9cd114e) (w 0x229e4e687a9139a 0x1da4110893104d9 0x1e41c0426d86ce 0x13344e687bc93b7)))) (q (q (q (w 0x1ef2453c8a70be6 0x2c44e688a70bca 0x1bfc4ba831693c3 0x229c20b89e10932) (w 0x1722453c9cd09ea 0x1243ba496992d2 0x1da412081c692eb 0x278e37089e18d62)) (q (w 0x5a48ac4bb1229 0x2a8a4f8c01313c2 0x26fc4c54a1582ba 0xd0a523c5911317) (w 0x1efc29584250682 0xf1424784490b32 0x105c21089d10b92 0x33c06a87730f8a))) (q (q (w 0xd0e2f28471114e 0xa7614e852b1439 0xa74300835f12e5 0x153c2be8251058e) (w 0x6b42758279080e 0x166418c87bf0bc6 0x17943b987c5082e 0xd0c332856b045a)) (q (w 0x229c06780d50dfe 0x44c3da859d0ea2 0xa76523871f1316 0x123c12184570bc5) (w 0x290c2a4838f0af2 0x179449086650ad6 0xa7437f84210687 0x44e4c58113148e))))) (q (q (q (q (w 0x262c08985910f51 0xa7606b87328227 0x26fc08984cd0f79 0x11ea089c1130be6) (w 0x13d44e687a90bca 0x6ec0f5435f8226 0x1d9c17a86650df6 0x1ea41af880a871f)) (q (w 0x1994149435f939a 0x44c0b6835e88f7 0x1c62089c9cd09ea 0x5b64bc87170a52) (w 0xd7e38a852d0f45 0x123e0048a7910f5 0x13d6391852d0f85 0x177c5e5831f1165))) (q (q (w 0xf341ea84d90bb2 0x1284220889100a6 0x1184052431f882e 0x1104029853d08da) (w 0x1284448831f082e 0x16840b64461882e 0x5b229ec1130012 0x1ef608980090b32)) (q (w 0x224446189870bbd 0x26f44e5480b8942 0x103c4f181631222 0xc24405887b0be6) (w 0x240b684170e92 0x48c41d48a78226 0x22ce2a48507067e 0x17642c38bcb0ed5)))) (q (q (q (w 0x1f6c02985131646 0x105c2508891063e 0x15ac2bb431f8012 0xd0c490840f0cca) (w 0x1182289c5490bca 0x22723b5c4a1136e 0x20f22e0c45f0b82 0xc2440543f987f2)) (q (w 0x123e2478112907b 0x229c4de852f0ce5 0x123c2f9840f0a7a 0x44c00487bd110a) (w 0x262447f88b2891f 0x22cc2f2848f0a92 0xd0c3d6453d891e 0xcfc29e8a5710fa))) (q (q (w 0x2420b84210a0e 0xd0e24785490226 0x117c212833f100d 0x105c1a184f514d6) (w 0xd0e24781130012 0x2e600385110171 0x2e43a383090271 0x141c19f883b084a)) (q (w 0x123c2a485a10686 0x29e41af40b9882e 0x44c1a180090172 0x4e62a484ca8173) (w 0x19942078ad90261 0x2e42f989210272 0x2443e848f0a92 0x20f43b540b98226))))))))) (q (q (q (q (q (q (q (q (w 0xcf21a1c00f082e 0x16843aa448f86de 0x1cf409181df0997 0x48e2cc81130f72) (w 0x1f0a29ec12908b9 0x1cca339c7b90a52 0x77a3b5c7310a52 0xa76294874b053a)) (q (w 0x1ef608980090ed6 0x2240bc8170f45 0x30214ec113053a 0x167414e83a7004e) (w 0x1dac0078673082e 0x30608980090246 0x140a091c1630c75 0x160c1a084250e0a))) (q (q (w 0x2cfc2ed827d072e 0x8e455a8b230bbe 0x3645618b2d12de 0x228c0ef802712aa) (w 0xd0c3d287470612 0x77e0038511082e 0x9f6392883d0e5d 0x77c3d0883d0e91)) (q (w 0x73c2d0841704fa 0x77e08980c10172 0x48e2f981230171 0xa6423041df83be) (w 0x14a43de87bb0f46 0x240ef876b001e 0x228a13ec1130182 0x1e8418f88910a2e)))) (q (q (q (w 0x2420b87af0f62 0x77c3b5827d001e 0x48c08980c10012 0x77e46d8bb68183) (w 0x77c46d8aa10e8d 0x944455858083bf 0xb4c0ae827d865e 0x1cbc2f285c908be)) (q (w 0x16d40ef873d025e 0x77e060854909de 0xcfc142817704b5 0x105c4bb842905a6) (w 0xa7606080d70a92 0xa740ef8a790e5d 0x148c1f3813e83bf 0xa7420785770592))) (q (q (w 0x3042a481df0be6 0x26c40e240c18172 0x17ec3d641df8532 0x11ea14ec599082e) (w 0xad418fc089037e 0x2e406087070687 0xa762cc829d0196 0x12644cf8083048d)) (q (w 0xfc426d84d302be 0x11ec131856b0afe 0x109c06582b50e02 0x19cc2f2881708e2) (w 0x44c0048417053a 0x172a14ec0c10172 0x1aac03d836f16fa 0x199423d80e301ba))))) (q (q (q (q (w 0x117c15a8089037e 0x1bb441d833f084e 0x30405c841714f2 0x1c0418f407b853a) (w 0x30405c82b5037f 0x205a03dc07b0196 0xa74089800914f2 0x30405c8b1900f6)) (q (w 0x2e633285ca80f7 0x30637885290de9 0x1ea089c5990e0d 0x5fc0b7407b8246) (w 0xa140c3870e8247 0x1004270416f9766 0x121424681c8853b 0xf9e2b3857e863f))) (q (q (w 0x171a230c0410871 0x94c4f445038ede 0x160e2f287ac8a2f 0x12f431dc09d02a5) (w 0x120c2458a188e0b 0x1214246875c8e1f 0x1ef6121820a8edf 0x5ba41ec197119d)) (q (w 0xb9c322487d8ca2 0x9c4140489d85ae 0xc740ee81e4914f 0x83c19741dd84a2) (w 0x202a18ec2e1050a 0x1112405c4a10fbe 0x22ce07782a700aa 0x12467c34f0675)))) (q (q (q (w 0x1c137817f02f2 0x12340c040058532 0x7440db48db890a 0xb8c099827f12de) (w 0x9bc00785fd0c66 0x2da2099c8a30612 0xc24405441d883a 0x69434d889091ff)) (q (w 0x128443487df0bbe 0x69c44c469b8612 0x11d44134911861a 0x25de066860692e7) (w 0x261e06f80e50d55 0x2a3236bc1630dad 0x122440e498b8196 0x26c60b1899f8be6))) (q (q (w 0x48e09186d30db9 0x5fc36e86d30509 0x26f632389e48da7 0x217413f802d0265) (w 0x255407782e304de 0x1444099c309158e 0x26c43d685a10e8e 0x26fc4d8872e937f)) (q (w 0x16840998742937f 0x26fc3c7872b0a22 0x9bc0ed413380f6 0x273606f8432937f) (w 0xa5a4f1c2e303b5 0x220a4f2c7f1033e 0x9cc4ca488381a6 0x12142184995850a)))))) (q (q (q (q (q (w 0x291e22e875c93d3 0x2aaa524c26f14cd 0xc641144a4d8626 0x205448981da94af) (w 0xb4c2e5491384de 0x2f4a091c12314c3 0x10dc19f84fd09d6 0x171c29f80e714cf)) (q (w 0x15f41218aaa94db 0x12142e28aff07f6 0x1bb4332856b14da 0x39c4f242439446) (w 0x1e8443d824313ba 0x132412a42438f52 0x15f420186c093cb 0x299a536c25104be))) (q (q (w 0x299e2e3853f1316 0x1d1c5338599102d 0x299e3d0872f0b3a 0x1d6653380e70eb1) (w 0x1bec10585510af1 0x1bb44f28aab0626 0x121457f87ad0ad2 0xc4e3d68a230eb2)) (q (w 0x1546242848d15fd 0x2b522bcc5910f59 0x1bee2e5843305a6 0x8423acc26b03d5) (w 0x2841f74211835a 0x1cba4f0c9e106ce 0x279446e42438486 0x26540ed48dd9556)))) (q (q (q (w 0xed429f85c905a6 0x5fc0d789c511e2 0x278c38c49c580f6 0x299e1378b810b32) (w 0xbc4f384690c0d 0xa142c6827104e6 0x5fc4cb81db0dba 0x9544d64a718a5e)) (q (w 0x13244c84a7d8bc6 0x1a24526830e9323 0x264418b8255090a 0x293651186f50e66) (w 0x121453fc4c3062d 0x26d64da8aab1396 0x1f5c53e4a818e62 0x265c10847d78b3a))) (q (q (w 0x278c391499782fe 0x29c43b84a7d84de 0x2a6e0ae8a7185c6 0xce0fe82650065) (w 0x136a557c89d1689 0x94c1964abd88ea 0x2dba561caaf060e 0xcba562c95b0cd6)) (q (w 0x299444a4acb913a 0x2aac1718af295a3 0x14a44cb86fb063e 0x265e1378a7d14ce) (w 0x2a6a427c84f0e45 0x265e4cb884f1512 0x26b655589e51359 0x26b40e4831f14fd))))) (q (q (q (q (w 0x1b4439187091446 0x24bc4ff856093cb 0x156414f4a7d8d26 0x1ccc555892f0302) (w 0x1b54511859914ae 0xa7e4f287f90e7a 0x12642cc83251499 0x2aba192c45f14ee)) (q (w 0x1b3418383f50cd6 0xd6421e89310552 0x6b449786f70ab2 0xf2c0ae87cd001e) (w 0x278221ec49b0932 0x126421e87c3114a 0x5741fd84d509b6 0x1214246832512b2))) (q (q (w 0xa644f2829f08be 0x1f5c09685e2853f 0x24cc0e8892d0ab2 0xc042cc8aab149a) (w 0x14fc2978329065e 0x172c3e382d30b8e 0xc82096c15d1446 0x167436c8725135a)) (q (w 0x4b6511812d090a 0xf441e687f71789 0x19dc44e88f2864b 0xebc23283250cd6) (w 0x1f3429784d909aa 0xc96116815d0ef6 0x74649981d10df9 0x104c0e883e70f85)))) (q (q (q (w 0x94412f898f0d9a 0x1a4c44e8561065e 0x1dec3e6864d0cd6 0x13ac5e241d1845a) (w 0x136c1d683b109fa 0x127c24d81d108ea 0x7460ae852f064a 0x195419784731139)) (q (w 0x574335867704be 0xeb41d884fc864b 0xc9629784eb064a 0xc943e188a504d9) (w 0x126424f849b07e2 0x123426a84db12b2 0x74405c845f090a 0x1c1c3aa873d02ba))) (q (q (w 0x213c09687cd0ef6 0x2e62da8997053e 0x146c11c83d513f9 0x177c46082a31122) (w 0x214418480ef0fbe 0x26bc342412d8942 0x1c640e8c4eb11e2 0xc2c4d485a102da)) (q (w 0xb8c4ad8329065e 0x26ec4db813d0b6a 0x12841d7812d0e16 0x9b609e8a9b02ba) (w 0x57426a845f15a1 0xa7e250870b0e12 0x13641d786e31589 0x12844dd89b7027a))))))) (q (q (q (q (q (q (w 0x574096826d053e 0x140c1e140b98172 0x272c05a848513d2 0x104c0428aab02c2) (w 0xc04128825f0d86 0x1c5c1718329065e 0x288c5408a230172 0x4f605c815d0de2)) (q (w 0x256c197825f0ced 0x13641d786e305c6 0x57438b87630f62 0x2b443a4426d8942) (w 0x25241368731025a 0x57409e87b90942 0x299c0dc40b98172 0x1c542d28243138a))) (q (q (w 0xca209ec0b90f42 0x1d1a121c30914c2 0x48c397824315a2 0x1eb43d0887b0e2a) (w 0x1da2121c0b9027a 0x114c19687a304a2 0x39c162426d8612 0x29c4397826d0e8e)) (q (w 0x1c543af82430aa2 0x4f43d687a110f6 0x1fe439742438172 0x114c3d141238246) (w 0x25c07e89f10e8e 0x2cc01d8269022e 0x1b0404e8085015a 0x12342a883fb02b2)))) (q (q (q (w 0x90c0ab8123090a 0x1e8443d813d0f5a 0x15f201dc0b90e2a 0x2e619782510dce) (w 0x15240ae82e304f9 0x29da091ca4308be 0xc041f0413d8942 0x15a4197832904a2)) (q (w 0xb4c2a4873d0302 0xca40f980b88487 0x25641d486650ad6 0x199205cc2d30a92) (w 0x7ce2b685690e0e 0xcbc12888ab0af9 0x152412180b903e6 0xb4c246848508be))) (q (q (w 0x5744908a430246 0xec521845f027a 0x48e132820a8173 0xca09eca430075) (w 0x55c0ac86c10806 0x15b453680a3065e 0x12342a881390cca 0xec2a482d3027a)) (q (w 0x248405c87150dda 0x2141c1403b8076 0x2e650586d48147 0xebc5cb86e31349) (w 0x96412f832909b2 0x1c8a09cc4a1065e 0x4f6266803b0bca 0x7ce5538045086d))))) (q (q (q (q (w 0x1c244118831112a 0x18a45cb42438e16 0x90c171832f0652 0x1364371866b025a) (w 0x4f4250895b075e 0x57438d870d00f6 0x13542f288d8827b 0xec21d813d08be)) (q (w 0x1b7209ec15d099a 0x90e0bf81db132a 0x1fe2132c6e309b1 0x1cf40ae84d508be) (w 0x2b12136c00f1536 0xebc4db89bb04ca 0x1794136429f82ba 0x3c14f84cd0076))) (q (q (w 0x26dc3e6426d827a 0x225415781f2853f 0x11d43358ac30eaa 0x1f340ae800f08be) (w 0x2b0c1928bc683e7 0x3c3e6815d0cd6 0x3ac5128442858b 0x13f42c48085156e)) (q (w 0xfd41d883ad0d9a 0x7cc26d83f1058a 0x1ec2f286210e7a 0x127c25084cd0076) (w 0x2a6c0ae826d0936 0x7ce09e800f0a5e 0x4e2019c09b0065 0x225209cc15d05c6)))) (q (q (q (w 0x1d2409c87310fe2 0x1ee43d8813d025a 0x7cc266803b0bca 0x4f625082648273) (w 0x7ce1738259065d 0x9b62ec823d0abd 0x10fc22080530149 0xb163318444814b)) (q (w 0xc9624d846509a9 0xf0e26a845f07b9 0x5dc0658b9b0c41 0x17941a6825b1532) (w 0xec03d83c30942 0x4e60ae8139099a 0x4de09b813510b9 0x181c59d89d50c89))) (q (q (w 0xb4118820f0606 0x9fc19783290766 0x22cc171826f10ba 0x3c09c81cf04de) (w 0x1cc21d9c4d5083a 0x10fc2c487f909fa 0xe0c1c0833f06b2 0xf0e2e3853f0112)) (q (w 0x13641f881390766 0x17e21d9c4d508be 0x1404346873d030e 0x3bc2c48b1d0ff2) (w 0xcfc1ac8445087e 0x1ee404483830702 0xfc422f83b30bca 0x16d426c84d5075e)))))) (q (q (q (q (q (w 0x57420e800f0272 0x1d340e843b3825a 0x5dc49f41d18e92 0x3c0e882b111e2) (w 0xf8632e875483a3 0x13f40fc81870cb1 0x26bc4c781d111e2 0x746128800f09d6)) (q (w 0xf845bc81c316ad 0x8c418083a703a2 0xc9417187710652 0xecc09c807b0b6a) (w 0x7460ae83af09b2 0x98c2f2856b0afd 0x1d540ef895683f3 0x39c380847b03f2))) (q (q (w 0x1cf42f283c283bf 0x13541f8845f03be 0x5740e7883109b2 0x7461d9813903a2) (w 0x1dc419482311669 0x3c4dd895b05c6 0xebc26c8265136e 0x7e6073838e83bf)) (q (w 0x1ccc1ac84eb0589 0x1c9404485a10702 0x2b2a162c1cf0e62 0x1c0423d822d166a) (w 0x19ac31a82c501ce 0x26dc007895b0cde 0x13641f883af04ca 0x77c4dd81cf1062)))) (q (q (q (w 0x5740e881390766 0x10e43b2811a83a3 0x9961a68ade83bf 0xb1609c84d907e2) (w 0x8a0e8c15d03a2 0x6c0b9817503c6 0xcca0f1c01f002a 0x224477811d01ca)) (q (w 0x3b4377438f82ae 0x117c169827c81db 0x152453585e51242 0xe9e1fe8af084fb) (w 0xece13785e50df5 0xc1c181820f0c8d 0x11d4194827f072e 0xf0e137877105c6))) (q (q (w 0x8400e801713bd 0x32c1808aab0752 0x1794511885d0652 0xece1d9848505c6) (w 0x2cd431e83f51575 0xece0ae83b287c3 0x1fe41ac87f7025d 0x178c2ac85710702)) (q (w 0x171c16983290602 0xf9e2f285b513a2 0x1794123800b0301 0xad441c42478112) (w 0xe0c21782470daa 0x117c24284db07e2 0x288c526808907ce 0x126409c85e50b32))))) (q (q (q (q (w 0x5741d981d10942 0xc0c10783e0848f 0xca413f84db060e 0x9bc3b882e30786) (w 0x64c54843b382ba 0x46c07a80fb0d46 0x1cf431082b508f6 0x1f3438380890766)) (q (w 0x4e40e7807b048e 0x126c24f84a1001e 0x140c105424783a2 0xc84242845d0252) (w 0x167412a86d90016 0x126412385e51446 0x18fa1d9c13903a2 0xb8c35183290602))) (q (q (w 0x46c07280df0c42 0x22415880fd071e 0x128412383b30eaa 0x74609c807b03a2) (w 0x2a123c3f51579 0x123c1bf43b38bca 0x20f40448811069a 0x22cc584832e8787)) (q (w 0x2cbc169826f083a 0x135422f8a6b13a2 0xf9e2948511000e 0x272c1fec4850df5) (w 0x14a428880c10766 0x2cbc13785e51446 0x73c1f3849904fa 0xece28881d10272)))) (q (q (q (w 0x4bc242895f04c9 0x4e42da83b30ed6 0x74429485110ba2 0xc3a097c5e51446) (w 0x9bc4c8800b07fa 0x4e43a587330dea 0x2e2cc85e51446 0xece43681730785)) (q (w 0x2cba005c12f0015 0x4be2888673025a 0x1d541718ae31531 0x74409782c50942) (w 0x1c94096873c858b 0x1f0a162c00b058a 0x18e2096c74b025a 0x5dc32081e701da))) (q (q (w 0x9fc12883070606 0x220c171832f0652 0x1f343dc82c30112 0xf0e09c826f0d36) (w 0x29941b789cd0d4d 0x13541f8845f0702 0x1d54250808909b2 0x1c09c812d0786)) (q (w 0x4b21e1c2c50016 0x2c09c83c30766 0x23fc39943b3858a 0x2c1d987250e7a) (w 0xd3412d400b858a 0x1bc44da42c5832a 0x4e458c85e51446 0x4ba1d9c1d10a52)))))))) (q (q (q (q (q (q (w 0xecc0e88139058a 0x39c0df412f8016 0xb162f28a4c837f 0xb120dfc2b5037d) (w 0x4e2162c27b0b32 0x2c162812d037e 0x39c1a1400b825e 0x2e0ae800a825b)) (q (w 0xf7c1b9896b0039 0x22413289e906fe 0x99c0d1412f869a 0xcec0dfc9711326) (w 0x29940ef838301be 0x135426c845f07e2 0x3042ce86730942 0x744158838f0112))) (q (q (w 0x7e409c800b0532 0x2c09c82b10112 0x4ba0e8c1d10182 0x4e40e8812f8876) (w 0x187a005c00b0b42 0x1c5409cc74708a6 0x5b400587a30076 0xd7c09c41d19362)) (q (w 0x2c3d1803b0e2a 0x4e42448a3e8273 0x90a09cc1d10a92 0x6bc49983b505c6) (w 0x74603d817f1136 0x5dc17185250509 0x7443d0834d04b6 0x74600587150e5e)))) (q (q (q (w 0x2a9c49288bf0921 0xd7c0e882af01ce 0x26c409c800b0f46 0x7460b283f88273) (w 0x22408b81571455 0xc24563898b01d6 0xcbc0ee832883f3 0x261c0ab82e30382)) (q (w 0x29940ef811d0196 0x3f415886ed0112 0x259c08d41dd8016 0x7742a8808907f6) (w 0x7e43a382b101fa 0x15443fc41dd8016 0x39c23d82631382 0x77439786ed056a))) (q (q (w 0x6fc4c341dd8016 0x2243768a6503be 0x77418941bf8562 0x3d446741dd8016) (w 0x11ec08d89250176 0x1cbc07382b50112 0x2c30f86ed03f2 0x154421784c68177)) (q (w 0x9ec04481bf0236 0x2ec3a380fd0562 0x11ea0dfc00b03ba 0x6fc39780e7160e) (w 0x2ec3a382b101fa 0x4e400581dd0dda 0x181c0768a348177 0x6fe18182c10c82))))) (q (q (q (q (w 0xce205dc9b10175 0x101c00b41dd81be 0x4bc05d41df87f6 0x3940e240bb8272) (w 0x20c0b3811f023a 0x2ad2097c7550562 0x160c01d413984a2 0x4cc05d403b8016)) (q (w 0xe9a0e2c5d10016 0x10cc3608551010a 0x2742a841f982b2 0x58420980b30866) (w 0x94412f86c1010a 0xc2405d81f9065a 0x1c5401d81c501ce 0x1744099403b8016))) (q (q (w 0xec2d08746838b 0x27ca01dc00b0176 0x2c18941f9860a 0x2c3d685e50076) (w 0x71600580bb038a 0x2ec00586ed0259 0xc9a005c1c50076 0x26c4005403b8616)) (q (w 0x2ee16988fa8017 0x1c2a005c8090015 0x9fa096c7230612 0x18cc0c3863d05aa) (w 0x3bc16181b7165a 0x9bc44c8955054a 0x7160408648836f 0x96e3cb85a30e99)))) (q (q (q (w 0x147a162c15f11e5 0xc4e29b85350a5a 0x2ce219cc873084d 0x7f41cc84070ade) (w 0xd7e2a6819c8687 0x1eaa1c7c1a716e1 0x120427043a78bea 0x12f414e43b38966)) (q (w 0x29e01680a6853b 0x1eac3c687410f6d 0xf3c2c4843e8787 0x9a410543df946e) (w 0x2740a68b0f059e 0x59c1ff88e90e0a 0xb3e2418a72829b 0x1cb21f3c159174d))) (q (q (w 0x1a7a1fec72b00f6 0x251a201c00b00f6 0x2ea42ed441d896a 0x27ac03d8a18886f) (w 0x110625782ce887b 0xbf223dc0850d69 0x38607a80e1024a 0x8a092c2570ced)) (q (w 0x574197886104be 0x8a12bc0ff05a6 0x95c0ab816111e6 0x95e34b86a505a6) (w 0x123e3a2807b0e85 0xe1a167c4b3059d 0x2c3c0449185c6 0x167c37444c780f6)))))) (q (q (q (q (q (w 0x1cb400583fc89fb 0x9bc17281da8a4b 0xb1e163863c8a9b 0x15461b088810cc2) (w 0x5ec499821303a5 0xa9c13a863c82f7 0x15442b089a70d26 0x2fc5c945518012)) (q (w 0x26ac15482a3009e 0x2fe0d6889708e6 0x81c0b981ff1711 0x7c2cb86a68abf) (w 0x1c0a2b5c01b002a 0x22242f786970a9a 0x6c00a801f0b4e 0xaec5ae86968a9b))) (q (q (w 0x6c00a801f0a9a 0x1ec338454d8612 0x6c15c82950abe 0x157e2ca86e902e6) (w 0x1ab4383854d0ad5 0x7c00a801b0abe 0x15ae172888a8a9b 0x1bfa2a6c5910a99)) (q (w 0x1bfc2a686f50b26 0x164406287068a9b 0x14fc2a4870305ca 0x5cc2a686f10a12) (w 0x6c37f855f0d5a 0x1a9a2a6c01f002a 0x1a8a2afc3090b42 0x1fec25445718b36)))) (q (q (q (w 0x160e18487e28953 0x6c00a801f0abd 0x13b649e84ec8abf 0x1bd4276855f0225) (w 0x1c0c20184fc8227 0x5400f85590226 0x21da089c6f50036 0xc9c2dd8b530a82)) (q (w 0x129c252886d0d32 0x243ec869f05d6 0x13b437c86df02e6 0x1c0c2d486f50abe) (w 0x5400f801b0806 0x9445c386ac89db 0x22444481e7056a 0x100c381817502e6))) (q (q (w 0x13f600a801f0036 0x3ac2afc0cb0ffd 0x180c465883b0dda 0x1434372833f06ea) (w 0x1a5c29786f110da 0x1ba40b984ed09fa 0x5400f801b0b3e 0x1a9c29383590dea)) (q (w 0x6c00a801f0b42 0x16fa1bac6f502ea 0x1a8a276c43908be 0x1bd408983750b32) (w 0x44e00d8015003e 0x5cc0ff82fd052d 0x7c00d8403040e 0x76c3564375802a))))) (q (q (q (w 0x1a5c2de858706ea 0x174c21c808908be 0x21b434c82eb0876 0x1c0c089851102e6) (w 0x5400f801b0806 0xcbc0ac80228873 0x2240f3825104d6 0xdd435681db0da2)) (q (w 0x100c38182eb02ea 0x7c0b9886d0d32 0x22220bac01b002a 0x9bc36886a70562) (w 0x6c00a801f02fe 0xdd43fc86d486eb 0x5d42c385bd08be 0x13ac21c833f0a02))) (w 0x21b417586990182 0x1c0c089851102e6 0x6c00a801f0806 0x183))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,66527433515093),(5,139102516093015),(6,4686035998007800537120),(7,67),(8,1805979735667294212),(11,119860593524869),(12,8302021209458690121872),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,391858251249393671),(21,16912310364),(25,936860884424458385),(28,108314244595845),(29,69823015288879),(33,7342691439533838475398),(38,14942159958721828036612),(43,46733271162933),(50,101166278246535),(56,9740317738225044078596),(57,12349218951),(58,1067443828376248418),(61,16979255381),(69,3394583748518380445701),(71,114905475432540),(79,136349576364152),(81,13960249489),(82,262474119405294048980687765580),(83,262473513614020486333089488917),(84,14430101639),(85,52292129844532700460974216),(88,6510329941),(92,103366442377268),(93,12684894270),(95,1349336659091540145284924876972799051866382340),(96,959356340760682583),(97,101165808377992),(98,69827377856572),(99,69827176546359),(109,1013427027905642644),(112,9298118383786240868499),(116,959367887847760005),(118,14647106643980540108804),(120,110621398517228526578942012),(132,13289160849),(133,1117010915222388856),(137,10939736166),(144,125909182636167),(145,837766849014022289),(146,262470492148165809932798926895),(149,123707407655048),(150,1144014372185038888),(151,76775091539721760986349622),(152,139103590686896),(153,9372085527155850346583),(155,51130982113313),(156,97315302375479),(157,120410818699412),(158,572010484829118496),(159,15101116585),(162,7674638251220450508936),(166,68010268640025811493200008),(170,3173137230899041058820),(180,1139540462861156384),(181,1153051260939264175),(182,1035953269896061033),(183,262473816140686350512724017158),(184,2150158273189152981948456065581074),(189,3837386693621563334694),(192,981897982156111924),(196,722988418740655753939327975428),(197,10773348923201055662084),(198,77380661429847974045417676),(206,810742502202318980),(207,1026915284316102788),(208,1026919682362613892),(209,1026919682631049348),(212,144297005627753958997277645950011090026500),(213,3837386693624248025165),(215,4464575992130506661895),(218,15100993705),(219,17614340000019892293831591029203386408),(220,140202765713462),(222,1117016417612955768),(223,144296839149656701945826493130459018575876),(226,117110337618053),(227,819750800968704134),(228,981897982156013608),(229,1135026966690889852),(230,1035927981531652230),(232,123709823770769),(237,454896551270432809),(238,76774648619694612699709566),(239,14631444613),(240,68726725238869),(241,828759099802148880),(247,8389492795),(248,3689691126247949647876),(249,3020234784),(252,8523309088),(253,6510051376),(256,16912982196),(257,463918595878346759),(258,1135030815786934396),(260,98967322140813),(261,102266259734690),(264,32040371606481295364235305),(271,1035950524204638342),(272,140753461969069),(276,9445872497404113436834),(283,30239925592079),(285,120960574922900),(289,257522056647699677509469937670),(291,53331481591825),(294,101167217770629),(298,140754602934447),(299,467992115195191403376968212566),(301,7181353014),(304,69827176136751),(306,125908377272489),(310,110621398517228527652814911),(316,1148554259388268664),(318,1148557008569114656),(334,1013430876330262673),(335,17046528094),(336,9335083926778918805640),(352,1819512527802261548),(353,55528894382125),(354,53330340814865),(355,973052911028459847600014983206),(356,139103590686940),(359,140754468741339),(365,1031427681043259561),(367,8389361723),(374,105015642783906),(380,127006747459719),(381,69827377741879),(383,572025878663061559),(391,1035947774888738918),(392,1076417492459233350),(393,544994385696464934),(395,9408979010358152175778),(397,262474119626695511910847709250),(398,29140078297108),(399,9335047913926496157736),(400,981897982156128310),(402,53332421566496),(408,80273342496835),(409,10134519862),(410,15053115172981817532478),(412,414377898989232148),(413,887298196832829572),(414,896305396087570564),(417,1144040762948034725),(418,1459212463857246212),(419,1459221259950268420),(420,14295867528),(427,1067478470241157318),(430,3837386691974577709063),(431,8744788114220317450372),(432,1468220762757849094),(433,1026937277165666436),(441,1035945575865442438),(442,734142268155781157),(443,125906229469331),(451,6510067772),(453,123154966773793),(454,110016861721360227189096492),(455,2150098843603716459575852614696964),(456,123707407368328),(457,15101255815),(459,15053020595190753755202),(461,923326993851793540),(462,138553499295956),(463,932334193106534532),(465,25994340339658275512434692),(466,986377388634980484),(467,1157563659410440288),(468,119860593524899),(471,53332622811168),(473,1013430326977495200),(475,127008626425952),(477,1026937276561686660),(479,14295867540),(480,1148556458747240655),(481,9297771570875368996948),(491,38387453479846891496267846),(493,968383332164452484),(494,15369732309),(495,3837386685927398170694),(496,144295842289544234804933075910179972022312),(497,9445877009802451091630),(498,1153060607928729652),(499,3557105681),(500,569517103277352646072343863432),(502,17181909173),(508,123709823770784),(510,1139528367697461300),(513,9334710100518767632471),(514,69827377741871),(524,53332421550148),(526,1153045214430683343),(527,14757800630218742456338),(539,4685968447862754230310),(542,9335034403677772824780),(544,1153060607929049303),(551,382836208453361669),(553,4685941425714160394281),(554,17181712606),(557,906210194384796718875747663942),(560,990909029164556421),(561,563003285842878496),(564,3837314625581896466439),(569,468430992672546863),(572,2535563671855448907461402672087084),(573,98965240840208),(583,1139528367697477686),(584,6510067765),(587,515044718053547161498277707908),(590,122408425186410819356295234),(596,262472306053458114634320543810),(597,68725181661252),(598,311992929939422362203222278210),(611,1139533859148005463),(613,139653479907382),(616,999908529421893767),(626,1139518469944672308),(630,7859195762299483553852),(632,15369609380),(633,4501496501875354517541),(634,9371981909726180876393),(635,4021863141561068118101),(636,6641377364520427208759),(641,140754468700333),(642,9445746390018014355616),(645,129757741392005),(649,9408979014205906002082),(651,69822142816288),(657,9335065932723052249140),(658,1139528365549494324),(664,140200551743650),(669,572025877991931983),(670,122060556427451),(674,32947139744644019507281964),(675,1639378441399271468),(678,1335416),(680,6328060360181297961070076001270360651977022056877330660638724),(681,16980418765),(682,9335083933375921455236),(683,9445868003702574022860),(687,123705125568533),(688,1648386740299874350),(693,68723168157732),(695,1144045712428351662),(696,968354193227153534),(697,9482747976100154253448),(700,136904231075936),(705,69826370789398),(727,8389304373),(728,69825297096763),(729,138548599619708),(731,37782953708079925550268453),(736,9482765990501347401810),(743,12349341831),(745,1035945575193837702),(746,139648111247486),(752,38387453524891684802445374),(760,9335174021313266614324),(765,53332018872340),(766,1769950938648330244),(767,572025878663045173),(768,1787965337157812228),(769,572010484829167686),(770,1751958533056086060),(771,1823994134176776196),(772,3318039),(773,1842008532686258180),(774,468429892288651341),(775,16980386014),(776,3350793),(777,47834460618805),(778,2028404387190916764624879892971526),(779,140754468773981),(780,8389402686),(782,3252503),(783,141304223744096),(784,1143996227424780340),(785,3350807),(786,1035927981732978822),(789,3252517),(790,123706400710796),(791,633902377325937933076073472041),(792,16912310325),(794,3252519),(795,69520023849408354581545094),(797,8191286718314249896081),(798,1769972931565568044),(799,104465886945415),(800,1783483730447679532),(801,1157548810567663656),(802,1819512527466643500),(803,1842030525603495980),(805,14352044320389790793794),(807,14794766178158820032578),(808,1819512527668027438),(809,38085074311363111413989420),(810,53330475032593),(813,3318085),(814,140199947190326),(815,1135006070466060309),(817,727940178971584252433408524311),(818,1139514621721690274),(819,3318087),(821,14942340130748496445506),(822,1157564204535513140),(823,14610298737421724516418),(824,99515802632276),(825,9371981942711529709673),(826,16711950505),(827,32039854998555396720312336),(828,3318097),(829,68008718973901035385815056),(830,563000534983155748),(831,37782953708079374922121269),(832,1148541615004549255),(833,1153061707440578750),(835,67623992074276),(836,9445872478711744676002),(837,80273342496875),(839,69218234859624297375694901),(840,8043748802220791185540),(842,1652857348336697348),(843,756685010740740136),(844,1026900988382969956),(847,954843394345042004),(848,1134987379439861884),(849,1143994578694602878),(850,963850593599782998),(851,819735405523927094),(852,1035908187637710950),(853,1008886589873487968),(854,810728206269186100),(855,262474421489161483201370275844),(856,15503843494),(860,101166412464278),(861,8449491581454282096700),(867,6510256181),(871,77078356052834191414673556),(873,66498778860209895488528425),(875,123706400751764),(877,17614360195764928077432756408097587204),(880,15503990919),(885,139103322087600),(889,140752589668497),(891,544992186539229222),(894,544996034964398118),(903,9335065932723455115348),(910,9150404785519160893462),(916,2150098844208105591415721020260358),(923,99517144940692),(927,15101100168),(928,125909182619784),(935,68725584339004),(940,828755251309977736),(942,1117012568181407864),(944,15369773189),(947,846777347407683732),(949,8486529193585601749044),(950,279256165937225769),(951,9335169515514951745656),(952,3557163040),(954,1116972980930379896),(956,314468809833471633322033012780),(958,959359089606967336),(964,31435797989182994966487072),(972,68727664844845),(979,9335169517714511872120),(985,9298167939327208292548),(990,860289795288826018),(997,212945636320753039272520499204),(999,32040223973969267557703684),(1004,69827377741886),(1005,51682885672982),(1006,68726255427661),(1007,69825297276990),(1008,3837386676579804168214),(1010,1013432525396541492),(1011,34088551882774),(1012,572013781216305193),(1013,116558367064148),(1014,123709488226454),(1015,14295400581),(1016,14295670917),(1017,14315123785353289572356),(1018,123707407384712),(1019,495453140528439366),(1020,14765695157),(1022,101712879058984),(1024,118209580613684),(1025,98964502921268),(1026,7932847631706153353351),(1027,16980418756),(1029,8522967772538641825847),(1030,14765695181),(1031,34088820334630),(1032,15369674899),(1033,69827176415287),(1034,486445391383273513),(1035,8486529217774857560160),(1036,32040223973969267557703701),(1037,14899929286),(1038,140752589652128),(1039,30240126828564),(1040,16711139414),(1042,1116974629257904180),(1043,262470492037476332793191841836),(1044,959370087072440467),(1045,1153060607928631336),(1046,17282012711237326575327518455906025508),(1047,963872030854643752),(1048,101708449873960),(1049,136903493329060),(1050,1121497474365390900),(1051,1153060607593390268),(1053,47834460618772),(1055,9408852891972372971662),(1056,123709488152726),(1057,69825498669118),(1058,1153060608801546448),(1059,9445872500154973159629),(1060,140754602959056),(1061,1144045712428294318),(1062,1153052360450875589),(1065,10134519894),(1066,14429905059),(1067,314470321470415540720478142508),(1068,1769987775509184518),(1069,69827377766453),(1070,32989040254996),(1071,454896551270359060),(1072,87970997764241),(1073,69827377725500),(1074,1121512867863625780),(1075,136901613240372),(1076,69822679760934),(1077,13758922888),(1078,15369674916),(1079,68723033915428),(1080,68725651243059),(1082,15369412741),(1083,13540387581146570522690),(1084,274854729019115366590001463342),(1086,1000287592003346619396503273478),(1087,97315302334496),(1089,55528894382085),(1090,9371972902526926135401),(1091,117111142457365),(1092,12349415587),(1093,32989040255012),(1094,8412526037911579992116),(1095,554002134774620196),(1096,572010484829143110),(1097,53332488618001),(1100,34088551882790),(1102,222108462850094),(1103,1139547610291798184),(1104,69827377856604),(1105,69822679785510),(1107,32989308690452),(1108,9445804936808337743964),(1109,114905475416096),(1110,83017289097254),(1111,101165808402567),(1112,563017029335531597),(1114,4612172464368527114300),(1115,468396903785209861),(1116,563000536661000252),(1117,141303955308668),(1118,53332018757652),(1119,101167217877140),(1120,69825297104947),(1121,572008833883758630),(1122,53332153114644),(1123,53332622876704),(1124,8389607521),(1125,47834460635158),(1126,30240126844950),(1128,572010485164728352),(1129,68727664902197),(1130,563000534983155732),(1131,121504424476732),(1133,9335047913926496256052),(1134,1153061706232332450),(1135,936841641964216462),(1136,1139547610896007344),(1137,17181909161),(1138,101165137272968),(1139,1035929079432134672),(1141,9371900798748634554406),(1142,563017030140862524),(1144,544994935452770340),(1146,67626274054214),(1147,1013430876867526816),(1148,959367887847751827),(1150,68727664713788),(1151,1040401339421220919),(1152,68725315903508),(1153,100616052572296),(1154,68725181661237),(1155,69827377668156),(1156,824247802385203332),(1157,12282134673),(1158,69827377422384),(1159,1153045214430601376),(1160,571987392802971689),(1161,77380586971763854862098473),(1162,1153061707440578720),(1163,1153045214095081632),(1164,1153045214095073440),(1165,101165808402565),(1166,16711950520),(1167,468400752277233669),(1168,140754468774076),(1169,81922005573714),(1170,14295793845),(1171,1013430327111630998),(1172,68726725189692),(1173,125906363785349),(1175,495452590638030889),(1178,15101116552),(1179,139103322153108),(1180,1876173),(1181,117107921592453),(1182,69827377872958),(1184,138550679412790),(1185,138553900974141),(1186,125355601207437),(1188,121502545199136),(1189,69825297080375),(1190,103366442524805),(1191,465521072037195040879723323460),(1192,68725181653069),(1193,1026937276561793160),(1194,47832917008403),(1195,1026921882258161812),(1196,1144034165945630846),(1197,69825498669088),(1198,572010485097603104),(1200,3837386691973973729321),(1201,3837386693623241170985),(1202,8301967182757513920662),(1204,140754468577468),(1205,16980287693),(1206,1117015317564457080),(1207,69822679752751),(1209,2150175606465544500002193808932908),(1210,1116972980796063751),(1211,14942159966418610733060),(1212,1035953266741813289),(1213,14899929223),(1214,16912310332),(1215,8389484636),(1216,101167351988359),(1217,118211393142934),(1218,68725651243067),(1219,1008923424519667808),(1220,1062975418221863080),(1221,9999671349),(1222,37480722203628425615786028),(1228,4685941425713019543593),(1229,30239858483222),(1230,1135008823070654518),(1231,139103322153120),(1232,68725651152941),(1233,136901010202788),(1235,468430992672219143),(1237,4464575966839121977352),(1239,3837386691975785865248),(1240,16980386005),(1241,486445941273698372),(1244,69825297104955),(1245,8523595835),(1246,33551602663459632861003820),(1247,454896551404675113),(1249,468430992873545735),(1251,69827377455136),(1252,123707407655060),(1253,1026940575633997924),(1255,414377900465856589),(1256,140204712886460),(1257,64985297399504620505980966),(1259,1157564204669730870),(1260,1135030266031153300),(1261,13960265863),(1262,140204712566957),(1265,55528894382121),(1267,1819512527466668073),(1268,139102919499972),(1269,981902380337037398),(1270,68725651497020),(1271,563005484933161020),(1274,2576128491365168170659189658861612),(1275,50583642480708),(1276,9150553446643296927864),(1277,468430992873914404),(1279,463926292258414633),(1280,122060219670551),(1281,127008023117960),(1282,468430991934283783),(1283,436895898266763281),(1284,68725987065888),(1286,9297978721614351212598),(1287,8523849825),(1288,8389115936),(1289,127008492937366),(1290,69825498415159),(1291,13288743047),(1292,981901280825409620),(1293,117111143178387),(1294,3837386668332997222436),(1295,69827377872990),(1296,138550747054204),(1297,140754468643021),(1299,68722698330144),(1300,4021863141561068068946),(1301,4161183776),(1302,1468220762757849127),(1303,4021840609817492029444),(1304,269901155104287026273338302525),(1305,56628540227631),(1306,463901001544548359),(1308,7674638256168252850309),(1309,130300517253180),(1310,140752589545632),(1312,122601385640006),(1313,140754468774108),(1314,17114800312),(1315,74961592161380917283340408),(1316,463901001746030614),(1317,1153061707238989887),(1319,107761266991175),(1320,138546921832502),(1321,6510067760),(1322,8412544059460069523588),(1324,15369412781),(1325,68725651120160),(1326,140752589668512),(1327,52232909922324),(1329,17614360195764021198591594200123359236),(1330,14765695109),(1332,8523849813),(1335,1121520017173348560),(1337,140752589668572),(1338,14832099453),(1340,69825498636373),(1341,9150404814658904178836),(1342,118479379365666524575940649),(1345,16980418724),(1346,1144032512986611838),(1347,1062975418221822120),(1349,3557179412),(1350,3691421716),(1351,68723168157716),(1353,1013431976714698897),(1354,727940178971584252433408524294),(1355,68726725247029),(1356,15369674900),(1358,17114603728),(1359,5704687666),(1360,5704704053),(1361,69823015346208),(1362,101166412382356),(1363,117110337872036),(1364,1153061708313141438),(1365,140754602811582),(1366,123709958095008),(1368,828755250236260497),(1369,17181712591),(1370,69823015346224),(1371,10067542161),(1372,69822679760918),(1375,15101100201),(1376,68723637919776),(1377,1819512527265275936),(1379,69822679785494),(1380,563003285440069692),(1382,959374476796403762),(1383,15839568085),(1385,4685936918815998140457),(1391,13960249513),(1392,4026925073),(1393,81917643251765),(1394,81922005327925),(1395,125908511531215),(1397,6509994032),(1398,563017029805056045),(1399,828750302433935505),(1402,15101239501),(1403,563000534513369133),(1404,391858251249369095),(1406,828744804741554312),(1407,1008926177124515936),(1409,121504558719036),(1414,47832447107091),(1416,139104932864184),(1418,14315123789751604518916),(1419,968375087102427283),(1421,123155436830816),(1423,10256777048639016419346),(1424,122060220211335),(1425,69826371084375),(1429,1157562007659970644),(1431,8486529194685113376822),(1432,1135008822265348150),(1434,2150158271677774314969489413120046),(1437,2028404386586195586886435954900998),(1438,262460819745340580137078677510),(1443,8389402718),(1444,1153060608197394608),(1445,454892702778335252),(1446,100617394569268),(1450,68725181481013),(1453,12281954406),(1456,3837377684775725506565),(1458,959367886438203525),(1459,15089936610131060293671),(1461,121502545084448),(1462,8389484597),(1466,64984448745712030623129641),(1467,4161142801),(1469,1842030525804879918),(1473,16980582584),(1474,16980582569),(1475,572025875844210736),(1477,13960265873),(1478,1035945575865442471),(1479,8302034746646522224765),(1482,262474118076930293647676858374),(1483,1819524075560099884),(1484,563017029469773901),(1485,3557064724),(1486,1652879341253935148),(1488,7181320242),(1489,15089679871965743341574),(1490,55528894308372),(1498,29140078370836),(1499,123157584265312),(1500,16980386012),(1503,123157584068704),(1504,123153758814262),(1505,1134987379641188476),(1508,15101116612),(1513,140202765762656),(1520,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222415a89050d59 0x105c004852d0da2 0x1c0c08980c10dca 0x6c00a801f0806) (w 0x1b4404485d28183 0x2441d852d067e 0x32c21d85110036 0xa041ba828482eb)) (q (w 0x19c443686ad0d32 0x32c0ba869f05d6 0x1c0c08981730182 0x6c00a801f0806) (w 0x5cc15a8aa68183 0x306060854c82eb 0xdd619f84fb09d9 0x107c008835d0c9d))) (q (q (w 0x1b7c2db844d017a 0x15c2008c4eb0df2 0x22d42a0801110c6 0x9bc445818706ea) (w 0x1a9429482eb0d3e 0x4600d801f002a 0x440c3c5a30d4d 0x6c00f80150d4a)) (q (w 0x217442a86a68023 0xd7600d8015003e 0xbac1ae80cb0021 0x6c00f80150d4a) (w 0xd9442989828023 0x25ac21984850752 0x5400f801b0d4a 0xdd4065835c86eb)))) (q (q (q (w 0x44c008870305c6 0x7c00a86a50d3e 0x21b437840118036 0x7c34f81730022) (w 0xbf2008c01b002a 0xa5c12b86ed0912 0x1b5433887f902ea 0x5cc0ff869f0022)) (q (w 0x6c00a801f040e 0x5d629689988023 0x12e422383590ae2 0x6c08986a701fe) (w 0x15c20ffc015003e 0x1bb40ae83290612 0x6c00a86a703fe 0x1a5c0ffc2d3003e))) (q (q (w 0x5cc14b8295056a 0x1b542a680c10d4a 0x81e00f801b002a 0x7c12bc59b0d49) (w 0x5d217ec01b002a 0xd760d6830913a6 0x4341ae82fd0d45 0x1a9408981ff0172)) (q (w 0x7c00d80150d4e 0x9440ac81e2821b 0x1c1c1848ab50652 0xad405c82d305fa) (w 0x1b54353810d0da2 0x81c00a801f0036 0x1a9442a854d0182 0x6c00f80150182))))) (q (q (q (q (w 0x542d186a48173 0x2482086c01b003e 0x156c25441138bca 0x34406c87ca83c7) (w 0xf4c41341ff84de 0x1a9c5508010840f 0x153406080b9021a 0x4600d8015003e)) (q (w 0x21b200ac41b084d 0x121c487401b82e6 0x147c516851c803f 0x30624084e28173) (w 0xcb2086c0ff1081 0x39421a41738582 0x37407186a485fb 0xdd6073829286bb))) (q (q (w 0xea603b807f0d49 0x25621e9c87103b5 0x10d2205c4010816 0xae452a841f808a) (w 0x175455244399532 0x10e40c982b9089b 0x1f4c39e878f0c42 0x12a624f866a8873)) (q (w 0x7f410d822707c5 0x1186022846087c7 0x2b3a20fc0e5083d 0x107c0d0819d044e) (w 0x77408c44ed84f6 0x47a0eec5d5023a 0x58c0ee80e5006e 0x10d402285d483bb)))) (q (q (q (w 0x97416044fb8236 0x13ec0658b9a89fb 0x1f4c04482bb02ee 0x49c22e44ed89da) (w 0x1e3c276843889f7 0x207c2d187548873 0x2a6406581770c42 0x27ec3e144ed8f1e)) (q (w 0x684492833f0b3e 0x13b444287b902ee 0x1e3c20f878f0872 0x1f0c33989fa8343) (w 0xcfc3dc81770b3e 0x19ca20fc43909da 0x17dc1f1454d8b3e 0x16943518a1b0346))) (q (q (w 0x196c328867c87c7 0x11841a2873d08be 0x8e41f180250326 0x13fc29087f7076a) (w 0x13ac4f487d50a02 0xdb420387c312b2 0x1cfc1ac836506d6 0x1f34044837f0706)) (q (w 0x107c2a687b902ee 0x1e3c21c84ed0342 0x864109832e8343 0xf8e34a8560868b) (w 0x136c26a83cf07ed 0x1d9c07086a287ef 0x1cf4310818f0326 0x1e3c0d0879f0016)))))) (q (q (q (q (q (w 0xd142dd40e18872 0x21bc13885870ca6 0x8c40bb87cd01c2 0xc043aa863f065e) (w 0x1e7c00587d50652 0xbac21c878f0342 0x1e7c3c7800b0faa 0x1132070c4390342)) (q (w 0x1cf431082b50326 0x2c3ea81770ad6 0x10e43c781a10f3e 0x1e435140e181c2) (w 0x107e40887610e82 0x1b340b380850169 0x2514197825104be 0x107e391840f083e))) (q (q (w 0x136c24f83b10ced 0x97c2d585bf168e 0x1eb423b832f0b7a 0x1c8c3bd87cd083e) (w 0x107e00587d505d6 0x107a226c56b0e79 0x1e3c0d0879f01c2 0xad422640e18872)) (q (w 0x86c01e8096883f 0x102c04e80b3015a 0xf6243848112b2 0x8240ce80990155) (w 0x45c06f80e70d46 0x21401e84610baa 0x5640ae86cd0f5a 0xf607081570f1e)))) (q (q (q (w 0x1eb4097841f03b9 0x5dc0ac815d0d9a 0x38401e800b0faa 0x6843cf84390f1e) (w 0x25e1758ae0807b 0x29ba055c617084d 0xd3c17e40ad87fe 0x4be1758aa281c3)) (q (w 0x136a0d0c0850e7d 0x19120eec46f12a2 0x5a17ec517093a 0x36a205c69106ca) (w 0x12040c040db86a6 0x20d417d886686a7 0x212439d84990e7a 0x133420785f109ce))) (q (q (w 0x1ab220fc5f502c6 0x1136081843981f2 0x6041fd887f11c1 0x2a8c16985cb090a) (w 0x25ac497855902ba 0x1cbc2f785910e7a 0x10ec39d83fd083e 0x1cb439885a50ffa)) (q (w 0x1cec3998595113e 0x1cec5c1859310ce 0xff45c2873a87fb 0x177c267832c87fb) (w 0x148c487818088c3 0xd4a267c4411232 0xf74573835395ea 0xf72276c59f0ed6))))) (q (q (q (q (w 0x104c35a815b16d6 0x14b4384826507e2 0x1daa132c59f0e66 0x1cba132c2650b3e) (w 0x1ad2132c26509da 0x1cbc1f884131126 0x1c92276c40f08be 0x16442cb873d05fe)) (q (w 0x126440d450187fa 0x16de4d38a348a9b 0x206a2e3c47109b5 0x167c29245d98982) (w 0x178e2da83fd0e72 0xe041dd85d903bd 0xdac44682650112 0xff439c876b0a4a))) (q (q (w 0x13b452141df8b6a 0x17660ef85490b02 0x104c35a815f0b8d 0x77c098872f07e2) (w 0x1ce429282650e56 0x13ea2e3c5b507fa 0x177c2c284990b82 0xcec4188309018e)) (q (w 0x2b7c22681eb100a 0x93c2ac86d50112 0x1ccc29687090a16 0xe842f1856f0496) (w 0x1cf42a485c70af6 0x99439585d90bca 0xff439c81df0a4a 0x168c292424b8b6a)))) (q (q (q (w 0x93e2da83fd0e72 0x15642c180eb088d 0x6041f586d50816 0x15242e3857b0496) (w 0x17642f2873d0e4a 0xff439c81df0a4a 0x77c2a9824f0b6a 0x130426281808497)) (q (w 0x13bc1a884e484cb 0x57c196435183be 0x1cbc336844089cb 0x16d41fe87390a4a) (w 0xc2413e873c89f7 0x13960af872509ca 0xfac3f68b210871 0x1b5420581810702))) (q (q (w 0xb242bb848b081e 0x1cbc33684fb081e 0x14940ef854906a2 0xd462da83fd0e72) (w 0x1ad41a885a309c9 0x92c128898904d6 0x1ce429281df0a92 0x148a0efc5b507fa)) (q (w 0x1ce429282c90fda 0x1cba125c5b507fa 0x1ad42d1824b09ca 0x1494285826b089a) (w 0x15242da83fd0e72 0x2b9c46d424b84a2 0xff439c852507ba 0x92c4c443518b6a))))))) (q (q (q (q (q (q (w 0x15240b4424b8a92 0xfae2c485c082d3 0x2e402a8ba30cd1 0x175c1f5851d0a3e) (w 0x136c26a8581079e 0x77c21d845f09da 0x92c098872f0a92 0x1ccc0e783510e56)) (q (w 0xff439c85250b3e 0x2e62a485cd0b6a 0x74c322891f0099 0x83420d842d03b2) (w 0x2a1c2e0833f02ee 0x1cd439385070a12 0x5a4490845f0e12 0xafc184830b0172))) (q (q (w 0x9f419682d30e7a 0x1cbc0ef8549065e 0xd44395824b0262 0x4c40ae872e809b) (w 0x273c59a40b98496 0x212c28e822d0b12 0xdac2bd87330ab2 0x128c2a683f106b2)) (q (w 0x11c40fc88c709b6 0x77c4ae87350e4e 0xff439c85250e7a 0x2e4026827d0b6a) (w 0x1cac12581310e5e 0x2ada026c54906a2 0x99422340b981fe 0x37c356416981fe)))) (q (q (q (w 0x1c9c123849c83b3 0x137a0fcc1590e6a 0x1cbc336840f0a46 0xca40fc889c841b) (w 0x1264106815b0e6a 0x1ccc2ae85d706ca 0xff439c852506d6 0x10c22e41f98b6a)) (q (w 0x25ac218840b0087 0x14941b686d50e56 0x8b62da83fd0e72 0x1ce429281f91001) (w 0x77c3fb85b507fa 0x1ccc1ac804d0e62 0xff439c852506d6 0x8b421941f98b6a))) (q (q (w 0x231c26a872b08be 0x14941b2820d02b6 0x8362da83fd0e72 0x1cbc395815b118d) (w 0x83413284b912d6 0xff439c852503f2 0x1c920fcc6b50b6a 0x1cf43848999049e)) (q (w 0x1ccc0ef83590b36 0xff439c852506d6 0x1d40f3420d8b6a 0x83413580870af6) (w 0x1fdc2908559034a 0x1ccc275835903be 0xff439c852506d6 0x104c02687310b6a))))) (q (q (q (q (w 0x19b41f2404d83f2 0x2c439540758e5e 0x1342a6807512d6 0x16d41fe87390a4a) (w 0x1340b4852480eb 0x1d42da83fd0e72 0x1d613685dc809b 0x21e22880bd02e1)) (q (w 0x25a05ec0e51275 0x1cec384816984be 0x5c623d804d0112 0x77e21d85d11005) (w 0x126402682fb0e75 0x7e60ef873d0e4a 0xc9c0ac82510cf5 0x2324175872f0652))) (q (q (w 0x58c249420d80c6 0x45c1df84330276 0x299209dc0df0192 0x83409d86ad14ea) (w 0x4ee18485b50b52 0x5c409d804d0e75 0x111c0ef873d0e4a 0x4ee2d180ff03f2)) (q (w 0x288a021c0430861 0xc2432a41718bca 0x7e61e683de83bf 0x836165821d0f79) (w 0x1d42d8823d1739 0x16a42528b230fb2 0x20c15d875880eb 0x10fc2c48662843b)))) (q (q (q (w 0x12cc0e5422d888a 0xbdc14b423d87f2 0x2439642478332 0x1e6a125c72b0e72) (w 0xf22127c78b00f6 0x112c43c42098412 0x17742ed823307b2 0xee42da897d064e)) (q (w 0xb9443185a911a6 0x120424381c884cb 0xb2e0b183b284db 0xd4619e833b06fd) (w 0x209a1e4c25f15c1 0x16fc118c2310762 0x296c16f832f0652 0xf7e2c388688763))) (q (q (w 0x16ec07883b910ed 0x16f422585a910c6 0x24f43ec83d90b52 0xdc61b8810c81e3) (w 0xba419382130b75 0x1204243875c8427 0x18412481c687cb 0x18629383ef0b42)) (q (w 0x26f21f5c4890e1d 0x14ac0bd43fd8a6a 0x53625e814c82f7 0x842092c1f70249) (w 0x49459a41f78a56 0x7fe00781fe824b 0x1d12108c97f0761 0x1eda1d8c79f156a)))))) (q (q (q (q (q (w 0x1d3221cc7c10a52 0x10fe29c853709f2 0xcfc211868f152d 0x3ac36b442385ca) (w 0xcfc41d88cb0196 0x111609f8abf06b2 0x8262a5820909e1 0x1094213897f1031)) (q (w 0x12aa23dc47d08a3 0x14fc28344e5882e 0x144405281e109db 0x141a27cc4170a76) (w 0x1f3c012850d06be 0x139419f84f9094a 0x16a45cc844509de 0x105c29d85a1087e))) (q (q (w 0x8f611e84e086bf 0xcfc03d86130e75 0x8240b1823c887f 0x10fc32f842708be) (w 0x103c20b807b06be 0x97c5bb4209888a 0x1b2c1afc309047b 0x1a8406e80f5156e)) (q (w 0x182213c07b0dc2 0x103c2b284bd06ce 0x1c84213875280c3 0x21d42d0844500f6) (w 0xa7c05242098412 0x16a45cc847a814b 0x1d214fc4170a76 0xe543a781e10432)))) (q (q (q (w 0x105c104853b053e 0x27da03ac51109de 0x119c3a781e11462 0x2562104c4170712) (w 0x1d422280610b32 0x2adc00c40619272 0x1cf406e85d502c6 0x1d8437086a3120a)) (q (w 0x166403d87d5082e 0x12aa030c07500c2 0x1f5403acabf067e 0x105c03d800909ea) (w 0x19c2af883a8433 0x4fc55f8373067e 0x1142033c43b0112 0xa7a09fcb990a76))) (q (q (w 0x14b43e0429f8892 0x24033829f0e42 0xe8403084ef00f6 0x115210cc0610432) (w 0x86610c84b10bda 0x58c1fc83990929 0x1c8410c842100ce 0x2403087c10a5a)) (q (w 0x86623e806780f6 0x22c42d48a9d09e9 0x1e41b983cb08a2 0xcfc55f8bc90e7e) (w 0x10ec1048219084a 0x184277840f082e 0x1142030c00900ce 0x13dc10440679732))))) (q (q (q (q (w 0x786004846703c2 0x240b680750871 0x1d6030841700f6 0x117c2288a291141) (w 0x29424c816309c2 0x7842d4853b1732 0x144420784170012 0x1c82052c5d100ea)) (q (w 0x137a0b6c7b70a5e 0xd5c1e283591482 0x158c2f685570aee 0x11140b680a5110a) (w 0x2420b807b0842 0x18603a8061081e 0xfba03ac84d0aad 0xc6c2c740a587fe))) (q (q (w 0x85c44542099742 0x16f210cc2ef018a 0x272a14fc5ab0896 0x1e0a18dc40907fe) (w 0xe263c9835780f6 0x161c14d8213071d 0x1e1214dc27704ea 0x1d2a1c7c07b0016)) (q (w 0xa6c15443958b46 0xa640038309054a 0xf441e78a1e8537 0x1c8400587108733) (w 0x30625980c08743 0x1cea1e2c3c70169 0x1d4c15c83c79542 0x121c27443d18566)))) (q (q (q (w 0x1e3406082050396 0x169c0b18a3d07a2 0xf4607f879c840b 0x81626683a70409) (w 0x1f421d3c5050e7d 0x1eaa1f7c20500c2 0x109e3ea83ef14f2 0x32c1f788c50f55)) (q (w 0x38c06e86a0887f 0x2cc415a83c6888b 0x10e42cc8426878f 0x1eaa224c7d10012) (w 0x1f3a228c3ef0162 0x224c06ac0d5075a 0x1b2c23885fb084a 0x10fc20b87c91562))) (q (q (w 0x1124277849b078e 0xfbc3d58451093e 0x65c2cc8636875b 0xeb42d980fb00fe) (w 0xf1c21382990892 0xeb42ce8752875b 0x16643e043ad884e 0x109c1d687210a5a)) (q (w 0x6fa1d6c7d10012 0x2045e141bf9466 0xeb42c884268103 0xf1e25088c6875b) (w 0x1e3455280e90b65 0x16ca1f7c2b5075a 0xdac5c540bd817a 0x1a840208a98884f)))))))) (q (q (q (q (q (q (q (w 0x2044040837f06de 0xeb43c6834d10da 0x1c8429687c10083 0x167c3ce416d82da) (w 0x1c8429687c102da 0x167c020879c82db 0x40c07c86a08083 0x10fe0738ab686df)) (q (w 0x16cc087834f0e7d 0xd7c3ea410f887e 0x43c365840f153a 0x43e15a8721133a) (w 0x1eaa1afc4810ff1 0x2f408c410f821e 0x1eac07381630722 0x49c4ec40bd821e))) (q (q (w 0x39c08b80810192 0x16ca087c0bd099a 0x43e08783918fe2 0x46c55288f90101) (w 0x11261c8843f81ce 0x136422584750951 0xc94413444b89b6 0xc1c22583f507e6)) (q (w 0xb9c16b86551586 0x2f43bb87c9065e 0xfbc390825f02ae 0x43c0b086cb01ce) (w 0x43c4ce843e821f 0x5b44cc410f8722 0x1f0422482b50e42 0x111c2cf875306b2)))) (q (q (q (w 0x165422b87d10b46 0x1fe42cd89d90faa 0x39c1c8810f0f3a 0xf4205ec0bd099a) (w 0x43e05e878d075a 0xeb43ce80ff0e6d 0x23a1c8c0bd0f1a 0x24d43d5838108e2)) (q (w 0xdb422384990112 0x38c1b780dd0d42 0x2f43c683ad0f3a 0x40c457408f8722) (w 0x1e341d6879d06df 0x26643e04391817a 0x6b42cf87c087a3 0x111c24c83ef9186))) (q (q (w 0xe444ce830906da 0x1c841d6879d0206 0x1f5404780bd0f1a 0xd641b583d08723) (w 0x43c1f78499088e 0x1c840b683ad0f3a 0xc2405e878d011e 0x41408c410f8faa)) (q (w 0x11140878753133a 0x1e341d6879d0722 0x166c3ce410f817a 0x43c05e878d075a) (w 0x2c5c040811c821f 0x1e7408787d10572 0x3fc05e878d075a 0x2f43c683ad0f3a))))) (q (q (q (q (w 0x1e742ca87d08103 0x43e05e878d075a 0x1bc02580cf03e1 0xd6452f84190fc2) (w 0x294425681ad1356 0x126417e87c1088e 0xfd41f988c70082 0xcbc26d82d705ce)) (q (w 0x1eac365847104be 0x13bc0b180ff02c2 0xeb43ce87770f92 0x1e3404081570e42) (w 0x43c047816d017a 0x1f040d686f68083 0xbf41ac836b14a2 0xafc24c83f5088e))) (q (q (w 0x7cc46382c509b6 0x5843658471047a 0x1e743bb87c901fe 0x2043908157075a) (w 0x43c04780bd0f1a 0x1eaa020c0410f6e 0x106040804102c6 0x1cea037c259144d)) (q (w 0x8c2040c04d08ee 0xca452d84db079e 0x2d1c19785bf053e 0x1cd416f82eb02ba) (w 0x204026873b0e4e 0x23e2078a9c8103 0x23c040c0810e5d 0x43e2508404817b)))) (q (q (q (w 0x29ca0b6cb670d39 0x9a409141f18bda 0x8c625c84de8247 0x1cb420f85010e5d) (w 0x2afc0ce42698b2a 0x13c41a587610686 0xd641888074857f 0x10842d1824a80eb)) (q (w 0x58435c424b84d2 0x342d1872c85fb 0xbf435a815f169a 0x20c439d81b50e5e) (w 0x92c296804d0e12 0xa64134873901fa 0x2e3a006c5a10e66 0x1cec3ec849902c6))) (q (q (w 0x4ec13487390a4a 0x92e2508b46836b 0x4ec292873b0e5a 0x9a439c800d0e56) (w 0x218c22f880c85fb 0x4ec292873b05d6 0x3439582690e72 0xd0c3f28aac8687)) (q (w 0xbac431845f02c6 0x149439d82fd0e5e 0x1ce4006872b0276 0x2f439e400d84d2) (w 0x84426d400d801a 0x181209dc47705d6 0x57409d4211860e 0xd0e0b1808085fb)))))) (q (q (q (q (q (w 0x1cf40068aa30e49 0x45a1c8c2eb017a 0x6040a5809303b2 0x2041a983b309c2) (w 0x1caa04ec09d0132 0x20c46f809d11fa 0x56435a84150c5a 0x2042d482eb0722)) (q (w 0x133a04ec0bd0e7a 0x9a439c85250be6 0x27439d414b8102 0xa6a04ec3430296) (w 0x1cd4075844d004a 0x1cca012c00d0e4a 0x111c1ac836b02ea 0x9a439c84b9004a))) (q (q (w 0x1cec040800d0e4a 0x1cac030872d009a 0x1ce405e873d0102 0x6d2012c70904d2) (w 0x1c941848081081e 0x1cf404e8025001a 0x2804154400d817a 0xc240d6852d1332)) (q (w 0x1362ac88a8804b 0x1e42040c3091279 0x17cc422409d8162 0x52e2cc8794817b) (w 0x5d6241848b13d5 0x60625884bb13d5 0xc240d683df0bb5 0x766238878c836b)))) (q (q (q (w 0xaf2134c5f3108d 0xa6e08b81190106 0x2a9a1a1c00b06ad 0xeb43c64353855e) (w 0x25bc11f43578f3a 0xc3411b855d0362 0x8de16e89848363 0x1b6a11fc3b5145d)) (q (w 0x9bc3f382a7046a 0x8ee243823a846b 0xbc4062430d81ce 0x1e7c030878e8723) (w 0x27ac0308a188767 0x16c02c82aa87a3 0x16e2578a7280b3 0xf7e3ca80610f09))) (q (q (w 0xa121f7c6890019 0xd41cf43f5842e 0x10161c78794806b 0x1e4a20fc4c70f21) (w 0xfe4190443f8686 0x11262c388d2888b 0x5ba225c07b0f21 0x1124140444d8092)) (q (w 0x1b4c22f83d28893 0x56e0ad8a0888a3 0x4ea1d3c40f074d 0x9bc4f1413b853e) (w 0x6de11781b6853f 0xb04077802d0c0d 0x2c3413f82810586 0xa640038899054e))))) (q (q (q (q (w 0x1440ff422f84de 0x2b1c451828303ff 0xa8a22ac26f0612 0x7fe13782a503fe) (w 0x1db2225c44b0f01 0x3fc4c1446785ca 0x11ee184846688eb 0x2b22254c88f11a5)) (q (w 0x12ae237894f05a6 0x209a257c1df0d79 0xc640a844c785ae 0xbac39041518136) (w 0x133e2608afe8633 0x4bc43181350501 0xeea097c2eb04de 0x7ac0c98363171a))) (q (q (w 0x22415b85931346 0x13962c88722856f 0xeb2108c3030421 0x174a27ac07b1202) (w 0x10c21944f7869e 0x130429e4043890a 0x1346268837289f3 0x19ba1f6c3ed0019)) (q (w 0x2be43008b3b0a82 0x16142d580cd01a6 0x2bdc2de885d0b7e 0x23d227dc26f05e2) (w 0xbc427d85bd079a 0x14064a6800c879b 0x139c27484bb04d9 0x72425884e28977)))) (q (q (q (w 0x7c25d83ff04da 0x11d61b284748963 0x2ab225dc107088d 0x9b638a816304da) (w 0x32c3be844d0e2d 0x168418c800d057e 0x4b4185830d0476 0x12cc39181c90fb2)) (q (w 0x1c341368499097e 0x58c4cf87210e36 0xc64483426d8e2a 0x2b625a80ac857f) (w 0x12b2134c40904d1 0x2344272430d94be 0x110e3578442889b 0x722259c2e511a9))) (q (q (w 0x11dc39041c9898a 0x574226871289c7 0x1e1a226c59509c6 0x1a1a271c7c90016) (w 0xd1419788d3041e 0xbac0e5450585c2 0x50623e81408a17 0x320c7c18f0019)) (q (w 0xa4400642b98572 0xa5614a800c8523 0x32149c2930019 0xa5c00640e781ce) (w 0xa3e147800c852f 0x3206ec0dd0019 0xa2400640e381c6 0xa2e145800c8513))))))) (q (q (q (q (q (q (w 0x3215ac2b50019 0xab400641938326 0xabe157800c855b 0x3217ac2f50019) (w 0x6640064195832a 0x66e0cd800c8333 0x67215ec27b0579 0x9ec0d1419d84f6)) (q (w 0x80613d82008347 0x32143c2870019 0xbdc006428d851a 0x14863fc800c85ef) (w 0x32291c5730019 0x22fc0064525924a 0x14de332800c8a4f 0x3229ec9dd0019))) (q (q (w 0x19c4006424d849a 0x3a6074800c8a97 0x322a6c9570019 0x20cc006437786ee) (w 0x157e58b800c8aa7 0x322b7c92b0019 0x1b3c0064317862e 0xb6e16d800c8ae7)) (q (w 0x322aac27b0aa9 0x9ec09945138a26 0xa86150800c8267 0x322bbc27b14f5) (w 0x20a4006437586ea 0x91e123800c8af7 0x321afc35f0019 0xd4c00640418082)))) (q (q (q (w 0xd761ae800c86a7 0x3213dc27b0535 0x12ac006429b94b2 0x3615b800c8957) (w 0x1e1205ac40d0169 0xd7215bc78b0b26 0x103608c811d00f2 0x134a27dc47709f5)) (q (w 0x14e427d849f079a 0xa6400384770b7a 0x1ec3ca43cd85e2 0x12dc52e42b7856e) (w 0xe1c0f98b9689a7 0x27d227dc15d0cd6 0x249c00e4583875e 0xcec081836d0fda))) (q (q (w 0x299406f80110862 0x4419d443195ea 0x10c621884328b0b 0x120401081070fd9) (w 0xd2083c431090e 0xd6217837b1642 0xd9401a87ef073d 0x12240408702806b)) (q (w 0x103c25a8393006a 0x1b643838431020e 0x41c2188393006a 0x168c25a859b081e) (w 0x17c00880348103 0x10c40408559014a 0x12d43f6840f020e 0x142c2de403586ca))))) (q (q (q (q (w 0x72c2cd89590b52 0x12242408487006a 0x102a01ac43108be 0x78a02fc4830916) (w 0x218c49e87d908d6 0x20423f88628103 0xae448e408185d6 0x6b42c888ea820f)) (q (w 0x41c3c586750e22 0x162c4b041078f16 0x27ec3c141cb8546 0xdee03d83ac83c7) (w 0x106c15385b702a9 0x6b40e542a78b1a 0x164450a879e8397 0xeb617284508727))) (q (q (w 0x1d12217c5970e89 0xc2421b44318b42 0x9bc4348820886f 0x1d140d685a70572) (w 0x1c4c2c987950b2e 0x148a25ac79b0bea 0x12d2285c3770752 0x1afa25ac79b0cea)) (q (w 0x2b040d2815f043a 0xc2425a87911146 0x8763cd850b0f36 0x1afc0af82eb0655) (w 0x32195c25104d6 0xc2410e832b0842 0x3625a87910f36 0x39c07488530a99)))) (q (q (q (w 0x87415d800d0efe 0xb941c9400d8f36 0x1e6c25a8791001a 0x1fca006c79b11c6) (w 0x29143cf40e98422 0x363cd82bb001a 0x46210ecb850f35 0x8743ce432b90a6)) (q (w 0x363cd842f001a 0x2baa10ec5910f35 0x165c3cd439384be 0x10bc0ef8744885f) (w 0x58435f84b50f22 0x16443cf800d0e26 0x8743cf44b58f36 0x10bc3a281ad1146))) (q (q (w 0x1c4c3cd85930f2a 0x108c564400d801a 0x87623784b305ca 0x12d4206824d10a5) (w 0x363cd800d0572 0xea415082eb0f39 0xb4c08942a186ee 0x74a206c2eb0f3a)) (q (w 0x1e540bb81a50a5a 0x1d142d082910556 0xc04206879f0612 0x38c42982d3001a) (w 0xcb40ab85ce8847 0xb4c149835d0846 0x10be0cd88528847 0x2641ae828f022a)))))) (q (q (q (q (q (w 0x104c0b080850166 0x108c128825f0d7e 0xa84389442385a6 0x9440f642a18846) (w 0x26441f83b08847 0xc0435f87910c7e 0xc9c0ab815902ba 0xd744298423065e)) (q (w 0xea40ca82a101c6 0xdde0ca829506ee 0xa521d4c01310a5 0xea621783a906ba) (w 0x2cc08a809906b9 0x1afc0b08413010a 0xa84197825104be 0xa861d483770e26))) (q (q (w 0xdde1d4815715dd 0xa841bb807306b9 0xddc0ac86be86ef 0x9dc07942a18542) (w 0x72c43482a900a6 0xff430e81ad0a5a 0x4ea029c3090c82 0x1c5418c84d5093e)) (q (w 0x11944b9413b8e26 0xde403c833c86ef 0x55c26843a98706 0x12cc1e143b189b6) (w 0x1164242836d0762 0x7417c837f08ae 0x32c21084ef00f2 0xef41f8845f1532)))) (q (q (q (w 0x3841d483fb07ba 0xd34292801b1022 0x124c044855480f3 0x1e419e83a506fe) (w 0x3841d483bd081e 0x6c408852507ba 0x122420f401b869a 0xbe628d889080f3)) (q (w 0x5ae2e1816b0a6d 0x11221a6c125065d 0x4ec39043a985ca 0x4ee38a815d0e1a) (w 0xec6266872108ee 0x190a1d0c37b0741 0x139c22f831910c6 0x10040b284bd053a))) (q (q (w 0xd438983a10016 0xa762f6868282cb 0x218c23f846b0ef1 0x974180829d0e46) (w 0xc640ac80970652 0x2c1e5870d0e36 0x1acc01a87130742 0x1334136416582ca)) (q (w 0x2c1d8416582ca 0x9b60b287150876 0x1c8a0e4c4c10391 0xc64431829d8b36) (w 0x59438a84770b6a 0x2d1a0b2c26d0e26 0x16ac26d82fd079e 0x11d418f42fd8b7a))))) (q (q (q (q (w 0x9b438981650e42 0x7244bd877c863f 0x1c844b5831f0866 0x596136871302ca) (w 0x59438f85f514e5 0x16d418c8b030393 0x17ac0b184b084db 0x59438f826d0e46)) (q (w 0x81424481c884db 0x7260b2871f04da 0x8160b285910e3d 0x9b60b285970e3d) (w 0x4b42f78a2b07d9 0x11340ae820504da 0x59438f81c90e2a 0x267c08889368393))) (q (q (w 0x4b41f684910e2a 0x17bc2c885a70b2e 0x1f62088c1650e3e 0x72424c8723025a) (w 0x72425f81110e42 0x1c7c088844d0e2a 0x59438f859702ca 0x15602a8b3c8223)) (q (w 0x29ca0b2c2d5114d 0x27b20e4c5f30972 0x222a102c82708f2 0x35c19c426d841e) (w 0x2a7c2c680aa863f 0xafc39040ab81ae 0xafe15f87228673 0x14644c80510fcd)))) (q (q (q (w 0x1aa1d0c58715ed 0xbfc1bd406b8142 0xb5c4b783e08143 0x4b450a832d05ce) (w 0x1744386871b0e16 0x1c4446384a312b6 0x136c2d1815d0222 0xdec20b8066825b)) (q (w 0x2a5c33f8ac880cf 0x13921d8c46f05ca 0x18438f8319120e 0x11f403d843b0276) (w 0x4ee088871106f6 0xc66215858d153d 0x444388882b0671 0xa7609d8713053a))) (q (q (w 0x1c4c2cd812d0e45 0x44438884710276 0xa74096c71502ba 0x17b415f87208277) (w 0x4ec08887110be6 0xdac0864111825a 0x4ee2458836825b 0xa763ae8593061d)) (q (w 0x2e5215fc99f049d 0x26c4127433980a2 0x39c157854c877b 0x156c25383d68797) (w 0xb6c08843998732 0x2354053867c85b7 0x992053c2e505be 0x28343a142658612))))))))) (q (q (q (q (q (q (q (q (w 0x226418380a687af 0x762053c26f15ee 0x11c43a141d988ee 0x1e3c03d879e87bb) (w 0x100610e878e87c3 0x1d1c3a180610e89 0x1af403d86be8847 0x10be2d2800c8857)) (q (w 0x14da18cc0d70631 0x9442be80ab0ada 0x1ba40ba83ff065e 0x290c16985f30a92) (w 0x2ae00d85f30efe 0x1afc019831f0a6d 0x122c0ba83ff02b2 0x267c3bf82c908be))) (q (q (w 0x58c16986e90156 0xa8415787448067 0xcc2f989208157 0xc7e2f98ab28067) (w 0x5d618f81751771 0x44218fc1610c75 0x65408841ed83da 0x113606e8294832b)) (q (w 0xdbe1b7855f0ee9 0x1dd222bc0dd0525 0x14bc00444658132 0x1e0223cc6990d3e) (w 0x14b400444918036 0x1de03b81108927 0x16fa258c01b0e91 0x44225ac2f108ee)))) (q (q (q (w 0x6dc44c41e983d2 0x12a60bf84a8836f 0x102a260c4c5099d 0x10e1b6896b0086) (w 0x31c267c3d907f9 0x13962c388c109a3 0x1af2273c15d0d55 0x142e35f86c900c2)) (q (w 0x146e15781571301 0x165c1ae80610eb9 0xe6c1cf8187074a 0xa6407180dd0a96) (w 0xabc28d89c90022 0x1f40ae838a8a37 0xabc0ab80e3022a 0x2bba291c0fd0a36))) (q (q (w 0x3f40ac86c1055e 0x1022aac51b02ae 0x112e3c0844b14d2 0x155406e807309cd) (w 0x146c15781590d82 0x2f2273c15d0a46 0x17cc09d40bd881e 0x1d14005848e8277)) (q (w 0xd4604483508a37 0x14fc44582d30b91 0x61c2cf830f102a 0xe941cf84030d4a) (w 0x44434c817f0736 0x148e19e810c8807 0x2fc0d581df0aa1 0x24bc4b089ff054e))))) (q (q (q (q (w 0x148c355817b16c2 0x1a2c20185250d3e 0x14b40d6843b0662 0xcec08480230222) (w 0x1a6427585950eea 0xe7c19e859f061e 0x1aaa05fc39b074a 0x17942f986a303be)) (q (w 0x4240118111017e 0x2a2a05fc33d0676 0x262c21a41ab8196 0x1a8a187c585030e) (w 0x1a9c2c881ad1146 0xa745c285970222 0xc3c352800b0eba 0x441cd83a5073e))) (q (q (w 0xa762c285250d42 0x10f41a880bf030d 0xe7c1cd83a5053a 0x161435088070022) (w 0xa761bd84e2817f 0xada0c0c4b70301 0x12e426042b7880a 0xcc65cc837a861f)) (q (w 0x151219dc01b0a25 0x7841bd43518a66 0x21e19b808683c3 0x209219bc53510f1) (w 0x14a422d44039246 0x9862d48260887b 0xe620b5c5c502d5 0x5f4002435b86b6)))) (q (q (q (w 0x5560078154800b 0x169c0bec2bb0221 0x99e13381108577 0x4420c8c1910221) (w 0x9ac088418f831e 0x98e131811084d7 0x442041c0830221 0x1fc08840898112)) (q (w 0x64e0c9811080ff 0x442158c2b10221 0x6ec08842ad855a 0x70e0e181108377) (w 0x4420cbc1970221 0xad408841c18382 0x7960f28110856b 0x4420f5c1eb0221))) (q (q (w 0x73c0e3411183ce 0x67e0e7819e838f 0xaf20cec1cf0339 0x9d402941cf839e) (w 0x11bc27685b880a7 0x2f2457f80bf0b52 0xe7c1d28585067a 0x15c400d869f0736)) (q (w 0xaf60ca850c83cf 0x141c28682270339 0xdfe044837e844f 0x95a1ccc33d0b0a) (w 0xaf434c42578012 0x161412b85290a5a 0x1a6212bc5990d52 0x1aa405f8529043a)))))) (q (q (q (q (q (w 0x61a15ec2570b32 0x79c1cc869903ee 0x95c15e80090d4a 0x95e2cc86a90d16) (w 0x14941bf85290759 0x95c34f801b0d32 0x2fc2c285990d52 0x221c1424257867a)) (q (w 0x441cc42bd8cfa 0x14bc00d86988733 0x12de22880be88b7 0x14fc54b88870751) (w 0x1a6415e81770a1e 0x2fc2c282e5096e 0xdd215ec39908b6 0xaf42924375855e))) (q (q (w 0x4429142bd8b0a 0xaf427784790d4a 0x77c011445b8732 0x95c35181870212) (w 0x11e4352845b0d56 0xcf415e858509de 0x1a8a011c3990022 0x1aa429f85991142)) (q (w 0x24237852d0a0e 0x79c1e886a50d56 0xe7c1cc80230d32 0x2fc008839b074a) (w 0x8e15e869f0b0a 0x1a62084c17d1239 0x1a9c11382e5137e 0x161405f82b30572)))) (q (q (q (w 0x61e1cc80230eea 0x165435380a10d49 0x1ecc351869f0b2e 0x169c2fa85e90d56) (w 0x2fc2da8585030e 0x1dd400883a50736 0x163423440238046 0x13920c3c27f0486)) (q (w 0xa9415482750472 0x16a418480c70f32 0xac407e81c483cf 0x90e04481ea844f) (w 0x280a12bc0890221 0x9ac05a42bd881e 0x99c131820a816b 0x189c001818a84c7))) (q (q (w 0xb84304860501e6 0xa04141865105aa 0xa8c0ff82a50366 0x11bc54b418b84de) (w 0xa0600984f68367 0x1dfa141c0890701 0x40401142a38972 0x8a152c0c3023a)) (q (w 0x3dc01142d580ee 0x3d401141018202 0x14bc1d6433d81f6 0xe6e2f482ba8733) (w 0x261c12881c103d5 0xa04484811b065e 0xe7e15880890dda 0x38a1a5c34b10d5))))) (q (q (q (q (w 0xe9608b811d039e 0xaea152cb650549 0x65c01143ad8bde 0x7ac0f680c300ca) (w 0x2e1c560825102ae 0x64c14740658612 0x8940d140c381c6 0x18c0348111015e)) (q (w 0x4c2098a1704d6 0x47403b898680c7 0x18940f440af8232 0x99c0f6419783da) (w 0x11407e8196844b 0x10ec00985d30072 0xe6044817d0b26 0x65c03485750701))) (q (q (w 0x164c0f481ed0b2e 0x11615d808902fa 0x1eb43c0806506f5 0x5f42c881950036) (w 0x15e2032c0450112 0x7ac10d81a30896 0xeec1b1837300d2 0x114044817d0b26)) (q (w 0xa3e58d811a84cf 0x262c08d436381ce 0x86c0f581cd01f6 0x99c1b181a303fa) (w 0x5f42c9874700ca 0x10ec01c80450112 0x16bc1bd40398b2e 0x19611e86c0808b)))) (q (q (q (w 0x22b4184811d02c2 0x1eb43a381ad0612 0x164c3d185910b2e 0x24343d541a38072) (w 0x29143d685a70bde 0x2143a386c104be 0x68e01c81a30b2e 0x1d1c0d688a30571)) (q (w 0x1e8c01c81a30566 0xf2a01cc5790b26 0x3f400d87a10732 0x243c084530e8e) (w 0xe43d4841f0f56 0xbac1cf41a38876 0x107c3d580af02ae 0x144407e82b10f02))) (q (q (w 0x10ec01c87a90012 0xe2c50840af8346 0x2241a485570826 0xc2406385590922) (w 0x17dc0d180af0e8e 0x243c085a90ba2 0x1ea421d841f0f56 0x11f403340af8072)) (q (w 0x14a42d481e106b6 0x1e0421d841f0f56 0x1ea405788170036 0x2efc033c5110072) (w 0x68e18480f0815f 0x9d432382eb04c1 0x84c2528209072e 0x1e943af83091026))))))) (q (q (q (q (q (q (w 0x16a4198806709de 0x1d1c24884170a76 0x1ea420f87ab015e 0xcda0e6c43b0072) (w 0x31c0fa81ef0a82 0x9841fe41ef8b52 0xc242d48213018e 0x129425381ef05d6)) (q (w 0x1d1c0e687a11026 0x1d7c2d48067015e 0x1ea421d841f0f56 0xabc14940678072) (w 0xad40418114815f 0x266c12986c101d6 0xca4193815702b2 0x1d1c18382eb02b3))) (q (q (w 0x1ea420f87ab015e 0x1e02057c43b0072 0x73606580e709ea 0x5620f7c067176d) (w 0xb4c0f78747060e 0x1852057c1cd015e 0xc9c4aa8a33036e 0xc1c137876d00a2)) (q (w 0x6de004849082b3 0x2bc17281590371 0x107c3d587a50ebe 0x1eb401c87a90876) (w 0xbc40f40af80ce 0xb74453402f8062 0x15ac0bb82568063 0x1eac0f78747056a)))) (q (q (q (w 0xe43d4843b083e 0x64c14741598486 0x7b40bb856b039a 0x1ea421d841f0f56) (w 0x14120dcc0890072 0x3bc59d80a7026a 0x9bc54788cd045e 0x2c340dc82b505ca)) (q (w 0x7bc3a38159034a 0x107c3d587a50ebe 0x29e21d80390f52 0x1ea420f80970f55) (w 0x944360843b0072 0x1e8204bc0a704d6 0x14b45e940a78036 0x1ea404b80670f5a))) (q (q (w 0x1ea40db80ef8072 0x19c5e041598072 0x2c3445b83e2836f 0x6dc0d6892f13fe) (w 0x2bc033875f035e 0x3bc01c87a9012e 0x1eb45e981590f42 0x19c1db415980ce)) (q (w 0x2adc0b486c08373 0x279c160880e83df 0x6e43d141f584b2 0x2c6c42c86928373) (w 0x27fc58681ef0ac2 0x6e40d781ad125e 0x25c05780670ebe 0x73421d841f0f56))))) (q (q (q (q (w 0x29c0db80390f52 0x1ea407780090f02 0xee41a840a78072 0x2354018817f01df) (w 0xb941428bb50752 0x2bc04b8159014e 0xe43d4841f0f56 0x16543c840978876)) (q (w 0x11cc10340398072 0x215c2ed87f7143e 0x13fa053c5a909d6 0x205a057c5430306) (w 0x166c20f41598036 0x6c21c41838f56 0x740108022835f 0x122c2418017802e))) (q (q (w 0x8612f89aa803b 0x4863b081210045 0x1bdc3fb816d0879 0x30425e801682db) (w 0x1dc03f8022836f 0xbdc0c782908373 0x25c3c841cd855a 0x1d0c004874483df)) (q (w 0x11dc17582fc840f 0xa82117c7570413 0x3ac11a423d856a 0x95e20788f68487) (w 0xc601883510751 0x166c133c6c703dd 0x5d42d7835684eb 0x9d62cd827500c2)))) (q (q (q (w 0x1e343c1815d04f9 0x220c4bb82c0851f 0xace17183871516 0x1d0c1378a050586) (w 0x1d5c3c3828f0b3a 0x8ba147c7810f0a 0x1dfc147822f82ba 0x23c13a87810b36)) (q (w 0xb760bb8a82851f 0xb4c2ce87431116 0x8bc3c642f78226 0x1e0c3c082f70663) (w 0x1e141478529011e 0x63c112427584ea 0x1834065830c831f 0x11c424c84db0ae6))) (q (q (w 0x1ba42e889af013a 0xad43c8875b0f2e 0x2411e879309d6 0x5b2112c0090f2a) (w 0x136c52d833f149e 0xd5c23784ab05be 0x13ac0ae89af044a 0x22415a823d0f26)) (q (w 0x1e5c3ca82750ba2 0x5b6004859b0f22 0xc42112c2eb1251 0x1d41c0428f86b2) (w 0x103c2f681750e7e 0x24044823d0f26 0x240b6859b0f2a 0xcfc35d407584ea)))))) (q (q (q (q (q (w 0xc36175816d9172 0x101419d85290f25 0x5b203dc01100f6 0xad40ec829105a6) (w 0xc460ca835703de 0x764175815d05f9 0xd5c0038311102e 0x1d413a807b0b3a)) (q (w 0x11f40b642fd8b36 0x6541ab840d02db 0xf7c294879300f6 0x1d42cd82fd00c2) (w 0x574192407584ea 0xd141da898c80f7 0x78e3ab88f103c6 0xad40f480690775))) (q (q (w 0x5dc0cb80130112 0xd0c27589af03c6 0x1ec19885b504fa 0x2243bf878502ba) (w 0x1d43c08275056a 0xcec19840138b36 0x1e0400985290f06 0x1d43c286e504ea)) (q (w 0x7a403481968027 0x1e0c29489fa80d3 0xcfc0348177032a 0x4c207873f0506) (w 0xad404480750f0a 0x1664009c59d04ea 0x47c07a81b880eb 0x56068801481eb)))) (q (q (q (w 0x5430082370c81 0x11b41a341e3801e 0x5413984291696 0xe00180d10836) (w 0x34657b823f0365 0x19720d9c939002d 0x167403a82070a5a 0x195c00142378b36)) (q (w 0x74c0bc821102aa 0x29240d6804b0626 0x2c52001c44f1356 0xe3456441558422) (w 0xbac0fd417988de 0xe29680028423 0xc0c31e8a7d02a9 0x8540fd423f860e))) (q (q (w 0x74c0148003047e 0x1e5c29689ab035a 0x1d42e8837b0296 0xe108859b046e) (w 0xc0a5c59b0f21 0x7ba001c003012e 0x16743a241fb8b36 0x84600180610b36)) (q (w 0xd5a0cec21b0339 0x298c0198155151e 0x13c2c587930052 0x18bc28f892f03a6) (w 0x158c1ef89ab035a 0x1e5c25f8aa90ab2 0x1c2f683010b36 0x18410880750532))))) (q (q (q (q (w 0x16641ef41558006 0x84603a852d0b36 0xcc10b822506ad 0x24bc0d6879303a6) (w 0x2aa42cc855907be 0x5542cd859d0846 0x133403085ed0422 0xe03a83010006)) (q (w 0xbac0c1415594a6 0x5560aa8003064e 0x17b4196815709a5 0xd5a10ac1550006) (w 0x24193817505d6 0x8440018155042a 0x7741fb400382aa 0x19e434681790646))) (q (q (w 0x11bc16f86450c0a 0x19e40ae83f682ab 0x55416f87dd13ce 0x166c2ce820682f3) (w 0x8462f28b4883bb 0x104c10881550f81 0x97c12982590d8a 0x14bc4bc87a30f76)) (q (w 0x94403a81dd0a5a 0x126452541dd8006 0x2a8429b809d070e 0x24008811305a6) (w 0xa9c16341138bca 0x13ac2b08b610d26 0x44c3c989ff125e 0x1e543cb8357035a)))) (q (q (q (w 0x94c12c81830b36 0xa6400380030ba2 0x44e004807503ba 0xac12f825302f1) (w 0xc23789a10b6a 0x24089814b00ea 0x44e2cd87948057 0x94c0aa414b86f6)) (q (w 0x52c23789a104be 0x14b429781fb0f76 0x166400180750056 0x52e20984268057) (w 0x297404283c50301 0x1841288167103a 0x169428584150bda 0x166c001807504be))) (q (q (w 0xb1435e40038056 0x7dc17b87828057 0x556001878700ea 0xb444b48129002d) (w 0xfbc29b853111ba 0x179412a81550a7a 0xc11b87850022 0x5ce0fa817282f3)) (q (w 0xc3c081790661 0xbd4091802a82f3 0x5544b4858105a6 0x1d400885e50a9e) (w 0xcc420380030f02 0x5e426184c9002e 0xc3c08785046e 0x5fc0c340038b32)))))))) (q (q (q (q (q (q (q (w 0xe04780028057 0x82203ac485002d 0x394011412382ba 0x5e607383be82ab) (w 0xde20c1c0890691 0x31c12d418786d6 0x17f2063c5390a6a 0x7fc30d842d005e)) (q (w 0x9bc0078051163e 0x8cc1fe4015802a 0x25b402189f8805f 0x1e2c008896b14ca) (w 0x10e2ca845f08e2 0x165402184770fa1 0x16e2fa805a8087 0x16c00b84090461))) (q (q (w 0x117c01c80ad0bea 0xd43c540398086 0x110420e801680b7 0x16a056c5f304d2) (w 0x12e405687d108fa 0x117c01c80430f52 0x3ac082871c8073 0x2b6008820a8087)) (q (w 0xfba082c0110a6d 0x4420541dd8022 0x7de008822883eb 0xbb20fdc011062d) (w 0x440a642098022 0x82e0088530829b 0x17a106c0110419 0x440b5405f8022)))) (q (q (q (w 0x84600883da82d7 0x98a10ac01111b9 0x37c0dc40118022 0x86e22c85cc842f) (w 0x9bc06680d30f95 0x7263d381c881a7 0x8960ae82e31545 0x168c3a842298fa6)) (q (w 0x8c63d4859b0452 0x8c402187ed0391 0x10c43187d08087 0x166c01c87d305c6) (w 0xfec1b282828073 0x72624380168087 0x1d0a06bc0d71179 0x11ec3e042318b2e))) (q (q (w 0x1f5211bc74b0467 0x165401c423f844a 0x98e0de8a928073 0x1ed2134c31512c9) (w 0xc2c0b7427390be 0x1aa0b7c2e30652 0x394232406b86d2 0x9d655b815301be)) (q (w 0x291a0aac0df02a9 0xaac0a3814312d6 0x1f440e0806b0ede 0x46c06f815b0eea) (w 0xf1c3c581c5054a 0x1e6c3e984a102be 0x3f404482b10072 0x1b22035c2290ea2))))) (q (q (q (q (w 0xac407e806b11ca 0x1ae04482290ea2 0x37c072897502dd 0xe4c3648ab70196) (w 0x29e43c5801b0f6a 0x1f4c3e2877302ba 0x3f403580390f36 0x1172035c2290ea2)) (q (w 0x2aac056875d059a 0x5c44e881f70a06 0x2d2072c5e504aa 0x28ec11540938126) (w 0x2b2048c0910322 0x53c3ae809b0252 0x26e0b0831f02a6 0x2d60a488ab1471))) (q (q (w 0x2d40a882d10159 0x24c048820b0136 0x1f4423b808302c2 0x13f4197409184d6) (w 0x852049c2e51582 0x1dbc2b483fb0442 0x232204dc5e501ca 0x24a05ac8270b5a)) (q (w 0x11dc17189ef0cd6 0x9ea049c49f0936 0x584031809f02aa 0x1dcc04986c90122) (w 0xe43a8879b0f8a 0x224171801b0f6a 0x60c13c809b0fa2 0x150425a406380d6)))) (q (q (q (w 0x9bc57b8307016a 0xfc04f409188ee 0x104c13a81450146 0xfe364816104d6) (w 0x28e23b82e313d9 0x28c04883f309ad 0x6c3da87c50ee6 0xfc3a887d108ee)) (q (w 0x8040318a2b0602 0x2240c182790136 0x55408f403f80d6 0x2140b0806380e6) (w 0x73c575825f0d92 0x34201fc15d007e 0x36417288b90762 0x9bc048c46f0966))) (q (q (w 0xfc3c5837b0ea2 0x1ac2ce80390f36 0x1ae23e8318807f 0x2b942bb80eb1571) (w 0xe9c3e985f30fa2 0x1d441378163011e 0x1ea4044840f0506 0x85c152409b807e)) (q (w 0x28e15881631392 0x4aa068c0f70371 0x39615880d98112 0x26e01f87a90136) (w 0x3de20788d709c1 0xafc3e882f10791 0x1ea404d803902c6 0x26a094c6c9007e)))))) (q (q (q (q (q (w 0xafc3e887d308f6 0xfc3d4812902ce 0x682095c7510072 0xf943c5806b067e) (w 0xafc3e880fd029a 0x59c042812b0072 0x50e01f87a90252 0x50c131834b04e5)) (q (w 0x4ac07e81170196 0x214208809b05e2 0x4a40b382bf0fa2 0x23c01c803f0f52) (w 0x18a01fc03f0f52 0x18e0b0808302fa 0xfc2c982250f85 0x1e3c03186cc8137))) (q (q (w 0x45e00d87b680c7 0x4a606681bf070d 0x2972095c3a70701 0x1ee20a1c01f036e) (w 0x165c3aa41458036 0x169c04988ba828f 0x5140a3815f02fa 0x3c25080630f9a)) (q (w 0x18e01c800d007e 0x24e11f83ad007d 0x24c2cb83ad0ea5 0x18e0318b47007e) (w 0xc2415d87d91655 0x18c3c782310942 0xe6c01c800d007e 0x2b4c0a24063807e)))) (q (q (q (w 0x244c0318039001a 0x18c01f809b0bde 0x1240b74093847e 0x1adc55b80cb02aa) (w 0x3840ae83930666 0x165c3aa874d0962 0xfc0498063001e 0x164c11987c28127)) (q (w 0x26fc0a2409b807e 0x16d4172809b0fd2 0x52629584508137 0x5362c985970e95) (w 0x5340a485970961 0xfc049809b05ca 0x24e01f859100c6 0x1e1411881ad11d5))) (q (q (w 0x24c2c8803f0b26 0x50a031c03f00c6 0x7bc01f85f502c6 0x8c2049c03900c6) (w 0x7bc0498785020e 0xe401f859300c6 0xe601c800d008a 0xe5201fc4050f81)) (q (w 0x15428f40458b3e 0x2c3ea40558a3a 0x42031c43b0766 0x1f0a008c01709f2) (w 0x166c3aa40938226 0x166c3d6409b8e8a 0x166c3e641078f22 0x146c3a941138f2e))))) (q (q (q (q (w 0xbbc1fa84488287 0xb841368ab48293 0x2be27580ae829b 0x1d2077c30501dd) (w 0x13cc13f4075891a 0xc2419c88a2829f 0x1ee42cd879282a3 0x275c25c8a5c82a7)) (q (w 0x5dc43687b682b7 0x96a0afc88b137e 0xa743cb416f853a 0x68600183e08323) (w 0x15454a855b06c1 0x18f431986450cce 0x5660ac878080ab 0x166c3d680350f1d))) (q (q (w 0x137c0b88180836f 0x1e43cf85e7081e 0x6dc0d0841f0016 0x26401140798072) (w 0x6e6001878e8133 0x7de24f81f909b1 0x1d0a0fcc3a115d9 0x722100c745006a)) (q (w 0xc1405341c98902 0xca4057846b08fe 0xe4172852910c6 0x7c41e081c8815f) (w 0x52401841c98036 0xf4c1dc802a8063 0xb9401c852f0952 0x2a425d80228293)))) (q (q (q (w 0x1d41a781f5098a 0x2a62198435090a 0x5d43ce41f192d6 0x3c132417583de) (w 0x8862cc879e8417 0x3c072874504ca 0x3960f781750f2a 0x2a2a114c0890579)) (q (w 0x144137800f01a6 0xb4c09c40d38612 0x39209cc13b0dd6 0x34c3a542298452) (w 0x39411480930b46 0x8ae2cf87a28453 0x5a072c0e50452 0x24d40c183670596))) (q (q (w 0x39404b8089081e 0x8ce2d084228453 0x82e105813306ad 0x85e08c82170239) (w 0x15da119c2330071 0x1e3a11fca8f0196 0x8a411980030416 0x10ec04b803900c2)) (q (w 0x28c1ef420b81ca 0x39421d820b012e 0xcf411f42298072 0xe401f85a502c6) (w 0xf7c140874b0876 0x25c21d80390416 0x82e114808901ca 0x9ea114c59f0861))))))) (q (q (q (w 0x50a119c6b702c2 0x82c21d800f0246 0x8a601c82290a22 0x7ac0ab82510ee1) (w 0x8a415881c3054a 0xf3410541c38112 0x1444112820a83d7 0x88211fc1c30453)) (q (w 0x16643ea42218b3e 0x2c0e1851103d6 0x70e11f80390442 0x9bc00180910f1d) (w 0x3c13280918072 0x94411c84608443 0x5dc0b2811102a2 0x1dfc22a81ff002a))) (q (q (w 0x534434880b034a 0xd5c0c883e10612 0x144410580890442 0xe413781c30006) (w 0xc06b878e82a3 0x5441b5837f067e 0xe4288820b0386 0x17fc3a140d78452)) (q (w 0x82c0e180d70b42 0xc26541518a22 0x82e01c81c301ae 0x82c0e1815106ad) (w 0x5442d0848e82a3 0x1f6a0a8c1c301ae 0x180c25088c517c2 0x105c7430387)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114497145),(2,2150150837085366486082543937691666),(3,1491011),(4,66527433515093),(5,139102516093015),(6,14362280022),(7,67),(8,8117535779615476686888),(9,1148544363044741160),(10,3394588265863916740661),(11,14631420108),(12,8302021209458690121872),(13,1876181),(14,139103322218702),(15,1153045213960839328),(16,4464575966838652018696),(17,9798992004),(18,67103315660587294345584681),(19,391858251249393671),(21,257522056758416179545309093929),(23,4095636594410358448172),(24,4612136420175123955732),(25,1139536614907363414),(26,15101255893),(28,983093),(29,69823015288879),(30,139649050722388),(31,1035945570361876582),(32,16912449588),(33,14430101544),(34,14429241398),(38,9445669784289161371740),(40,34088551882759),(41,172883549220882921580418949849594584203305),(42,1416241617112322323451350796071661005269434374),(43,46733271162933),(44,855785096552194183),(45,1117016417075396692),(47,1139534415615680711),(48,123703179010133),(49,9371959368638165622871),(50,1008885487811149865),(51,123153825923159),(52,69520577260744911948415016),(53,68725181546549),(55,68722496970784),(56,9740317738225044078596),(57,12349218951),(58,139103053717710),(59,9195020328),(60,1139479981400424501),(61,6510305367),(63,9195003944),(64,314474552821523214156461260862),(65,9731907624),(67,262472003489934794403223273493),(68,1122344),(69,3394583748518380445701),(71,2089185),(72,7821987009531885314101),(73,126452293746774),(75,15033172055),(76,80274080784516),(77,100064014549046),(78,1008923970584100949),(79,136349576364152),(80,572010484829167671),(81,123709353812008),(82,8781663611061588770958),(83,172884213733463819398723349341585698930732),(84,1139528917520580756),(85,1031441968183820340),(86,12483674284),(87,314474552821523216903898046496),(88,6510329941),(90,2535563673064559194522267037319212),(92,14429618321),(93,12684894270),(94,139104194699489),(95,80273342496892),(96,1153045214363558048),(97,846777893941313576),(98,69827377856572),(99,8523702358),(104,100615448502312),(105,69824760176693),(106,262473514794787767779483754517),(107,126997284429864),(108,123707407654952),(109,1031448024021835924),(110,10000425012),(112,1745029),(113,10000310324),(114,459419944321720360),(115,14295408692),(116,262473513798528459466831339524),(118,14647106643980540108804),(119,38387416613383639235149868),(120,38388006936220543708807228),(122,828750302501044264),(123,8302034720255894306876),(128,12282159236),(130,139100905914420),(131,123153758814294),(132,16711950376),(133,1117010915222388856),(134,15101255878),(135,572025878663061551),(136,792724804889280552),(137,8456593494),(139,138552760303716),(144,125909182636178),(145,8389402690),(146,262470492148165809932799000625),(148,1182079707975948635102183735419151168431104004),(149,1153045213624926344),(150,15503990999),(151,69827377422389),(152,139103590686896),(153,9372085527150213128245),(155,51130982113313),(156,1139534414541217847),(157,139103322087612),(158,572010484829118496),(159,2576175541549510750351607013744722),(160,4612068857383210876940),(161,963870384137904182),(162,139652271947876),(163,139654687866934),(164,4612140929824145711145),(165,15503909009),(166,69822679785517),(167,36876259343362904878915634),(168,127007954739240),(169,125352782102614),(170,14295408774),(172,8486511146750425432148),(173,76472860093832450779381814),(175,76170185507176381109674025),(178,3959857172),(180,8388943889),(181,9335047911177784369204),(182,1031414483010625596),(183,68177841971254),(184,140204712829133),(185,122105418738543344583229472),(186,117656066457686),(188,14295867444),(189,463926289976598566),(190,16711622696),(192,1148541615004549206),(193,14295867432),(195,127008023118020),(196,722988418740655753939327975428),(197,17614360279953314336452625570325708840),(198,77380661429847974045417676),(199,828757448319205416),(200,117656066662507),(201,90718635196456),(202,125905154768936),(203,69520023849405603923410984),(204,125905692565556),(205,125905155432500),(206,797227852612673577),(207,1026915284114505769),(208,1139528367697019001),(209,38388006936220543708790839),(212,144297005627753958997277645950011090026500),(213,9999654962),(215,9298194958170220077161),(216,572013781216280623),(217,15369715918),(218,572017632728244265),(219,118205956489300),(220,116556689252436),(221,100617059360808),(222,1117016417612955768),(223,17614360247760827874246398087079804932),(224,100616522227752),(225,4685909891720541552693),(226,117110337618053),(227,819750800901324841),(228,1148556458545889493),(229,3837386676580274069545),(230,1139511322648936488),(231,1116994424627699753),(232,123709823770769),(236,138552692973661),(237,454896551270432809),(238,1153060605311434804),(239,572010482681323537),(240,66526561099861),(241,2535563671553217339956758638018564),(242,828759099600830504),(243,4686036000757518884886),(244,828753601908244520),(245,4612145433421826924584),(246,828759099466383400),(247,15034138720),(248,139102651064468),(249,3020234784),(250,119861197504711),(251,3837386691425358962720),(252,68725651185709),(253,1148557008100360244),(255,3173222820734921252885),(256,1013409977488539702),(257,463918595878346759),(258,20771337580030681127386425495774412844),(259,7896161326732369788982),(260,12819292332),(261,64079783626428661365129269),(262,12819341489),(264,118210855846020),(265,68727664525357),(266,140754602811564),(267,959367886438318120),(268,572025875844210733),(269,1139540462795194523),(270,1031393040654835765),(271,1035950524204638342),(274,69825498374197),(275,117110270369832),(277,123159731552352),(278,727940178971566247381821734952),(279,116556621946964),(280,136903425425462),(281,74960116106571150698913808),(282,17614360195764928077464281604348329988),(283,76170812957720502415564841),(285,123709353992340),(286,1031441968183803944),(289,25091328610893871687006314351854501892),(291,1139536611417161780),(293,69827377766487),(294,101165808263220),(295,1139547059529613432),(299,123709823836320),(304,69827377463343),(306,4686036000755170074677),(307,123159664304181),(308,8301967178909223223446),(309,11879456808),(317,74960116151608252793233461),(320,1035945576334688389),(321,13960265768),(323,103916265316404),(324,103916265185332),(325,101715899752500),(326,103914923008052),(327,1076469719328677989),(328,103366442385460),(329,103366442254388),(330,101166076821556),(331,103365100077108),(333,15369347124),(335,55529028624425),(336,1031441974760751156),(337,1013432525932642388),(338,959367887981904008),(342,101717106917416),(343,12416639028),(344,12416639016),(345,2150185511193899055353545326166022),(346,12415565864),(347,1139537163924963430),(348,16711622708),(352,1819512527802261548),(353,55528894382125),(354,53330340814865),(356,139103590686940),(357,123709756711120),(359,140754468741339),(362,80273543823400),(365,1031427681042202664),(366,16980418597),(367,8389361723),(378,139100906020916),(380,38387490413872933589631015),(381,69827377741879),(383,572025878663061559),(390,1031414483010682965),(391,122609976574048),(393,544994385696464934),(397,1026944424730042468),(398,29140078297108),(400,981897982156128310),(405,828750302299586646),(410,15053115172981817532478),(414,1237124),(417,1139536058171293783),(421,15369609352),(422,2150158271677774314969489547411488),(424,4021840609816753848364),(425,117110270623796),(427,138552828133500),(430,963852242866847796),(431,123709756710964),(432,1468220762757849094),(439,74961333744809005164724276),(440,127008694264015),(442,117110606323764),(443,262472608211071987804788867116),(445,8322211925),(451,6510067772),(452,1139536064413335652),(455,1139537157682937943),(456,69827377856565),(459,15053020595190753755202),(460,7858875991880922210345),(462,138553499295956),(465,25994340339658275512434692),(466,74960116151608251987828777),(470,16980582440),(471,53332622811168),(473,9371959417022582866041),(477,1026937276561686660),(478,1139547060267827320),(481,9297771570875368996948),(491,9298113876332685008950),(494,954863183070994486),(495,8486515701484524347494),(496,1144053407936053374),(499,3557105681),(500,569517103277352646072343863432),(501,1139534415615606868),(502,17181909044),(507,12396648917279309037584),(508,123709823770784),(510,4095636594410358423596),(512,76775239109147110192980021),(513,9150256165631946276916),(524,53332421550148),(527,1139533865389334624),(529,7896161326732369723446),(533,1139528367697166352),(535,16711860310),(539,4685968447862754172966),(543,1139536064412590180),(544,1153060607929049303),(545,2150190460839210897409972111556612),(546,68010194902612204447858742),(550,101166076813364),(551,382836208453361669),(552,64379912048927321551708201),(553,4685941425714160394281),(554,4685860351023115575332),(555,103366442246196),(561,563003285842878496),(563,562984041973194793),(570,1761487),(573,572025875844210729),(583,1139528367697477686),(585,544992185599828009),(587,515044718053547161498277707908),(590,122408425186410819356295234),(598,311992929939422362203222278210),(599,64078381673879059237888041),(600,117110202990646),(611,262470492037476332793393168428),(615,4095636603756207259692),(616,314473645979548500905083387948),(627,12281348129),(632,15369609380),(637,2576128492271862535370161540005929),(640,103366442131508),(651,69822142816288),(653,1139528365683712054),(656,14765695028),(659,101166680801332),(670,140204712501300),(675,1639378441399271468),(677,81922609545268),(678,1026921880177770548),(681,136903493189684),(683,9445868003702574022860),(687,968375085693034548),(695,125906363392052),(699,9150404803663116795957),(701,959370087072161844),(705,21103644608692307258302842932247756832),(727,8389304373),(731,3837386691972967055367),(743,12349341831),(752,38387453524891684802445374),(771,1823994134176776196),(773,1842008532686258180),(774,468429892288651341),(775,16980386014),(776,3350793),(780,8389402686),(783,141304223744096),(784,1143996227424780340),(785,3350807),(789,3252517),(792,16912310325),(794,3252519),(802,1819512527466643500),(805,14352044320389790793794),(819,3318087),(821,14942340130748496445506),(823,14610298737421724516418),(825,9371981942711529709673),(828,3318097),(832,1148541615004549255),(856,15503843494),(867,6510256181),(880,15503990919),(889,140752589668497),(894,544996034964398118),(916,2150098844208105591415721020260358),(927,15101100168),(944,15369773189),(952,3557163040),(964,31435797989182994966487072),(972,68727664844845),(1004,69827377741886),(1006,68726255427661),(1007,69825297276990),(1011,34088551882774),(1012,572013781216305193),(1013,116558367064148),(1018,123707407384712),(1029,8522967772538641825847),(1042,1116974629257904180),(1046,17282012711237326575327518455906025508),(1047,963872030854643752),(1057,69825498669118),(1065,10134519894),(1067,314470321470415540720478142508),(1069,69827377766453),(1070,32989040254996),(1072,87970997764241),(1073,69827377725500),(1074,1121512867863625780),(1076,69822679760934),(1086,1000287592003346619396503273478),(1089,55528894382085),(1093,32989040255012),(1096,572010484829143110),(1102,222108462850094),(1105,69822679785510),(1118,53332018757652),(1121,572008833883758630),(1122,53332153114644),(1123,53332622876704),(1139,1035929079432134672),(1142,563017030140862524),(1147,1013430876867526816),(1151,1040401339421220919),(1153,100616052572296),(1155,69827377668156),(1157,12282134673),(1160,571987392802971689),(1162,1153061707440578720),(1163,1153045214095081632),(1165,101165808402565),(1166,16711950520),(1168,140754468774076),(1179,139103322153108),(1180,1876173),(1182,69827377872958),(1184,138550679412790),(1185,138553900974141),(1188,121502545199136),(1189,69825297080375),(1193,1026937276561793160),(1197,69825498669088),(1198,572010485097603104),(1201,3837386693623241170985),(1205,16980287693),(1206,1117015317564457080),(1212,1035953266741813289),(1213,14899929223),(1221,9999671349),(1228,4685941425713019543593),(1235,468430992672219143),(1237,4464575966839121977352),(1239,3837386691975785865248),(1241,486445941273698372),(1244,69825297104955),(1245,8523595835),(1249,468430992873545735),(1251,69827377455136),(1252,123707407655060),(1253,1026940575633997924),(1259,1157564204669730870),(1261,13960265863),(1269,981902380337037398),(1271,563005484933161020),(1277,468430992873914404),(1279,463926292258414633),(1283,436895898266763281),(1287,8523849825),(1288,8389115936),(1289,127008492937366),(1290,69825498415159),(1294,3837386668332997222436),(1296,138550747054204),(1305,56628540227631),(1314,17114800312),(1327,52232909922324),(1329,17614360195764021198591594200123359236),(1330,14765695109),(1332,8523849813),(1338,14832099453),(1345,16980418724),(1346,1144032512986611838),(1349,3557179412),(1350,3691421716),(1351,68723168157716),(1360,5704704053),(1361,69823015346208),(1369,17181712591),(1371,10067542161),(1376,68723637919776),(1377,1819512527265275936),(1379,69822679785494),(1382,959374476796403762),(1392,4026925073),(1393,81917643251765),(1394,81922005327925),(1399,828750302433935505),(1402,15101239501),(1406,828744804741554312),(1409,121504558719036),(1416,139104932864184),(1429,1157562007659970644),(1431,8486529194685113376822),(1443,8389402718),(1450,68725181481013),(1453,12281954406),(1462,8389484597),(1466,64984448745712030623129641),(1469,1842030525804879918),(1490,55528894308372),(1498,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x144406b804502a1 0x1140f587c0808b 0x7e416f824281af 0x16940ab81370aee) (w 0x21740668299001e 0x6fa09bc2e50072 0x4dc1978ac1041e 0x222c318802d019a)) (q (w 0x9bc007898b10ba 0xe400580d705ca 0x2a2c4418128826f 0x9bc161800f05c6) (w 0x3340df87e68253 0x15dc42e80eb1106 0x4a40f7816305c6 0x64408b898b0586))) (q (q (w 0x3c2d280d7026e 0xe4005826f0532 0x55c429857681af 0x6940888251065e) (w 0x5dc0168a630502 0x2b941728a8f1116 0x22414c800f0b4a 0xb0c27585b70f2e)) (q (w 0x6c0a9852904de 0xe402280d70126 0xb0c00782b28223 0x4443ce807904de) (w 0x13ac2db87970842 0x9bc00d81530a52 0xe402280d70126 0xa94068821680f3)))) (q (q (q (w 0x7c48a801681a3 0x3062f681630182 0x48a051c0a303dd 0x87c1c040d7801e) (w 0x7bc0e4840f0d02 0x1143aa818301ae 0x22401c800b00f2 0x4de06b80a28223)) (q (w 0x28840a141118222 0xe400580790222 0x5462ce879e8223 0x1e603c81110e8a) (w 0xb2c2224111825e 0x60c207845f02c6 0x7bc08882e510c6 0x15da088c07910b6))) (q (q (w 0x4a407581ef02c6 0x6442d2898b158e 0xe40058143022e 0x1e40228111007e) (w 0x4a609b81118072 0x60c141828f0aad 0x128426c85f707e2 0x1e42e885a5099a)) (q (w 0x6c02281af007e 0x4a40688157022e 0x44415880390016 0x21a051c1110146) (w 0x24f42a0814f07b2 0x1e4c062885d0fb2 0x108413783090036 0x21e17285a90f2e))))) (q (q (q (q (w 0x3443c98157015d 0x21c3a282b10036 0x1e543cb8079001e 0x1e2043c0450146) (w 0x2fa03cc0a301a6 0x71408d81c101be 0xca418080fd0556 0x3440ab808905c6)) (q (w 0x21c03c81430562 0x2440f740798072 0x1e3c1d9875506f6 0xe402280790026) (w 0x3c132874a810f 0x28e42d80868123 0x1e4051812f0845 0xbe2051c039010e))) (q (q (w 0x128446185df0fbe 0x6ac2bb40af8612 0x9bc2d28ac701d6 0xe4057841f02c6) (w 0x28c1ab803f0286 0x21c03c8039008a 0x7bc10e8672810f 0x1e3c1d9800906f6)) (q (w 0xe402280790026 0xb94476822e8147 0x2fe05185a900f2 0xac405f80d903dd) (w 0xebc1a640bf810e 0x256c171813d09b2 0x3c25089bb02ba 0xe405f81910146)))) (q (q (q (w 0x28c06c841e8147 0x1e401c80bf06ae 0x1dfa043c0870562 0x28e04380790b5e) (w 0x215c24e83350bc1 0x59443e846d16f6 0x7fc0c5801510ba 0x1e5c3bf800f1086)) (q (w 0x1e5413781b1029a 0x21c3cf830900a2 0xe402280790026 0x5604380a302ea) (w 0x6c400a85290315 0x9bc3ca87970efe 0x4c043879f0612 0x4e01c804500f2))) (q (q (w 0x1e404386c70efd 0x5406c8790802b 0x4c0a182b1010e 0x181a009c0390146) (w 0x191411a80e91386 0x3341978303041e 0x1f34007815d070e 0xb43e1826f1466)) (q (w 0x166c171888b10ba 0x4c21d809b008a 0x560098421036e 0xb6009843b01a6) (w 0xc7412e80cb0465 0x152028c0390b4a 0x2a427581550092 0xc1402884b112d6)))))) (q (q (q (q (q (w 0x5741c3832f0616 0x1d2c3a980ff05c6 0x10ec06380d7005a 0xb600a8013008a) (w 0x34a024c2010e8d 0x124028c0130876 0x1084009843b005a 0x1b1c3a14015802a)) (q (w 0x12600a8051005b 0x1563c78aa10135 0x4c2cd843b0092 0x58c0ad4049802a) (w 0x1443a980130e8e 0x542cd80550092 0x1d0a024c0130876 0x12400a812f0b5e))) (q (q (w 0x166c21d801500aa 0x17c12b40158026 0x14a402b83c28093 0x4c21d803901ca) (w 0x562028c08905c6 0x15601c80451542 0xd421d82a30c1d 0x4c028805500ae)) (q (w 0x14600a822505c6 0x54597801b0059 0x1102016c0450072 0xc84016874713ae) (w 0x2cbc044834b0086 0x11401c80510ea6 0x24f2016c0150026 0x228c04883090a2a)))) (q (q (q (w 0x1460168015008a 0x1d1c39f833f00d5 0x22400d8743043a 0xe40228051165e) (w 0x1e3a016c02d002a 0x26c339801b1542 0x10ec0228015005a 0x168c01c80130b36)) (q (w 0x5fc25840138026 0x4c171885d050a 0x12bc3a140158196 0x1b1c1128742805b) (w 0x16940e7811b002a 0x26a00ac0130072 0x32c21d8015151a 0xe42d281cf0236))) (q (q (w 0x1ada00ac0ff0026 0x8941718045858a 0x14600a80850026 0x1f0c04d80210d99) (w 0x1b4042859f00a2 0x4c2cd843b002a 0x1fa411540158072 0x10ec00a8747020e)) (q (w 0xea00ac5a30026 0x1ca4010c01304a6 0xee0098bb5001e 0x6a2028c3e70025) (w 0x1d2c05b80010b16 0xec0b28bb51516 0x32c17180d30046 0x1fd408c891b00ba))))) (q (q (q (q (w 0x3c2d281cf0b3e 0x4341ac816301fe 0x10ec00980c7002a 0x462000c5a30072) (w 0x16940e7809b15c6 0xb8c2d180130072 0x10ec07f81630002 0x8dc3e14001802a)) (q (w 0x5600980390a5a 0x1e8c3e182250e95 0xe4296859f0b36 0x12400a403b8026) (w 0xec0b1810d0b3e 0x62d180010b36 0x4009829f0f25 0xb8c0af40158036))) (q (q (w 0xe400980150016 0x5601c80010286 0xd54195403b81ae 0xe643c98acd02c6) (w 0x4c0008ae505ca 0x12024c26f0072 0xc1c181888b019a 0x4c23382e5151e)) (q (w 0x16945b681cf0092 0x7bc01c80150026 0xcf2002c0010076 0x55413d811f00fa) (w 0x14435b816700e6 0x73c01d81ef000a 0xe400980010b4a 0xf8416e8454800b)))) (q (q (q (w 0x43bf80390006 0x115200ac00106ae 0x1dfc00a843f02fe 0xc1f082070026) (w 0x1400083570072 0xff41ea88908077 0xc244a585df0fbe 0xec250814d0fd2)) (q (w 0x4c1ab83e11222 0x140f782070006 0x1e7a01dc0390002 0x81c01d8003025e) (w 0x12601c8001000a 0x124004885b0f1d 0x1400181ef0076 0x5d201dc0390002))) (q (q (w 0xadc09980498002 0x81c00983570fd2 0xc01d83b3099a 0x1560008039000a) (w 0xec1d9812f040d 0x401c80050006 0x6c3bf400580aa 0x242c35f403b8002)) (q (w 0x145d280510196 0xec21f80130002 0xee000879d0072 0xea02ac01b087d) (w 0x12201dc00104ce 0x35c01dc03b099a 0x32c06d89ea8093 0x11fc01881d10596))))))) (q (q (q (q (q (q (w 0xbc4431826108be 0x1afc20a84ef0076 0x402481ef00a2 0x6040b3801e80af) (w 0x15c3cf85ed0de6 0x1240f780510d7e 0xe643c9401f8002 0xec01c8013003e)) (q (w 0x2d543bf401f8002 0x401d82f1003e 0x240a48012803f 0x20b201dc039003e) (w 0x76c1c2858b04e2 0x45c129817f0056 0xb8c0ae81230ee2 0x4c004800f00f6))) (q (q (w 0x7bc01c801f0016 0x214481402b8002 0x2e9436580cb02ce 0x2c009811700a2) (w 0xac0028039003e 0x7cc4e38350800b 0x98423f8031026a 0xbc4009839110c6)) (q (w 0xc406081448063 0x14178802b08a2 0xddc26a40058026 0x840f9813d0057) (w 0x1e1c00782e302ba 0x40f784a11376 0x14001878f0026 0x8601c801f0012)))) (q (q (q (w 0x10ac0b180850255 0x17cc000840f00a2 0x24002878d000a 0x860108039003e) (w 0x1e3c01084ef0061 0x7c00480050006 0xec01040318072 0x8401887828043)) (q (w 0xe400f8009000a 0x14bc0008054800b 0x7e0098039000a 0x14bc00f80d7022d) (w 0x860098039000a 0x632018c47b0289 0x55411d80310bda 0x6c4bc86e1081e))) (q (q (w 0x14297801f022e 0x840f780130072 0x16844bc401f8002 0x14bc00f84b10036) (w 0x7e0098039000a 0x14b401f88ff002a 0xd5c0d08013000a 0x5601c8001003e)) (q (w 0x1d84541819d0261 0xd5c0a1801503de 0x7c00980390002 0x7c10e877e802b) (w 0x11ec10540218002 0x54010801f0026 0xe400f80030802 0x11ec1d94021802a))))) (q (q (q (q (w 0x5401081ef0846 0x7c00180130002 0x11bc0f140158072 0x86401381ef021e) (w 0x105c030844f06ae 0x10fc3c987b90e92 0x14bc00a87830f62 0x7c0018013000a)) (q (w 0x168400ac0010072 0x4c2968001007e 0x1e12010c0050072 0x54002852d0b42) (w 0x87401c801f0026 0x16841ef40218042 0x14296802103de 0x401c801f0026))) (q (q (w 0x70c0f74021802a 0x1e0c3c987b900c2 0xc00a82990042 0x4002852f003e) (w 0x92000c0390026 0x227427d40058932 0x417a89208027 0x7e000823c802b)) (q (w 0x69c0e98177052d 0xb4c16c802f07fa 0x14d422980f10426 0x16a414c8007127a) (w 0xbea010c0010612 0x16a428b89c709a2 0x9e4a08b02804b 0x162017c0010155)))) (q (q (q (w 0xab40f281e9041a 0xad2018c0010382 0x65454140398002 0x440f6403b8002) (w 0x654021808909e2 0x1fc0cb40118002 0xe7400840498046 0xe401d84cd0036)) (q (w 0x143ec4011803e 0x14b450e40058612 0x1460038122803f 0x10202aca0f0fa5) (w 0x2dd202bc00100a2 0x142202cc3090a5a 0x16436280b90516 0x1b3202ec00103be))) (q (q (w 0xa2c00f825f0172 0x1740498a8302ee 0x176000859f0a92 0x84406481270365) (w 0x111c541819b0516 0x3fc23a80b10932 0x400d805d0e86 0x3cc311866880bb)) (q (w 0x146413b89a706c2 0x266443482a90ab6 0x17e18481ad036a 0x322035c1df0d91) (w 0xe0410881f50436 0x152404284130696 0xa2c143810b00d6 0x43e98a830336)))))) (q (q (q (q (q (w 0x4402b805d0ea2 0x48c02040578b36 0xe02039c00100bb 0x46c20980dd0422) (w 0x2a1412f806d0d9a 0x6b402c801f03aa 0x239a036c0010a5a 0x1b404981df10a6)) (q (w 0x1cc54181770336 0x400d80030b3e 0x2adc169804480db 0x66c01180dd08ae) (w 0x10424c8a8312f6 0x3fc0ae8123118e 0x6c003806d0e86 0x166c02a40458002))) (q (q (w 0xdbc0b0806a80ab 0x166c54187d30336 0x1d4400080550082 0x1160088057008a) (w 0x17dc237804d1279 0x13600084cd0082 0x66c12883ab092d 0x1424196849d0332)) (q (w 0x152404e815d1586 0xc240428413009a 0x1d140ef86bf02c2 0x443cb80030f3e) (w 0x1e6c00d877f099a 0x460008045000e 0x764125830d0f1d 0xc0ca803b0082)))) (q (q (q (w 0x11600080110036 0x114c026c80b071d 0x14b402640558612 0xbfc1ab830900aa) (w 0x4fa026c01b0876 0xf5c20b85a903c2 0x1343a181430a36 0x13621d801b09de)) (q (w 0x11402681a100b9 0x4400d843b000e 0x35421240458002 0xdec2378417118a) (w 0xdec231846f09b6 0xdec5a3849f02ba 0x1e2c3e284ef009b 0x4602280110036))) (q (q (w 0x1160008b2b07d9 0x1141bd85950019 0x15600885a50036 0x291415082ff0f1d) (w 0x6c11888650b2a 0x1f3402640578002 0x92c0a3404d8142 0x165452282a1009a)) (q (w 0x15402b84ef0572 0x10ba008c0010022 0x2b8435e404d86f6 0xbac0f6825104d6) (w 0x1134024804100ee 0x14440ca82b50076 0x20202ac0010036 0x15e296830908a6))))) (q (q (q (q (w 0x156402b80bd0081 0x1c0dc8055036a 0x6c00887810f0e 0x219448e40558002) (w 0x2f202bc0010036 0x17cc00a80ad0ace 0x176000829b0082 0x90405284dd0afd)) (q (w 0xd9c35881c70492 0x1ae2b283ff0dc2 0x6400b849507f1 0x8c3f58163156e) (w 0x1d8437089390a96 0x1543c2805d0b6a 0x6c3c080570f16 0xa4200cc0010022))) (q (q (w 0x414a40558002 0x176000829280af 0x38a036c00101b9 0x414440778002) (w 0x1f6000828c80f3 0x20ba03fc0011049 0x443240818002 0x2460008526810f)) (q (w 0x100a050c0010209 0x429e40a38002 0x2a600081dc814b 0x1402055c0010499) (w 0x42a640b78002 0x3060008552817f 0x15ba064c0010abd 0x40fd40cd8002)))) (q (q (q (w 0x34e000862081a3 0x62206ac0010af5 0x412340d98002 0x376000835281b7) (w 0xd72020c0010081 0x41af40df8002 0x396000854a81c7 0xae2074c001055d)) (q (w 0x407340eb8002 0x3ce000816a81cf 0x115a082c0010329 0x40c9410f8002) (w 0x45e00084e68223 0x113208fc0010a41 0x416d41278002 0x4ae00083748253))) (q (q (w 0x732061c0010185 0x40c7412f8002 0x4d600082968267 0x102000c00102f1) (w 0x1643d4403b8076 0x1b406d80ac826f 0x48400a80ad848a 0x17cc06dc131017a)) (q (w 0x5d42ca8137027f 0x104008801906f6 0x2b4090403b8076 0x166c3d68131017a) (w 0x187c00a837b02ea 0xec00c80410022 0xb4c082816c8077 0x64082803900aa)))))))) (q (q (q (q (q (q (q (w 0x4dc08340558076 0x440f780970b2a 0x58c43040ad80aa 0x1b402c81690d9a) (w 0x29a43e940bd81f2 0x16542cd8121017a 0x21a41098052817b 0xc240da855d0ab6)) (q (w 0xc4c03083b30b52 0x2472029c1ad0006 0x23c3e9412181d6 0x6c0298a690242) (w 0xec02a80ad017a 0x1b408c403b8032 0x173c055833d0046 0x7ba055c16300ab))) (q (q (w 0xec00887a30b3e 0xcc09f8040815b 0x133a019c04106f6 0x1f6449e82d905d2) (w 0x250c48340bd81e2 0x2b401985b50b3e 0x24a078c0190076 0x18401d80f10b3e)) (q (w 0xca078c0ad0032 0xc1d9803394d2 0x2b400c80f10036 0x1f4c019801881e3) (w 0x48401d87bf0b32 0x36a00cc0f1015a 0x4400c874713ae 0x1044a089068023)))) (q (q (q (w 0x6c3a180110067 0x123c01940118032 0x6400d87430022 0xc2c887508023) (w 0x6c00c80110eaa 0xd5c026824e8023 0xce0dc878a8033 0xee3cd80030f3d)) (q (w 0x2b600180610f59 0x8a04bc097020d 0xac408280cd024e 0x4a408280310022) (w 0x168c00840318022 0x1f0c24987d2819b 0xcc01880110b42 0x68400c40db8036))) (q (q (w 0xa64017401986ae 0x160a017c0cd0022 0x3c6250813d00f6 0xb24054826907d5) (w 0x58c2f980150022 0x145c0f980f10f02 0xc43c3802f022e 0x56008801b01fa)) (q (w 0x218c129825901dd 0xbac19780c50652 0x13bc019801506ae 0x33408b80310036) (w 0xdea00ac00f0022 0x167406d401b94d2 0xbc00880150036 0x542cb8010802b))))) (q (q (q (q (w 0x5650780408023 0x5400dc0e703e1 0x39c07f80be802b 0x52c016402f8022) (w 0x1e0c297805f0f0a 0x392016c0110e86 0x22408d895306da 0x3fc01680110072)) (q (w 0x14ac0e54015802a 0x167c22387bf06b2 0x3fc017896d0072 0x1e2c3da83090002) (w 0x5600880150ea2 0x2adc1c1834f0679 0xb607380850826 0x204018c1df0d7e))) (q (q (w 0x4441a780468103 0x4cc0b0833d012a 0x2240c180550236 0x204018804781ce) (w 0x5600a87450efe 0xd6429789990f45 0xc3c22380390b3e 0x1e8400080ff005e)) (q (w 0x1e043d487910022 0x8a000c0150e8e 0x200ac0d5016e 0x3a4023402f8b46) (w 0x3f457e86be8063 0x67c197803704be 0x3a404882d30062 0x45c07380dd0256)))) (q (q (q (w 0x28400a40378022 0x82415581bb0382 0x1dfa00ac2b1025e 0x6000802f006e) (w 0x30c08782110775 0xbe00880890072 0xde01c80550176 0xcb4251860d0249)) (q (w 0x15616b80b109b6 0x41848421006d 0x57402a8a14806f 0x156184884308e2) (w 0xa0c08d807d00d1 0xe4044802f1426 0x2c426d849907e2 0xdc07f83dd02ba))) (q (q (w 0x1eba017c0010842 0x2c402a84991426 0x17c00380ff0022 0x17e0178001018e) (w 0x128c30684c709f5 0x7cc058851709b6 0x1d24238815d12b6 0x31c003802f00be)) (q (w 0x1b0a017c0110002 0x14bc4bc81df0296 0xde008802f006e 0xbc01b859f165d) (w 0x8444a9402f8022 0x22408d806d00ee 0x4dc3d140378022 0xe401b405f8296)))))) (q (q (q (q (q (w 0x19203bc0ff0842 0x1d1c03b830900be 0x1e22017c001005e 0x167c024405f88da) (w 0x40c07c810b0222 0x262024c039006e 0x104c05983a500da 0x1b240b080850172)) (q (w 0xc2419681df04a2 0x1243d480ff0ea2 0x43d4815d0842 0x32c45e402f805e) (w 0x1260418161022a 0x1afa017c5a3005d 0xd0450388530092 0xb4c16b81250186))) (q (q (w 0xe1c251832d09b6 0xe404e847102ba 0x210c3cb875b0f26 0x19600887910612) (w 0x1d6c032852f00a9 0x1e6c00087970f26 0x156008802f0f22 0x70405080df00b9)) (q (w 0x4bc10482ab0376 0x3f407481230082 0x127400940658eb6 0x145c02f809d0946) (w 0x1e4c3ad80650a5e 0x1e4408b895d0f2e 0x1e6c02a87450022 0x8a000c001005e)))) (q (q (q (w 0x2340a040138222 0x1654000402385e6 0x1560d68436805f 0x42d2802f0019) (w 0xbe01c80468003 0x1e12032c0af0001 0x194017800111fe 0x417f800106f6)) (q (w 0x26cc0c2854680cb 0xdf419f80d913f6 0x18d4346822d06b2 0x19bc32583f10c56) (w 0x1ec1d784d90112 0x128429484eb03ee 0x50c1a1811702de 0xfa036c0110876))) (q (q (w 0x10ec0a1806d0b42 0x5201fc041001e 0x1e2c3a882270202 0x4020837b007e) (w 0x56000824b00ca 0x5600a83ad0081 0x5401fc24b0001 0x4d40fe819e802b)) (q (w 0xfec4ed80f3038e 0x38403a86b106ce 0x1963df80110866 0x15742ad82e70055) (w 0x14ac02a89b91546 0x1f14032815d0612 0x128400882990f6a 0x4005837b00fe))))) (q (q (q (q (w 0x67c4a48a648057 0x3a408b80dd0122 0x2c03f802b0ea2 0x54250800f0082) (w 0xae008800106f6 0x5740f9851701e1 0x541bd87870eae 0xae01f80010056)) (q (w 0x67a01fc0eb00b9 0x30401f822301c2 0x5401fc01101ce 0x13402240158056) (w 0xac00a824b0876 0x10fc3db40158002 0x2015c0110f6a 0x272a000c01500ce))) (q (q (w 0x17cc22080430272 0x1e4c02c80110002 0x16543da40158022 0x560088793002a) (w 0xc6c27480bb0275 0xdc4220801d1396 0x543d780110be6 0x443c980010612)) (q (w 0x762d18748802b 0x443db8793002a 0x172c03c8936802b 0xac1c48b110912) (w 0x1edc2f980150876 0x4a00ac0110002 0xdc1b6806901f2 0xd420782830112)))) (q (q (q (w 0xa6428880050072 0x1e4c2ca87b5002a 0x1eba009c0110002 0x1e4c0008013025a) (w 0x443c9801d0022 0x5607a81188027 0x39c000803902c6 0xae2968452803b)) (q (w 0x2bd4219806b1395 0x1ebc00880e301ce 0x1e0c00e82990056 0x44009800100c2) (w 0x1d2407489c8803b 0x1843c180e7003a 0x4e00880130002 0x4c3da81210001))) (q (q (w 0xd40ba40138022 0x29d408f401d899a 0xb5200ec001003a 0x3fc064811d1236) (w 0x5a01bc03902c6 0x58c48b40438272 0x10400085f3081e 0x42668175008b)) (q (w 0xe40558000809b 0xa402583a280ab 0x69c0eb81d310d2 0x2f40f382530097) (w 0x1340078309000a 0x16009852f018e 0x16d4207802711ed 0x142d1800102c6))))))) (q (q (q (q (q (q (w 0x12a002c055009a 0x2f401281e70646 0x418480530346 0x1342d48799001e) (w 0x4c02a852f018e 0x9600e80050efe 0x1bf42ad82eb0409 0x16841558795034a)) (q (w 0x3f43ee8a110602 0x45c0748517138e 0x143bf80250846 0x133402a8799018e) (w 0x74009800f0002 0x16a002c04d0b52 0x42ca82eb120e 0x29a43c5401d808a))) (q (q (w 0x1400e800c804b 0x58c0738014800b 0x168405383de802b 0x76431847f08d6) (w 0x17cc55982cf0085 0x2aa021c0010082 0x10ec021814301d2 0x82021c0050002)) (q (w 0x4c29782fb094e 0x9c2194021800a 0x39c01080e70b6a 0x2ac02a804301d2) (w 0xbac0d140218002 0x72013c0050056 0x108c08b89c705d6 0x3c0108787004e)))) (q (q (q (w 0x4030843b099a 0x14bc02185a90f32 0x4e002801300aa 0x7621d83bd0001) (w 0x2bd40de82eb01ed 0x10400081630b52 0x940098005003a 0x4c002801d0082)) (q (w 0x52000c0010242 0x11c00140058072 0x4401c87b50f72 0x38442940138002) (w 0x5607380890236 0x38404f401d8072 0x1fc01c80890236 0x7400580218842))) (q (q (w 0x22408d401d8082 0x26bc2568a5f0196 0x25c0ae80b100be 0x44c294803701fe) (w 0xdec00c84eb000e 0x7401c80130066 0x166c3e940258002 0xcc00c8025004f)) (q (w 0x34200ec001003a 0x85403a80170986 0x5e0b885e5014a 0x2aa012c0510039) (w 0x401281070072 0x240178032804b 0x401280130a52 0x65a010c0210057))))) (q (q (q (q (w 0x3ec04f802f8222 0x105c05140378072 0x11624f8b468087 0x33c19480230581) (w 0x19bc076844305d6 0x105c04589ef0cd6 0xbac0ae846308de 0xdc5774023808a)) (q (w 0x10c01186c902c2 0x4c00e8007012e 0xe43a887c50a22 0x84019802b0112) (w 0x1f4c0478001004a 0x2312009c0010056 0x22c1cb860b019e 0xbac231846f13de))) (q (q (w 0xcfc1f4401d82ba 0x584024826b0826 0x105c10140218112 0x42d181508047) (w 0xc3398008804b 0x144401280310066 0x9600080110026 0x94000859d0fa5)) (q (w 0x167c3e140138026 0x96000879f0026 0xe401e80d300ad 0x48c056402b8002) (w 0xac000842106f6 0xa012c007004a 0x560128039002a 0x1040028123012d)))) (q (q (q (w 0x1c00080030016 0x1e6a002c025002a 0x1efa00ac001004e 0x143e980130b32) (w 0x45ad40058002 0x302002c0050026 0x4e0008421007a 0x11400e80210d99)) (q (w 0x6401187cd02fa 0x4c3c785950f72 0x164c3e181090f5a 0x4e0088001000a) (w 0x4c19e80fb005d 0x16942ca800d0112 0x164c3aa800702fa 0x142c88001000a))) (q (q (w 0x1e7a002c0050b2e 0xfc3e9800b0036 0x1e3c0398001000a 0x1e000800f0f5a) (w 0x2e00380170081 0x401980871489 0x406b8096801b 0x4e1838618801f)) (q (w 0x1c006800f0015 0x5a401686cc800f 0xfc3cf87d300c6 0x140008007006a) (w 0x2c04780068017 0x1c006878e800f 0x1c40b940078002 0xd8433486670c22)))))) (q (q (q (q (w 0x258c4ff8029009e 0x6b400f817b1356 0x400281530226 0x1084003400b8022) (w 0xcfc0c38092801b 0x19ac12f84190016 0x19e41f883cf07ee 0x57456184db00be)) (q (w 0x14bc00484710162 0x1f3400280070002 0x14bc004809b0ef6 0x1c00280010f72) (w 0xec08385a30022 0x1f4c3dc852f0012 0x14000800d000e 0x258c3e1400b8022))) (q (q (w 0x1ee4086812d06b2 0xec0088001000a 0x1f4c29780090136 0x4400280010f72) (w 0xec2d1800d000e 0x1f4c3dc852f0012 0x3400280010016 0x52004c011000e)) (q (w 0x2e00680090006 0x4c02289ef0169 0xbac231846f00de 0x14003815d06f6) (w 0x1ed43b987c5000b 0x2c008800d0006 0x2400187510f52 0x23c004859d001a)))) (q (q (w 0x1e2ca80038012 0x1ee43bd87cd0009 0x4400080070f3e 0x400187ad028e) (w 0xa000c0030b22 0x10242 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  intro h14 h28 h32 h44 h58 h59 h64 h76 h79 h100 h108 h116 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),Z2046,Z3321⟩,⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2356,Z3754⟩,⟨(R u76 Z546 76),Z1553,(R (R Z2565 u58 58) u178 178),Z4013⟩,⟨Z899,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 (R Z2911 u116 116) 120),Z4115⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1106 85),Z2117,Z3428⟩,⟨(R u79 Z344 79),Z1358,Z2388,Z3865⟩,⟨Z618,(R u32 Z1614 32),(R (R Z2618 u59 59) u179 179),Z4032⟩,⟨Z933,(R u101 Z1895 101),(R u123 (R u121 Z3040 121) 123),Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R Z429 u137 137),(R u21 Z1452 21),(R u79 Z2421 79),Z3909⟩,⟨(R (R u14 Z697 14) u142 142),Z1729,Z2770,Z4052⟩,⟨Z970,(R u101 Z1937 101),Z3198,Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u56 56),Z2330,Z3644⟩,⟨Z495,(R u32 Z1511 32),(R Z2483 u108 108),Z3992⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1787 u36 36),(R Z2830 u56 56),Z4086⟩,⟨Z1027,(R u101 Z1986 101),(R (R Z3237 u59 59) u191 191),Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u85 Z1073 85),(R u120 Z2051 120),Z3326⟩,⟨(R u100 (R u76 Z187 76) 100),Z1326,Z2367,Z3773⟩,⟨(R u79 Z555 79),(R u32 Z1560 32),(R (R (R Z2589 u113 113) u116 116) u122 122),Z4017⟩,⟨Z904,(R u37 Z1875 37),(R u57 Z2926 57),Z4119⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3489⟩,⟨Z369,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3870⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2649,Z4037⟩,⟨Z943,(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57),Z4138⟩⟩,⟨⟨Z88,(R u85 Z1167 85),Z2276,Z3546⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1470 u157 157),(R u79 Z2428 79),Z3915⟩,⟨(R u79 Z761 79),(R u100 Z1749 100),(R u120 Z2790 120),Z4057⟩,⟨Z984,Z1957,(R (R Z3206 u122 122) u125 125),Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1224 120),(R u14 Z2336 14),Z3651⟩,⟨Z505,(R u32 Z1515 32),(R Z2487 u108 108),Z3998⟩,⟨Z830,(R u100 Z1798 100),(R u120 Z2840 120),Z4090⟩,⟨(R Z1039 u116 116),(R u101 Z1997 101),(R u120 Z3295 120),(R Z1039 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1078 21),(R u100 Z2055 100),Z3359⟩,⟨Z285,(R (R Z1336 u89 89) u122 122),(R Z2378 u78 78),Z3817⟩,⟨(R u76 Z603 76),(R u79 Z1591 79),Z2594,Z4023⟩,⟨Z921,(R u37 Z1880 37),(R u123 (R u121 Z3026 121) 123),Z4124⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3498⟩,⟨Z403,(R u76 Z1428 76),Z2411,Z3899⟩,⟨(R u14 Z681 14),Z1659,Z2700,Z4042⟩,⟨Z954,(R u37 Z1908 37),(R u57 Z3118 57),Z4142⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u37 Z2287 37),Z3606⟩,⟨Z469,(R (R Z1496 u89 89) u125 125),Z2444,Z3982⟩,⟨(R u79 Z774 79),(R u100 Z1754 100),(R u120 Z2794 120),Z4062⟩,⟨Z990,(R u37 Z1961 37),Z3211,Z4165⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u57 Z1242 57),(R u14 Z2342 14),Z3666⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1519 14),Z2547,Z4002⟩,⟨(R u21 (R u1 Z849 1) 21),Z1808,(R u120 Z2888 120),Z4094⟩,⟨(R u21 Z1046 21),Z2011,Z3302,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u57 Z2070 57),Z3418⟩,⟨(R u79 Z331 79),Z1341,Z2382,Z3823⟩,⟨(R (R u76 Z614 76) u108 108),(R u79 Z1599 79),Z2606,Z4027⟩,⟨Z927,(R u101 Z1889 101),(R u123 (R u121 Z3036 121) 123),Z4128⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R (R Z2169 u108 108) u122 122),Z3505⟩,⟨(R u1 Z408 1),(R u76 Z1436 76),(R u79 Z2415 79),Z3904⟩,⟨(R u14 Z690 14),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z4047⟩,⟨Z962,(R u37 Z1913 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4147⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),(R u101 Z2311 101),Z3635⟩,⟨Z479,(R u32 Z1504 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3986⟩,⟨(R u32 (R u14 Z791 14) 32),Z1765,Z2806,Z4082⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1972 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1256,Z2346,Z3694⟩,⟨(R u76 Z542 76),(R (R Z1547 u78 78) u96 96),Z2557,Z4007⟩,⟨Z894,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 (R Z2907 u116 116) 120),Z4100⟩,⟨(R u21 Z1057 21),(R u100 Z2042 100),Z3317,(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1064 85),(R u120 Z2047 120),Z3322⟩,⟨(R u76 Z184 76),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3755⟩,⟨(R u76 Z547 76),(R u32 Z1554 32),(R (R Z2566 u58 58) u178 178),Z4014⟩,⟨Z901,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2923 57),Z4116⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1107 85),Z2135,Z3430⟩,⟨(R u79 Z346 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2390,Z3866⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1620 32),(R (R Z2619 u59 59) u179 179),Z4033⟩,⟨Z934,(R u101 Z1896 101),(R u123 (R u121 Z3041 121) 123),Z4134⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R u79 Z2424 79),Z3910⟩,⟨(R u79 Z753 79),Z1732,Z2771,Z4054⟩,⟨Z971,(R u101 Z1938 101),Z3200,Z4153⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1215 120),Z2332,Z3645⟩,⟨(R u76 Z499 76),(R u32 (R u14 Z1512 14) 32),(R Z2484 u108 108),Z3995⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1788 u36 36),(R u120 Z2837 120),Z4087⟩,⟨Z1036,(R u101 Z1987 101),(R Z3261 u125 125),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 (R Z1075 u69 69) 85),Z2052,Z3327⟩,⟨(R u14 Z258 14),Z1328,Z2369,Z3774⟩,⟨(R u79 Z556 79),(R u32 Z1562 32),(R (R Z2590 u113 113) u116 116),Z4018⟩,⟨Z906,(R u37 Z1876 37),(R u57 Z2927 57),Z4121⟩⟩,⟨⟨(R u1 Z39 1),Z1128,(R (R Z2142 u58 58) u170 170),Z3491⟩,⟨Z400,(R Z1388 u89 89),(R Z2406 u15 15),Z3871⟩,⟨(R (R Z669 u69 69) u78 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2651,Z4039⟩,⟨Z944,Z1905,(R u57 Z3111 57),Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1168 85),(R u37 Z2278 37),Z3557⟩,⟨Z459,(R u85 Z1475 85),Z2429,Z3916⟩,⟨(R u79 Z768 79),(R u100 Z1750 100),(R u120 Z2791 120),Z4058⟩,⟨Z985,Z1958,(R (R Z3207 u122 122) u125 125),Z4159⟩⟩,⟨⟨Z139,(R u120 Z1227 120),(R u14 Z2339 14),Z3661⟩,⟨Z512,(R u32 (R u14 Z1516 14) 32),(R u57 Z2490 57),Z3999⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1799 100),(R u120 Z2841 120),Z4091⟩,⟨(R Z1040 u116 116),(R u101 Z1998 101),Z3296,(R Z1040 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),(R u120 (R u100 Z2056 100) 120),Z3372⟩,⟨Z286,(R (R Z1337 u89 89) u122 122),(R Z2379 u78 78),Z3820⟩,⟨(R u76 Z608 76),(R u79 Z1595 79),Z2600,Z4024⟩,⟨Z923,(R u37 Z1882 37),(R u123 (R u121 Z3027 121) 123),Z4125⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1133 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3500⟩,⟨Z404,(R u76 Z1430 76),(R u79 Z2412 79),Z3900⟩,⟨(R u14 Z683 14),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨Z956,(R u37 Z1910 37),Z3129,Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1187 32),(R u37 Z2290 37),Z3610⟩,⟨(R u14 Z476 14),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3983⟩,⟨(R u79 Z775 79),Z1755,Z2796,Z4063⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1969 37),Z3226,Z4166⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1245 57),Z2343,Z3668⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1520 14),Z2548,Z4003⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R u120 Z2900 120),Z4097⟩,⟨(R u21 Z1049 21),Z2020,(R u120 Z3304 120),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1103 85),(R u57 Z2074 57),Z3424⟩,⟨(R u79 Z334 79),Z1352,Z2383,Z3824⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1601 u96 96),Z2613,Z4028⟩,⟨Z929,(R u101 Z1890 101),(R u123 (R u121 Z3037 121) 123),Z4130⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1143 21),Z2170,Z3506⟩,⟨(R u1 Z414 1),(R u76 Z1440 76),Z2416,Z3905⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4048⟩,⟨Z967,(R u101 Z1932 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨(R u65 Z117 65),Z1194,(R u101 Z2317 101),Z3639⟩,⟨(R Z483 u12 12),(R u14 Z1506 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3989⟩,⟨(R u14 Z792 14),Z1782,Z2823,Z4083⟩,⟨Z1016,(R u37 Z1974 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1016⟩⟩,⟨⟨(R u100 Z177 100),Z1288,(R u14 Z2347 14),Z3696⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1549 u78 78) u96 96),Z2560,Z4008⟩,⟨Z896,(R (R u100 Z1866 100) u108 108),(R u120 (R Z2908 u116 116) 120),Z4101⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u100 Z2043 100) 120),Z3318,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1068 85),(R u100 Z2048 100),Z3323⟩,⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2361,Z3756⟩,⟨(R u76 Z548 76),(R u32 Z1557 32),(R (R Z2567 u58 58) u178 178),Z4015⟩,⟨Z902,(R u37 Z1873 37),(R u57 Z2924 57),Z4117⟩⟩,⟨⟨Z35,(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3445⟩,⟨(R Z349 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3867⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2620 u59 59) u179 179),Z4034⟩,⟨Z936,(R u101 Z1898 101),Z3052,Z4135⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),(R u79 Z2426 79),Z3911⟩,⟨(R u79 Z755 79),(R Z1734 u36 36),(R Z2776 u56 56),Z4055⟩,⟨Z972,(R u101 Z1939 101),Z3204,Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1218 120),(R u14 Z2333 14),Z3647⟩,⟨(R u76 Z500 76),(R u32 Z1513 32),Z2485,Z3996⟩,⟨(R u79 Z812 79),(R u100 Z1796 100),(R u120 Z2838 120),Z4088⟩,⟨(R Z1037 u116 116),(R u101 Z1995 101),(R u120 Z3292 120),(R Z1037 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1076,(R u120 Z2053 120),Z3328⟩,⟨(R u14 Z261 14),Z1331,Z2372,Z3810⟩,⟨(R u76 Z594 76),Z1571,(R (R (R Z2591 u113 113) u116 116) u122 122),Z4020⟩,⟨Z908,(R u37 Z1878 37),(R u57 Z2928 57),Z4122⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495⟩,⟨Z401,Z1422,(R Z2408 u15 15),Z3872⟩,⟨(R u14 Z672 14),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2656,Z4040⟩,⟨Z945,(R u37 Z1906 37),(R u57 Z3112 57),Z4140⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1169 85),(R u37 Z2281 37),Z3559⟩,⟨(R u14 Z465 14),(R u85 Z1481 85),Z2435,Z3917⟩,⟨(R u79 Z772 79),(R u100 Z1752 100),(R u120 Z2792 120),Z4059⟩,⟨Z988,(R u37 Z1959 37),(R (R Z3209 u122 122) u125 125),Z4160⟩⟩,⟨⟨Z141,(R Z1229 u96 96),Z2340,Z3663⟩,⟨Z528,(R u14 Z1517 14),Z2511,Z4000⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),(R u120 Z2842 120),Z4092⟩,⟨(R Z1041 u116 116),(R u101 Z1999 101),(R u120 Z3298 120),(R Z1041 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1081 21),(R u120 Z2057 120),Z3378⟩,⟨(R (R Z297 u69 69) u78 78),(R (R Z1338 u89 89) u122 122),(R Z2380 u78 78),Z3821⟩,⟨(R u76 Z612 76),(R u79 Z1596 79),Z2601,Z4025⟩,⟨Z924,(R u37 Z1885 37),(R u123 (R u121 Z3028 121) 123),Z4126⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1140 21),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3501⟩,⟨Z405,(R u76 Z1434 76),Z2413,Z3901⟩,⟨(R u14 Z684 14),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨Z957,(R u37 Z1911 37),Z3158,Z4145⟩⟩,⟨⟨(R u1 Z104 1),Z1188,(R Z2299 u173 173),Z3613⟩,⟨(R u14 Z477 14),(R u32 Z1501 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3984⟩,⟨(R u79 Z776 79),Z1758,Z2797,Z4064⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1970 37),Z3227,Z4167⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1248 57),(R u14 Z2344 14),Z3670⟩,⟨(R u79 (R u76 Z539 76) 79),Z1533,Z2551,Z4004⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1848 100),(R u120 Z2905 120),Z4098⟩,⟨(R u21 Z1050 21),Z2026,(R u120 Z3307 120),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1104 85),(R u57 Z2080 57),Z3425⟩,⟨(R u79 Z335 79),Z1353,Z2385,Z3825⟩,⟨(R (R u76 Z616 76) u108 108),(R u32 Z1608 32),(R (R Z2615 u59 59) u179 179),Z4029⟩,⟨Z930,(R u101 Z1891 101),(R u123 (R u121 Z3038 121) 123),Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),Z2188,Z3517⟩,⟨(R u1 Z415 1),(R Z1442 u96 96),(R u79 Z2417 79),Z3907⟩,⟨(R (R u14 Z693 14) u142 142),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4049⟩,⟨Z968,(R u101 Z1933 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1196 32),(R (R Z2325 u105 105) u125 125),Z3641⟩,⟨(R u76 Z488 76),Z1507,Z2464,Z3990⟩,⟨(R u32 (R u14 Z793 14) 32),Z1784,Z2824,Z4084⟩,⟨Z1020,(R Z1983 u167 167),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1020⟩⟩,⟨⟨(R u76 Z178 76),Z1305,(R u14 Z2348 14),Z3703⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R Z1550 u78 78) u96 96),(R (R Z2562 u58 58) u178 178),Z4011⟩,⟨Z897,(R (R u100 Z1867 100) u116 116),(R u120 Z2909 120),Z4102⟩,⟨(R u85 Z1060 85),(R u100 Z2044 100),Z3319,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1069 85),(R u120 (R u100 Z2049 100) 120),Z3325⟩,⟨(R u100 Z186 100),Z1325,Z2366,Z3767⟩,⟨(R u79 Z551 79),(R u32 Z1558 32),(R (R (R Z2588 u113 113) u116 116) u122 122),Z4016⟩,⟨Z903,(R u37 Z1874 37),(R u57 Z2925 57),Z4118⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3488⟩,⟨Z353,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z3868⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2643 u113 113) u116 116),Z4036⟩,⟨Z941,(R u101 Z1901 101),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4136⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R (R Z2218 u105 105) u108 108),Z3525⟩,⟨(R u65 Z443 65),(R u21 Z1462 21),(R u79 Z2427 79),Z3913⟩,⟨(R u79 Z760 79),(R Z1735 u36 36),(R Z2777 u56 56),Z4056⟩,⟨Z983,(R u101 Z1940 101),(R (R Z3205 u122 122) u125 125),Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1221 120),Z2335,Z3649⟩,⟨(R u76 Z501 76),(R u32 (R u14 Z1514 14) 32),(R Z2486 u108 108),Z3997⟩,⟨(R u76 Z821 76),(R u100 Z1797 100),(R u120 Z2839 120),Z4089⟩,⟨(R Z1038 u116 116),(R u101 Z1996 101),Z3293,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1077 21),(R u120 (R u100 Z2054 100) 120),Z3351⟩,⟨(R Z270 u5 5),(R Z1335 u89 89),(R Z2377 u78 78),Z3816⟩,⟨(R u76 Z599 76),(R Z1579 u15 15),(R (R Z2592 u113 113) u122 122),Z4021⟩,⟨Z920,(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4123⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),Z2161,Z3496⟩,⟨Z402,(R u76 Z1423 76),Z2409,Z3898⟩,⟨(R u14 Z677 14),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2662,Z4041⟩,⟨Z946,(R u37 Z1907 37),(R u57 Z3117 57),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1171 85),(R u37 Z2284 37),Z3560⟩,⟨(R u14 Z466 14),(R u85 Z1487 85),Z2439,Z3981⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),(R u120 Z2793 120),Z4060⟩,⟨Z989,(R u37 Z1960 37),(R Z3210 u122 122),Z4161⟩⟩,⟨⟨Z153,(R u57 Z1239 57),Z2341,Z3665⟩,⟨Z532,Z1518,Z2541,Z4001⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1801 100),Z2858,Z4093⟩,⟨(R u21 Z1044 21),Z2009,(R u120 Z3301 120),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u57 Z2067 57),Z3412⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1339 u89 89) u122 122),(R Z2381 u78 78),Z3822⟩,⟨(R (R u76 Z613 76) u108 108),(R u79 Z1598 79),Z2604,Z4026⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3029 121) 123),Z4127⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1141 21),(R (R Z2168 u105 105) u122 122),Z3503⟩,⟨Z406,Z1435,Z2414,Z3902⟩,⟨(R u14 Z687 14),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨Z959,(R u37 Z1912 37),Z3166,Z4146⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1190 32),(R u101 Z2304 101),Z3632⟩,⟨(R u14 Z478 14),(R u32 (R u14 Z1503 14) 32),(R (R Z2459 u64 64) u176 176),Z3985⟩,⟨Z777,Z1763,Z2804,Z4081⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1971 37),Z3231,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1251 57),(R u14 Z2345 14),Z3689⟩,⟨(R u76 Z541 76),Z1544,Z2553,Z4006⟩,⟨Z883,(R u100 Z1857 100),(R u120 (R Z2906 u116 116) 120),Z4099⟩,⟨(R u21 Z1052 21),(R (R Z2034 u36 36) u56 56),(R Z3313 u96 96),(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1105 85),Z2086,Z3427⟩,⟨(R u79 Z343 79),Z1355,Z2387,Z3854⟩,⟨(R (R u76 Z617 76) u108 108),(R u32 Z1609 32),(R (R Z2616 u59 59) u179 179),Z4031⟩,⟨Z932,(R u101 Z1894 101),(R u123 (R u121 Z3039 121) 123),Z4132⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),(R u79 Z2418 79),Z3908⟩,⟨(R (R u14 Z695 14) u142 142),Z1712,Z2753,Z4051⟩,⟨Z969,(R u101 Z1936 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4151⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1199 32),Z2329,Z3642⟩,⟨(R u76 Z489 76),(R u14 Z1510 14),(R Z2482 u108 108),Z3991⟩,⟨(R u32 Z797 32),Z1785,(R Z2829 u56 56),Z4085⟩,⟨Z1021,(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1021⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2349 14),Z3752⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z1552 u78 78) u96 96),(R (R Z2563 u58 58) u178 178),Z4012⟩,⟨Z898,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 (R Z2910 u116 116) 120),Z4114⟩,⟨(R u85 Z1061 85),(R u120 Z2045 120),Z3320,(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
