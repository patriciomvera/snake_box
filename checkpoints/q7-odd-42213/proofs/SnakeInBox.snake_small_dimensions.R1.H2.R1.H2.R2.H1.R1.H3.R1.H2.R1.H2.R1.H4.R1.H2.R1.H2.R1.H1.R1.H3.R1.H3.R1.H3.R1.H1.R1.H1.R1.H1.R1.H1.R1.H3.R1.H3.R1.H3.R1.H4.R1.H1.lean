import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s2720984 : Store4 := (node (node (node (node (node (lf 57349) (lf 1613893) (lf 811059) (lf 57349)) (node (lf 3556941829) (lf 7583965201) (lf 9445881521099733975230) (lf 3556941829)) (node (lf 1315079681447600132) (lf 53332690001999) (lf 123157516910646) (lf 1315079681447600132)) (node (lf 16174686353) (lf 66527500755045) (lf 16174686353) (lf 16174686353))) (node (node (lf 13221568645) (lf 127008023109831) (lf 1859763) (lf 13221568645)) (node (lf 47832446984199) (lf 1098999269854691476) (lf 3326211) (lf 47832446984199)) (node (lf 15503581351) (lf 17114587355) (lf 139653010145376) (lf 15503581351)) (node (lf 32988905898004) (lf 16712081641) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 13355901063) (lf 6241787981) (lf 16577781975) (lf 13355901063)) (node (lf 1253401) (lf 9076770979996205891734) (lf 3326271) (lf 1253401)) (node (lf 1532077) (lf 15504023779) (lf 1532077) (lf 1532077)) (node (lf 1107989974220161190) (lf 62129856897103) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 13892722831) (lf 7449862223) (lf 17114816731) (lf 13892722831)) (node (lf 6241624097) (lf 4501428942933745877018) (lf 3211631) (lf 6241624097)) (node (lf 4228243495) (lf 56631493189671) (lf 4228243495) (lf 4228243495)) (node (lf 499765) (lf 1974385) (lf 499765) (lf 499765)))) (node (node (node (lf 1204357) (lf 1459221259950268420) (lf 2056437) (lf 1204357)) (node (lf 99516071190661) (lf 132506252353741) (lf 141304358969585) (lf 99516071190661)) (node (lf 15369347237) (lf 69825364418639) (lf 1835104) (lf 15369347237)) (node (lf 3959873587) (lf 66528037642341) (lf 3959873587) (lf 3959873587))) (node (node (lf 13221798021) (lf 5436399625) (lf 2040053) (lf 13221798021)) (node (lf 10268893319) (lf 1761367) (lf 3227941) (lf 10268893319)) (node (lf 127005875364007) (lf 1843297) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098981675319574676) (lf 7584194637) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 1140924421) (lf 7315628109) (lf 9445854497302812360920) (lf 1140924421)) (node (lf 17593863946248) (lf 16711885015) (lf 3293509) (lf 17593863946248)) (node (lf 4094042157) (lf 486445941139456068) (lf 4094042157) (lf 4094042157)) (node (lf 9076653868811560468630) (lf 69826438291503) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 3025491222364862709779) (lf 14966972615) (lf 8188166204) (lf 3025491222364862709779)) (node (lf 999903581619536014) (lf 6510321755) (lf 3252619) (lf 999903581619536014)) (node (lf 7449600047) (lf 468430992672604198) (lf 7449600047) (lf 7449600047)) (node (lf 69823216705591) (lf 508967238012370992) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 2483101701) (lf 1630279) (lf 2056439) (lf 2483101701)) (node (lf 810731505810817156) (lf 1761491) (lf 141304291786976) (lf 810731505810817156)) (node (lf 125906229502117) (lf 140202833862875) (lf 2031736) (lf 125906229502117)) (node (lf 12148170899) (lf 132506789404901) (lf 12148170899) (lf 12148170899))) (node (node (lf 2617434119) (lf 57179973926920) (lf 2007221) (lf 2617434119)) (node (lf 118207768879239) (lf 51682885648454) (lf 3309863) (lf 118207768879239)) (node (lf 96768164659336) (lf 53332622835744) (lf 96768164659336) (lf 96768164659336)) (node (lf 1499191) (lf 13429734148748914294828) (lf 1499191) (lf 1499191))) (node (node (lf 84122371432583) (lf 15906480325) (lf 1153058410315186392) (lf 84122371432583)) (node (lf 972865490711134356) (lf 136903762043033) (lf 3244363) (lf 972865490711134356)) (node (lf 11879686309) (lf 9003074085041039229124) (lf 11879686309) (lf 11879686309)) (node (lf 12685107355) (lf 132507192058063) (lf 12685107355) (lf 12685107355))) (node (node (lf 7748434236364146507923) (lf 6510223439) (lf 69826438225983) (lf 7748434236364146507923)) (node (lf 6509830161) (lf 794717) (lf 117657408552976) (lf 6509830161)) (node (lf 12819226791) (lf 131407143297191) (lf 12819226791) (lf 12819226791)) (node (lf 12819325111) (lf 9445818464107210014928) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 4630814725) (lf 5839052807) (lf 2056419) (lf 4630814725)) (node (lf 30238247673863) (lf 14430134419) (lf 3195139) (lf 30238247673863)) (node (lf 56628540137479) (lf 15101321431) (lf 136353804124246) (lf 56628540137479)) (node (lf 1482805) (lf 16175145191) (lf 1482805) (lf 1482805))) (node (node (lf 11208302727) (lf 1695949) (lf 16712130743) (lf 11208302727)) (node (lf 12282159239) (lf 119311441649815) (lf 3309867) (lf 12282159239)) (node (lf 127555161342088) (lf 9445746397716005191840) (lf 127555161342088) (lf 127555161342088)) (node (lf 30239925518358) (lf 130307497500845) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 10268844169) (lf 7449747535) (lf 1007707) (lf 10268844169)) (node (lf 4093911067) (lf 136904298930329) (lf 3211615) (lf 4093911067)) (node (lf 15906349229) (lf 9003074083391570215076) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 140203773452495) (lf 1548349) (lf 1548349))) (node (node (lf 3556941843) (lf 7583965261) (lf 69826371108926) (lf 3556941843)) (node (lf 15100813457) (lf 123160135155916) (lf 100067638165556) (lf 15100813457)) (node (lf 11879702673) (lf 9076843046387410583718) (lf 11879702673) (lf 11879702673)) (node (lf 140200551833775) (lf 1007715) (lf 140200551833775) (lf 140200551833775))))) (node (node (node (node (lf 155655) (lf 6778626117) (lf 679987) (lf 155655)) (node (lf 99516071190675) (lf 101553901350691461298487312) (lf 9445881521099197104318) (lf 99516071190675)) (node (lf 1315106069726666756) (lf 69825498701911) (lf 131953610063926) (lf 1315106069726666756)) (node (lf 3691421747) (lf 7047274597) (lf 3691421747) (lf 3691421747))) (node (node (lf 13221601413) (lf 127008023044231) (lf 1728691) (lf 13221601413)) (node (lf 10268893331) (lf 1098997070428668052) (lf 3350935) (lf 10268893331)) (node (lf 12282290311) (lf 14967038159) (lf 131956697071716) (lf 12282290311)) (node (lf 103915996995749) (lf 1941613) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 13356032135) (lf 7315529805) (lf 16577781943) (lf 13356032135)) (node (lf 13745439023113) (lf 9076798002144061472918) (lf 3350935) (lf 13745439023113)) (node (lf 1532079) (lf 15436906723) (lf 1532079) (lf 1532079)) (node (lf 1107989974220161174) (lf 69826572574799) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 7674566190327676371080) (lf 7449731087) (lf 17114816699) (lf 7674566190327676371080)) (node (lf 12819112087) (lf 14967087323) (lf 3244399) (lf 12819112087)) (node (lf 3154436111) (lf 61029808136231) (lf 3154436111) (lf 3154436111)) (node (lf 499757) (lf 62129856946257) (lf 499757) (lf 499757)))) (node (node (node (lf 1204359) (lf 15369609413) (lf 2007267) (lf 1204359)) (node (lf 10268876933) (lf 132506252353681) (lf 141304358969569) (lf 10268876933)) (node (lf 12148056197) (lf 12913153249393756520526) (lf 1867876) (lf 12148056197)) (node (lf 3691405331) (lf 7584161893) (lf 3691405331) (lf 3691405331))) (node (node (lf 1543577607) (lf 57179973926980) (lf 16712114357) (lf 1543577607)) (node (lf 12282175639) (lf 52232641470487) (lf 3309861) (lf 12282175639)) (node (lf 127005338427527) (lf 53332622934096) (lf 127005338427527) (lf 127005338427527)) (node (lf 1098977826827436180) (lf 7584194605) (lf 1098977826827436180) (lf 1098977826827436180))) (node (node (lf 1677795333) (lf 14832771277) (lf 1153058410315284712) (lf 1677795333)) (node (lf 17593863929864) (lf 14564384921) (lf 3342661) (lf 17593863929864)) (node (lf 4094009381) (lf 486445941139456036) (lf 4094009381) (lf 4094009381)) (node (lf 4228358203) (lf 13503521126143398363182) (lf 4228358203) (lf 4228358203))) (node (node (lf 10134659219) (lf 16040714439) (lf 8188035132) (lf 10134659219)) (node (lf 1318945) (lf 761947) (lf 3187075) (lf 1318945)) (node (lf 4058562945784431820814) (lf 495453140528185382) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 69823216672815) (lf 508966138500743216) (lf 69823216672815) (lf 69823216672815)))) (node (node (node (lf 4630585349) (lf 5839118407) (lf 2023651) (lf 4630585349)) (node (lf 1237015) (lf 1794259) (lf 141303889133792) (lf 1237015)) (node (lf 125906229436549) (lf 15101321435) (lf 2080894) (lf 125906229436549)) (node (lf 12550856883) (lf 136904835916005) (lf 12550856883) (lf 12550856883))) (node (node (lf 4764917767) (lf 57179973910536) (lf 17114800375) (lf 4764917767)) (node (lf 118209782161559) (lf 51682885648406) (lf 3195179) (lf 118209782161559)) (node (lf 127555161342116) (lf 53332488618016) (lf 127555161342116) (lf 127555161342116)) (node (lf 34638307581975) (lf 132507057823949) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 10268778631) (lf 15906611405) (lf 1153058410180968664) (lf 10268778631)) (node (lf 972861642219094152) (lf 16711950553) (lf 3293515) (lf 972861642219094152)) (node (lf 12685025453) (lf 9003074085041039229092) (lf 12685025453) (lf 12685025453)) (node (lf 16845873339) (lf 132507192058031) (lf 16845873339) (lf 16845873339))) (node (node (lf 1220629) (lf 7583965263) (lf 69827176546398) (lf 1220629)) (node (lf 53328528744465) (lf 761933) (lf 125353990062096) (lf 53328528744465)) (node (lf 16040452263) (lf 9076870068535266394310) (lf 16040452263) (lf 16040452263)) (node (lf 140200551866551) (lf 9445818464107210014896) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 9463472261) (lf 6912794631) (lf 2056403) (lf 9463472261)) (node (lf 47830433718279) (lf 14161584277) (lf 3227907) (lf 47830433718279)) (node (lf 1324087980348203014) (lf 140202833862863) (lf 125359358771296) (lf 1324087980348203014)) (node (lf 32988906012708) (lf 16712016103) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13355786375) (lf 1794255) (lf 17114783975) (lf 13355786375)) (node (lf 14429642887) (lf 9076798002144061571270) (lf 3326251) (lf 14429642887)) (node (lf 127555161325704) (lf 9445746397715736690848) (lf 127555161325704) (lf 127555161325704)) (node (lf 34088551759894) (lf 131957301805228) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 95117487743109) (lf 6375989319) (lf 1007675) (lf 95117487743109)) (node (lf 6241345557) (lf 1117015867454570648) (lf 3318163) (lf 6241345557)) (node (lf 3288719399) (lf 9003074085041038983332) (lf 3288719399) (lf 3288719399)) (node (lf 4094124085) (lf 140203773452463) (lf 4094124085) (lf 4094124085))) (node (node (lf 1677893637) (lf 62128917192781) (lf 141304358887615) (lf 1677893637)) (node (lf 1351717) (lf 1826911) (lf 1474612) (lf 1351717)) (node (lf 16174686383) (lf 9076870068535266164902) (lf 16174686383) (lf 16174686383)) (node (lf 17114325175) (lf 1007699) (lf 17114325175) (lf 17114325175))))) (node (node (node (node (lf 141838207991812) (lf 5167947781) (lf 67076786634802) (lf 141838207991812)) (node (lf 10268876947) (lf 132506252353743) (lf 9445881518900173848766) (lf 10268876947)) (node (lf 12148121765) (lf 69825498701903) (lf 139650191573046) (lf 12148121765)) (node (lf 3959857203) (lf 7584161895) (lf 3959857203) (lf 3959857203))) (node (node (lf 11074183301) (lf 117661570228358) (lf 9224480056518695862450) (lf 11074183301)) (node (lf 100615582834835) (lf 1098999269451923604) (lf 3211529) (lf 100615582834835)) (node (lf 15503646887) (lf 17114587351) (lf 131956831289446) (lf 15503646887)) (node (lf 846776247694688404) (lf 7584194661) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 1122313) (lf 6241755205) (lf 16577650871) (lf 1122313)) (node (lf 17593863946260) (lf 9076798001593970114710) (lf 3178821) (lf 17593863946260)) (node (lf 12483674284) (lf 1876069) (lf 12483674284) (lf 12483674284)) (node (lf 1107986125593821334) (lf 69826572574767) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 7674638256168252850316) (lf 4058707078566841466894) (lf 16846119099) (lf 7674638256168252850316)) (node (lf 14966841505) (lf 1810525) (lf 3285391) (lf 14966841505)) (node (lf 7449468967) (lf 495453140528414790) (lf 7449468967) (lf 7449468967)) (node (lf 12685099180) (lf 508967238281003088) (lf 12685099180) (lf 12685099180)))) (node (node (node (lf 9798992004) (lf 15369543813) (lf 2007251) (lf 9798992004)) (node (lf 12147957909) (lf 6107619411) (lf 141304358904033) (lf 12147957909)) (node (lf 15369412773) (lf 12913288357932669026382) (lf 1884262) (lf 15369412773)) (node (lf 12282405043) (lf 8121032805) (lf 12282405043) (lf 12282405043))) (node (node (lf 2617319431) (lf 43985163288584) (lf 2007269) (lf 2617319431)) (node (lf 14429659287) (lf 47834326425623) (lf 3211559) (lf 14429659287)) (node (lf 127005875298439) (lf 53332622934048) (lf 127005875298439) (lf 127005875298439)) (node (lf 9002857884217955877012) (lf 7315693645) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 1677860873) (lf 15906513101) (lf 1153058410315284696) (lf 1677860873)) (node (lf 720660063086346376) (lf 136904298930391) (lf 3162443) (lf 720660063086346376)) (node (lf 7315234853) (lf 468429893160960036) (lf 7315234853) (lf 7315234853)) (node (lf 4501284810151336230938) (lf 13503584177088541343790) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 14161191059) (lf 13893165199) (lf 7248511036) (lf 14161191059)) (node (lf 2214797329) (lf 6510321741) (lf 3219847) (lf 2214797329)) (node (lf 11879702695) (lf 128108608413863) (lf 11879702695) (lf 11879702695)) (node (lf 1432179320012849198) (lf 141303419363565) (lf 1432179320012849198) (lf 1432179320012849198)))) (node (node (node (lf 2483200005) (lf 6912860231) (lf 2023635) (lf 2483200005)) (node (lf 30238247673875) (lf 1728659) (lf 3162371) (lf 30238247673875)) (node (lf 1368103) (lf 123710025162959) (lf 123159664394326) (lf 1368103)) (node (lf 12282388627) (lf 15638257893) (lf 12282388627) (lf 12282388627))) (node (node (lf 4765048839) (lf 745551) (lf 16712130791) (lf 4765048839)) (node (lf 12282159251) (lf 47834259308566) (lf 3244331) (lf 12282159251)) (node (lf 1044931881714614408) (lf 141302345490593) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 34088551858214) (lf 132507057823917) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 9731907717) (lf 5436465223) (lf 2056315) (lf 9731907717)) (node (lf 972865490711134344) (lf 15101272217) (lf 3342667) (lf 972865490711134344)) (node (lf 15906250925) (lf 8707908163813707907236) (lf 15906250925) (lf 15906250925)) (node (lf 12819325083) (lf 140203907735759) (lf 12819325083) (lf 12819325083))) (node (node (lf 1677893651) (lf 62128917192783) (lf 69827176546366) (lf 1677893651)) (node (lf 10805780625) (lf 15101305051) (lf 1245208) (lf 10805780625)) (node (lf 16040583343) (lf 9076870068535266394278) (lf 16040583343) (lf 16040583343)) (node (lf 17114325179) (lf 8892402629997261095088) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 10000343173) (lf 56630687948871) (lf 2056371) (lf 10000343173)) (node (lf 47832447000599) (lf 1098999269854691524) (lf 3252619) (lf 47832447000599)) (node (lf 1324114368627269638) (lf 17114603743) (lf 126458870415456) (lf 1324114368627269638)) (node (lf 32988906012692) (lf 16175145189) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 13355835527) (lf 14631420108) (lf 17114783959) (lf 13355835527)) (node (lf 14429905047) (lf 8191327264458147414166) (lf 3211583) (lf 14429905047)) (node (lf 163831125229612) (lf 6913040483) (lf 163831125229612) (lf 163831125229612)) (node (lf 105015642742935) (lf 1957999) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 112161729912964) (lf 7449731143) (lf 8523833435) (lf 112161729912964)) (node (lf 4093911061) (lf 1794139) (lf 3228003) (lf 4093911061)) (node (lf 4228259887) (lf 1892455) (lf 4228259887) (lf 4228259887)) (node (lf 499771) (lf 1080995317645164718) (lf 499771) (lf 499771))) (node (node (lf 3556974613) (lf 7584096337) (lf 140204578824383) (lf 3556974613)) (node (lf 29140078338053) (lf 53332690034775) (lf 117659824472116) (lf 29140078338053)) (node (lf 132503030849681) (lf 1908841) (lf 132503030849681) (lf 132503030849681)) (node (lf 17114325167) (lf 1007667) (lf 17114325167) (lf 17114325167))))) (node (node (node (node (lf 1106053) (lf 6778560517) (lf 2023669) (lf 1106053)) (node (lf 12147925139) (lf 132505178595473) (lf 9408965512754617893054) (lf 12147925139)) (node (lf 11611185285) (lf 69825364451415) (lf 1753174) (lf 11611185285)) (node (lf 3557187603) (lf 8121032807) (lf 3557187603) (lf 3557187603))) (node (node (lf 13221666949) (lf 126457663250566) (lf 16712114405) (lf 13221666949)) (node (lf 118207768879251) (lf 1098999269854576788) (lf 3178789) (lf 118207768879251)) (node (lf 15503515783) (lf 17114587343) (lf 15503515783) (lf 15503515783)) (node (lf 1098981675319574692) (lf 62129722662989) (lf 1098981675319574692) (lf 1098981675319574692))) (node (node (lf 1677795335) (lf 7315497029) (lf 2039929) (lf 1677795335)) (node (lf 13745371906056) (lf 15101272279) (lf 3227973) (lf 13745371906056)) (node (lf 3288703013) (lf 59930162274341) (lf 3288703013) (lf 3288703013)) (node (lf 1107989974220062870) (lf 69826438291535) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 7674638256168252850312) (lf 14027448519) (lf 8188166236) (lf 7674638256168252850312)) (node (lf 999887088542466190) (lf 6510321755) (lf 3342703) (lf 999887088542466190)) (node (lf 4228243471) (lf 495453140528414758) (lf 4228243471) (lf 4228243471)) (node (lf 1564735) (lf 508967238281003056) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1409359877) (lf 125358017388676) (lf 2007219) (lf 1409359877)) (node (lf 12147925125) (lf 5839151123) (lf 141303956250849) (lf 12147925125)) (node (lf 15369281669) (lf 12913288357382577635406) (lf 1966192) (lf 15369281669)) (node (lf 12550840499) (lf 8121098345) (lf 12550840499) (lf 12550840499))) (node (node (lf 4764803079) (lf 57179302821896) (lf 16443547829) (lf 4764803079)) (node (lf 100615582834823) (lf 52232641372183) (lf 3227943) (lf 100615582834823)) (node (lf 1035927981531652230) (lf 436900847076114464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1098981675319459988) (lf 7315693613) (lf 1098981675319459988) (lf 1098981675319459988))) (node (node (lf 9739988966106397196292) (lf 14832738501) (lf 1121531563521933528) (lf 9739988966106397196292)) (node (lf 7969714099905612644488) (lf 123709622509721) (lf 3195211) (lf 7969714099905612644488)) (node (lf 7315365933) (lf 486445941139210276) (lf 7315365933) (lf 7315365933)) (node (lf 12819341499) (lf 140203907735783) (lf 12819341499) (lf 12819341499))) (node (node (lf 14161207443) (lf 1712209) (lf 2089087) (lf 14161207443)) (node (lf 6509830169) (lf 6510321741) (lf 1179664) (lf 6509830169)) (node (lf 12819243183) (lf 127008828350631) (lf 12819243183) (lf 12819243183)) (node (lf 1432213954964701230) (lf 141303419347121) (lf 1432213954964701230) (lf 1432213954964701230)))) (node (node (node (lf 4630683653) (lf 6912925767) (lf 2023603) (lf 4630683653)) (node (lf 47830433718291) (lf 14698602707) (lf 3187075) (lf 47830433718291)) (node (lf 56628540203047) (lf 140202833862871) (lf 126458199326806) (lf 56628540203047)) (node (lf 12550824083) (lf 136905372803303) (lf 12550824083) (lf 12550824083))) (node (node (lf 10134560903) (lf 181425459019852) (lf 16712130775) (lf 10134560903)) (node (lf 14429642899) (lf 51682885550102) (lf 3260715) (lf 14429642899)) (node (lf 127554490237064) (lf 8302034753247350751392) (lf 127554490237064) (lf 127554490237064)) (node (lf 34088551858198) (lf 132507057627309) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 10268778629) (lf 6376005711) (lf 1040507) (lf 10268778629)) (node (lf 972865490711117960) (lf 16711884953) (lf 3178833) (lf 972865490711117960)) (node (lf 12684992677) (lf 9003056068993060733092) (lf 12684992677) (lf 12684992677)) (node (lf 16845889723) (lf 140203907735727) (lf 16845889723) (lf 16845889723))) (node (node (lf 29138736029715) (lf 6510223437) (lf 69827176415294) (lf 29138736029715)) (node (lf 15100813465) (lf 15101305037) (lf 126454038577176) (lf 15100813465)) (node (lf 8781505959783715618958) (lf 8781695141208057757862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12819292335) (lf 9445818464106941382832) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 11074084997) (lf 56630687883271) (lf 1859795) (lf 11074084997)) (node (lf 47832446984211) (lf 990910679371776148) (lf 3293443) (lf 47832446984211)) (node (lf 11745419399) (lf 14967070935) (lf 131956428636256) (lf 11745419399)) (node (lf 29140413874196) (lf 16712016101) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 11208417415) (lf 5436448837) (lf 17114783927) (lf 11208417415)) (node (lf 118209782145159) (lf 9076798002144061571222) (lf 3277119) (lf 118209782145159)) (node (lf 1433773) (lf 194620404039779) (lf 1433773) (lf 1433773)) (node (lf 855784546461073558) (lf 69826572574823) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 11745239183) (lf 5302181903) (lf 8523833403) (lf 11745239183)) (node (lf 6241394709) (lf 6376104027) (lf 3309933) (lf 6241394709)) (node (lf 7449485359) (lf 61029808365607) (lf 7449485359) (lf 7449485359)) (node (lf 4094074925) (lf 1144046262788145326) (lf 4094074925) (lf 4094074925))) (node (node (lf 29138736029701) (lf 6510223377) (lf 9445881521099734106334) (lf 29138736029701)) (node (lf 55528894275589) (lf 69825498701915) (lf 1490998) (lf 55528894275589)) (node (lf 16174686381) (lf 62129454243941) (lf 16174686381) (lf 16174686381)) (node (lf 1144019321196298414) (lf 811091) (lf 1144019321196298414) (lf 1144019321196298414))))))
set_option maxRecDepth 65536 in
private def p2720984 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a293c2170561 0x6ba0dfc1bf082e 0x70a0d2c1a5081e 0x115c23b41c7831a) (w 0x14ae1fd84768a53 0xd6a296c2ed0659 0x40a1aac3550816 0x1424a8497094e)) (q (w 0x105c210837486b7 0x14c604e80c48a5f 0x322299c3bf08e9 0xff40db4535809a) (w 0x14e620182b28a6f 0xa7e153840d053d 0xafa153c183036d 0x14f6056853b887a))) (q (q (w 0x28e05180a90019 0xaf615e84150585 0x1142161c33d06c9 0x133a20ac453080e) (w 0x10a4224445189da 0x114e0fe81448893 0x142a29fc3ff0561 0x11ca2a0c511073e)) (q (w 0xc6415f454388ae 0x151e1fd84728a8b 0x115c23a45498562 0x153608281448a97) (w 0x6d22a7c183033d 0x134a0b1c16702c6 0x4f411b84b909b6 0x154609181c482cf)))) (q (q (q (w 0x15222a9c0870019 0x12ea12fc25f04c6 0xa82131c13d0946 0x10041a644bb8522) (w 0x14f6192853c869b 0x6a22a4c40f0389 0x5440a24555831a 0x494221837a82a3)) (q (w 0x7ce0f981448aaf 0x4f22acc43f0389 0x10cc22644b98972 0xbc40f0846a8ab7) (w 0x154e04785528abb 0x10922afc45708d5 0x1144270446588ca 0xcca2b0c3cb046e))) (q (q (w 0x15340d5456385e2 0x15960c1819a8a9b 0xac22b3c3f90695 0x63c0a245698606) (w 0x15b620081b48ad7 0x7fa2b7c1830369 0x39e07480e703aa 0x1c20eac4a30941)) (q (w 0x55c0a240718322 0x71c0d581a903e2 0x64c0a241ff831a 0x128e22b84668943) (w 0x8922b8c42b0895 0x15ce021832504d2 0x8f22bac27d0665 0xfdc1f98267076e))))) (q (q (q (q (w 0x11fc204844a876f 0xdc41b684350ae6 0xfdc0aa83f08ae7 0x15e6214844a8aef) (w 0xada2bdc4630289 0x15fe181857d813a 0x122c0c0930191 0x119224dc49d0936)) (q (w 0xe8c1fa4465852e 0x160e1238466893b 0x70e09484a10385 0x32250c18d034d) (w 0x4840a245858322 0x16261d284668b0f 0xd2225ac4b50279 0x134411b458b87f2))) (q (q (w 0x6a4085858489a3 0x74c2a641af835e 0xfec235454d883a 0x16361dc83528b0b) (w 0x32a2c7c1570351 0x125400245918096 0x27415a4495892e 0x164e04982b6892f)) (q (w 0x6e22cac4570b11 0xb9415045978306 0x84006459980e6 0x4ec2118191054a) (w 0x6bc08281530356 0xa54006459b8aa6 0x6ac212810b0b3b 0xbe42cd856b0aa6)))) (q (q (q (w 0xb2411282390476 0x4840d7844f0a9a 0x10ac1b7836d086a 0x6e20d7c0430aa6) (w 0x153615a836f8806 0xd5a0d7c329035d 0x2742a6456b841a 0x166e164844e8a9b)) (q (w 0x6742cfc3fd08d5 0x168e2cd82248b43 0x169603e81e10339 0x169e27f818309ea) (w 0x113a2d4c1830b49 0x65421245ab8852 0xc0c19645ad852a 0x16c60fa84868b5f))) (q (q (w 0x169c27e854d09f1 0x13d41088115024a 0x13fa0d7c221035e 0x10a42d144f9824a) (w 0x10d4021836d035e 0x13f616b85aa835f 0x13f22d1c2d1089d 0x6be0d7836d086a)) (q (w 0x11a22d3c291057d 0x13622d9c3ab03be 0xc3c228c23708a2 0x16c623185b0861f) (w 0x113a2dac3fb0561 0x55c0f245b7884e 0x16e6178857482af 0x16ee17880f10659)))))) (q (q (q (q (q (w 0x14842dec2d30829 0x15ce1b681af0ae6 0xdb421a82d30b55 0xa8a1b6c1af0a42) (w 0x122c28445ab8522 0xdb60d7857306da 0x9361fb824d07e5 0xd921f9c4290b35)) (q (w 0x166e15a857387fe 0x11ca2dfc2810461 0xb4c22645c1877e 0xc5415d45c38852) (w 0x171e19e83668b8b 0x172602080430389 0x59a2e5c26b07bd 0xda22e6c3c70792))) (q (q (w 0xd041ba45cf87fe 0x174e18c833a8ba3 0xc5614283150675 0x34219dc3a508d1) (w 0xa7a00ec0d5003a 0x73c0ab45d585ca 0xad20abc1ab0352 0x85c15b45d78b9e)) (q (w 0x176e16385a68bb3 0x5422eec2170569 0x234151415182de 0xa0614082328bbf) (w 0x178620584210355 0x178e21882910bbd 0x7ca0eac1d50009 0x50c0f241f383f2)))) (q (q (q (w 0x10bc08981aa8287 0x71c0b881c483f3 0x110c0e34171831a 0x163e2c781aa838f) (w 0xda229dc3170a75 0x179e10b85e5867a 0xdca0b8c17103fd 0xf5c2bd41ff8682)) (q (w 0x114c1ebc4850902 0x17a621d83cf0b62 0x15ec0a281f50901 0x120c20884848bd7) (w 0xfce21b83f28907 0x15aa242c2cb0bc5 0x10c42ef456b885a 0x178e1c185e68bbf))) (q (q (w 0x97a0e1c4430385 0x127c002425f8612 0x1624c8004893f 0x4f224cc4b30279) (w 0x133411b413d896e 0x12de26782368967 0x8da266c4d3046d 0x137419f423789aa)) (q (w 0x12ce27584b2867f 0x1262002c4ed0009 0x13b425b449989da 0x12a627484a8896f) (w 0x131a257c4e9095d 0x13a419f44c789d2 0x4f6272813c867f 0x127a264c4db0991))))) (q (q (q (q (w 0x136c266449f89b6 0x130626184c0899b 0x320e1c1c3037d 0xde2052c0af014a) (w 0x130e09280af8886 0xa261d9828907e1 0x118c2c781e50351 0x60c0ce43f1883a)) (q (w 0xa3c10c849a899f 0xfc2269c2b3056e 0xfe423343f18812 0x9f411944d58696) (w 0x137604a849a89b7 0x9d613a827b046d 0x254272c18b036d 0x13ae17f832c89d3))) (q (q (w 0x13aa276c403036d 0x23c15044eb85d2 0x179e03a849e8b1f 0x17b619e83bf06c9) (w 0xd2226ec09909b9 0x115c19d45ef874a 0x7bc09e84be8be3 0x10120f7c1cb027b)) (q (w 0x116c23544bf8312 0x121a2fac1dd0be7 0x57c23a45f7887a 0x12cc26b45f982ba) (w 0x5740ad81ba89af 0x8fc2c584668bf7 0xcc1b445fd875a 0x96c13083648067)))) (q (q (q (w 0xce01880328bff 0xd221fbc3cf07ed 0x9c42684601867a 0xcc412c84728c07) (w 0x5242344605860a 0x162c2344607875e 0xebc2b386068c13 0x121c1e784928c0f)) (q (w 0x117c23a460b8902 0x18414380648c1b 0x133426f83b08c1f 0x133627383ca8763) (w 0x137e1e9812906e9 0xb12308c419090d 0x81c11746138522 0xa8c127820e8c2b))) (q (q (w 0x2404386178542 0x8ee11d82f88013 0xcb217cc201045d 0x93c11e461985e2) (w 0xdd230dc2a10546 0x12241e7847f0832 0x10641b9461d872e 0xf3c0d7861f88fe)) (q (w 0x6be24483970c3a 0x13421ebc1fd07ad 0xa8217fc30505fe 0x8f230ec2910592) (w 0xfaa18fc31f0646 0x9ac24343eb874a 0x188e22c84668c43 0x32299c4570a65))))))) (q (q (q (q (q (q (w 0xeb41a446258532 0x9541b246278406 0x13841e6462984b2 0xdcc1b683748c57) (w 0x18621b6c43308de 0x6c02e462d81de 0x6fa00dc06500ce 0xefc2a1405d8126)) (q (w 0x19e245855a80cb 0x151616780ad0a89 0xb0415f8269044d 0x18be21b82990ab7) (w 0x14407a80a901a9 0xf0410a836480a3 0x85605880d48153 0x6a2318c5e106ad))) (q (q (w 0x173c29346338862 0x79c04981bf022a 0x85c1c385290bb2 0xed408883528b9f) (w 0x10d41cb844a8c6b 0x18e614882c08c6f 0x18ee04b809b03a9 0x84c12fc25f04c9)) (q (w 0x12a426842658786 0xa0602682808c7b 0x18fe19e837f0695 0xa82320c3410849) (w 0x10a4321c29d004e 0x191e07780c48c8b 0x11fa324c10d0349 0x14f2325c43b079e)))) (q (q (q (w 0x8ba29ec2910596 0x133a326c0cf008a 0x12a4081464f83c2 0xafc13482c08ca3) (w 0x10dc16482be8ca7 0x3d402c80cc8cab 0x195e077853081eb 0x93e150824f0545)) (q (w 0x196615d8041057d 0x196e21b82910592 0xeea32ec0bb0589 0xa5c32c465f82b2) (w 0x19861cd844e852f 0x12ea331c2270575 0x4da25dc08d0596 0x10e42db4665824a))) (q (q (w 0x19a60b283cc8ccf 0x113621482d70899 0x712335c4310355 0x234335466d824a) (w 0x19be07b80d08cd7 0x9e010802701a5 0x6aa2d3c4450b4d 0x6aa338c18d085e)) (q (w 0x19ce217810d0106 0x6e2338c10d0ce1 0x88c31245398a72 0xafe22082bd057e) (w 0xdca312c4430381 0x10ec1bd46758876 0x7ac0b34677879e 0xb4c224467983d2))))) (q (q (q (q (w 0xda40b2811a8893 0xd04261467b86ca 0x119c122822a8cfb 0x2a213cc3a904f2) (w 0x21c03840a9870a 0xe3c2924071852a 0x2ac0df4525870e 0x1a0622b855c8cff)) (q (w 0x12d233ec3950cf9 0x53423646518ca2 0xad2341c1df0336 0xd605081b9006a) (w 0x157a342c2d900cd 0x2fc2a8468785ca 0x154609485d0817f 0x6aa2a3c5470565))) (q (q (w 0x91c11545d18846 0xe84244844a8d13 0x1a3616680668d17 0x1a3e27e84170cd5) (w 0x1a4622b830308e5 0x1a4e192843d0bb5 0x89234ac0ed0195 0x113a34bc37504d6)) (q (w 0x85c2be46998872 0x110c2a8457d8606 0x112c205836c8aa3 0xdb62448397079e) (w 0x187234dc3a107e5 0xa4432a461d8852 0x12ee21884ba8cab 0x17921b6c43b06d9)))) (q (q (q (w 0x10ec0d745e58702 0x163e218858e835f 0x17b205fc445017d 0x10c400445ed86fe) (w 0x18be005862e8013 0x181a34ec3890bdd 0x8e411d4147828e 0x99618482648477)) (q (w 0xdea303c43b0c15 0x19ca1bbc3770826 0xa54004437b8322 0x17f612085fc8013) (w 0x179a132c27304c9 0x2f427f45e780f6 0x19ce07f819e8c17 0xad234fc4390895))) (q (q (w 0x85c04bc28f012e 0x5742b683668d43 0x85c1b2415d82be 0x31a2b6c33d06cb) (w 0x136418646a3813a 0xe9c1a446a5896e 0x6e21a4c3ff0406 0x3421d3c09f0316)) (q (w 0xcca353c0a70106 0x9fe178827f01e2 0x148e1c7838d0a45 0xcea354c3db090d) (w 0xfa22b3c3a50ace 0x11ca0adc15b02ca 0x11d2355c45d060e 0xc240b345378a6e)))))) (q (q (q (q (q (w 0x12c408e46ad860e 0x127c25c46af893e 0x1ace29781c48d63 0x1a7c22584330a09) (w 0x12d4257811a8897 0x199e1cf86668237 0x4ca35ac1d5046d 0x169a00fc139003e)) (q (w 0x541ad45a78166 0xf921adc19b033a 0x1ade1e1847304ae 0x1ae618082fd09a1) (w 0x6da336c4430cd9 0x14a235dc183013a 0xec11246bd8606 0x1afe1c883748077))) (q (q (w 0x198a32ec2230cb9 0x1b0621b865b0522 0x8aa361c3ab02cd 0x8441bb46c5842e) (w 0x1b2604e85388d8f 0x164e0e482110b25 0x1b2e0dc8403092d 0x125a366c09f0565)) (q (w 0xd2a367c09d09da 0x19fa1a5c14b029e 0x103c0e0467f83f6 0x87c05085d68da3) (w 0x40425484b48baf 0x101c20b81a68203 0x1760f3805c834f 0x89a254c26309cd)))) (q (q (q (w 0x115c23446d38086 0x15e621c85788dab 0x12c22d1c4370b45 0x17b2258c67b093e) (w 0xf411345ed842e 0x25604a80c48daf 0x11ca2e7c3030b9d 0xcda182c305078e)) (q (w 0xac236cc319058e 0x1b6e10b828d060e 0x98a141c4d70505 0xb7c23344d782ca) (w 0x5240b346dd88b2 0xbc01686ca8293 0x1264256402f813a 0x119c12083e48dbf))) (q (q (w 0x96c11546e18752 0x176a371c20104ae 0x1b7c08e46e5817a 0x1b9622286e48dbf) (w 0x126a373c1150375 0x4642eb46e98142 0x1bae24984828baf 0xd9e0b0816906cd)) (q (w 0xfa2376c04505f1 0x1a921f4c26104ae 0x87c15a46ef8dba 0x150a378c63b03aa) (w 0x6342ac46f384ba 0x1bd622d84688ab3 0x156627f85590a25 0x1bde11b821903a9))))) (q (q (q (q (w 0x8da37cc12d06f1 0x72c23b46fb88ba 0xd0433a46fd88be 0x11b237fc391079e) (w 0x27c0344247848e 0x1c0604f82b480d3 0x10ec1a083cf0d7d 0x139604f84e48d7f)) (q (w 0x1a9222dc45b097d 0x7ec31244bf8cf2 0xe7421786308e07 0xed41a94631821a) (w 0x19ea382c39d0212 0x86415a40338066 0x7f435447078142 0xef424146a98876))) (q (q (w 0x5ec0bf81448e13 0x10bc08684a08e17 0x7dc0f881448e1b 0x12b419e867a83e3) (w 0x11fe135847e83ef 0x19ee19083270479 0x139408ec1610239 0x2e400643a7874e)) (q (w 0x8aa388c0b50e1f 0x5340cd42418482 0x1c4e1e283e68337 0x12f624c84bd03d9) (w 0xde2337c0ab0cdd 0x4e234bc39b0d2e 0x9ac0a2817f0076 0x14bc26181750b96)))) (q (q (q (w 0x64c21081bf0736 0xdd201dc439038a 0xb94236471587a6 0x1c66121822a8e2f) (w 0x1c6e1d0848f0829 0x1c4a2c4c58b0b11 0x10d4330458b8bf2 0x1b0e1d486c28cc3)) (q (w 0x17aa0adc15b0d5d 0xb6438d43d787ae 0x17ae219868a85b3 0xea345c3bd06ed) (w 0x49434b4713824a 0x101c20983568d2f 0x6fc23d852e8e3b 0x3238fc1250cda))) (q (q (w 0xe6c38f47218b92 0x16de1cf85b68e47 0x6e40f7c16103dd 0x2e421c86968e4b) (w 0xcc25786b88d2f 0x1ac608c86b08067 0x712345c2110d15 0xe14286472780d6)) (q (w 0x161c1ed83748e53 0x14322c3c43b028a 0x110c359472b870e 0x1a2e08a868a8d67) (w 0x3520fac1f508a5 0xb2c2d340ab8156 0xd261c5834888a7 0x1b0226fc44309bd)))))))) (q (q (q (q (q (q (q (w 0x62c03445a78592 0x57608b815c80d3 0x1832001c003074d 0xe0c2b6418b83d2) (w 0x1a614780688707 0xe9e208841d0391 0x104638583b70b0d 0xef40e481e708f1)) (q (w 0x24c1bc83770842 0x110c2b482b30422 0xe1c28e441d8606 0x146e1c6851a88f3) (w 0xbe2281c38f0a05 0x9414f42f98422 0x494391803a804b 0x5be0b781448077))) (q (q (w 0xef41bb852f0b25 0xfec295847303ce 0x10762218303083a 0x340f881070cc9) (w 0xb82083c0b9016a 0xb86183828d08ba 0x3fc33982070699 0xa341a484d0869b)) (q (w 0x6721a4c2b309a6 0x1b1c3674185830a 0x1b9c04e8537077a 0x364034445d813a) (w 0x584023804b0d5e 0x6e435180c5099e 0x1a604e81830d76 0x14e4269c68b0a8d)))) (q (q (q (w 0x14ae181809d0afe 0x107229bc20b0479 0x1bda2b4c399024a 0x15b611982310406) (w 0x8ba262c4c50411 0xec34f4587847e 0x84031403b8736 0xaca010c20f0046)) (q (w 0x18e1838023851a 0x180a107c28f0d99 0x14b6296833109d6 0x22e042808b0019) (w 0x191a266c2630999 0x192a2c9c09d00fa 0xa3429343118622 0x183607685348c07))) (q (q (w 0x1c22323c6af0371 0x274367859b03ce 0x19ce03580908ccb 0xada345c7290a1d) (w 0x199604e866505f6 0x5f609f817d0035 0xcca27bc0ef09ed 0xcce13b82ef85de)) (q (w 0x149a00dc0610035 0xbba2e0c5c107f6 0x874161427b84f6 0x17c0be42ef8782) (w 0x11cc0b483ca80bf 0xcb4174827482fb 0x84c1a442758662 0xcc604982b285d3))))) (q (q (q (q (w 0x18aa1a4c09f0dd1 0xe0c2f184b702ca 0x1c1c016836e8707 0x141478700805b) (w 0x8c4009804f094a 0x4e10b85d70456 0x142a027c2170cc9 0x18ec265428f871a)) (q (w 0xf2e2f6851286df 0x1852239c4ed0bb9 0x1a8425844a58096 0x6cc1b544b1842e) (w 0x11c42cd41b38b36 0x132e04e86cf0bb2 0x14102804b045d 0x98418686a509b2))) (q (q (w 0x125c2cd82b7051a 0x1a8410b809d0bae 0xba617482b6861b 0x13662f38591093d) (w 0x13b6089820d06b1 0x164622f81e908ed 0x5cc1b8826b07b9 0x120c20d83a7058a)) (q (w 0x112a0b9c43f0902 0x4941cd87230a92 0xf7636981be874f 0xaea0fcc08f03f1) (w 0x7fa225c291058e 0x103415d41ff87a2 0x126c17584d08577 0xc4c17a83368a93)))) (q (q (q (w 0x18a412b853e866f 0xb0419182268a7f 0xae42e482248583 0xdd41bc81c507a2) (w 0xde608b85c68647 0x722113c659044d 0x101c36845c78086 0xaee20382ba8b93)) (q (w 0x19d22f1c3850d89 0x15322f6c3d90442 0x1afa10fc119043e 0x128a021c6ff0086) (w 0x5d4359461585e2 0x70e09f81290386 0x7e00f817f03e1 0x110c389846f074d))) (q (q (w 0x906122824083e3 0xa7a185c4510615 0xb04229429f8e2e 0xb2c14884450166) (w 0x8041a3829e8583 0xd1e12d8166853f 0x46608c821b06d5 0xefc299805d0b35)) (q (w 0x86e173862280bb 0x170a125c24b0671 0xce2219c48b0866 0xa442a2433985ea) (w 0x10b415144518882 0xb1c14e45c3858e 0x175603985d4853b 0x15d617880ef0ae9)))))) (q (q (q (q (q (w 0x16860f0807d0b41 0x7740f1858b02cd 0x162e19d82f305d6 0x188e14686dd0561) (w 0x18a613e82fd0655 0x118423184110ce9 0x192c1e783990832 0xfec15a4411891a)) (q (w 0x1b0c0f184688c57 0x1adc2c5426384c6 0x162e1d284570946 0x32319c08d0c65) (w 0x12332c05300ae 0x11c258400580ee 0x8840ff40778096 0x96014802483ff))) (q (q (w 0x1712014c3b306a1 0x322110c4410442 0x68204cc0470132 0x6da258c07d03c2) (w 0x8fc10445c58e4a 0xa5404382a0847f 0x12341fb42958862 0x18fe07d863e87ef)) (q (w 0xae40e185cb0d65 0x2ec05b800c8387 0x24215fc2bf0177 0x45402e4007800e) (w 0xdfc300405d86d6 0x11040ff4091874a 0x12c023849a83ff 0x7fe1c881fe8ceb)))) (q (q (q (w 0x320bec17d08ed 0x11de32d865500d6 0x1a1a7c14b069d 0x3bc2b140078016) (w 0x3ce07985348017 0x187217fc2ff0a59 0xa44164864508ee 0xf7e0ba83de88ef)) (q (w 0x14fa002c07f0009 0x54c0b7452d84aa 0x5a4254416f839e 0x1aac294817d0dfa) (w 0x1882254c457060e 0x722134c22504d2 0x110c094855102ea 0x6340e781a882eb))) (q (q (w 0x73c03781c6839f 0x71a036c42f00da 0x74c0eb855500d6 0xd04221806d084a) (w 0x6b2035c42f031a 0xd4c0ac806d810e 0xd0409481450222 0x1be035842f031a)) (q (w 0x110c037818d0e4d 0xd4c0ac81ac80df 0x5d2094c42f0222 0x1bc0948145016a) (w 0x1ae0c6834100d6 0x8f2037c42f0c69 0x109414985370052 0x89402081c903ae))))) (q (q (q (q (w 0x514217818d06e2 0x110c1a084df00de 0x15ac006402987a2 0xa6014867c82b3) (w 0x44e006811302b1 0x1ac1a08375025a 0xa6c1ab41598886 0x7cc21281110252)) (q (w 0x5d40e485cb08fa 0x44c09680af0082 0x1ac217818d0682 0x56401481590886) (w 0xd0403581128053 0x110c11186f880d7 0xe541a0802900d6 0x10b429b83508053))) (q (q (w 0x2be0c9815080d7 0xb0a094c07d0d29 0x1902096c5e50cd2 0x4740dc4151885a) (w 0x81438c411d836e 0x12e4120849f0946 0x6d20acc3c90b9a 0xaac0c4845b06be)) (q (w 0x1394239830702b2 0x5d62eb82170a52 0x83c293828d02b1 0x175c0ba81e908e2) (w 0x90c3444159842e 0x150a0bac2410946 0x8f20dac52902d2 0x1b920e3c2f505ee)))) (q (q (q (w 0x10bc27641c98632 0x74e14885c2839f 0xe9a0ebc1b103e1 0x110c19141f1886a) (w 0x83e1c4858a840b 0x89624684610621 0x10642bd816d06e9 0xc1c0be416d8876)) (q (w 0xa4e37d84e7046e 0x77c36a814d0ac9 0x8dc22b82628537 0x4fe09f814284c7) (w 0x50e22c82df08d5 0x5a41f182590999 0x14a42a1832b0b9a 0x10f418b86588557))) (q (q (w 0xc6412585d285bf 0x96e12d86f28497 0x37606e80df0abd 0x37e12c82570a85) (w 0x10840c987050289 0x5840b4836a8327 0x8c411f822e84af 0x9661898338847f)) (q (w 0x812113c2270575 0xf40bb4205824a 0xf61c8812b06ee 0x9d2015c02b0059) (w 0xb624d81d50d72 0x14ea095c40d0ba1 0x5de16780a70532 0x180204ac5e70129))))))) (q (q (q (q (q (q (w 0x18fc0d542758702 0xd2c36a4299874a 0x3642af4311875e 0xc0c17382e1065a) (w 0xb8618181b481b3 0x64a189c4d709cd 0x161c1184193885a 0x138427184b70cea)) (q (w 0x188c35a4323879a 0x80c2fe8232865b 0x89e20682268467 0x6c40f882b90cf9) (w 0x19d406441f188de 0x1ae1dc806a8673 0x119a1a5c65307b9 0x90e176832b0486))) (q (q (w 0x191a097c039025d 0x17ec201802b0096 0xfa415a80970462 0x1b5a04bc09d0426) (w 0x9142c1421384da 0xd041c8806e848b 0x10ec230848084db 0x6240f481cc856b)) (q (w 0xfc427d418988be 0xa54321800c839b 0xd8c2bf42958862 0xd7e0ed85f286a3) (w 0xa9c0dc81610d61 0xbc42cf41618306 0x1b521b1c5a503c2 0xdc0df436b83c2)))) (q (q (q (w 0x5340d043718072 0xdde0ef86d5029b 0x36425182430555 0x115c2af81e303ba) (w 0x64c10240d985e2 0x64e1a0839309be 0x70a01dc6970075 0x199c33e803b03e2)) (q (w 0xe4c1a08427024a 0x64e0c986668387 0x15ec230806b0479 0x13fc0c981c280d7) (w 0xae423d84148327 0x19b4135869707be 0x103c2e484c306ea 0x4941cd84350816))) (q (q (w 0x130c15c803a8387 0x11ec0e0803b8842 0x1a6409284350e3e 0x6fa0f8c39b0d3e) (w 0x49421a81c10076 0x124201dc39b0d32 0x7c434c869f05a6 0x16fa0f8c39b0386)) (q (w 0x143c28584ef0716 0x41c390804500aa 0x70c01d8211016a 0x1acc29784350736) (w 0x64c09281f10aae 0xfca02ac4ff0736 0x7c38840b5872e 0x75c34b840b0076))))) (q (q (q (q (w 0x14040928397016a 0x10d4224401f80aa 0x1541cb801f091e 0x1542148636803f) (w 0xfcc2b485068077 0x13fc02a801f072e 0x15401d84890a26 0xee2158660803f)) (q (w 0x8a02ac19100d9 0xe942c4402385fa 0x604126867a80db 0xe6c24483cf035e) (w 0x2d42ba850e816b 0x143a05ac51309de 0x3cc05a41078b72 0xada05ac01f013a))) (q (q (w 0x13d2050c0a10432 0x3ce1cd843509fa 0xe94304829f0acd 0xee01d84fa8327) (w 0xec0d7c2d30a11 0x75e17986ac8387 0x7c607782f10b5d 0x144c164852b0a0d)) (q (w 0x3cc01d801f06da 0x1242102c39b0386 0x13ec2b881c30652 0x816102839b086a) (w 0x11bc05a82c90a0d 0x70c01d80f3040a 0x2d61e186c28077 0x3cc01d85a9003d)))) (q (q (q (w 0xee08a8676803f 0x17ba079c4b30989 0x66c23441c38716 0x11fc113419b83be) (w 0x242102c4090576 0xeb426842198402 0x20401a849b06b6 0x11b41fd845900f2)) (q (w 0x784341846b099e 0x9542da40358306 0x1e60f0803508d6 0x206204841b0545) (w 0x31e025807f018d 0x1b8418481eb04c5 0x1aac2a1854b0316 0xc941eb418b88ae))) (q (q (w 0x7c19285a6844f 0x95614c84fa849b 0x132a0c8c19109f5 0x13ea131c217070e) (w 0x6ac27d4105820a 0x6a60d484fa8357 0x13ea046c08d09f5 0x69427d41ad835a)) (q (w 0x20e04184fa834b 0x13ea043c08709f5 0x23c27d40898112 0xa6621584fa811f) (w 0x13ea14fc43109f5 0x42c27d42a3885e 0x6360c684fa8217 0x13ea0d1c1a309f5)))))) (q (q (q (q (q (w 0x43427d418f831e 0x44608884fa821b 0x13ea155c4a109f5 0x177c27d417182e2) (w 0xaee24284fa8573 0x13ea0abc15709f5 0x2427d435b8bc2 0xdb632484fa8013)) (q (w 0x13ea1c4c58f09f5 0x1c427d438b8cd6 0xe4e33884fa80e3 0x13ea1cbc4bb09f5) (w 0x1a3c27d437b86f6 0xe9e35384fa8737 0x13ea1d7c55309f5 0x156427d41a7834e))) (q (q (w 0xf0e31884fa8773 0x13ea1e6c70d09f5 0x66433941cf839e 0xf5e31984fa87a3) (w 0x13ea089c11309f5 0x664003406f80de 0x6660fc84fa800f 0x13ea014c02909f5)) (q (w 0xa5427d412b8256 0x15602a84fa83f3 0xc2a136c26d09f5 0x115c23a852904c2) (w 0x4a60268128852b 0x52206ec0dd0191 0xf9c36e81cb0bf2 0x150c2a586d50d6e)))) (q (q (q (w 0xd20a4c4570dc2 0x1e4195403585e2 0xd617880350602 0x1e6231818f0849) (w 0x68c152825306b1 0x184a0d1c20b0846 0x134c15b41cb887a 0x117423882538a72)) (q (w 0x6408042a5813a 0xe9426a806d0bea 0xcae33c854a8203 0x13fa1acc1b10c15) (w 0x176c1ac83dd8b52 0xbd411e43598882 0x71c1ac81f885eb 0xb1c11083190cb2))) (q (q (w 0x6aa0e3c4410522 0x15ba0fcc407082e 0x197a0b4c16502d2 0x68c10681cf0786) (w 0xa8c086835b0356 0x3dc13f85148347 0x28c07a80cd09e2 0xdb41bd86650346)) (q (w 0x6440d440cd811a 0x6741fe846881eb 0x10602085c68347 0x4461da811106a9) (w 0xac20d4c4130c21 0xc041e0821d0ae6 0xac61818546839f 0x64a06cc30301b1))))) (q (q (q (q (w 0x2740f6435983b2 0xa4c14684c10566 0x5a423a41ed8ac2 0x3a610980e88527) (w 0xace2b78031054d 0x6921a7c14f069d 0x10f4113436d8216 0xa4e0f58292844f)) (q (w 0x37c1e3830904bd 0xd04216870484bf 0xed62cc846a86f7 0xbfa1e1c3170821) (w 0x314199804b09ba 0x6440d540c58196 0x20c07a43c78106 0x226044836c8107))) (q (q (w 0x1761df821700b9 0xb4400f80a70c5d 0x3d61da84ce814f 0xdd410881150d95) (w 0xea1b6c09d06e6 0x1b3c0dd803b8422 0x2741b681a903ce 0x13320d4c43b079e)) (q (w 0x63405f41bb84c2 0xeb41228274817f 0xdce00f850c848b 0xbba02ac29f00a9) (w 0xf4c01e42ef86fe 0xed600f8606807b 0x8121bcc3c906f1 0x7c3754205880e)))) (q (q (q (w 0x2d61e280b48793 0x97a096c3810259 0xe1c0ac421d843a 0x8ce1c6823282b3) (w 0xd5a11ac2350951 0x168a12fc2a3021a 0xe7412f4381884e 0xf4e169871a878b)) (q (w 0x86e10d84a3061d 0x4b414686f109cd 0xf7e35082170706 0xa0c11b863b0c19) (w 0x164412e81ec87c7 0xb84348857f0486 0x7b622b83030d7a 0x4d609283990269))) (q (q (w 0xf220d6c29f0359 0xfd20fec1fd07b6 0x82c1aa4243873a 0xa4414e425d8766) (w 0x125c1b08596853b 0xd4a170c3ff013a 0xd862168341072a 0x40a1d9c0530019)) (q (w 0xd2c31c4015802a 0x14321a5c4450522 0xe7c1c043e7838e 0xfc61cf83f28703) (w 0x64a1a5c0b30695 0x15aa0c9c4cf00e6 0x43e1ca8341021e 0xaf21f9c20d0b55))))))))) (q (q (q (q (q (q (q (q (w 0x83415d40e981d2 0x103608681aa87eb 0x156a1cdc10d0735 0x644206440f8522) (w 0x22a206c29f0012 0x34406a841180a6 0xe6e1cf839a882f 0x6fc0e280af0271)) (q (w 0x5fe0bf813a815f 0x5e00c80170a9d 0x1a920c2c1db0309 0x2bc09b41bf8dc6) (w 0x150c1b38346815f 0xcf42e684750586 0x41409d434788ae 0xe608f8039028a))) (q (q (w 0xd9e1cc81210e29 0x20e04480830019 0xd561ce810d06a9 0x10f418b82df0cc5) (w 0x8c429683de8837 0x85c03b8627094a 0x4b21efc33d070e 0x4b62f282c30626)) (q (w 0x5b2144c3910511 0x5b61e783f70aee 0xf6c0a281090b19 0x120c2048463047a) (w 0xad61a08481056a 0x112c241826b0835 0xb0e18b8291058e 0xa8417ac24f05e9)))) (q (q (q (w 0xe40994313875e 0x96418a823c8073 0x1992125c2c70496 0x111c2494195832a) (w 0x7ec05e817284b3 0x17da0b9c259064a 0x106411381f507da 0xc9412f83550222)) (q (w 0x59408d4111873a 0x44007854e8237 0x5fa0fac01709b6 0x5bc098417f820a) (w 0x77c32841bd837a 0x89e267854f030a 0x56a12cc0ef04f5 0x187a0adc1f504fa))) (q (q (w 0x106435441f58876 0x4e213dc43b06ce 0x5ee1cc817b0242 0x126a18ac1250e05) (w 0xeda001c4af0006 0x16c42f481f50e16 0xe641e7843b063a 0x197a0fac48d044a)) (q (w 0x1e40a2431d84a2 0xd560c7846480f3 0x53e235814f08cd 0x123411282890479) (w 0x16040e54225879e 0x14220e5c2110452 0x142427a80ef020e 0xb2c1a541078a7a))))) (q (q (q (q (w 0x8a629e84f48423 0x80410680910a15 0xa9c0f385f70102 0x5dc045800d09fe) (w 0x143c28684f50582 0x9ac349809305be 0x112c16382910836 0xfd42854081887a)) (q (w 0x13d40368177001a 0x16ac17282010a1e 0x20414f83af0542 0xa4408382c705be) (w 0x7bc07a40818a4a 0x17dc20484550b66 0x13fc153859703ce 0x9ac349809308de))) (q (q (w 0xa4420d843d0896 0x7242878107058e 0x3e40104091820e 0x2dc006820d09e6) (w 0x16ac100828100da 0xa4416382a105ca 0xebc2878525053e 0x8e410982670122)) (q (w 0xb1c20d82df0896 0xa4421e81070d26 0xacc0ad40218102 0x1aa036c4e90ade) (w 0xf941d2850b072a 0xf2420c83bd07b2 0x7f403681e7076a 0x84287835d04fa)))) (q (q (q (w 0x142429e84f509fe 0xd4c0aa813280d7 0x5440cb81450212 0x88c1ed847d001a) (w 0x24c08a82c506ea 0xa4421e82a70ade 0x79c1a0842d021e 0xd042f68493056a)) (q (w 0x1ac1be85030a46 0x1ae010843d088e 0x1ac01081c70451 0x1b633a822e80d7) (w 0x1ac0e4817300d5 0x2062ba850880d7 0xb1c16f82210625 0x1ac083829f0522))) (q (q (w 0xd8c11440218042 0x14da048c50900d7 0x142c088824307aa 0x1b740a783a3025a) (w 0x60418782dd08b2 0x13bc13782710396 0xccc005862d0bea 0x143407782f104fe)) (q (w 0x11bc15485090452 0x246048802107c2 0x86a04ac09509b1 0x18b41378271093a) (w 0x3bc17883330016 0x16c438582a90452 0x2441cc83cf087a 0x26404a40918042)))))) (q (q (q (q (q (w 0x2460488508816f 0x1ac28d41078e56 0x9ec2d8814506f6 0x841e78091087a) (w 0x48403c406b820e 0x1e635f834104da 0x41c035829f051e 0x84148843d0122)) (q (w 0xf0c07182c280d7 0x1ac24686930496 0xfca010c43d0042 0xc94010406b885a) (w 0xb2c046824e8043 0x103a048c29f0522 0xce2003c3d1000e 0x191400340e389ba))) (q (q (w 0x7c14882c90c3a 0xb3438d4007886e 0x4261728006820f 0x3419a86650429) (w 0x1874322844d010a 0xb4421b829108ee 0x44621b85b6810b 0x1972090c0190411)) (q (w 0x424288412d8882 0x53e17885088213 0x14440a782e50109 0x77c25a40858212) (w 0xb24288410983b6 0x142c2ca8512829f 0x446287811102a3 0x1444003823b0499)))) (q (q (q (w 0x53c08884290d1a 0xcba003c511010a 0x195417d80d501d6 0x143c13e80ad05a2) (w 0x1c0538665010a 0x143a053c5090a22 0x1a12088c38102a2 0x44418b848b040a)) (q (w 0xb4400f8085014e 0x194a003c0070a22 0x1a042c00d0162 0x4ea003c5110d36) (w 0x1b2053c133025e 0x169425881870242 0x1b617984d1098e 0xc1c29481b50979))) (q (q (w 0x10420c82688163 0x7ec33b83750a5e 0x6540574041824a 0x110c1cc8125038a) (w 0x6e143801a815f 0x146028808b01ad 0x2aa045c0570145 0xb5407b866f0822)) (q (w 0x14842c985048157 0x48600385068223 0x13bc02c82d700a1 0x3bc07884f500a3) (w 0x143c28885b901d6 0x16e407784f481e3 0x3c60788508825f 0x113c03383cb0a81))))) (q (q (q (q (w 0x143421c82d30852 0x143c0908511003e 0x14ca033c0f107ba 0x144c10b83bf0366) (w 0xdcc00385070d0a 0x1a2c288842909ea 0x3c42888067003e 0x2ac27a414f89fe)) (q (w 0x3c4033850f029e 0x14342be84fe80cf 0xd4429c40f18a12 0x3c20a7c3030562) (w 0xe842bc8121003e 0x442078c51100ce 0x48428880670bd6 0x19c1d085790852))) (q (q (w 0x144a078c0f10a22 0x1224284812103e2 0x3c6033851101e2 0xe84078848f0b79) (w 0xda2078c51100ce 0x3ac028411182ca 0x144427a86190b76 0x1c07885070606)) (q (w 0x10a42f540078a26 0x1e2888067000e 0x14617e83010705 0x142403382d909e9) (w 0x1e003851101e2 0xd7a033c0ef0189 0xc8a078c1850baa 0xd8c28441218602)))) (q (q (q (w 0x1684175806c82b7 0x56e0ad84f480db 0xc2a0b2c2e70c51 0x12f42a185f907d2) (w 0xea41758295016a 0x1f41b585a1030a 0xf9c28340b588ae 0x2d20bbc15b02e7)) (q (w 0xe3c22b85b30b52 0x56c1948513000e 0x56e0108506816b 0x8fa05ac0b5000e) (w 0xd84285419586de 0xcec23483a30a1a 0x6740d083fd01f6 0x6520cbc07d03c2))) (q (q (w 0x2a403640c38186 0x16940d18401074a 0x1c10b838f00fa 0x1b60cb80b503c2) (w 0x12f429481bb0a95 0x1b6036850e8153 0x17340b382570a95 0x87436d817506ee)) (q (w 0x1c0c28217070e 0xab411740b580fa 0x5c0088405023a 0x60c113833f0002) (w 0x133c08484af0a9e 0x1b603684f48023 0x141c1f386810a11 0xddc0c280a88213))))))) (q (q (q (q (q (q (w 0x13e41cc841c8153 0x4240d8850d0a12 0x15b20b3c3dd00da 0xa0c022838d069a) (w 0xbcc0c081350762 0x1b54277818701f6 0x4a42d284b10abe 0x61405883e103c2)) (q (w 0xc2400383770362 0xca40d880a9036a 0x59c03e83e10a1a 0x1f6036810907ba) (w 0x1c054c15b0a25 0x3ee1b1851c8163 0xc84205841f0c35 0x6a41b68073064e))) (q (q (w 0xf3c21d839900d2 0x1a402084fe80d3 0x3ec1cc843b079e 0x1c036844705b6) (w 0x1432020c1770552 0x1b4289804103ea 0x724283404180fa 0xd8c28485a909fe)) (q (w 0x1324023823e80d3 0x11e25384ab092a 0xda42ee80310235 0x67c200840306ca) (w 0x1c10b83870206 0x31c0a581608063 0x1a8404e854f099e 0x46c1b4407d830a)))) (q (q (q (w 0x67c0ef840106ca 0x12c11780190342 0x61410b83870002 0x5340d14001800e) (w 0x4023803103be 0x85c0c2807d07be 0xf8400386a1070e 0x17fc1914001816a)) (q (w 0x17642cd8257051a 0x27435d82e1092e 0x1c3508217070e 0x98408883228033) (w 0x17742cd83ff051a 0x1a8410b83870bb2 0x140fb4031800e 0x64018809b0186))) (q (q (w 0xf8405a800100fe 0x1a40038387042e 0x627a804100da 0x8cc1848303097d) (w 0xc01580a10566 0x4407f84b5046a 0xa4c2a78185099e 0x8b2002c00708ae)) (q (w 0x96c06f8017001e 0x94c0be84b50692 0x3e22b82930b22 0x5d410e81590655) (w 0x1c1c386db042e 0xd9413085268023 0x9041fc83fb0a92 0x27c341819b01fa))))) (q (q (q (q (w 0x85c0c185d70aca 0x660ef8007070e 0x9dc17682470455 0x64315819a8063) (w 0x133a00cc2170306 0xdaa00ac565002a 0x11440004041874a 0x1a60b6864a808f)) (q (w 0x143428380470a11 0x1b62a28000808f 0x1a6142831b00d1 0x4dc01281e10d0d) (w 0x49405780a500ae 0xe64000850905aa 0x1a012c50f09fe 0xabc08e4057851e))) (q (q (w 0x1ab411981750056 0x126425684e1001e 0x1422b82930306 0xd7a007c0070536) (w 0x3c0ed818901b6 0x11c14d850b000a 0x143c1cc8057004a 0x13fc0558000800b)) (q (w 0xbac31e400f8a12 0x157c00a82650752 0xa6c02081e106d6 0x16002800f008e) (w 0x1a00ac1f50a25 0x7840c940258a46 0x143c00082d50a16 0x140078015004a)))) (q (q (q (w 0x1a411240058a12 0x105c0004015891a 0x10607b8000804b 0x92023c0730c9d) (w 0x43c16a80410146 0x143400280010a12 0xd740588035000b 0x13e433f84fe8083)) (q (w 0x10600080410a26 0x115c1ae855d0009 0x15e28680418082 0x5740b4825702d5) (w 0x1a60c1811702c6 0x127c04980170c99 0x4f425c81b709ca 0x6fa00bc1830002))) (q (q (w 0xd7c07881430492 0x3dc00b81db0dea 0x175c023800105aa 0x1f610b80690032) (w 0x5c06786ed01e1 0x1f42ec809301ee 0x175c00c821700d2 0x416a872b008e)) (q (w 0x14240028041000e 0xca00bc507006a 0x11ac29385dd07f2 0x78417880310b0a) (w 0x3c020850d042e 0x5c00380410e56 0x5e0558508801f 0x1a04007c00f0a0d)))))) (q (q (q (q (q (w 0x13fc00c80108067 0x160078033000a 0x15c00b85cf000d 0x141c0008005001e) (w 0x1415480a8800b 0x3e3408007800e 0x115c20381e101e9 0xa4400082cb00da)) (q (w 0x1400784ff0a12 0x3942294007800e 0x10416580250422 0x1400080070166) (w 0x10340fc80848003 0xa44165808d021a 0xe6a002c00107ea 0x41aa40078002))) (q (q (w 0xd9c1e28537028a 0x11041a0826d03fe 0x1e2007c0010546 0x10ec151810f0b3a) (w 0x32008c0010086 0x2fc1c98199010e 0x1aa00bc001031a 0x11409b4019811e)) (q (w 0x9f42a68231022a 0xb8c14b4025870a 0x7e41e3823d001a 0x14165839707ea) (w 0x408682a3011a 0x792002c0010122 0xce000839d00de 0x14c098803f01a5)))) (q (q (q (w 0x7941068153001a 0x6ac1e382b9031e 0x23416a81a50256 0xd6000810d0546) (w 0xe541b0831d06ad 0xfe000810d0546 0xe2c0c780330a1d 0x234086835b034a)) (q (w 0x12407940418002 0x178c00980310462 0x143413e8217039e 0xd14292804102ca) (w 0xd428481d9019a 0x63c019803f000a 0x4341ad81a50716 0x13d42888001011a))) (q (q (w 0x8dc03d81d4800b 0xccc04c80c500ea 0xc600280ef09d6 0xce0c880870355) (w 0x142422b83050061 0xc427b8604806b 0x115c00280c1001e 0x147a018c50f006a)) (q (w 0xd4018851d001e 0xd841d18614801f 0xd400785150a2e 0x2040548001021a) (w 0x53c0f6400f800a 0x482018c509013a 0x11cc2ec81b304ae 0x1cac28682170d42))))) (q (q (q (q (w 0x8c289850f0022 0x140078031013a 0x11e4186851c8047 0x8c290851f0022) (w 0x4600780050062 0x32403a802f0059 0x3bc12c865700f6 0x44002800f013a)) (q (w 0xbe40e9400f8a12 0x32c0498073057a 0x46163804d0c1a 0x6c02d80bb01cd) (w 0xcdc11e860f00c2 0x60414580f900be 0x4200dc31f058e 0xc7c00d84ef01da))) (q (q (w 0x11bc1ce825d0e56 0x2a4283850f038e 0x14007810d0362 0x400c40118002) (w 0x1c2c01e81448033 0x1cc07085308047 0x34011818f035a 0x128c36a81d900aa)) (q (w 0xdec22e83a303ce 0x98c2868361021e 0x8e000839d021a 0x1234395804f0a19) (w 0xe740118513002a 0x3c00280110a1e 0x3a407580948023 0x641d580bb0972)))) (q (q (q (w 0xe3c28382c70292 0x7a40f5811905f6 0x14cc1df806503ce 0x2a40b9838f06ba) (w 0x14341ca82a4802b 0x541c782630316 0x5040aa80388033 0x94402a83bb0226)) (q (w 0xe541b0803f04be 0x41f0810d0682 0xa341e086a48047 0x17740d9862b04f2) (w 0x27410b85d908e6 0x64011850d071e 0x3c1948011002a 0x40194005800a))) (q (q (w 0x160028510801f 0x4604e80dd0d45 0x13fa00ac2f30945 0x5bc1b84019800a) (w 0x8e0918133026e 0xee200bc0170a0d 0x143402e80010172 0xa409180170a1e)) (q (w 0x3c0068023073a 0xf340c681990546 0x8c1be8001021a 0xf340078199001a) (w 0x40c682a3021a 0x29a002c0050032 0x82c09f865f07de 0x1054209871d06a6)))))))) (q (q (q (q (q (q (w 0x4341cf85b7034e 0x4002801f0546 0x141f88506802f 0x1400384f48033) (w 0x14340a78512800f 0x27400f82a30bd6 0x40028019000e 0x85c012850e8053)) (q (w 0xe7c0148019000e 0xdcc0008005021a 0x6bc00b4007800a 0x1e27f8007000a) (w 0xf3400780230019 0x6340cc82a3021a 0x1c002839f0002 0x1e00081aa800b))) (q (q (w 0x23a007c001010d 0x40c840178002 0x8e00082988033 0x632012c001053d) (w 0x40c740298002 0xbe00082aa805b 0xae2018c00102e1 0x415d40338002)) (q (w 0xe60008156806b 0x2201ec0010399 0x41c440098002 0x1060008070807f) (w 0xf5a021c001074d 0x412a40458002 0x126000808c808f 0x42a026c0010201)))) (q (q (q (w 0x408240538002 0x15e000808880ab 0x20a02dc00102fd 0x405f405d8002) (w 0x2b401386168003 0x9402480350596 0x141c27a80050522 0x1ec07182fe804f)) (q (w 0x19c03a80670666 0x142401384ff01de 0x3c00b800c804f 0x940008031001f) (w 0x1a000c0bd088a 0x1e012801700a6 0x5e01380010a0d 0xc40e28123001d))) (q (q (w 0xc6002850a804f 0x185a00bc0d9002d 0x5e409c40358846 0x5e00b850880bf) (w 0x9e0148025004d 0x186068808b01ad 0x12400b82d501ee 0x19e1e9801680cb)) (q (w 0x10c06a801d0765 0x5c16780f7015a 0xd1a00ec4f50a0e 0x5c194829503d2) (w 0xcf41888457048a 0xa2c17b86d88087 0x3ac07684ef0036 0x17d200dc01708de))))) (q (q (q (q (w 0x2dc02184b905d6 0xcf41bc83110036 0x740d8801702e6 0x6e018838d0062) (w 0x141c00d800109fd 0x3c17a803e8003 0xc6409682bf0442 0x6e1638291004a)) (q (w 0x1444000c0010a1d 0x146200ec017020e 0x143c00e800100ce 0xb5402480608003) (w 0x19427a401d81ee 0xc440d986de807f 0x100c1ff84710372 0x125c15b81eb03d2))) (q (q (w 0x404e80310d9e 0x13441d680148087 0x96c131804b0006 0x18c008802b0086) (w 0xe0188001013a 0x1b6c11884a507c5 0x91410e8077042e 0xc40008329067a)) (q (w 0x600b800308ae 0x71401c80b9001d 0x143427c84430c4a 0xc27f80290002) (w 0xfc002828f004a 0x600b83d30a22 0x1c01380090e1d 0x10e4014801705a6)))) (q (q (q (w 0x6000850e8007 0xa72004c01b002d 0x942ca82e50432 0x4600080170062) (w 0x141c00880090a19 0x410780308013 0x17c400040118a22 0x5440eb85c0802b)) (q (w 0xde400a81dd03c6 0x24237850b06fe 0x7c28680050002 0x42000c4ff0022) (w 0x600280010006 0x1402280570069 0xe0c02886028007 0x3401e85ac8013))) (q (q (w 0x3e21f8025001e 0x7cc02a81bd005d 0x48c0e281c1006e 0xa40128007001e) (w 0xec15b4007887e 0xe640d482fb0d92 0x47c02f400f813a 0x1540298145001a)) (q (w 0x144a008c02d0032 0x9dc02840158002 0x3c005862d0a1a 0x189c13880088017) (w 0x26000833d0026 0x161402082fb0661 0xe40ec81d1090e 0x14c008805d001a)))))) (q (q (q (q (w 0x4e409d8145024e 0xe6421d83cf00b6 0xf4004850d02f6 0x9427a804900b2) (w 0xa3c28580210a0e 0x143c277818105e2 0x142c13f800b000a 0x84283850f09fe)) (q (w 0x14440028001002a 0x51c178804c8013 0xe941f583e502be 0x241c7827d0a16) (w 0x1432004c511000a 0x13fc27a804f001e 0x123400e8005051e 0x8428385090a1e))) (q (q (w 0x2e2888009002a 0x85c31382070659 0xbbc3508275043e 0x361d2838f067a) (w 0x1a741a784010b89 0x3e00083a50c12 0x1bba008c273012d 0x81c17480110406)) (q (w 0x3604e800d001e 0x12416a83590005 0x3427a4003804a 0x13fc28583a50006) (w 0x8400485090a0e 0x4005838f002a 0xc52001c511000a 0xd0c00340098052)))) (q (q (w 0x1400a80030012 0xcc21180468007 0x1434285804905ae 0x144c2f5850f003e) (w 0x1400080030046 0xcf40e18201025e 0x143c00f850d0a16 0xc01185130bd6)) (w 0x10cc00280010a12 0x80030a26 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2720984 : (runProg 5 (evenMask 217) (s2720984,get4 s2720984 0) p2720984).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  intro h20 h28 h32 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u14 := (R (R (R Z3946 u32 32) u78 78) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2720984 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1712,(R u57 Z2927 57),(R u1 Z3 1)⟩,⟨(R u14 Z476 14),(R u36 Z2030 36),Z3260,(R u14 Z476 14)⟩,⟨(R (R Z904 u17 17) u20 20),Z2387,Z4056,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1227 84),Z2649,(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R u65 Z65 65),Z1808,(R u121 Z2943 121),(R u65 Z65 65)⟩,⟨Z532,(R u106 Z2166 106),Z3327,Z532⟩,⟨(R u84 Z969 84),(R u79 Z2424 79),Z4140,(R u84 Z969 84)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u84 Z2691 84),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1907 37),(R u121 Z3039 121),(R u65 Z129 65)⟩,⟨Z565,Z2220,Z3612,Z565⟩,⟨(R u85 Z1062 85),(R u121 Z2516 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1389 u92 92),Z2812,(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1972 37),(R u121 Z3143 121),(R u79 Z335 79)⟩,⟨(R u14 Z687 14),(R Z2299 u173 173),Z3820,(R u14 Z687 14)⟩,⟨(R u21 Z1140 21),Z2610,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u62 (R u14 Z1519 14) 62),Z2859,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1737 u33 33) u42 42),(R u121 Z2931 121),(R u65 Z21 65)⟩,⟨Z499,Z2051,Z3295,Z499⟩,⟨(R u84 Z922 84),Z2399,(R (R Z4070 u32 32) u96 96),(R u84 Z922 84)⟩,⟨(R u57 Z1248 57),Z2658,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1825 36),(R u121 (R u106 Z2975 106) 121),(R u65 Z71 65)⟩,⟨(R u79 Z543 79),Z2170,Z3491,(R u79 Z543 79)⟩,⟨Z980,Z2435,Z980,Z980⟩,⟨(R Z1337 u92 92),(R u62 Z2767 62),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u36 Z154 36),(R u37 Z1913 37),Z3099,(R u36 Z154 36)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u106 Z2252 106),Z3639,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R (R Z2562 u58 58) u178 178),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1393,Z2824,Z1393,Z1393⟩⟩,⟨⟨(R Z429 u137 137),(R u101 Z1995 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R Z429 u137 137)⟩,⟨(R u79 Z775 79),(R u14 Z2333 14),Z3854,(R u79 Z775 79)⟩,⟨(R u21 Z1144 21),(R (R Z2618 u59 59) u179 179),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1566,(R (R Z2884 u64 64) u184 184),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1765,(R u121 Z2935 121),(R u1 Z38 1)⟩,⟨(R Z506 u78 78),(R u121 (R u106 Z2093 106) 121),(R (R Z3314 u96 96) u126 126),(R Z506 u78 78)⟩,⟨Z927,Z2411,(R (R Z4076 u32 32) u96 96),Z927⟩,⟨(R u121 Z1271 121),Z2674,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 (R u106 Z2982 106) 121),(R u1 Z102 1)⟩,⟨Z547,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505,Z547⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1341,(R Z2776 u53 53),Z1341,Z1341⟩⟩,⟨⟨Z172,(R u101 Z1937 101),(R Z3103 u92 92),Z172⟩,⟨(R Z614 u92 92),Z2259,Z3665,(R Z614 u92 92)⟩,⟨(R u85 Z1103 85),Z2588,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1481 85),Z2838,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z455,(R u36 Z2016 36),Z3231,Z455⟩,⟨(R u14 Z792 14),(R u62 (R u14 Z2345 14) 62),Z3908,(R u14 Z792 14)⟩,⟨(R u85 Z1166 85),Z2639,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u79 Z1591 79),Z2906,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1774 36),(R u121 Z2939 121),(R u1 Z45 1)⟩,⟨Z520,(R u121 Z2106 121),Z3319,Z520⟩,⟨Z956,(R u79 Z2415 79),Z4130,Z956⟩,⟨Z1288,(R u84 Z2680 84),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),(R u121 Z3029 121),(R u65 Z117 65)⟩,⟨(R u79 Z555 79),Z2205,Z3524,(R u79 Z555 79)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2484,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2798,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z184 84),(R u37 Z1961 37),(R u62 (R u57 Z3111 57) 62),(R u84 Z184 84)⟩,⟨(R u14 Z674 14),Z2268,Z3752,(R u14 Z674 14)⟩,⟨(R u85 Z1111 85),Z2592,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1500,Z2849,Z1500,Z1500⟩⟩,⟨⟨(R u14 Z465 14),(R u36 Z2023 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u14 Z465 14)⟩,⟨(R u79 Z812 79),(R (R Z2379 u78 78) u126 126),Z4034,(R u79 Z812 79)⟩,⟨(R u84 Z1214 84),Z2644,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1597,(R u57 Z2923 57),Z1597,Z1597⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u36 Z1724 36),(R u57 Z2928 57),(R u1 Z9 1)⟩,⟨Z488,Z2035,Z3261,Z488⟩,⟨(R (R Z906 u17 17) u20 20),Z2388,Z4061,(R (R Z906 u17 17) u20 20)⟩,⟨(R u57 Z1239 57),(R u36 Z2650 36),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z68 65),Z1811,(R u121 Z2944 121),(R u65 Z68 65)⟩,⟨(R u79 Z539 79),(R u106 Z2167 106),Z3328,(R u79 Z539 79)⟩,⟨(R u84 Z970 84),(R u79 Z2426 79),Z4144,(R u84 Z970 84)⟩,⟨Z1319,Z2753,Z1319,Z1319⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1908 37),(R u121 Z3040 121),(R u65 Z130 65)⟩,⟨Z567,Z2221,Z3613,Z567⟩,⟨(R u85 Z1066 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R Z1390 u92 92),Z2814,(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨Z401,(R u37 Z1974 37),(R u121 Z3144 121),Z401⟩,⟨(R u79 Z756 79),(R u101 Z2304 101),Z3821,(R u79 Z756 79)⟩,⟨(R u21 Z1141 21),Z2613,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z2862,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u106 Z1755 106),(R u121 Z2932 121),(R u65 Z25 65)⟩,⟨(R u106 Z500 106),Z2057,Z3296,(R u106 Z500 106)⟩,⟨(R u84 Z923 84),(R Z2404 u15 15),(R (R Z4071 u32 32) u96 96),(R u84 Z923 84)⟩,⟨(R u57 Z1251 57),(R u36 Z2659 36),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2976 121),(R u1 Z90 1)⟩,⟨(R u79 Z544 79),Z2183,Z3495,(R u79 Z544 79)⟩,⟨Z981,(R (R (R Z2456 u44 44) u64 64) u176 176),Z981,Z981⟩,⟨(R Z1338 u92 92),(R u62 Z2768 62),(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩,⟨⟨(R u36 Z156 36),(R u101 Z1933 101),(R Z3100 u92 92),(R u36 Z156 36)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u106 Z2253 106),Z3641,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R (R Z2563 u58 58) u178 178),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),(R Z2829 u53 53),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1996 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u65 Z434 65)⟩,⟨Z777,(R u62 (R u14 Z2339 14) 62),Z3866,Z777⟩,⟨(R Z1154 u151 151),(R (R Z2619 u59 59) u179 179),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1571,(R (R Z2885 u64 64) u184 184),Z1571,Z1571⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1770 36),(R u121 Z2936 121),(R u1 Z39 1)⟩,⟨Z512,(R u121 (R u106 Z2096 106) 121),(R (R Z3316 u96 96) u126 126),Z512⟩,⟨Z929,(R u79 Z2412 79),(R (R Z4078 u32 32) u96 96),Z929⟩,⟨(R u121 Z1274 121),Z2675,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z3026 121),(R u1 Z103 1)⟩,⟨Z548,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519,Z548⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1358,Z2791,Z1358,Z1358⟩⟩,⟨⟨(R u84 Z175 84),(R u101 Z1939 101),(R Z3104 u92 92),(R u84 Z175 84)⟩,⟨(R Z615 u92 92),(R u106 Z2261 106),Z3668,(R Z615 u92 92)⟩,⟨(R u85 Z1104 85),Z2589,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1482 85),Z2839,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z459,(R u36 Z2017 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z459⟩,⟨Z795,(R u62 (R u14 Z2349 14) 62),Z3910,Z795⟩,⟨(R u85 Z1168 85),Z2641,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1592,Z2907,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u36 Z1775 36),(R u121 Z2940 121),(R u65 Z62 65)⟩,⟨Z521,(R u106 Z2152 106),Z3321,Z521⟩,⟨(R (R Z957 u17 17) u20 20),Z2416,Z4133,(R (R Z957 u17 17) u20 20)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u84 Z2682 84),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1895 101),(R u121 Z3036 121),(R u65 Z118 65)⟩,⟨(R u79 Z556 79),Z2217,Z3525,(R u79 Z556 79)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2486,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2803 u117 117) u126 126),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z285,(R u37 Z1969 37),(R u62 (R u57 Z3112 57) 62),Z285⟩,⟨(R u14 Z678 14),(R Z2274 u100 100),Z3756,(R u14 Z678 14)⟩,⟨(R u21 Z1130 21),Z2593,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u62 Z1507 62),Z2850,(R u62 Z1507 62),(R u62 Z1507 62)⟩⟩,⟨⟨(R u14 Z470 14),Z2025,Z3246,(R u14 Z470 14)⟩,⟨Z883,Z2382,(R (R Z4035 u32 32) u96 96),Z883⟩,⟨(R u84 Z1215 84),Z2645,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u79 Z1598 79),(R u57 Z2924 57),(R u79 Z1598 79),(R u79 Z1598 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z1725 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u106 Z489 106),Z2045,Z3262,(R u106 Z489 106)⟩,⟨(R u84 Z920 84),Z2390,Z4064,(R u84 Z920 84)⟩,⟨(R u57 Z1242 57),(R u36 Z2653 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1813 u97 97) u100 100),(R u121 Z2945 121),(R u65 Z69 65)⟩,⟨Z541,(R u106 Z2168 106),Z3352,Z541⟩,⟨(R u84 Z971 84),(R u79 Z2427 79),Z4150,(R u84 Z971 84)⟩,⟨(R Z1335 u92 92),(R u62 Z2764 62),(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩,⟨⟨Z141,(R u37 Z1910 37),(R u121 Z3041 121),Z141⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2222,Z3632,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2541,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1391 u92 92),Z2815,(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨Z403,(R Z1983 u167 167),(R u121 Z3150 121),Z403⟩,⟨(R u79 Z760 79),Z2329,Z3823,(R u79 Z760 79)⟩,⟨(R u21 Z1142 21),(R (R Z2615 u59 59) u179 179),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z2880 u64 64) u184 184),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u106 Z1758 106),(R u121 Z2933 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u106 Z501 106),(R u57 Z2076 57),Z3298,(R u106 Z501 106)⟩,⟨(R u84 Z924 84),(R Z2406 u15 15),(R (R Z4072 u32 32) u96 96),(R u84 Z924 84)⟩,⟨(R u121 Z1265 121),(R u36 Z2661 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 (R u106 Z2980 106) 121),(R u1 Z91 1)⟩,⟨(R u79 Z545 79),Z2185,Z3500,(R u79 Z545 79)⟩,⟨Z982,(R (R (R Z2458 u44 44) u64 64) u176 176),Z982,Z982⟩,⟨Z1339,(R u62 Z2770 62),Z1339,Z1339⟩⟩,⟨⟨(R u36 Z159 36),(R u101 Z1934 101),(R Z3101 u92 92),(R u36 Z159 36)⟩,⟨(R Z612 u92 92),Z2255,Z3661,(R Z612 u92 92)⟩,⟨(R u21 Z1083 21),(R (R Z2565 u58 58) u178 178),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1470 u157 157),(R Z2830 u53 53),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1997 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u65 Z441 65)⟩,⟨(R u14 Z788 14),(R u62 Z2343 62),Z3868,(R u14 Z788 14)⟩,⟨(R u85 Z1156 85),Z2630,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R (R Z1574 u15 15) u32 32),Z2887,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u36 Z1771 36),(R u121 Z2937 121),(R u1 Z43 1)⟩,⟨Z515,(R u121 (R u106 Z2100 106) 121),Z3317,Z515⟩,⟨Z936,Z2413,Z4124,Z936⟩,⟨(R u121 Z1277 121),(R u84 Z2677 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1879 37),(R u121 Z3027 121),(R u1 Z104 1)⟩,⟨(R u79 Z550 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521,(R u79 Z550 79)⟩,⟨(R u84 Z1038 84),Z2471,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2792,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z179 84),(R u37 Z1959 37),Z3105,(R u84 Z179 84)⟩,⟨(R Z616 u92 92),(R u106 Z2262 106),Z3670,(R Z616 u92 92)⟩,⟨(R u85 Z1106 85),Z2590,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),Z2840,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u14 Z460 14),Z2019,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u14 Z460 14)⟩,⟨(R u79 Z808 79),(R u106 Z2356 106),(R (R Z3925 u32 32) u96 96),(R u79 Z808 79)⟩,⟨(R u85 Z1170 85),Z2642,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u79 Z1595 79),Z2908,(R u79 Z1595 79),(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1782,(R u121 Z2941 121),(R u65 Z63 65)⟩,⟨Z522,(R u106 Z2164 106),Z3322,Z522⟩,⟨(R (R Z959 u17 17) u20 20),(R u79 Z2418 79),Z4134,(R (R Z959 u17 17) u20 20)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u84 Z2686 84),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3037 121),(R u65 Z127 65)⟩,⟨(R u79 Z557 79),Z2218,Z3608,(R u79 Z557 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2490 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1384,Z2806,Z1384,Z1384⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z1970 37),(R u57 Z3117 57),(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z683 14),Z2276,Z3769,(R u14 Z683 14)⟩,⟨(R u21 Z1131 21),Z2594,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z2855 u117 117),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩⟩,⟨⟨(R u14 Z471 14),(R u36 Z2028 36),Z3252,(R u14 Z471 14)⟩,⟨Z900,Z2383,Z4040,Z900⟩,⟨Z1218,Z2647,Z1218,Z1218⟩,⟨(R u79 Z1599 79),(R u57 Z2925 57),(R u79 Z1599 79),(R u79 Z1599 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1728 36),(R u121 Z2930 121),(R u65 Z19 65)⟩,⟨(R u106 Z495 106),Z2047,Z3263,(R u106 Z495 106)⟩,⟨(R u84 Z921 84),Z2394,(R (R Z4069 u32 32) u96 96),(R u84 Z921 84)⟩,⟨(R u57 Z1245 57),(R u36 Z2655 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1814 u97 97) u100 100),(R u121 Z2974 121),(R u65 Z70 65)⟩,⟨Z542,(R u106 Z2169 106),Z3488,Z542⟩,⟨(R u84 Z972 84),(R u79 Z2428 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1336 u92 92),Z2765,(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),(R u37 Z1911 37),Z3052,(R u36 Z150 36)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u106 Z2250 106),Z3635,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),Z2560,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1392 u92 92),Z2823,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨Z404,(R u101 Z1985 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z404⟩,⟨(R u79 Z772 79),(R u62 Z2332 62),Z3825,(R u79 Z772 79)⟩,⟨(R u21 Z1143 21),(R (R Z2616 u59 59) u179 179),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1553,(R (R Z2881 u64 64) u184 184),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1761 u97 97) u100 100),(R u121 Z2934 121),(R u1 Z37 1)⟩,⟨(R u106 Z505 106),(R u57 Z2080 57),Z3307,(R u106 Z505 106)⟩,⟨(R u84 Z925 84),(R Z2408 u15 15),(R (R Z4075 u32 32) u96 96),(R u84 Z925 84)⟩,⟨(R u121 Z1268 121),(R u36 Z2664 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2981 121),(R u1 Z92 1)⟩,⟨Z546,Z2188,Z3501,Z546⟩,⟨(R Z988 u81 81),(R (R Z2459 u64 64) u176 176),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1340 u92 92),(R u62 Z2771 62),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),(R u101 Z1936 101),(R Z3102 u92 92),(R Z162 u20 20)⟩,⟨Z613,Z2256,Z3663,Z613⟩,⟨(R u21 Z1085 21),(R (R Z2567 u58 58) u178 178),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u85 Z1475 85),Z2837,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z447 65),Z2011,Z3211,(R u65 Z447 65)⟩,⟨(R u14 Z790 14),(R u14 Z2344 14),(R (R Z3903 u32 32) u96 96),(R u14 Z790 14)⟩,⟨(R u85 Z1157 85),Z2636,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R Z1577 u15 15) u32 32),Z2900,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u36 Z1773 36),(R u121 Z2938 121),(R u1 Z44 1)⟩,⟨Z516,(R u121 Z2102 121),Z3318,Z516⟩,⟨Z954,Z2414,Z4126,Z954⟩,⟨(R u121 Z1280 121),Z2678,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3028 121),(R u65 Z116 65)⟩,⟨(R u79 Z551 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522,(R u79 Z551 79)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2483,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2795,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u84 Z181 84),(R u37 Z1960 37),(R u62 (R u57 Z3106 57) 62),(R u84 Z181 84)⟩,⟨(R Z617 u92 92),(R u106 Z2265 106),Z3689,(R Z617 u92 92)⟩,⟨(R u85 Z1107 85),Z2591,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1488 85),Z2841,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z462,(R u36 Z2022 36),(R (R (R Z3234 u59 59) u64 64) u191 191),Z462⟩,⟨(R u79 Z810 79),(R u106 Z2366 106),Z3933,(R u79 Z810 79)⟩,⟨Z1180,Z2643,Z1180,Z1180⟩,⟨(R u79 Z1596 79),Z2910,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1785,(R u121 Z2942 121),(R u65 Z64 65)⟩,⟨Z528,(R u106 Z2165 106),Z3325,Z528⟩,⟨(R u84 Z968 84),(R u79 Z2421 79),Z4137,(R u84 Z968 84)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u84 Z2688 84),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 Z1906 37),(R u121 Z3038 121),(R u65 Z128 65)⟩,⟨Z558,Z2219,Z3610,Z558⟩,⟨(R u85 Z1060 85),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1388 u92 92),Z2811,(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1971 37),(R u57 Z3118 57),(R u79 Z334 79)⟩,⟨(R u14 Z684 14),(R u37 Z2278 37),Z3816,(R u14 Z684 14)⟩,⟨(R u21 Z1133 21),Z2607,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u62 Z1518 62),(R Z2856 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩⟩,⟨⟨Z473,(R u36 Z2029 36),Z3258,Z473⟩,⟨Z903,Z2385,(R (R Z4050 u32 32) u96 96),Z903⟩,⟨(R u84 Z1221 84),Z2648,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1601 u96 96),(R u57 Z2926 57),(R Z1601 u96 96),(R Z1601 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2720984 ok2720984)
