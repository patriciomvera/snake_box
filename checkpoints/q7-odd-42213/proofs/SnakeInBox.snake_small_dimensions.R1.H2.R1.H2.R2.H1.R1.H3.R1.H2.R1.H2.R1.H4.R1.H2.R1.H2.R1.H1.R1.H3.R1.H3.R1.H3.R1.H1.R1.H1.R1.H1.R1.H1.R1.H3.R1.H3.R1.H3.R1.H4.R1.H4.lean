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
private def s2722803 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315267629) (lf 52232641372183) (lf 3162391)) (node (lf 92919001391241) (lf 12617949332) (lf 14967038159) (lf 3162467)) (node (lf 100615582834823) (lf 140750106263712) (lf 132506789404841) (lf 17046683676)) (node (lf 303139) (lf 14027432077) (lf 1007699) (lf 139650191573046))) (node (node (lf 1089541) (lf 4228259887) (lf 1117015867454570648) (lf 3227941)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 123709890896033) (lf 9663905808)) (node (lf 17593863946248) (lf 1630279) (lf 62129722662989) (lf 15302156388)) (node (lf 125905424130181) (lf 4058707078566841466894) (lf 2039929) (lf 17046683715))) (node (node (lf 13221798021) (lf 1450033) (lf 53332555816989) (lf 3326257)) (node (lf 29139004465171) (lf 12685107381) (lf 486445941139456036) (lf 10200776728)) (node (lf 33537319477275) (lf 5436383241) (lf 69826572574767) (lf 1597608)) (node (lf 8486322024707295297670) (lf 5436448785) (lf 2089087) (lf 139653010145376))) (node (node (lf 13355901063) (lf 132503030800529) (lf 69825364451415) (lf 3244363)) (node (lf 30238247673875) (lf 2089151) (lf 468430992672604198) (lf 139648178307096)) (node (lf 53328528777241) (lf 1794255) (lf 62129856946257) (lf 126455917625396)) (node (lf 876589) (lf 1080978823360118928) (lf 1157564758855909600) (lf 17046683755)))) (node (node (node (lf 286739) (lf 7315234829) (lf 51682885550102) (lf 3293463)) (node (lf 112161729912964) (lf 34638307680295) (lf 53332690051153) (lf 3178861)) (node (lf 14429642899) (lf 680003) (lf 1117024664621465828) (lf 12080930868)) (node (lf 1351843) (lf 15906611405) (lf 679987) (lf 15033983072))) (node (node (lf 2483134469) (lf 7449468967) (lf 8255152219) (lf 3227943)) (node (lf 1543675923) (lf 12819341499) (lf 9445746397716005191840) (lf 98965710602256)) (node (lf 720660063086346376) (lf 5839052807) (lf 7315693645) (lf 1925155)) (node (lf 8412526040113556504708) (lf 14027448463) (lf 1040507) (lf 126458199326806))) (node (node (lf 2617319431) (lf 11879702697) (lf 6510321693) (lf 3277119)) (node (lf 29139004465157) (lf 69823216705591) (lf 129757943210180) (lf 98966247473176)) (node (lf 51131384602653) (lf 57179973926920) (lf 110621361578709332567638062) (lf 15436415078)) (node (lf 97318121808009) (lf 7583965201) (lf 69827176546366) (lf 131956697071716))) (node (node (lf 1140924423) (lf 3557187603) (lf 12913288357382577635406) (lf 3178833)) (node (lf 47832447000599) (lf 17114325167) (lf 62129454243941) (lf 12080021532)) (node (lf 1297089471455658000) (lf 1053962173398220994) (lf 508967238281003056) (lf 136351522422836)) (node (lf 1417379) (lf 12470404365078690807826) (lf 3227907) (lf 139654620758136)))) (node (node (node (lf 1335429) (lf 12684992677) (lf 16711885015) (lf 3293467)) (node (lf 13892722831) (lf 34088551858214) (lf 53332622934096) (lf 3244399)) (node (lf 1253401) (lf 1613893) (lf 893035) (lf 1597475)) (node (lf 55528894341157) (lf 5436465223) (lf 2040023) (lf 15436636262))) (node (node (lf 9463472261) (lf 11879702695) (lf 6376087579) (lf 3195179)) (node (lf 3025491222364862709779) (lf 33539064504349) (lf 6913040483) (lf 117657408552976)) (node (lf 972865490711134344) (lf 98531217821735768159698950) (lf 132507057823917) (lf 16107462768)) (node (lf 10846928735012479320070) (lf 16040714383) (lf 8523833403) (lf 136353804124246))) (node (node (lf 4765048839) (lf 132503030849681) (lf 15101305037) (lf 3178821)) (node (lf 10268876947) (lf 12819325111) (lf 129757741613220) (lf 117657945423896)) (node (lf 3394471143134332092428) (lf 876623) (lf 140203907735759) (lf 16644374648)) (node (lf 792726454291169416) (lf 123709085573265) (lf 17249067257) (lf 15772467302))) (node (node (lf 1677860873) (lf 33538661720085) (lf 123710025162959) (lf 3342675)) (node (lf 10256777027746147745798) (lf 17248526513) (lf 7584161895) (lf 14362001436)) (node (lf 1319057) (lf 7315529805) (lf 141303419314385) (lf 117659958689846)) (node (lf 1532079) (lf 14765719700) (lf 3318163) (lf 1532079)))) (node (node (node (lf 1597575) (lf 15906349229) (lf 16711950553) (lf 3244321)) (node (lf 927837190414786694) (lf 12282290327) (lf 123710025179345) (lf 3252619)) (node (lf 18143619751945) (lf 11953940561512599404548) (lf 1941739) (lf 14362632278)) (node (lf 99517413531813) (lf 7449731143) (lf 2089143) (lf 16107044931))) (node (node (lf 10000375941) (lf 16040452263) (lf 14967070875) (lf 3326251)) (node (lf 84672462880915) (lf 4094074925) (lf 55531981545509) (lf 15771762704)) (node (lf 1270064576834265106) (lf 1035941177349128326) (lf 69826572574823) (lf 17046986878)) (node (lf 127005338443943) (lf 7583965263) (lf 8188166236) (lf 15033262176))) (node (node (lf 13355786375) (lf 16174686381) (lf 69825498701915) (lf 3211591)) (node (lf 12147957909) (lf 1564855) (lf 56631493189671) (lf 10201423896)) (node (lf 999903581619568790) (lf 1679555) (lf 9372026984762366017710) (lf 13087703092)) (node (lf 1044931881915957384) (lf 132505178579089) (lf 141303956250849) (lf 16107044971))) (node (node (lf 92919001325703) (lf 32988905898004) (lf 15101321423) (lf 3244383)) (node (lf 118207768879251) (lf 140750240579760) (lf 8121032805) (lf 876572)) (node (lf 123705863905425) (lf 7315496973) (lf 9445818464107209818288) (lf 12214689846)) (node (lf 1053944579064430754) (lf 1761367) (lf 3326221) (lf 1053944579064430754))))) (node (node (node (node (lf 155653) (lf 4094009381) (lf 51682885648454) (lf 3211543)) (node (lf 684626317392527492) (lf 12148048020) (lf 17114587343) (lf 3228003)) (node (lf 118207768879239) (lf 1597507) (lf 132506789388457) (lf 1376291)) (node (lf 319523) (lf 14832738501) (lf 1007667) (lf 14362001475))) (node (node (lf 1409359877) (lf 7449485359) (lf 1794139) (lf 3309861)) (node (lf 7674638256168252850312) (lf 4228341811) (lf 141302345441489) (lf 9663963152)) (node (lf 17593863929864) (lf 5839118407) (lf 62129722662957) (lf 15435874339)) (node (lf 125906229502117) (lf 14027448519) (lf 17249018089) (lf 17047249022))) (node (node (lf 7231862348606289805445) (lf 62125695688721) (lf 6241869853) (lf 3178813)) (node (lf 15944596496389) (lf 12685058221) (lf 468429893160960036) (lf 10200834072)) (node (lf 51129237069845) (lf 57179973926980) (lf 69826438291535) (lf 14362673238)) (node (lf 97318121824421) (lf 62128917192781) (lf 69827243532351) (lf 126459138850916))) (node (node (lf 13356032135) (lf 16174686353) (lf 69825364418639) (lf 3260747)) (node (lf 47830433718291) (lf 12819325111) (lf 495453140528185382) (lf 286748)) (node (lf 53328528777233) (lf 1925327) (lf 62129722695729) (lf 12080472116)) (node (lf 876591) (lf 6107619411) (lf 3162371) (lf 17047576702)))) (node (node (node (lf 9518817198302440767492) (lf 11879686309) (lf 14967038151) (lf 3326231)) (node (lf 9731956871) (lf 34638307680279) (lf 53332690051105) (lf 3309933)) (node (lf 12282159239) (lf 811075) (lf 1080992019110461608) (lf 12214255651)) (node (lf 1368227) (lf 14832738445) (lf 67076786634802) (lf 15301640259))) (node (node (lf 2483200005) (lf 4228243471) (lf 6241869851) (lf 3309863)) (node (lf 1812111379) (lf 12819325083) (lf 9445746397716005126304) (lf 100065222246416)) (node (lf 7969714099905612644488) (lf 6912794631) (lf 7315693613) (lf 1335403)) (node (lf 1368103) (lf 16040714439) (lf 1007707) (lf 14362173526))) (node (node (lf 4764803079) (lf 132503030849705) (lf 6241755165) (lf 3309887)) (node (lf 10182728842672787832836) (lf 69823216672815) (lf 129757943210148) (lf 100065759117336)) (node (lf 51131384569877) (lf 57179973910536) (lf 110621361574202983892762670) (lf 1376363)) (node (lf 128104984289445) (lf 62128917192721) (lf 69827176415294) (lf 136354743648356))) (node (node (lf 1677795335) (lf 3959873587) (lf 123710025195735) (lf 3162451)) (node (lf 47832446984211) (lf 12819341489) (lf 66527500755045) (lf 12214255644)) (node (lf 10805780625) (lf 1679437) (lf 508967238012370992) (lf 139650057355316)) (node (lf 1532077) (lf 14832836805) (lf 3252619) (lf 1532077)))) (node (node (node (lf 1597573) (lf 11611185293) (lf 14564384921) (lf 3326235)) (node (lf 113811198713999) (lf 34088551858198) (lf 53332622934048) (lf 3285391)) (node (lf 18143619768341) (lf 6778626117) (lf 909419) (lf 1335363)) (node (lf 55528894275589) (lf 6376005711) (lf 2039991) (lf 1925187))) (node (node (lf 10000343173) (lf 12819243183) (lf 4501428942933745877018) (lf 3244331)) (node (lf 10134659219) (lf 4094124085) (lf 106993846205060452603936802) (lf 123154966773776)) (node (lf 972865490711117960) (lf 118211393151111) (lf 1080994218401956012) (lf 16643981347)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 8255283293) (lf 139652339056726))) (node (node (lf 9597689991) (lf 11879686313) (lf 123160135155916) (lf 3227973)) (node (lf 12147925139) (lf 1564859) (lf 1892455) (lf 123155503644696)) (node (lf 14966546575) (lf 876635) (lf 140203907735727) (lf 17047027838)) (node (lf 1044931881915957412) (lf 132505178595473) (lf 141304358904033) (lf 131956831289446))) (node (node (lf 9739988966106397196292) (lf 32988906012708) (lf 140202833862871) (lf 3178845)) (node (lf 10256777044238822162438) (lf 17248526497) (lf 8121032807) (lf 15033171996)) (node (lf 15100813457) (lf 6241755205) (lf 9445818464107210014928) (lf 123157516910646)) (node (lf 1925295) (lf 14497120404) (lf 3326211) (lf 1925295)))) (node (node (node (lf 1335443) (lf 15906218125) (lf 15101272217) (lf 3293473)) (node (lf 26940249612297) (lf 104465886920854) (lf 123709890961617) (lf 3187075)) (node (lf 144128933447761928) (lf 15369609413) (lf 1958123) (lf 15033172003)) (node (lf 125905692598437) (lf 5302181903) (lf 1892567) (lf 16107724912))) (node (node (lf 13221601413) (lf 16040583343) (lf 122060556427418) (lf 3178801)) (node (lf 1220629) (lf 4094074909) (lf 59930430971941) (lf 131951059927056)) (node (lf 12550627475) (lf 5436399685) (lf 62129856897103) (lf 12080971828)) (node (lf 100616656707719) (lf 62128917192783) (lf 8188166204) (lf 15772418144))) (node (node (lf 11208351879) (lf 132503030833297) (lf 53332690001999) (lf 3227975)) (node (lf 12147925125) (lf 17114325175) (lf 61029808136231) (lf 15771828248)) (node (lf 999903581619536014) (lf 1794253) (lf 8855513644349823500462) (lf 117659824472116)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 17249018097) (lf 16108052592))) (node (node (lf 84122371432581) (lf 103915996881045) (lf 17114603743) (lf 3277151)) (node (lf 10268893319) (lf 140750240579744) (lf 8121098345) (lf 1925148)) (node (lf 15100813465) (lf 14027432133) (lf 9445818464106941382832) (lf 15772074038)) (node (lf 1417261) (lf 52232641470535) (lf 3178773) (lf 1417261))))) (node (node (node (node (lf 155655) (lf 7315234853) (lf 51682885648406) (lf 3227927)) (node (lf 756683911430455428) (lf 103366241058964) (lf 9371954918371161194702) (lf 3309923)) (node (lf 118209782161559) (lf 565315) (lf 136904835899561) (lf 1376419)) (node (lf 417827) (lf 15906480325) (lf 811091) (lf 14362894422))) (node (node (lf 2483101701) (lf 4228243495) (lf 6376104027) (lf 3326245)) (node (lf 7674638256168252833928) (lf 4228341787) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 119307280507017) (lf 6912860231) (lf 7584194637) (lf 15436374118)) (node (lf 125906229436549) (lf 14966989007) (lf 17249018073) (lf 123159664394326))) (node (node (lf 1105927) (lf 62125695672337) (lf 6510321741) (lf 3211583)) (node (lf 29139004497941) (lf 103916332548268) (lf 486445941139210276) (lf 10939990040)) (node (lf 33537319477269) (lf 43985163288584) (lf 69826438291503) (lf 15033761888)) (node (lf 92919941079177) (lf 7584096337) (lf 69826438225983) (lf 15301697636))) (node (node (lf 7305658333200028598407) (lf 3691421747) (lf 12913153249393756520526) (lf 3293515)) (node (lf 30238247673863) (lf 12819292335) (lf 1071984270166769830) (lf 1335324)) (node (lf 53328528744465) (lf 1794243) (lf 62129722499121) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 3187075) (lf 136355548954736)))) (node (node (node (lf 1106053) (lf 12685025453) (lf 999917878962077846) (lf 3195163)) (node (lf 113809185431687) (lf 30239992635415) (lf 53332689952801) (lf 3342701)) (node (lf 14429642887) (lf 1614019) (lf 1117024664621465768) (lf 12215148598)) (node (lf 1351717) (lf 15906480269) (lf 2089209) (lf 15302418532))) (node (node (lf 4630683653) (lf 7449600047) (lf 6376087635) (lf 3326247)) (node (lf 5570207763) (lf 104466222637210) (lf 9445746397715736690848) (lf 9664225296)) (node (lf 972865490711134356) (lf 56630687948871) (lf 110016382146554406048989228) (lf 1925283)) (node (lf 56628540203047) (lf 13893165199) (lf 1007675) (lf 15772336214))) (node (node (lf 2617434119) (lf 11879702673) (lf 12839366271999406604316) (lf 3326271)) (node (lf 10182836931262867980292) (lf 1432179320012849198) (lf 1062977070777794724) (lf 10201096216)) (node (lf 3394471143134332141580) (lf 647235) (lf 140203907735783) (lf 1925288)) (node (lf 128104447385737) (lf 101553901350691461298487312) (lf 69826371108926) (lf 139653278580836))) (node (node (lf 1140924421) (lf 3691405331) (lf 140202833862875) (lf 3227987)) (node (lf 47832446984199) (lf 17248542909) (lf 7047274597) (lf 548892)) (node (lf 1319065) (lf 5436448837) (lf 508966138500743216) (lf 12214362166)) (node (lf 1925293) (lf 14564237461) (lf 3260675) (lf 1925293)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 136904298930391) (lf 3178785)) (node (lf 11745222791) (lf 30239925518358) (lf 53332622835744) (lf 3309935)) (node (lf 13745439023113) (lf 5167947781) (lf 876643) (lf 1597603)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 2089191) (lf 1597547))) (node (node (lf 11074084997) (lf 12819226791) (lf 14967087323) (lf 3260715)) (node (lf 10403094675) (lf 4094124061) (lf 1876069) (lf 125353990062096)) (node (lf 1270064574820999186) (lf 127008023044231) (lf 1067481769849749676) (lf 16644333688)) (node (lf 100617059377319) (lf 1712209) (lf 8255152189) (lf 125359358771296))) (node (node (lf 10134560903) (lf 132503030833321) (lf 1826911) (lf 3293509)) (node (lf 99516071190661) (lf 17114325179) (lf 61029808365639) (lf 125354526933016)) (node (lf 855771900466610318) (lf 12175328519692063703106) (lf 140203773452495) (lf 100067638165556)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 17249067249) (lf 136354877866086))) (node (node (lf 84122371432583) (lf 32988906012692) (lf 15101321431) (lf 3293533)) (node (lf 10268893331) (lf 17248428193) (lf 66528037642341) (lf 15301640220)) (node (lf 1843361) (lf 7315497029) (lf 9445818464107210014896) (lf 125356540198966)) (node (lf 1532067) (lf 14765555860) (lf 3350935) (lf 1532067)))) (node (node (node (lf 1597587) (lf 1433647) (lf 16711884953) (lf 3178789)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 141302345474265) (lf 3219847)) (node (lf 17593863946260) (lf 15369543813) (lf 1941613) (lf 15033720928)) (node (lf 99517145063557) (lf 7449862223) (lf 1892535) (lf 16643981379))) (node (node (lf 11074183301) (lf 16040452239) (lf 1810525) (lf 3211569)) (node (lf 15944596496403) (lf 4094009373) (lf 59930162274341) (lf 136349106503696)) (node (lf 14698111123) (lf 4765294601) (lf 62129856897071) (lf 12215189558)) (node (lf 127005875314855) (lf 6510223437) (lf 8188035132) (lf 131956428636256))) (node (node (lf 13355835527) (lf 11879653521) (lf 69825498701911) (lf 3162443)) (node (lf 810731505810817156) (lf 1564847) (lf 495453140528414790) (lf 131951596797976)) (node (lf 1318945) (lf 1925325) (lf 9372022478413690945710) (lf 123157382692916)) (node (lf 385069) (lf 1080987069898670284) (lf 17249018081) (lf 16643981419))) (node (node (lf 92918464454789) (lf 103366241058964) (lf 14967070935) (lf 3293535)) (node (lf 12282175639) (lf 1153025970829394080) (lf 132506789404901) (lf 16107044892)) (node (lf 15100813457) (lf 14832771277) (lf 9445818463007429755056) (lf 131953610063926)) (node (lf 3288703013) (lf 52232641470487) (lf 3227925) (lf 3288703013))))) (node (node (node (node (lf 548871) (lf 7315365933) (lf 47834259308566) (lf 3277079)) (node (lf 9887797121270329483268) (lf 1499191) (lf 1843297) (lf 3342691)) (node (lf 12282159251) (lf 581699) (lf 136905372803241) (lf 12080021539)) (node (lf 811043) (lf 13758931085) (lf 811059) (lf 15033172035))) (node (node (lf 4630585349) (lf 3154436111) (lf 6241869907) (lf 3211559)) (node (lf 1204243) (lf 4501284810151336230938) (lf 8302034753247350751392) (lf 11275468816)) (node (lf 119307817394313) (lf 6912925767) (lf 7584194605) (lf 876579)) (node (lf 8412490009117514285188) (lf 16040730831) (lf 140754200363224) (lf 125358687682646))) (node (node (lf 1543577607) (lf 1369121227842879504) (lf 53332555702301) (lf 3244351)) (node (lf 29138736029701) (lf 1564735) (lf 128108474179749) (lf 11275534360)) (node (lf 51129505521685) (lf 57179302821896) (lf 110620845065368920025317422) (lf 15302197348)) (node (lf 128104447402121) (lf 6510223377) (lf 69827176546398) (lf 15772450916))) (node (node (lf 1122313) (lf 3959857203) (lf 12913288357932669026382) (lf 3342667)) (node (lf 47830433718279) (lf 17114325175) (lf 1908841) (lf 1376284)) (node (lf 1297054836503805968) (lf 1925339) (lf 508967238281003088) (lf 131953475846196)) (node (lf 1433773) (lf 6107586579) (lf 3195139) (lf 139654083887216)))) (node (node (node (lf 1204357) (lf 11879686285) (lf 15101272279) (lf 3244315)) (node (lf 11745239183) (lf 34638307581975) (lf 53332555735073) (lf 3211631)) (node (lf 7896026202252887867526) (lf 1630403) (lf 1925227) (lf 548899)) (node (lf 29140078338053) (lf 1695823) (lf 2040039) (lf 15435874371))) (node (node (lf 4630814725) (lf 4058562945784431820814) (lf 8255168603) (lf 3162411)) (node (lf 1812127763) (lf 1548349) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 972861642219094152) (lf 56630687883271) (lf 132507057823949) (lf 16107044899)) (node (lf 56628540137479) (lf 16040845519) (lf 8523833435) (lf 131955757547606))) (node (node (lf 4764917767) (lf 16174686383) (lf 15101305051) (lf 3350935)) (node (lf 99516071190675) (lf 1432213954964701230) (lf 127558718357668) (lf 13087473688)) (node (lf 3394471141484863324172) (lf 745551) (lf 132507192058031) (lf 16107503728)) (node (lf 128104984289417) (lf 132506252353743) (lf 1153061708313116862) (lf 15435915366))) (node (node (lf 1677795333) (lf 1482805) (lf 15101321435) (lf 3277139)) (node (lf 10256632912558071889926) (lf 12685025441) (lf 66528037642343) (lf 1597468)) (node (lf 15100813465) (lf 6241787981) (lf 132507191877809) (lf 13087719478)) (node (lf 1433763) (lf 14765719748) (lf 3293443) (lf 1433763)))) (node (node (node (lf 1335431) (lf 12684992653) (lf 123709622509721) (lf 3211553)) (node (lf 13892706439) (lf 34088551759894) (lf 53332488618016) (lf 3342703)) (node (lf 18143619768329) (lf 6778560517) (lf 1007723) (lf 14362001443)) (node (lf 10773348923200854310916) (lf 6375989319) (lf 2089175) (lf 1925315))) (node (node (lf 13221568645) (lf 11745419407) (lf 14832853147) (lf 3309867)) (node (lf 10403111059) (lf 33538661785629) (lf 59930162520101) (lf 126453501706256)) (node (lf 1270064576834273307) (lf 963883583311200390) (lf 1957999) (lf 17046683683)) (node (lf 96218610196615) (lf 6510223439) (lf 7315628093) (lf 126458870415456))) (node (node (lf 11208302727) (lf 11879686289) (lf 53332690034775) (lf 3342661)) (node (lf 10268876933) (lf 12819292335) (lf 61029808365607) (lf 126454038577176)) (node (lf 999887088542466190) (lf 1695949) (lf 140203773452463) (lf 12080144436)) (node (lf 1044928033423917192) (lf 123709085556881) (lf 17249067233) (lf 139653412798566))) (node (node (lf 92918464454791) (lf 29140413874196) (lf 140202833862863) (lf 3211615)) (node (lf 100615582834835) (lf 104466222547104) (lf 7584161893) (lf 15435874332)) (node (lf 10805780625) (lf 7315628109) (lf 8892402629997261095088) (lf 126456051843126)) (node (lf 1925307) (lf 120960776175764) (lf 3211529) (lf 1925307)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 136904298930329) (lf 3195173)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 141302345474257) (lf 83572547584016)) (node (lf 13745371906056) (lf 1026932878448541828) (lf 7584194661) (lf 15301640227)) (node (lf 125906229469349) (lf 7449731087) (lf 1761463) (lf 16644595832))) (node (node (lf 13221666949) (lf 8781505959783715618958) (lf 6510321755) (lf 3260721)) (node (lf 29138736029715) (lf 11658617006051033448476) (lf 486445941139456068) (lf 139647641436176)) (node (lf 119859250946194) (lf 5436399625) (lf 69826572574799) (lf 1376323)) (node (lf 127004935774343) (lf 7583965261) (lf 7248511036) (lf 136354475212896))) (node (node (lf 11208417415) (lf 16174686377) (lf 69825498701903) (lf 3195211)) (node (lf 1237015) (lf 17114325167) (lf 495453140528414758) (lf 136349643374616)) (node (lf 18143888220177) (lf 1695939) (lf 1974385) (lf 125356405981236)) (node (lf 483373) (lf 1008921229322190992) (lf 17248952545) (lf 16644923512))) (node (node (lf 92919001325701) (lf 12617949348) (lf 17114587355) (lf 3318163)) (node (lf 14429659287) (lf 140750240481440) (lf 128108608659625) (lf 16643981340)) (node (lf 1335331) (lf 15906513101) (lf 1007715) (lf 136351656640566)) (node (lf 4094042157) (lf 47834326425623) (lf 3277077) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x100a3f5c3270805 0x172a3f6c32d08b6 0xb7c0fc47ef8b52 0x172a16ac2d505bf) (w 0x111424947f18b02 0x179430e81968fe7 0x4723fac00b0bc6 0x14e42e447f781d2)) (q (w 0x1fee03881208ff3 0xda23fec5830525 0x10123ffc47908de 0x99414948018b12) (w 0x3d407d801e9007 0x201e0b78130900b 0xb4e16982dd03f1 0x1372404c16d0261))) (q (q (w 0x3641f8480b8962 0x203e0ba87be901b 0x1d12408c69d0cbd 0x175c25448138836) (w 0x205e0ba847b102b 0x1d6c40cc5970ed5 0x2076277856a9037 0x1e0240fc5850805)) (q (w 0xa6a410c2e105b2 0x16a42e3482385ce 0x209e2c085c6904b 0x16a42e448298806) (w 0x67c3e381f89057 0x1832416c1890332 0x180c077460d8d3a 0x20c606c86e8905f)))) (q (q (q (w 0x9da419c25303f1 0x89c148483584ca 0x97c18042278456 0x16342c887b28457) (w 0x17c62f88608906f 0x9fa304c0d90ed5 0x19fc3324839833e 0x20ee0f283550c6e)) (q (w 0x20a241ec0d30501 0xbe21cdc39b073e 0xb8417f439f84be 0x17d431c482982da) (w 0x6ec14d463983ca 0x56a420c2d9107f 0x1a64302484385c2 0x182e2fa860a8c0b))) (q (q (w 0x7a105c20b03f1 0xa6a3cfc7350f3e 0x5ec3ae4845836a 0x21260bd87a4908f) (w 0x212e0cf825f03b5 0x21360c4818b03ad 0x172a427c4750819 0x2d40aa48518b5e)) (q (w 0x214e0b6812882ab 0xbfa31bc63703c9 0x11ec421485584be 0x1e14402484382ea) (w 0x16f2402c0ff0e32 0x16f242bc4490576 0xaec13948598b52 0xd54408868e90b7))))) (q (q (q (q (w 0x854299485d8a8e 0x125a42fc4c9099e 0x99413948618892 0x219634c866090c7) (w 0x16ea433c57f0981 0x11742014869855e 0x21b6157828090d7 0xa42437c5870521)) (q (w 0x17d42f9487184ca 0x17d628e85b88be7 0x1252439c5a90b71 0xc3c19b4875878a) (w 0x21de15782fc866f 0x21e63ba851f0ef9 0x102243dc3c5092d 0x21fe22e887d81d2))) (q (q (w 0x2a440c5270b75 0x125a2f4c5eb0bd2 0xdfc29a45eb82ca 0x16f229ac5750af6) (w 0x37c14b4883855e 0x221e1ba85b8910b 0x1ba2444c1b903f1 0x147c2dc488b82c2)) (q (w 0x223e0d1827e911b 0x133a2f5c3c50bd5 0xf141a148918622 0x18ce31981e49127) (w 0xd5244ac57f097d 0x58424b46618cc2 0x226616081f8912f 0x1a9a44dc5810b79)))) (q (q (q (w 0x160c2e5489d80e2 0x22860378122913f 0x178e2f285e30015 0x101a2f2c2d905ed) (w 0xabc17b48a381d2 0x229e0b08492914b 0xbda454c5a91119 0x99414a48ab82e2)) (q (w 0x2ec21e83f0915b 0x22c62c48294915f 0xc7426748b3880e 0x22de2c48406916b) (w 0x16e2459c0e91165 0x48a45cc51f0892 0x160c2de48bb818e 0x9d245fc275117b))) (q (q (w 0x230e06288c18576 0x231e38088c584ca 0x1b9a464c45d0921 0xfda465c5a910ae) (w 0x11743a948cd863a 0x176c3f348cf8e86 0x234e05a815691a3 0x16ea46ac0670691)) (q (w 0x19da46bc5270572 0x11a4408c3551022 0x236606f840688d3 0x226246dc5810805) (w 0x112443d48998586 0x237e0b586be91bb 0x238622481630925 0x238e1e284490921)))))) (q (q (q (q (q (w 0x132a472c4190b4d 0x129a473c4cf070a 0x31437948e98746 0x15ec1bf857491d7) (w 0x23b62c284dc86ff 0x93444c48ef880e 0xb52478c2ff05f6 0x23ce17d830104ae)) (q (w 0x28a47ac3c90691 0x14e42e348f7811e 0x23ee25884de91f3 0x69e0f581a704fd) (w 0x20ea0f5c18d04f9 0x138247ec5430a8a 0x15c09848ff8b0a 0x240e29c84de9203))) (q (q (w 0x12b2482c24f05fd 0x1d943ff490788aa 0x96416947ff8eb2 0x12b2484c2fb0602) (w 0x11c4256490b88ea 0x147c2dd490d879e 0x4c4019812c921f 0xb4c11882fe9223)) (q (w 0xb4a489c2c31132 0x245617d830104ae 0x93448bc08f047d 0x226448982d31233) (w 0x7e2489c9150586 0xc0416882d704b2 0x23fc20342d185f6 0x24762ef85749237)))) (q (q (q (w 0x130a48fc3270811 0xc9c20349218622 0x82e119820a9247 0x23da492c0d907e5) (w 0xf241a548f785e2 0x17ce2f9800a924f 0x2262494c24f1131 0x24ae18082ff05ae)) (q (w 0x28a496c32709c5 0x694141492f8116 0xf2429c856a9263 0x24d629c85689267) (w 0x15b20f5c2af03d5 0x12c427049378792 0x24b249dc3271273 0xb4c17f493d8a72))) (q (q (w 0xf2434f493f82ea 0x250e01b83f29283 0xa6a4a2c0d70266 0x2194329494785b2) (w 0x24a4168486586aa 0x96418042d19256 0x146c2ae49298586 0x156e28d855a8abb)) (q (w 0xce22acc51b0ab1 0xc3418f4339861e 0x7060c581c0863f 0x6a2299c5190a65) (w 0x104c49241a98312 0x82e0c4820a9257 0x6c2296c5110a59 0x60c0d941b18306))))) (q (q (q (q (w 0xfa618483e88367 0xcc218cc3050631 0x6040ca4331860e 0x15262898548832b) (w 0x151a2a5c5130a95 0x145425945478a26 0x65e0c081968967 0x24ea420c10b1081)) (q (w 0x7d40d3493b89da 0x24560b88914834f 0x23f21cdc4630735 0x5c448948fd8a26) (w 0x24ce27889329227 0x2a3fac1810fe9 0x179c00545ef8bde 0x2e2f6800a8bcf))) (q (q (w 0x7922f6c62f03c9 0x18d40f2462f8c62 0x18c632e835483cb 0xd5231ac65f06a9) (w 0x19941aa465d8cc6 0xd5633383548cbf 0xfa2331c66d07d1 0x19c41f446658cde)) (q (w 0xfa633583e88ccf 0x12ca335c6830965 0x1a14259466d8d0e 0x12ce34084b28cdf) (w 0x17b2300c69b0c01 0x1a6c31845ed8d36 0xfa634d83e88c63 0x187a259c69b0965)))) (q (q (q (w 0x1a742f3461f8d3a 0x18be34e862e8bcf 0x17f231ac69d0c69 0x1a6431045fd8d32) (w 0x18a634c86288c43 0x196a329c6990ca5 0x1a64331465b8d32 0x19ae34c866a8cc7)) (q (w 0x2a31fc6930c7d 0x1a4c0f2400b8d26 0x1976349865c83cb 0x186a308c67f0c21) (w 0x19fc32a461b8cfe 0x19c633f86748cab 0x17ba33ac67f0cf9 0x19fc32f45ef8cfe))) (q (q (w 0x1936327864c8cbf 0x184a312c64f0c49 0x193c31646138c9e 0x17e632785f88c5b) (w 0x7a320c64f0c81 0xd7c00f464f8f2e 0xc36186801e86bf 0x7a33ec711003d)) (q (w 0xc0c00f467f8f2a 0xc3e187801e8607 0x7a1acc359003d 0x1d0400f436586ca) (w 0x1a0e3c6801e8d03 0x7a342c7a3003d 0x1e1400f46878f36 0x1a663b7801e8d27))))))) (q (q (q (q (q (q (w 0x7a34dc791003d 0x1e2400f469d8d9e 0x1c463ac801e8d9f 0x7a357c6af003d) (w 0x741b4401f8dde 0x1bbe38a8368803b 0xda2009c01306d1 0x1cb437740198032)) (q (w 0x193e396864e86d3 0x19fa33ec17f0cf9 0x1c4c181467f8e56 0x19b60c3866c8607) (w 0x12ca337c1870cdd 0x61c33544b3830e 0x1a0638286808cd7 0x1a12341c7210d05))) (q (q (w 0x1cc434346858e72 0x1a4e38c86928d0f 0x1a6a34cc70d0d31 0x1b1434e469b8e4a) (w 0x1b3e38e86ce8d3b 0x1aba377c7090e21 0x1b9400f46a58d4a 0x6400e879e803f)) (q (w 0x9d2357c7df0026 0x67c141470d84ca 0x34406b86808e23 0x1cb628f89368e2b) (w 0x15d23a0c3270ec1 0x17a23acc5010a9a 0x101420483e50652 0x1d9c29c87608edf)))) (q (q (q (w 0x1e260ce82828f0b 0x1e363e684f50fcd 0x1dd23c8c4f90f99 0x13e43af479589f2) (w 0x1e6e27d89368f2f 0x17223d1c31107e9 0xf413f49378a6e 0x16e20d3c1a71293)) (q (w 0xd2a4a5c4c10afe 0x634261494d878a 0x69e0d38280929f 0x95e12b824d03f1) (w 0xbda4a8c0e10bd1 0x11644284953858e 0xeec1e1835490a3 0x255e290856692ab))) (q (q (w 0x15a24acc0c30245 0x2e24adc5110a26 0x2c303495d8212 0x9b4149495f81e6) (w 0x124a4b1c0e112c3 0x1624149496588b2 0x25a600585fe92cf 0xc0a4b2c44112c9)) (q (w 0x1aba4b5c0d301b6 0x17ba4b6c48108fa 0x14e426e496f817a 0xa424b9c4b112e3) (w 0xb8417e49758b06 0x1444289856692ef 0x61c260871e92f3 0x3944a8497b8302))))) (q (q (q (q (w 0x25f629c856692a3 0xc2c3c5851f097d 0x145c2dd497f860a 0x16a448749818a22) (w 0xafe32182be9307 0x2552150c2a10bda 0x79432446438b56 0xa824c2c29d059e)) (q (w 0xa862df85b90a2e 0x11a24c3c5170b71 0x11a642c85bd0b56 0x16f24c4c26b0b15) (w 0x263615a898b8b5a 0x263e084810d0f3d 0x264611082230b91 0x26424c9c0bb0245))) (q (q (w 0x25d6110821f12ea 0x19a24bbc5d512ed 0x19041aa46698c62 0x88410f8296932b) (w 0x261e2888986932f 0x25da4ccc1ff0b7d 0x22542dc497782e2 0x3324cdc52906da)) (q (w 0x13c270496992d2 0x88c10f88fa933b 0x268625884c0933f 0x268e1cb839d09b9) (w 0x130a4cec04d1339 0x12c425f49a5805a 0x26a61db8660934f 0x26ae1b983770989)))) (q (q (q (w 0x26b628b85130b8d 0x173a4d7c377097d 0x12c44ce49b18a9a 0x12541ca85c69367) (w 0x7fc2dd49b588be 0x12dc2c549b78a56 0x22542dd44b78b66 0x22561db83488b67)) (q (w 0xc324dcc0a912d1 0xf1c1a549bb8082 0x14ac43389b6937b 0x7400c8682937f) (w 0x8044cc49c18026 0x24be0b8892e9333 0x151a4ddc1891375 0x98c3f349c38d22))) (q (q (w 0x16c42e449c58d7e 0xfcc1c18452938f 0x197c345852c9393 0x273634b85469397) (w 0x7400980190d25 0xb842e749cf8f5a 0x274e18b834693a3 0x2756131817105f9)) (q (w 0xfc41f98383063d 0x276600780d313af 0x124a4edc36108a5 0x116432f49dd8892) (w 0x116433049df88be 0x10441f849e188be 0x279628f856c93c7 0x244c478823b1131)))))) (q (q (q (q (q (w 0x7e2489c171122a 0x1252127c259049e 0x62413f4259878e 0x279e145858a922b) (w 0x1aea4f4c0db003d 0x1ad24f5c7db1226 0xc3a4f6c7c71226 0x16ac2dc49ef81a6)) (q (w 0x27a606989e893e3 0xa024f9c0d307e5 0x221420649499292 0x27d62d487f8910b) (w 0x26f24fbc08b0139 0x14a425f49f980e2 0xc141a149fb8626 0x268c24a49fd860e))) (q (q (w 0x2806192834293ff 0xa52501c6550d15 0x17bc4a88a05835e 0x1372503c6370c66) (w 0x27fc504c3950722 0x282e190834293ff 0x282506c68f0a91 0x652507c0a30062)) (q (w 0xf142484195840a 0x17b4344852c9423 0x28560b089dc9427 0x22212cc16504b1) (w 0xc605080a30062 0x209250bc0df0535 0xe2c0444a198a72 0x27c051820f0072)))) (q (q (q (w 0x286e28f85688073 0x287607a80fb0d01 0x1a0250fc4550805 0x4cc07a80fb00f6) (w 0x3ec0984a21825a 0x1372511c07502d6 0x289e29d8a25864a 0x28a649482d505f5)) (q (w 0x4ca515c4f30e91 0x4b2516c12d00aa 0x17544144a2f81fe 0x23fe47f87ea9463) (w 0xb1c06f829b0356 0x13cc519c7ef123e 0x68c2654a35864e 0x13ec3a741a38a62))) (q (q (w 0x41c0858680946f 0x36c06986809473 0x28f629f85c69477 0x1dbc07180e70be5) (w 0xe8251fc66106aa 0x14fc191839b8736 0x290619383488743 0x95e0b8825705ed)) (q (w 0x249a521c59f119d 0x1c447a4a4580e2 0x12c427484c0948f 0x10fc22b84929493) (w 0x2936222887a9497 0x293e0c181850521 0xf6c1a280710d59 0x29461828307076a))))) (q (q (q (q (w 0x294e18483071145 0x25fe3c584f512fd 0xc0417d82ab0415 0x29562d487a08417) (w 0x29662548a578bae 0xfc252dc5a90b15 0x47252ec3ef007e 0x294c3c14a5f82c2)) (q (w 0x298e05a830294c3 0x162a532c5070e7d 0x299e185830904ca 0x154c2e74a698b52) (w 0x29b611e815a94d7 0xc0a531c0d714c5 0xdc0944a6f81aa 0x37c09e816d0606))) (q (q (w 0xfd42098783080e 0xc241838a6307e2 0x29642c54a71886e 0x1e62539c30b0612) (w 0x19c39f878b1096 0xd1427384f909f6 0x212e18283070686 0x298253ac41b1019)) (q (w 0x25ac1f88a77881e 0x5d45394a79886e 0x29e43ab8a7704ca 0x1b343b684370872) (w 0x13ec4494a7394e2 0x1e8253cc305060e 0x29f62d48a7b8b2e 0x99452987830b16)))) (q (q (q (w 0x1db453fc30b0612 0xa12540ca710d9a 0x1bb44dd84491106 0x25ac1fa8a7d027a) (w 0x1d5c21b8a530f06 0x29cc3c3876d1502 0x12fa441ca710d9a 0x26ee185830509ea)) (q (w 0x12aa538c173094d 0x147c4dd4a7387b6 0x2a0627989fc9377 0x9f2541ca790f31) (w 0xc1c4354a85833e 0x11c44744a878612 0xc24183840691d3 0x2a2e03f873e9513))) (q (q (w 0x1544546c4770b9d 0x740098302951f 0x1cfa549c3cf1523 0xd40994a95833a) (w 0x2a6612f873e952f 0xf1c39f80810d59 0x19c20d8787068a 0xc1c0b68129025a)) (q (w 0x214a05bc0b7060a 0xc2418388d91516 0x236653180b70606 0x1e0c2098a8b0265) (w 0x2dc181816d11b2 0x177c25540b794c6 0x2a2e12f882891b3 0x29e43d087990baa)))))))) (q (q (q (q (q (q (q (w 0x104c3c3878310d6 0xc24183873f0836 0x2a760b6812c9537 0x296254fc16d0265) (w 0xf545494a5988e6 0x29be05a8a6e9527 0x24fa105c20b04f9 0x82c16188990492)) (q (w 0xc0a105c7930e26 0x67c39f4a95952a 0x177c4dd87989543 0x26ec0ba820a9377) (w 0x26ee53e85bc8417 0x1e1c2248a530f06 0xabc376820b14fb 0x2a8439f878b0502))) (q (q (w 0xa0c3b680b70d9a 0x2a8623d85ce8417 0x173a105c96b0415 0x1c32241c5510906) (w 0x29fc36645518576 0x82c3ab876d016e 0x82e3108196816f 0x48a20ac41514c1)) (q (w 0xf442564aa380e2 0x2a9e0b682fa954b 0x4a2554c17b0259 0x1fda555c16b0102) (w 0xe0c1f94aad82c2 0x278c20889c8955f 0x2abe55783f093c7 0x29824e4c9c907e1)))) (q (q (q (w 0x23143ab896b13c6 0x10744e449e38dda 0x1db44f186cd14c6 0x220e05b879d1106) (w 0x1e0a4e4c7931525 0x37c07f89e39512 0x1d5c537816f025a 0x107c2c687a114d2)) (q (w 0x298e2ee85a694c3 0x29942d34a69883e 0x1e74530876c94cb 0x1e0a441c883016e) (w 0x1b345298a618b22 0x1db405b879d1106 0x220e54a8282816f 0x1e82537c45107ed))) (q (q (w 0x5409f4a938b1a 0x2ac652986cc952b 0x1e1a559c787083e 0xc1c2014ab5950e) (w 0xf5400c4ab78612 0x12a42578439074a 0x5bc07d815a8873 0x11e404b82ab1562)) (q (w 0x10dc2288019027e 0x2ac63c380150f26 0x11ec3cc8a190f41 0x5bc254843908aa) (w 0x2ac43c98a530d9a 0x1e3c55987870bba 0x1db42c880b70f06 0x21ac54944398b1e))))) (q (q (q (q (w 0x16443c18309060e 0x2ec13a44398872 0x83c15582de9563 0x22c04f815b0146) (w 0xf1c03386ad02d6 0xc1c4fe8347076a 0xb7e18287930e26 0xb7c27985950f1d)) (q (w 0x1e40ec42df88aa 0x1ab403b892e9567 0x1d5c42583b5078e 0x1e842d4858b04ca) (w 0x1cfc3cc825f0baa 0x2ae6185830914f2 0x1db421c879d016e 0x104c06c8a9c9577))) (q (q (w 0x2afe16982f6957b 0x16a45338abd0ead 0x2dc2cb87a10206 0x1e439f4abd8eda) (w 0x1e8416f84029583 0x3ec1848307150e 0x1e7405b8abd0f06 0xf1c42542df8872)) (q (w 0x1e4c38989130d5a 0x2a1e0b086ec9097 0x1b344258a7f0ead 0x10e43ce8abb05be) (w 0x287c25442df8eda 0x212e18483071536 0xcd41da8a810f1d 0x1e6250fc40d094e)))) (q (q (q (w 0x294453fc9fd09f6 0x40c4f14a51876a 0xaec37649e381be 0x2aee07d81289503) (w 0x2b0420d89e30261 0x114400c49e382f6 0x103450f8333086e 0x294c3c1810d08ea)) (q (w 0x278c36681750f26 0x1e7405b82df0f0e 0x1b3221cc76d0872 0x1e1c4f1843914ee) (w 0x2de3b680b705be 0x1db216fc47b0955 0x106c366443994ee 0x264c1f844398872))) (q (q (w 0x5740b986ad00e2 0x278e02b80829327 0x10e40bd89930d99 0x287e2ef84ae9327) (w 0x11bc4e4c0191391 0x12bc25483d5079e 0x10e44c985df0f26 0x29de00c8a909327)) (q (w 0x2a460e9823505fd 0xdf41e787931391 0xb5442c87a09393 0x8ac49482ff055e) (w 0x1cfc3c9871304be 0x264c21e81750bbe 0x264e3c98a768457 0x2a1210dc21b0a65)))))) (q (q (q (q (q (w 0xfc421e89bb055e 0x294c4bf87830e7e 0x8ac3cc84390eda 0x1ab40bc81329377) (w 0x27f41a383c900ce 0x10e427d8305060e 0x26ec366822b0f32 0x29de033812a9377)) (q (w 0x2af61828307068d 0x16c0514ac180ce 0x29440be825d03a2 0x1c439f86ad033e) (w 0x13ec4bf8abd00ce 0x26ec06c896b0d9a 0x173a115c22b0f32 0x1e0a4ddc3a5074e))) (q (q (w 0x1b340bd884b14b2 0x99415d8275018a 0x10e452b8a6714aa 0x8ac3ab8a670dda) (w 0x272453f484b8eda 0x29dc55e49c9876a 0x1e0c54484fb01be 0x12b42e987990b2e)) (q (w 0x11dc366816f1392 0x9d43d080bb018a 0x11444c982bb0b52 0x1bb4533884b089e) (w 0x1d5c3b682650872 0xc2452d422b8456 0xdec25744398616 0x264e0bd84ac9097)))) (q (q (q (w 0x163c3d089710f1d 0xc2c18384e70b1a 0x1e742d3822b0f3a 0x29943cc49c98456) (w 0x2726115879d1392 0x272210cc2190a65 0x2726115879d0bba 0x1db2528c5070b4d)) (q (w 0x272420f86cd082a 0x2ad4115c22b0f3a 0x29f220aca611526 0x1e0a4e4c76d0456) (w 0x29563b68a5314f6 0x295e1158a870f0d 0x1d5c376886d1391 0x1db452a85a914ce))) (q (q (w 0x147454c857890db 0x125c2dc8537076a 0x1bb414584491056 0x295c43680bb023a) (w 0xc2452a85a90b16 0x1db411587870616 0x1e1c55c876c90db 0x272620a879d0456)) (q (w 0x27244b5895d1105 0x1e842d48a670eae 0x294c3c1886d0baa 0x130a436c76d016e) (w 0x21b4541488389f2 0x10543ce822b0f0e 0x25762cb878290db 0x25ae436816b0d99))))) (q (q (q (q (w 0x1e724e4c2e102b1 0x1e2a52ac41509f2 0x1b3406c8a550e22 0x1cfa52ac73f10da) (w 0x21b436680d90e22 0x296606c828294af 0x130c0c6886d0d9a 0x295c3c583050616)) (q (w 0x2a043864a5594aa 0x1db452a87570176 0x37c544895c94af 0xf1c356896b0256) (w 0xc1c55e834300ce 0x1e8443686cd060a 0x8ac3c382650872 0x295c3b68a550eae))) (q (q (w 0x11544b589c892bb 0x2a2420186ad01be 0x104c4fe8783078e 0xc1c21c87a112ba) (w 0x21b436680b70612 0x1db452a875704ca 0x1e8205bc22b0f0e 0x299c3c785a90b2a)) (q (w 0x1db452a875709e6 0x2de05b84150f3a 0x1e0a115c59d0f1d 0xc1c06f8105080e) (w 0x8a42a441058612 0x10562ce80b68613 0x6ac41144398f1e 0x2b04098476d81be)))) (q (q (q (w 0x164c54d879c9047 0xf1c4fe486d816e 0x5ec0bb87870d5a 0x13cc11546ad9046) (w 0x21b4356422b816e 0x2dc2c9879d0456 0xa0a082c0b7020a 0x25c2115c19f019e)) (q (w 0x1372356c30b060e 0x4ec156482389e6 0x21b61f684ce855b 0x20ca4aec8010529) (w 0x92c0ec48338492 0x10941aa496b8372 0xb2c41d497186ee 0x3a43fd49c98592))) (q (q (w 0x138411481b093fb 0xdcc1a14a5589ba 0x295e29283bf0b72 0x296e1a481170929) (w 0x1a72513c4f1144d 0x1b6c0098019003a 0x299606980b894c3 0x4fa469c0b311a5)) (q (w 0x13ec3e942ab8556 0x20041494a7789e6 0x31437e480181d2 0xac2f9897094f7) (w 0x9cc2de82750b76 0x29fe07e829a94fb 0xfca155c2ab02ad 0x16a442b4a8181a2))))))) (q (q (q (q (q (q (w 0x2a1e15c85bc9507 0xddc25b82051425 0x18ca509c5bd0b76 0x8142df420b8416) (w 0x8f41d8855a9527 0xae45498272847b 0xa5402884068763 0x216c371455b81da)) (q (w 0x6140c1829490b7 0x2a6606a89309527 0x138254dc10b0cf9 0x2ad60c38183064e) (w 0x2ae60c381831205 0x25ea560c41d1249 0x240c3914ac38a3e 0x10f442c49038e5e))) (q (q (w 0xa0415783f5158b 0x140c4814ac781b2 0x61c0c1870309fe 0x36c3c4490389ce) (w 0x2ad42cf87168f13 0x1c0c39785010e46 0x240c38f897b0a3e 0x166439b490389ce)) (q (w 0x19f2481c90312f7 0x75a06ac0cf01aa 0x2a6e54d819d0066 0x2a6a564c51f1295) (w 0xa6648180b30532 0x67c38f84eb1569 0x167c38b85930e66 0x2112481c59d0e46)))) (q (q (q (w 0x9fc44c8a9b85ae 0xa64394817f1206 0xfd418888828533 0x61c0c08859087a) (w 0x1c4438f8281055e 0x25ec2c987330532 0x209c20242998e06 0x220e0748a92904f)) (q (w 0x1992481c3750685 0x11542e7497b8cba 0x147c2604a938a6e 0x16a422e88f8956b) (w 0x16a422e85c69597 0x1c0c0cf831e959b 0x36455783f30082 0x1b0a567c41d14b2))) (q (q (w 0x164438b8acf1106 0x2182567c2990e16 0x1a8e35186e3078e 0x20e2371c0d50e21) (w 0x2b460e981b91132 0x1c7c381825f033e 0x139c27d84f90e5e 0x2b3c399872902fe)) (q (w 0x5fc12f8ad095a7 0x2b4627f819f0e52 0x5d40b886a30e35 0x2b0a351c2f702ba) (w 0x2b3c399871f09ea 0xa64441870a8e37 0x175456387369107 0x5b4163831105fe))))) (q (q (q (q (w 0x220c3618a4f0986 0x97c568871f15a6 0xa6438581870302 0x2b0e381859b0e2e) (w 0x1b0c563c0d90e21 0x1cbc38d88830e06 0x2b0e2cd87171586 0x20e255fc16d157d)) (q (w 0x57c0914ad18582 0x2ae42cb873695a7 0x1ccc27788830e2e 0x2ae65618723159e) (w 0x67c0db80d50505 0x1b8e03c86e281ab 0x67c37180d503a1 0x1ca40bf8ad11066))) (q (q (w 0x226406c8a8481ab 0x356394817f01aa 0x35606a8ab90d85 0x48c33e815d02a9) (w 0x2cc03380bb0066 0x8dc38880330cfa 0x1b8c0e086c3046a 0x140c0ed81d300ae)) (q (w 0x2b4441980d50e5e 0xa64394817f033e 0x25ea06ac7031586 0x16a442c858b084e) (w 0x1a8c15785970e6e 0xb1c381839904be 0x14a452784df09c2 0x240c281831342)))) (q (q (q (w 0x1c9c38781870302 0x1c7c27588830e2e 0x1c6c3978ac30e46 0xa643858acf0e66) (w 0xb54482400981aa 0x55651489291132 0xc44004892b0d85 0x13ac0c381810986)) (q (w 0x2b0c39180d50e3e 0x1c5a004cacf0e66 0x13ac2708009064e 0x2b0c39180d50e3e) (w 0x61c0c18acf0e66 0x35616d88548013 0x5fe12f850103b1 0x24383818110b5))) (q (q (w 0xc9c43e4009830a 0x4ca0c1c45d0303 0x414366418580fe 0x61e185866e820b) (w 0x19b214cc30b0cd5 0xc2c259466b8616 0x86e1c6821a8967 0x24e21c6ca530209)) (q (w 0x13ac47d466d89d6 0x19f627589b28cdf 0x25aa351c26312ed 0x14444b846c38a02) (w 0x1b8e27489728d9b 0x27b2381c4eb1341 0x1cc44f547078e42 0x5562ea81548e17)))))) (q (q (q (q (q (w 0x26fa387c2491521 0xd5c4ed471783fa 0xe8623183a08e37 0xe8238fc36f1335) (w 0x13ac35b43a18772 0x30c4b747238d6a 0x64c13b47278012 0x174e2e98a728e53)) (q (w 0x101a397c3b50691 0xc9c399c3e501c6 0x6b414e8a068e6f 0x216e00482950526) (w 0x137a43ec50503a5 0x21be111822110de 0x2abc02084c7063d 0x220e19384dc898f))) (q (q (w 0x1e8c1a149058962 0x24e6074811e8f47 0x1a124b5c7c71381 0x1f024b7c10301f2) (w 0x19dc23349718bbe 0x10f424b49738c6a 0xc4c29084be92ef 0x36c4f745218b0a)) (q (w 0x3ac13682949337 0x3e4067812c9343 0x106c0bd8132819f 0x26fe0b184969367) (w 0x1afc4e0c449078e 0x114c1fa49db8e02 0xd641b2830d13d7 0x27be22485be93db)))) (q (q (q (w 0x28a627d84f90f91 0x62407d80f513d9 0x293e06c87890506 0xd9c4f5c31f13d5) (w 0x214a529c0d906ba 0x27b2429ca4f01b2 0x13924f6c18901b2 0xf1c35d4a738aae)) (q (w 0x2ae624b8a91878a 0x1bf437b851f1491 0x2b2435d4ac38dea 0x2b0c0b186b50e46) (w 0x1bfc0b186bc8e47 0x17845398ab90e46 0x15dc2428a6c8e47 0xdf439184858baa))) (q (q (w 0xd5c17f843d0712 0x29b622486a08713 0x1c8c53984491585 0xe141bd84850bc2) (w 0xd5c19b838907ea 0x4f416982ff13d6 0x20403c89ed14ca 0x214c09381cd038a)) (q (w 0x63452988991066 0x293c5638a590312 0x1e2406c82c30582 0x364140841d0826) (w 0xe2628f879a824f 0x36414047238fb6 0x147c433890e90a7 0x29640e2812890cf))))) (q (q (q (q (w 0x3640db86cf01ea 0x147424287bc949f 0xd2426083b50792 0x12163d283270962) (w 0x1394539854f0bc1 0xd5c19b84850f6e 0x6340e684f913d6 0x299452c87b5027a)) (q (w 0x1e435986cf0456 0x36403381250102 0xbfc20e87bf0826 0xb0441982c305a6) (w 0x214c44c816d149e 0x1e2409387bb0e3a 0x3ec07a86ce827b 0x49c0b6813d0252))) (q (q (w 0x2a7a093c78901b2 0x2acc4f6413d839a 0x72409941cd8f12 0x27640e642ef85de) (w 0x36409382ef033e 0x3640e28a9e839b 0x25f2177ca59024e 0x4f40e643378a3e)) (q (w 0x49c52c82ef10a6 0x74352412781b2 0x4f635c80190026 0x736213842d0921) (w 0x87e10f82290ad5 0x1992177c5811479 0x1c444ec4485885a 0x18c20649eb81a6)))) (q (q (q (w 0x164206406380be 0x148c41d49ed80aa 0x2426184c106ea 0x16bc23085c68a47) (w 0x294e3fe85c8949f 0x2423084631075 0x23f600488fc94cb 0x2a2f1c0090bc5)) (q (w 0x242f3400b8012 0x17ce00485f28bcf 0x17ba2f4c0090bd1 0x2431b45ef8012) (w 0x18e600486388c6f 0x17b2319c0090c65 0x2431745ed8012 0x79600481e48c5f))) (q (q (w 0xa823b7c0090edd 0x244af42a18012 0x20ee004883a92bf 0x26e24b4c00912d1) (w 0x244c249b98012 0x25460048950930b 0x28fa503c009140d 0x244e44a3f8012)) (q (w 0x29ce0048a7c9393 0x82a509c0091425 0xedc41d40098012 0x1b7c20987b08417) (w 0x104420e86d094fb 0x6ca53eca7d153f 0x18da559c5ef0c56 0x18ac0d84ab98bde))))))))) (q (q (q (q (q (q (q (q (w 0x18cc31481b09587 0x2b1e1e2856a8363 0x7400980190d9d 0x17cc1aa4acf8f76) (w 0xedc191834295ab 0x6b4165887095af 0x16ac294883a95b3 0x2b6e2de85bf0b5a)) (q (w 0x2b760ec803503a5 0x22224a0c9410db9 0x19cc22648898316 0x10ae2158adf8c62) (w 0x2b862cd83390819 0x9cc13a802b0fe9 0x16a413a876a8feb 0x159a571c5bd0b06))) (q (q (w 0x2b9629f85c70726 0x2b9e23183230805 0x9ca417c5e7105d 0x115c3304ae98322) (w 0x3a41494aeb88b6 0x97c3a64aed84ca 0x13ec578c7db15df 0x2bd622e87ee95e7)) (q (w 0x2bde16382e10fc6 0x282a57cc2bb0df5 0x6ac26484e50622 0x1e6c28f87c70522) (w 0xf2428c851b04ca 0x2bee2ce877a9417 0xe244b54a0b9416 0xb1c1208a0b09fe)))) (q (q (q (w 0x4f42c787df15e6 0xd741b3836304ba 0xe263a6825f0fb6 0xc8427281cb0e99) (w 0xa5c2c481ab1146 0x9fc28d80e90526 0x2bf627f84ca9417 0xb1c2cd8a0b0f59)) (q (w 0xd8c1b3885314c2 0xe243b282eb06ba 0x1c8c09e42eb95f6 0xd74120825d04be) (w 0x4ca1c4c36706c6 0x193a391c1310166 0x1722505c0f70202 0x13bc5784afb91fa))) (q (q (w 0xb1c4fa8af095ff 0xb843f182eb0fa2 0x2bc629c8a1a85d7 0x20ea580c51b1541) (w 0x171414b4b038a4e 0x2c1e06b89b2960b 0xf2c3dd85d71601 0x4f4120851f0ada)) (q (w 0xd741b3836304ba 0x2bfc3a6825f0fb6 0x2c06175858d0fbe 0x247c06c80e914c1) (w 0xd8c1ae819f0506 0x149c2b64b0986ce 0xabc56787f50796 0x3b436d8aa708f6))))) (q (q (q (q (w 0x99448f80e901d6 0x1eb43bd8b090eca 0x173c2cb859908aa 0x1e4c1b3836306ba) (w 0x1d92553c51b0f8e 0x20ec093826b0fea 0x3ac076843f0b6e 0x1e4c287891f0922)) (q (w 0xd9c1ae8363159e 0x2c26159870c8b6f 0x5640ad8a950131 0xd9c1b181f703e6) (w 0x1d94159827282b3 0x193c0108949032e 0x9ac0ac80f501f6 0x115c575883b0c42))) (q (q (w 0x14f429d85b708aa 0x15b440e85250a4e 0x16343ef87930a1e 0x2a9c2eb8acf0796) (w 0xd741b38363027a 0x842cc877a8043 0x1dea010c5970f5a 0x165c2cc87ad13fa)) (q (w 0x2b3c0108a6102ca 0x2a9c17882f50bae 0xd8c12e813d0482 0x97c3ed835d06ce) (w 0x16343ef8aff0e9a 0x24ca010cb0105d6 0xd8c12e813d0482 0x843f1835d06ce)))) (q (q (q (w 0x863a6825f0fb6 0x12ba0acc3270685 0x163c3e842eb82fa 0xc8427242f58042) (w 0x24ce074895c8b6f 0x6ac2cd87ad08ba 0x1bea4fec51b09ca 0x25aa530c12102be)) (q (w 0x1f7c3a684ff0712 0x162445142f585ea 0x14642644389852a 0x163c57987de952b) (w 0x132a553c0210fa2 0xd0c19084e50386 0x146c54a83110792 0x4f401087d10a32))) (q (q (w 0xd741b3836304ba 0x974396813c8387 0x2a9c0e1896b0482 0xd741b38aef0fb6) (w 0x162a09ec74d06c6 0x2ec38641c3815a 0x2a9e07584048e5b 0xd741b382f50279)) (q (w 0x8601087d106c6 0x240209ec0d10259 0x2d4187405f80be 0x20b426542f5807e) (w 0x14640fb81f30f8e 0x240644f829086cf 0x2bbe07489671145 0x634490c92107e9)))))) (q (q (q (q (q (w 0x2bfe1f1840295e7 0x130610182070981 0x29fa580c4890ad9 0x1fc43f542e785ce) (w 0x2bc62748af09617 0x246a47fc32711fd 0x103248dc32f01da 0xb1c50b4b0d81fe)) (q (w 0x2c3e31c8696942f 0x20ea588c18d04e5 0x10742d34b138a7a 0x2c5e2c887ac962b) (w 0x23ba58cc5a90b75 0x2b2c3d64b1b81d2 0x1f442c685910fc6 0x842ba87db0b1e))) (q (q (w 0x1eea58ec5190a36 0x2c762d38b1d0832 0xc9c2788a5b0811 0x2b2c3f14b1f878a) (w 0x1f6c2c787d10ba2 0x2c742ee87bb0bb6 0x117443a45d1962e 0x29542f7862a962f)) (q (w 0x2c8629c8904963b 0x1d32591c43f11f9 0x1b8a592c7c70a0a 0x141c3a64b27864e) (w 0x27d2594c5d10fb6 0xb1417c4b2b858e 0x2cb601081f703da 0x1f443d68b211651)))) (q (q (q (w 0x16342c785910fc6 0x1bea590c5d109ce 0x2c845924b2982c2 0x161444145d18ba2) (w 0x112437d4b218fd6 0x2cbe14e883a964b 0xfba598c3c51191 0x1d40984b3388a6)) (q (w 0x2cde02e8338966b 0x14642ea87590e99 0x2c9424b47598042 0x2ce61da87bb1652) (w 0x165c22a81810f59 0x1f4428d82e10b9e 0x17542cc877b0eb2 0x1d66207840c8303))) (q (q (w 0x37c07487ad08ea 0x15d4280874c9677 0x8428c87db0a36 0xd240378950967b) (w 0x1fc414984db13c2 0x1e4c28788711056 0x2fc5034b3f84ca 0x2ce42bc4b41818e)) (q (w 0x1f6c01085190a36 0x2d0e16c82fe9673 0x29825a2ca830df5 0xed41a483211676) (w 0x15e41ed86b900e2 0x146c010857509ce 0x25443194a618a32 0x2d1e2cf87ac9677))))) (q (q (q (q (w 0x29843bd8349064e 0x2ce41ed86b900e2 0x139c1da8b3d0fa2 0x146428d85750af2) (w 0x298636d87db0042 0x20d413a82030c65 0x143c037811512a2 0x1eb259cc2650f26)) (q (w 0x27f4190887f0b36 0x12424fec1810fc6 0x27843308b3d887e 0x70a5a4c7930a1e) (w 0x25442f4811f04da 0x76a0e1c34b062e 0x70c033833d129e 0x1e4c19583251692))) (q (q (w 0x13ac4fd85a90042 0x253e2e887df0962 0xd240d5806703b1 0xd9c275894f0cda) (w 0x146c0108577076a 0x1f440c087e30a32 0xd9e2e887df13fa 0x2ba24a7c0e10239)) (q (w 0x23f45124ae98572 0x2cfc1648ae91076 0x12c42c589fb039a 0x2b6413287930a1e) (w 0x17443ef84f30b52 0x4545848b38944b 0x2fc15c885a95d3 0x7540c6883504e6)))) (q (q (q (w 0x1bc57482950356 0x2a54188834b00ce 0x2b642798a250f8e 0x143c1b3876504ca) (w 0x842bb83b50f26 0x6043f185190a36 0x17443ef89fd0fa2 0x117451a41d58e9a)) (q (w 0x1f4442dcb4706cf 0x1dec2e887df0b3a 0x1eec0c087e303aa 0x9d20eac7db0bbe) (w 0x2d143f148a5914a 0x174442d87de93fb 0x130c0ca84be90b7 0x18840e1806f067a))) (q (q (w 0x1e4c19583251692 0x65625889fb0b52 0x28c053808b0c9d 0x2d240ce81710bd2) (w 0x1c42a181d10d72 0x6ac0d7806700de 0x654336834909ba 0x12c44fd80210f26)) (q (w 0x1f7c3b2885b0ef6 0x2c9442c40a78ba2 0x130441d4195855e 0x12242c585bd04d6) (w 0x1fbc2a286610cc6 0xb1c4b1882b10a2 0x1ae40b8819505ee 0x60c05383b7078e))))))) (q (q (q (q (q (q (w 0x27ec4fe885b0ef6 0x140c3e887c70962 0x843c9850f0a02 0x1f8c27385710b52) (w 0x29e2ef87bb0302 0x9ca0c0c0bf15a9 0x29c3a6419584ce 0x171a053c7db03aa)) (q (w 0x29820e1c45f0a86 0x26e2053c6db014e 0x103c25341d5805a 0x118456a448988ea) (w 0xf8c2308402897f 0x17b4344485b864e 0x26e6134895e8d13 0x125a1e6c6690799))) (q (q (w 0x19a61de834b06e6 0xef418989af092d 0x16ac21285b8935f 0x38c07385f293fb) (w 0x16b415985ba81c7 0x28d60ff883a944b 0x1f4450c85990fc5 0x1f1a530c0a70b3a)) (q (w 0x139c27f86350a42 0x1f440d984e50c4e 0x143c28d88f905de 0x6ac3a680a70f26) (w 0x247c3e842ef8b02 0xf8c17787e30b2a 0x101411280510642 0x1dec074895d0812)))) (q (q (q (w 0x1dea177c6db14c2 0x1b6c1778a611002 0x29862cd87d085df 0xbbc3d685a911f2) (w 0x1eb42cb87e3014e 0x165c3f142ef85de 0x15ac1008566952b 0x2206157888095d3)) (q (w 0xd22584c3290bd1 0xc4c1a14b398652 0x12c0248388967f 0x634433438981d2) (w 0x1c4414182af0f8e 0x2d16053874d0502 0xbda5a4c62f0c4d 0x143c16389c91102))) (q (q (w 0x16a405380210f26 0x150402881b29103 0x2bbc4fa882b052e 0x143c1aa862d1102) (w 0x118c36d80a70f26 0x193a440c2ef08c2 0x2d143c480d31082 0x52437d47898e9a)) (q (w 0x220429285bb0b72 0x3a40ae80a70b52 0x175c4e84b458db6 0x1e243bd8b450fc6) (w 0x1eec17784550a36 0xabc29285ba93a3 0x16a40ba82811102 0x220636d80e9014e))))) (q (q (q (q (w 0x1ff4157890f1059 0x173c16382810506 0x2ec44087e30bae 0x1e243bd80e9023a) (w 0x7cc28d876513a2 0xbbc22a874d03ee 0x29c36d87ad0f76 0xb6416282f68f13)) (q (w 0x16e41b785669103 0x235c4e449d18a4a 0x118c23085c513a2 0xbbc3c9850f0b52) (w 0x2d1636d8aed014e 0x1f8c5a5c5d70b9d 0x1dec57682c7168a 0x7b40ba8880968b))) (q (q (w 0x9bc3dd802103ee 0x1eb43c48b450f12 0xbbc22a86db0a36 0xe5c1a141ed8f76) (w 0x22064fa8a608f13 0x1e2618883930f11 0x149c21284d11076 0x16ec2de87c7105a)) (q (w 0x5d417b82af121e 0xb2c16485c513a2 0x143c0fb81f3058e 0xbbc01087930a32) (w 0x22043a685a9014e 0x1eec053859f0ef6 0x7ce0f68a9503da 0xfc20fbcb490365)))) (q (q (q (w 0x22bc13a42ef8176 0x1dec1328af90b7a 0x1eec2d4840f0b3e 0x2a540f9876503da) (w 0x2c9443d41ed83da 0x29c36d81ed1652 0x17443ef80a709f6 0x6ac49e87d0814f)) (q (w 0x55a0f6c29b0b3a 0x177c3ed413f827e 0x5ec01082ff03da 0x2a643e341f3814e) (w 0xabc50587db121e 0xbfc17b81f30bbe 0x5ec2d4802105b2 0x28f20f9cb47014e))) (q (q (w 0x149429389c914ca 0x16f42dd86fb0886 0xbdc2ef82af0fb6 0xb1c16482cb05fe) (w 0x16a401087930a1e 0x29a36dc0a702f6 0x106c09646fb81b2 0x1bec053882d82f6)) (q (w 0x148c0f5890e9103 0x20ea0f5c7930a1e 0xabc2dd89fb0a56 0x7ac3ed85df0602) (w 0x9ac11489310f8e 0xa4c14b864f0b0e 0x220406f80f501f6 0x17241ce84610df6)))))) (q (q (q (q (q (w 0x1e4c28786db0fde 0x29c0bd85a90042 0x193a0f5c1f30ef6 0x29c098891113da) (w 0x105c067847501fe 0x29c0bd81eb0f5a 0xd2419387d083d7 0x148e01b83f683e7)) (q (w 0x7b236dc41b014d 0x2cb42ef87db01fa 0x2d1c05381eb05b2 0x3d403f864e83db) (w 0x1d3454e8a2d0266 0x5ec38680bb0db6 0x1dec0f58765014e 0x7ac3b28af903da))) (q (q (w 0x6ac14b41eb8f76 0x1b6e2eb882883db 0x1b6a440c3db0af1 0x1f8c3dd80a70042) (w 0x24743ed41eb83d6 0x8428c851b09f6 0x139c3dd85d10fbe 0x49c3a641eb83d6)) (q (w 0x1b6e0f58487014e 0x1f423ddc57f09bd 0x29fc2ce81ab11fe 0x7ac22e82d9014e) (w 0x842f082fe923b 0x7ac24380a702da 0x7ac57b855f0ba2 0x18cc2fe80ca9417)))) (q (q (q (w 0x16ec509820507ca 0x9cc01585a91506 0xb2c17b82af0e1a 0x8428782c70592) (w 0x9940f580a70222 0x24743bd8a0b0fde 0x7ac3f1845d02da 0x247605386db0eca)) (q (w 0x2472173c1ab05cd 0x15c40514a0b8b32 0x28f6116856a9427 0x17a2530c6db0ec9) (w 0x11240654a7f81da 0x2a560f580a70222 0x2a5424886430b79 0x3b42f185f30bf6))) (q (q (w 0x1e4c28789a112ba 0x17ec065464383d6 0xf2c0f945fb8bc6 0x19c04086b90b2a) (w 0x8432181ab03a2 0x6343a680a7123a 0x7ac13a82730056 0x2984505877b04ca)) (q (w 0x29c010882883e7 0x1f6c57c81f28c87 0x298448e86430baa 0x190e0d7891a83e7) (w 0x11143108adb032d 0x1e4c287883b0c66 0x1894366450f83d6 0x243c2dd85bd032e))))) (q (q (q (q (w 0x8b426f46258f26 0x16b42878793844a 0x115c22d86250afe 0x1f442e785d50fb6) (w 0xac28d84550b2a 0xbdc157827504e6 0xb8401081f302da 0x9940f580a7123a)) (q (w 0x20a65308a0b0ef6 0x8140fe8b010761 0xa440d6850e9237 0x246c31288290b5a) (w 0x1f4413a82730056 0x17542ca82af0fb6 0xb840b685cf05ee 0x7cc22a845b08ae))) (q (q (w 0x282c3bd8a6104ca 0x29c010851b123a 0x143e5a381f383d6 0x29c0ae84130259) (w 0x2aac35c46258176 0x7ac3128495078e 0x742312c0bb014e 0xa5432781ab00fe)) (q (w 0x8406f810301f2 0x9cc0c68625014e 0x143c3bd82650e1a 0x1d943a681f30f5a) (w 0x6340e8450f8db6 0xd7418f892a8c4b 0x6740f987ad014e 0xabc37d8a8504fa)))) (q (q (q (w 0x15b2327c74d0a1e 0x2be428746b9840e 0xce2287c64f0eca 0x1e4404464f86c6) (w 0x104c206859b0c9e 0x7cc3d680a70e9a 0x1eb407f850f08aa 0x25720f9c0a703e6)) (q (w 0x2ec0d5812901be 0x20441a845d03b2 0xf7c3f1818d02ee 0x1f6c2bb85950996) (w 0x1d9427c84fb0f8e 0xd7428d87ad024e 0x29c010851906c6 0x16743bd81eb090e))) (q (q (w 0x1f7c27987d10e9a 0x166c0f984e70ba2 0x1f7c0f984f30fa2 0xe4c2b540218ba2) (w 0xcbc20340a7873a 0x162a0bbc0e30be6 0xe6441241eb8852 0xd7623d85d283e7)) (q (w 0x16ea1b1c645059d 0x159c3ec44298b5a 0x146612082fc8a1f 0x146e28b85150b15) (w 0x1922e8c5af06a9 0xa742e540658116 0x6404c45d38b62 0x56c1e783db07aa)))))))) (q (q (q (q (q (q (q (w 0x61a04cc0210956 0xacc0ca41878cbe 0x193e1ba85be832b 0xd2236dc5d705bd) (w 0xdd42b646fb808e 0x2c23a6c95506aa 0x3ac203476581d6 0x1eb607589608ef7)) (q (w 0x7e216ac02105a9 0x8416941f98042 0x14d6010853485a7 0x22623e3c02110bd) (w 0x8448447d18042 0xb4601082d08fb7 0x23c23efc021127d 0x8400947e38042))) (q (q (w 0x20a601088f28027 0x7200cc0210031 0x84489401d8042 0x93e010824e90bf) (w 0x95a0aac02102a9 0x8441942578042 0x22660108abe9067 0x162a010c0211111)) (q (w 0x2a441742898512 0x16b44c4482f820a 0x5b40ba86d29113 0x23ce2ef82d091e3) (w 0x1bba484c24105ed 0x42c14d49138026 0x24762cc86989237 0x25ca15fc5ed057d)))) (q (q (q (w 0x6434d492b9392 0x1a8249fc013003a 0x17543de496182e2 0x9942ad49898bae) (w 0x298654587669417 0x1bca542c2c305a9 0x644894a9582ea 0x14c42654913803a)) (q (w 0xd22298c5030336 0xec43fa406980d2 0x2afe12181669533 0x6c00880171239) (w 0x186455f863295b7 0x4c00e8680957f 0xaae155815a95ef 0x295204bc0fb012e))) (q (q (w 0x160c1394af9933a 0x2c9627f84ce9603 0x101a594cb010b79 0x130a596c0ed0652) (w 0x14dc2e74b458962 0x125c1e5869e968f 0x2c960cf8b249693 0x7e241fc101107d)) (q (w 0x2952171c2e505c6 0x7a5a6c6270962 0x2d3e009801d0032 0x6ca57bc01915ed) (w 0x26843d68b51844a 0x2d560ba877296a7 0x2aea5abc1bb1235 0xdbc1a14abb80f2))))) (q (q (q (q (w 0x2d662a085c886df 0x21525adc20504e5 0x15a25aec2d90bbe 0x19141664b5f8a82) (w 0x18a43304b618c5e 0x2426163890896c7 0x2aa25b2c2650a35 0x41c3cf4b6781fa)) (q (w 0x22441a34b698216 0x2db610382be96d7 0x1c435e4b6f845a 0x3d407d879e96e3) (w 0x2dd621e85be96e7 0xd0a5bbc0570f3d 0x3d434c4b7986e2 0x1e407d880696f7))) (q (q (w 0x141c2ec85a696fb 0x2e0603c868496ff 0x2d7a5c1c0fb1011 0x272457d4b5f9322) (w 0x2e160d684de95f7 0x1bba581c5251605 0x8441804b8781ea 0x2992108c1750fbe)) (q (w 0x87c5594b898a56 0x2dfe20f8b7e9717 0x47a5c6c0f50d0d 0x14dc2724b8f80d6) (w 0x2e4e31181969723 0x1a125bdc0fb16f5 0x7025cac0fb01ea 0x8c60ed81d70462)))) (q (q (q (w 0x254a5cbc2410ad5 0x8944c24953855e 0x2bb45cdc2951733 0x1a26344852c973b) (w 0x4725cfc3d5095d 0xae45cc4ba182ba 0x6240c581d29733 0x2e9615c89849747)) (q (w 0x2b525d3c5050b4d 0x2ae25d4c32f065a 0xc845c84ab9835e 0x2eae1e383489723) (w 0x1f9220fc41f0959 0x7625d6c7cb09ee 0x2e42426c84d1066 0x3f40984b918356))) (q (q (w 0x2c4e29d8b12975f 0x14825bdc0fd16f5 0x5cc1ae452189ee 0x2ec6277893486bb) (w 0x3523b2c26d0ec9 0x62410840d58baa 0x25e00a80968423 0x2ea2581c5111605)) (q (w 0x144c5894ba9860e 0x21be0d6886e9627 0x271a5a9c00516a5 0xc143a64bb38592) (w 0x1d362768904860b 0x25a3b2c3e50ec9 0x256c182409786c2 0x24161038568860b)))))) (q (q (q (q (q (w 0x17322a5cb0f0a95 0x117443589011722 0x1f3427587d690d7 0x2ed627987c29203) (w 0x1d825dbc4f30f6d 0x42c3424bb989e6 0x2eee27987768217 0x2ef639084eb0e49)) (q (w 0x1ce25dac4f91769 0x13e436a4bbf8b2a 0x2f0e27c87209783 0x2f1639884f50e41) (w 0x2f1e3b384ef0ec1 0x1d9a5e4c4fb0ef9 0x3ec5c34bcb89f6 0x2f361348276970f))) (q (q (w 0x129a5e7c0e70809 0x2440ad4bd187a2 0x7f42b64bd388f2 0x8cc0fc4bd5840a) (w 0x2f5e0d088b48467 0x11841f185af0865 0xac415b86368b5f 0xf8c290866097b3)) (q (w 0xc7a290c4050ede 0x183409b4bdb86f6 0x99c13a460d8862 0x14dc2db8aee97bb) (w 0x3a40f680e914a6 0x10140a0860c83db 0x6cc1f287650c4e 0x1ac037829d1566)))) (q (q (q (w 0x24e408e870d044a 0x2dc1328aed052a 0x2aca2dbc0e9050e 0x2e44413460d87ca) (w 0x2e4643f895d14a7 0x257420282cb0c19 0x3a414380b71002 0x11740748b908c1b)) (q (w 0x11743f8886a9723 0x2f7e028840890d7 0x159a5f0c0ed052a 0x741864be389f6) (w 0xc7418d83690032 0x2af408a8a8897cb 0x1dbc1cc89c2957b 0xd2a4e1c409104e))) (q (q (w 0x194418c4be78232 0x2fae1b6834697d3 0x209c202822d0fe1 0x2f7c30649c39386) (w 0x1c02306c0e912ba 0xf240344bdf818a 0x2fb61f1840480d3 0x4142fd4bef88c2)) (q (w 0x17ec01582728bf7 0x2a9e1f28aa697e3 0x1fcc24a89651351 0x20bc1f284049353) (w 0x35c3674bf38bf6 0x18e44e64bf581a2 0x2fde0648728939b 0x23ba5fcc0d10d0d))))) (q (q (q (q (w 0x31452f4bfb968e 0xef459f4a5f81d2 0x24862c28920967f 0xfd25fec19904fd) (w 0x2a8c3534bff81ba 0x2eae0388baa9803 0x1fea241c2e10905 0x2a4c4774c0382be)) (q (w 0x30165ef82749527 0x2d1e47782c7168d 0x372603c0e915de 0x11e425640b38166) (w 0x11542044c09879e 0x301e0748c071817 0x20ea606c2c90c6d 0x9440184c0f8452))) (q (q (w 0x58436b4c1183ce 0x111c24b4c138dee 0x1b9260ac3bd088f 0x85c0184c1782c2) (w 0x9440fc40318142 0x1b040b1869e84a3 0x306e55385fa9833 0x1c2260ec0fd128d)) (q (w 0x3641fa4915922a 0x111e1e18446983f 0x308629d832d1015 0x101a608c08f1821) (w 0x8b42a34c2387ca 0x16043f88c258b8e 0x309e2f486188fe3 0xc9c2c28af90811)))) (q (q (q (w 0x57417f4c298fd6 0x1a9412e81d09857 0x124c2208954985b 0xef41aa4441892a) (w 0x2fe606b8bf8985f 0x14825f8cbf10e19 0x3ac53f45218646 0x144c3a687ce94ff)) (q (w 0x1444289850e9863 0x18d41148a0c8a1f 0x2836618874d1276 0xd241a180270631) (w 0x30c43298aea9863 0x30ce24b834306e6 0x2bac2f48a7f1845 0x190c1a183170626))) (q (q (w 0x1244584c23864e 0xf943bd48b1965a 0x9c03985f70bce 0xc9c32183430692) (w 0xc9c6034073820a 0x31c05f85f28bef 0x125419f84088ef7 0x30d62f48c1515d6)) (q (w 0xa1c05b8c231865 0x9945f84c33864e 0x16141fd84dc97e3 0x30dc18484e0986f) (w 0x42e083810a9873 0x30ee01280270989 0x1f9a61ec2d305ed 0x13e437a4c3f89f6))))))) (q (q (q (q (q (q (w 0x310e27d86fc9883 0x1b5a622c4f30fad 0x5cc2554c4789e6 0x312e07186569893) (w 0x301a626c6090dc1 0x259c4914c4f8e82 0x314606d869c92cf 0x2ec25c0c0d11701)) (q (w 0x1bc4e941fd83fa 0x39c197840893a7 0xc9c39b8b1c9763 0x1ab63568798963b) (w 0x314e073832f11dd 0x3156477828f09c5 0x138c06f81ab128d 0x1714477494791de))) (q (q (w 0x315e0748aef123e 0x179c18a806f068d 0xe7423389730cee 0x23bc20483e30a26) (w 0x3a432188a3016e 0x316639b8327050e 0x102262dc25d1155 0x22842f745218a42)) (q (w 0x2a42fd48a18e4e 0x4b403d8b8c98bb 0x5ac5118bf90266 0x16c416485ca971b) (w 0xbf4157898098bf 0x1f641e2850e98c3 0x1de42cf87aa8a1f 0x24c606d893098c7)))) (q (q (q (w 0x208e28a85131045 0x17ea632c0c70bd1 0x4142f486610886 0x11bc22784a698cf) (w 0x2f4623c8bd098d3 0x14b21bcc379010d 0xe4c40f437586ea 0x6b447d481f9412)) (q (w 0x1f7c160824e98d7 0x26e2494c9290fb6 0x9d4023806f04ca 0x7624dcc11d0246) (w 0x1aa256ecadd0106 0x11c45524c6d97a6 0x117c29f85cc954b 0x56627881588b9b))) (q (q (w 0x31be293851f0fe9 0x31c609080230239 0xcbe0d7832f1165 0x31ce5f2845107dd) (w 0x22d25f9cc1b17e5 0x279c20241a5834a 0x2c0c31984270532 0x23e462f853f045a)) (q (w 0x149c2d488250fde 0x22241fe829293cf 0x27d414c863704d6 0x2724330865f16b2) (w 0x16a44f38463084a 0xd524f3c52706ee 0x12c2704b59887e 0x12633e81210092))))) (q (q (q (q (w 0x255a60dc449003d 0x16ac58143c38786 0x255e224898d0b7a 0x20ea5fdc47b17f5) (w 0x5d45ae4c7593f6 0x31de3e8828096bb 0x1c825d1c25f1745 0x14143404c798a0a)) (q (w 0x31f627f868098f7 0x31fe1f184250805 0x30c21b7c37306dd 0x11922b2c51f0aca) (w 0x2dd41fb48119022 0x32060c48a5896eb 0x247a641c1890995 0x16ac5064c85851e))) (q (q (w 0x2dd2643c4d30b52 0x28025bac311097a 0x2abc18f4a019412 0x322e64087089913) (w 0xa52646c3971075 0x17a40cb81af0cfa 0x1cac38986330c42 0x6bc19584e2991f)) (q (w 0x324e27983489923 0xce41b083ad027d 0x7d400b801b0816 0x11d4470871c827f) (w 0x20420686a508aa 0x1c14098801f027e 0x1b14269841302da 0x201400b801b0022)))) (q (q (q (w 0x5c008801b0d26 0x230400f413f8d8a 0x6c54e83618176 0x102e36280170022) (w 0xec44c680c1191d 0xaec224870d10c6 0x6b4372826517ee 0x102c20d871d1276)) (q (w 0x7a205c6c504ca 0x6c1b048c18576 0x2a621b0c0170022 0x1c3406082650892) (w 0x1c7254cc7130576 0x6c00f8a99105a 0x9941b080170022 0x13cc321840b0d8a))) (q (q (w 0x4b413283608817 0x102c39a86c5083a 0x1cc21b0c6c502da 0x29a45d1871d1596) (w 0x2e94539440b8d8a 0x10242c083e50b8a 0x6b4193892311de 0x1c4c14982950c86)) (q (w 0xd8406f82650e56 0x1a92416c4e7027e 0x974033873111ea 0x74c4268ba3064e) (w 0x4400d84f30e0a 0x7d40c58189002e 0x1ce4205868083eb 0x20b40fa87350b1a)))))) (q (q (q (q (q (w 0x4fc00b80110036 0x7d61d18338827f 0x14e44fa8a1711dd 0xb645bd829a8817) (w 0x4400d813f0d32 0x4fe362818b002e 0x4fc3848a590d89 0x14ec40e413f8312)) (q (w 0x744120825f0e62 0xbfa416c18b0312 0x20b43404a1784c6 0x16343cf8c9300ce) (w 0xedc00b80110036 0x70a416c13f064a 0xc9427984dd0afe 0x4fc41687390a86))) (q (q (w 0x2e8c47c87309533 0x1c14390857f0a0a 0x21f25bdc80b09ba 0x1c84382868704be) (w 0x4400d84ed09e2 0x2dec0c58189002e 0x150c22f8a990e6a 0x4fc192882d0e72)) (q (w 0x202c63c8704905b 0x2014206487d89ce 0x6c22a84630d26 0x29a254cc0170022) (w 0x1c742a1832510fa 0x21f6362813f105a 0x6c43e858d0d09 0x2fea43ec0170022)))) (q (q (q (w 0xd8406f8b7b85c2 0x165c38c8a590dde 0x1c740c48adb0bae 0x13cc19286c5105a) (w 0x6c008887d0f3e 0x20921b0c017027e 0x2a64412487d88c6 0x150c43e8693082e)) (q (w 0x1c7419c83610e72 0x5c008801b105a 0x4fc1c784d30d8a 0x14cc0c488e6827f) (w 0x2b2c39c43618996 0x6c2ce85990d36 0x167c38c80170022 0x20b619184088a67))) (q (q (w 0x4400d85330d31 0x7a41b04533802e 0x112437241e98312 0x21f61e2849106c3) (w 0x239e317863d048d 0x1c9254ccc7b03d1 0x1c4c6118ba58b2a 0x13dc43e85330e56)) (q (w 0x165c3494bf7878a 0x21ca5fbcbf717f7 0x6c341851f06c2 0x1ce21b0c0170022) (w 0x6c341836117ee 0x2fea1b0c0170022 0x2fde00b801b0022 0x1a6c09f8c171865))))) (q (q (q (q (w 0x5c008801b0b2a 0x7a427383c50e56 0x2fdc299855f06c2 0x2c0c5f1436190fa) (w 0x1e7c41582c90596 0x6c34d85390b22 0x1ce438980170022 0x117422f86930b36)) (q (w 0x6c1b0873908b2 0x14cc1e280170022 0x10fc4f8436190fa 0x1ce4593869a8a67) (w 0x16442c6858f0e32 0x1a0c00b80110036 0x21f600b80110036 0x21f24f8c1751215))) (q (q (w 0x5c008855f1532 0xdf4254487d8036 0x24d627489349533 0x7a627381e91789) (w 0xfba5e2c44f0951 0x10f42218b030f12 0x16f42dd82cb0592 0x1ce42d489f51432)) (q (w 0x1c4c2cf85970d32 0x1a6c20782af003e 0x7a41b0871d0b36 0x4443e879f0abe) (w 0x102a3c4c0170036 0x16745fbc69b064e 0x205c39c89e70d32 0x10f439587130316)))) (q (q (q (w 0xfb41b0871d0b7a 0x243c39084d10506 0xabc2dd851d0312 0x157c0f487890e32) (w 0x5c008887d0f3e 0x30b438243ed8036 0x24e43fb806702be 0x16a439c85990d32)) (q (w 0x1a7414180bb07da 0x7c0c581891902 0x1c6400b801b0022 0xfb613789150f12) (w 0x2f3a390c8c50dc9 0x11342f783e308c2 0x19c406380c5017e 0x1e7c2af81e88ce3))) (q (q (w 0x5c00d801110fa 0x442ce869883d3 0x2fdc3c4c0170036 0x16f42dd89e70d32) (w 0x1cac389818b121e 0x440f487390b52 0x1b920c5c0170036 0xfb4377818b0576)) (q (w 0x62e008801b002e 0x13bc1938c0715b5 0x5c43e879f027e 0x62c2eb80110036) (w 0xb7a0f4c3610e3a 0x2e9216fc5d702ea 0x1a4a0c5c18b03d2 0x4400b81e98b36)))))))))) (q (q (q (q (q (w 0x62c09f87250036 0x441f686ef0e42 0x1a621b0c0170036 0x1a4c1b083ed8b3e) (w 0x5c00d80110316 0x105c07f884e8317 0x1b962cd869a86c3 0xfe4402471393ea)) (q (w 0xc3421e83ee8e3b 0x2b3c1e284910316 0xd941af830f06c2 0x1154209818b06b2) (w 0x1cae209840c8e43 0x62c187871d0e42 0x1b342f582468e3b 0x80431786390c7a))) (q (q (w 0x19fc1e28ac70ace 0x1a6c27785390606 0xb24390c45f0f3e 0x1a742cf86990596) (w 0x213e2c8859b0e3a 0x18f41a48071048d 0x804495862f072e 0xb242b3881d06ee)) (q (w 0x109427785390596 0xefc1dc8810903b 0x2b3a40ec425103a 0xd941af884f081e) (w 0x25aa427c18b06b2 0x147c05982af1072 0x1a041f988590b72 0xc0c33f8721103a)))) (q (q (q (w 0xd941af83f9061a 0x1a7416582c906b2 0x1a6c2c8879f0e3a 0x170c2cf86990b36) (w 0x62c187884f081a 0x166c34d8a1908aa 0x17ac22f86cc8167 0x18e431e824704b2)) (q (w 0x2b1c2b382010c5e 0xfca2e1c539078a 0x13c419b45eb881e 0x14143e34337878a) (w 0x1c8620783ee8e3b 0x1a12059c0b30e25 0x2ce05987138b2e 0x235c15c81911601))) (q (q (w 0x11244f483f4903b 0x163c34d484f887a 0x1a0c2c68685164e 0x273c186855f0e3a) (w 0xd941ac835f0166 0x1074599471d8316 0x1c7638e868090fb 0x2cc18684211665)) (q (w 0x1c740c5836506b2 0xaec06288be922b 0x2ffc21e801f15b7 0x1a740c5830d04de) (w 0xb1c14d86989603 0x27d462b80df0356 0x23e461b892309c6 0x16a427d83270a72))))) (w 0x2cc4e7871d0f3e 0x62c1b2835906be 0x1667 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,32040223829836485148057604),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(16,1040433780048076967),(24,62871669742819887916654734),(28,66800826099900788803485832),(36,299612925378856203508879925255),(47,972869339471618183),(49,999917878961823879),(50,7305658333200229924999),(52,508963937195270151),(57,31435871731116694447521808),(75,999912927468396679),(76,42540184482971909164453014456585420950),(83,508963938873499696),(89,968354193227153521),(91,1491011),(103,7969961813278951940243),(106,1148550408412930208),(113,15089828501747556081668),(130,548888),(133,1144014920800567422),(147,123157450399897),(158,972865490711134355),(159,10939588632),(170,1148550408278655136),(172,508963388580823108),(187,1012666085185398941849200246788),(191,1085494515132055688),(192,17614096554156082120614521895129235460),(193,4685936918815998140441),(194,7969754636150751002757),(195,262474119626695511910847709250),(197,1335409),(202,3959857188),(203,1315106069726666756),(209,1085495068914524333),(210,127558718234757),(211,1026924081684324520),(212,1026919682631049348),(216,32038674285319895036256262),(217,1324114368627269638),(224,1035927981531652230),(225,572024229798355023),(230,53332421533776),(234,20856405592772658254225414),(242,1806001728584532012),(244,1040411787265081430),(245,441403896880578610),(246,70126220505415531538866201),(249,69825297244231),(250,126457864577158),(251,32040297616812779986280454),(252,102266259734690),(254,38387859393796452441759781),(261,2150175605558518084890695901233196),(264,140752589291685),(268,131957301805245),(269,16108069005),(271,508963937866604583),(275,30239925592079),(277,1031423831812808851),(280,70126183859670450447646854),(281,860289795288826018),(286,131957436235919),(295,132503634845858),(296,8892168410377017901201),(299,855787295776981137),(300,53332622385169),(324,4501446951832817950759),(332,218259904036963),(336,3984911079677370925084),(341,8191336241416805433486),(342,104466222637203),(351,32038784983802034472189980),(360,9445818433866948690080),(361,12819202210),(362,140200551743650),(367,140202833838288),(369,105015642783906),(371,140200014716967),(373,9445746396616225063057),(375,14765719573),(378,7342691439533838475398),(385,80273342496835),(386,1010193228048634083570570797104),(388,13503584177088541343783),(390,887298196832829572),(391,896305396087570564),(396,1459221259950268420),(399,125358017388676),(407,463918594066161671),(408,12027736550504854511622),(411,572019281996062817),(412,126457663250566),(426,15053020595190753755202),(428,923326993851793540),(430,1148550411231920273),(431,932334193106534532),(432,123709488152729),(433,1765480327390117934),(434,986377388634980484),(435,6752080354657738432599),(436,119860593524899),(439,57180846399558),(442,13429734148748914237484),(444,9887945740058032709636),(447,9445818464106941358256),(452,391843405828792327),(454,5839020087),(461,38387453479846891496267846),(463,1153054008510218409),(464,69826572378191),(472,50581092057133),(481,4169459613798752854093),(486,2271892347914856037619194541916176),(500,1751949738842415122),(502,968354193227153462),(517,453136229485945146385466318918),(522,1892419),(527,77380439947316950446899353),(532,7248248891),(533,262472305979617089645590052891),(540,835651),(544,1010193228122421062063626649629),(547,508960089374457885),(564,262472003711304727738079264828),(577,140754603090127),(578,1801492083522560018),(580,1013430876867526816),(601,213861857525859),(603,4021845122763840700453),(607,21103644603738431038246131261432184836),(608,468429893160902701),(611,1049457473654923412),(647,131948576833633),(652,1153025970829262897),(653,7181320242),(656,279806489139381418887819214852),(657,990910675210543237),(662,13429734148748914294828),(664,132506520494249),(665,7248552027),(666,77380144857964065150337196),(675,13503521126143398363182),(676,13503584177088541343790),(677,311994441502579288907440308268),(680,30240126771220),(684,1144046262788341934),(685,391858251249369095),(686,1144045712428351662),(690,97927160843895160598741041),(727,572007736318550042),(729,486445941139210300),(731,3763527634444456501268),(737,21103786607845476321382606394301464601),(742,572019281593229374),(744,123315119627687931564097602),(745,69825297096763),(753,1751936540138848260),(754,103366375375008),(755,1769950938648330244),(756,1787965337157812228),(757,123709488136340),(758,1751958533056086060),(759,1823994134176776196),(760,3318039),(761,1842008532686258180),(762,15905800284),(763,77380660763244850986803225),(764,3350797),(765,1033125766064871882756),(766,3252501),(768,3186967),(770,3252503),(772,1143998427991883828),(773,3350807),(774,38387158331941710465277956),(776,3318043),(777,3350811),(781,3318049),(783,3219749),(784,3252517),(786,792726454290939941),(788,3252519),(790,3350823),(791,1769972931565568044),(792,14352044320389790793794),(793,1783483730447679532),(794,14499618272979467206722),(795,1819512527466643500),(796,1842030525603495980),(799,3285297),(800,3350833),(801,468430991934283783),(806,3350847),(807,50582702825532),(809,3252549),(810,3318085),(813,3252551),(814,14794766178158820032578),(815,14942340130748496445506),(816,14610298737421724516418),(817,1787978535861379090),(818,1801489334743490578),(819,1837518131762454546),(820,468427692728123400),(821,224307217989731),(822,544992186539229222),(823,544996034964398118),(824,67294743390343628106073905321132367893),(826,3318111),(830,544992186538844167),(831,80273342496875),(832,92368775725188),(833,1026900988382969956),(834,1143994578694602878),(835,1080944183911415920),(836,277331515939669825596911108140),(841,963850593599782998),(844,819735405523927094),(845,1035908187637710950),(846,684627416702812184),(849,140203907317905),(850,657604719426961424),(854,1080933736537448515),(855,1117012568181407864),(860,4169432579004164341805),(865,1085494515534733448),(870,15053034108739421585474),(871,1008886589873487968),(877,1148541614803255456),(881,572019281996062790),(882,968354193227153510),(887,810728206269186100),(893,468418346409451527),(897,544994935452770340),(899,1153046861079937040),(901,1153053458149802000),(902,32989040254996),(903,9445777897071450554528),(904,125906229469332),(905,968354193227153534),(906,92369245610118),(907,57181383041069),(909,15034196175),(910,1121476580557750385),(911,57181383303245),(912,123709823836356),(913,972865490711109768),(915,14942159953224739758086),(916,454892702778163205),(917,999917328065044630),(918,81917643251765),(919,114905944997896),(921,47833453633555),(923,56630687506451),(928,1035926876180766772),(934,60480052568151),(940,1013431976379072662),(946,391843405895991315),(950,140200013783063),(951,14647138180723541983236),(957,15089733919008555704326),(962,8855473082259450224692),(964,15503482934),(966,9372026978707803414633),(968,1144039658134380649),(969,468430992672546863),(970,1026920778719633462),(971,1026919679208005684),(973,544997684566949905),(975,1116972980930379896),(977,990873288861941830),(982,47832917008403),(989,554003234286264358),(995,1080991469287342276),(1000,103915996954786),(1005,1153054008375787680),(1007,1153045211477541026),(1009,9445588749185166082193),(1013,56631157776466),(1014,463924093772251215),(1015,8523595838),(1016,110621398472192531379150926),(1017,53332622811168),(1018,247607957346947703477347958790),(1019,391843406298685460),(1020,572024230469492798),(1021,17593863946257),(1022,67624126308374),(1023,1013432525396541492),(1024,423386197889835033),(1025,34088551882774),(1026,84122774044758),(1027,1013428673683046536),(1028,118757524684936),(1029,495453140528439366),(1030,120960776052889),(1031,136350247354464),(1032,262472306053458114634320543810),(1033,119308287156320),(1034,9408852909568586088608),(1035,140202833838296),(1036,118209580613684),(1037,98964502921268),(1038,62129185398829),(1039,3837386685927398170694),(1040,12818825270),(1041,66527634972742),(1042,8523726942),(1043,572017632124526614),(1044,9445881487009235861649),(1045,8523726910),(1046,51682885623830),(1047,1992356458997481521156),(1048,84122639171612),(1049,102266461036706),(1050,30240126828564),(1051,16711139414),(1052,125906699329705),(1053,262470492037476332793191841836),(1054,12617949331),(1055,855784545856987271),(1056,12282306695),(1057,140202833264782),(1058,855784546259771542),(1059,810736453881167924),(1060,963858841211764822),(1061,77379554481080115515662496),(1062,1044937379474096264),(1063,882805041760313437),(1064,69825498669118),(1065,12617949337),(1066,1153054008510062752),(1067,67076719288349),(1068,8523579452),(1069,69825901322327),(1070,2271904730338006202848682145497134),(1071,140749636386961),(1072,53331682918429),(1073,32989040255012),(1074,11990861078954968186946),(1075,508963939275997220),(1076,12684574828),(1077,70126220505421030774784055),(1078,1044961022195302549),(1079,468430989786751023),(1080,34088551882790),(1081,8523710556),(1082,62128917299232),(1083,1153025970023956541),(1084,1080989267109191734),(1085,62128917282848),(1086,9187487474884346937497),(1087,4685909891719534927897),(1088,77380144857966263972266129),(1089,495453140528414807),(1090,67103352950434537419497510),(1091,67076383940677),(1092,53881573171255),(1093,810701262730567705),(1094,67077793423452),(1095,125906699329709),(1096,127558718095429),(1097,508963939007643716),(1098,468427692862652424),(1099,436899746758762521),(1100,846773498512949401),(1101,6174695484),(1102,92368640614409),(1103,69825297104947),(1104,122406174350330066272141318),(1105,391858252256043033),(1106,7010555469508534222868),(1107,436900847075696665),(1108,69826572492892),(1109,104466222547089),(1110,30240126844950),(1111,14496276501),(1112,391843405627465735),(1113,391851654179504153),(1114,127558718095493),(1115,47833453846550),(1116,549501283724959773),(1117,238708374114467845),(1118,6174507059),(1119,50581561843732),(1120,657599221734023221),(1121,29140413816857),(1122,30240126771225),(1123,1143983578276077593),(1124,572010485164728400),(1125,92367500353589),(1126,1031445275443626117),(1127,1144031964371361887),(1128,1157564758922084464),(1129,999887088206897294),(1130,75323526479942),(1131,67077793030189),(1132,8892344075504718577824),(1133,67626274054214),(1134,62128916791325),(1135,1144002826306830352),(1136,53332622417937),(1137,62128917299229),(1138,140754200363233),(1139,3910970979345934680080),(1140,68010194893611054185111712),(1141,1008859096646098965),(1142,495453140528291910),(1143,4058752127208035762198),(1144,10805313560),(1145,8892344054061624213664),(1146,508963937195270152),(1147,77681158607051135227404424),(1148,572024230469492830),(1149,495453140528439334),(1150,314470321470415540720478142508),(1151,468430992404308006),(1152,9371981942711529709673),(1153,490949539357368390),(1154,4169459613796068098093),(1155,9445746394416664543327),(1156,103364830945329),(1157,9445746394417134698656),(1158,77380144799408473029337248),(1159,67077793423420),(1160,972865490711134341),(1161,981897982156111924),(1162,8264825972438581936241),(1163,8781505959783715618961),(1164,1071961176664227985),(1165,104465886920839),(1166,1148498178321973302),(1167,56631157776406),(1168,8117233982358436864036),(1169,56630687973398),(1170,118760410620057),(1171,508963937061052424),(1172,9445818456956692873376),(1173,17614218290707897049534109230584750124),(1174,495453140528324646),(1175,936845489248206983),(1176,15369412741),(1177,423386197419933721),(1178,4685981960860659916848),(1179,131400163344446),(1180,391843405828882440),(1181,56631627538470),(1182,4685981958661636546598),(1183,1035947774888738918),(1184,1080947483116970008),(1185,118757189034117),(1186,118757994471557),(1187,6752003784118224216134),(1188,12617949317),(1189,486445941139406884),(1190,508963939007627272),(1191,247715573369307155),(1192,14647012062339038109700),(1193,96767761178685),(1194,123314603042287727034376258),(1195,279807395686100108130711355421),(1196,144131132672245765),(1197,62129588469808),(1198,423386197419933718),(1199,25994340335139282386731012),(1200,10804756496),(1201,34088551653395),(1202,572010485097168925),(1203,463918594536169494),(1204,19949194611137382822494212),(1205,1026940575633997924),(1206,1117015317564457080),(1207,9371914347487110922366),(1208,1157564758385213536),(1209,311992929976338370547801489474),(1210,69822679752751),(1211,121502545084448),(1212,62129588469840),(1213,262470492332655769768214151186),(1214,4685981960860727042128),(1215,125352446664771),(1216,876604),(1217,69826572492860),(1218,4649056922774018572332),(1219,876636),(1220,141304357847136),(1221,6174507067),(1222,6174498845),(1223,1117010915222388856),(1224,69827176046639),(1225,9445746397715736690841),(1226,11252991316006586122306),(1227,30239858483222),(1228,6174416941),(1229,896315842521899142),(1230,468430992672219143),(1231,468430992873758767),(1232,47832447107091),(1233,468430992672809039),(1234,3837377684772437008389),(1235,486445941273698372),(1236,980486898419940586668159139869),(1237,468429892825489444),(1238,8523702366),(1239,3837377684776531107872),(1240,9445881516150925017278),(1241,123705326993544),(1242,572024229395554336),(1243,67076987691053),(1244,25994340362177373765050388),(1245,1153061706366836926),(1246,468427692124020744),(1247,436899746758762513),(1248,6509797393),(1249,314470623664994976676175855620),(1250,1144011620587798544),(1251,69826370846779),(1252,2576128490155799620174094440783916),(1253,2271899778577775274351287710793772),(1254,277332120402588641210264829996),(1255,981902380337037398),(1256,549501284328996941),(1257,468429891281559557),(1258,1153054008510218385),(1259,125358822293636),(1260,125358822563987),(1261,139647641436257),(1262,53332622442525),(1263,122408425186410819356295234),(1264,119688342092277903713206338),(1265,752184710319382660),(1266,508963939276161072),(1267,2576145827059780384436795417837623),(1268,99515802632220),(1269,118759403888787),(1270,999917878961578119),(1271,59380137951261),(1272,1153045214162247888),(1273,118760410620051),(1274,69826572509246),(1275,6493974569610130817159),(1276,468427692124086289),(1277,57181383442509),(1278,7248535643),(1279,3837386691975785865248),(1280,468430992672677956),(1281,2990405),(1282,463901001544548359),(1283,144296838723706290810476723457673614475268),(1284,468430992672694351),(1285,391858251249393671),(1286,38217860739756093822885803305158148162),(1287,7674638256168252850309),(1288,62128917299292),(1289,636374026570292702559656329352),(1290,53332622417945),(1291,1153054008509989009),(1292,69826572509278),(1293,508967238012543024),(1294,92369245626500),(1295,8892344074404938514592),(1296,7969750132551123632273),(1297,118757524643975),(1298,7248240693),(1299,62129319985231),(1300,131956697145449),(1301,126455112474729),(1302,972865490711117959),(1303,972895727750684820),(1304,140203907219609),(1305,55313042188794999373226054),(1306,2150158270771006118243477641109550),(1307,131952670613609),(1308,100616589467780),(1309,99517077823622),(1310,4169432579004298559535),(1311,2150168177918503742550628370685956),(1312,468430991934488584),(1313,1144014921941131359),(1314,508963937061117969),(1315,508963937195335697),(1316,508966138433806372),(1317,53332421566496),(1318,62128917159968),(1319,69826371084375),(1320,1153058409979510953),(1321,574473998380395573308752715798),(1322,88859885128367218314625030),(1323,549501283926122566),(1324,12148048025),(1325,31435650401713008331137047),(1326,14765719685),(1327,3579060193707361017881),(1328,77380661105554710980329524),(1329,136904768757976),(1330,2576128491667288936085707345477676),(1331,67074706038837),(1332,136904768757913),(1333,9445881516150320775343),(1334,79171347521552),(1335,1013428677173084308),(1336,8302034753247350751377),(1337,20272877106370138091793196425368715270),(1338,123709823557785),(1339,131956831363177),(1340,66528037576771),(1341,1080925486777049109),(1342,119305065381912),(1343,14647106643980540108804),(1344,118760410390675),(1345,69825498357789),(1346,1148522921024987298),(1347,67076383744045),(1348,5839020054),(1349,1153061708514009241),(1350,9445881514501254799550),(1351,9445881516150522241214),(1352,131951059804241),(1353,5192928265382676990855906528378902),(1354,10805313564),(1355,7969736621752241520773),(1356,77379554490087315038904480),(1357,100617059377302),(1358,118757524684948),(1359,136903760986136),(1360,1153061708313141438),(1361,17593863929873),(1362,77379554463065167384281233),(1363,51682885427219),(1364,1013428673683046548),(1365,761192459732680849),(1366,3579060193705750372372),(1367,14497194132),(1368,81917643235378),(1369,30830043577577798159613956),(1370,508963939276308516),(1371,6308945987),(1372,17614360195764928077432756408097587204),(1373,761196308224704647),(1374,468422194498838549),(1375,8032114009533614246626035360825368),(1376,136902352478361),(1377,1819483939358957574),(1378,14832099388),(1379,508967238012510256),(1380,508963939276259364),(1381,572019281996030039),(1382,69826371133527),(1383,1008926177124515936),(1384,125906632220841),(1385,130618134431408136),(1386,262470492037476332790507159556),(1387,468427693399597124),(1388,572013781216305199),(1389,50581091885081),(1390,70124191552762044587573382),(1391,262472305979671133941301526556),(1392,8191327264457878585478),(1393,1144013267573112852),(1394,4686022496006420889679),(1395,69824827506767),(1396,508967238012370989),(1397,119687567288493311217205314),(1398,391847256133115929),(1399,391851654649405465),(1400,572019281996062768),(1401,8117310567741559447650),(1402,69825498636350),(1403,119860593524904),(1404,88859885128367218314625047),(1405,172883715272962920245334912622559960162348),(1406,1062976521021759652),(1407,51683154124870),(1408,5608467797629438140469),(1409,34156176199688194714189870),(1410,4685972946511357853718),(1411,123705326895237),(1412,14647106646730057334788),(1413,572013783833829438),(1414,999917878962077849),(1415,1652879341253935148),(1416,90713736257586),(1417,279808000370424893023302664236),(1418,140754200363161),(1419,572019281593294880),(1420,8523710524),(1421,33249297426088228964196377),(1422,2109625644049759123721647493791748),(1423,4169428084752600719385),(1424,495453140528382039),(1425,2576140873485902440565880637571116),(1426,1040457421158785193),(1427,572019281996062807),(1428,50581561843748),(1429,105011884204135),(1430,47834259185671),(1431,2150158270771006118244577354039340),(1432,572019281593335895),(1433,44130736737890696422023193),(1434,7969714099905612619911),(1435,126457663250575),(1436,468422195371114503),(1437,2150098843603716468584700197396484),(1438,53332622925904),(1439,468429893093924934),(1440,144296838723706290810587421937615168020501),(1441,140749770719392),(1442,468430992873914404),(1443,5192928275054083547768540738609174),(1444,45944494316609227370790936),(1445,1148548761964495038),(1446,118478567708927282362368006),(1447,119860593524764),(1448,1324114369768120326),(1449,1324114371378864147),(1450,100066363441206),(1451,104465886945415),(1452,123314344747336098625716290),(1453,490925348289396781),(1454,132506252140713),(1455,4686022496006420889647),(1456,3910993502292410744876),(1457,10884056434532395089986),(1458,58829375463477),(1459,1013428675696337044),(1460,1116993323036344440),(1461,8560320664682833166344),(1462,32947139568993738032529436),(1463,274855635860932423614562992156),(1464,1116971880478351369),(1465,1116976830361927800),(1466,7969660028117345337381),(1467,9150337241971252297848),(1468,490949539155984452),(1469,633902377436618397519471755286),(1470,1013428674756812935),(1471,1121528813467279513),(1472,76773025234158532221239422),(1473,118757524570247),(1474,4058752127208773836847),(1475,810732055700734004),(1476,21103705478206154725143263955883868206),(1477,2292169807571370293487072987627524),(1478,1080982668093562992),(1479,13745371906055),(1480,70126220505421030774726681),(1481,1819509227992162308),(1482,1143998428126150782),(1483,797199263834374224),(1484,4649056922774018629671),(1485,311992928758700120052307689494),(1486,20937491084450417059085756914458632214),(1487,77380144799410672119685280),(1488,88512363937812),(1489,132506721788067),(1491,1153058409174204585),(1492,262474421489161483201370275844),(1493,468427692258304017),(1494,1117024664285020265),(1495,972878135564640392),(1496,463922444504342535),(1497,69826370822199),(1498,126459139006569),(1499,1035951067718557792),(1500,1035926878462746676),(1501,1035927977974374454),(1502,1035953269560516713),(1503,15503483006),(1504,1026904286045216792),(1505,125355265302633),(1506,9445746397715938082976),(1507,8855473082259047522356),(1508,1080963974248079414),(1509,1080962874736451636),(1510,29139474219027),(1512,8302025743848468381841),(1513,8301967182756507205777),(1514,508963937866588197),(1515,127558718136453),(1516,14905446626656480772125),(1517,125358352932996),(1518,32989308690452),(1519,1143983578141630485),(1520,423386197420032007),(1521,544997684701659216),(1522,125908712800453),(1523,3837283092687386517525),(1524,1747451636101980164),(1525,468418896635412488),(1526,51683154124822),(1527,69825095983126),(1528,18135916674773720695455750),(1529,28412966620526596182818820),(1530,1008890439170834528),(1532,1080948033208762480),(1534,103366241132713),(1536,756683904383131668),(1537,15944596504593),(1538,9371513475986406916121),(1539,633902372972501819284898897945),(1540,9445818456959042052256),(1541,122601385541654),(1542,122106193731488467680346156),(1543,2251609936497372893390938084573223),(1544,8892267504412428337297),(1545,1035911484024823841),(1546,53331481591837),(1548,684626314707345432),(1549,657599221734318173),(1550,12282282137),(1551,120959433875609),(1552,4169432591651232735311),(1554,906210496653181138927253831743),(1555,1301576577401798660),(1556,10847153946333620658230),(1557,140750240481313),(1559,123314344747334449559617602),(1560,11953958589105986699334),(1562,144295842228659853888787356453769729589252),(1564,498194322785074921205992951625526486351942),(1565,486445941138726917),(1566,846773498512949408),(1567,1144046255204147305),(1568,125352446599196),(1569,131949516365852),(1570,1144040757646008425),(1571,1035911485299957784),(1572,9445746397716005126289),(1573,11990775497364351410180),(1574,1143996227424518168),(1575,42540468449073062679424203170161000473),(1576,6678405983749633261592),(1577,4058752127208035393543),(1578,33249297426088228964261943),(1579,38387232159450402956697625),(1580,38085000704551694606196761),(1581,104466222489745),(1582,1033125767164584837124),(1583,69825297080375),(1584,1153025970023956587),(1585,7181353014),(1586,119988322805674200805818374),(1587,2150165698411241641351949769031684),(1588,1013430327178821792),(1589,4058752127208975163439),(1590,557135586600159664677950226448),(1591,279807394542320903619929587718),(1592,17593863946245),(1593,8449622215536397631693),(1594,17614380564842425028692158333682303020),(1595,99517480583316),(1598,8597223195766454009988),(1599,51133398310982),(1601,129757943210147),(1602,3800452665382124576807),(1603,304567103387636947822599307330),(1604,1026939475517931652),(1605,10939998260),(1606,2150170653798176453410861072367660),(1608,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722803,get4 s2722803 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722803 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad415e8b5f1075 0x27a45d2c44b0886 0x147c487843d07ea 0x1a6c5928683111a) (w 0x19fc2d483a11666 0x273c27d830d0606 0xd941ac835f0166 0x2cce38e879f0316)) (q (w 0x27a40a487f71239 0x243c21e83f50176 0xd7c05989cf111a 0x2ccc342836506b2) (w 0x62c1868b250d06 0xc8c5b181b28293 0x2cb44518295044a 0x27ec34c80e90ffa))) (q (q (w 0x15fc2c085ab0b32 0x2c9434181490b06 0xc34181867f0d36 0xd7c05989cf09f6) (w 0x1e7c0c5836506b2 0x1a0459986850e3a 0x1ff62438c588293 0x1ff434c85990d09)) (q (w 0x2c043778b330292 0x2cc4e784fb0d02 0x62c1b2835906be 0x245434e871d0f3e) (w 0xf8c4fe84028293 0xf1422b84908d03 0xc9c63e869a8ffb 0x2bac3e386531862)))) (q (q (q (w 0x16e4248896b0a4a 0xc0c33f855f111a 0x2cc4e784fb061a 0x62c1b2835906be) (w 0x2ce1e2871d0f3e 0xd7c0598449169d 0x2ce0c5836506b2 0x2cc567841b07dd)) (q (w 0xd941ac835f0292 0x16f238ec18b061a 0x1bbc38e843d1182 0x2cc567841b124a) (w 0xd941ac835f061a 0x1342059c1490316 0x147428f896b1622 0xc3400f82bb0b7e))) (q (q (w 0x62c1b2835906be 0x114a38ec0b30b06 0x249406c83f50836 0x524186871d0dde) (w 0x1c760c5836506b2 0xc3438e843d07e9 0x307c3778ab10316 0x160c38e843d0b6a)) (q (w 0x62c18681490166 0x11e40b780968167 0xfd60bd88148293 0x20922dac581080d) (w 0x16ea38ec0a70a7e 0x205631c8b03057a 0xbae2ef83db05d5 0x21cc5728ba5121d))))) (q (q (q (q (w 0x1a4a487c51f0b52 0x179a48ac07900fe 0xf1c1bc491d817e 0x184c2fc8139029a) (w 0x1f8424b837106aa 0x16f42d5898d0f42 0x3242df8b29040a 0x9bc15d8ae30182)) (q (w 0x1d4a492c45b0892 0x282c3c080fd1556 0x1e843f08aeb0bd2 0x140c0ed496b8dc2) (w 0x1f9c4e287530102 0x25ac29485250f9a 0x2ca40c685bd0b02 0x2b8c06080c90b7e))) (q (q (w 0x1afc224826f0576 0x2496370892502c6 0x1fd4622899d1245 0x25ae3eb87a1096a) (w 0x14a45d489250805 0x1f843eb896b0f9a 0x16ac2c0857f0b06 0x3142df82050b7a)) (q (w 0x2b8c05d80c90182 0x112415d8b2904de 0x17a456b8660924b 0x14a42ce87810ab6) (w 0x1e843f084bb097a 0x12ec57e87cc8977 0x3240608753124a 0x16042d5818d0a3a)))) (q (q (q (w 0x2ca42df8ae30b06 0x9bc22482bb0b7a 0x10746448ac08977 0x25ae55a87e6924b) (w 0x67449249c58a0e 0x1dac3048753033e 0x13a446885a68c13 0x23462c787d709ce)) (q (w 0x249625885db12d5 0xaf4221844b1075 0x634492496b856a 0x2496468858f0fae) (w 0x234449289c50b4d 0x6342c787d70962 0x30d2468c19f0f9a 0x1e843f0811b13a6))) (q (q (w 0x584074832709da 0x1f9a492c7b30e6e 0x58428388dd91ba 0x24924e2c4190f82) (w 0x1f0420887cd008a 0x217c56e49258832 0x1f9c2ed85350472 0x31dc124844910f6)) (q (w 0x1b840b08739138a 0x1a1406984190f82 0x1dac38086e1124a 0x1afc2ed885e8473) (w 0x1ce41e283c70fce 0x21344e28700924b 0xc9c03388b30356 0x31dc0f884110f66)))))) (q (q (q (q (q (w 0x24941a480bb0e72 0x13b420c87c10ed6 0x10443d983270f9a 0x2c7211cc6e10472) (w 0x1e02426c06f00d6 0x1c0211cc2390b26 0x163c3f4492582c2 0x66446882390fae)) (q (w 0x18243b5819f033a 0x111424b42398fd2 0x131c1f94609877a 0x8e611c8752898f) (w 0x2e540988b810259 0x234406b8a9691a3 0x282e20e89c582de 0x5741e3897707e1))) (q (q (w 0x1a1446886bf01a2 0x107403c80350102 0xfcc0208b94806b 0x2e54404412f825e) (w 0x107409788d181ae 0x1fa450587c1006a 0x2f7c13b40358ea6 0x164c3c08265031a)) (q (w 0x116c204412f8dc2 0x1fa401a812e92ef 0x4240868684806b 0xd601a8238825f) (w 0x1f9c3e6878d10cd 0x1e362cd8c448473 0x1dac505c19f0ea5 0x2ac62cf8780952f)))) (q (q (q (w 0x634505876b106a 0x25bc5544a0b8176 0x282c20983f30082 0x125c1e388de956b) (w 0xfc421e812b02ba 0x104c1f9804112de 0x10655a87c11416 0x1d4c04089bd0d7d)) (q (w 0x282c20983f30622 0x1040338ab50f82 0x1032020c0350f1a 0x2a5a095c3ab075e) (w 0x1c042cf8781118a 0x482020c0410dc2 0x31921d5c06b009a 0x113c1f843af817e))) (q (q (w 0x1f5c4808b448f1b 0x24062cd87d691bf 0xc440c684c30962 0xd402087cd0f22) (w 0x237e46f87cc92df 0xfbc21e8ac90fcd 0xaec38049bd831a 0x30f2505c0bb04f2)) (q (w 0x138419e812302ba 0x240454bc739035a 0xc5c2f7825f0c6e 0x1f842c3826d0986) (w 0x14ac4c680450f42 0xb3c4b14ab59296 0x2a5c3178a070c8a 0x1e843f084c3062e))))) (q (q (q (q (w 0x97c2cd87d70962 0x26342958781156a 0x1a14380894b0b3e 0xfbc069827b087a) (w 0x282c3b58c4d0332 0x26f40c680bb007a 0x1f343a9896f0f22 0x25bc1f980350082)) (q (w 0x19162288b9e84f7 0x25be52a862d0d99 0x26f624284270925 0x1382505c43f0925) (w 0xd0419d8121051a 0x1b3421784970b16 0x17cc33089bd1416 0x2e4ff85e90016))) (q (q (w 0x38408e80bd0e01 0x237c4d783170016 0x134c25887030092 0xfe40c687a10fc2) (w 0x103c3e084130dc2 0x1043c887cd04f6 0x2e2cf8781006a 0x10603580e50241)) (q (w 0x1b84492800b1201 0x9ec20787c10826 0x20f40dd86848017 0x1d4c0ce810a8093) (w 0x31415d82788217 0x1dac0c6870104f7 0x122085c10b085f 0xb8c422829b0fa2)))) (q (q (q (w 0x10bc3a98199033a 0x1afa024c7390216 0x1c0408e815f18b6 0x42c05d82808217) (w 0x1e0400587b301d2 0x66439c82d30092 0x10be39c82d28217 0x220c204839d0a91)) (q (w 0x1f5c46f84b1067a 0xe242f386c30d1e 0x48463880bd00ce 0x3a40c687a1023a) (w 0x2c3d9821d0f9a 0xbfa19ec55f006a 0xcf40ae892512e2 0x1c0421782af0472))) (q (q (w 0x42c39c87d10492 0x1243c0819f0332 0x67c3c8818d006a 0x2e64431410b806a) (w 0x3a43f08aed052a 0x42c3b5818d04ca 0x1243c0800b0f66 0xaf429385be8093)) (q (w 0x12602487528217 0x61211cc41b1389 0x8e4370403d807a 0x2e6c14942398092) (w 0x1dac25d8700867b 0x1ecc11c87c1024e 0x12437080350016 0xdb418c400b8ea6))))))) (q (q (q (q (q (q (w 0x12612f81d2806b 0x1e3423580b50875 0xdb623a8ae08473 0xfc452e823901b9) (w 0x16f211cc44f081e 0xf8c2d584330282 0x112457586610926 0x1d842ce8754885f)) (q (w 0xca4204867d01da 0x12ee15786a28867 0x5342df8209010d 0x184c2fc81390976) (w 0x117424683550ed6 0x1aa42f4843308ae 0x1d9c224898d1382 0x1d8c1db842f078a))) (q (q (w 0x4e40a740878eae 0xd5401580290c26 0xa618b8ad70986 0x321c09cc5950ec1) (w 0x157c3ab849108b6 0xa404342098892 0x532014c7630eae 0x53a043c1510156)) (q (w 0x1dbc55380af105e 0xde4043848d02c2 0x17e40148003000a 0x8241db842f06aa) (w 0x14a4295851f0ece 0x16f42df857f0b56 0x21644e0876b131a 0x1d7c3b187570f2e)))) (q (q (q (w 0xdf448940058892 0x29ba014c435074a 0x113c48940878636 0x90443483008157) (w 0x2be2d4851f15e2 0x5361eb83d11225 0x1cea0a7c5371541 0x3e4377415180f2)) (q (w 0x1c41a540f98206 0xde600680dc8413 0x10be1e783d51225 0x10ce25484af08d6) (w 0x1cea25dc3db13e1 0x5d405744c38a0e 0x1cec282875f0bf3 0x17743b084c30ece))) (q (q (w 0x130c2ee88e48987 0x19f62c987548987 0x102a351cac50955 0x2aa205c4e30356) (w 0x103c219890d0c8a 0x147c27489a68867 0x1b362c687688d87 0xd7a3c6cacd0eb5)) (q (w 0x16443c647918212 0x1da42af858f0f0a 0x29423c6c6cd0ed6 0x1e343b387978bb6) (w 0x1b223c6c7690e76 0x1d6c20e832710fe 0x163c33e85910ec2 0x1da43c686cd0ed6))))) (q (q (q (q (w 0x1e3622486e88cfb 0x2092417c7671662 0x163c26148698a6e 0x1b343b5867d0eba) (w 0x20c409444c38ed2 0x1b3663989128cfb 0x1cea46fc59b1771 0x2704354490189fe)) (q (w 0x1bc03585e8924b 0x5bc5c3812c92e3 0x1b22007c0d1001e 0x16545dc49af9116) (w 0x113c2178bca937b 0x26f4464876a938b 0x27143ae843d076a 0xf724dec8df0eb6))) (q (q (w 0x189c5a8471b8e36 0x1d524e2c2950526 0x37c074815b05b2 0x5341d486a91806) (w 0x128422786e91226 0x166c3ad837d0052 0xea61be871b0d92 0x31d2055c37d0155)) (q (w 0x16ac2d68243048a 0x147c446856d0afe 0x3c5eb835e848b 0x1d7c27f84e5037e) (w 0x1c243b18757048a 0xe8c1d3838f076a 0x2ac39d83d10d52 0x1d9c4de843d0936)))) (q (q (q (w 0x3e1be871b0752 0x3c055c44f085d 0x11742ca876a801f 0xed42cd875b0922) (w 0x3e007875d087a 0x7d4030808b02ad 0x7d6445849682af 0x1032122c43d076a)) (q (w 0xa420980ff02ae 0x244c21b815d001e 0xed424b837d07a6 0x55e12286c9087a) (w 0xf7c1d180ff0e55 0x121c12286c902ae 0x10ca0abc37d0052 0x55c3ae849f0942))) (q (q (w 0x15ac163851882af 0x21643c289f5055e 0x127c25085970ed6 0x1d9c4de843d076a) (w 0x1c6c007876102ae 0x26ea0abc15706fa 0x127c227891305c2 0x157c1be871b06fa)) (q (w 0x173c2b782fe848b 0x125c0ae82e10baa 0x9143b380ab0eba 0xa6014843d076a) (w 0x14942b5824314c9 0x1e144c686a911f2 0x2ac374814d0ece 0x81c464875d089e)))))) (q (q (q (q (q (w 0x1dac2d4885910e6 0x1d840ab875b0052 0x1d8c3ab89bd001e 0x3e261843d076a) (w 0x2812014c4551619 0x120448940ab933a 0x424377415788fa 0x5c40478030848b)) (q (w 0x55c206437d849a 0x30942e543a781fe 0x171c1cc83428753 0xcc21e9c45f076e) (w 0xcc61a1834b0096 0xf7e22f83b70921 0xa742dc8b6f1049 0x10be2d487ef10b2))) (q (q (w 0x1d74423841b00bd 0x85e10b80888867 0x97405183b500e5 0x1d6c5dc89c10d52) (w 0x1d8402d81110826 0x130c0dd8755037e 0x5b402f80790866 0x97c5e5405b8dd2)) (q (w 0x1e426184e703b2 0x974492443380b6 0x1ba402d807903b2 0x974312894a886f) (w 0x2704354851f0892 0x1d9c21b84ff0ebe 0x1ba402d807902fe 0x15c4052417f8866)))) (q (q (q (w 0x6a415782130602 0x1d6c2d08509000a 0x20fc3aa40058986 0xf143b5807305aa) (w 0x140c0cd87671662 0x9740ec81d1000a 0x3438489c10d52 0x112402d80790222)) (q (w 0x5fc3b084330dd2 0x2e1c09840058eb6 0x40c209813080b7 0x12b400784a88207) (w 0x1d7420d805a82ff 0x1e40068103000a 0x222c24a400582da 0x1aa40b880a3076a))) (q (q (w 0x58460a405b84b2 0x1bc2f986e906aa 0xed4163834912c6 0x1d5c0b880a302b6) (w 0x2eac35441038ec6 0x117c42087550206 0xc84022845508b2 0x16c030805900ba)) (q (w 0x16402e88df04be 0x2ecc10f85c280b7 0xf14420875509c6 0x1d5c02d87670f0a) (w 0x1d8419088df0ec6 0x220202dc73b066a 0x250a02ec2630bbe 0x344554406181ae))))) (q (q (q (q (w 0x3fc20980610dde 0x6a606b85228207 0x1cea081c1510205 0x1bba07cc0f900fe) (w 0xd1c03083111502 0x55c1d389ed0642 0x2820a8c0670826 0x1d9c09d8153049e)) (q (w 0x209424885610172 0x2b84377845501a2 0x1aa40b6807500f6 0xd5c1c586e91382) (w 0x237c384887302a2 0x3e440d800f087a 0x2382050c41307f2 0x288c02c86a90052))) (q (q (w 0xfc441880d10dde 0x40c3ae80a10352 0x16443b440298826 0x3fc20988090052) (w 0x2862d084c28053 0x1b2421e88a70dd1 0x244a05cc4550052 0x1d7423880f988a2)) (q (w 0x91205cc4350172 0x80c2624103821a 0x2e605c83f08277 0x4ac206805b0671) (w 0x98428185770206 0x2cba02dc75d0ed2 0x27d429284590442 0x1d9c3c28a19158e)))) (q (q (q (w 0x21cc28e820700b6 0xf7c39d86a910b2 0x166c18e876113f2 0x1b2446f87630eae) (w 0xc4405087690052 0x16e3ae800f087a 0x5c405282610e75 0xc7c35480370076)) (q (w 0x22343b3831113f2 0x3c02d875f0b52 0x1b243ae88df087a 0x2843b480b90052) (w 0x584217403b87e2 0x9ac607405b8926 0x27244158293052e 0xfca05cc05b08b2))) (q (q (w 0x40c636403b8076 0x17ac188831d148a 0x22344fa875f058e 0x5d448585df0ece) (w 0x1d842d480290d92 0x2843b488df0b36 0x5463c985c88207 0x3c22781031225)) (q (w 0x2abc1f8803b087a 0x1d8457d87548077 0x26d44b2859b0b3e 0x58442c82b5057a) (w 0x11443ae86e90b52 0x1b243b18757087a 0x2222081c36b0052 0x14e447e852d0962)))))))) (q (q (q (q (q (q (q (w 0x166c41586650ec2 0x19744e4868b01c2 0x81c22c89df0172 0x1d8c3ab887300b6) (w 0x216401486c907f2 0x174c16640b98f1a 0x16a42e58825045a 0x1d520a9c65f0c96)) (q (w 0xdac05c81a98b3e 0x222c4da42138eba 0xa436485a90426 0x541b642138eba) (w 0xfbc1ab803f01ba 0x84c081803b0052 0x84e2ef8644807f 0x243c3b383d50911))) (q (q (w 0x40c46f87630eae 0xd5c36686e90ebe 0x2e84050876906b6 0x37c05d80290d92) (w 0x26ba081c03b007e 0x112402d42458052 0x1d74122811c80b7 0x1b2401f80df0206)) (q (w 0xfe01d80bb0052 0x198200ac01506f1 0xe3c60a806f12a2 0x5843b187571226) (w 0x21cc1b880b88207 0x10f4249889708be 0x1ba40b0859f0eaa 0x10ea05cc0290d92)))) (q (q (q (w 0x40c05c83ef05ea 0x1c24206859f0eaa 0x37c0918965007e 0x1b243748161023a) (w 0xa401d80150176 0x244a00ac03f02ae 0x122205cc46b08e2 0x1aa40a680910072)) (q (w 0x47c0ae815f00ce 0x2ec01486c9023a 0x5cc01c88e88207 0xe8c03380710d52) (w 0x234c155414d875a 0xeb40a6812302ba 0x1b2408180df081a 0xec48980bb0052))) (q (q (w 0xfc00a875d0172 0xfe2ef84a48077 0x1d7401482390075 0x4342064015802a) (w 0x1ba201dc3430642 0x5844304015802a 0x1d7401486c90173 0x40e3748015081e)) (q (w 0x1bc0a6c9510351 0x259408e81230cc2 0x1d8c3ab86e902c2 0xedc1de80290d92) (w 0x54207875d0206 0x55e0b287fa8207 0x17a40d4c9e11351 0x1ac37480bd182a))))) (q (q (q (q (w 0x1d5c4458c710242 0x40c01486c90ec6 0x8e600a840f0eba 0x1d8c3ab814d13c1) (w 0x8e408981150cd2 0x1d7408180290d92 0x10443b488df081e 0x1d8c02d414d802a)) (q (w 0x103c3ae80290d92 0x1b24061814d002a 0x5637481030052 0x2062014c78d0eb9) (w 0x17544d84103802a 0x8e64b88660829b 0x247207cc44f01f1 0x2ac6374245818e))) (q (q (w 0x3042de85bf0afe 0xaec13284ef0e1a 0xa5e1c8881e849f 0x836154820d0465) (w 0x22ec06380251069 0xaae44e811e8467 0xb5636880c50de1 0x300c35442f58eb6)) (q (w 0x280c01a4339818a 0xbc10284bd06ea 0xde62698a0c86eb 0xea42e9822d161d) (w 0x16a42308a4f0fde 0x100c2c28af88747 0x34c14243a78812 0x10ce05986868823)))) (q (q (q (w 0x223a0c5c18b0e61 0xd7a21ac2e30fa2 0x2bda1afc0d101ae 0x314221bc44f08a2) (w 0xa745b6449b81a6 0x16042dc85bd093f 0x20044998405044a 0xa943b244a181d2)) (q (w 0x18a408c8647059e 0x1cdc19f8b51092e 0x11744d087ad044a 0x5f455242a5954e) (w 0x14660628ad28987 0xc2633683091015 0x124c24a843f0415 0x2d4414a420b8fe6))) (q (q (w 0xc545bc45238526 0x18dc1b785ef10e6 0xa4218ac54511fa 0xff4135888909ae) (w 0x1eb44b38461062a 0xa1c05b85130fde 0xc522b7c643064e 0x171455387eb07c6)) (q (w 0xc9c321856f0592 0xc5614380b70a26 0xe5429683170685 0x14b6289865f0742) (w 0xdbc43983711205 0xe5437d85e88adf 0xf8c1f2883b0a5a 0x1a3441284090806)))))) (q (q (q (q (q (w 0x18dc31c863314ca 0x1fbc11688248a5b 0x120e2ea84828b5b 0x62a2e1c4ff17ad) (w 0x36424d418b9746 0x174e1618bfc8937 0x2aea312c17317a5 0xb5c21a464b82da)) (q (w 0x10d60b68bae85af 0x273224fc511093d 0x177c49446658a26 0x1a2e19189768d0f) (w 0x2f32346cab70edd 0x13d448746cd817e 0x158e2b185648df7 0x54a290cab70a41))) (q (q (w 0x840244153935a 0x860d1819f15a2 0x162a024c0130865 0xea20c3c51b030e) (w 0x174434b835508c2 0x2c6410288628347 0x1134439451b8572 0xd542d48b03102a)) (q (w 0x2b7a226c6310ce6 0x15964398b19057a 0x17462d584250b79 0x8b42b083950cc9) (w 0x1fbc412849111fa 0xa7c14e82928ac3 0x11d454c890a853f 0x4c402c836c8ce7)))) (q (q (q (w 0x3fc1b0841702de 0xdb62cf877680b3 0x56c1d9823b0ab1 0x129a11dc10d0666) (w 0x7ca1d9c3d108e2 0x51c42c41f3872e 0xe4c4124147828a 0x8b42714395872a)) (q (w 0xd41a34397844a 0x11bc5e240358692 0x2b4441981d288df 0x136c41344e3833e) (w 0x138e28184e28ab3 0x1102023c0471161 0x25a42f485f315d6 0x1c6e2278a748883))) (q (q (w 0x1cae193845d1465 0x269a398c727129d 0x130458c476589d6 0x50421744c18a56) (w 0x10fc2d7849310b2 0x11742d6414188ba 0x1e8c2248830885f 0xa3c07745af8922)) (q (w 0x181c34a85491616 0xf141de865d0cbe 0x220c11485af052e 0x16141f183e5133a) (w 0x1d8c3f5840911fe 0x16be19381110eae 0x1d52303c5851871 0x16643b5476f8b32))))) (q (q (q (q (w 0x1dba3fdc45d0f47 0x1dac36483271146 0xef41a4476f88ba 0x1a3c348863512e2) (w 0x116c22b876f0c0e 0x13cc3ab876308ba 0x181e3648737064e 0xef43308629074d)) (q (w 0xf8c52d80e9052e 0x1d8c30387eb0812 0xc9c36484f30eae 0x25c45f583488c0f) (w 0x152434786910c6a 0x149458988828edf 0x16f42df857f0b56 0x1a063408ad49003))) (q (q (w 0x2056189871f0695 0xa4a40dc3231129 0x96c128481f916e 0x96e4b8812084a3) (w 0x16a4439849f0b79 0x20fe1ed84a6893f 0x1252420c3c50171 0xf940774861876e)) (q (w 0x23fc3f5860b009a 0x3be1de848d06aa 0x16e2305c76d0ed5 0x1db6222849106e2) (w 0x1d8421e8bb90b5d 0x181c05087690b3a 0x2206081875a8b5f 0x222e3c684930ff6)))) (q (q (q (w 0xf8c07781110c0d 0x1fac48f8297078a 0xa1c3ab87630922 0x222c2ce876109e6) (w 0x2843b481030eb6 0x3be081875b0ff6 0x23fc565860b0811 0x2843b484f30e82)) (q (w 0x3bc245859d0ec2 0x1d6a303c8811116 0x122c30381030b5e 0x2843b4888b01de) (w 0x1cea077c59d0ec2 0x3be077875d16ba 0x1e143ad8741128d 0x1d840778bc7002a))) (q (q (w 0x1e8c05087690b3a 0x13440d0850c81df 0x277c41244d18992 0x181e0f9885c8b5f) (w 0x3bc3aa8b910d91 0x1d0664288fe8c17 0x23240ae84490cf9 0x182c40d8067092a)) (q (w 0x37c39d87610a02 0x1d0442e83230812 0x1db40a0882f0abe 0x1fbc1658acd0b52) (w 0x3bc3aa87630eae 0x1d7400a875b08ba 0x2b343a0885d076e 0x1fbc0a082cb0eda))))))) (q (q (q (q (q (q (w 0x16a422e87570ec6 0x20bc2af80ef0eaa 0x182e3ae80150eb6 0x21742bb843f0be9) (w 0x16a41658acd0a6e 0xef41db886b0abe 0x97c3ab8763076a 0x1d6c27984e7105e)) (q (w 0x1d740778755002a 0x1da43058bb90e76 0x1e3446443b78142 0x1d7400a875b076e) (w 0x15de2ea8854876f 0x157c2fac5d514c1 0x182e39d83b70ed6 0xeee1dd845b0921))) (q (q (w 0x182c3c6875d0ece 0x3a4416460b8eba 0x1d5422d860b0d92 0x1cca305c75d01de) (w 0x11c63885f3054a 0x1d8c61780e90242 0x1b24525860b0eae 0xa9607787550eba)) (q (w 0xa9424681610941 0x1d543ae86c90ec6 0x1d7436481f501de 0x1cea0fac75d0f1a) (w 0x7d41db876b0bea 0x58c37442a58abe 0x1d9c1e28029092e 0x4e2014c75d054a)))) (q (q (q (w 0xf1427d802900e6 0xedc3b580ef0eaa 0x4443ae80a10ed2 0x22040fa82a50ece) (w 0x70209cc41b0053 0x74c0ed81c180ae 0x7d612a85030336 0x2843b48bb9189d)) (q (w 0xa963b080ef0eaa 0x5f408e83390dd1 0x1654152433982ba 0x1d6c01485df054b) (w 0x12aa1dbc76b1032 0x11d401485df02ea 0xf8c30344a18052 0x209448f85ad06d6))) (q (q (w 0x11543ff84050812 0x1d6c07481750956 0x157c3ab87630942 0x3bc3aa80290bbe) (w 0x300c37444a1876e 0x1aa400a875b01d2 0x1d5401484a107b6 0x2e3a250c3b701de)) (q (w 0xabc3ed40e581ca 0x1c240ba85a90b7a 0x10f41db80290bbe 0x84c3ff43b78942) (w 0x211c2ef813902fe 0xedc3648029090e 0x16002873a82ff 0x3c1dbc8170051))))) (q (q (q (q (w 0x1da40bf8bca801f 0x5d425644a18142 0x175c1db80f908ee 0xa92007c029001e) (w 0xa420d86c9093a 0xa207cc00f0eb6 0x3e436d43398672 0x3bc3aa80e90672)) (q (w 0xa43ad841b0d92 0xa9207cc76b001e 0x106c36480f90946 0x1dac014875b001e) (w 0x804473400f9032 0x2a7207cc5670ad6 0x1d5c3b186fb1062 0x5fc3b380a10ed2))) (q (q (w 0x42a100c139001e 0x21c31c88310886 0x4e4100875f0cd6 0x3a414586c90b16) (w 0x11341f1840501be 0x1ffc3f78c5f06d6 0x121c3ab876308aa 0x14fc2a084d30b52)) (q (w 0x1d6c07787550052 0x3c0bf87670206 0xa2e0688a9c8273 0x1bbc06b81850e75) (w 0xa40ba80050516 0xa9618e83f2800b 0x160028b8701ae 0x14dc19cc90109c9)))) (q (q (q (w 0xede582893286d7 0x1b24074836b0356 0x1d54081875b000a 0xeda002c00f01de) (w 0x6ac19c436b81d2 0x1420d86c906d6 0x40c3ad80290a6e 0x1600780ef0eaa)) (q (w 0x15b4262833b1145 0x130438b82030b0a 0x1b24074829f057e 0x147c4c180290836) (w 0x3c3b187570df6 0x3bc3aa817f0ece 0x1b2219cc0a10ed2 0xa7c06f80e90402))) (q (q (w 0xed42b689b7057e 0x1bec21e8339094e 0x1d7c4c1851f111a 0x1d8c0ba8139000a) (w 0x16a407787550eae 0x5fc3b3800f0a82 0x2843b481030eb6 0x2843b48bcb0052)) (q (w 0x149c2b2400582fe 0x1d6c5328a4f08c6 0xb2c4128139802a 0x128441589d10592) (w 0x1d543ab8763000a 0x1d9c014848701de 0x1600785a902fe 0x121c3ab87630271)))))) (q (q (q (q (q (w 0x16a44e881398052 0x209441582cb0592 0xce63c28767178e 0x3bc3aa800f02fe) (w 0x1600280a10ed2 0xff41358201030d 0x207c22686c901be 0x1d6c230856f15de)) (q (w 0xa424387570ec6 0x16a426980050642 0x3bc3aa853f0a82 0x3c3f7817f0ece) (w 0x2bfc3ad41038206 0x1d8c2b7844d002a 0xc8401484870eae 0x3c29f8541000a))) (q (q (w 0x1714164817f0ece 0x3c07787550206 0x5fc05087691796 0x1d9c09c8824800b) (w 0xb24165800f02fe 0x16a4002882b13a2 0x1d9c00780ef0eaa 0x5fc19c84a102fe)) (q (w 0x3bc3aa80a10ed2 0xeb459b4005801e 0x5647b87d0801f 0xe041ee83a5012d) (w 0x22c03a80a3013a 0x2760aa80048053 0x12050c0d50e85 0x13e43d340d58fa2)))) (q (q (q (w 0x40e568800481df 0x1c3209cc373110d 0x1c643e8800505ea 0x273a0bfc2af0222) (w 0x273a100c46d08ee 0x12a4256844f079e 0xc9c45942f58c8a 0x114442583ee8673)) (q (w 0x9ac16482a686e7 0x21b413e426b8b62 0xe065f08bf284fb 0x10ca1d2c1391075) (w 0x49403043ad81a2 0xede07a8432824b 0xbe21eec4db10fd 0x21bc11742f985c2))) (q (q (w 0xb2c1138545035a 0x11de119895088db 0x262a24ec975045d 0x89455c44a18566) (w 0x128e1328803052a 0x230c15d84491179 0x181e2c488c28beb 0x12305c2bb1631)) (q (w 0x15414d42d185a2 0x289441d405580ae 0x19f610282788cd7 0x1582354c2b91632) (w 0xad40a088730eda 0x11242d48859057a 0x1fbc4a988588283 0x1b262228b228ac3))))) (q (q (q (q (w 0x1fd20c0c0c70301 0x1baa36dc275017e 0x16343c046e9942a 0xb6448d46ef88ba) (w 0x125c22486c08e13 0x1d0622b8bec8e77 0x4b23aac2bb13dd 0xca420443b7876e)) (q (w 0x2d4c065475781da 0x19ae46b866a8eb7 0x56a3aeca830de1 0x1554546475f82e2) (w 0x217421882a68aab 0x1f8a218c39d0cca 0x219a3b0c829150a 0x16ce28f85b316ea))) (q (q (w 0x28c04f820f0111 0x7400c8048813f 0x83e42086f08093 0x19ca3b1c53f1605) (w 0x11f4567476782ea 0x10ec05a830c88fb 0x112437840b594ba 0x2d605a83ee8877)) (q (w 0x574091807112c1 0x1dae12289c48ed3 0x1bca3c2c63117d1 0x2d6c2dd478d8576) (w 0xf1446a47a38572 0x9461288a0e8fc7 0x1a9a3b0c7610009 0x124c0ae8163142e)))) (q (q (q (w 0x176c46787ef058e 0x1644224858d0ea6 0x2bda3fdc6e70e8a 0x5d423782131812) (w 0x1fec2ed84190fff 0xc9c2788b1a8ff7 0x1d2429c85930e7a 0x1d3c2c687530b1e)) (q (w 0x21439148198ff6 0xf440a480b31037 0x52625484ad086e 0x20a621b8be507dd) (w 0x251441484790291 0x169c28588190d8e 0x1d3c2c7841908de 0x5260ba85dd0ff6))) (q (q (w 0x5260a485910e85 0x30c240cc9910ad5 0x1b9a416c51f0a4a 0x1d3c20e86c71082) (w 0x20be0a487450ff6 0x2882418c8530009 0x1b1c3538a230e2a 0x1d14373816102c6)) (q (w 0x58e0ae882f0292 0x1fec3a78b170e85 0x16443a981490e8a 0x1b0a0a4c58d02c6) (w 0x14a433041638622 0x3242ad85e90fea 0x16fc2c085ab0182 0xaec1d885bd0e1a))))))))) (q (q (q (q (q (q (q (q (w 0x16043f640c184ca 0x112415d80c10b7a 0x16f41c888da8ab7 0x2a721c8c2bb0182) (w 0x270435347ed81fe 0x115453587d113aa 0x142ea82e10e0a 0x1f4639f874b0ab6)) (q (w 0x1f44249815d02a9 0x1d2c39f855b000a 0x1d220aac4490e0a 0x1d0c0aa855b8b2a) (w 0xf14039855a82ab 0x1d3c4208a371382 0x5243a8874302aa 0x120aac7530b2e))) (q (q (w 0x265c51e455b909e 0x5560aa86e68fa3 0x1cf23fdc9490009 0x5563a981550b32) (w 0x20be03780c7023d 0x12b2423cb9705fd 0x1d142eb8473081e 0x1d1a239c75302aa)) (q (w 0x15a4286851f0f8e 0x10dc1f58a370aaa 0x157c25684ab08a2 0x11ec3a943eb8ea2) (w 0x2002286c1550e8a 0xfac3a4824110ee 0x28dc085898d0aaa 0x173c21e84370a6e)))) (q (q (q (w 0x175c39f850d0956 0x1d0c373855f0ea6 0x1d440aa874508e6 0x42e3a982e10292) (w 0x175c2e78537108d 0x42c24c83b50ea6 0x5243a8855f146e 0x1d4c17081550e8a)) (q (w 0x26ec21b881687d7 0x5543a285d705c2 0x5d43a983eb0216 0x1cba085c1550e8a) (w 0x10dc3a484ab064e 0x11ec1708483029a 0x1d3c3a985d702ea 0x1d1420787430216))) (q (q (w 0x55440986c7113a 0xfae2ca8a2a829b 0xd72239c5950ea5 0x1cf416d8a8f086e) (w 0x11cc3a48327180e 0x1d0c36383eb029a 0x5243a8840f1026 0x1d4c0aa87450bae)) (q (w 0x175c3ff810b0e9e 0x1d3c3a981550e8a 0x2b7c454410b8216 0x42c4fa8748829b) (w 0xb2c22641558e9e 0x20ac5d989d108c6 0xd762d48a4f104a 0x1a021f5c59b1455))))) (q (q (q (q (w 0x1bc035833f0e66 0x104c0b78a2e88e7 0x1cdc11c44838e2a 0x126622d88608473) (w 0x25c2286ca1d0259 0x40459a45558e6e 0x1cf436387150836 0x6ac49e87488e2b)) (q (w 0x13ec085829b0b3a 0xb643e3c1490ea2 0x200606f80e90e7a 0x15bc2048733097d) (w 0x1cce2a08818897f 0xacc13389830db5 0x4da409c5a911ae 0x9a405f80b11186))) (q (q (w 0x17a4308846107f6 0x204c31986370d1a 0x235c25f833f0e66 0xe84544806b0b52) (w 0x13cc62b40b189f6 0xefc1a54137864e 0xaec41846118272 0x6660cc80048d1b)) (q (w 0x1213fc27f0009 0xa0400242838506 0xb0616080048503 0x12161c2c30009) (w 0xa1400240d981b2 0x37613780dc850b 0x12069c0d30009 0x67400240db81b6)))) (q (q (q (w 0x9be13782c4833b 0x120cfc19f0009 0x276400241a7834e 0x205e51d8004858b) (w 0x1240cc9e90009 0x1c1c002484790be 0x1c2e38580048e0f 0x12388c7110009)) (q (w 0x49c002422b8456 0x33e0678004824f 0x12425c9eb0009 0x20e4002484f9336) (w 0x214e47980049073 0x122e9c5d30009 0x1a1c00241a5834a 0x217e60f80048d0f))) (q (q (w 0x12430c9f30009 0xb5c002483d907a 0x86010800485af 0x1224dc49b0009) (w 0x1c6c002486b9262 0x21b652c80048e37 0x1200ac0150009 0x1044002427d84fa)) (q (w 0x203640680048823 0x2e4a002c4e30009 0xe7440844e38cbe 0x22062d485c90fde) (w 0x221e1ca81f30691 0x1d0a28cc0710a31 0x11543f782c710aa 0x1b440bd841b05ea)))))) (q (q (q (q (q (w 0x16643d986b10a32 0x1eca445c3db0bbe 0x12bc100843d10b2 0x177c0bd841b05ea) (w 0x17443487b2895f 0x12ac28e84550402 0x1ac421e85bb02fa 0x230c28c88bf0b06)) (q (w 0x222c25786d105aa 0x12be37882bb0bbe 0x14dc41280a10f65 0x1474255805d08aa) (w 0x160c35885bb02fa 0x177c36888c30a32 0x84a02ec6f10576 0xf5402e817b0836))) (q (q (w 0x1763d784af08a2 0x13cc050c59d0f51 0x12c45798282895f 0x1408d87a70176) (w 0x2a6c0da843d01be 0xe7c15780d510b2 0x174c3d987a905c6 0x1c43a185990b3a)) (q (w 0x5ec0be86d10d62 0x12bc02e885302ba 0x163d785df0e32 0xbfc18082dd02fd) (w 0x143b885df02ea 0x1eca02ec7af04be 0xb1c22a82010fde 0x106c42a821305ea)))) (q (q (q (w 0x6d63d785df02f6 0x1d0c0da805d0da1 0x51e0a3812080bb 0x4b414d805f06bd) (w 0x6d637d86f080bf 0x1e9400285390141 0xa744c88a34800b 0x2c64572856913fa)) (q (w 0x16a44e888251056 0x34402986928143 0x10d45b3815b1222 0xb1c22a841b01fa) (w 0x2124002882b104a 0x162cc87b30f4a 0x1600285930f61 0x106c38d872d07e1))) (q (q (w 0x80620d83f080a7 0x16fc2d5852509c5 0x80421e83b10b7a 0x12d40438049071e) (w 0x157c20d87830f56 0x994139802b0176 0x121c00287710e1a 0x106c2d987a6810f)) (q (w 0x143b8870d0176 0x21e3688087090e 0xf44049824d0061 0x2184228808517ca) (w 0x1a4c40682c50456 0x26cc0968a2d024a 0x21c06c883101aa 0x106c24388490e32))))) (q (q (q (q (w 0x113c02940318da2 0x1b4400287710062 0x11240604031890e 0x116c1c8849080a7) (w 0x11242de851700a6 0x14e15d8287016e 0x130a042c37d01a9 0x21ec3f240878bbe)) (q (w 0x30606b88cc8127 0x1022092c44b10b1 0x1714100c95d14a6 0xd72109c0e903da) (w 0x2724415422b959a 0x198c33c8464849b 0xb8e2c585cb085a 0x44c2f487f30cc1))) (q (q (w 0x136c44242f5818e 0xf1c358437d8642 0x44454f438f892e 0xe463d887970f62) (w 0x2bc3d385051629 0x163c3d483910f5e 0x24521c8c7b1106e 0x1694404812d01a2)) (q (w 0x8c21cfc7b10722 0x201407d8915007a 0x164c2c7839f01ea 0x1ec41c885a30b4a) (w 0x201201ec74302da 0x147c55587a70b86 0x93c2df86b10f52 0xc43d284491382)))) (q (q (q (w 0x35438686f10176 0x4443c18719055e 0x8b44384231807a 0x2704378424f8452) (w 0x175c12e87a50d62 0x1ebc11882fb05ee 0x8c63d982e10aee 0xbdc2eb826f024d)) (q (w 0x79c0f8824905fe 0x13ec3d982e10462 0xb8401e85770f5e 0x1d0a118c7430f66) (w 0x1d0a1c8c0d90e22 0x1ebc0b682e10aee 0xac415b8b3a873f 0x99413a811d0ed2))) (q (q (w 0x57411982d502ba 0x1dc436887830f56 0xac40bf82fc8563 0x5fe368877105c2) (w 0x1c640bf80d505f1 0x6b43d7825f0baa 0x14dc1cf87710cde 0x1ebc2a687a90aa6)) (q (w 0x1b4446186f082ff 0x7e2158c77104ca 0x1e9c158810303ea 0x1c642a6855302fe) (w 0x273a081c7af073e 0xdfc0bfc9bb08fe 0x5fa0fac5cf0af6 0x97c615417f87b2))))))) (q (q (q (q (q (q (w 0x4844a886908563 0x27fc19d83410612 0x12c43b28703005e 0x1dc42e0878309f2) (w 0x1ac40bf85790a3a 0x115424a87af04b2 0x140c3d3417f8b9e 0x14043d482b102fe)) (q (w 0x1743d282e103ea 0x1ebc2ea825f0206 0x40e3a1839f0da2 0x40a0bfc5f50de1) (w 0x16343d841038b32 0x5d434341038206 0x9d42c185ba83eb 0xac615d86ea84b3))) (q (q (w 0x24cc43f85590c19 0xade063845d01d2 0x100a0a9c76d02a5 0x116c29d832d11da) (w 0xcee22e882685f3 0x1d3a1a0c45d0281 0x21ac0fa8a390f8e 0x24aa16bc70505ae)) (q (w 0x8040f684630ba2 0x279c3a4874f09fa 0xb5c39e80e9026e 0x2c642d485bd06ee) (w 0x1d1c39f874b0216 0xb4439e437f8e8a 0x146460180e902ea 0xe7e2ef87050d4e)))) (q (q (q (w 0xe7c131817d05fd 0x42c2ef87ef058e 0x1ffa131ca150e8a 0x1b1c20d84038bbe) (w 0x502131c6e704c6 0x42c13187451506 0x506373873f0e96 0x3fc24189ed100d)) (q (w 0x20fa131c40f08ea 0x10b608e82ab02ba 0xfe1ea840f007d 0x1b1c60180870d4d) (w 0x37c373840f04c6 0x10dc01f8af6810f 0x10b201fc475010e 0xfc227846b05de))) (q (q (w 0x98c363840f01be 0x21e1da8a70807f 0xc441a38343113a 0x131c2b942ef87de) (w 0xabc40b82850bbe 0x21cc42c88c50a3a 0xf3c09583330dce 0x1cf4177843d086e)) (q (w 0x103c20683210b3e 0x1d4c13186c707d6 0xfe23a803f0b2e 0xfbc05a83110075) (w 0x12241da83d70092 0x1c1408e82ab02ba 0x11d405d8437081e 0xd0c04386a68077))))) (q (q (q (q (w 0xc841f78311148a 0x11d401d80df081a 0xfac21b874f081e 0xfc401f82630d8e) (w 0x1e4201dc40f086e 0xb1c31280910476 0x42c0be81550b82 0x21e1e884710e0a)) (q (w 0xc4418e8a450d4e 0x42c45487470bd6 0x1b1c1f583f1087a 0x166c01f874f04c6) (w 0x1b9a05ac40f0076 0x4ae3538c0102be 0x21c04880330071 0x5d409583b307a2))) (q (q (w 0xfc13186c70176 0x2d401d840f0b36 0x37c16c86248067 0x19c49c811f0e7a) (w 0x11e404884a70072 0xf44019874302e6 0x23404f40398176 0xd7c0bc80d700ea)) (q (w 0xd5c38280390d8e 0x5e4099803987a2 0xec03d850c8077 0x7da01cc1790072) (w 0x15041b5852d00a2 0xb5c39e813706ba 0x81c15d85250e8e 0x21cc42c874f111a)))) (q (q (q (w 0x263408585df0b52 0x11e45e884ad087a 0xe436386e702e6 0x121c39f874b07a2) (w 0x1d3a01cc0330e86 0x1a9c1cf8c031002 0x1b9c01987430077 0x177c4838140807f)) (q (w 0x1d60198743079e 0x17a03dc2af0d19 0x30439e8a1d05b2 0x216458c843d13ce) (w 0x1d3c37d874700f6 0x1b1c085817b00ea 0x1c143a586e7007e 0xe401987430e7e))) (q (q (w 0xe42018a368073 0x17143d68ab28073 0x1cf41ae860d06d6 0xfbc1938bdb05ae) (w 0x1ac05884bf01b6 0x1d2c400811f00de 0xe421b84870e7e 0x28dc3a787330742)) (q (w 0x1d0c08585a90806 0xfe05d83b50066 0x1c5406c85510dcd 0xf840be803f0d8e) (w 0xfe05d84030072 0xdec01c843707dd 0xe421b83f1007e 0x1d2c37d86e6807f)))))) (q (q (q (q (q (w 0x100c3a7810b0e7e 0x17c414874680bf 0x31a202fc03906b6 0x17c024803f02f6) (w 0x31a203ac4030072 0x1d4363803b02fa 0x1240198743007e 0x1b9c201803900be)) (q (w 0xefc23981208073 0x186c3cd856d02d2 0x18ac0ff8527057a 0x15041b581b303ee) (w 0xa7c09b83a106ba 0x177c3ed403f81d2 0x1d2c01f874f0093 0xabc243873f0e0a))) (q (q (w 0xcc3a1873d02ea 0xe420d86c70216 0x1c140248a36807f 0x81c2b2404982ea) (w 0x2bbc23084631392 0xfc19487570ade 0x1cfc3a5873d0092 0xe420d86c7090e)) (q (w 0xabc08580330e86 0xb5c0d38256807f 0xb64373803b0576 0x106c3638705007e) (w 0xabc01987430072 0x101407482cc807f 0x21740d183e30c9a 0x20045f6844c8093)))) (q (q (q (w 0x1cfc08588250092 0x17e19383230e96 0xec3a783db11b1 0x11542e88adf089a) (w 0xddc0ba843d00be 0xfc58c85a90b7a 0x121c20d86c70216 0xe4191874b0e7e)) (q (w 0x1d3a02fc0330e86 0x61c461851f10a6 0x1d2c2e883fb15be 0xddc243873f0e0a) (w 0x1d608585a90b7a 0xb4434a867104e9 0x1c143a783a90bbe 0x1ee08584870e7e))) (q (q (w 0x1ec409898306fd 0xb24151873d00ea 0x16f41bb817503be 0x42c01f8b190b52) (w 0x1cfc243841b0d8e 0x1d0c19483270646 0x47a03ac0390066 0x1ccc1bf833f018a)) (q (w 0x106c36384fb1306 0x174456f840103ba 0x121c191874b0b5a 0x2c642d485bd06ee) (w 0x1d0c01c810b007e 0x1a8a03dc73f0066 0x1ec3a785df07b6 0x11542e88adf0076))))) (q (q (q (q (w 0xc8c03a805f0b5a 0x16a42de837702ea 0x1b1c085803f1632 0xcc3a180390836) (w 0x17e3a5873f090e 0x12ac56f83db0075 0x1cfc3a5845508c6 0x177c21e810b090e)) (q (w 0x2b7c303837e8077 0xe844c18527080e 0x121c39f874b1002 0x2c641bb841b0d8e) (w 0x16a401f85bd18fe 0xcc3a180390216 0x1d3c01d814080eb 0x5d402f8c7f00ea))) (q (q (w 0x2c642d485bd06ee 0x106c363810b007e 0x17e01987430072 0xdfc31b83291025) (w 0x260c293854100ea 0x118c01d865f0e9e 0x17c3f785c90ba2 0x2c642de837702ea)) (q (w 0x1b1c08585a9007e 0xcc3a180390836 0xce39f874b090e 0x117447181410e9d) (w 0x1b9c01987450216 0xee22c8a0a8073 0x42a01fc24f0b91 0x17e01987451196)))) (q (q (q (w 0x1d0c20980d90fd9 0x17a201cc05f0072 0x258c020897112b2 0x2784103873d1392) (w 0x21cc2de83df1486 0x58450a8965182a 0x170439f874b0892 0x1d14373810b0b52)) (q (w 0xce01c86c70066 0xce01981490ea1 0x2f8a01cc3db1891 0x87c3dd405f878a) (w 0x56a03ac5390e66 0x134401407b801e 0xf4c330408790e2 0x246103813a811b))) (q (q (w 0x1ec204fc2490065 0x2e9c01940b1923e 0x1abc2c7893e816b 0x42e02e87b08183) (w 0x248a095c19d0509 0x5ac014413b87ca 0x5065be80328053 0x1e7a01fc2cb007d)) (q (w 0x526019807d00ee 0xca0aac6fb0d81 0x118c1cd416b8e22 0xca0b9c3950a86) (w 0x14c401941798336 0x66e2818032830f 0x16f20d1c56f13bd 0x20e401941a7915e)))))))) (q (q (q (q (q (q (w 0x6f60de80328367 0x3240a1826b0011 0x146c01f870d10c6 0x32615d85a910b2) (w 0x50e165851b1819 0x26fa0eeca250c6d 0x204019423b8796 0x1bc4a881a88103)) (q (w 0x926091811d182a 0xca12bc9370af1 0x49c01942638a02 0x6760ce8032824f) (w 0x1a0a0edc1db0065 0x13e434d80330042 0x8621984e709e6 0xca151c1990065))) (q (q (w 0x141401942ab80f2 0x6fe0df803285a3 0x1c920cfc19f0065 0x2704352413f827e) (w 0x1e421942d7803e 0x7460e8803285df 0x20ca0dcc1b90065 0xb4c44c8433055a)) (q (w 0x6240cc812b0c96 0x49a095c033050a 0xa140c4812b03ea 0x212c03082ee8257) (w 0xcc2ef89b30836 0x6240e487de80c3 0x1c3c06a41998586 0x322c16941c98316)))) (q (q (q (w 0x6640e481cf05fe 0x1840bd82c30266 0x18620d812b0066 0x11242df83bb12ad) (w 0x18603081268257 0x49e29c83270815 0xca0cccb7f0065 0x36403041c98f2e)) (q (w 0x73e545803280c3 0x2e0a156c5910079 0x34406b843300f2 0x28b41db42ef883a) (w 0x107408888f1030a 0x61422e82ac830b 0x28642af85a105de 0x69e0d3870c855b))) (q (q (w 0x182156c2ad0065 0x163c15686f71506 0x6145be83ac85df 0x6160bd841d128a) (w 0x10ca060cc730181 0x107c04b83d11036 0x61428580c108f2 0x29a42ee894508de)) (q (w 0xab417787b702f6 0x10742d0858f0abe 0x30620e81c8812f 0x2e3435d88e10df9) (w 0x164401e845d083a 0x10740e480970b42 0x177405a89d6830b 0x1ef420e817b128a))))) (q (q (q (q (w 0x2d604b80c1030a 0x1ef405a814117f1 0x107404b81850182 0x16344688132812f) (w 0x2d60b68097083a 0x1fc3428b950515 0x163401980b500f2 0xca03cc097083a)) (q (w 0xa744e3409783ae 0x306240847c816b 0x25f20a0c39d0cc9 0xac62e41858a4a) (w 0x1ea2145c08703af 0x13ec3ea429d8b1e 0x20409442ad89e2 0xcce422803285df))) (q (q (w 0xca0ddc1bb0065 0x4e43b2435d96ae 0x1b0c3eb435f8a52 0xda21bfc7e70f9a) (w 0x8221b4c46b08e2 0xbac25286a5076a 0x14742dc843d0bbe 0xc441b4840f1906)) (q (w 0xc6c21985a9061a 0x1e7c34d84f30d0a 0x8262cb859b0b22 0xc34104859b027d) (w 0x1d9a104c4330336 0xc7c20784330bbe 0x141c2b942098412 0x163c2ec855d0066)))) (q (q (q (w 0xbae18681ef0866 0x11542ef81750131 0x14040f68201058e 0x3a409b810f0e4a) (w 0x1a640f784330222 0x106c50f40998d26 0x43e24386c511e2 0x1e7c08780990065)) (q (w 0xe0c1ad835705d6 0xc34104838506f6 0xca04cc5c10866 0x266219809916ba) (w 0xdec04c82df0e71 0x10ca04cc30d0706 0x186c0b4410f8336 0xc340c5803283df))) (q (q (w 0x26418f810f821e 0x8262fa801e8133 0xd54070802b0be5 0xee01d81210246) (w 0xec247848d0ac1 0x19c1a3834b0656 0x1a643428171014a 0xc0c33f859f0b2e)) (q (w 0x2f6c4d38529168a 0xc7c1c384b11402 0xc444fc86a504c2 0x26436786830d36) (w 0x2f0c0f484330066 0x1cd201dc693061a 0xc34349803b0b22 0x7a628380328077)))))) (q (q (q (q (q (w 0xcc09f85010315 0xc34219803b0317 0xc340c584328077 0x1a145c8869885bf) (w 0x1c942ca85010b3a 0x2940338347064e 0xcc12f830d02e2 0x1a941c38bdb0866)) (q (w 0x1b3c16f831113f2 0xbae01d831f0132 0x2efc18fc4ed0d35 0x163c18f43578d06) (w 0x1e2218fc2eb0d06 0xc7c3cf8bbd1722 0xb7c17584e706ae 0x264367830d0076))) (q (q (w 0x266062801e8077 0x62a01dc10f0075 0x11d4060410f8222 0x62e2748c208183) (w 0x94216fc5130a95 0x144434442518022 0xc362a28c6a85d7 0x272a18fc51310b9)) (q (w 0x15043b143578a22 0x16e2fa805a86b7 0x52184c4eb0611 0xcb40b9401585e6) (w 0xbce292856282e7 0x205218ac4f30629 0xd3c1d1432d89f2 0x94e129803286d3)))) (q (q (q (w 0xca12ac2550065 0x97c019425d84ba 0xdee27f803284bf 0xca130c2610065) (w 0x72c019424b8496 0x1fe03f80328397 0xca03ec07d0065 0x71c019407780ee)) (q (w 0x6de0db8032838f 0xca0d0c1a10065 0x74c01941c5838a 0xce0ec803283a7) (w 0x1dba0ecc5130861 0x67c26743838a26 0xe6e3aa801e870f 0x133a0a8c54502a1))) (q (q (w 0x114c42f439f8336 0xb5e0b882d68747 0x97c15782d305ee 0x1b3c219868510b2) (w 0x10cc2ad82a30baa 0x62636781890076 0x167c34982e71275 0x17a44c6863285cf)) (q (w 0x6440eb80a90892 0xeb6431870d0326 0x104c41d8b751401 0x162c44486930b56) (w 0x27ec33f83031246 0x17ea1d9c4f30962 0xede056889b0892 0x19fc18183ad0765))))) (q (q (q (w 0x64c1db80bb0322 0x994055870d10c6 0xeb608884f30962 0x23041d6824f1709) (w 0x1b3c27982e70d32 0xd6401d83a30962 0xaa413742e786ca 0x5ec2ef830105fe)) (q (w 0x9bc1cd86ce84df 0x13240bc851d04be 0xec219819b073e 0xb9c2ca869a82f3) (w 0x1a14541801e8553 0x121c0bc86830552 0xaa612f843282f3 0xfc225831503b1))) (w 0x16a442c87ef1056 0xb8434c868504ca 0xaec059830305b2 0x1d9858e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,963870935839670358),(4,32040223829836485148057604),(5,17047003262),(7,15436669071),(9,119860593524869),(10,77681158607043987395117108),(12,119860593524871),(14,119860593524883),(15,80273342496796),(16,5387052824449145184308),(20,8855446058464407855239),(24,68009973068750377034678296),(25,127555161342088),(26,11953958589105315053572),(28,9445818456959444811921),(29,108311694327940),(30,117658012811350),(31,572024226576769071),(32,30238717452295),(35,47832446869511),(36,95042914215101602865291598805677765901195661822771225),(41,436896996302168093),(42,104465886683271),(44,123709488218265),(45,4685950429615349800985),(46,1013427572023623766),(47,544997684701659233),(48,1253428),(49,999917878961823879),(50,7305658333200229924999),(52,508963937195270151),(57,31435871731116694447521808),(58,4685981958661636489263),(59,9731907719),(60,2039961),(61,8486502182437828952214),(62,9731907717),(63,10268778629),(64,10268844169),(66,7674764372901878702132),(67,34088551882759),(70,65799361959462409428094531511872159810),(72,468429891147636781),(73,9150665990447714500640),(75,127554490237064),(76,5387052824444581126165),(78,1148550407003570228),(79,1450159),(80,38387564232380474408632386),(83,508963938873499696),(85,3837386691972967055367),(87,9445453611506242216037),(88,9150548896857805537302),(89,80273342496881),(90,69826370838587),(91,1491011),(92,53331682893849),(96,122609976574048),(100,4685950431262000193565),(103,7969961801733610037300),(105,10000425012),(106,103915527094324),(108,10268876852),(109,10000310324),(110,684629066775560245),(113,15089828501747556081668),(114,30238247649287),(119,1026938370905677910),(124,279807698249713506401535770640),(129,140202094755926),(130,548888),(133,1117016417008222294),(135,16174571673),(146,69824156237853),(147,6752080350259759079511),(149,34155733464313029330321437),(151,1144032512986611838),(155,4686017986907825692697),(156,8187912261),(157,56630687481875),(158,972865490711134355),(159,15436374040),(160,33854018585813373099032620),(161,14905541226988338339893),(163,4685603612856791769096),(164,1116972981668618360),(166,21103786607844569368731959791373008924),(167,1153061707440439407),(168,4686022491058282971183),(169,2576168106353267295535843028475958),(170,376372159802149398922129850392),(171,53327991848977),(172,508963388580823108),(177,108309479481445),(181,15369142324),(185,69825901289551),(187,1012666085185398941849200246788),(188,401138819528116293082393878581),(191,963823652343029785),(192,2150158270771006118239077379776518),(193,4685936918815998140441),(194,4685981958661636489293),(195,16175112365),(196,77681748794759158212624436),(197,508963389520404559),(202,3959857188),(203,1315106069726666756),(204,136905372737689),(205,16175145189),(206,11074052148),(207,15369281588),(208,15369281669),(209,1002769819127108958464948879426),(210,127558717841460),(211,972844593748303925),(212,980486898419940576772554489885),(216,32038674285319895036256262),(217,15369470004),(218,529876724673536553009621418050),(219,11745419399),(220,15503581351),(221,12282290311),(222,15503646887),(223,15503515783),(224,1035927981531652233),(225,572024229798355023),(226,11208532105),(227,15637733513),(228,16712081624),(229,15637815461),(230,53332421533776),(231,140754603090073),(232,96768164659336),(233,127555161342116),(234,20856405592772658254225414),(235,1365185175439756402694),(236,3874301753292825824523119438954525),(237,127555161325704),(238,14905455658594747138092),(242,1806001728584532012),(244,16712081641),(245,441403896880578610),(246,70126220505415531538866201),(247,1824010627858006032),(249,8523472967),(250,132506251968564),(251,32040297616812779986280454),(252,102266259734690),(254,38387859393796452441759781),(256,70126220505419381507285014),(260,5387052824447534145561),(261,262472608247911428357827690528),(262,105016045478050),(263,963832449174519833),(264,140752589291685),(265,70126220505428727356121113),(267,112162870763652),(268,131957301805245),(269,16108069005),(271,508963937866604583),(275,30239925592079),(277,314470926191651838055609286711),(280,7895927123609163317303),(281,247727118711201797),(284,2150190460839210879395576554921993),(285,508960090381066257),(286,131957436235919),(290,14499438108649850052614),(292,2576128492270976988047640312881172),(293,16174686383),(294,2576138398512259912545276376047660),(295,61026586763311),(296,72845455315073572302602373),(297,1450157),(298,16174686381),(299,633898146602546530435076145214),(300,59377654865940),(301,14647012049694654382098),(302,1450129),(303,1974449),(304,16174686353),(305,16175145191),(309,571990141984759834),(311,8892344050212729462837),(317,29139474292761),(318,8560320693825529217076),(319,12617809972),(320,12617678900),(321,11007066164),(322,103365100077108),(324,4501446951832817950759),(325,153521189556928375632842383381),(331,468430991934496847),(332,218259904036963),(334,136903559790678),(335,33539064520726),(336,3984911079677370925084),(337,11611185204),(338,125908578107525),(340,97316578050180),(341,10268778631),(342,136354877808745),(344,100059652210741),(347,38386973832958183657906197),(351,32038784983802034472189980),(352,12685107252),(353,12684992564),(354,125358822285364),(360,16712016101),(361,12819202210),(362,963853888912793621),(363,725159813349146721),(367,38085258954455229361668140),(369,2576168106655572519401396382351378),(373,33853944789819433645621292),(375,720660063086346385),(377,1459228408990449713),(378,1182071540700742911100902374766373612128714758),(380,4169432591650964299855),(385,80273342496835),(386,1010193228048634083570570797104),(388,906210194384832747672766627910),(390,4685941425715099918383),(391,896305396087570564),(394,38387859384786503334289452),(396,1459221259950268420),(399,277332120254960645426268094510),(406,66527232106504),(407,463918594066161671),(408,98531291680774055686422596),(409,104465886994582),(411,572019281996062817),(412,463918594066268185),(413,572017632325853206),(414,38085074302354262623354902),(416,38387305919405099762221085),(426,15053020595190753755202),(427,277331515718263861816842534956),(428,923326993851793540),(429,38387564236884622717763642),(430,12752183431),(431,549505681905721421),(432,123709488152729),(433,1765480327390117934),(434,986377388634980484),(435,6752080354657738432599),(436,314470623812604960263304093740),(437,4685972942113311342617),(438,126458266435638),(439,57180846399558),(441,1153045214162165920),(442,504463087085592613),(444,2555860939762476901350322098241602),(445,15638257893),(446,549710667369567939914004676663),(447,9372026979814160187460),(448,232759023551595153349777989636),(449,171520924371698959144977180292695021789202),(451,127558718357556),(452,391843405828792327),(454,5839020087),(455,7895855035226518110240),(456,1031441972680376372),(458,8523489359),(459,468430990793498671),(464,69826572378191),(466,2474716442137541236529160457142316),(467,88859885128365020432351286),(468,110621398517234025747955790),(469,21442624430087),(471,14647012061239526465542),(472,50581092057133),(481,4169459613798752854093),(486,2271892347914856037619194541916176),(489,4686022491057880162372),(494,314470321470447071964445335577),(500,1751949738842415122),(502,968354193227153462),(506,9408852909568586088601),(520,103365100068916),(522,1892419),(532,7248248891),(533,262472305979617089645590052891),(535,69825498636335),(537,131951194325124),(540,835651),(541,117654254493782),(544,1260136399559208892119734373530681077569470468),(547,508960089374457885),(550,21103786607843057990042468324678778926),(564,262472003711304727738079264828),(566,4685941425712012869679),(567,1153045214363582624),(571,119988322814696793961603095),(578,1801492083522560018),(588,53332153065504),(589,81922609283096),(590,38387453335714109019439118),(591,4685887360526050508828),(592,6174498869),(593,17614360195764928077464281604348329988),(601,213861857525859),(603,4021845122763840700453),(605,9445818456959042117777),(608,572014334059495469),(616,74962256316238360682725509),(647,131948576833633),(652,29139004497937),(653,69822679785517),(656,34156065568772145859969028),(657,10847144912743133528070),(665,7248552027),(666,77380144857964065150337196),(675,13503521126143398363182),(676,13503584177088541343790),(680,30240126771220),(682,14647178713120188342281),(685,882779200753999924),(688,792721503871025244),(695,69825968316486),(726,8523595823),(727,122408425204430165802319938),(730,67625804152854),(731,3763527634444456501268),(742,572019281593229374),(744,6376087612),(753,1751936540138848260),(754,103366375375008),(755,1769950938648330244),(756,1787965337157812228),(758,1751958533056086060),(759,1823994134176776196),(760,3318039),(761,1842008532686258180),(762,53329870954521),(763,77380660763244850986803225),(764,9445746345482021298277),(765,1033125766064871882756),(766,3252501),(768,3186967),(770,3252503),(772,6510190624),(773,69826236555293),(776,549501283926122504),(777,3350811),(781,3318049),(783,3219749),(784,3252517),(788,3252519),(790,3350823),(791,1769972931565568044),(792,14352044320389790793794),(793,1783483730447679532),(794,14499618272979467206722),(795,1819512527466643500),(796,1842030525603495980),(799,3285297),(800,3350833),(801,468430991934283783),(802,9445818456959042035872),(807,50582702825532),(809,3252549),(810,3318085),(813,3252551),(814,14794766178158820032578),(815,14942340130748496445506),(816,14610298737421724516418),(817,1787978535861379090),(818,33854018585804027250196524),(819,1837518131762454546),(820,468427692728123400),(821,20273019115432268041168146584536784942),(822,544992186539229222),(825,9445746394417134674080),(826,3318111),(830,490925348289355796),(831,80273342496875),(832,17946728093939495054625374286634860548),(833,1026900988382969956),(834,1143994578694602878),(837,53332153065494),(841,963850593599782998),(844,819735405523927094),(845,1035908187637710950),(846,684627416702812184),(850,657604719426961424),(852,69822545502228),(854,1080933736537448515),(860,4169432579004164341805),(868,314470321470447075263718572076),(870,29139474259987),(871,1008886589873487968),(877,247607957346947703477348016134),(881,572019281996062790),(882,968354193227153510),(884,819708464804053017),(887,9187298257172228137014),(893,38387859393795352796086301),(899,1153046855643725840),(900,12282282119),(901,1153053453518798864),(902,32989040254996),(905,968354193227153534),(907,57181383041069),(910,572019282062991408),(911,57181383303245),(912,123709823836356),(913,972865490711109768),(915,14942159953224739758086),(916,454892702778163205),(917,6752080345311889596503),(919,114905944997896),(920,1002751381126467643290396286982),(921,4686022496006152257583),(923,56630687506451),(925,684600475043233816),(928,53332421566486),(934,60480052568151),(938,59380137893917),(939,51682885427207),(940,1013431976379072662),(941,5963711797206095015907479890599940),(942,963840145755914293),(943,999903580948406414),(944,9445881472715450359860),(946,544994935452770372),(949,2068969204282341653205597420691462),(950,67076719624269),(957,15089733919008555704326),(962,262473514794756239832709087236),(966,123151745261621),(969,468430992672546863),(970,1026920778719633462),(973,544997684566949905),(975,1116972980930379896),(977,67073766473773),(982,47832917008403),(1000,34155991687203214269472790),(1007,1153045211477541026),(1009,617055278336843846),(1013,56631157776466),(1014,118761685459092),(1015,8523595838),(1016,110621398472192531379150926),(1018,247607957346947703477347958790),(1019,391843406298685460),(1020,572024230469492798),(1021,12617556020),(1022,508960090381574231),(1025,34088551882774),(1026,84122774044758),(1028,118757524684936),(1029,495453140528439366),(1031,136350247354464),(1032,262472306053458114634320543810),(1033,38387564034195149212033030),(1036,81922609283100),(1038,62129185398829),(1039,391851654649405462),(1040,12818825270),(1041,66527634972742),(1042,8523726942),(1043,572017632124526614),(1045,8523726910),(1046,11953999126452046004294),(1047,29138736037893),(1050,30240126828564),(1053,262470492037476332793191841836),(1054,12617670708),(1056,62128916766745),(1057,140202833264782),(1059,140748361179188),(1060,963858841211764822),(1062,257522661627167861782427672585),(1063,896305396288897076),(1064,69825498669118),(1067,67076719288349),(1068,8523579452),(1069,69825901322327),(1073,32989040255012),(1074,11990861078954968186946),(1075,508963939275997220),(1077,15369019444),(1078,11007107124),(1079,468430989786751023),(1080,34088551882790),(1081,8523710556),(1082,62128917299232),(1083,1153025970023956541),(1084,1080989267109191734),(1085,62128917282848),(1086,9187487474884346937497),(1087,4685909891719534927897),(1088,314468810054886610900305330238),(1089,495453140528414807),(1091,69825968332808),(1096,127558718095429),(1097,508963939007643716),(1101,6174695484),(1103,69825297104947),(1104,122406174350330066272141318),(1105,391858252256043033),(1106,7010555469508534222868),(1108,69826572492892),(1109,104466222547089),(1110,30240126844950),(1114,127558718095493),(1116,549501283724959773),(1119,50581561843732),(1121,29140413816857),(1122,30240126771225),(1123,1143983578276077593),(1124,572010485164728400),(1131,67077793030189),(1134,9372026922630763511837),(1136,53332622417937),(1138,140754200363233),(1141,1008859096646098965),(1143,4058752127208035762198),(1144,10805313560),(1146,508963937195270152),(1148,572024230469492830),(1149,495453140528439334),(1150,314470321470415540720478142508),(1154,4169459613796068098093),(1156,103364830945329),(1158,77380144799408473029337248),(1160,972865490711134341),(1163,8781505959783715618961),(1164,1071961176664227985),(1167,56631157776406),(1168,8117233982358436864036),(1169,56630687973398),(1171,508963937061052424),(1173,17614218290707897049534109230584750124),(1174,495453140528324646),(1175,936845489248206983),(1178,4685981960860659916848),(1180,391843405828882440),(1181,56631627538470),(1184,1080947483116970008),(1190,508963939007627272),(1192,14647012062339038109700),(1194,123314603042287727034376258),(1197,62129588469808),(1198,423386197419933718),(1199,25994340335139282386731012),(1200,10804756496),(1201,34088551653395),(1202,572010485097168925),(1203,463918594536169494),(1205,32039965665502442018947101),(1206,1117015317564457080),(1207,148380394030805228115620728096892842852358),(1208,1787965337627672585),(1209,311992929976338370547801489474),(1212,62129588469840),(1213,262470492332655769768214151186),(1214,4685981960860727042128),(1215,125352446664771),(1216,876604),(1217,69826572492860),(1218,4649056922774018572332),(1219,876636),(1220,141304357847136),(1222,6174498845),(1223,1117010915222388856),(1224,69827176046639),(1225,9445746397715736690841),(1226,11252991316006586122306),(1228,6174416941),(1230,468430992672219143),(1231,468430992873758767),(1232,47832447107091),(1233,468430992672809039),(1234,3837377684772437008389),(1237,468429892825489444),(1238,8523702366),(1242,572024229395554336),(1244,25994340362177373765050388),(1248,6509797393),(1249,314470623664994976676175855620),(1252,2576128490155799620174094440783916),(1256,549501284328996941),(1257,468429891281559557),(1259,125358822293636),(1261,139647641436257),(1262,53332622442525),(1263,122408425186410819356295234),(1264,119688342092277903713206338),(1265,752184710319382660),(1266,508963939276161072),(1270,999917878961578119),(1274,69826572509246),(1275,6493974569610130817159),(1276,468427692124086289),(1277,57181383442509),(1278,7248535643),(1283,144296838723706290810476723457673614475268),(1284,468430992672694351),(1288,62128917299292),(1289,636374026570292702559656329352),(1290,53332622417945),(1292,69826572509278),(1293,508967238012543024),(1298,7248240693),(1299,62129319985231),(1300,131956697145449),(1304,140203907219609),(1311,2150168177918503742550628370685956),(1312,468430991934488584),(1314,508963937061117969),(1315,508963937195335697),(1316,508966138433806372),(1318,62128917159968),(1323,549501283926122566),(1327,3579060193707361017881),(1329,136904768757976),(1330,2576128491667288936085707345477676),(1331,67074706038837),(1334,79171347521552),(1337,20272877106370138091793196425368715270),(1339,131956831363177),(1340,66528037576771),(1341,1080925486777049109),(1342,119305065381912),(1343,14647106643980540108804),(1345,69825498357789),(1347,67076383744045),(1348,5839020054),(1352,131951059804241),(1353,5192928265382676990855906528378902),(1354,10805313564),(1360,1153061708313141438),(1361,17593863929873),(1363,51682885427219),(1366,3579060193705750372372),(1368,139652406165558),(1369,30830043577577798159613956),(1374,468422194498838549),(1375,8032114009533614246626035360825368),(1377,1819483939358957574),(1379,508967238012510256),(1381,572019281996030039),(1382,69826371133527),(1386,262470492037476332790507159556),(1387,468427693399597124),(1388,572013781216305199),(1389,50581091885081),(1391,262472305979671133941301526556),(1394,4686022496006420889679),(1395,69824827506767),(1396,508967238012370989),(1397,119687567288493311217205314),(1398,391847256133115929),(1399,391851654649405465),(1402,69825498636350),(1404,88859885128367218314625047),(1409,34156176199688194714189870),(1411,123705326895237),(1412,14647106646730057334788),(1417,279808000370424893023302664236),(1420,8523710524),(1423,4169428084752600719385),(1424,495453140528382039),(1427,572019281996062807),(1428,50581561843748),(1429,105011884204135),(1430,47834259185671),(1432,572019281593335895),(1436,468422195371114503),(1438,53332622925904),(1439,468429893093924934),(1440,144296838723706290810587421937615168020501),(1441,140749770719392),(1443,5192928275054083547768540738609174),(1444,45944494316609227370790936),(1445,1148548761964495038),(1446,118478567708927282362368006),(1449,1324114371378864147),(1450,100066363441206),(1452,123314344747336098625716290),(1455,4686022496006420889647),(1456,3910993502292410744876),(1458,58829375463477),(1460,1116993323036344440),(1461,8560320664682833166344),(1464,1116971880478351369),(1465,1116976830361927800),(1467,9150337241971252297848),(1469,633902377436618397519471755286),(1476,21103705478206154725143263955883868206),(1477,2292169807571370293487072987627524),(1480,70126220505421030774726681),(1486,20937491084450417059085756914458632214),(1494,1117024664285020265),(1496,463922444504342535),(1497,69826370822199),(1498,126459139006569),(1499,1035951067718557792),(1501,1035927977974374454),(1504,1026904286045216792),(1508,1080963974248079414),(1514,508963937866588197),(1516,14905446626656480772125),(1518,32989308690452),(1520,423386197420032007),(1523,3837283092687386517525),(1527,69825095983126),(1528,18135916674773720695455750),(1529,28412966620526596182818820),(1530,1008890439170834528),(1537,15944596504593),(1538,9371513475986406916121),(1541,122601385541654),(1544,8892267504412428337297),(1545,1035911484024823841),(1546,53331481591837),(1548,684626314707345432),(1549,657599221734318173),(1550,12282282137),(1555,1301576577401798660),(1556,10847153946333620658230),(1557,140750240481313),(1560,11953958589105986699334),(1565,486445941138726917),(1567,1144046255204147305),(1568,125352446599196),(1569,131949516365852),(1570,1144040757646008425),(1571,1035911485299957784),(1573,11990775497364351410180),(1577,4058752127208035393543),(1578,33249297426088228964261943),(1580,38085000704551694606196761),(1583,69825297080375),(1584,1153025970023956587),(1585,7181353014),(1587,2150165698411241641351949769031684),(1591,279807394542320903619929587718),(1592,17593863946245),(1606,2150170653798176453410861072367660),(1608,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722803 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec0ec83610d25 0x5ec2ef826f05fe 0x5e4367801f0552 0x184219810f061e) (w 0x5e60cd8386821f 0xec219819910f9 0x163c09f836506b2 0x43e088810f0f3e)) (q (w 0x1a7209fc4f90d05 0x22fa0ccc10f0412 0xfdc06282bb087a 0x103c01d80dd003e) (w 0x43c0cc86cf0d3a 0x76612f82fe81bb 0x1c3434c81fb85b2 0x2bb434c42098866))) (q (q (w 0x43c34e82c705b2 0xbf206ec0dd0d26 0x824154c2af04be 0x5d421985df01ba) (w 0x266087869d0132 0x26604c81990d9d 0x15d429a821503a5 0x37649d85370356)) (q (w 0x1a1412f85db159a 0x7a40bc858d0d06 0x1a6c04c803b0866 0x7a42d341998b1e) (w 0x66436784190bb2 0x1a4a0ccc79f0866 0x6663cf81990b22 0x82608781210d39)))) (q (q (q (w 0x56c269800f0eb1 0x1b94163847502ea 0xdf2007c20901be 0x161c23a84e1081e) (w 0x1b9414885830b92 0x26401085970d0a 0xb8a104c00f0332 0xe742cd869b09ae)) (q (w 0x484070828d0b96 0x43c34e85a91056 0x824007848707f2 0x85a007c3ed0e26) (w 0x12ac18080a50716 0xf6c03385df02fa 0x3c03886a504c2 0x11d4219810f0d3a))) (q (q (w 0x29612f8300801f 0x57c35285df0975 0x10cc007840f003e 0x7a007c10f0d3a) (w 0x1a7400786cf02c2 0x92440c401f821e 0x216415782850176 0xc0c0c485d50d0a)) (q (w 0x26460d84330cfe 0x43c34e800f0d9e 0x1b3c16b83008313 0x826219825f001e) (w 0x1c7c10482af08d1 0xc0c0bc813f0d06 0xfe401d84330cfe 0x26400786cf1836))))) (q (q (q (q (w 0x125c0c483930332 0x167c34c801f0926 0x3e00786cf1836 0x66200fc5950d09) (w 0x5d40ec413f89f2 0x2e4416386cf0bbe 0x7c2ce869903da 0x3c349843304c6)) (q (w 0xde200fc10f0d3a 0x10242e283e31346 0xc9c074881f1146 0x1a5a0c4c4b11106) (w 0xde418483e302ee 0x332104c737064e 0x17fc071811f1806 0x216c1e6865d06aa))) (q (q (w 0xd2450482090e56 0x274c0c48699109a 0xc0c193873713f6 0x12c404c80b30cfe) (w 0x1a7409f801f0d36 0x6640078693021e 0x317c1cc8048801f 0x10bc566887f0eda)) (q (w 0x7e2d4845d15ea 0x2640bc800f0d05 0x2aca007c4330076 0xee0288327105e) (w 0x1262c780790dad 0x2ce297831b0999 0x97c2ef819b0af9 0x38e5b888f4819b)))) (q (q (q (w 0xee4618413f8d7a 0x25c42f986610cae 0xa6a0c4c06f00d6 0x22b20ccc1bb16d2) (w 0x161407488a309b2 0x85e1bd84ca842b 0x3a146c07f160d 0x40639181310202)) (q (w 0x3a07bc0f70279 0xa34080813d8556 0x9d401581968203 0x18bc1598267032a) (w 0x13c08f42d78c3e 0xb6c17f404b8096 0x3ec07a800e85b7 0x3ee2ea81ce81eb))) (q (q (w 0xb8e1bd81a11169 0x1032173c2ab1011 0x9540ed407b80f6 0xc0e0cf886c84ab) (w 0xc9c18a8c551055 0x1e43df87730a36 0x7145b5430980c2 0x1ed40948067038e)) (q (w 0x6ac0dd866d17ea 0x5b416c80fd0536 0xc2403c87bf064e 0x71603c87bf09e6) (w 0x1edc0e3c1bd1839 0x3243794309838a 0x12d418487730f72 0x29941d440c980c2)))))) (q (q (q (q (q (w 0x1a5c2d485290a3e 0x1e3458c430f8c72 0x3243da87b9061e 0x1e1c2d4803f0a36) (w 0x7161848773038a 0x13e439481931349 0x7cc2c2840914fe 0x18cc0e28ae708c6)) (q (w 0x146c06487b50f72 0x1e1c2d4803f04ca 0x1e43df83090ee6 0x1eb40438a728193) (w 0x317c16482b308c6 0x1ee43c382650192 0x18418487730b52 0x3242ca87c08193))) (q (q (w 0x1efc279892c838b 0x8b411287b700f2 0x8b606487c10b2a 0xc2606485990f81) (w 0x1edc03081ad10e1 0xc3c1848772861f 0x3243e08595045a 0xbc0168834845b)) (q (w 0xc3e3178362805b 0xc6e28f881d144a 0x24aa1acc2b317b9 0x26243d1836194ae) (w 0x14dc22a839d0b9e 0x315420485b507c6 0x1e1c14982c71246 0x99406487c10f72)))) (q (q (q (w 0x7143db832700c2 0x19dc1d882d686c7 0x25cc233836f13f6 0x1e1c1fe858b0b56) (w 0x18411680c90f72 0xd960e287b7064e 0x19ac58982b318dd 0x16041f187a314ae)) (q (w 0x1e1c29d83650fd6 0xc9c030822d0f72 0x73a1b2c1c50f6e 0xd920e7c7bd1312) (w 0x1edc0d7826509ae 0xd8c0e780eb00c2 0x1f041848773038a 0x1e343fa43658192))) (q (q (w 0x202c26e857f0f46 0xc9c1b180eb06ca 0xc243b98265035e 0x7143db80610f0e) (w 0x1edc03c87bf09e6 0x157c0e741af838a 0x1fd20e7c0c90f82 0x21c44d08b2d130a)) (q (w 0x8b406487b90f0e 0x15fc46b85870cda 0xc9c270858500c2 0x1e43df81af09e6) (w 0x1dca0d7c1c50f6e 0x1f040d781c58b32 0x73c3de41af8192 0x29fc29041af835e))))) (q (q (q (q (w 0x8b603b89f6839f 0x202c41287931919 0x16a425888fd0b92 0xd8e22e8bb08613) (w 0x76a1b2c8c50de5 0x6dc02b81f90546 0xd2414b820883f3 0xc9c42689fb13a6)) (q (w 0x1d8214bc4b109e6 0x97417f437d82fa 0xe4e0df81d28717 0xe6636b88c50ded) (w 0x74a1cdc1b70105 0x4c007439f83f2 0xf3c009c01d0032 0x7620d89928033))) (q (q (w 0x12a41e7844f0025 0x106c0bd801d0c8a 0x11bc4868012803b 0x103c0ba83a38ce6) (w 0x5ec07b8100875b 0x5f45a140f78836 0xe8e20783a28203 0x4e23784790025)) (q (w 0x5ec20d801d0c8a 0xdc0df8082803b 0x67c0bc81db03a6 0x1fc04c403784c6) (w 0x1dc0e840998556 0x6bc3d241798376 0xece0ff86b88557 0x7aa1dbc08103b5)))) (q (q (q (w 0x8a40d841eb884e 0xf2e0d581d28777 0x20d21e6c06d124d 0xb44a680250046) (w 0xd2409c8238879f 0xc9c1e282f902b2 0x2dc23b811c8473 0xa8c12a43d1850e)) (q (w 0xf5e60c8b4884ab 0x20d41ac82b90011 0x147c3aa43db8e1a 0xf860b0844687bf) (w 0x2e2a1f2c2ab0da5 0xa1c05b83cf078a 0xfb627d86dc87d7 0x98c12581b90065))) (q (q (w 0x1dc08680648497 0x1a2032c335037e 0x2d4c2f443298652 0x2bac43a43358c52) (w 0x2afc4f243ef8c12 0xd643118203032e 0x2fcc2f788350e1a 0xf6a1fbc053154e)) (q (w 0x200c06587d10636 0x17f43148a7f16a6 0x6e417489188637 0xecc4c242e98aae) (w 0x101603086ca8807 0x2a613680a90529 0x81e2de82070b71 0x1cea136c0610da9))))))) (q (q (q (q (q (q (w 0x1f42194407878a 0x5c007440b80ee 0x1baa008c01b0022 0x1bf200bc7730bea) (w 0x219c3da401b8bea 0xa0c157818d033e 0x2a8a20fc0d3107a 0x21c1f5442782ca)) (q (w 0x1b2a1f5c96310e2 0x25c41a34017802e 0xba406a82f6885b 0x44170825d02e2) (w 0x10c64e086fc85d3 0x228221ac9511159 0x111e02084378e62 0x77e0ef83571449))) (q (q (w 0x43a227c7d1061d 0x14e41f5410f81ae 0x3ca228cbb30592 0x254412d4453933a) (w 0x119e22486fe84b7 0x1dfa234c077001d 0x8f42e7446b8b3e 0xc94195818088df)) (q (w 0x11c601783188303 0xc6423880c704ed 0xeb62ef83ac8633 0xb2c113821f0939) (w 0x99446186fe843f 0x11ae36f846b08e7 0x11de15982b90c65 0xb4a23cc0510691)))) (q (q (q (w 0x4406a42d38022 0x11f600887de81ab 0x213a04ec0110139 0x44106447f8022) (w 0x560088014841b 0x1d82240c011108d 0x440fa44838022 0x216008808483eb)) (q (w 0xdf21cfc011073d 0x440fc437d8022 0x4062ef81008023 0x1fb404cc0d10131) (w 0x29f40fcc0ff1012 0x11ae235811107f2 0x162244ca830dfd 0x177c20b817b121a))) (q (q (w 0x123654187e880b3 0x2c0a187c4a1061d 0x2a0c36044918566 0x127654186fc892b) (w 0x1a72235c59108d5 0x25540c244a5854a 0x76a253c45913be 0x1b7a0e0c1d30382)) (q (w 0x11c4216447388e6 0x194c461827b04d2 0x49a13dc44b0cc2 0x1ec42ce87d5055a) (w 0x11c63f287e908d6 0x1af45b8815f0235 0x12a62ce87d48237 0x11c623984710efd))))) (q (q (q (q (w 0x31c38683590599 0x19242d687ef147e 0x100408f42cd8cba 0x1fbc2d68b608803) (w 0x2d843fc446188c2 0x25c459c44ab8b52 0x1fdc1aa80bf0ef6 0xf14245868b15d6)) (q (w 0x16543ea44af81d2 0x1dec34583548977 0x12fe074870d0eae 0x130e3ea859508e1) (w 0xae407482651739 0x115c22284ae898f 0x1c3408c83488993 0x11ac3d8832710f6))) (q (q (w 0x132426383c509e2 0x11ac3d887dd0f3a 0xc9c5bd44c989e2 0x1dfc07487e509e2) (w 0x11ac3d884c30dbe 0x132423887bf0bae 0x11c42e084c30efe 0x3a405886df0fca)) (q (w 0x1b7c3bf846b0f62 0x210437f44c38986 0x130c2cc84708993 0x130e28e821688e3) (w 0x1b7c3bf8a5f0dfd 0x1bfa266c46b0f62 0x1fa422e84cf942a 0x166423587b10dbe)))) (q (q (q (w 0x11cc3bf44cd899a 0x1efc40785df03f6 0x7620fdc471099a 0x6f40e941d98bbe) (w 0xb96172833288e3 0xc74021821b09a1 0xf7c3e540438342 0x1f940fd80d70086)) (q (w 0x8ec35e40438dfe 0x56c06884330116 0x11240218b730252 0x11543f281fb0dfe) (w 0x1ec419387e28087 0x1f54156804308d6 0x16543f440438fca 0x1fa4170816d0086))) (q (q (w 0x2192021c1fb0912 0x15b42b5882d0a76 0x1f942338a1081af 0x123437f40438086) (w 0x10c12f81fb1462 0x346068810e8087 0x5ec5b982e7025a 0x7ec3df828d0836)) (q (w 0x297c3c040438086 0x1c02087c7010f82 0x68637e86f71596 0x6820fdc75d0f65) (w 0x163c23581fb13ba 0x11ac0fd845d0086 0x1b8442087e68437 0x11ac0fd81a10436)))))) (q (q (q (q (q (w 0x1b8210dc0430b1e 0x58460986dd1596 0x11ac0fd81a10436 0x1dca0d0c0430b1e) (w 0x1bcc27888c5024e 0x1ef43e087b70f4a 0x163c23581a107ca 0x68602180790086)) (q (w 0x6820fdca5f0dad 0x1b720d0c0430b1a 0x1e4370421b80f2 0x1e603c86d48477) (w 0x11ac46285930ee1 0x2d5405742e78086 0x169c3c082d10eea 0x1ddc24384190b1a))) (q (q (w 0x231418ec5dd0b1e 0xbfc12e86ba8667 0x1fdc163815d02be 0xccc3be8aed0bba) (w 0x68417380c50086 0x1b42173c0430b26 0x1b8c03c403d807a 0x16342d3823b05a2)) (q (w 0x124235803d064e 0x11ba03cc0430832 0x37c421847b05c2 0x10c2ee80788667) (w 0x27d203cc1a105ce 0xc9c1efc53918aa 0xb9c03c821a8867 0x2a5405740798086)))) (q (q (q (w 0x169c38082d10dea 0x163c37b84870b1a 0x68402184190bba 0x1c3203cc0790dfa) (w 0x116422f866b0922 0x2b641e284f1030a 0x20b20d0ca190b52 0x27840c0897d0ca6)) (q (w 0xf14278818508b2 0x1c220c2c1a11432 0x2a820d0c00f0376 0x1e044108843047a) (w 0x119e1dc834885cf 0x72420c875d0f49 0x11ac2af81030f66 0x2572237c04300f2))) (q (q (w 0xcee22e833b07ba 0x163c3db81fb0ded 0x7ee23781110086 0x1fdc1eec2c71855) (w 0x60c379447395da 0x11bc0fd8473018a 0x1ba20c1c07904be 0x11bc0c187730dde)) (q (w 0x43a0c1c0430b26 0x164c23780430b1a 0x11a2087c1830086 0x176c087407d80fa) (w 0x2392087c0790086 0x1e40f4810f0bb2 0x314375410f8086 0x7ee11484e08307))))) (q (q (q (q (w 0xf764ee83dd0fdd 0x11a603c85db0085 0x107412f83dd0d81 0x8ec22e84690b4e) (w 0xf4021807903d2 0x207a01ec46b021e 0x163401e423b968e 0x116c1bc403d8086)) (q (w 0x72403c437988ae 0x11ac08783e50832 0x2c6201ec03d0086 0x1c041cc80438986) (w 0x1e64628863031a 0x146c087c2cb0011 0x28a43da845107d6 0x1b520e4c7c90f9a))) (q (q (w 0x10e36b86e10086 0x724431818d00f2 0x63401589810086 0xf4132886304ea) (w 0xa520e4c4b500f3 0x25444b885e908f2 0xf141f582cb0c66 0xa1c05b826508a2)) (q (w 0xac53d870107bb 0x9d405f80c510c6 0xf4514850f04ca 0x12f4331808c883b) (w 0x16a4222843f096e 0x2dc13288591632 0x1072046c863050e 0x1e40e488630322)))) (q (q (q (w 0x99413a80c50de6 0x1b844c180788323 0x43a03cc1910dba 0x43e1f583cf08a2) (w 0xf720c8c1610491 0x2fc06383c50766 0xecc08782768393 0x15b2124c3c50392)) (q (w 0x132c201851d0442 0x2c1e283eb06f6 0x30fc3f387d70fc2 0xadc2db43dd807a) (w 0xf4c24287f0856f 0x1a5c001802d0b16 0x18e41ed810f0532 0xadc287863303ca))) (q (q (w 0x9dc2d4803f0a36 0xf44628c4304ca 0xa540288034821f 0x194c2f4895112e2) (w 0xa1c05b850f0c66 0x43c06380bf1886 0x146c2d482b3007e 0xf413283dd118a)) (q (w 0x1f343e28248821f 0x9940878a290f92 0x642087c365007a 0x10d2124c287016e) (w 0xfc23b836583ee 0x1ca410185a90566 0x2dc13280e504ee 0x72453d43dd850e)))))))) (q (q (q (q (q (q (q (w 0x43c27c850f07ba 0x88456341c9807a 0xf141f58403049e 0x13e428781c90fce) (w 0x18ca0e4c03d021e 0x88614380b706ca 0x1f043dc88eb07b9 0x11da087c10f0392)) (q (w 0x188428e805f0a82 0x1b640c681970996 0xdec01e83c50766 0x125a02fc6d70daa) (w 0x20d4360814b028a 0xf3c1e286e100be 0xf41f686d30dba 0x994127821e80bf))) (q (q (w 0x10fc572865e828b 0x22a428f8637088a 0x17c0a285a90566 0x1b4c37083c50766) (w 0x43c1f686dd0db2 0xf414380b700f2 0x4d44a8860e80bf 0xb2415384591006)) (q (w 0xa1c05b85b118be 0x2fc06288630056 0x61203cc26504ea 0x642087c287016e) (w 0x51614380b7018a 0x143c0a2810f0df9 0x3012087c03d09e6 0x21bc563414584ca)))) (q (q (q (w 0x52e01e84f3049e 0x258c2f78bd90e01 0x5141d98985010e 0x1f9c1e283cf0296) (w 0x143c14380b7021e 0x7f2087c03d09e6 0xac05f8a07040a 0xf4132886304ea)) (q (w 0x29120a2c287016e 0x5a44e8851f0632 0xf4446285a90142 0x18cc3298287016e) (w 0x14e45d986370c36 0xf413284f308da 0xa1c05b8633075e 0x13cc648826508da))) (q (q (w 0x61601e85391766 0x5140c281ff1209 0x1ee429c846d1766 0x99408787bd0f82) (w 0x43e01e805f09e6 0x18dc31c84a71431 0x14e40a58ae91766 0x1b6436986e1078a)) (q (w 0x17c279810f0dba 0x17e01e8287016e 0x47c1a4804b01e5 0x9a444f897108ba) (w 0xf41e28a7904ea 0x91c182404b8c0a 0x25c4334894d02ca 0x173432f804b017e))))) (q (q (q (q (w 0x17b45b0863b10a2 0x29e431986370c72 0x91c2b6404b807a 0xcc44af84bd02ae) (w 0x179c32c863d078a 0x9cc0158a790db6 0x43e01e8275017e 0x12cc2c581cd07d1)) (q (w 0x26520a2c1970c3a 0x15b42c58247039a 0x55c18984bd0972 0x1ac4a68349009e) (w 0x2fc0a28a79021e 0x99c13982750056 0xf41e2804b0b62 0x14fc22f85c6809f))) (q (q (w 0x2cf422282cc821f 0x43c027845d1662 0xf453c804b0b62 0xf0c1aa404f878a) (w 0x9cc01585f30db6 0x1cca087c275017e 0x13e1e2804f0b52 0x1bdc0a5c59d0dd5)) (q (w 0x1ea42ce877082cb 0x9e406281648323 0x13e1e2804f17aa 0x214457a83a50661) (w 0xacc23b8b610cb6 0x29e42a0853f0b52 0xf41e2804f0766 0x20ac3998b6082cb)))) (q (q (q (w 0xecc0b280b50b52 0x17c24e83c5009e 0x29dc2ce8bc8809f 0x594287804e82cb) (w 0x1c02027c03d00be 0x13e02781658bea 0x726195806b0691 0x23e40e18459021d)) (q (w 0x1d402585b104ce 0xf140e4853915d2 0x12aa025c03d09e6 0x1d4574804b016a) (w 0xf427983c50a72 0x13cc356850f093a 0x17c0278165007a 0x13e37d86f28097))) (q (q (w 0x17c05ac59d0ee5 0x43e02587b70096 0x49c0b2c59f0f49 0x43c3de803d09f6) (w 0x17c02587730f82 0x43e2ce86ca8097 0x12c36b805f0096 0x7f62cf86ca839b)) (q (w 0x1b840e68acb0da2 0x17c02586dd0da6 0x165c2ca87a88097 0x29e427d84ae80bf) (w 0x21ec21f88750c12 0x143c02f8017007a 0x17e01e804b09f6 0x7362fa85970de1)))))) (q (q (q (q (q (w 0xfac07483b1089d 0x12841e284fb04ca 0x17042458017007a 0x73401e84fb0a1e) (w 0x12fa02fc04b00be 0x10fc2228a79098e 0x17c00b803d1422 0x13ec28785c1039a)) (q (w 0x12a02fc03d0096 0xc3a02fc05f0b32 0xeac2da848b0f46 0x894559803b0eae) (w 0x2bb414a80c7017e 0x73613285b701d2 0x16d200dc05f0035 0x155411c83ef022e))) (q (q (w 0xf1458f834908ae 0xc9c01e84f314f2 0x165c2fa817f0dfa 0x6c279850f0096) (w 0x3cc417401b807a 0x1043b5405f8006 0x3ce13285b701d2 0x165c3d28787016a)) (q (w 0xf8c4b940b58f6e 0x228c20483b9077e 0x22b4112803b0692 0x3a457680bf0232) (w 0x5fe01e84fb0b6e 0x1ef42e080b5038a 0x165c3d287870f72 0x5a205ac01b0096)))) (q (q (q (w 0x235c1b041ff984e 0x247c2da8a2707c6 0x3a457682151146 0x816193803d09f6) (w 0x1e1c2cb87a5038a 0x247a0e2c7bd0f72 0x2d210fc3271526 0x6e00d804b038a)) (q (w 0x6c36984070db9 0x149455f856c816b 0x122c57584a10762 0x18640b3832907ee) (w 0x9941e780530636 0x1b2a0e2c3c5020a 0x17040e282a78b32 0x1b4436986dd0db2))) (q (q (w 0xf41f6804b0b2e 0x1ff205ac01b016a 0x1c5c0ee4305887e 0x1e14329899f05e6) (w 0x9c330865f01ae 0x1cc0d840278692 0x266404d84e1009a 0x15b42bf85b50a7a)) (q (w 0x293452b84a10ace 0xd2401384450a4a 0xbe4193809b82b2 0x1b441e28305016a) (w 0xfb436e86d90da6 0x12c2cb801b020a 0x166c1b6401b807a 0x31415d89b88097))))) (q (q (q (q (w 0xfc4098220816b 0x16a446b80410466 0x35c2cf86ea81af 0x10e405a8701016a) (w 0xb41e68168816b 0x39431b82210c36 0x146c46284fb06b2 0x56601e85a9007e)) (q (w 0x50c028806903dd 0x44c45682931566 0xfc0ac80c7017e 0x231413284fb0b52) (w 0x23143808069807a 0x29c4084159890e 0xd6c5b088251322 0xd6429284431102))) (q (q (w 0x16a4062860b15b6 0x2d40ac804a814f 0x39415c82208097 0x167c05b40b58e1a) (w 0x35c0c8404b8096 0x35e02587b30f06 0x1ecc3c180690321 0x6c243804b01ae)) (q (w 0x19ec31f82468097 0x256c41283c908ca 0xd4c28987e112f2 0x12c1a881e103c6) (w 0xf427d801b090e 0x1d419f83968097 0xd64091818516c2 0x16a446b89f509f6)))) (q (q (q (w 0x6241a440d7807a 0x28644088181072a 0x28428f85a913a2 0x2fc01e84fb0a72) (w 0xcfc4af812081cb 0x2d8403a83970656 0x61407285d10566 0x13ec06b80c7017e)) (q (w 0x16a446b8a1913ea 0x17c0cb40d7807a 0x185430f860100bf 0xcac0b482770c2e) (w 0x1e4c1cb83c90b0e 0x6145b080a700ea 0x147c2d488d713ea 0x13ec06b85390142))) (q (q (w 0x7fa0acc03d06b2 0x1d41cb83c90656 0x3942e882b316c2 0x56405380c7017e) (w 0x16a446b80d7030a 0x13ec35689f51432 0x231c5584075807a 0x121c03a80a78f66)) (q (w 0x1be2025c04b0036 0x12c28887e10c16 0x165c3d485950097 0xe2c35840758096) (w 0x210c06f811f00e2 0x5d41708aa1047a 0x6c26985970bae 0xb5203ac0750096))))))) (q (q (q (q (q (q (w 0x12e02580750b2e 0xb3413d89710801 0x14941348adf0cc2 0x216458c898304ea) (w 0x1d601e83a109f6 0x118403a82bb0ded 0x121c3eb878f0d52 0x52a06bc5b706b2)) (q (w 0x1aa423080750576 0x1e0203ac359090e 0x105403a40e58b3a 0x1d62db80d701ca) (w 0x1d43e7859d0ef1 0x2a2410240758b6e 0xf4193882301d2 0x1aa41cb8b6081af))) (q (q (w 0x2c4a072c35913ea 0x161c46b88830f42 0x2b6c22584430b06 0xd6407287011186) (w 0xf427d83271046 0x6c243807501ae 0x1a407940758096 0x1984584834680d3)) (q (w 0x39c40940e58f0a 0x16a446b8bef08c2 0x13ec30880e482b3 0x14945af4185807a) (w 0x25c440986610c66 0x16a446b84fb00d6 0x5340c24191807a 0x1a40ac81910c22)))) (q (q (q (w 0xf41d085a909f6 0x2af405f80c5018e 0x31437c803d09f6 0x3ce0bf80f280d3) (w 0xcb456f832308cd 0x1094290414d89f6 0x121c034870082b3 0x12c03a80c50036)) (q (w 0x15bc0c4818480d3 0x16a41d08b2710b6 0xf4193882309f6 0x616625803482ff) (w 0x2af4034817f0e01 0x1d406380c5017e 0x1a601e84fb0096 0x1d62eb82e11541))) (q (q (w 0x5fe37585190d55 0x62637b85190d6d 0x16543bb41918b2a 0x6440be825d05b6) (w 0x1a42eb804b0b6e 0x85c3ba41dd8036 0xb1c63041e18eee 0xb6c3758aed01e6)) (q (w 0x175c0c8817d04ba 0x31455e85c1090e 0x1a427d801b03ba 0x1aaa079c03d0096) (w 0x37c10f41918b32 0xf427d82e105ce 0x3cc06b84d30b82 0x1a42eb84870096))))) (q (q (q (q (w 0x37c17341dd8036 0x97416d81dc83c7 0x1a42eb819102fa 0x291c00d848701ae) (w 0x13ec02580f3064e 0x4540c2404b807a 0x35e2cf877c80d3 0x12c079c6fd118a)) (q (w 0x1fbc0a0882a822b 0x16743be414196c2 0xd120c2c7d30b6e 0x64609c81690782) (w 0x29ec0c241dd8c36 0x45602581150f5e 0x3ce02580f30f5d 0x23f441d83971055))) (q (q (w 0x5cc42d856f0d52 0xf41ac832709e6 0x17dc2cc877c830b 0x7be01e84f30bae) (w 0x162425083b10611 0x15540bb8adf01ca 0x19841aa80c7018a 0x5cc42d856f030a)) (q (w 0xf439b832709e6 0x3940f787e681cb 0x1e6400d848701e6 0x12e08a804b0fb2) (w 0x43c02585510d81 0xd1a079c04b0dae 0x942c5852307fe 0xf6c14c8001005a)))) (q (q (q (w 0x11dc314883504ca 0xaec36041158e1a 0x7fe2ca86e083df 0x1b0415d840f034d) (w 0x8162cb86e10b52 0x12c36886d7021e 0x63402142338036 0x1844226404390c6)) (q (w 0x32c2c5802307c6 0xacc23b85fd0532 0x189c5a980430576 0x1b64082848705ae) (w 0x235c1d085c101e6 0x8cc01f82650dba 0x6c2d4803d07da 0x29940e740438096))) (q (q (w 0x11dc26289ab005a 0x147c45482b304e2 0x41401f80431306 0x16a446b80f30db2) (w 0x1b7401e83ed0466 0x12c36b810f0096 0x10e02586d703fe 0x12c36882050035)) (q (w 0x3ce02586d103fa 0xfb41ef81270d95 0x12c02186dd064e 0x87a093c0f3007a) (w 0x6c2eb82e10666 0xf402583ed09a6 0x49c37080f30086 0x165c3d4401b8096)))))) (q (q (q (q (q (w 0x40c3d940438fae 0x1dc42cb87808097 0x40e41789c281e7 0xea42a384590499) (w 0x49e2d48609136a 0x31c05f848f0289 0x16a4386886310b2 0x1fc20a2c51b04ca)) (q (w 0x73e3318485069e 0x73c00180bf0169 0x11dc0f282990b16 0x1a3c09381450566) (w 0xfc28d826505ae 0x9141e841458b52 0x49c020868f0d22 0x49e2d4803f0a36))) (q (q (w 0x38408983dd0119 0xea2046c03d09f2 0xd244ef80e1872a 0x1a5c08c80510ade) (w 0x50c31c80b50442 0x20bc40188ad0592 0x512028c127011a 0x1be2046c8c50df2)) (q (w 0x23427c8051118a 0x16a401e803f0a36 0x157c46286f3016e 0x25ec25b40518036) (w 0xae42958b18811b 0x1460288016816b 0x594541859f0de1 0x2a541d1405180a2)))) (q (q (q (w 0x231424385df0227 0x49e00d80510233 0x6c2af805d0079 0x49e028812700bb) (w 0x49c3b883ad0035 0x167c02e412780a2 0x642028c12700a2 0x118c495861b00d6)) (q (w 0x50c2f783ab0076 0x2fc5f788ad0206 0x2bb401f87b9018e 0x23142db851b01d2) (w 0x157c00b85a9056e 0x5e05b80510036 0x16a40a181dd1255 0x177c15441278a36))) (q (q (w 0xeac0ae81271302 0x2acc01d846300d6 0x2fbc4568103058e 0x2bb401f80c7017e) (w 0x16a446285b701d2 0x50201dc4870abe 0xe2081c6a906b2 0xaec0bf8859087a)) (q (w 0x40c2d684550dd6 0xec3bc85df0306 0x6c2af80b7002e 0x167437b401780a2) (w 0x10bc2ce87b68073 0x144c56687b88077 0x40c0628038824f 0x49c143855f0076))))) (q (q (q (q (w 0xe600b801b00a2 0x98c0de821103a5 0x177c12f81010312 0x6c00b80390077) (w 0x12c2cb80a6802f 0x5c00d80398abe 0x29e2cb870080a3 0x4063d285970f81)) (q (w 0x7343c0800b08e1 0x40e3f087a10fae 0x1f0401d88c70f01 0x1f5c131825f0206) (w 0x1edc2fa86f68207 0xe643bb41418b2a 0x40c0a085950076 0x5e02880170036))) (q (q (w 0x1e201dc3cb0521 0x9945a040518566 0x40e1f3830880f3 0xf6c25889fb0b16) (w 0x299c03c882f0946 0x13cc236851b0b52 0x21ca0a0c03d04ca 0xd2c1de848f05d6)) (q (w 0x254408b802d0e52 0x18cc03c83d10282 0x146c13284f308da 0xf402885a914ce) (w 0x2fc3bd866680a3 0x137c245828f023a 0x26b45b2882b1922 0xd4c2898515130e)))) (q (q (q (w 0x16a453384f300a2 0x13540f54051807a 0xbac4fe8873104a 0xd2c19283c10cbe) (w 0x5a40168729068e 0x186c1e88951022e 0xd6431b86330282 0x146c13284f308da)) (q (w 0xf42d48a67118a 0xddc2a1842a822f 0x28942508bb304d6 0x1ee408b80790566) (w 0x146c4628a6700a2 0xf4279826508da 0x72402f40518b52 0x277c43983bd0a52))) (q (q (w 0x188441587ef0d92 0x18dc3198b610be2 0x1aa41ac8c6309e6 0x114c08f405f807a) (w 0x18dc31985f112e2 0x1b3413b858702a2 0x1e6631803d09e6 0x20ac2c382c71149)) (q (w 0x1e402f854502a2 0x97c2d484f312c2 0x17d400d855f00a2 0x5c3548359084e) (w 0x5440d8405f807a 0xc1c003830b09c2 0x13cc1ac86a900be 0x14463185a9007a))))))))) (q (q (q (q (q (q (q (q (w 0x17e00d855f002e 0x17bc3f7832b0345 0x1e6279863716c2 0xef4304813917cd) (w 0xe5c22c8180822f 0x45c2a2882b104a 0x47601e84f30b52 0x128421f808d03bd)) (q (w 0x2361338195144a 0x60433087850859 0x70c05a8a87087e 0x16a408b80bf018e) (w 0x23403c803d09e6 0x31c0e18c63023a 0x13cc2d48117017e 0x17d402f86ed007a))) (q (q (w 0x6c2af801700a2 0x1e942cf877280bf 0x5c2af805100be 0xf5400c40518036) (w 0x108c4fe851d04ae 0x1fbc33a854308ca 0x16a45b086371056 0x21da00ccc63090e)) (q (w 0x161c4618275152a 0x151441582c70f26 0xd642ef84870032 0x97c01e84f30d52) (w 0x31408940198232 0x121c02e85df0032 0xe400b801b00a2 0x29c37840198036)))) (q (q (q (w 0xc9c41181848073 0x150c17a4051807a 0x11741b18b21123e 0xc9c411873709e6) (w 0x144072803d10b6 0x14601e83271046 0x178c32a806b0069 0xeea01ac61d0c46)) (q (w 0x220c2708923009a 0x65c13b85870b12 0xf4193882309e6 0x20bc10184a2809b) (w 0x1cdc07488350e1a 0xf41ac83271046 0x220c1dd84e080bb 0x9e413b82b90b0e))) (q (q (w 0x40378347005e 0xd64193882309e6 0x19f412c402f807a 0xbc01a804d0572) (w 0xc9c1ac805d052e 0x157c01e873709e6 0x2cfc104402f80a2 0xe0a01ac32709e6)) (q (w 0x23bc1cb83e31346 0x2bb410a88a3123e 0x1cdc19384f301d2 0x7ec1c1404d807a) (w 0x23bc2c283e3073a 0xc9c279891f1246 0x2d3202ec03d0e6e 0x1740738069048a))))) (q (q (q (q (w 0x14401780c7009a 0xf427983270abe 0x1a5c3548548805f 0xd64114862d0362) (w 0x2af444184e115f2 0x1c185838d1512 0xc9c411802f069a 0x13cc00d855f0032)) (q (w 0x20d2003c03d002e 0x1b8200bc70d0406 0x1c3688597092a 0x177c47883a28033) (w 0x6c36880190da6 0x11744954019800e 0x1d5c043832d08c6 0x18cc1b48335008e))) (q (q (w 0xd6438681150326 0xf42d4803f106a 0x17ec0168ad6805f 0x2a9c62f8be10cca) (w 0x99422e8053159a 0xd0a026c5a9007e 0x12dc25e882507f6 0x15f436a8537076a)) (q (w 0x63428e82170aea 0x98c42c88631632 0x64003801b0dae 0x1b4c2ef81ef04ca) (w 0x4142af802f009a 0x6400d825f0db2 0x3841a2402f800e 0x162c29183ff07fa)))) (q (q (q (w 0xa64000802d004a 0x20d41ac86330012 0xb5c313868f04ca 0xd12004c5a9007e) (w 0x7cc1ca802d0046 0x8041d4863314fe 0x1362d4803f18be 0xbf436082af0249)) (q (w 0x299416385df04be 0x1b4c4788bb31056 0x134231845d0a8e 0xfc16b868f0012) (w 0x157c2d4802f09f2 0x43c13186d9020a 0x6400d80070dae 0x165436b4009807a))) (q (q (w 0x146c004402f800e 0x1b5c087802f0dc2 0xef42d74009800e 0xd1c1a588ad09b6) (w 0xb4012802f81e2 0x13cc08280030002 0x40c2f74025807a 0x12c405589fb0b16)) (q (w 0x18dc301802507b6 0x41441a83590c5e 0x13cc2d48ad904ca 0x8c0174025807a) (w 0x13cc0828003005a 0x68c4124003807a 0x2b42c584d709b2 0x13cc13285a90152)))))) (q (q (q (q (q (w 0x40014023807a 0x18dc2ff80230196 0x2a0c56c810503ca 0x65414582928003) (w 0x2001c2650592 0x94001862f0c06 0xc5412640019506 0x216c193856f02e6)) (q (w 0x762001c03d09e6 0xb6439586d311e2 0x41400d80030d96 0x2427980190db2) (w 0x1d32001c007007a 0x14c3fa86d3029e 0x87c07586c10576 0x414132864305c2))) (q (q (w 0x242798019000e 0xa9c00d85d5007a 0xe00380030dc2 0x30c436983b50199) (w 0x1b5428e86510e56 0x216c58c86310d96 0x5cc28d80b50ade 0xc9c36c81050036)) (q (w 0x2427980030572 0x8e00c803d000e 0x319c441839d0fd5 0x63c1b7857f0b02) (w 0x218c07583b10f46 0xc9c1328643002e 0x5e15c803d09e6 0x1754170821f054e)))) (q (q (q (w 0x6c00180230dc2 0x1c00484f30db2 0xd0a001c019007a 0x1e1de84450c9e) (w 0x99400b85b50f45 0x165c3d34009864e 0x165c3f340178f9a 0x11145ac40198f5e)) (q (w 0xf42cd80ee8037 0x9ba011c03d176a 0x1ebc0c3800304be 0x166c01180030556) (w 0x1f4c02c80028047 0x13ec01187b70f52 0x177c00e4023807a 0x7600182ab0f5e))) (q (q (w 0x1643e940258b36 0x7600e8003004a 0xc2012c59b0085 0xc08886f10576) (w 0x166c00ec01d0046 0xc07b87768047 0x16a437b82bb034e 0xc00e84170046)) (q (w 0x1eda00ec01d004a 0x7415580238b36 0x264098401d8006 0x3d4012c003025a) (w 0xbe20d817b051a 0x76001801d035e 0x44413981d704e9 0xedc4ed40318006))))) (q (q (q (q (w 0x642cb826304be 0x85c00b851f0096 0x1d54594851d031a 0x7400184490576) (w 0x76a01fc03909a6 0xfba026c08104ba 0x13ec1e281c50636 0xc088810500a6)) (q (w 0x1d6a028c03d003a 0xc202cc5fd0c52 0xe02018c26501da 0x9cc01580030222) (w 0x128202ec26504ea 0x17457582cf088a 0xc440188ad044a 0x260401580590c8e))) (q (q (w 0x444082827304ea 0x7402982650006 0x14427d83ce8057 0xea028c03d003a) (w 0xbdc2ea82c70016 0xa01dc25f0602 0x98c01d405982da 0xec02886fc8077)) (q (w 0x74029826502da 0x134c01f802b055e 0xfc02986f90006 0x1c02015c4d3003a) (w 0x28c43c0403b8b2a 0xfe001859d04be 0x34417180f50251 0x9743aa802910f2)))) (q (q (q (w 0x125c355815d0102 0x121c3be83c51382 0x134c00e84490006 0xac01d803f038e) (w 0x7cc00d40298006 0xf1c03688c9068a 0x444082820b02ce 0x18dc30d86390006)) (q (w 0x317c28d89ad085e 0x11dc19a802d08ba 0x414029842f00ba 0x9945f080030222) (w 0xae00e845d135a 0xbdc17d825f0bc1 0x1740b682c7055e 0x121c2d080530fde))) (q (q (w 0xc01e845d0b82 0x134c01580288077 0x740148a830296 0x104c0fc402b89a6) (w 0xc01586f1007f 0x16a4269801d10ae 0xe5c117401d8052 0x6b4113886f049e)) (q (w 0x14c37b402984ca 0x2a441a1402b803a 0x29fc2ea825d005a 0x11dc19e82fb05ee) (w 0x9940888105055e 0x2fc2016c0590006 0xc08880310276 0xc601e84f30c86))))))) (q (q (q (q (q (q (w 0xc438082e10059 0xc9c41180290012 0xac001811109e6 0xaaa004c03d00a6) (w 0xc0048029805e 0x240b682308013 0x3ec00140098006 0xf1417c809a8057)) (q (w 0x414015877d060a 0xc9c3bc80030222 0xfd2016c01d0eee 0x248c22a889b087a) (w 0x9415880df123e 0xb4155817b0836 0x743bb8bbb0f02 0xb6001803d0012))) (q (q (w 0x66c3f583790f99 0xaec02680071136 0x41438089db0892 0xc9c2af80030222) (w 0xac005801d0fae 0xc01680f70556 0x14943aa8700800f 0xf1417c8893004e)) (q (w 0x1f5c3f38327060a 0x414003850f0b32 0x3dc155801d0222 0x3112003c003005a) (w 0xf401680070b32 0x16643d94007803a 0x1e00380090ee2 0xe9c313885b0c69)))) (q (q (q (w 0x209419385430ade 0xec3bb87791776 0x444082803d08ba 0x1c014801d0006) (w 0xbbc35b40098006 0x1bdc0dd88e101a2 0x7407e8c1d02da 0xf41b3845d0006)) (q (w 0x2400380f70556 0x44400040098006 0x146c56c87ab0006 0x7400487a9000e) (w 0xa3440280248003 0x43d288490836 0x1a000c0030012 0x43b880050eba))) (q (q (w 0xc01f80090006 0xa92001c3030003 0xe44368400581b6 0xabc13f40078002) (w 0x422488590013 0x76c0be839a803b 0xe8c0d281d30382 0x166c0cd825f0bbe)) (q (w 0x960008003033e 0x434084849b0949 0xb1c478847500f6 0x1b742cd86d713ea) (w 0x74369840f004a 0xa1c00380030d82 0xd0200ec001033e 0x40fa40278002))))) (q (q (q (q (w 0xe1410c827e8053 0xae1bd8217070e 0xfb411585390dae 0x9c1f280290dba) (w 0x18436c86df0d82 0x2dc0cf801d07f2 0x1b0200ec001050e 0xb600086d90682)) (q (w 0x352017c49b0505 0x9fc0e88031813e 0xee00089ed00c6 0x74c0ed8057005d) (w 0x40cf819b04be 0xae0cf802a805f 0x18201ec001005e 0x2704039403f8002))) (q (q (w 0xfb436b86c1078a 0x1b4c017803d0dba 0x7437085970da2 0x8ea026c03f0dbe) (w 0x1b5c19983271816 0xbc01e85d707da 0x1b842cb86d1009a 0x7601f86df003a)) (q (w 0xabc06a821d0255 0x974170817105ee 0x1b4405b844907ae 0xbe00086c10b2e) (w 0x20c1da81711821 0x27e201ec1b70172 0x34c141404d9122 0x7040db800f00a3)))) (q (q (q (w 0x66c12f81a503a6 0x14e000819f050e 0x14c2f084310e15 0x16600084d30b82) (w 0x3c0b8810902b5 0x6dc11b82350106 0x6940e981c103b6 0x66c05980c104be)) (q (w 0x44414380590f7a 0x4269801d033e 0x76c01e86f080b3 0x97c0d281d30382) (w 0x1e943d7819b0166 0x44414384d300b2 0xf6000801d033e 0x1f4a029c59b00a5))) (q (q (w 0x14e01e80530b36 0x85c28e843b10e5 0xf402987a50f52 0x104201ec001033e) (w 0x2e400783b5010a 0x74c0e08039036e 0x13435f8261034a 0x7414385970b36)) (q (w 0x640cd80b30202 0x66000819f007a 0x27e40ab81d5084d 0x64025404d8002) (w 0x16543d94019807a 0x6427980430b36 0x13407c4019807a 0x27d429c81c90592)))))) (q (q (q (q (q (w 0x157c2878287016e 0x13ec1e287330172 0x166c37b403d8b52 0xf61e280b9007a) (w 0x1bcc0af87271545 0x149c24086370d66 0xb241658c910142 0xa1c05b89f50a72)) (q (w 0x8c00087b909f6 0x83c3d24023807a 0x157c2e085e10046 0xe2011c01d0032) (w 0x4041e280398172 0x6600e80190046 0xa1c05b833b003d 0x22ac01b401f81d2))) (q (q (w 0xb4c58c825f055e 0x1edc10b81870a3a 0x49c00f87bd026e 0x8e000819f0222) (w 0x19c49c80bb0505 0x67c0cd825f03b6 0x2f456a40378002 0x30c30484990082)) (q (w 0x1f6437e8161155a 0xa1c05b8741006e 0xf600e801901d2 0x16545db8c590f6d) (w 0x74011803d0f82 0xe2422040238032 0x30c0908987017a 0x58422483e1155a)))) (q (q (q (w 0x40748287016e 0xc9c2da8238807b 0x12042f082e90dee 0x55c27d850f0d42) (w 0xa1c05b8741007a 0x157c00e801901d2 0x1eda020c0010046 0x7441bd81ab0672)) (q (w 0x1acc12e840b03b6 0x13ec20f86f31806 0x3a4011855f0082 0x40cf801d0032) (w 0x103423f82828033 0x12011c001081e 0x42400780058002 0x103c23a803b0046))) (q (q (w 0x640cf810b0083 0x413f40438002 0x2c6426187d280a7 0x166000819f026e) (w 0x1643f389890905 0x1aec0be8053055e 0x3a401b86fd1806 0x121c0cf801d0086)) (q (w 0xfc201bc0010032 0x103c21e803b1032 0x10e00086f1093e 0x1c7449580090ba1) (w 0x10dc31e815f048e 0x28429386370c5e 0xb2c1648287016e 0x427d85a913a2))))) (q (q (q (q (w 0x260415780528013 0x1154021800900b3 0x14e450c82cb1922 0x13ec243819f13ea) (w 0x166c37840438002 0x1043d4405d8dee 0x25aa020c001033e 0x21cc58c8b5f15ca)) (q (w 0x166c10b87ab0a3a 0x16a4021805d0082 0x67c27d8287016e 0x4bc01140418002) (w 0x103c23a80050076 0x8e000819f0b2e 0x175c17f803105f5 0x5d401187b305c2))) (q (q (w 0x8aa011c0010082 0xa1c05b84ef0a72 0x84c37c822a8063 0xa1c05b86f706f6) (w 0x84a020c13709f6 0x245c06a404386f6 0x974240805305da 0x6ac02180010d6e)) (q (w 0x40cf853706d6 0x10c02c822a8087 0x13ec09b80411806 0x3a40cf8287016e) (w 0x81a020c0010046 0xf8c29d892b15be 0x208c62a85b514ae 0xc9c48f89671246)))) (q (q (q (w 0x10e27d8287016e 0x166000855f0055 0x25ca021c0430ded 0x16d452b83e30a76) (w 0x259c491882318aa 0xa1c05b8327123e 0xdf202ec4fb01d2 0x1f5c35b805f8bae)) (q (w 0x1640218c0300ba 0xdc01180e90082 0x400e8019090e 0x25b43af80828033) (w 0xb740088237131e 0x74c0d281db03e2 0x444143825f0382 0x66c0598019003a))) (q (q (w 0x1f94000859b033e 0x1efc26480190023 0x1ec2011c019003a 0x1ea008c0190022) (w 0xb1c4078475131e 0x165c3f489f5090e 0x14008859b0faa 0x643d88023081e)) (q (w 0x8e00080508023 0x6940ed8b7703a5 0x67c011819b04be 0x112404980378002) (w 0x643df86ff02c2 0x2dc40904041803a 0x1fa422a8b4a8087 0xf7c05882c70a6e)))))))) (q (q (q (q (q (q (w 0x1f54193881f11de 0x14607483f9055a 0x1f9402880010055 0x640088041006e) (w 0xdc41ab4011803a 0x2e44b28873040e 0x662d489b50892 0x7607481471271)) (q (w 0x7e2438127003d 0x1494015c44b10e5 0x106000805e806f 0xe2cf80030d95) (w 0x18b418f84f31851 0x10bc093801b087e 0x2b343b684930932 0x1462d4848708ba))) (q (q (w 0xb6414d81bb0935 0x17600086cb02d6 0x226c1ce896f0b75 0x11447785b50b0a) (w 0x126c48f83271246 0x37c36b8c47055e 0x1742ce81b302d6 0x1c082803f0d96)) (q (w 0xe00880010006 0x11240b0887b0031 0x12d407986eb000f 0x443b98003016e) (w 0x117443a80508033 0x1e040b8809c80a3 0x14402ec77d0d56 0x2e40b0887b078e)))) (q (q (q (w 0x2dc00c86eb0892 0x400887730006 0x1dc4012877c8033 0x23e422a803a804b) (w 0x166c0118777001e 0x142d4819f004a 0x3cc00c8771081e 0x3a002c0010022)) (q (w 0x76c0e981a500ae 0x67c0cd825f0046 0x2b0c49640258002 0x14e432f839718a6) (w 0x1ddc42d832713ea 0x1df41d0803700b2 0x1bac3bc80b7004a 0x74c0d289e2804b))) (q (q (w 0x66c12f804103b6 0x943c0819f0222 0x300c35540518002 0x1642eb804103c6) (w 0x943c080510efa 0x97c1c940258dd6 0x2c6415784110042 0xb8c2ca851d0f02)) (q (w 0x13cc5e48bbb03c2 0x67c002802509ce 0x640018011096a 0x83402a40038002) (w 0x160dd81d3012e 0x21ac00cc0230341 0xe0018001033e 0xd0442089c100b9))))) (q (q (q (q (w 0x860008779016e 0x400183030dbd 0x6641068178804b 0x139c0cd87e5027e) (w 0x1ec43cf8327000a 0x167c0d9802310d6 0x1dfc2ce87d5033e 0x401280030022)) (q (w 0xbc4160839e8007 0x1600085a704fe 0xb0406a809f073d 0x694007800504fa) (w 0xc0cf82d10046 0x18436840038002 0x4d413540058002 0x9600082828023))) (q (q (w 0xb02028c0010501 0x416140558002 0x166000828480af 0x36a02ec00101a5) (w 0x406a405f8002 0x1a600082c480c3 0x1c2a035c0010e0d 0x404e406d8002)) (q (w 0x1e600087fa80e7 0xafa040c001019d 0x415040838002 0x21e000855a810b) (w 0x126a046c0011079 0x400a40938002 0x25e0008818802b 0x36204cc0010901)))) (q (q (q (w 0x40ce409b8002 0x28600082a2813b 0x9b2053c00104a9 0x420240a98002) (w 0x600082e88157 0x2b641585131101 0x1ec2058c5910fa9 0x6bc08040b3853a)) (q (w 0x96c0d440b58da6 0x2f41248c150186 0x1e400740bd8492 0x17c0074079811a) (w 0x274012405d80ba 0x2840e8402580be 0x27402c405f84a6 0x23404980bf801e))) (q (q (w 0x14a422c83088127 0x1942dc85610dae 0x1a7c049817104ba 0x270415782bd056a) (w 0x16a42248bc110b2 0x41405486d90d82 0x702032c003007e 0x58405e40938142)) (q (w 0xf6405380888183 0x8b42f080a30ae2 0x26412e808b00ee 0x11402689610d42) (w 0x23405f400d801a 0x184c4b18010809b 0xf4c1aa89c91076 0x1114043852b0622)))))) (q (w 0x16f458c821d087e 0x25c02682af00c2 0x1bd43758c41001a 0x167c05b85a90df2) (w 0x6c0030b82 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114652817),(1,229),(2,14362001432),(3,4685923408015706529817),(4,14981808044677304772659464014167373528727516553222),(5,17047003262),(6,614085967264119010958495678489),(7,9798992004),(9,9445746398265492471968),(10,1157539466128269448),(11,125352782102614),(12,12282265732),(13,15053020599040051101762),(14,4685864838128323469320),(15,4685977451212644474905),(16,6715051739826511650841),(17,1343635),(18,133),(19,4685950429614880342045),(20,1974497),(21,69826236751901),(22,5608382208892532703256),(23,9408659216294520561688),(24,38387859393795352930476087),(25,127555161342088),(26,171522419773474154224154353521858560860164),(27,69826572296221),(28,567506885134647321),(29,999917878961799303),(30,4169401057654660636697),(31,153),(32,17114603665),(33,9150233644879124307990),(35,47832446869511),(36,16710942744),(37,117656200806486),(39,554635525459244158507603984450),(40,1540244),(41,1540260),(42,1548475),(43,1548461),(44,12617810068),(45,4685950429615349800985),(46,1220742),(47,11611193480),(48,1548462),(49,999917878961823879),(50,968343746993987608),(52,15302590611),(53,140752789995536),(54,140753595400208),(57,17114734752),(58,17114710241),(59,9731907719),(60,1540230),(61,69521425955105634350530710),(62,9799082121),(63,10268778629),(64,972895727750684819),(65,3910984495092619116572),(66,486439340378259484),(70,1540243),(72,468429891147636781),(73,8560325178182897877165),(76,2097297),(77,1253525),(78,1351813),(79,1450159),(80,1417381),(82,140753663131808),(83,132506721820808),(84,15301640216),(85,12214255640),(86,38386936952997879094984766),(87,9445453611506242216037),(88,126458266583142),(89,117655798071382),(90,123153758814232),(91,1491011),(92,53331682893849),(94,314468810091671995611284217881),(96,38387305919393554151743513),(100,1008890437694128215),(107,131955824656438),(110,5192893615759873227463665621180503),(113,614061785242782284627742760977),(122,10268893316),(130,548888),(141,74958714018848137063612436),(155,4686017986907825692697),(156,8187912261),(158,84122438541444),(164,1116972981668618360),(166,164715443085360189145641958546250351738888),(169,2576168106353267295535843028475958),(170,376372159802149398922129850392),(171,53327991848977),(172,279806489139376917488624386052),(177,108309479481445),(185,69825901289551),(187,1012666085185398941849200246788),(197,508963389520404559),(208,12282118276),(218,529876724673536553009621418050),(219,11745419399),(220,15503581351),(223,15503515783),(229,15637815461),(232,96768164659336),(237,127555161325704),(244,16712081641),(246,70126220505415531538866201),(249,8523472967),(251,32040297616812779986280454),(256,70126220505419381507285014),(265,70126220505428727356121113),(269,136905304703000),(293,132506654728328),(296,72845455315073572302602373),(302,1450129),(303,1974449),(305,16175145191),(324,4501446951832817950759),(335,33539064520726),(361,1564844),(367,38085258954455229361668140),(370,12282355862),(388,21103644626026188297274718012517597228),(390,4685941425715099918383),(398,1121520014488117302),(407,463918594066161671),(410,119989651124392437494104068),(411,572019281996062817),(426,15053020595190753755202),(430,12752183431),(431,549505681905721421),(441,1153045214162165920),(442,504463087085592613),(447,9372026979814160187460),(452,391843405828792327),(455,7895855035226518110240),(464,69826572378191),(495,38387564205356126589993015),(498,123159664394264),(517,131951194415241),(532,7248248891),(537,4685981958661636546615),(547,14942159967518860746777),(550,21103786607843057990042468324678778926),(574,140752589291692),(588,53332153065504),(596,136351723749478),(605,140204376522854),(608,572014334059495469),(612,1116958685869645849),(615,1116958684795879449),(656,34156065568772145859969028),(665,7248552027),(666,77380144857964065150337196),(754,103366375375008),(761,1842008532686258180),(763,77380660763244850986803225),(764,9445746345482021298277),(795,1819512527466643500),(800,3350833),(816,14610298737421724516418),(832,17946728093939495054625374286634860548),(884,819708464804053017),(893,38387859393795352796086301),(907,57181383041069),(912,123709823836356),(919,114905944997896),(923,56630687506451),(946,544994935452770372),(970,1026920778719633462),(973,544997684566949905),(1031,136350247354464),(1042,8523726942),(1043,572017632124526614),(1062,257522661627167861782427672585),(1068,8523579452),(1069,69825901322327),(1081,8523710556),(1088,314468810054886610900305330238),(1091,69825968332808),(1105,391858252256043033),(1108,69826572492892),(1116,549501283724959773),(1134,9372026922630763511837),(1143,4058752127208035762198),(1144,10805313560),(1149,495453140528439334),(1156,103364830945329),(1160,972865490711134341),(1168,8117233982358436864036),(1175,936845489248206983),(1178,4685981960860659916848),(1184,1080947483116970008),(1190,508963939007627272),(1197,62129588469808),(1215,125352446664771),(1217,69826572492860),(1220,141304357847136),(1222,6174498845),(1223,1117010915222388856),(1248,6509797393),(1252,2576128490155799620174094440783916),(1257,468429891281559557),(1259,125358822293636),(1261,139647641436257),(1266,508963939276161072),(1274,69826572509246),(1277,57181383442509),(1289,636374026570292702559656329352),(1290,53332622417945),(1292,69826572509278),(1293,508967238012543024),(1300,131956697145449),(1312,468430991934488584),(1314,508963937061117969),(1315,508963937195335697),(1316,508966138433806372),(1329,136904768757976),(1334,79171347521552),(1381,572019281996030039),(1382,69826371133527),(1394,4686022496006420889679),(1399,391851654649405465),(1420,8523710524),(1429,105011884204135),(1455,4686022496006420889647),(1476,21103705478206154725143263955883868206),(1494,1117024664285020265),(1497,69826370822199),(1527,69825095983126),(1537,15944596504593),(1565,486445941138726917),(1578,33249297426088228964261943),(1592,17593863946245),(1608,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722803 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2dc43985110179 0x4622481610b3e 0xef4184859b0eed 0x125c22c82bd056a) (w 0x1de43ca805b10b2 0x58422480110eea 0xc2cf80b7001a 0x15c4053400d80ca)) (q (w 0x22c17b80a305a6 0x1c435981710132 0x97c01f86d300ce 0x1dc50980a68023) (w 0xbdc35982d30116 0x48c0ae815f014a 0x97c02880bb0022 0x1b4c3c386fb0f7a))) (q (q (w 0xc3da87b9007e 0x2ecc18487b68023 0x112c29585370a9e 0x6dc04a823f0886) (w 0x1842de8b1905ba 0x97c2d48011055e 0x1ee43c386fb0f7a 0x4600187b509f2)) (q (w 0x221c3db80670495 0x220416489c90612 0x2c64221844b0a56 0x1e415780610b7a) (w 0x1bec3de84f90022 0x167c3b985a90de6 0x343da87870f72 0x304378400d8006)))) (q (q (q (w 0x143d287ab0f06 0x5c42f2404d801a 0x270442c86b1055e 0x1bec22487af04be) (w 0xc3d587a70f06 0x1e9402687710de2 0x524497400d801a 0x2e41da83c70d7a)) (q (w 0xfc36f808d00f2 0x9444c7815a809b 0x115435e8171011e 0x124c16e83b5078e) (w 0x13403080550172 0xfc36f816104be 0x1f943df86ff0892 0x13445c86fe809b))) (q (q (w 0xc3df85a90f96 0x1644006c00d0f62 0x58404c838e809b 0x1ebc2ed86f10892) (w 0x13400687a5000a 0x2cc3d387a5066e 0xc00685a1009a 0x2dc01f802c801b)) (q (w 0x7e006801f050e 0xb601f81050059 0x682010c0210dd5 0x34010804d804a) (w 0x7c016842100d2 0xc006803f07f2 0x14d40f3809280a3 0x2b3429b825f03d2))))) (q (q (q (q (w 0xc2ed858f050e 0x1542c980aa80ab 0x164c37440558436 0x14400f805508ba) (w 0x14cc0a9401f801a 0x25fc27a8ae51306 0xc28f85a908ba 0x156565804880a3)) (q (w 0x1e00180070de9 0x21cc0ab809914d9 0x1784003851f01d2 0x7c016855f0b82) (w 0x1e14380b7001a 0x1e2c3e280270de9 0x14426740278006 0x11740168007004e))) (q (q (w 0x1bda003c01f001a 0x117450a845d1432 0x3400380550b1e 0x4dc1f24007803e) (w 0x7e00683f9000e 0x216458c844b1711 0x1c3dc87870f6a 0x1e2013c003001a)) (q (w 0xb2c01382af0022 0x84c0f682011766 0x1bcc00f87b704c6 0xfe41f280e90f7a) (w 0x4600387bf001a 0x1dcc21080690099 0x3406483f90022 0x23ba008c003000e)))) (q (q (q (w 0xc276832701ba 0xf94074825f03d2 0x343de85db07f2 0x1c3da858f0f6e) (w 0x1dca00fc0030022 0x4400f80278b26 0x1e1c0274011800e 0x1c3da80110f72)) (q (w 0xfec144401f8006 0xf7c41388fb13ea 0x13a429c84b10b52 0x7c3df858f0f6e) (w 0xf9407480110f6a 0xc00683f9000e 0x1c00f87bf004e 0x4cc03f80f4800f))) (q (q (w 0x1c20d816f025a 0xa4003400d8136 0x7e00187c90023 0x20409889110279) (w 0x1c20b816f01fe 0x4436e4005800a 0xb241844005800a 0x2dc0038487015a)) (q (w 0x13042d4835f050e 0x2dc22340278962 0x110c4c6402d850e 0xc3401384c10c6e) (w 0x18c019404d8962 0x1aec03c825d0816 0xb42de815f055e 0x1424013804d0886)))))) (q (q (q (q (q (w 0x1a437e859b0fa6 0x7c3ec85a1081e 0x1451484750b52 0xc00887af000e) (w 0x1600887af01ae 0x143f285910f5d 0x31540fb40058022 0x16142e282950982)) (q (w 0x102416582c90b12 0x3a400f8aef1146 0x14a40154027800a 0xb601f86c08057) (w 0xc22019c03f0db1 0x1b7a026c4b10982 0x174490404f807e 0x17cc1ba843d008a))) (q (q (w 0xad4214898d02ee 0xd1c1a4804d06aa 0x5cc42d873713a6 0x13e42588327109a) (w 0x11600f80050056 0x9c19a81f30cc1 0xac00e804700de 0x13e43ec87990dfa)) (q (w 0x1b740748bef026e 0x443f2801f007e 0x16743e94027800a 0x9c3be86fd008a) (w 0x1e643f2803f0dba 0x12b2013c0110fb2 0xdcc00980710e5e 0x7c276817500da)))) (q (q (q (w 0x1410d87d3064e 0x1c2ee84190b1e 0x275a002c0270022 0x434004805d013a) (w 0x103c03d86f51922 0x27d416384d3090e 0x5d43e2882508aa 0x14e401f86d509de)) (q (w 0x1dd40018007000a 0x63402940098006 0x147c4c18a49055e 0x1f0a004c0050012) (w 0x4600480030b36 0x143e786fb0ded 0x2dc00480110b36 0xc2c887ca8013))) (q (q (w 0x10f40b187208023 0x1400380111152 0x442cd80b08023 0x6d2004c59f0012) (w 0x243d387ab0f06 0x17e2008c003000a 0x2cc00287a70bba 0x2400380110f62)) (q (w 0x1bc19a40098006 0xdc00e86610712 0x2fbc3e280310dea 0x2a400283a101d2) (w 0x2dc3ba80030012 0x340aa40118006 0x3600280b70066 0x113404181390121))))) (q (q (q (q (w 0x2b9400384870df6 0x13d428f85a916be 0x5d44844013800a 0x1c289895b0b92) (w 0x4a00ec5a9000a 0x2c640748bef053e 0x1bac00480050a3e 0xabc006801d0df6)) (q (w 0x4428f84f51632 0xb92006c0b7000a 0x1e40078061020e 0x3401282d906ba) (w 0x3e49a8004801b 0x3c1208b2b05ed 0x1c24382af101e 0x3400287cb0a3e))) (q (q (w 0x1f2c00289830006 0x46a007c003001a 0x17c02c81490176 0x460df800d0142) (w 0x14272832101c5 0x4e00686bd037e 0x72c00985371435 0xbdc120825d00a6)) (q (w 0x24074801105a6 0xc002800d0f96 0x1e4046880f09ee 0x13c0028487055e) (w 0x3c3ea87cb0efe 0xc00680070dfe 0x343e580051306 0x23c405740118006)))) (q (q (q (w 0x121c05480490bba 0x4e0018005000e 0x139c00484330009 0x44003841914c6) (w 0x26460186b6803b 0x3a400e85dd0dee 0x442c780090026 0x14003831d000e)) (q (w 0x3c25440058022 0x142c98005001a 0x1b442cb86e0800b 0x22c03c4007800a) (w 0x26403e80150146 0x2e44ed83b502e2 0x1c0401f86e104be 0x1c040b088dd000a))) (q (q (w 0xfc370800b0046 0x1741f94009800a 0x11d41bf803b0622 0x14001840f0b36) (w 0x1840dc8508801b 0x1f402981d103b6 0x3a460186bf04ba 0x1c04014800d0f66)) (q (w 0x1b843c0800b0046 0xc00487c1007e 0x9400c400d800a 0x36002800d0016) (w 0x1aa007c03f005d 0x5842ea812100e2 0x1dd43e486f501d2 0xc2cb804b0152))))))) (q (q (q (q (q (w 0x5c434f4011800a 0x1b7401680731382 0x26435b4013807e 0x562ea85950bee) (w 0x31c424c80350fa5 0x1bf435d81610002 0x840748157002a 0x12c00884f90026)) (q (w 0x1405b800d0b2e 0x4e2cb800c8023 0x5740b880e90085 0x1f9403980130f62) (w 0x34008804f0efe 0xc5c61d894c8023 0xe4003401389f6 0x6a003c005007e))) (q (q (w 0xe7412380850c82 0x159c11187170a42 0x147c0ab89e50026 0x3a401e86f50df2) (w 0x13ec003800f0042 0x441e280b7001a 0x132402740078006 0x1eda003c011000e)) (q (w 0x1ed42ca84f90bee 0x1400180b50ee6 0x26242cb804b0052 0x1aea007c005001a) (w 0x1bf407480411806 0x3c3be87bd0dba 0x342cb804b007e 0x1ca007c005000e)))) (q (q (q (w 0x3400787e5101e 0xc5c340400f800e 0x1d94197832713f6 0x13ec258818b0e6e) (w 0x5640a640118a3e 0x13ec5228071062e 0x159c29b80748027 0x10435883c9002b)) (q (w 0x165c00b87a50a3e 0x5e001800509f6 0x3a40208c030d69 0x2a43ba87b50dea) (w 0xad421440198006 0x1044a080148037 0x147c01f855f0da6 0x5600b84fb0032))) (q (q (w 0x4c38b82430109 0x1be402086a10f36 0x4e28f84fb0de6 0x1acc00880010f6d) (w 0x60748c030f72 0x1042fb85950d6d 0x4c60180010bae 0xb7a000c4fb01d2)) (q (w 0x1c5c12183270646 0xf243cd8a470ace 0x1dcc00d80410d56 0x147c00a80010dd6) (w 0x3427d80170032 0x140078007016e 0x157c5d68a408003 0xc35e80710792))))) (q (q (w 0x1042cb87b10976 0x3c000804f0f7e 0x342cc800d000e 0x1400487c08003) (w 0x11f2001c0010b1a 0x14c0308057013e 0x400185dd0016 0x858d000a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h96 h100 h106 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2722803 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1080 21),Z2188,Z3422⟩,⟨Z184,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u79 Z2426 79),Z3765⟩,⟨Z546,(R u96 (R Z1658 u92 92) 96),Z2680,(R Z3960 u78 78)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1935 101),(R u57 Z2924 57),Z4064⟩⟩,⟨⟨Z35,(R u21 Z1131 21),(R Z2274 u100 100),Z3491⟩,⟨Z403,(R u21 Z1456 21),Z2476,(R Z3896 u78 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1765,Z2765,Z4002⟩,⟨Z925,(R Z1983 u167 167),Z3052,Z4101⟩⟩,⟨⟨(R u65 Z71 65),Z1182,Z2333,Z3551⟩,⟨Z465,(R u96 Z1527 96),(R (R Z2563 u58 58) u178 178),(R Z3918 u78 78)⟩,⟨Z674,(R u36 Z1831 36),Z2815,(R Z4021 u20 20)⟩,⟨Z988,(R u36 Z2024 36),Z3211,Z4140⟩⟩,⟨⟨(R u65 Z129 65),Z1227,Z2394,Z3665⟩,⟨Z515,(R u96 (R u79 Z1589 79) 96),(R (R Z2618 u59 59) u179 179),Z3939⟩,⟨Z790,(R u101 Z1895 101),Z2862,Z4043⟩,⟨(R u21 Z1048 21),(R Z2060 u100 100),(R Z3311 u126 126),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1086 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3428⟩,⟨(R (R Z298 u69 69) u78 78),Z1352,Z2437,Z3810⟩,⟨(R u79 Z551 79),(R u37 (R u1 Z1677 1) 37),(R Z2694 u100 100),Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),(R u57 Z2928 57),Z4086⟩⟩,⟨⟨(R u1 Z41 1),(R u21 Z1142 21),(R u37 Z2284 37),Z3501⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2484,Z3901⟩,⟨(R Z612 u92 92),(R u36 Z1774 36),(R u62 Z2770 62),Z4006⟩,⟨Z934,(R u101 Z1988 101),(R u62 (R u57 Z3106 57) 62),Z4126⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1213 96),(R u62 Z2345 62),Z3610⟩,⟨Z476,Z1566,(R (R Z2588 u113 113) u122 122),Z3923⟩,⟨Z687,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2830,(R Z4027 u20 20)⟩,⟨Z1027,(R u36 Z2030 36),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4144⟩⟩,⟨⟨(R u36 Z148 36),(R u57 Z1245 57),(R Z2408 u15 15),Z3689⟩,⟨Z522,(R u79 Z1599 79),Z2648,(R Z3944 u78 78)⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),Z4047⟩,⟨(R u85 Z1061 85),(R Z2086 u42 42),Z3321,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1107 85),(R u106 Z2252 106),Z3447⟩,⟨(R u79 Z335 79),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821⟩,⟨Z565,Z1712,(R u37 (R u21 Z2710 21) 37),Z3990⟩,⟨Z901,(R u37 Z1959 37),(R u123 (R u121 Z3028 121) 123),Z4090⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1156 85),(R u37 Z2291 37),Z3519⟩,⟨(R Z429 u137 137),Z1506,(R u57 Z2490 57),Z3908⟩,⟨(R Z616 u92 92),Z1791,Z2792,Z4010⟩,⟨(R Z957 u20 20),(R u101 Z2000 101),(R u57 Z3118 57),Z4130⟩⟩,⟨⟨(R u1 Z104 1),Z1218,(R u106 Z2366 106),Z3632⟩,⟨(R u106 Z489 106),(R u96 Z1580 96),(R (R Z2592 u113 113) u122 122),Z3930⟩,⟨(R Z697 u142 142),(R u37 Z1880 37),Z2840,(R Z4031 u20 20)⟩,⟨(R Z1036 u92 92),Z2046,(R u96 Z3297 96),Z4149⟩⟩,⟨⟨(R u36 Z159 36),Z1305,Z2413,Z3706⟩,⟨(R Z534 u15 15),(R u96 Z1647 96),(R u36 Z2653 36),(R Z3951 u78 78)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u37 Z1908 37),Z2902,Z4055⟩,⟨(R u85 Z1066 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3326,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1111 85),(R u106 Z2261 106),Z3471⟩,⟨(R Z349 u69 69),(R u123 Z1387 123),Z2466,Z3854⟩,⟨Z576,(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z3998⟩,⟨Z920,(R u37 Z1970 37),(R u123 (R u121 Z3038 121) 123),Z4095⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1168 85),(R u101 Z2317 101),Z3525⟩,⟨(R (R Z455 u89 89) u105 105),(R u62 Z1518 62),Z2551,Z3913⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1814 u100 100),Z2811,Z4016⟩,⟨Z969,(R u36 Z2017 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z4135⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1223 96),Z2385,Z3644⟩,⟨(R u106 Z501 106),(R u96 (R u79 Z1585 79) 96),Z2610,Z3934⟩,⟨(R u79 Z773 79),(R u101 Z1890 101),Z2854,Z4037⟩,⟨(R Z1040 u92 92),Z2053,Z3307,Z4154⟩⟩,⟨⟨Z175,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3753⟩,⟨Z542,(R u96 (R Z1654 u92 92) 96),(R u36 Z2661 36),(R Z3955 u78 78)⟩,⟨Z821,(R u37 Z1915 37),Z2909,Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2170,Z3380,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨(R Z189 u100 100),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u79 Z2428 79),Z3769⟩,⟨Z547,Z1659,Z2686,(R Z3981 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u57 Z2925 57),Z4083⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1133 21),Z2276,Z3495⟩,⟨Z404,(R u21 Z1458 21),Z2478,Z3898⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1770 36),Z2766,Z4003⟩,⟨Z927,(R u101 Z1985 101),(R u123 Z3083 123),Z4102⟩⟩,⟨⟨Z87,Z1192,(R u62 Z2339 62),Z3598⟩,⟨Z470,(R u96 Z1537 96),(R (R Z2565 u58 58) u178 178),Z3920⟩,⟨Z678,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2823,(R Z4024 u20 20)⟩,⟨Z1016,Z2025,Z3227,Z4141⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1228 96),Z2399,Z3666⟩,⟨Z516,(R u79 Z1591 79),(R (R Z2619 u59 59) u179 179),(R Z3941 u78 78)⟩,⟨Z792,(R u101 Z1896 101),Z2872,Z4044⟩,⟨(R u21 Z1052 21),(R u57 Z2076 57),Z3317,Z4161⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1103 85),(R u123 Z2213 123),Z3430⟩,⟨(R u79 Z331 79),Z1353,Z2439,Z3816⟩,⟨(R u79 Z555 79),(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3985⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4087⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1143 21),(R u37 Z2285 37),Z3505⟩,⟨(R u1 Z411 1),(R u85 Z1487 85),Z2485,Z3902⟩,⟨Z613,(R u36 Z1775 36),(R u62 Z2771 62),Z4007⟩,⟨Z936,(R u101 Z1996 101),(R u62 (R u57 Z3111 57) 62),Z4127⟩⟩,⟨⟨(R u1 Z92 1),Z1215,(R u62 Z2349 62),Z3611⟩,⟨(R Z481 u42 42),Z1571,(R (R Z2589 u113 113) u122 122),Z3924⟩,⟨Z690,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2832,(R Z4028 u20 20)⟩,⟨Z1028,Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4145⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1248 57),Z2409,Z3697⟩,⟨Z528,(R u96 Z1634 96),Z2649,(R Z3945 u78 78)⟩,⟨(R u79 Z808 79),Z1905,(R (R Z2884 u64 64) u184 184),Z4049⟩,⟨(R u85 Z1062 85),(R u106 Z2154 106),Z3322,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1108 85),(R u106 Z2253 106),Z3449⟩,⟨Z336,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨Z566,(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨Z903,(R u37 Z1960 37),(R u123 (R u121 Z3029 121) 123),Z4092⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1157 85),(R Z2299 u173 173),Z3521⟩,⟨(R u65 Z434 65),(R u62 Z1507 62),Z2511,Z3909⟩,⟨(R Z617 u92 92),Z1809,(R Z2803 u126 126),Z4011⟩,⟨(R Z959 u20 20),Z2009,(R u62 Z3166 62),Z4132⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1219 96),(R (R Z2379 u78 78) u126 126),Z3635⟩,⟨(R u106 Z495 106),(R u96 (R u79 Z1582 79) 96),Z2594,Z3931⟩,⟨(R u79 Z765 79),(R u37 Z1885 37),Z2841,(R Z4033 u20 20)⟩,⟨(R Z1037 u92 92),Z2047,Z3298,Z4150⟩⟩,⟨⟨(R Z162 u20 20),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3742⟩,⟨(R Z538 u15 15),(R u96 Z1648 96),(R u36 Z2655 36),(R Z3952 u78 78)⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),Z2906,Z4056⟩,⟨(R u85 Z1068 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3327,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1112 85),(R u106 Z2262 106),Z3473⟩,⟨Z370,(R (R Z1388 u89 89) u92 92),Z2472,Z3866⟩,⟨(R (R Z587 u44 44) u140 140),(R u106 Z1755 106),(R u101 (R u85 Z2742 85) 101),Z3999⟩,⟨Z922,(R u37 Z1971 37),(R u123 (R u121 Z3039 121) 123),Z4096⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),Z3545⟩,⟨Z459,(R u62 Z1519 62),Z2554,Z3914⟩,⟨(R u79 Z656 79),(R u36 Z1819 36),Z2812,(R Z4017 u20 20)⟩,⟨Z970,Z2019,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z4136⟩⟩,⟨⟨(R u65 Z126 65),Z1224,Z2387,Z3645⟩,⟨(R u106 Z505 106),(R u96 Z1586 96),Z2613,Z3935⟩,⟨(R u79 Z775 79),(R u101 Z1891 101),Z2855,Z4040⟩,⟨(R Z1041 u92 92),Z2057,(R u96 Z3308 96),Z4155⟩⟩,⟨⟨Z178,Z1331,(R u79 Z2418 79),Z3754⟩,⟨(R u79 Z543 79),(R u96 (R Z1655 u92 92) 96),(R u36 Z2664 36),(R Z3956 u78 78)⟩,⟨(R u96 Z822 96),(R u101 Z1932 101),Z2910,Z4060⟩,⟨Z1076,Z2181,Z3412,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425⟩,⟨(R Z190 u100 100),(R (R Z1339 u89 89) u122 122),Z2429,Z3773⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),Z2688,(R Z3982 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),(R u57 Z2926 57),Z4084⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1140 21),(R u37 Z2278 37),Z3496⟩,⟨Z405,(R u21 Z1461 21),Z2482,Z3899⟩,⟨Z600,(R u36 Z1771 36),(R u62 Z2767 62),Z4004⟩,⟨Z929,(R u101 Z1986 101),(R u123 Z3084 123),Z4124⟩⟩,⟨⟨Z88,Z1198,(R u62 Z2343 62),Z3608⟩,⟨Z471,(R (R Z1551 u78 78) u126 126),(R (R Z2567 u58 58) u178 178),Z3921⟩,⟨Z683,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2824,(R Z4025 u20 20)⟩,⟨Z1018,(R u36 Z2028 36),Z3231,Z4142⟩⟩,⟨⟨Z139,(R u57 Z1239 57),(R Z2404 u15 15),Z3668⟩,⟨Z520,(R u79 Z1596 79),(R Z2643 u113 113),(R Z3942 u78 78)⟩,⟨Z795,(R u101 Z1898 101),Z2875,Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3318,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1104 85),(R Z2218 u105 105),Z3443⟩,⟨Z333,Z1355,Z2444,Z3817⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1692 65) 101),(R Z2698 u100 100),Z3986⟩,⟨Z883,(R u101 Z1941 101),(R u123 (R u121 Z3026 121) 123),Z4088⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1144 21),(R u37 Z2287 37),Z3506⟩,⟨(R u1 Z415 1),(R (R Z1496 u89 89) u125 125),Z2486,Z3904⟩,⟨(R Z614 u92 92),Z1782,Z2776,Z4008⟩,⟨Z954,(R u101 Z1997 101),(R u62 (R u57 Z3112 57) 62),Z4128⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1216 96),(R Z2351 u42 42),Z3612⟩,⟨(R Z484 u42 42),(R (R Z1574 u15 15) u32 32),(R Z2590 u113 113),Z3926⟩,⟨(R Z695 u142 142),(R u37 Z1878 37),Z2837,(R Z4029 u20 20)⟩,⟨Z1031,Z2035,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4147⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1251 57),Z2411,Z3701⟩,⟨Z532,(R u96 Z1636 96),(R u36 Z2650 36),(R Z3947 u78 78)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),Z4051⟩,⟨(R u85 Z1064 85),(R u106 Z2158 106),Z3323,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),Z2255,Z3469⟩,⟨(R u79 Z343 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩,⟨Z567,(R u36 Z1725 36),(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨(R Z904 u20 20),(R u37 Z1961 37),(R u123 (R u121 Z3036 121) 123),Z4093⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1166 85),(R u101 Z2304 101),Z3522⟩,⟨(R u65 Z437 65),(R u62 Z1510 62),Z2541,Z3910⟩,⟨(R (R Z640 u5 5) u15 15),Z1811,(R Z2804 u126 126),Z4012⟩,⟨Z967,Z2011,(R u62 Z3168 62),Z4133⟩⟩,⟨⟨(R u65 Z116 65),Z1221,Z2382,Z3639⟩,⟨Z499,(R u96 Z1583 96),Z2606,Z3932⟩,⟨(R u79 Z771 79),(R u37 (R Z1888 u5 5) 37),Z2849,Z4034⟩,⟨Z1038,Z2051,(R u96 Z3299 96),Z4151⟩⟩,⟨⟨Z172,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3747⟩,⟨(R u79 Z539 79),(R u96 Z1652 96),Z2658,(R Z3953 u78 78)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u37 Z1911 37),Z2907,Z4057⟩,⟨(R u85 Z1069 85),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3328,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1129,(R u106 Z2265 106),Z3488⟩,⟨Z400,(R u21 Z1449 21),Z2473,Z3868⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u106 Z1758 106),Z2753,Z4000⟩,⟨Z923,(R u37 Z1972 37),(R u123 (R u121 Z3040 121) 123),Z4097⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1171 85),Z2329,Z3546⟩,⟨Z460,(R u62 Z1520 62),Z2560,Z3915⟩,⟨(R u79 Z657 79),(R u36 Z1822 36),Z2813,(R Z4018 u20 20)⟩,⟨Z971,(R u36 Z2022 36),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z4137⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),Z2388,Z3661⟩,⟨(R Z506 u78 78),(R u96 (R u79 Z1587 79) 96),(R (R Z2615 u59 59) u179 179),Z3936⟩,⟨Z777,(R u101 Z1892 101),Z2858,Z4041⟩,⟨(R u21 Z1044 21),(R Z2058 u100 100),(R u96 Z3309 96),Z4156⟩⟩,⟨⟨Z179,(R (R Z1335 u89 89) u92 92),(R u79 Z2421 79),Z3755⟩,⟨(R u79 Z544 79),(R u96 Z1656 96),Z2674,(R Z3957 u78 78)⟩,⟨(R u96 Z823 96),(R u101 Z1933 101),Z2911,Z4061⟩,⟨(R u21 Z1077 21),Z2183,Z3415,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427⟩,⟨(R Z270 u5 5),Z1341,Z2435,Z3774⟩,⟨(R u79 Z550 79),(R u37 (R u1 Z1672 1) 37),Z2691,Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R u57 Z2927 57),Z4085⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1141 21),(R u37 Z2281 37),Z3500⟩,⟨Z406,(R Z1470 u157 157),Z2483,(R Z3900 u20 20)⟩,⟨Z609,(R u36 Z1773 36),(R u62 Z2768 62),Z4005⟩,⟨Z932,(R u101 Z1987 101),(R (R Z3104 u92 92) u122 122),Z4125⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1203 u20 20) u32 32),Z2344,Z3609⟩,⟨Z473,Z1553,Z2583,(R Z3922 u20 20)⟩,⟨Z684,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2829,(R Z4026 u20 20)⟩,⟨Z1025,(R u36 Z2029 36),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4143⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R Z2406 u15 15),Z3670⟩,⟨Z521,(R u79 Z1598 79),Z2647,(R (R Z3943 u20 20) u78 78)⟩,⟨(R (R Z798 u15 15) u32 32),(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),Z4046⟩,⟨(R u85 Z1060 85),(R u57 Z2083 57),Z3319,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1105 85),(R u106 Z2250 106),Z3445⟩,⟨(R u79 Z334 79),Z1358,Z2450,Z3820⟩,⟨Z562,(R u101 (R u65 Z1698 65) 101),Z2700,Z3989⟩,⟨Z900,Z1958,(R u123 (R u121 Z3027 121) 123),Z4089⟩⟩,⟨⟨(R u1 Z45 1),(R Z1154 u151 151),(R u37 Z2290 37),Z3517⟩,⟨(R u1 Z417 1),Z1500,Z2487,Z3905⟩,⟨(R Z615 u92 92),Z1785,Z2791,Z4009⟩,⟨Z956,(R u101 Z1998 101),(R u57 Z3117 57),Z4129⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1217 96),(R u106 Z2356 106),Z3613⟩,⟨Z488,(R (R Z1577 u15 15) u32 32),(R (R Z2591 u113 113) u122 122),Z3927⟩,⟨(R Z696 u142 142),(R u37 Z1879 37),Z2839,(R Z4030 u20 20)⟩,⟨Z1034,Z2045,(R Z3261 u125 125),Z4148⟩⟩,⟨⟨(R u36 Z156 36),Z1288,(R u79 Z2412 79),Z3703⟩,⟨(R Z533 u15 15),(R u96 Z1646 96),Z2652,(R Z3948 u78 78)⟩,⟨(R u79 Z810 79),(R u37 Z1907 37),Z2895,Z4052⟩,⟨(R u85 Z1065 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3325,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1110 85),Z2256,Z3470⟩,⟨(R u79 Z344 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩,⟨Z570,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3997⟩,⟨(R Z906 u20 20),(R u37 Z1969 37),(R u123 (R u121 Z3037 121) 123),Z4094⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1167 85),(R u101 Z2311 101),Z3524⟩,⟨(R u65 Z443 65),Z1517,Z2548,Z3911⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1813 u100 100),Z2806,Z4015⟩,⟨Z968,(R u36 Z2016 36),(R u62 Z3178 62),Z4134⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1222 96),Z2383,Z3641⟩,⟨(R u106 Z500 106),(R u96 Z1584 96),Z2607,Z3933⟩,⟨(R u79 Z772 79),(R u101 Z1889 101),Z2850,Z4036⟩,⟨(R Z1039 u92 92),Z2052,(R u96 Z3300 96),Z4153⟩⟩,⟨⟨Z173,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2416,Z3752⟩,⟨Z541,(R u96 (R Z1653 u92 92) 96),(R u36 Z2659 36),(R Z3954 u78 78)⟩,⟨(R u96 Z820 96),(R u37 Z1913 37),Z2908,Z4058⟩,⟨(R u85 Z1073 85),(R (R u106 Z2169 106) u122 122),Z3352,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1130 21),Z2268,Z3489⟩,⟨Z401,(R u21 Z1452 21),Z2475,Z3895⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1761 u100 100),(R u62 Z2764 62),Z4001⟩,⟨Z924,(R u37 Z1974 37),(R u123 (R u121 Z3041 121) 123),Z4098⟩⟩,⟨⟨(R u65 Z70 65),Z1180,(R u62 Z2332 62),Z3548⟩,⟨Z462,(R Z1521 u32 32),(R (R Z2562 u58 58) u178 178),Z3917⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1825 36),Z2814,(R Z4020 u20 20)⟩,⟨Z972,(R u36 Z2023 36),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z4138⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1226 96),Z2390,Z3663⟩,⟨Z512,(R u96 Z1588 96),(R (R Z2616 u59 59) u179 179),Z3937⟩,⟨Z788,(R u101 Z1894 101),Z2859,Z4042⟩,⟨(R u21 Z1046 21),(R Z2059 u100 100),(R u96 Z3310 96),Z4157⟩⟩,⟨⟨Z181,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u79 Z2424 79),Z3756⟩,⟨(R u79 Z545 79),(R u96 (R Z1657 u92 92) 96),Z2677,(R Z3958 u78 78)⟩,⟨Z830,(R u101 Z1934 101),(R u57 Z2923 57),Z4062⟩,⟨(R u21 Z1078 21),Z2185,Z3417,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
