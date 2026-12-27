import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064547) (lf 57349) (lf 57349)) (lf 127005875298439) (lf 57179302821896) (lf 1007715)) (node (node (lf 756688309476966532) (lf 15302418532) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226791) (lf 5704933395) (lf 9335178535360133824700)) (node (lf 10256777044238822162438) (lf 105015642742935) (lf 69825364418639) (lf 3211559)) (node (lf 999887088542466190) (lf 17114325175) (lf 8121032805) (lf 83572547584016))) (node (node (node (lf 1089541) (lf 2064552) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 1925339) (lf 2056419)) (node (node (lf 927837190414786694) (lf 15435874388) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 118209782145159) (lf 16845873339) (lf 53332622934096) (lf 3277117)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 1941739) (lf 16912613392))) (node (node (node (lf 13221798021) (lf 105565330604086) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 14832738445) (lf 16712130743)) (node (node (lf 10134659219) (lf 876640) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 3195139)) (node (lf 972865490711134356) (lf 139101174472885) (lf 486445941139210276) (lf 3293521)) (node (lf 55528894341157) (lf 5704818693) (lf 139104127590573) (lf 15771828248))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 16040714383) (lf 2056315)) (node (node (lf 99516071190675) (lf 16643981419) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 53332555817045) (lf 3162391)) (node (lf 12684796045) (lf 11732417495893935570990) (lf 468430992672604198) (lf 3178861)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 140203773452495) (lf 688163)))) (node (node (node (node (lf 548871) (lf 12215189558) (lf 548871) (lf 548871)) (lf 97318121824421) (lf 745549) (lf 811059)) (node (node (lf 13758505101) (lf 1925187) (lf 13758505101) (lf 13758505101)) (lf 16040583343) (lf 14698602707) (lf 69827243663423)) (node (lf 10268893319) (lf 1107989974220161174) (lf 140202699612375) (lf 3162411)) (node (lf 999903581216882830) (lf 35738356260897) (lf 16712016103) (lf 98965710602256))) (node (node (node (lf 1409392645) (lf 12080144436) (lf 1409392645) (lf 1409392645)) (lf 483375) (lf 6241787981) (lf 1859763)) (node (node (lf 2951695242168969052172) (lf 2064468) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12953460909) (lf 51682885550102) (lf 17249067261)) (node (lf 18143619768329) (lf 1548349) (lf 1859683) (lf 3326271)) (node (lf 106113677861009) (lf 565315) (lf 1941613) (lf 11275534360))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 5436465223) (lf 16577781975)) (node (node (lf 12013756563) (lf 17046683744) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 16644776088) (lf 3293443)) (node (lf 155037179535378) (lf 12685058221) (lf 9003056068993060733092) (lf 3178845)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 1957999) (lf 1376291))) (node (node (node (lf 1677795335) (lf 12885778496) (lf 1677795335) (lf 1677795335)) (lf 4228259887) (lf 5436465169) (lf 17114833147)) (node (node (lf 99516071190661) (lf 17046683755) (lf 99516071190661) (lf 99516071190661)) (lf 1098977826827436180) (lf 1567303803656110156) (lf 3293463)) (node (lf 990895282853200012) (lf 140200686117051) (lf 127008828350631) (lf 3211631)) (node (lf 56628003266567) (lf 127008023044231) (lf 17248936173) (lf 786467)))) (node (node (node (node (lf 1335429) (lf 1376340) (lf 1335429) (lf 1335429)) (lf 97318121808009) (lf 12175328519692063703106) (lf 2056437)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605713) (lf 51132995624981) (lf 69827176546366)) (node (lf 118207768879239) (lf 1531963) (lf 14967038159) (lf 3309867)) (node (lf 53330676293657) (lf 35738289045536) (lf 15638241449) (lf 13087408144))) (node (node (node (lf 9463472261) (lf 12080382004) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 6241755149) (lf 16712114405)) (node (node (lf 7674638256168252850312) (lf 126458199326806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 119311441649815) (lf 17249067201)) (node (lf 17593863946248) (lf 1423171021246464044) (lf 1876069) (lf 3227975)) (node (lf 417827) (lf 1614019) (lf 13429720636300764741676) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 7449731143) (lf 141303956299993)) (node (node (lf 46730922074131) (lf 136354743648356) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 8255152219) (lf 3178761)) (node (lf 1794203) (lf 1564735) (lf 61029942616135) (lf 3293533)) (node (lf 125906229469349) (lf 1630279) (lf 13503516619794991923246) (lf 12214255651))) (node (node (node (lf 9739988966106397196292) (lf 139650862661696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449468967) (lf 6510223377) (lf 17114816699)) (node (node (lf 47830433718291) (lf 17047715966) (lf 47830433718291) (lf 47830433718291)) (lf 34638307680279) (lf 138553297944780) (lf 3326235)) (node (lf 14966595735) (lf 12953575599) (lf 8781695141208057757862) (lf 3309935)) (node (lf 100617059377319) (lf 5436399685) (lf 15906709681) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 15436415078) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 1695939) (lf 2056439)) (node (node (lf 11745239183) (lf 17047249022) (lf 11745239183) (lf 11745239183)) (lf 11879702697) (lf 50583239802900) (lf 141304358985919)) (node (lf 118209782145171) (lf 4228341787) (lf 53332690051153) (lf 3309873)) (node (lf 1319057) (lf 141300197728433) (lf 893035) (lf 125353990062096))) (node (node (node (lf 11074117765) (lf 15772057652) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14832738501) (lf 16443547829)) (node (node (lf 3422724115) (lf 16913186902) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 8191327264458147414166) (lf 17249018049)) (node (lf 119307280507017) (lf 139100906021045) (lf 486445941139456068) (lf 3244363)) (node (lf 1466531) (lf 1613893) (lf 16980484301) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 139650191573046) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 14966972615) (lf 1153058410315284696)) (node (node (lf 46732801155093) (lf 15772467302) (lf 46732801155093) (lf 46732801155093)) (lf 32988906012692) (lf 14967087323) (lf 3326223)) (node (lf 10403094669) (lf 69823350956087) (lf 56631493189671) (lf 3318163)) (node (lf 125905692565637) (lf 6912925767) (lf 16040911023) (lf 548899))) (node (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 114912791199888) (lf 9445872513900345131228)) (node (lf 47832446984211) (lf 30239925518358) (lf 53332690001999) (lf 3227941)) (node (lf 12819062927) (lf 140200551866551) (lf 1908841) (lf 3219847)) (node (lf 127005875314855) (lf 7047012361) (lf 1071986469257216176) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 17046683683) (lf 155653) (lf 155653)) (lf 6715398561535624495238) (lf 57179973926920) (lf 1007699)) (node (node (lf 9731940485) (lf 15435874371) (lf 9731940485) (lf 9731940485)) (lf 11745419407) (lf 6107619411) (lf 9445872510601273245884)) (node (lf 10268893331) (lf 135801968320663) (lf 12913153249393756520526) (lf 3227943)) (node (lf 999903581619568790) (lf 17114325167) (lf 15638257893) (lf 9663963152))) (node (node (node (lf 1409359877) (lf 17047027838) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 1187857) (lf 876628) (lf 1187857) (lf 1187857)) (lf 97318390276241) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 1253401) (lf 12819325083) (lf 53332622934048) (lf 3309885)) (node (lf 10805780625) (lf 1153027620231053472) (lf 1958123) (lf 139647641436176))) (node (node (node (lf 7231862348606289805445) (lf 12214362166) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 15906480269) (lf 17114783975)) (node (node (lf 10403094675) (lf 1925216) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 136903762043033) (lf 3227907)) (node (lf 972861642219094152) (lf 12953559213) (lf 9003074085041039229124) (lf 3162451)) (node (lf 55528894275589) (lf 6778560517) (lf 130307497500845) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 12885688384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 12147925139) (lf 16644923512) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 53332555767885) (lf 3211543)) (node (lf 846764701211852940) (lf 11732696719620923932718) (lf 495453140528185382) (lf 3244397)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 140203773452463) (lf 1335380)))) (node (node (node (node (lf 548883) (lf 12886278208) (lf 548883) (lf 548883)) (lf 97318121824393) (lf 647235) (lf 679987)) (node (node (lf 11610988677) (lf 1597547) (lf 11610988677) (lf 11610988677)) (lf 16040452239) (lf 14430134419) (lf 69827243532351)) (node (lf 12282175639) (lf 1107986125593821334) (lf 14967070935) (lf 3195179)) (node (lf 1318945) (lf 35738356162593) (lf 15638257833) (lf 100065222246416))) (node (node (node (lf 2483200005) (lf 13087703092) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 7315529805) (lf 1728691)) (node (node (lf 6493974569610265067656) (lf 17046683732) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686289) (lf 119311441748119) (lf 141304359002305)) (node (lf 18143619751945) (lf 35738222026805) (lf 6913040483) (lf 3350935)) (node (lf 1335331) (lf 581699) (lf 1639370194860933196) (lf 98966247473176))) (node (node (node (lf 4764803079) (lf 12214599734) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 6376005711) (lf 16577781943)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 1794139) (lf 3318163)) (node (lf 155037179789339) (lf 139100905971885) (lf 9003074083391570215076) (lf 3195229)) (node (lf 95119098552453) (lf 125907840311429) (lf 69826438291535) (lf 1376419))) (node (node (node (lf 13745036271621) (lf 15772155968) (lf 13745036271621) (lf 13745036271621)) (lf 7449485359) (lf 53331750412305) (lf 16980599003)) (node (node (lf 12147925125) (lf 17047576702) (lf 12147925125) (lf 12147925125)) (lf 9002857884217955877012) (lf 1567305453124878412) (lf 3326231)) (node (lf 990895282853150860) (lf 106115691372719) (lf 131407143297191) (lf 3244399)) (node (lf 56628540137479) (lf 963883583311200390) (lf 16040960177) (lf 1335392)))) (node (node (node (node (lf 1597573) (lf 14362673238) (lf 1597573) (lf 1597573)) (lf 128104984289445) (lf 1695949) (lf 2007267)) (node (node (lf 1216014783430647814) (lf 2064451) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1369121227842879504) (lf 46734814781461) (lf 69827176415294)) (node (lf 118209782161559) (lf 4228358203) (lf 17114587351) (lf 3326251)) (node (lf 53330676293649) (lf 35738154827808) (lf 136904835899561) (lf 9664364560))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 14027432133) (lf 16712114357)) (node (node (lf 7674638256168252833928) (lf 14362173526) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 118211661586583) (lf 17249050873)) (node (lf 17593863929864) (lf 12953559227) (lf 59930162520101) (lf 3342663)) (node (lf 811043) (lf 1630403) (lf 16980484325) (lf 13087473688))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 7449862223) (lf 141303956283609)) (node (node (lf 46732801122323) (lf 16913301604) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 6376087635) (lf 3211529)) (node (lf 12550627475) (lf 35738356244535) (lf 61029942616103) (lf 3342685)) (node (lf 125905424130181) (lf 5839118407) (lf 13503584176538449985582) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 688195) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 12396644407632502292496) (lf 141304224653501)) (node (lf 30238247673863) (lf 34638307581975) (lf 1826911) (lf 3244321)) (node (lf 14966841505) (lf 140200686117039) (lf 9076843046387410583718) (lf 3342703)) (node (lf 96218610196615) (lf 7047012421) (lf 17248886961) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 1376363) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 1794255) (lf 2023651)) (node (node (lf 13892722831) (lf 14362001492) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 46734747664404) (lf 9445881521099734106334)) (node (lf 12282159239) (lf 8254906427) (lf 53332690051105) (lf 3277107)) (node (lf 1581217) (lf 869299194305052832) (lf 909419) (lf 126453501706256))) (node (node (node (lf 13221601413) (lf 136351522422836) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 15906480325) (lf 17114800375)) (node (node (lf 5570207763) (lf 139652339056726) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 9076798002144061571222) (lf 1157564759124410560)) (node (lf 119307280490633) (lf 16980091067) (lf 486445941139456036) (lf 3260747)) (node (lf 1859747) (lf 5704884293) (lf 16980484269) (lf 125354526933016))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 16040714439) (lf 1121531563521933528)) (node (node (lf 46732801122309) (lf 136354877866086) (lf 46732801122309) (lf 46732801122309)) (lf 29140413874196) (lf 14967070875) (lf 3178773)) (node (lf 12684845205) (lf 69823350956079) (lf 61029808136231) (lf 3342687)) (node (lf 125906229436549) (lf 5839052807) (lf 17114718415) (lf 1597475))) (node (node (node (lf 92918464454789) (lf 786499) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 1728595) (lf 9445872513900345131196)) (node (lf 47832446984199) (lf 34088551759894) (lf 69825498701911) (lf 3309861)) (node (lf 14966841499) (lf 17114325179) (lf 66527500755045) (lf 3277179)) (node (lf 127004935774343) (lf 5436383241) (lf 1153052362329948336) (lf 16643981347))))) (node (node (node (node (node (lf 548869) (lf 17046986878) (lf 548869) (lf 548869)) (lf 8486285992611741450374) (lf 57179973910536) (lf 1007667)) (node (node (lf 95117487743109) (lf 15436636262) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 5839151123) (lf 2089087)) (node (lf 100615582834835) (lf 855784546461073558) (lf 12913288357932669026382) (lf 3309863)) (node (lf 999903581619568782) (lf 9371810785588751548590) (lf 136904835916005) (lf 10939924496))) (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 1679437) (lf 2056371)) (node (node (lf 44533509398537) (lf 1925204) (lf 44533509398537) (lf 44533509398537)) (lf 11879686313) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 18143619768341) (lf 16845889723) (lf 53332622835744) (lf 3326269)) (node (lf 12953329817) (lf 1153027620096835744) (lf 1925347) (lf 10200834072))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 8707854109071898083468) (lf 17114783959)) (node (node (lf 14161191059) (lf 16643981408) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 16644776150) (lf 3252619)) (node (lf 972865490711134344) (lf 139101174472877) (lf 9003074085041039229092) (lf 3277139)) (node (lf 10773132750418740527108) (lf 55531042086981) (lf 139104127393965) (lf 16912678936))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1712209) (lf 8523833403)) (node (node (lf 10268876933) (lf 2064491) (lf 10268876933) (lf 10268876933)) (lf 1098981675319574692) (lf 1567305453124927572) (lf 3227927)) (node (lf 990879889287708812) (lf 106115691405495) (lf 495452590436827174) (lf 3309933)) (node (lf 30239724199943) (lf 127008023109831) (lf 140203773255855) (lf 14362001443)))) (node (node (node (node (lf 9518817198302440767492) (lf 1376323) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 745551) (lf 67076786634802)) (node (node (lf 13758472325) (lf 1925315) (lf 13758472325) (lf 13758472325)) (lf 1450033) (lf 981902380672499858) (lf 69826438225983)) (node (lf 14429659287) (lf 1107989974220062870) (lf 17114587355) (lf 3244331)) (node (lf 35736342700049) (lf 35738289143856) (lf 136904835915945) (lf 105562780467216))) (node (node (node (lf 4630683653) (lf 12080283700) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 6241755205) (lf 9224480056518695862450)) (node (node (lf 7674566190327676371080) (lf 14362083414) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 122610110881991) (lf 17249067257)) (node (lf 17593863946260) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 303139) (lf 680003) (lf 1639370194860933164) (lf 100065759117336))) (node (node (node (lf 2617434119) (lf 125356540198966) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 7449747535) (lf 16577650871)) (node (node (lf 1220629) (lf 15301697636) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 6376104027) (lf 3326211)) (node (lf 1269907) (lf 16980091061) (lf 9003074085041038983332) (lf 3244381)) (node (lf 125905692598437) (lf 112163408068740) (lf 69826438291503) (lf 12080021539))) (node (node (node (lf 1677795333) (lf 136352327729216) (lf 1677795333) (lf 1677795333)) (lf 4228243495) (lf 6510223437) (lf 16980598971)) (node (node (lf 1237015) (lf 16913465464) (lf 1237015) (lf 1237015)) (lf 1098981675319459988) (lf 16980353243) (lf 3195163)) (node (lf 10805797015) (lf 12953575607) (lf 9076870068535266394310) (lf 3260783)) (node (lf 10846928735012479320070) (lf 1035941177349128326) (lf 16040927409) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 1376352) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 1679555) (lf 2007251)) (node (node (lf 9731956871) (lf 2064579) (lf 9731956871) (lf 9731956871)) (lf 106114751783081) (lf 51132995510293) (lf 69826371108926)) (node (lf 12282159251) (lf 4094124083) (lf 17114587343) (lf 3178801)) (node (lf 1297089473536073752) (lf 106115691421873) (lf 16712016041) (lf 117657408552976))) (node (node (node (lf 11074084997) (lf 126455917625396) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 14832771277) (lf 16980549861)) (node (node (lf 1204243) (lf 15772336214) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 122609976533143) (lf 141304224751809)) (node (lf 88520954929301) (lf 139101174472891) (lf 55531981545509) (lf 3162443)) (node (lf 1351843) (lf 1728707) (lf 15906676941) (lf 10201235480))) (node (node (node (lf 11208302727) (lf 136351656640566) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 14027448519) (lf 9445854497302812360920)) (node (node (lf 29138736029701) (lf 139653278580836) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 8255168603) (lf 3293449)) (node (lf 14698373275) (lf 69823350956091) (lf 57731273252903) (lf 3211615)) (node (lf 99517413499013) (lf 6912860231) (lf 17114718439) (lf 12885426211))) (node (node (node (lf 92918464454791) (lf 1597524) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 14027448465) (lf 141304224522429)) (node (lf 47830433718279) (lf 34088551858214) (lf 53332690034775) (lf 3178789)) (node (lf 12819062935) (lf 17114341567) (lf 9076870068535266164902) (lf 3252619)) (node (lf 127005338443943) (lf 4765294601) (lf 1153052362330144976) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 1925288) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1925327) (lf 2023635)) (node (node (lf 11745222791) (lf 786516) (lf 11745222791) (lf 11745222791)) (lf 12953460911) (lf 50583239688212) (lf 9445881521099734106302)) (node (lf 14429642887) (lf 4501284810151336230938) (lf 53332689952801) (lf 3309875)) (node (lf 10805780625) (lf 1153027620231151792) (lf 876643) (lf 15771762704))) (node (node (node (lf 11074183301) (lf 16912908340) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 13758931085) (lf 16712130791)) (node (node (lf 5570224147) (lf 15301640288) (lf 5570224147) (lf 5570224147)) (lf 3959873587) (lf 9076770979996205891734) (lf 3162371)) (node (lf 720660063086346376) (lf 106115557138605) (lf 468429893160960036) (lf 3293515)) (node (lf 1351717) (lf 6778626117) (lf 15906480301) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 13893165199) (lf 1153058410315186392)) (node (node (lf 10182836929063844724740) (lf 16913317990) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 32988905898004) (lf 9224371956933029675162) (lf 3227925)) (node (lf 12684845197) (lf 69823216705591) (lf 495453140528414790) (lf 3309923)) (node (lf 6641602578041397330052) (lf 6912794631) (lf 17114718383) (lf 1335363))) (node (node (node (lf 92919001325701) (lf 1597536) (lf 92919001325701) (lf 92919001325701)) (lf 11879702671) (lf 5839167571) (lf 9445872513900345000124)) (node (lf 10256632912558071889926) (lf 105015642841255) (lf 69825498701903) (lf 3326245)) (node (lf 14966841487) (lf 12819292335) (lf 7047274597) (lf 3309947)) (node (lf 100617059360903) (lf 7046995977) (lf 1153052362061512880) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 12080971828) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 647245) (lf 811091)) (node (node (lf 11611021453) (lf 876611) (lf 11611021453) (lf 11611021453)) (lf 12819226767) (lf 102157552558725185994768402) (lf 69827243663455)) (node (lf 118207768879251) (lf 1107989974220161190) (lf 12913288357382577635406) (lf 3326247)) (node (lf 999903581619536014) (lf 1581121) (lf 128108608659625) (lf 11275468816))) (node (node (node (lf 4630585349) (lf 105565196386356) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 5436448837) (lf 1859795)) (node (node (lf 2951623176328392572936) (lf 16643981396) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751766673) (lf 47834259308566) (lf 141304359002361)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 53332488618016) (lf 3277119)) (node (lf 12953329809) (lf 1597507) (lf 2056427) (lf 10939990040))) (node (node (node (lf 1543577607) (lf 12214501430) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 1695823) (lf 17114783927)) (node (node (lf 14161207443) (lf 2064480) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14564376728) (lf 3260675)) (node (lf 972865490711117960) (lf 16980123837) (lf 8707908163813707907236) (lf 3342675)) (node (lf 10773348923200854310916) (lf 55531042021381) (lf 9298226494919463764140) (lf 139648178307096))) (node (node (node (lf 1140924423) (lf 126456722931776) (lf 1140924423) (lf 1140924423)) (lf 3288719399) (lf 6510223439) (lf 13946306040904549089338)) (node (node (lf 12147957909) (lf 2064619) (lf 12147957909) (lf 12147957909)) (lf 1098981675319574676) (lf 1567305453124927564) (lf 3277079)) (node (lf 990895282853200020) (lf 12953575611) (lf 128108608413863) (lf 3342701)) (node (lf 56628540203047) (lf 118211393151111) (lf 9372022478413690945710) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 1597608) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 745539) (lf 2023669)) (node (node (lf 13758734477) (lf 16643981379) (lf 13758734477) (lf 13758734477)) (lf 35737416622097) (lf 51132995625029) (lf 69827176546398)) (node (lf 100615582834823) (lf 9076653868811560468630) (lf 140202699579599) (lf 3260715)) (node (lf 53328528744465) (lf 35738289143840) (lf 16712016101) (lf 9664225296))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 7315628109) (lf 16980582645)) (node (node (lf 7674638256168252850316) (lf 125358687682646) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 135804250415303) (lf 141304358969537)) (node (lf 13745371906056) (lf 1423172670715281452) (lf 15504023779) (lf 3211591)) (node (lf 319523) (lf 811075) (lf 1639370194860736556) (lf 105563317338136))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 6375989319) (lf 2039929)) (node (node (lf 29138736029715) (lf 15772450916) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 6241869907) (lf 3350935)) (node (lf 1532059) (lf 16980091053) (lf 1892455) (lf 3277149)) (node (lf 99517145063557) (lf 125357547602052) (lf 69826438094895) (lf 12080930868))) (node (node (node (lf 1677860873) (lf 16913006656) (lf 1677860873) (lf 1677860873)) (lf 3154436111) (lf 53331750395921) (lf 17114816731)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 16980353229) (lf 3244315)) (node (lf 12819112087) (lf 140200686117047) (lf 9076870068535266394278) (lf 3285391)) (node (lf 10847144907794593103878) (lf 1035945575395639430) (lf 17248936113) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 15302197348) (lf 1335431) (lf 1335431)) (lf 128104984289417) (lf 1925325) (lf 2007219)) (node (node (lf 113809185431687) (lf 17046683715) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 50583239802948) (lf 572024230268092478)) (node (lf 14429642899) (lf 8254890043) (lf 1144036915530088654) (lf 3211569)) (node (lf 1319065) (lf 106115691323553) (lf 1925227) (lf 9664462864))) (node (node (node (lf 13221568645) (lf 12080472116) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 15906513101) (lf 16980549813)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 9076798002144061571270) (lf 17249050817)) (node (lf 119307280507029) (lf 12685107381) (lf 57731139018789) (lf 3195211)) (node (lf 1368227) (lf 1859779) (lf 15906676909) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 16912924726) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 16040730831) (lf 1153058410315284712)) (node (node (lf 46730922074117) (lf 15435915366) (lf 46730922074117) (lf 46730922074117)) (lf 32988906012708) (lf 6376087579) (lf 3244303)) (node (lf 12684894363) (lf 35738356211759) (lf 61029808365607) (lf 3293535)) (node (lf 125906229502117) (lf 5302181895) (lf 16040911055) (lf 12886237248))) (node (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (lf 4058562945784431820814) (lf 14027432081) (lf 139104127525053)) (node (lf 47832447000599) (lf 34088551858198) (lf 69825498701915) (lf 3195173)) (node (lf 14966546583) (lf 12819325111) (lf 9076870067985174806694) (lf 3187075)) (node (lf 100616656707719) (lf 5436399625) (lf 1153052362330144944) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 16644374648) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 1794243) (lf 2023603)) (node (node (lf 13892968591) (lf 15301640276) (lf 13892968591) (lf 13892968591)) (lf 11879702673) (lf 1761367) (lf 9445881521099733975230)) (node (lf 14429905047) (lf 12819341499) (lf 53332555735073) (lf 3178813)) (node (lf 12953329817) (lf 1153027620231151776) (lf 1007723) (lf 136349106503696))) (node (node (node (lf 13221666949) (lf 139650057355316) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 15906611405) (lf 16712130775)) (node (node (lf 3025491222364862709779) (lf 15435874400) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3691405331) (lf 9076798002144061472918) (lf 3187075)) (node (lf 7969714099905612644488) (lf 12953559221) (lf 486444291670442020) (lf 3342667)) (node (lf 29140078338053) (lf 6778691653) (lf 139104127590605) (lf 10201423896))) (node (node (node (lf 13355901063) (lf 12885590080) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 16040845519) (lf 1153058410180968664)) (node (node (lf 10268876947) (lf 139653412798566) (lf 10268876947) (lf 10268876947)) (lf 99517816152213) (lf 1810525) (lf 3326229)) (node (lf 14832328845) (lf 69823216672815) (lf 495453140528414758) (lf 3342691)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 16040714415) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 16040468655) (lf 6107603027) (lf 9445872513899808129212)) (node (lf 10256777027746147745798) (lf 100617327796375) (lf 69825364451415) (lf 3162407)) (node (lf 855771900466610318) (lf 140200551833775) (lf 8121032807) (lf 3342715)) (node (lf 127005875364007) (lf 57179973926980) (lf 1153051262549885104) (lf 2064419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x128a333c59f0ccd 0x13e425148f387b2 0x187c18648f587be 0x3640964305860a) (w 0xb8c30b82ec861b 0x3ac0ea834905c7 0x23e6161830891ef 0x23ee07581cf05c5)) (q (w 0x90247ec47d0949 0x1a4a1b4c36906e6 0x184433f48ff8c06 0x36416c467f8d06) (w 0xb9a480c2b70d07 0x184c2a64903867e 0x1bd40e345478a8e 0x153600686bd0d7e))) (q (q (w 0x282482c20b0735 0x18a42b749078516 0x3dc09649098c3e 0x243603781309217) (w 0x1292487c60505ed 0xadc17b49118c16 0xb3416583849227 0x245e23e8498922b)) (q (w 0x43448cc6450975 0x384074801e9237 0x40c084801e923b 0x12e430e84be923f) (w 0x20f42d988328973 0x22a42d9889e897f 0x248e30c86789243 0x24961b383710481)))) (q (q (q (w 0x19f2493c52b0ab9 0x21ba494c6690d56 0x21c2495c6af0d4e 0x24ae49588f10d6a) (w 0x197632f860f0cb9 0x19f232fc7790e6d 0x11f4251492d8cd2 0x24c61c18240925f)) (q (w 0x21b2499c6a70ca9 0x24ac47688ef0d56 0xdd41b68858926b 0x24e61c08304926f) (w 0xc2249dc6070a79 0x150a49ec6470702 0x180c347493f8b66 0x250e23e849a9283))) (q (q (w 0x24f24a2c6690cf5 0x233c12049478586 0x25260da81c903a2 0x18a4a5c3590d25) (w 0x15ec45e494d83f6 0x1bb63bc86ec929f 0x5fa4a8c6e301f9 0x187c1734953832e)) (q (w 0x255e0cb813c92ab 0xb6a4acc2a10481 0x9bc17a495b856e 0xabc1d2426f84e6) (w 0x257e0cb818092bb 0x22ea4b0c3510721 0x20f24b1c63b0c7e 0x19fa4b2c6330c5e))))) (q (q (q (q (w 0x1b2c37449678b66 0x185c312867a8d97 0x25a631788a68dd3 0x1cf24b5c6371059) (w 0x8b420887110eb2 0x25be0fb830a92db 0xb9a4b8c6410cb1 0xabc1ce4973858e)) (q (w 0x25de0e482e292eb 0x25e631b83410cf9 0x25ee0cf83750745 0x25f626f83290cf9) (w 0x1c4e11686cf0e25 0x128a4bfc6470611 0x7dc182498191fe 0xc224c2c36d1307))) (q (q (w 0x182429e49878596 0xd3431b867c9313 0x246e289891a9317 0x1b924c6c197027d) (w 0xb0c17346e58eea 0x5ce0b984ba931f 0x3f4375c6cf0dd5 0x264e12882409323)) (q (w 0x22463fe8891003d 0x265627785b90cfd 0xb2c4cbc14d0195 0x7e432585749333) (w 0x26761a682e69337 0x9024cfc1f10609 0x1a9c32b49a186f2 0x26961b683089347)))) (q (q (q (w 0x269e0da81b7043d 0x9024d4c3590721 0xd9e1b8836704ae 0xc2a4d5c6630d25) (w 0x4f24d6c61d0c56 0x191c18549af833e 0x26ce27684229363 0x8b24dac60b0935)) (q (w 0x18ec32c47118e22 0x26e60fd8220936f 0x19e24ddc45b0bcd 0x172434a49bd8c2e) (w 0x270615783a2937f 0x247a4e1c6190cf9 0x247e08687e710f2 0x6e43e9864d0615))) (q (q (w 0x18dc4ce49c5836e 0xd1c1d2499d8586 0x7e440949c7834a 0xd6417a49c99092) (w 0x273606681429397 0x22aa4e7c0e5028d 0x136c28b49d18d5a 0x136e0c3817f08b2)) (q (w 0x1da24e9c60b05b1 0x27562e884110cbe 0x18144a549d786b6 0x13ec4edc9cb13b3) (w 0x277e334869a93bb 0x1c344f0c7750d85 0xd2c12049e3801a 0x279e17389e58672)))))) (q (q (q (q (q (w 0x104400689e10e71 0x27a631286a493c3 0xb5a4f5c1e305f1 0xb0c17449ed856e) (w 0x27c627d84a293df 0x1f124f9c3bf092d 0x1ec11149f58c5e 0x54427684dc93ef)) (q (w 0x27ee0a884dc93f3 0xbd24fec5bf0a89 0xadc17a49ff8c12 0xcec1a782409403) (w 0x26ca502c16b1407 0xc8c1c249b389de 0x1b32503c1870302 0x33424e46cd8d9e))) (q (q (w 0x282630385388d9f 0xefc1ff4a0b892e 0xddc12c8240941b 0xb0c47c82e905ce) (w 0x125c1dc8542941f 0x284e35987c49423 0x7c4b9c0e312e5 0x38c4ce4a1591f6)) (q (w 0x28661648240942f 0x280250dc0eb1339 0x19ac3164a1d86b2 0x108c2e28240943f) (w 0x19fc33e866b0cda 0x19522e2c9b31406 0x18cc32b49b3898e 0x288e31e86569443)))) (q (q (q (w 0xb6a509ca130ace 0x27d45094a25837a 0x284e289869a93eb 0x2192513c62f0cad) (w 0x6442914a29877e 0x28b61d983ea9457 0x28be030851308b2 0x17dc22a85bd0845)) (q (w 0x195a518c3b30bfa 0x18f4517869b0c22 0x1a6a517c56b0ace 0x195c32e8611095a) (w 0x28d60cc80b09467 0x197251bc45907d5 0x19c41204a39898e 0x28ee07b84a88ce3))) (q (q (w 0x27744044a3d89f6 0x28ee51d8840947f 0xe941d183431249 0xefc24e4a418336) (w 0xa340c889a89487 0x291e2328526948b 0xe7a524c6310cad 0x3645214a4b8336)) (q (w 0x1b14361800c949b 0x1b1631885428d87 0x1262527c19b030d 0x171a528c2db0c16) (w 0x171e2fb85fd086e 0x20ca529c14f0305 0x1c4c3b94a55877e 0x29662d485f894af))))) (q (q (q (q (w 0x1b0252dc0ed0259 0x174400687690ef2 0x6c407984fd0b36 0xbd417d894b0d22) (w 0x297e1df884c94bb 0xe42530c26b0721 0x7e44034a63851a 0x28641844a65904a)) (q (w 0xf3a533c1b703fe 0xb0c1724a698082 0x23ec163801e94d7 0x7d41204a6d85ce) (w 0x29c61a8869094df 0x1272539c0d912b5 0x13f43494a7581b2 0x278e4f1822c94ef))) (q (q (w 0x149a53cc1d714d5 0xee42a44a7b88e2 0x181416c4a7d837a 0x1c36386822c94ff) (w 0x2a0641181f910b1 0x1042541c6010a71 0xcdc12047398e72 0x1acc4784a858692)) (q (w 0x7d44114a878d5a 0x23c4475862f0b8a 0x27ea2e2c1b70766 0x17124fdc66f0a1a) (w 0x15ac2b3863d1466 0x19409945c587ca 0x171654385c49467 0x2a262b3863d144d)))) (q (q (q (w 0x2a22545c25905cd 0x36416d4a898d66 0x18bc3598656951b 0x2a463598a20951f) (w 0xc9a549c0c9059d 0x1bc3c34a95829e 0x2a662e08544952f 0x4ca54dc6050d25)) (q (w 0x125a54ec0d700da 0x298452e4a9f89c6 0x181415f8691153a 0x224c0f1854f1396) (w 0x297642b83590322 0x1af635f86bd0019 0x171235fc0cd05cd 0x7e441045c594ba))) (q (q (w 0x11e22e2c5c514bb 0x9842de83a50342 0xabc2fb85fd0b8e 0x1ae447386311042) (w 0x15ac2b3863d0cae 0x171443786b907ca 0x171e1b6839a8b8b 0x17164fa8a890b89)) (q (w 0x215c530c0f7094d 0x27d452e847d07a2 0x24ba54ec5c51172 0x3b42544aa189f6) (w 0x19c62d386709547 0x2a960d681b11519 0x125a553c4c70cb5 0x6841cd4aa98772))))))) (q (q (q (q (q (q (w 0x2ab60fc880a9557 0x24ac27d8a3b13e9 0x2a7435a85c510c2 0x2a7435a8aad07a2) (w 0x242c3538a809257 0x149251dc0d90322 0x27c451d4a8187f6 0xc9a51dc3d108fa)) (q (w 0x28744e44aad8592 0x1a9c0f18a3b1176 0x20fc4ee8a649393 0x29960f1882f1477) (w 0x285441183d113e1 0x1840db83b3069a 0x1a9c49589c914ca 0x27d42e28a9d0c5e))) (q (q (w 0x28544094aaf88fa 0x27245328aaf069a 0x6dc1d986a71256 0x171454e862f00c2) (w 0x19a434e492b93ea 0x18bc49589b29393 0x159c31e85c5153a 0x17441aa8a568b8b)) (q (w 0x24ae347869304ea 0x21224d9c2b705f1 0x1ad440549f5943a 0x7d44f28a6c94af) (w 0x279a532c62f036e 0x80e0db82030586 0x6dc0fa8a851429 0xe0435249e78c66)))) (q (q (q (w 0x29b630b8308942b 0xe6a54ec0d50265 0x17144544aaf8336 0x13cc25d45c59512) (w 0x2ac60308a2c9513 0xbe41a880ed09b5 0x21c05744db85ea 0x2ad615580ae9567)) (q (w 0x2ade40984fb1045 0x1ad43538a3b104d 0x130c0f1883d105e 0x25942b3863d0cb6) (w 0x28fc4114a3b8b8a 0x202c35384c31026 0x1ad4532820303fe 0x130c1f5841d03c6))) (q (q (w 0x24742b3863d0cb6 0xecc2e28061036e 0xecc4f388208407 0x107451d820300c2) (w 0x18f432d84c307d6 0x17142b380610766 0x159c31e865712ca 0x2a84423420392ca)) (q (w 0x204c5508822923b 0x18bc41049e79022 0x18f4261865b1477 0x28fe2e281f90ace) (w 0x18b2532c0790159 0x1a9c4f34ab9891a 0x7e451f83d114ba 0x28fe0a6895e93cf))))) (q (q (q (q (w 0x18f44f38a3b0cad 0x196a4f3c1f90ace 0x17142b3863d0986 0x78c4ee891c94bb) (w 0x80c0f189f507a2 0x217a48eca5d13ce 0x195c35a88611542 0x159c1e8863d123a)) (q (w 0xadc26d491d94ba 0x17140f1819710b2 0x117435389e70406 0x195c03083b307d6) (w 0x159c31e8a5d123a 0x130c55088b889b7 0x24761e8865b1152 0x2ae24eec14d02fd))) (q (q (w 0x53c549814d0d32 0x129c076895f030e 0x11f420d845908ba 0xf440db88a907d6) (w 0x23c416880610766 0x159c2b485c5123a 0x22e410189e70c7a 0x17140cb84db14ba)) (q (w 0x136e2b3863d0cae 0x1a6c2b4caa111e1 0xf4431e83eb08b2 0x18442b580610766) (w 0x136c31788a91172 0x1a66261865c87d7 0xfae2e2856707d6 0x21ba2b3c1a30165)))) (q (q (q (w 0x24760f186b9143a 0x215a4fac6b910dd 0x23c248ec62f123a 0x18542e2891d1236) (w 0x194c10189e70c5e 0x15a2101c4db07d6 0xfac10188b90d5a 0xf4426d862f1152)) (q (w 0xfae06684988407 0x12d61d984b5146d 0x1d5226dc0650279 0x141e28384110cbe) (w 0x129a2b4c08314c9 0xa0c05045c581da 0xe044f4893c8cbf 0x18c432d491b8216))) (q (q (w 0x279e319865a923b 0x9024f4c19d0161 0x2982199c3330686 0x28bc4644a3788fa) (w 0x10ec2a24a2f8406 0x129a532c54914bb 0x80c4644a9388fa 0x2ae435388c69573)) (q (w 0xc22517c203145e 0x10dc2fb4ab98216 0xf942634abb8bfa 0x15743008696957b) (w 0x129c303855c8d2f 0x2b0604f8184957f 0x902561c0990161 0x122c25e4ac58bc6)))))) (q (q (q (q (q (w 0x126a563c64d0232 0x126a564c3bf1276 0x14ac2af4acb9452 0xb140ef82e4959b) (w 0x18418542338466 0x17344b64acf80be 0x181c2b04ad18b96 0x2b56297856e95a7)) (q (w 0x26b418482810409 0x1540a24ad78c56 0x51c01a82e895b3 0xfc424b4adb81d2) (w 0x2b7e2d4867a95bb 0xe7c1d282a91249 0x2b8e52a849a95c3 0x15da572c1131389))) (q (q (w 0xcc0a04ae787a2 0x161448e4ae9828a 0x162432e4aeb8c7a 0x2bbe07382e295db) (w 0xe7c1d282a71249 0x19f431282e695e3 0x125c24d84df019a 0x189456f854095e7)) (q (w 0x2b7e17682e7037a 0xd941b582a90481 0x129a57ac39f074a 0xf642544af795a6) (w 0x2bee1e8856095f3 0xb8a57ec3650481 0x19ea57fc033006a 0x19ec4734b018b66)))) (q (q (q (w 0x2c161ec84a69607 0x15ca4c9c27b1325 0xb144c94b0780ae 0xbb61d282e705da) (w 0xb92584c6210d39 0xba2585c6130c52 0x32586c6130c52 0x190c2b746cd8d9a)) (q (w 0x160c3248572961f 0x95c2a54b118a5e 0x2c56100830a9627 0x268258bc099030d) (w 0x76c17449a186fe 0xa141834b198c72 0x191c334837f0d3a 0x23e4140830a9637))) (q (q (w 0x192c47c42818586 0x2a2e54582e8963b 0xdf41828283030d 0x2c862958560963f) (w 0x19843404b2387b2 0x283e1408a0e964b 0x2c6e1618b1b13c9 0x2aa593c6710d39)) (q (w 0x2a4a594c05500b2 0xbbc5724b2b87b2 0xd1419a824095cb 0x2cb413f89c8965b) (w 0x2cc6297856c965f 0x19c2599c36d0609 0x2cd6351869f0bba 0x2cde161810b1279))))) (q (q (q (q (w 0x19e459cc6210a95 0x9041bd869e9677 0x168433d4b3d8ce2 0xe7c17382ed0c4a) (w 0x186435142ed8682 0xefc46946a18d42 0x241e23089068d47 0xb3a32fc0590cbd)) (q (w 0x168c2f342cf8372 0xfb61d983ec8bcf 0xf32246c3b50919 0xec41e743cd8762) (w 0x81e0db8206879f 0xfba102c1b70409 0x6d40ef43ef8766 0x7760da81dc83bf))) (q (q (w 0x26ea0f0c1b503c1 0x18cc53549bb8b46 0x2d0632088f8967f 0x27ba534c3b114d1) (w 0x190451049ef8c66 0x264e0da89929687 0x16c22d5c5990b55 0x16642d745b18b32)) (q (w 0x16b62cc85ac8b5f 0x7ba0f6c1af03d9 0x6c416041ef835e 0x121e1d684868583) (w 0xf8a1e4c3a90791 0x6b40e243e38756 0x174e2cd85d2838b 0x14b22e8c59b0ba1)))) (q (q (q (w 0x6b40e3452d8b3a 0x261608d8984838f 0x2a624fec63513f9 0x190455c4a998c6a) (w 0x15a60d185689573 0x2c8a536c64114d9 0x18d459d4b238afa 0x299e3258a669677)) (q (w 0x8ca518c2351461 0x6845784233847a 0x2b5e30e8ad695e3 0x2b421ccc399165d) (w 0x18dc5794ad18b36 0x2b7e31b8ade95e7 0x322a6c1ad0a99 0x1b0400646c98d92))) (q (q (w 0x36363800c8d83 0x8b2363c7090459 0x1c3c11647098e16 0x1c2e38d82c0845b) (w 0x1042160c71d0581 0x1cdc208470f8e6a 0x1c7639d84108e37 0x104239ac73d0821)) (q (w 0x1d1424344118e7e 0x1cee3a384868e6f 0x14b2243c743090d 0x1d74296473d8ebe) (w 0x1cfe3bd86668a5b 0x199a3a1c77f0ccd 0x1ddc37046678efa 0x1bfe3bb86fe8dc3)))))))) (q (q (q (q (q (q (q (w 0x1c3a363c7770d8d 0x1ddc243470f8eee 0x1bde3bc86f6890f 0x1b023a2c7790e95) (w 0x1de438446c18ef2 0x1c6e3bc871a8e13 0x1be236ec7750db9 0x1dd438146f98eea)) (q (w 0x1cc63ba87308e07 0x323a3c76f0ed9 0x1dbc116400d8ede 0x1c763b7871c845b) (w 0x1d0236ac7590da9 0x1d643a847418eb2 0x1d463ac87568e97 0x1cd2364c7590d91))) (q (q (w 0x1cac39447358eb2 0x1b6639586d88e53 0x1bc237ec72b0df9 0x1cac38346f18e56) (w 0x1b7e39586de8e0f 0x7a392c72b0e49 0x106400f472b911a 0xed61da801e8833)) (q (w 0x7a1d8c3b1003d 0x222c00f47578fb6 0xe9e1d3801e8eb3 0x7a1d9c3b3003d) (w 0x105400f43b7876e 0x107e20f801e882b 0x7a3aec80f003d 0x21d400f475f9102)))) (q (q (q (w 0x1dbe42e801e8edb 0x7a3bac895003d 0x21e400f47779132 0x1dee422801e8ef3) (w 0x7a3bec885003d 0x21f400f477f8f66 0x1f6e415801e8f67 0x108a00fc791003d)) (q (w 0x1f7c211401d803a 0x4e00984228f23 0x1e4200cc0190845 0x1fe439544238ff2) (w 0x1d5e0d587568e57 0xe9a3acc7f70eb1 0x6ec1db43a78fba 0x1cf60d9873c876f))) (q (q (w 0x1d72296c1b30a59 0x1fbc3af475d8f96 0x1db63f1876c8ebf 0x1dd23b7c7d70edd) (w 0x20143bb47759002 0x1de63f387788eef 0x1df23bdc7d30ef5 0x1e9c3bf477d8fe6)) (q (w 0x1e463f587b28eff 0x7a3d9c7cf0fb5 0x299c182401f8f0a 0xe561ca83988f0b) (w 0xb5a1ccc60905b5 0xae44f147db9312 0x7444847df8576 0x203e47180130032))))) (q (q (q (q (w 0x20ae08781050761 0x7e4422c64b0ae5 0x87c12881e090bb 0x21e615b82d890eb) (w 0x20d243ec9a112fd 0x17542fb488187b2 0x1b0a445c58b110b 0x1294254848507b6)) (q (w 0x22561df88d4911b 0x226616181cf05d1 0x160446a49898c6e 0x2cbe2c0884c94cf) (w 0xed25a2c581113d 0x20ca5a3c9ad03ee 0x16044694b498b02 0xc1c1bc89929697))) (q (q (w 0x162c4848221043e 0x2d360fc86470baa 0x17545a7c1f90add 0x191c2c8852f16a3) (w 0xe541b983a296a7 0xa9c57e4373965a 0xe561d2839f0536 0xe7a57ec36b0745)) (q (w 0x2ca4185437386e6 0x2aa5aac64d0242 0xb925abc27b050e 0x8cc1628b59807a) (w 0x120423f89e08467 0xb8c0de853c93c3 0x127424b80cd0c0e 0x2d7627984c096b7)))) (q (q (q (w 0x1a7a5afc9b505b1 0x9740ef4b618cd2 0x189417282e7007a 0xb9a5b1c67f0cfa) (w 0x902119c2c50466 0x1b0a14dc2a70536 0x13dc4d54b6581de 0x1a26344860c9357)) (q (w 0x2a525b3c0e30ed9 0x2dae3368b69858a 0x2db62e484f30d35 0x19ac285848913f1) (w 0x122c08b80ca93f3 0x2dbe071814d058e 0x2dc6080800d0dcd 0x16c25b9c12505ed))) (q (q (w 0xbda2d8c7350eca 0x2dde0778b75857e 0x148a5bcc4e1092d 0x2d825bdc4e109ee) (w 0x2d825bec6450a26 0x182c17b4b7f8c8a 0xcc411687209703 0x144c1ba8b7e8663)) (q (w 0x9440ef4b838d56 0x2e16279869283bf 0x1dba5c3c43f0cf9 0x2e260098019003a) (w 0x12625c5c60505e9 0xdd41d04b8d89be 0x25404380aa971f 0x2d960798b649723)))))) (q (q (q (q (q (w 0xc4c1b1822d0e4d 0x1c9e15e860c86c7 0x1a425c9c5110971 0x125a5cac26904d6) (w 0x1a525cbc3ad0752 0x25125ccc26904d6 0x1d842d74b9b8d56 0x9242158b9d8e1e)) (q (w 0x16645ce4b9f8b32 0x2e525d0c249173b 0x2e2e13482671716 0x1c525c7c6b1171d) (w 0x9242d74ba38d8e 0x2e9e35489de974b 0x2dfa5d4c38116c1 0xcf459a4bab8d52))) (q (q (w 0xcf6358836f073a 0x2eb609081190ee9 0x2ebe134826705f5 0x15825d8c19b171d) (w 0x99c5664bb3809e 0xf144f04bb584d6 0x2ede5cb8499093a 0x2ee622784530ab9)) (q (w 0x1a7a5d9c04d1765 0xe043228bbb8a26 0x144c4784bbd8cd2 0x2f062958538977f) (w 0x2f0e31b834114d5 0x2f1642b86b71081 0x2f1e216842f0a81 0x1b0c3a780d109d1)))) (q (q (q (w 0x216a5e4c7390e3a 0x19f25e5c8930d6e 0x2e825e6c2eb0c4a 0x1c4c3b34ba1885e) (w 0x1a3a5d2c599174a 0x1a4a5e7c59f0b36 0x21c25e8c3550cca 0x23c25e9c6a90d6e)) (q (w 0x2f565e9886f0d62 0x2f325ebc42f0a71 0x14ac5d94bcd8c6e 0x2f6e194838e97b3) (w 0x1a3a5eec5a90cf1 0x2f7e27e8525089a 0xec25f0c51310b1 0x11c42024be38082))) (q (q (w 0x2f9e213849697cb 0x22a25f4c5d50d49 0x3340b34beb8c6e 0x2fbe1a8869297db) (w 0xc3a5f1c1b517c5 0x21ac5c44bf1823e 0x109c2158a0a9713 0x2fce3b585d08857)) (q (w 0x14e25fac39110b5 0x1a425fbc5990b3a 0x16ec4a24bf98cca 0x2ba5fdc6370696) (w 0x118a5fec09b08ea 0x26c23a85d707ca 0x1aa44964bff8a22 0xe82600c637125b))))) (q (q (q (q (w 0xdd40cd8b350552 0x1dcc2e84c038d62 0x21c2dd8262980b 0x17640ff856e980f) (w 0x302e3548bfa9813 0xdbc19e82a91669 0x1de219ec6b10c8e 0x22d400e80130032)) (q (w 0x2fec4d0869e981b 0x25b2607c6690d52 0x13b44074c1197a2 0x19b43404c1389de) (w 0x27664ec82f6982b 0xaa414e8369164d 0xf0c2004b278d62 0xacc0d083a0982f))) (q (q (w 0x306e336867a9833 0x2cf260ec44b0a45 0x2fec5bf89df0512 0x30862ec8574983f) (w 0x9044f285bb0cf5 0x30961c18b349847 0x1cd257dcafb0981 0x1ce2613c4fd09ee)) (q (w 0x2de2614c4fd09ee 0x144c44b4b7988fe 0x1acc1a689949857 0x30be08f893c985b) (w 0x148a618c6a71289 0xa741204c3389be 0x11c42924c358552 0x6e40da82e4986f)))) (q (q (q (w 0x2fee5fd83689873 0xe9261dcc350739 0x189c2b94c3d834e 0xcfc61c4c3f8982) (w 0x27661ac89d89883 0xbbc25989c515ad 0x2b5e5ac82e68967 0x30ba5acc48b0769)) (q (w 0x2240b54c438586 0xa7c04c80ae988b 0x17741c1869c988f 0x30ee1198c3a9893) (w 0x2f92625c73307c5 0x113c2924c4d80de 0x1bf40e24c4f87fe 0x313e2338c4e98a3))) (q (q (w 0x21ca5dacbb50721 0x144c3524c53972e 0xeac1d483fe98ab 0x31665dc852498af) (w 0x149a62dc3d507fd 0x2e8c1494c1d983a 0xd5c0f382f49747 0x317e0f582f898bb)) (q (w 0x1c4438686c916ca 0x1134224855c98c3 0x1dba62ccc5918c7 0x2c405980950106) (w 0x319e15a860c98cb 0x2ba634c7690ba5 0xc1a635c0b10062 0x142425b4c6d83e2))))))) (q (q (q (q (q (q (w 0x31c612681c498df 0x12725a8c58b16a1 0x15ba639c3c701ae 0x18ec342856d145e) (w 0x12d602f84b4945f 0x31d631f84c30cb1 0x31de00686e701f9 0xb9a63cc18f186d)) (q (w 0xa1c0504c7b81ce 0xbb263ec1830302 0x191c4e442ed8c6e 0x1236246862c98ff) (w 0xdca640c5b30cf1 0x2bf21b9c36f0c8e 0x2bd419a8b2d186a 0x320e1ec881895eb))) (q (q (w 0x2c9a58ac64b1629 0x1002593c6430baa 0x1545834c85877e 0x26de35789b6960f) (w 0x2e6a643c5a90a71 0x1774596839d0bd6 0x1aac1b94b9b9392 0x322635589c886e7)) (q (w 0x51a57ac6b715e9 0x1ad432c4c8b80f2 0x1cc3ae4c8d8c5e 0x18bc3598658991f) (w 0x44c4d684bc9923 0xe7c1b3867a9927 0x208a1b3ca41068e 0x11641f64c958c76)))) (q (q (q (w 0x122c64bc4bd0976 0x4240a24c998c7e 0x206264dc073033a 0x2c342a44c9d8afe) (w 0x241e48386a4993f 0x241a650c0870165 0x2b4c47949078c4a 0x3b418281e315a7)) (q (w 0x1512651caf906a2 0x195a652c5b703ae 0x1d72653c63d0b12 0x15ba654c0df01ca) (w 0x1512655c56d0406 0xf645504cad8a5e 0x32c62c78656995f 0x11f44794cb38d5a))) (q (q (w 0x39403c813c996b 0x26413c80aa996f 0x32ee071875c9973 0x32c265ec1e31645) (w 0x11942fd4cbf8d66 0x14bc6554cc18b52 0x195a661c63d0b0a 0x2e72662c63d0b0a)) (q (w 0x3d43664cc7849a 0x1ce4208888d01e2 0x16cc4918cbe9993 0x1be439c49238c62) (w 0x1a8413f83329997 0x29040cd8375073e 0x33361df853c84ff 0x126a667c2790409))))) (q (q (q (q (w 0xd2453c4cd1877e 0x334e0758b1894f3 0x32ea66aca090935 0x5dc0b24cbb81d6) (w 0x13d4291417182e2 0x1334269849882ef 0x6bc0d882f499af 0xeb41d58a6099b3)) (q (w 0xeb406c849a99b7 0x14fc43f4cdd8752 0x19fc0de85a90b66 0xebc1d486b7179a) (w 0x137c066833f1126 0xea41d68c530936 0x225a29fccdd1052 0x1f44e74bcd86b2))) (q (q (w 0x33862c683ec99bf 0x21ca671c1910259 0x336c43b4ce58936 0x33a62ca880c99cf) (w 0xeb4675c2b70c19 0x27c444b4ced875e 0x33c62ee86a099df 0x33ce350828b030d)) (q (w 0xe3a67ac22d0e7d 0x19e419486a9179a 0x160429c4bcd8d02 0x16a42d9887f19ef) (w 0x2fa267cc3af0752 0x15944418be98c86 0xebc20583ab0ba6 0x2645024565912e)))) (q (q (q (w 0x281644487dd0106 0x183439f87470ac9 0x129c27982f105e6 0x21cc4498669125e) (w 0xd5c1ac8353112e 0xebc1d683ab06a2 0x27c0c342f1881e 0x23412080130706)) (q (w 0xca41d3816b0116 0xe3c0a78197029a 0x146c44b84f301da 0x27c449784a709be) (w 0x21cc4a180cd18a6 0xeb444487dd0756 0xb8a046c2f10752 0x175434d409f83a2))) (q (q (w 0xeac4f842f18c86 0x5440464565875a 0x33d2046c85b1086 0x2804195860d04ce) (w 0x137c6008829056e 0x1f641d6868518a6 0xca420783af110e 0x224c1c8838f048e)) (q (w 0x3fc372870c881f 0x221c3ec89130656 0xcc267ac00b0012 0x2e2c67a88870fb2) (w 0x48c1c78391048e 0x1c9e18b872699eb 0x33d467dc3af075a 0x103c44b4cf5871e)))))) (q (q (q (q (q (w 0xa7c055440f99ea 0x137c0b58a051406 0x20c03c889318a6 0x1e3c0a683a701ca) (w 0x22243ee818b0326 0x30ac5d58892940b 0x103c1a88359112e 0x21dc42d887b140a)) (q (w 0x236421887b011a 0x103e1d683ab094d 0x314a502c94310e5 0x8242b74c2b89be) (w 0x33fe0e7880c99fb 0x19fa680c0650801 0xabc4e34d03868e 0x20341c388931796))) (q (q (w 0x341e157897a9a0b 0x67c0a04d098d62 0x232686c0ed1a17 0xd04171408d9a0a) (w 0x33fe67f83a69a0b 0x18dc67f80c905cd 0x3264498d050682 0x339267fcb211105)) (q (w 0xea41d680c9019a 0x176c28a86a08193 0x1ec466e887299cb 0x3260648829011a) (w 0x18d433483450cf5 0x19843064d058b82 0x34461d783ad1a1f 0x19e2689c6f9038d)))) (q (q (q (w 0x300268ac4df0b72 0x20a41a68c5309be 0xcc268bc7b119ba 0xe3c5c58cfb048e) (w 0x225c1ac8cfb8722 0x1f6466e8d171a33 0x1ec442d8191110e 0x324449887b10e6)) (q (w 0x4fa046c843011a 0x326072816b0062 0xe3268bc6691891 0x1bc0994d1b86b2) (w 0x347e0cf839e9a3b 0x348625d84590979 0x4f25c2cb850975 0x34960ce8d2380fe))) (q (q (w 0x32ca693c359071d 0x103c43b4cb38c62 0x2032694c0ed021a 0x162432a4d2b8b1a) (w 0x17c25d4d2d8c7a 0xf9c25c4d2f896e 0x18fc32b4d31823a 0x33a444986b30c5e)) (q (w 0x20a454888929a67 0x34d62d985449523 0x27f469bc3cd0a91 0x34ee49788729a73) (w 0x34f632b862f1125 0x33bc356863d1a56 0x34cc43b83ad0756 0x159435688969a7f))))) (q (q (q (q (w 0x34fe69f887a8acb 0x1e3c158809513d1 0x27a603b846508e2 0x15f432b863110fd) (w 0x18ec4f483ff0af2 0x336c4f887b1112e 0x20341d483ad0756 0x210c6998877011a)) (q (w 0x159443d8d3f1106 0x34ce699887710f6 0x2c412a83231261 0x67404a80ad030e) (w 0x119423880650f1e 0x1f741d58c570802 0x2b5212ac3a91112 0x21fc32185d503f6))) (q (q (w 0x15fc2c0880d1106 0x3b427982550af2 0x336c3d8840f0946 0x88212ac3ad0756) (w 0x954677432380ee 0x223c04683ad0756 0x224a12ac8431a66 0x337468c89318d52)) (q (w 0x2f2c0c888870fb2 0x346643987b11086 0x174267ac35919e9 0x315c3a382710aa6) (w 0x3fc30286e705ea 0x147c4ec86930d2a 0x33d44398b970a36 0x2c004840b06b2)))) (q (q (q (w 0xe6a005c8970246 0x2c5e5440b924a 0x210c12a8d191262 0x20344f48c568017) (w 0x19e431a887f0b02 0xd3441482b71a22 0x2e5c26f8cf90cfe 0x223c04688731126)) (q (w 0x95600588431a66 0x20a22a9c4650a41 0xeb41a38cdd15e6 0x1ec443988930752) (w 0x18642648d2e9263 0x13cc4a549e98c46 0x1984334889713d2 0x262a498c93110b6))) (q (q (w 0x21cc66e88291856 0x9543d8808d1262 0x224c4218d330016 0x210c12a87b119ce) (w 0x23631a8c808017 0xd6444387d919f5 0xfa40fd8b1084ab 0x27a6084813c9263)) (q (w 0x21ea579c33f013d 0xabc2ff400b8016 0x339e0e882e89903 0x32a67ac5911019) (w 0x41c07082c70916 0x33ee3368c3499f3 0x17ea60dc5b31835 0x14bc2a44d1984f6))))))))) (q (q (q (q (q (q (q (q (w 0xea41d584009a67 0x2c0631a8b009a7f 0xadc6a0c35905ed 0x34ba6a2c0f71a87) (w 0x163432d4d2f8912 0x35262ca865c9a8f 0x33a432e86b31125 0x20342ca8d3c9a97)) (q (w 0x21ec26188770aca 0x18ec67745659a96 0x352c26188770aca 0x159643d83ad0756) (w 0x15943d88cdb1085 0x11dc04480b299df 0x224c1a689669a7b 0xd345804d4b89be))) (q (q (w 0x33745484d4d8cd2 0x18fc40688730b2a 0x15943d88cef10ee 0xd3460088969523) (w 0x644629825509be 0x20a443d88431126 0x14fc42d4cef99ba 0x115c2fb453f99de)) (q (w 0x14fc4394cef8bfe 0x345e3548d168a7f 0x1f645d14d4f8c8a 0x1aa460f47d9910e) (w 0x2e8e2ef85f6910f 0x307e03b807d074d 0x35460d280e702cd 0x280c0b380cd1409)))) (q (q (q (w 0x1f740cb81830706 0x1ec400583a91112 0x225c4498c2b0a7e 0x13cc20780ed13e2) (w 0xeb443d83ab0946 0xebc1d48cf6881f 0x28162d48a91111e 0x1aa433f8d4f1405)) (q (w 0x224c61588890fba 0x2fb2207c40f10ee 0xea41d6849b032e 0x30ac29f87b10016) (w 0x9143ec4a9190e6 0xe3416b81930fb3 0x19945018265071e 0x21ec44487dd19da))) (q (q (w 0x225c1ac82b71126 0xca44218a05081e 0x2f2c6814a919522 0x224c6158a9110b6) (w 0x95444b4a05940a 0x59c0c58c0104ab 0x1ec4005834d01ce 0x20a44498c2b0a7e)) (q (w 0x216a548c843140a 0x2c1a68a911aa2 0x224c615853f0f62 0x14fe43f8a051052) (w 0x30045e5818b04a9 0x3341a68d4b02ce 0xb444398c530936 0x30ac00583a9075a))))) (q (q (q (q (w 0x2e42188930a7e 0x64c1c682670fb1 0xb5c5e68359143a 0x19e433283291796) (w 0x33b468888970d02 0x2c41482b7081e 0x18d4615884310f6 0x2e449853f0b66)) (q (w 0x12ea12ac631197d 0x12ea207c4890a16 0x16cc449453f8912 0xeb44e6849a8fb3) (w 0x2c08988730752 0x152401a83a69087 0x185c31482cb00aa 0x27360058309060a))) (q (q (w 0x7e460f82cb0615 0x34fc2bf8883101a 0x19400581130c9a 0x193448e888f1086) (w 0x33451248438016 0x18a40a18549140b 0x24f44e682b50c2e 0x3b444b86470702)) (q (w 0xeb41d584a713e2 0x273642188770016 0x2c27d8b37112d 0xeac4e688291a76) (w 0x210e43d884310ee 0x20324e6c1f9043d 0x33d44214a918b0e 0x44c25388769087)))) (q (q (q (w 0xd441c64bcb81da 0x24fe31a893e979b 0x1f6629787d90a85 0x2a443ec86351125) (w 0x6941a88bf48fb3 0x2c09e83050316 0x2fb6326830e9523 0x7b403886d50e09)) (q (w 0xbbc0048005014a 0x78c1388a910016 0x15842ae8c57019a 0xeac69f80650936) (w 0x48c1d783a9075a 0x1aa433c40058afe 0x2631a86690b66 0x21ca36ac2710ba5))) (q (q (w 0x191c50a4005800a 0x1a942f4854297eb 0x189430b86290d3e 0x13cc3238381127a) (w 0xeac4f884a3112e 0x122f4c00b075a 0x1f663ec88831a52 0x21ec43b858f0bd1)) (q (w 0x34a43ec888f0986 0x1a9c32c45e99086 0x7e467f47d98c5e 0x246a600c1e31087) (w 0x13cc27d88970baa 0x220c251800b0c96 0x24e248dc3ad0756 0x30ae44b80ed03c6)))))) (q (q (q (q (q (w 0xeac4f884a71642 0x246c2bd800b075a 0x14e426f8bdc9237 0x129c615856097bb) (w 0xebc1d683ab13e2 0x224a615c57d0016 0x30ac4418589151e 0x2c48d888f0c82)) (q (w 0x30ca48dc5e910fe 0x210c4064c2b8316 0x78c2c0800b0756 0x8641468a909087) (w 0x126c29e80cd037a 0x203418582cb183e 0xebc1d483ad1086 0x19342c088730016))) (q (q (w 0x246c43b800b0226 0x20322f4c5e910fe 0x12f422c806119c2 0x185c315865b0976) (w 0x44c32683050612 0x50a421c4c30016 0x83c64c83a701ca 0x196c695880d03ee)) (q (w 0x130c00581130c9a 0x246c43b85e9111e 0x2b3c10183ec8287 0x185425d84bd08b2) (w 0xbf426181130c9a 0x17a444788430016 0x50e0a1891b10ee 0xc2c30b8ce90cb5)))) (q (q (q (w 0x2c089864d0286 0x21dc2f4888f0986 0xc220a1c87b1236 0x7e418542038c56) (w 0x15402b8c928bd3 0x2f3418248438c9a 0x2c1d58c009237 0xe043548b609523)) (q (w 0x16245474bcd8c8e 0x1044e6880c9803 0xa2412049cd806e 0x73418583050592) (w 0x2c44487dd03f2 0x324e26f868098a7 0x314c1658c1f043d 0x20340fc856f0616))) (q (q (w 0x192c0a187dd1056 0x2c4e6852f0016 0x18e4174482b8286 0x223a60fc2c3139b) (w 0xeac5e58565000a 0x16441800b075a 0x18e40e880e105d1 0x164441580049107)) (q (w 0x42c09e4005901a 0x11c4158878e9057 0x16045488c570432 0x15944478a69101a) (w 0x141e7803710fe 0x1572002c87b0286 0x16dc2a241438afe 0x1e3e0e88c1e8acb))))) (q (q (q (q (w 0x240a43fc34d05d5 0x242a481c2c3019a 0x244417c4a9181b2 0x4c00e876c9797) (w 0x2da2629c8a50032 0x19c45428b6986f6 0x315e155829f0482 0x12e425d83e916b1)) (q (w 0x2544a64b598c92 0x3943b6494d87d2 0x2dc4f14cbf81be 0xbd462e82f906a6) (w 0x74416282e493c7 0x256614a895899c3 0x280c2ec82990bed 0xa641104ce98cfe))) (q (q (w 0x192c1834ced83ea 0x33de321856c99eb 0x15bc2b886491459 0x10bc266841099ff) (w 0x175432185749a23 0xd741af896c9a53 0x77602081dc9a57 0x15742b0827103d9)) (q (w 0x34fe297885c9a77 0x352e1a386b70cfd 0x30561208a031829 0x353e06980db0d99) (w 0x19a41c186a71775 0x6400e877e9777 0x31fa6a8c7c10026 0x244417b4c7f9342)))) (q (q (q (w 0xc7c120491181ee 0x19f433c82611aa7 0x355e08583049aab 0xe601c80310431) (w 0x356601e80330431 0x31ba3efc7df05b1 0x2632637c6450912 0x13140a0498d8212)) (q (w 0x35761f885209ab7 0xbc63b4d5f8946 0xb6416e82b70576 0x161c69f4c77892a) (w 0x344e689870c9a7f 0x3ec17c8051094d 0x18ec4e588029ac3 0x199a6b1c1b1035e))) (q (q (w 0x13ec47e4d658e6a 0x1e0c69287c89acf 0x1ffa6b4c1930f07 0x164c3e44d6b8d66) (w 0x6bc17c4d6d8fda 0x3b408587d10362 0x35c659187f09adf 0x1d5a6b9c1af0b1a)) (q (w 0x3ac3ab4d758236 0x35e61ec85609aef 0x35e26bdc1ab1509 0x1f226bcc1b3035e) (w 0x33343f64d7d8b22 0x15e40d981ad1afa 0x25be090896e9afb 0x33326becd7d0fc1))))))) (q (q (q (q (q (q (w 0xc2a6bfc1b3035a 0x35fc3f64d81823e 0x361630a80ca9b07 0xc2c0fb80e31aed) (w 0xcc10f4d878586 0xc04019cd75039e 0x35da180c0c11afa 0x304180830700ba)) (q (w 0xca180c2c31b0e 0xc046be80c10606 0xc0e3fa8d7a8067 0xb0c180860f05ca) (w 0xc1413d821a9aef 0xcc6be8d7703e2 0x7c41be83049aef 0x7dc06187569af7))) (q (q (w 0x9041bb8305064e 0xf417081c91af6 0xc0430c80331aee 0xce16187f50356) (w 0x35d2061c6370ffd 0x7c41be8305022a 0xb9c17481cf0606 0xce01982c30186)) (q (w 0x1f22061c1ff15a9 0x324c24b40338066 0x1292180c47d05c3 0x6bc4e543039282) (w 0x16cc65649418362 0x15fc3f687f103a2 0x2b562bc86370b02 0x4c00c801d0ead)))) (q (q (q (w 0x358e6b186569aeb 0x35c60d7863d1ae1 0x35c66b88d730cad 0x35c43f685931471) (w 0x35ce0918637093e 0x195c3f085931b05 0x18dc6b987e50c7e 0x18fc6b987e49aef)) (q (w 0x35ce6bb85791442 0x1f942c98d710fd9 0x18dc6b987a518ea 0x1fc465787e09ae3) (w 0x288431d863d1006 0x1e9463a87e51ae2 0x35c63f486371ae6 0x1f226b9c1d71531))) (q (q (w 0xd445be4d719ae2 0x175432189c89aef 0x1f2456a8d789afb 0xd444018b7d0fca) (w 0x30ea56acd710ff6 0xd041ce8b01055e 0x30ee31b87f50356 0xcc3e88ad519b1)) (q (w 0x35c61a88cd895ab 0x200c56a87f11afa 0xe7256ac0330fa2 0x1fd40d58c3b19f6) (w 0xcc3e88d710682 0x30ec4a087d49877 0x2b5601987d115aa 0x2b524a6c0751299))))) (q (q (q (q (w 0x2dac4ac4ad58d52 0x1fd40d5819b0736 0x33641a887c90682 0x2b5440189410faa) (w 0x31d2019c0330fa2 0x1ab432b4ad58c66 0x10ec1e64b6b8b2a 0x1a9431184c09877)) (q (w 0x35c631184ba99f7 0x1fd428585111ae9 0x16346bc87f09aeb 0x361e2bc87c91b07) (w 0x1a7a019c0330ffd 0x7d46104d898c86 0x362e07684c09843 0x28b2205c19f0815))) (q (q (w 0x4f26c6c56f08b6 0x1d5a6c7c10f00ee 0x4f4185807d0596 0x42c32581f91b1e) (w 0xfbe6c7849f07de 0x88a3abc57f1af1 0x28ba6bcc07d0396 0x361c32b4d918baa)) (q (w 0x364e320865a9b0f 0xcc3e681ad14e5 0xcc55287cc9b2b 0x2aa626f8aa89b2f) (w 0x1fb26ccc5811afd 0x36641f787f11a7e 0x3b46ad43ef8eae 0x6bc1f787d105f2)))) (q (q (q (w 0x1f243fd849f0362 0xb6a1f7cd970f4a 0xcc3e681ad0362 0x65c1f780cd0eaf) (w 0x12621f7cd970f4a 0x19046c34d9781b2 0x1ffc1f7862f1b0f 0x15e46bf8d6c9b37)) (q (w 0x67c1b34d6d87de 0x6ac6b686570c32 0x1ffc1f7862f0fea 0x366c3e88d950f4a) (w 0x358c2bc8d8286cf 0x1ffc1f7862f0f92 0x1f421b3c3670faa 0xfbc31783671b0e))) (q (q (w 0xd9e1f78d6b0ffe 0x2b0a1f7c5dd1659 0x198c3064d63852e 0x28ae27d8a2a9adb) (w 0x2a52061c64b0185 0xd9c3f04d7f8592 0x195c3098a2e86cf 0x28be35685890baa)) (q (w 0x36426c1c1910725 0x18bc3ff4d878b12 0x16546b586569b23 0x36441b387e50c7e) (w 0x18bc63a47c98f92 0x1f246cc87fa9ad7 0x365602083cc9b23 0x19fc2a2854309de)))))) (q (q (q (q (q (w 0xca458086210c6a 0x36643f685b305ae 0x1fec0d681b10fc2 0x366e01987cd0f92) (w 0x1f34552caa50fc1 0x16ec33f4d9d8066 0x200c1a88b7e9b3f 0x1f940d789411402)) (q (w 0x200e01987cd06ce 0x1fb44a0c3471601 0x1f4440187d51b32 0xd9c3f286190c9a) (w 0xe826d0c7c90ff6 0x18d460d81a5186a 0x36441a883290fda 0x200c3ea8cd905ae))) (q (q (w 0x6b43fa81ab0362 0x6ae3f080330f9a 0x160c3118afb0fe1 0x364419487ed1602) (w 0x6ac3e8811305ae 0x6cc0d681b1035e 0x366c2bc80330f9a 0xd9c3f287e11b42)) (q (w 0x6ac55287a48357 0x35d20d5c0330f9a 0x6ac1b387e5132a 0x6b43ff82d70652) (w 0x6ae0d880330f9a 0x292a0d7c3471329 0x343c340436786a2 0x6cc0d884df0922)))) (q (q (q (w 0x149c23887828367 0x3343f48d6f1ad2 0x6b416b83290366 0x1fb42d986350362) (w 0x1adc3ea87571b32 0x1fec0d580330f9a 0x36743d287e10f92 0x143d840338ffe)) (q (w 0x6ae1d7852c800b 0x30c20d6c3af0e79 0x336c00241b18c5e 0xebe66e80048367) (w 0x35f2248c6ab1a09 0x18ec3ec452d8d52 0x1d5e3218a2e8e7b 0x2c820d7c6b7035d))) (q (q (w 0x15ec56647838af6 0x1ec62bd8bd88f4b 0x2d423e4c63d1955 0x18e453c47cd8c86) (w 0x1f5631a8c1a8fa3 0x25ba3ecc6b31245 0x19145dd47e18c9a 0x1fa63548d4c8fcb)) (q (w 0x33b23f6c11d1299 0x166468847f18b16 0x1fee31c8ce08feb 0x30823ffc60f12a9) (w 0x5464c48038b16 0x16c62cc85b09247 0x2d8a4a6c647181d 0x1ac45fd49558c6e))))) (q (q (q (q (w 0x28be31b8c2292df 0x2e6a53cc19918c9 0x162c6744aa58d56 0x15c430d857495f7) (w 0x15d631d8cb28ae3 0x10aa441c2c71105 0x13ec479442b8852 0x221e32288869643)) (q (w 0x10425a8c1c91785 0x21025b1c4e109c6 0x6b43064b9b823e 0x2f660e182da9777) (w 0x195a5fdc47d13e5 0x2e3433c4c0f8c82 0x308607b88fc9837 0x308e33584ed1315))) (q (q (w 0x202a618c595151d 0x10ec33f4c658b2a 0x21841ec8a369933 0x288431e863f10ce) (w 0x1acc6328b431082 0x36525a1c7af10be 0x150c2a28cab8872 0x217a659c5b30fb2)) (q (w 0x219c4388863195e 0x195c430863d0c76 0x18bc6328b4315aa 0x353c5b14ad58d66) (w 0x2d0e01989f30936 0xf6424280f1094d 0x33662ca8c0e98cb 0x86a5d4c6471751)))) (q (q (q (w 0xc5417a4cdb8b26 0x27fc2af4cdd8626 0x15724ffc26b04d2 0x33a62958ce187b2) (w 0x3622676c0f7025d 0x18b2682c6690d56 0x19fa687c6690c8e 0x340a688c5bb0696)) (q (w 0x1240f64d4d8d56 0x215c59b88f09ad3 0x87a6b7c83d0f8a 0x14126bac07703ee) (w 0x149a6bec71b0eaa 0x12242604d8989be 0x65c0c34d918c8a 0x3e415f82f89b33))) (q (q (w 0x1af436d80dc9b37 0x3a46454d9d8066 0x232c27d8af89917 0x368e2f186a49b43) (w 0x190c2bb85a31589 0x185c30785e8958b 0x14e412685ae9b4b 0x277a6d3c6070a7a)) (q (w 0x3ec6ce4da98d4e 0x1cda6d5c0f701f2 0xe0c56044d389a6 0xa1c12f8d528e6f) (w 0x60c4af816502ce 0xbd402680fe84bf 0x13fc347428785ee 0x243c3484ac18cc6)))))))) (q (q (q (q (q (q (q (w 0x354e2c083fe921f 0x148a6d6c2b90d05 0x24aa6d7c5250852 0xcc568492b8066) (w 0x1af601986bc95a3 0x1b02006c0330019 0xcc4f046c18066 0x1b3601986cc93c3)) (q (w 0x1b22361c0330d85 0xcc38846c98066 0x1c4e01987128e23 0x1b1a386c0330e19) (w 0xcc38446c78066 0x8b6019822c8e13 0x2eda446c0331119 0xcc5b84bb78066))) (q (q (w 0x30460198c1096e3 0xcc24b6c03312d9 0xcc5e443318066 0x2e960198ba49793) (w 0x2d921b1c03306c5 0xcc6304b658066 0x33260198cc898c3 0x34aa4f1c03313c5)) (q (w 0xcc63b4d2b8066 0x1f7e01987de98ef 0x344a6a7c0331a9d 0x18fc64840338066) (w 0x344e06f88909923 0x36c603b81f70441 0x36ce2c685931195 0x36d644d84c30f69)))) (q (q (q (w 0x7ba6dbc6b319b1 0x1d3a6dcc6c90e0a 0x1b243884dbb8e3a 0x36fe37a81c69b7b) (w 0x364a6e0c29112d9 0xc2a6e1cda50b1a 0x161c2b74dc59212 0x8626e3c52f03f2)) (q (w 0x11c43d04dc980fe 0x37362f385f89b97 0x186431281f10615 0x9026e7c681182a) (w 0x1894336830b03e2 0x1b2437d4dd18c32 0x68c03f81449ba7 0x1c3438181ec9bab))) (q (q (w 0x36a631d8da89baf 0x35926dbc62f1b6d 0x35963068bb709a2 0x5126ecc4fb0d29) (w 0x14ac6664ddb80ee 0x18ec31e88de9bbb 0x4c00c87909bbf 0x10426f0c8c3003a)) (q (w 0x13b46a84de38d9a 0xf4c1ff4de589de 0x25d43d44de788ce 0x1aac3d387c112de) (w 0x46425d4de98682 0x32626f5c48b0c9a 0xfbc6444c998872 0x88401a821a87df))))) (q (q (q (q (w 0x26f631289bc9bdb 0x29ba6f7c60f0cf1 0x37c62b88a6f836e 0x18ac30e81130611) (w 0xb64015854c9be7 0xb542a04df585ae 0x37de1df85810936 0x37e628083d30945)) (q (w 0xf641ed8d4f0359 0x254636089509bf7 0x15ca6fec1c105ad 0x37fe32481fb07d2) (w 0x1ce2700c0b71b39 0x1742701c4f909ea 0x7c450c4e0584d6 0x190418283091433))) (q (q (w 0xc1450c887c9c0f 0x38261dd8de29433 0xbda2f4c64b0bd1 0x15da705c2b701ee) (w 0xabc40e4e0d83f2 0x150c6ca85449c1f 0x38462d285a1082e 0x28b26e3c64b1b8d)) (q (w 0x151c4674e1380ae 0x2d3e3258b4e9c2b 0x33f270bc5830add 0x84e2d285a30426) (w 0x33f62b780610ad9 0x207270cc5a50b46 0x39c09e4e1b841a 0x387e07387c09c3b)))) (q (q (q (w 0xc2a710c27103dd 0x244c4294e238226 0x51406081469c4b 0x38a6084872a9c4f) (w 0x38ae082810f0e55 0x2f2a716c0d9025d 0x192445a84fb01ee 0x168c2b8856d03c6)) (q (w 0xf445514e2f8b4a 0xfc1e64aa3861e 0xbe43058a609c63 0x169c31786789c67) (w 0x7742a14e358b42 0x39409e4e378a8a 0x1cac71589869c73 0x32263218c88930f))) (q (q (w 0x1caa71dc10f1459 0x366271ec0e101d2 0x239a71fc05d00b2 0x233a720c4df0d02) (w 0x17456c4e43877e 0x391623e88a495b3 0x281a723c1130289 0x3852724c05f00b6)) (q (w 0x38562d083b9077e 0x168c2d384f31429 0x8ec0cc8e48942b 0x13ec07b89d89c93) (w 0x39361a688e69c97 0x207270cce191459 0x26a44294e4f8b16 0x22d4324856f03f2)))))) (q (q (q (q (q (w 0x168c40e828d09f6 0x3946707886b0b4a 0x23ac32189610d49 0x168c14685a71ca2) (w 0x1e72728ce0f10d6 0x39560c98e538562 0x2074707886b1ca2 0x3946461881d0b16)) (q (w 0x8ec46789490a89 0x25262d285a1047e 0x2d3e2d285a3169d 0x10742b88e4919fd) (w 0xd641c881930f3a 0x393c4758b4f10a6 0x230c14685a50b46 0x392640e8e0f10d6))) (q (q (w 0x78c72bca9b05e9 0x394447583591c92 0x393c40e8b4f10a6 0xb8a724ce0f10d6) (w 0xca40c888391c3e 0x78c1c683911402 0x1a94109856f06a2 0x2d3c4298e490c86)) (q (w 0x168c2d388c31c9e 0x383c435828d0b4a 0x2e045304213903a 0xd644c04b8181ee) (w 0x15bc429864311d6 0xfa445a8e4f169e 0x21ac2d285a300c2 0x84c279881d1c1e)))) (q (q (q (w 0x92c384498187a2 0x144c1094e498e02 0x276e4ed88ea9ca3 0x13cc707886b1ca2) (w 0x16942b781e30426 0x394672786490b46 0x1f0472cc1911185 0xd441c8818b028a)) (q (w 0x7e45a78217060a 0x28b42568e5110a6 0xa3420e84b51302 0x84c40e8e0f10d6) (w 0x168c3258e0c9303 0x393c2b84e0d8b4a 0x33dc4ed4e4f8b46 0x214c72781e3041a))) (q (q (w 0x21ac2d285a31c1a 0x84c279881d1c1e 0x395446142139302 0xe444c0ce0f10d6) (w 0x21ac4edc28d06b2 0x39042914e4f9c1e 0xca4461898109f6 0x22d430785a10b4e)) (q (w 0x21ac146838d0c9a 0x260672788531c1e 0x1f04720c18d1ca5 0x383c4358d571ca3) (w 0x21ac146839306a2 0x137c5154e539c1e 0x169c47386811186 0x394c72dc3290b42))))) (q (q (q (q (w 0x26041a88d570f82 0x393c429864d116a 0x26063078e0f10d6 0x4b263dc32918f5) (w 0x31ec3e080f70d7e 0x383c43583290712 0x236459588a48d7f 0x23ac32288b50426)) (q (w 0xbcc5914e4f9302 0x214c32288b51c9e 0x25244c088eb0c8e 0x393e10988d90c1e) (w 0xe441c68c7b1ca1 0x183c30f828d1c9e 0x1cfa727ce0f10d6 0x1214252860d09aa))) (q (q (w 0x222417c81eb0d86 0x165c116870d0a56 0x3ec17989e28e7f 0xd4c0e081c30e7e) (w 0x165c1c682d705b2 0xadc62e828d1112 0x383c435821311b2 0xb406986c28e7f)) (q (w 0x137c6b08917092e 0x239c452868108fa 0xca4196832b0e1a 0x16842cb85a70e7e) (w 0x236415b8c5d1112 0x278e707886b0426 0xca447383011149 0x150c0de83b905ae)))) (q (q (q (w 0xadc4f188cf0a8a 0x22d44298e4f1072 0x260447586450c8e 0x16942d085a70c1e) (w 0x150c55486808603 0x239c452863508fa 0x16942d085a70652 0x278e31a8e109303)) (q (w 0x22245ce4aa991ce 0xf546318d529c9f 0x2364295857b1c9e 0x127423f842f0426) (w 0x14f429c82d50936 0x84c46c852b0af6 0x383c43588a5065a 0x233c45283bf1c9f))) (q (q (w 0x31544754e519552 0x355c4298c5586b2 0x168c2d381910f82 0xe341c988c306a2) (w 0x21ac180828d1ca2 0x296c1874e539c1e 0x396c452861701b2 0xd6442983510712)) (q (w 0x296c720839294b7 0xd644298d570f82 0xd44707886b051a 0x396e06d8bd894b7) (w 0xa3472ace550721 0x39764618e0f10d6 0x214c72fcd570f81 0x39441c9873f0322))))))) (q (q (q (q (q (q (w 0x230c72e835114b6 0x2aa44678e53116a 0xc04707886b051a 0x296e0e7872a8e7f) (w 0x87c0848e518206 0x1e74073807f1a4a 0x21ac14683930326 0x360c3e04e539c1e)) (q (w 0x21ac14688c31ca6 0x394e39f88391c1e 0x252646786391291 0x397641c863711cd) (w 0x3914730c0ed1609 0x84c46c82c30616 0xf645c04e45916a 0x236463d86bf0f82))) (q (q (w 0xac0e246bf8426 0x31ee0de821e9703 0x1a9427985251185 0xd441ac838911d6) (w 0x87a731c5a30b4e 0x3dc3e0813d05be 0xe4417b818b01da 0xad4707886b051a)) (q (w 0x397472288530d7e 0x1cfc41c88b51ca6 0x33b43e042df8602 0xb8c39580cd00ee) (w 0x3996032821115fe 0x93c3848c6318d1 0x14ec1a983591cc6 0x33847328c7b05be)))) (q (q (q (w 0x1afc15a82c718ba 0xca472e8e4510a6 0x21ac2cb88b51ca6 0x15ec29583011c1e) (w 0x236439f88391292 0xd4462a42df8426 0x4f235fc5a30b4e 0x31ee0738c55821a)) (q (w 0xac43ce818d0f82 0xa3435f83910316 0x391641c8e0f10d6 0xb0c3f08a5b043d) (w 0x214c161830b0232 0x1cfc41c83011c8a 0xb0c6c04a5b85be 0x1d40c6879c9b03))) (q (q (w 0x38c073872b0f82 0xe441948aff05c6 0x360442986bf071a 0x20e416f8a5b0422) (w 0x21ac14683010e7e 0x191447542119c1e 0x268a16fc6bf06b2 0x239c180c63b0c5e)) (q (w 0x355a35fc21111c6 0x6441c8473f8702 0x383c522886a9347 0x130c65788b4948b) (w 0x296e461821311b2 0x230c52d8a450f81 0x47c1824a45914a 0xa34263839106a2))))) (q (q (q (q (w 0x1afc4758a4510a6 0x644091821111c6 0x29164618e0f10d6 0x2bfe195832d0e25) (w 0x22945228a5b0f81 0x1afc475821111c6 0x291647f88f28d7f 0x364c52dc62f11cd)) (q (w 0x38d671a88e69b03 0x238c722c6b30cb9 0xc2a108c6bf0422 0x84447346bf8216) (w 0x154e26f85528423 0x2bda569c3d915a5 0x38d257bc3e101f6 0x84440e4e3589be))) (q (q (w 0xf6449788a48423 0x1a8432284f3116a 0x23642d185a70d3a 0xd4472a4e538426) (w 0x383c435828d1ca6 0x37c3954e53903a 0x37c0818d249cab 0x8442f98e529cbb)) (q (w 0x398e37c870c9ca7 0x394c4614e65838a 0x399e2ca881c9ca7 0x39a6307861f05c9) (w 0x390640e8e410721 0x39ae3ce82b11039 0x169c581c3291605 0x6347354e6d8b42)))) (q (q (q (w 0xa343078e6d0726 0x17cc3e08e0f10d6 0xd447204e6b8422 0xa343e08e6b060e) (w 0x1afc720ce0f10d6 0x183c736891a8d7f 0x17cc720810b0d7e 0x383c4358211051a)) (q (w 0x1afc4ed88528d7f 0x383c4358e5311d6 0xd4472f46bf903a 0xe4c1c68853031a) (w 0x383c435828d1a36 0xac43ce8e5311d6 0x169c2f98b03103a 0x84435f86170b42))) (q (q (w 0x15410582048423 0x83410485448417 0x17ce10885a50b42 0x236235fc06107d9) (w 0x386c108491b8afe 0x2c0e0de82d693b7 0x20724edc9db1551 0x393c4674aa99292)) (q (w 0x6440384e1b93b6 0xe4c20286d30326 0x120470d846d0d82 0x14f45a181c313c2) (w 0x22242cb83bf07ba 0x114429588a5051a 0x230c2bd8783159a 0x276c4678e0f10d6)))))) (q (q (q (q (q (w 0x8440f1821311b2 0x239c31b8680959b 0x3345218e1b89be 0x22942d085a705c6) (w 0x2b3441c89db119e 0x20e472682110412 0x1caa4edc81d159a 0x27bc31680c501d6)) (q (w 0x169c10386410586 0x82410985a50476 0x8444ed88e30c66 0x387e0c88e1e959b) (w 0x230c707886b14c6 0x39c48587c094c7 0x387c53182df116a 0x214c707886b019a))) (q (q (w 0x8444618acd03ee 0x21ac1468d8294c7 0xb8c19488c31c1e 0x2b36108820914c6) (w 0x1f042618b231169 0xba430f865b159a 0x2364319894914c6 0x276c471821303c6)) (q (w 0x25261088209041a 0xd6447381b111d5 0x16841c983910652 0x21ac4ed88e3051a) (w 0x130c2464a639c1e 0x62c56c86530ca2 0x81c00a82cf14c6 0x8fc11d85a705de)))) (q (q (q (w 0x238c10985a50842 0x564a4821113b6 0x194c2f98b23119d 0x18540b98a6c859f) (w 0x44c2618d93028a 0x83411d82130416 0x5442986410422 0x36020b9c9db11c6)) (q (w 0x544298211041a 0x22d416789db11c6 0x78c10988d902e6 0x5610889db11c6) (w 0x38d423e8e15092d 0x197426188a5116a 0x8344ed88e3002a 0x20e200ac2110412))) (q (q (w 0x229470a894914ea 0x1f04108820d0412 0xca45af4173802a 0x5cc26f88e70d02) (w 0x20e406c85a10b4e 0x385400a87c11292 0x8441068209114a 0x20744ed88e314b6)) (q (w 0x16842d185f7002b 0x82606c8cd082e7 0x1a52105c3bf1285 0x1acc0b9420d86b2) (w 0x83627d820c82e7 0x1c12108c1bd0435 0x239a109cd3b0d92 0x6f416e417382e6))))) (q (q (q (q (w 0x5ce7338172859f 0xe92246c3bf0a71 0x181c67045f3867e 0x3645af465191e6) (w 0x2526194838c8ca7 0x229202dc05b07d9 0xd1c33f84df149a 0x11e40d385f293b7)) (q (w 0x17ce00a841d082e 0x20e447385a113b5 0x17dc2c888cf0be6 0x542d085a30bf6) (w 0xe8a2f9c86b103a 0x17cc3e049db86da 0x2936077812c8be7 0x21ac52dc6b711cd))) (q (q (w 0x14f4638853894c7 0x13f42e5868e94db 0x17ce53185f294eb 0x298e06c83bf16bd) (w 0xf6424184ff0945 0x2b663638760959b 0x149a638c2bb16e1 0x36062368405085a)) (q (w 0x1b0c1e1802b0a79 0x4c409987b1016e 0x14ac0b988e31112 0xefc068849a8787) (w 0x2294444859713c2 0xf0c03680690d86 0x383e44485971852 0x11b41de8bd70a4d)))) (q (q (q (w 0x38565bd88a4877b 0x2f2469d8b650259 0xf0c036806907ee 0x385439a87390e0a) (w 0xef470785250a46 0x22242cb852b18b2 0x16444f143c38322 0x1b0438b43f7919e)) (q (w 0xa4c036806913c7 0x2e2c12384031c1f 0xe441c78b7707a2 0x11e41ac8e2f0146) (w 0x2d3c2fc885308ca 0xfdc1e188d90b16 0x168420e84170b46 0x1aa447580151112))) (q (q (w 0x385647388c30322 0x238c70a858107ed 0x277a1fbc8e702e6 0x23ac26f84f31bde) (w 0x230c1e185270a4a 0x119472c88d9119e 0x17ec2bc858b0b22 0x239c40e83f70bee)) (q (w 0x16842d185a70be6 0x2fe21e1c7c1002a 0x49448b43f786aa 0x3d436645f391fa) (w 0xf4470647c181e2 0xca433f4def91b2 0xc1402f8a2c9c2b 0x383620e81f91c1a)))))))))) (q (q (q (q (q (w 0x1d3e38e874f09cd 0x13ec47586471429 0x38be2718526942b 0x38d6055815f0301) (w 0x16942d086350a95 0x12c0248e329c83 0xc640a54e3381ee 0x393638487008633)) (q (w 0x112e225844f07fd 0x1c42726ce4d03dd 0x8121aac35b06aa 0x38fc32f8e3d1a4a) (w 0x23e418281870c96 0xf0c085841d0476 0x38fe3d88a929c7b 0x349409e80770141))) (q (q (w 0x39c1e1841d0476 0x393e11d83c3140e 0xf0a729c33f0735 0x37c1e14e5981ce) (w 0xf0a72fc0770e56 0x78c2b14e678216 0x238c2c08aa89cd7 0xb5a554c57902e6)) (q (w 0x11c43ce4e6d848a 0xd445224e6f8a4a 0xb0c2f488d91c7a 0x145c27d881d1cce) (w 0x23ac24f8421083a 0x6747374e3d9186 0x13ec71e8e678316 0x38f61e188c311d6)))) (q (q (q (w 0x36bc1c88dc10f39 0x27c40c5819d08a2 0x1a544d58e4f04e2 0xd640768e5711fe) (w 0x2f4471e885313b2 0xf0c4448597070e 0x127c210841d0a2e 0x207446188eb09f6)) (q (w 0x145e0738d5a8843 0x229447e80ed034a 0x127c1e1842110d6 0x5cc46188eb09f6) (w 0x3706300855e8843 0x38340f18ad311b1 0x38361e1849f1aae 0x23fc4f888f31bdd))) (q (q (w 0x230c27d8e0d06a2 0xcb40df82d69bdf 0x7bc38087090d82 0x1a544f882710ab6) (w 0xd6407c80fb11fe 0x165c15b89d9143a 0x230c27d8bd11112 0x6fc6f78852837f)) (q (w 0x108441c88eb103a 0xd4452d83a2837f 0x162c2fb4421802a 0x239c47986b711b2) (w 0x168c0cf842111fe 0x23ac27d80150b42 0x21ac1e1881d1186 0x38642b641bf837e))))) (q (q (q (w 0x2b4c0f1873e8843 0x169440e87cd11b2 0x230c0df8a150786 0x23ae03e8e388e7f) (w 0xd3472e88fb1c51 0xf0c4618e1f1a4a 0x119426f84790a4e 0x18dc35485fb0cf2)) (q (w 0x107420b85a30b4e 0x239c46180150b42 0x20e40df886b103a 0xdd40cf8e52942b) (w 0x20e450a83c3002a 0xd4c3864a15837e 0x1a6c307867a9bdf 0x190c2104e0d8d52))) (q (q (w 0x169420e85a30b16 0x9140c982928843 0x1b041c6838f0e2e 0x7ac57c80f905e6) (w 0x108446c8c5d15a6 0x222416c82d70056 0x214c15b81bf093e 0x230c40e8a150e7e)) (w 0x843 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,140204712960220),(5,1491011),(6,1805979735667294212),(9,1053962173398220933),(10,1925297),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(25,32040223829836485148057604),(28,792726454290980997),(45,126457663250575),(70,1153060609606852828),(79,1031427680908943508),(97,8781695141208258961583),(100,66498889919009148279898245),(161,544996034964373574),(184,1004423673317326988),(185,2040043),(187,436899747497435168),(213,222108194734179),(214,224307217989731),(215,16980222145),(216,1148557009912430780),(217,5839020087),(223,139653748162647),(226,1315079681447600132),(227,1315106069726666756),(238,887308094182588581),(239,1026918033095172228),(240,1026919682631049348),(246,1324087980348203014),(247,1324114368627269638),(257,1108001519562055830),(258,1035923583082487942),(259,1035927981531652230),(260,454910297111961625),(261,55531176370196),(262,4685968444013389815863),(264,1044931881915957285),(265,2109625644049131934423140899274756),(278,1806001728584532012),(281,9003038032051945513128),(298,139104933036261),(303,4746633559128831132590811559149716),(311,30239925592079),(319,9445881512302030102690),(320,1107986125795221654),(323,84023517582450822507331602),(333,8633945523490613641361),(352,14905230450026009223186),(359,90713736257556),(367,1058464114294644791),(368,626473226745202394264494555204),(369,103366241058964),(374,77380587377131808972079252),(376,1153061709118496990),(384,140204713124072),(385,572017632124526614),(386,104465886920854),(390,382835107532316694),(396,155037179830299),(401,8560081976655523029127),(408,3910984495093021786156),(409,1053948428361777314),(414,9408839382824302059682),(426,14905541226988472623148),(433,38085074315869460290191404),(435,140750441906239),(436,9408893426020367302818),(441,77078356106882334879662240),(458,633896029395852146353091379345),(460,54429382639636),(467,80273342496835),(471,5704802357),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(478,3837377684776531107872),(481,1925272),(484,11953940565911115702276),(486,13691822212),(487,15302434948),(497,12027736550504854511622),(501,81919790981202),(502,126457663250566),(503,631425893670486598187381924002),(507,69826370871355),(517,70729281737441757120184473),(519,1108005919353659542),(520,15053020595190753755202),(522,923326993851793540),(524,932334193106534532),(527,986377388634980484),(528,8670438140687621300284),(529,119860593524899),(533,468429892288651341),(549,57180980633668),(579,14351972260597132320786),(582,486445941139456085),(584,1148557008569901229),(601,69521167678161807717236870),(602,14966907031),(604,999917878962077846),(607,130304208306228),(617,14757823148216879308818),(621,720660063086346249),(643,311992929939422362203222278210),(651,9150548930396735873174),(662,140204712976574),(671,9076798003793396162710),(675,1062977070777794724),(678,30225580658762184805892100),(681,121510061416542),(690,9003056068993060544676),(691,7674638252319962136712),(692,936832844864536709),(696,1071984270166769830),(698,17114800357),(725,200118431940684),(726,200118431940652),(727,200118431744044),(728,32946918338680239438708780),(738,83018967040070),(739,869298094457880736),(744,1648378493358686254),(745,1648386740299874350),(755,1144045712428351662),(756,1040432131183288470),(761,3468402264857574121497),(808,495453140528382039),(809,382843355748802585),(814,140754200363224),(815,113260906021007),(819,1819523526945357882),(824,1148555905367113890),(831,1153060608667254972),(833,382838957232504857),(836,4685972948162437439538),(843,38387453524891684802445374),(844,1153058409375522969),(848,1153061708313116862),(849,138553766617157),(862,1751936540138848260),(863,126457663250599),(864,1769950938648330244),(865,1787965337157812228),(866,9187541525778134745284),(867,1751958533056086060),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,81919790981188),(874,1648386740299874343),(876,3350799),(878,3252501),(879,3350805),(880,3186967),(882,3252503),(884,1153060608666992819),(885,3350807),(886,3219739),(888,3350811),(891,3219749),(892,3252517),(894,3350821),(895,3186983),(897,3252519),(899,3350823),(900,1769972931565568044),(901,14757656497436332810258),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(905,1842030525603495980),(909,14499618272979467206722),(910,14794766178158820032578),(914,3350845),(915,441397847553171511),(916,3350847),(917,129202415255684),(920,3252551),(922,14942340130748496445506),(923,9408839390520346411162),(924,14610298737421724516418),(925,15052948535398095282194),(926,140204713124056),(927,129204898037847),(928,3318097),(929,1837537925454839866),(930,3219805),(931,3285359),(933,3318109),(935,32040076413534073967444034),(936,3318111),(939,17114800359),(940,80273342496875),(942,92368775725188),(943,1026900988382969956),(950,80273342496852),(951,864771401797632064),(954,138548264091780),(955,1143994578694602878),(956,963850593599782998),(957,819735405523927094),(958,1035908187637710950),(959,684627416702812184),(961,544992186539229222),(962,8634116662475879710870),(967,1031424932129874068),(968,80273342496864),(978,544996034964398118),(984,544992186538844167),(985,810728206269186100),(992,15089828501747556081668),(996,9187550532977523703905),(998,1148544913740587177),(1000,125906363785389),(1002,1153060608197230779),(1004,139104932896988),(1005,3837377668281373466660),(1007,2150098844208105591415719610859524),(1008,968374537145360519),(1010,1148557009912258735),(1012,140204712960181),(1014,1040449722765156487),(1016,127005338443912),(1018,15053034108739421585474),(1021,1031427681311695017),(1023,135802303979668),(1025,1108012515215138985),(1031,1117012568181407864),(1045,824246703007891592),(1057,7969961814377993674887),(1058,8560329705973257527462),(1070,8560329705973257527465),(1082,574473093641759578005508784260),(1084,32989040254996),(1086,77077654900915705845399702),(1087,9335151479123860553876),(1088,1035926876180766772),(1089,1031423831812808851),(1090,9445881513402213130416),(1091,77078356106898279945904290),(1093,9445881513402145570985),(1094,14647138180723541983236),(1096,1116972980930379896),(1098,1144039658134085701),(1100,9002835366219214913669),(1141,761196308224721029),(1145,56631157776466),(1146,463924093772251215),(1147,12148121733),(1148,1107989974220185750),(1149,103366241099909),(1150,51682885672982),(1151,69825297276990),(1152,382838957366747161),(1153,1098984424232886293),(1154,58337681405923517195878537),(1155,631423777164660390964994629766),(1156,1071984270166614182),(1157,391843406298685460),(1158,17593863946257),(1159,572017629976780822),(1160,423386197889835033),(1161,34088551882774),(1162,9371810785588281720979),(1163,50583374045204),(1164,9408839395470833500310),(1165,129208052293737),(1166,1121531562716602584),(1167,84122774044758),(1168,15905620052),(1169,9187514495383337353363),(1170,1053948428495978658),(1171,495453140528439366),(1172,9408979022452780179644),(1173,314473646127153998484904353836),(1174,1148557009576755388),(1175,51682885673030),(1176,1040457422433755271),(1177,77078356174465470442569944),(1178,141295700869184),(1179,106115690905654),(1180,140200014823574),(1181,468429892154327076),(1182,140200014921878),(1183,1139538264443338948),(1184,1153060609606852801),(1185,47834460618772),(1186,9445881522748867313852),(1187,140200014946454),(1188,103908211408944),(1189,572024229194113079),(1190,77078356106898277798420642),(1191,1026887242541228128),(1192,19949268380100378662846468),(1193,855768601864618126),(1194,77380587534779238151790760),(1195,84122707067016),(1196,8633945523490613698722),(1197,30240126828564),(1198,1153027620096778400),(1199,999883789940473998),(1200,105007722922016),(1201,136905774579798),(1202,16712114228),(1203,1153060608197492924),(1204,139104663568468),(1205,139104663273524),(1206,262470492037476332793191841836),(1207,77078356106882335416688802),(1208,1153058410180837559),(1209,134153036538003),(1210,1153027620231151785),(1211,846776247359185044),(1212,9445872513898734166197),(1213,1153061705292841113),(1214,9445872513900343959613),(1215,1148522370866495638),(1216,1058473471149531197),(1217,855784545856962695),(1218,106115154387079),(1219,74357608731798882516779140),(1220,9334876759545986842757),(1221,1153060609606779061),(1222,972861642084778119),(1223,1098981675453816980),(1224,15089679859869974413318),(1225,1053947328648847525),(1226,140754468577468),(1227,945853788350218387),(1228,945856537129287827),(1229,8781695141206178586793),(1230,139100503318676),(1231,855784546259771542),(1232,9408893424920318804130),(1233,436884902143983641),(1234,1107991623487602838),(1235,127554691555464),(1236,571992890495336480),(1237,69825498669118),(1238,116010759012502),(1239,869278850789572744),(1240,1148518522240155798),(1241,30240126844950),(1242,46733808001044),(1243,1148554810553467073),(1244,8560329678483520290951),(1245,1144045712428294318),(1246,1153060608667254963),(1247,131400163115070),(1248,1153027620230996128),(1249,9445872512251077558460),(1250,118208439959606),(1251,1153060605781213337),(1252,9445881522749001547966),(1253,571992890495352870),(1254,1031423832416878740),(1255,972865490711019653),(1256,141303955308628),(1257,45633759518740),(1258,274854729019115366590001463342),(1259,21103746043025664075431042373938323519),(1260,572008834085085206),(1261,1153027619761291424),(1262,855771900198150286),(1263,9445881522749001547998),(1264,262468981064678267941168398340),(1265,1373634171439726596),(1266,9335106447525834768546),(1267,1121531562716496053),(1268,720660062952030343),(1269,91812912316438),(1270,32989040255012),(1271,1121496924677243028),(1272,572010484829143110),(1273,55531511914578),(1274,141304157642816),(1275,8560081976655388745861),(1276,16980336855),(1277,140202498285778),(1278,9335097462319832735908),(1279,3837386668333064380454),(1280,34088551882790),(1281,1139539361270186146),(1282,90719708946482),(1283,628940642424331266672850813070),(1284,486445941139333188),(1285,3984965149814021595204),(1286,468429892288643142),(1287,609140252437304072374580330644),(1288,604186074354943536038968729682),(1289,9445881521099734106327),(1290,129199596298292),(1291,139100503318675),(1292,631420149206578397316054794390),(1293,139100503318661),(1294,571992890495377446),(1295,76473634987712128990462130),(1296,1153058410315186357),(1297,1153058410180968679),(1298,90713266470932),(1299,1153060609539883240),(1300,1026926273861558336),(1301,4685909894469454929945),(1302,117661570228358),(1303,633901773896631307477961785506),(1304,77380034150470326601253037),(1305,75318694191124),(1306,936845489248256136),(1307,391859901523484697),(1308,1153058409375514776),(1309,16712114344),(1310,4685909891719534927897),(1311,999883239983308942),(1312,1153050160420749474),(1313,55531511914516),(1314,572013783833829438),(1315,114905475416096),(1316,1153058410315186405),(1317,140750441922748),(1318,247715573369307155),(1319,999905232900243598),(1320,414377898519330836),(1321,999903583431557270),(1322,1026919676791791668),(1323,1157564209166614592),(1324,1071984268623085677),(1325,17248903361),(1326,73753035317191154129739940),(1327,1026920776303419446),(1328,391858252256043033),(1329,454910295635566617),(1330,9003056068993060806820),(1331,1144039658134380649),(1332,15302434981),(1333,1098981675453816996),(1334,88255422209552704338296836),(1335,8634116660276118233255),(1336,105011884277870),(1337,382836208453320729),(1338,572024229798355023),(1339,572024229395554366),(1340,62871226962398830050476096),(1341,53332488224785),(1342,9003056068993059692581),(1343,67623992074260),(1344,436900845532217353),(1345,554002134774620228),(1346,1053946228801650850),(1347,17249017982),(1348,9076770979996205498463),(1349,1098977826827509908),(1350,382835108740366361),(1351,139104933036264),(1352,3210116305033915269145),(1353,47834460635158),(1354,1126004373065261234),(1355,92368640614409),(1356,9335097462319832473764),(1357,69825297104947),(1358,238708374114467845),(1359,436895898602676292),(1360,572010484829167686),(1361,609126650398519927660924878935),(1362,631425893670531656723845333154),(1363,9187586568371679445144),(1364,15772065897),(1365,869299194305052817),(1366,9224227824150620070042),(1367,106115624304816),(1368,117661570228391),(1369,7674638263316085088398),(1370,7674624745369370738828),(1371,1144031964371361887),(1372,1121500773102272665),(1373,1153052362061488304),(1374,1040450824827363480),(1375,4058752127208035762198),(1376,69826371084375),(1377,7674638264415596716168),(1378,631419243840446821342454792354),(1379,972895730301067411),(1380,468429892288282644),(1381,8412580035474758303764),(1382,69825901322327),(1383,1107994922022486151),(1384,314470321470415540720478142508),(1385,468430992404308006),(1386,1139547607808778304),(1387,1098981675319574661),(1388,1643872141999194156),(1389,73752444805181622010978437),(1390,414377900465856583),(1391,633901771608996330661837840452),(1392,9445786914167584997536),(1393,8412525992279229759508),(1394,118209782243481),(1395,9076870067985174544455),(1396,972865490711134341),(1397,136904701681880),(1398,140754200355032),(1399,103366241058969),(1400,9445786914167584997521),(1401,1031430429688012948),(1402,9335106449724992143520),(1403,3837386685925653004295),(1404,56631157776406),(1405,633901773380122498155723169954),(1406,9445602261084499468448),(1407,15089914069593136472110),(1408,1153060609606852796),(1409,90713736257586),(1410,56630687973398),(1411,9076843046387410083975),(1412,9445881518900173889726),(1413,124807187701924),(1414,124806717800596),(1415,9408911461862038323366),(1416,1040457422433992870),(1417,73752924623199418436657316),(1418,1040432131183132807),(1419,8191210148874247389329),(1420,1031423832416747653),(1421,633902378470221580884208165026),(1422,1040435979809628310),(1423,999899734335553686),(1424,572013784035156050),(1425,56631627538470),(1426,9335151509363249086587),(1427,9408893446911222489250),(1428,6494006103054195196039),(1429,56630687997974),(1430,9335106449725394895010),(1431,1026920778719633462),(1432,9076870068535266418886),(1433,106115154362518),(1434,77380661402821425928437922),(1435,140200014946457),(1436,9261364533069014925476),(1437,77380587570812985120686244),(1438,633902378211967181993612247202),(1439,1121499673590669476),(1440,1121500773102297238),(1441,17614319707706164455336192668613386246),(1442,125352446599252),(1443,63777589254200074196631684),(1444,1026919679208005684),(1445,138553766912105),(1446,9408893446910551335048),(1447,1058473471284535465),(1448,9334921796642577686697),(1449,1148544913941913769),(1450,532369531816794499237045960839),(1451,7047444454062500708488),(1452,69823657410009289765077124),(1453,56826191711672146827321412),(1454,9076766473646993752159),(1455,382843355748802580),(1456,9445881522749001416894),(1457,123314344747336099095494722),(1458,14647012062339038109700),(1459,815233455163998292),(1460,1148555356550946997),(1461,1148554810687914153),(1462,9445881521099733065823),(1463,14429888659),(1464,25994340335139282386731012),(1465,2287643990609495269397),(1466,34088551628819),(1467,34088551653395),(1468,53332421550148),(1469,572010485097603104),(1470,1153061709319692478),(1471,9445881522747390746814),(1472,1315079681447600149),(1473,140204712845505),(1474,609131789255712075314554159166),(1475,77380587633871627382005948),(1476,981897982156210240),(1477,69822679752751),(1478,121501739794452),(1479,1148524020469465248),(1480,6494033124651959386247),(1481,972895730905170070),(1482,69827176046639),(1483,6174711875),(1484,69825296998447),(1485,968379483134885942),(1486,4021795574921199894572),(1487,4021795576570601553969),(1488,4021809092317285990449),(1489,9445795942808591663279),(1490,4021732513529488326700),(1491,1148557009711120606),(1492,1153061709319749815),(1493,1148557008100319422),(1494,1135025315879510148),(1495,30239858483222),(1496,140200686092464),(1497,468430992672219143),(1498,31435871794158843363450912),(1499,262473817100029646078455365636),(1500,468430992672809039),(1501,15053092659383337893938),(1502,1153061709319692471),(1503,138553432137854),(1504,486445941273698372),(1505,1139516820879220900),(1506,141299458506806),(1507,468429892825489444),(1508,17614157431096058850378155918396276740),(1509,423386197419933718),(1510,140204712902839),(1511,8523702366),(1512,69825297129531),(1513,141304223744064),(1514,17248010304),(1515,3837377684776262672452),(1516,454892702778163205),(1517,103908211408928),(1518,5192923331761572236401782127566916),(1519,572024229395554336),(1520,1004420926618452022),(1521,108312969494662),(1522,468427692124020744),(1523,414377900465856589),(1524,1148555359436914878),(1525,16443154516),(1526,7932955736241568268438),(1527,105011884277854),(1528,9076766462650871070886),(1529,1783486482179801134),(1530,1148555359906676919),(1531,58830852235332),(1532,69826370846779),(1533,55531511930965),(1534,932341890627543180),(1535,127008023109777),(1536,139104933036263),(1537,9408947485158948700322),(1538,1837529677708247086),(1539,9334899274795613192337),(1540,9076843046387410460847),(1541,140204712566957),(1542,981902380337037398),(1543,1153058410180968631),(1544,21103644601263457654040081686669410348),(1545,1139547059999326328),(1546,626471413061316077540284399778),(1547,468429891281420293),(1548,1153027620231151761),(1549,633901773896676370955582980116),(1550,53332488609824),(1551,1031424932129833108),(1552,423386199433338905),(1553,140754468692149),(1554,77380661402821424921804962),(1555,122408425186410819356295234),(1556,119688342092277903713206338),(1557,121506840191070),(1558,139104932700341),(1559,140202162446514),(1560,139104933036201),(1561,121502545199136),(1562,1053948428160475298),(1563,53332622442513),(1564,134153036538019),(1565,15906414724),(1566,1153027620096835729),(1567,609136625549340423124380074134),(1568,134153372082339),(1569,140202162446517),(1570,8117490733720645304465),(1571,936844940499099788),(1572,1153061709118619823),(1573,15053002578593220976646),(1574,468427692124086289),(1575,468427692862636064),(1576,1842000837849948164),(1577,119860593524820),(1578,968361891083747464),(1579,9408893419422357930129),(1580,3837386691975785865248),(1581,468430991464718404),(1582,463906499438460975),(1583,463901001544548359),(1584,144296838723706290810476723457673614475268),(1585,468430992672694351),(1586,56630687506451),(1587,98414478770258),(1588,1765480330611507246),(1589,7674638256168252850309),(1590,9076653868811560542377),(1591,1148538315999994054),(1592,212945636025596127444004290564),(1593,454914145603756037),(1594,1153058410180829337),(1595,1886474563802689492889026456379398),(1596,53332622385169),(1597,968373436425642120),(1598,67102983767830900373586054),(1599,633902378470239620021729198242),(1600,9445795942808658911401),(1601,126455112196167),(1602,468429892288561160),(1603,1067410293070250052),(1604,9408979019154983493822),(1605,7969808679346279424133),(1606,1139547611432943809),(1607,6198795139783477764228),(1608,139104932790487),(1609,9335178535360133562461),(1610,136905774923902),(1611,74357424381469331744276614),(1612,1153060606586691772),(1613,118757524643975),(1614,126455112474729),(1615,73753035317174659844440212),(1616,7674638263316085088392),(1617,55312193634059060834254911),(1618,9003056068993060610221),(1619,140754200461543),(1620,92369245610118),(1621,14832672933),(1622,9003074085041173471396),(1623,572013784035156053),(1624,1153058410315284709),(1625,9335174031760238092514),(1626,56631157776469),(1627,720660063086321797),(1628,6457112614906776092808),(1629,99517077823622),(1630,91816133959767),(1631,84122639843412),(1632,1153052358302605393),(1633,1121527164602982497),(1634,1153058410180960485),(1635,4021795574921199894565),(1636,2150168177918503742550628370685956),(1637,10810269458237556883522),(1638,468429893161099300),(1639,1035925232349929606),(1640,55531042127892),(1641,125906229543045),(1642,3984965149813551693844),(1643,52232909922324),(1644,1153058410180567209),(1645,9187509969790390550692),(1646,33539064520742),(1647,972870438983245957),(1648,495453140528414807),(1649,436884899660742676),(1650,140754602811582),(1651,9003042531802678108308),(1652,495453140528439383),(1653,549493036112338997),(1654,391843405828882440),(1655,1153051262549876912),(1656,1153061707239112879),(1657,77380661294717441678770326),(1658,1040435979809603750),(1659,9408911461862038323398),(1660,968373436022988947),(1661,631423777755100336306609701014),(1662,9076870068535266394247),(1663,71939646596776409689276550),(1664,75323526398020),(1665,1153060608667254977),(1666,9408979015306088816830),(1667,1153061705292783769),(1668,140200685936793),(1669,972883632652992660),(1670,972883632652976151),(1671,77078356151936474907336882),(1672,1153060607593193645),(1673,9150274193225535225976),(1674,9445872513900344877149),(1675,140204713099439),(1676,9445804952206936891567),(1677,571992890830938160),(1678,17593863929873),(1679,1153027620231151769),(1680,9076770979996205965462),(1681,6235720156976914792593),(1682,761192459732680849),(1683,571992890830938144),(1684,1148545463832068262),(1685,2576128490155799620174094440783916),(1686,1153058410180960472),(1687,9076798003793396162695),(1688,999917878962151559),(1689,9003056070092773687460),(1690,9335151507164830122148),(1691,73753035317191154062360708),(1692,76473561146694288360636548),(1693,88859885128367218314625030),(1694,923334691372802184),(1695,1040457421293019305),(1696,571992890495352854),(1697,571992890495377430),(1698,4685864843627626668057),(1699,9187586568371612352681),(1700,140754200232105),(1701,139104060408001),(1702,1148557009039884481),(1703,15089819494550180372486),(1704,981897982155882520),(1705,544991085618315332),(1706,5192923331761572821935160869372066),(1707,104465886920857),(1708,792726454291046533),(1709,9150548918851393994900),(1710,436900847076040773),(1711,3579091739247999860805),(1712,391858251249369095),(1713,7674633757517434462344),(1714,94294077202159563629329497809289752055072775804600324),(1715,572010484829167638),(1716,1324087980348203017),(1717,1153060609539629209),(1718,572011034853392434),(1719,1134976378954219544),(1720,9261373532570816012438),(1721,9335097462319832539309),(1722,8560113501852780404871),(1723,1153061709319692351),(1724,8560081978854747611269),(1725,100617059377302),(1726,311992929976338370547801489474),(1727,1126004373065261239),(1728,468427692728123400),(1729,436884902009765913),(1730,9039706321523815121043),(1731,140204444541154),(1732,121502545084448),(1733,9076798001593970114583),(1734,609136625549358436973200851078),(1735,6752269527285920596103),(1736,9408839397120100843670),(1737,1121530463204868279),(1738,13691822245),(1739,414377900465627161),(1740,999903581149773966),(1741,47832447107091),(1742,19949194593122984313012228),(1743,1153060607593250989),(1744,69521646915150923868856342),(1745,77078245480481981489201327),(1746,1103508914581086358),(1747,13429698115552707969092),(1748,1148557009912447198),(1749,26296571794562482562048004),(1750,382838957635182617),(1751,53332622811168),(1752,8560113505701406646407),(1753,1121524411662123108),(1754,1121515609998917656),(1755,139104932520105),(1756,30830043577577798159613956),(1757,12876304794493026664514),(1758,262463237744553761983627837444),(1759,1747451633954234372),(1760,554003234286264358),(1761,9187518998980817395862),(1762,74357719601440899416244374),(1763,1071983720276615337),(1764,6494015113553259995281),(1765,138548129570897),(1766,628944875140655635248625090734),(1767,344406301565089253857095325686112625901718),(1768,626473528607483716876891340950),(1769,1319590975911280644),(1770,972870438513459345),(1771,32038674285319895036256262),(1772,572017632325853246),(1773,7969754636150751019143),(1774,468430992874053668),(1775,136905774579814),(1776,119860593524832),(1777,262470492037476332790507159556),(1778,1139532215585275928),(1779,468427693399597124),(1780,9408978994412616089624),(1781,999917878961954963),(1782,1044931881915957381),(1783,119687567144360528807575596),(1784,589330189420618157237992784041),(1785,968389931113570457),(1786,247607957346947703477347958790),(1787,36573990994972750910038069),(1788,69824827506767),(1789,247617931981227830882779701269),(1790,454896551270432813),(1791,8560329705974398263431),(1792,19949194593124084025966596),(1793,119687567288493311217205314),(1794,1648378493358686257),(1795,616564868735153834017265303702),(1796,2150158272886700103058918511525892),(1797,391847256133115929),(1798,77078356178964671486476476),(1799,163422896224259102404061036553),(1800,134156191072485),(1801,117661570228361),(1802,1153060608667254845),(1803,9076870067985376362662),(1805,9224435015572069458013),(1806,815239503753166984),(1807,8670784948096169680929),(1808,1324119320187691014),(1809,9076766458802244731033),(1810,1058445972151377942),(1811,972865490711109768),(1813,1058446528014901380),(1814,382835107062530056),(1815,436895898468458528),(1816,13691822229),(1817,391843405828792327),(1818,549712177088217122676359151752),(1819,604186074354943536044875022504),(1820,720660063086248069),(1821,7896134314484615553175),(1823,36573806527533113527549959),(1824,1139539913710534820),(1825,129207917781061),(1826,139104932921560),(1827,7969961814378463568008),(1828,10884056418588134064165),(1829,4685909891719199383577),(1830,32040297616812779986280454),(1832,71031070384913203875471494),(1833,869299193835290784),(1834,1058430035071910020),(1835,572008833883758630),(1836,15772065941),(1837,454910295165779973),(1838,92919001407633),(1839,8670730907103154741380),(1840,83020040822866),(1841,1319612968828518444),(1842,32038674276312695781498884),(1843,1058434433386553438),(1844,135802303979684),(1845,752161617890566214),(1846,270245118056210477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8c36480db0931 0x317447a87130e22 0xadc46188890b2e 0x13140a24e1988fa) (w 0x2b1467b820f1c53 0x3b407c8e1911b2 0x23f40cb8d6107a2 0xcac452847d125e)) (q (w 0x168c11a8421065a 0xf0c2d2823f0ff2 0x214c15b81bf093e 0x20740b98a150e7e) (w 0xf0c00a897a841f 0x6fc107886b0d62 0x8fe0f58af6841f 0xd4435086a911cd))) (q (q (w 0xa4a210c4f30b46 0x64c07d80f913c6 0x280417b8267048a 0xac210838d071e) (w 0x6fc44482d905ae 0x285439f8853056e 0x1086461886b041e 0x10841948e0d11cd)) (q (w 0x6fc2d085a30b4e 0x157a210c20f09e6 0x1a8239fc26d04ea 0x13cc21083750d62) (w 0x6fe2d181bf041e 0x15403c8b6f0e55 0x64c70f813d0f3a 0xe3c46183c30316)))) (q (q (q (w 0xb0c47c830b06a2 0x22d432683c30226 0x2e7c29c420f837e 0x119c1df84e10a56) (w 0x148c29288a5119e 0x88c0c585910726 0x3340de807d027a 0xb6416b872b11b2)) (q (w 0xad416581f703f2 0x222440e8309060a 0xf0c08988c3002a 0x20e40df88b50c9a) (w 0x10864358351041e 0xb6439582b50fc1 0x349472e80cd01ca 0x230c1c781930f3a))) (q (q (w 0xf0c0df88b50226 0x20e4210881d0ff3 0x1b9a107c86b041e 0xac210c287001a) (w 0x280416b804d016e 0x278e15b88791226 0x1e7403f8c7b1072 0x22241c7818b0326)) (q (w 0xb7c46183c30246 0x207450ac1bf116a 0x83e435820f10a6 0x4f457bc0370799) (w 0x394a5cfc3c3082e 0x17ea63dc0150316 0x31ec292846514b6 0x230c00a85a10b46))))) (q (q (q (q (w 0x26ba52dc20f06a2 0x261c03e82d9019a 0xc1418481f7056a 0x22d41a881130c9a) (w 0x83c1e1881d037e 0x1caa4d7ca5b1072 0x1fc03b80a113ba 0x8ec0c5813d00fa)) (q (w 0x277606683c3083a 0x11c43ce81a91a45 0xf0c46189dd0a4a 0x1f410c49dd819a) (w 0x41c17c872b03c6 0xf0c00a80ed0222 0x21e416b81bd13ba 0xd444d78853056e))) (q (q (w 0x83c40e81bf116a 0xf0a4d7ca5b1072 0x390c20249dd834a 0x1e7439584711106) (w 0x19403e807f00ee 0x387452dc8c30786 0x4341e188a513ba 0x6fc45a83c3103a)) (q (w 0x3944c34c7b841e 0x19341e1830503ee 0x277409e4d2386da 0xc140fb898700fa) (w 0x348c1b683c30c9a 0x348c4f188529a47 0x6fc45a81231112 0x207463d8839135e)))) (q (q (q (w 0x3892107c20f0786 0xf0c10780ed0226 0x20e44d781bf116a 0x154c059420f98f6) (w 0x154e395808302d6 0x22941df8e1b16b5 0x27c46785a10b4e 0x207410783291cb2)) (q (w 0x28924f1c839135f 0x1f8410c8a25856a 0xf0c03b801503ee 0x1b0c3b185ae98f7) (w 0x138c30384810a72 0xefc5218bd90936 0x256c0de8e41119e 0xf3463d8853056e))) (q (q (w 0x39406f872b008a 0xf0c4448417019a 0x239c19681bf116a 0x348e43588c3114a) (w 0x3836395848b1331 0x86470cc59103c1 0x383403b81f71b62 0xf0c1688015046a)) (q (w 0x230c73383c29c1b 0x383403e813c9c37 0x1272706ce1b0786 0x1b0426f80db0782) (w 0x3fc0a686e302ce 0x2d41e181231112 0x387e354869a9c3b 0x18c25784ad140e)))))) (q (q (q (q (q (w 0x169c0c9879d012a 0x21ac461823b0b46 0x119c133896c895b 0x14946d7839109c2) (w 0x230c44485970a46 0x4fc2568552895f 0x64c70e879d00fe 0x244c0f1804d095e)) (q (w 0x383442982df1402 0xf0c00a8d231c36 0xcb419481bf116a 0x83c45288e70656) (w 0x207443589e31186 0x214c16f8912895f 0x278c25780ed0226 0x6fc45a83c310d6))) (q (q (w 0x544ee85c6895f 0x154e257820f0652 0x256c0de8e5f0431 0xf0c00a80cd1ab2) (w 0x1dc70e872a9113 0x134444813d00fa 0xd4450082f703c6 0xf0c00a89dd0736)) (q (w 0x6fc2a98853056e 0x26bc41c820f0652 0x154e45284af103a 0xbdc1a889dd0735) (w 0x12bc1078329002a 0x44c42982b701da 0x6fc45a83c30aa6 0x24ea107c9af1072)))) (q (q (q (w 0x39472a44af877e 0x296c4ab45538786 0x222640e83c301ce 0x24ee0668c7b0aa5) (w 0x5ac0c984711b11 0x1f403f80910f3a 0xf0c20b8235027a 0x65c1e142359186)) (q (w 0xd446c78986935f 0x8d403e83290ff2 0x193449d89af027a 0x20740df88b50786) (w 0x74c31a8544846b 0x1fe62d285a10b22 0x290c30382d50a79 0x233c1df893b93e6))) (q (q (w 0x20c0b584df0ff2 0x191470f47f98652 0x1cac3fc80a1140e 0x107411d85a30b4e) (w 0x3874473820f09e6 0x65c500804d0652 0x22d416f89130786 0x8d44298a151a46)) (q (w 0x222441c881d10d6 0xefc0e3423b837e 0x2f4069849b12b6 0x1b8c37a82870006) (w 0xe4413387090d8e 0x8ec03b898d095a 0x280447381e3032e 0xcb41958d231226))))) (q (q (q (q (w 0x214c50a82df056e 0x165c4448839046a 0x6fc45a83c30246 0x280211ac86b103a) (w 0xe6c10c835103c6 0xb644ad8329037a 0x1dc4c28853056e 0x69400a80cd0aa6)) (q (w 0x8542a5423b8786 0x1304467860f1c22 0x100c20283d1077e 0x1e7439584710916) (w 0x19403e807f00ee 0x20e411d8b9f027a 0x16942d081a51112 0x83c27981bf116a))) (q (q (w 0x20741e182351186 0x6fc45a810d114a 0x2d3c48d41bf8786 0x5cc47181bf0af2) (w 0x2604467420f903a 0xadc4ad82d90a6e 0x334073849b1072 0x11f40df85790786)) (q (w 0x22d41e181971ab6 0x8560b9820f10a6 0x1b0a11acaa9037d 0x37fc67f423b81b6) (w 0x28040f1857f11b2 0x85416f82351072 0x168c40e820f10a6 0x6fc2bc85a5083a)))) (q (q (q (w 0x256a107c17311c6 0x88c4298215837a 0x3342a980771b62 0xf0c0df8579002a) (w 0x1fc23c85f885bf 0x20e416f813d095b 0x105c2d181a5046a 0x15e400a85a1083a)) (q (w 0x21ac1e1881d037e 0x174728420f841e 0x20741e182210446 0x83c0df8579002a) (w 0x74c2bd88ce80bb 0x238c5a78e2b11b2 0x6fc2bc83c302e6 0x5cc4d9885282e7))) (q (q (w 0x88c0f1805d1072 0x6fc2bc80150442 0x12b440e820f01da 0x107420b85a3103a) (w 0x15e41e180150b42 0x380200ac8a5037e 0xf84253405d809e 0x125a0b9c7c10d9a)) (q (w 0x18320dfc3c517ae 0x83e2cf822b0e16 0x38fa115c4d10c19 0x1d4c273423587c2) (w 0x129c25187c119ae 0x126424d842d0752 0x103427342df88fa 0x10361c0852c8787))))))) (q (q (q (q (q (q (w 0x1ce2107c59d041d 0x36bc291844909c2 0x105e23e85250946 0x2d8c20ec42b0a4d) (w 0x83c20b84f91c06 0x3d43e086c3001a 0x125a107c19108fa 0x2d8c256c411078a)) (q (w 0x12c27c84f50d9a 0x83c09888fd094e 0x203440d88150322 0x11f410580d701a2) (w 0x2d8c40a420f85a2 0x6cc36689f30aa7 0x23f423e8a61089e 0x82c06880d701ee))) (q (q (w 0x29841ed820f1036 0x1c3a0d9c47d041e 0x139c16f8749089e 0x126424d842d19ae) (w 0x1f045b1420f88fa 0x126428d84f9025a 0x1f042a942df88fa 0x11f424c849b078e)) (q (w 0xf7c481881b101a 0x23e4307864b1032 0x23f425180ed06da 0x20240d9880b08fa) (w 0x205419e8ab68aa7 0x127c404855309e6 0xcf60d9880b0f96 0x6fc20884f51029)))) (q (q (q (w 0x206c406852b02e6 0x23f423e8a61089e 0xdd4682455381ee 0x127c40a8ab70b2f) (w 0x154c40c882109e6 0x23f410580d701a2 0x6cc405833d01ee 0x1a04330868e8367)) (q (w 0x154e16189b0867b 0x1a422d0c5570c19 0x199c30645a386b2 0x4cc0c888148b4b) (w 0x11f424d84a307ea 0x129c1fa812e8b4f 0x1c2e01381328ccf 0x126c24c82df0a36))) (q (q (w 0x169c40a82df88fa 0x5fa2d3c81b101a 0x9e402c8241029e 0x171c18287d11976) (w 0x3dc404898f06da 0xcfc31c87cb01da 0x199c24d472b802a 0x66c395466788fa)) (q (w 0x205c2d3880b0cce 0x2f9c29345a78366 0x13e4701872b96c6 0x1f043618815082e) (w 0x203423e80f5024a 0x169c06880d71036 0x169e3958410882f 0x205455b87e91041))))) (q (q (q (q (w 0x6cc40b841711fa 0x191c46f41b3893e 0x1c8220bc30b0c96 0x1042390c32f045a) (w 0x1b24160472b87a6 0x300c1a18b348583 0xeac3e0872a8f3b 0x1fe60c885268e57)) (q (w 0x207619681c105b9 0x6cc23e8209100d 0x104439483609073 0x1a3c54d845104ea) (w 0xae419489291046 0x2a3416e880b0c0a 0x18d4099802f0322 0x20e440b83f50e56))) (q (q (w 0x23f4251882101ee 0x10b440a82df09c2 0x36424c849b09be 0x6cc403880d1036) (w 0x39c4ce41b388fa 0x1ca64df857086c3 0x378a395c6690119 0x183241cc3c107a6)) (q (w 0x37a43e34853862e 0x15ca435c7ab0f8a 0x2fbc18448898402 0x902452c6190cc2) (w 0xc2c1b2836b036e 0x262a45ac0150612 0x1f1c461c6690d52 0x23661dd8410919f)))) (q (q (q (w 0x1a4c22886630821 0x11443a748e38d2a 0x239e34986950cc6 0xeec41c8dfb1ad9) (w 0x240e069847d077e 0x5442687ef15e9 0x24a604a80629237 0x160c2ea852f19ed)) (q (w 0x1d241e9870e9303 0x6aa273c42d09ce 0x1d261e983d90e6a 0xf4c3a487350b49) (w 0x26361a38840930f 0x1d0a1e1c4070785 0xe82203c4d1062e 0x236424b4743868e))) (q (q (w 0x9ce1398092935f 0xb6218dc31b0c19 0x20e415d898710a6 0x353c24d847d0e92) (w 0x11f427084e316c6 0x246c432474987a6 0x20cc004883c90a7 0xb402e491b907e)) (q (w 0x11f447e84970946 0x2f34426405d800a 0xb3c59d49bf8012 0xb3e2d989670652) (w 0x27761dd83db1071 0x218a4f1cba91095 0x278c4644a158d6e 0x6e40db830693c7)))))) (q (q (q (q (q (w 0x2fe07c80be94b7 0x385a554c0f9094d 0x2cee321852f0baa 0x2d3e323836f0d3d) (w 0x1b9c22780fd094d 0x11f46a7800d0822 0x2e7e06980db000a 0x150a5f3c10f0ee9)) (q (w 0x186c2a14bef8c42 0x31ee2c185429807 0x31ea5bac0f916e9 0x12fc31a8c7b8a5e) (w 0xda267fc833106a 0x541204369802a 0x249600a89248483 0x283a3c2c0150f09))) (q (q (w 0x545204a0f802a 0x280e00a8a029483 0xcca542c0151509 0x545704333802a) (w 0x264e00a899295c3 0x2bc24d0c0151341 0x545964af1802a 0x279600a89e4965b)) (q (w 0x2c6a59ec0151679 0x5443e4b1b802a 0x2d3600a8b4c90fb 0xe52009c0150025) (w 0x5414d4395802a 0x6600a80188537 0x253200ec0150039 0x54443494d802a)))) (q (q (q (w 0x28be00a8a2e910f 0x30d2552c0151549 0x544b74c35802a 0x2c9e00a8b2692df) (w 0xdca57ac01515e9 0x5413f4373802a 0x341600a8d5484ff 0x256263fc01518fd)) (q (w 0x5457d4959802a 0x315e00a8c5695f7 0x97a60ac0151829 0x54205425f802a) (w 0x348e00a8e068817 0x37c26aac0151b9d 0x545374d59802a 0xfbe00a83ee94df))) (q (q (w 0x374250cc0151431 0x165c41a4015802a 0x21622cbc827107e 0x25426c4c7c71056) (w 0x1fca6e7c005016e 0x6dc3f788051676 0x378e08187749ba3 0x1b7c58280b701b9)) (q (w 0x37a601680050822 0x1c426f8c0130f65 0x165c41e4dfb86ae 0x4c00e877a8b2f) (w 0x383600e87749c0f 0x1eba708c1b30f51 0x1f1a70bc8271b2e 0x245a70dc83f1b2e))))) (q (q (q (q (w 0xadc6b04e1d819a 0x1712712cd4f1c3f 0x18e464f45c587a2 0x234a64fc1d10b22) (w 0x126470880cd15e6 0x2352715cbfb08fa 0xcca579c0cd15e6 0xabc3508bb10bba)) (q (w 0x1e9c5d8c3750d62 0x1f3c5d84e3d9c22 0x38442798e3d01b2 0x38ae715847d1c36) (w 0x37c600e80191be1 0xe7c1d282a106d1 0x16440e685649c7f 0x38ae71589168acb))) (q (q (w 0x2e3c2f585ed0a85 0x183c30d85dd0666 0x1ac41ba879d0d42 0x6941dc87cb09e6) (w 0x11f44118817092e 0x1fba2f6ce2b17f6 0x27360dc81b5139a 0x17b25c7c4c519bd)) (q (w 0x151a2f6ce2b1a12 0x38ae2c881cd0b6e 0x17b643785ed11e1 0x2362720c3811431) (w 0x1a7a721ce1f1a9e 0x42c1c0893d0c4a 0x1f41114e4f8c8e 0x241c0c34e51879a)))) (q (q (q (w 0x42c1c0893d1a4a 0x292a483c6471b1e 0x129a525c937131a 0x292c07b849713ba) (w 0x19a45a7800b08fa 0x21ae43580d10d56 0x1eb470f8d4f0959 0x2c23e886b01b2)) (q (w 0x245c3558669169e 0x13cc2f684f909ea 0x18dc62082ec895b 0x21ac3e7827e90d7) (w 0x13cc06686ab0336 0x292e06c87b890d7 0x17b4256891710d6 0x21ae4ac839a895b))) (q (q (w 0xb140cd8b4f924a 0x33417182e70392 0x18dc1a08917100a 0x17b423e84ad1c36) (w 0x13cc71e44ad9c22 0x1aac4e6827e9883 0x9fc4a0883284ff 0x13cc0668c4101b2)) (q (w 0x12b448b86ab0cd2 0x2bcc24c427f8bda 0x3844256827f1c36 0xcd44ac427f88fa) (w 0x1f3c0cf897b1c7e 0x25bc4ba44ad8d56 0x4c00e875c9283 0x25ee4ac83a292df)))))))) (q (q (q (q (q (q (q (w 0x38fc1a2833506d2 0x1aac4a049cd8d56 0x250631b83411872 0x1aac1a383751a3d) (w 0x31062f6827f15e7 0xb1c08481cf0eed 0x34961738d5b05c6 0x127c31b83411c3a)) (q (w 0x363e0cf88230c9e 0x24dc6c489051aad 0x24160cf812310b2 0x362620581cd0445) (w 0xd1c24b8e431209 0x48c002847d019a 0x20fc27a84f91046 0x2562482c9171b1e))) (q (q (w 0x363e1d2839f06ca 0xcd4596895915f9 0x24144644afd9b1e 0x9fe2f6827f1882) (w 0x1b0c5ad83c51c05 0xad40e888651ac2 0x267417382e31082 0x33406b80d1069a)) (q (w 0x18dc3d7880b10b6 0x218c48b847d1c2e 0x2cf2482c5ed04fe 0xe0c6784c419892) (w 0x187c17389e519e3 0x18dc3348c0b1882 0x358643887d717aa 0x210470f8d4f135d)))) (q (q (q (w 0x35844138197120e 0x202c42d847d019a 0x9024d7c91710e2 0x13d44d74d618706) (w 0x9fc2f684f309f2 0x9fe13f8863120a 0x17b641280d90f59 0x904164816d064d)) (q (w 0x8d43de416d9432 0xc9e06c8d4f0f76 0x5ca482cbe914aa 0x11f43d5883501a2) (w 0x26be23e8e2482e7 0x2d940988e330d85 0x17b44d787ab01a2 0x11f435184969b1f))) (q (q (w 0x1fe44f987ba9c3b 0x3b41f884a69c4b 0x33464f8e1c9c7b 0x245c23e84970772) (w 0x363c2084e1d9c22 0x13e4213851d1c06 0x1f126c7c02d09ea 0x125c48b8d8f0ff2)) (q (w 0x28626c7cb9708fa 0x191c52d847d1c7a 0x1f3419381729c7b 0x38f471589050c42) (w 0xb41dc84270822 0x1ef47308a1882e7 0x1fe47128b531c56 0x191c1c08a5b02e6))))) (q (q (q (q (w 0x13d427c84f31b1e 0x11f424b83b9172e 0x5ce70e8e11122e 0x3344108c9f0d45) (w 0x11f424b89170772 0xd5c6f481ee864f 0x3740038b751b36 0x13e470186dd0e06)) (q (w 0x20f23e6c02d09ea 0x245c5cb8857135e 0x24140cb8906920b 0x13e427984270822) (w 0x245c41080cd09ea 0x241623e8497172e 0x1fc5a9c4c5028d 0x1f326c7c0cd0f16))) (q (q (w 0x127c2088d8f135e 0x2e5c27a84f90c9e 0x62c091847d092e 0x125c41083bb0326) (w 0x149c0c5890708fa 0x13cc1938821120a 0x9fc0b98917019a 0x1b3402584a682e7)) (q (w 0x64406887c10262 0x109c208432788fa 0xb45cb87f9064e 0x1f3648b847d092e) (w 0x356a0b9c17311e1 0x363e0858905832e 0x3832699c5871a65 0xe326cdc0130032)))) (q (q (q (w 0x37a616b8df5048a 0xd5c6fac55903dd 0x383625082f705f2 0x3876195832d0e21) (w 0x20c259bcb371045 0x23ea712c7b901b2 0x4540f88775150a 0x24f452d83070236)) (q (w 0x38f616186470702 0x1f320b9c173118d 0x151a3e6c4f909ea 0x125a71fc5910b66) (w 0x38fa721c47d13ba 0x1eec0e884970772 0x2fec708817308fa 0x1b240d58c669ca7))) (q (q (w 0xd341ed83d905d6 0x135431b88bd03a2 0x2984721847d14c2 0x1f3400581731096) (w 0x1264068802d019a 0x394c23e827f092e 0x26720d5ce1117f6 0x11f40d58499019a)) (q (w 0xd4c2d241ab82e6 0x2e45ba84a71c1a 0x1406e8dab000e 0x208c3f4817289ab) (w 0xf6c25345a5902e 0x2fec2d247e981f6 0x21341a6809e8b4b 0xd4c1dd898698cf)))))) (q (q (q (q (q (w 0x36ac25380b916ea 0xb4091800505a2 0x277423e8917092e 0x141688dab094e) (w 0x11f424b802d0246 0x2fec2d28c67122e 0x9fc27a8917019a 0xba205cc1ab02e6)) (q (w 0x14f22d2c1b9036a 0xe0c5b049878a56 0x27c17489e50c3e 0x319e0e886370b4a) (w 0x152a679c38319e5 0x27c6338b0d0ce6 0x232445e863703a2 0xee406684f3102a))) (q (q (w 0x2e45fd8499092e 0x355a05cc17308fa 0x279459b81f106fa 0x245c06682e70b4a) (w 0x6ac05c82c30c6e 0x26bc46c40b982e6 0x13e427a87cd0f56 0x12642f684970016)) (q (w 0x3643dd41ab88fa 0x6ac71246739066 0x11f413f80b90932 0x190c1c18da28357) (w 0x6d430d8c408f9b 0x38fc2c88e2b0a86 0x213431a86a90b66 0xee42798809077e)))) (q (q (q (w 0x2366334847d092e 0x1b7438189af09a9 0x11f470187350822 0x2c1dd84f509f2) (w 0x126436ec497005a 0x6ac46c812308fa 0x22f246cc27f02e6 0x310259bc8d917f6)) (q (w 0x16cc2c88e2b1806 0x1fac31a86690d52 0x13cc46c8b37102a 0x11f424b83b902e6) (w 0x216409186dc91b3 0x11f413f84990356 0x6ae46c88c911b2 0x356a13fc4f31799))) (q (q (w 0x65c08580cd093e 0x19fc2768de08dbb 0x176c50185bb132a 0xdfc35487eb1342) (w 0x2cde196896c91b3 0x5ce0d5827f02e5 0x386c24c80cd1b1d 0x127c05c81ab02e6)) (q (w 0x2f2205cc64f08fa 0x5ce06b81311c66 0x2c42b87c501ee 0x9fe06b83268357) (w 0x133426f88c30355 0x2e427c84e30a36 0xcfc26a886e8357 0x4243ba802111f6))))) (q (q (q (q (w 0x215c0cb8d5b0206 0x334327849f1042 0x11f40d588c30246 0x138c266873509be) (w 0x2c5b186df0e0e 0x1f120d5c4f90172 0x137c461800b05be 0x197c01c43278172)) (q (w 0xe0c39b818504fa 0x10c542815d0106 0x4403e81cf11f6 0x356c08181090eea) (w 0xe641080e7032e 0xe213ec3531ac9 0x126c1dc83271186 0x193c23e849f0356))) (q (q (w 0xe605c84df09e6 0x137c70888c31c79 0xd846b741ab8172 0xe417781ab0246) (w 0x6ae46188c68073 0xc9e31c81d11a65 0xe405c84df0355 0x268454289768073)) (q (w 0x5cc16f41ab86fe 0x3dc266851b09c6 0x20c40b9ca37089e 0xe441480b90f56) (w 0x135614b80aa889f 0x9f615f827d16e9 0x40c0848b8f0f65 0x201c0cb864f093e)))) (q (q (q (w 0x127c6ad8039089e 0x197e22781970c9e 0x20d4361852b04f9 0x246c35482f1078e) (w 0x126c41e86691052 0x3943d9804508fa 0x137c27980cd01be 0x13e426684e30e72)) (q (w 0x201c25688271052 0x2e401c844f107a 0x9f601c88310cbe 0x20f2227c27f05bd) (w 0x9f441284f3179a 0x34fc44040398072 0x43c4c1427d87a2 0x37c0728790895b))) (q (q (w 0xa6415282408cbf 0x17b416f87ac8dbf 0xc6405f473785a2 0x126c01786c316ea) (w 0x387c15b89af05b6 0x1f1218cc6f108fa 0x260e06c86f1979a 0x13cc4c182df0de1)) (q (w 0x13e45b183190e6e 0xebc26684e31c06 0x199a378c0390172 0x2445e473781ee) (w 0x231c26f820f078e 0x389443d847d0936 0xb4405c86f10f72 0xbc4427420f8072))))))) (q (q (q (q (q (q (w 0x19a44df82350d52 0x241c410423590ae 0x8d432786dc8de3 0x138c39c83191a9e) (w 0x48c00284f916c6 0x137c01c820f099a 0x359236ec4f30172 0x213c16c852b0656)) (q (w 0x1aa436182f10576 0x126c00289bf078e 0x902483c8570cd2 0x59c0438983829e) (w 0x241a4dfca0302d6 0x1b7426f84f308fa 0xc6442b8af31082 0x13e45b184e30e72))) (q (q (w 0x13341078123000a 0x13cc11a80390172 0x138c39c831909be 0x48c00284f916c6) (w 0x2e42668039041e 0xb2c0728774846b 0xe0449e86f1095a 0x2f34410810b032e)) (q (w 0x8d6279820f046a 0x231c27986a913c5 0x353c24d46dd846a 0x35f4282842d0eb6) (w 0xc643a64505899a 0x133428283c30ea6 0x48c002847d1c3e 0x2e410782350dba)))) (q (q (q (w 0x34fc43340398072 0x8d66fa860c841f 0x141631c81d114d5 0x1b761be83770481) (w 0x1dda378c52b1a75 0xd0456b8985142e 0x23c441f86370586 0x23223a6c85910e2)) (q (w 0x208c3a680d905be 0xb7e01c87c7112e 0x232427c844f16c5 0xb7c01c80b9112e) (w 0x21aa16fc0390f8e 0x1dc714444f829e 0x39406f87770e9b 0x127c0858d8f032e))) (q (q (w 0x208c16f88590c9e 0x5cc46442df8072 0xe444b80b90f8e 0x39c692417385be) (w 0xc6441f8637069a 0x138c5b18e03032e 0x1334327849f09f2 0x23c444b88230172)) (q (w 0x23240b982df0072 0x38f442b40398072 0x5ce07688fc8173 0xb402785f312a1) (w 0x125c5cb84a30a46 0x11f447e8917016e 0x384446180b885bf 0xd1c4ba40b989be))))) (q (q (q (q (w 0x209c41e836f0d56 0xb7c70880b9104a 0x1f04385849a8173 0x1f1213fc47d04fe) (w 0x2d8a2f9c7ab1186 0x1c2e13f85250892 0x128c1d585f30322 0xb7c26f80b911fa)) (q (w 0x5b205cc03908fa 0xdbc1ce82950542 0xd140b98a1882db 0xdbc33486ab02da) (w 0x27343d687a70f8a 0x385c6cb87c50f4e 0xb7e1688e1108fa 0xdcc355834702d9))) (q (q (w 0x1e9c3d787c50cd2 0x3d441c43738f5a 0x126c078847d0946 0xdcc06c88fd075e) (w 0x138c2708e1108fa 0xb7e01c80b905be 0xdce24d89dd0945 0x245c2f9c0db1b9d)) (q (w 0x23f423e84a3009e 0x21ae1df87489073 0x20e42f989079286 0x11f4251804f075e) (w 0x20e601c80b911fa 0x20e40c8870b1b2d 0xb7c47e83af0946 0x2e601c847d0172)))) (q (q (q (w 0xb7e23e8d5d092d 0x17623e805d0931 0x17426f88cf0f89 0xe405c8c210f56) (w 0x26bc1e98b6280bb 0xb7c48382ef0016 0x23f407d84a300ba 0x11f405c82ef0016)) (q (w 0x1c04378405d8072 0xb7e0c58d5a8173 0x125a385c4ed1711 0x2d0a41cc47d1abe) (w 0x1d263a483d310d6 0x17ea28bc1970a2d 0xce44f286df0bba 0x16e433c867b086a))) (q (q (w 0x1d222fdc6370cd2 0x6ac47c474988fa 0x215c41e864701ce 0x201a0d5c8211002) (w 0x24e2435c80906c2 0x39406f87b303ee 0x230c41281971ab6 0x233e076864f093e)) (q (w 0x21aa483c1c914d5 0x6ae07681ab119e 0x3b424f85171079 0x230e461880690d7) (w 0x20d2467c64f0a2d 0x150429585a915f6 0x12546ce802b0a7a 0x2b8c3e784df000a)))))) (q (q (q (q (q (w 0x13c48d86a90e56 0x233c07c847d0946 0x6ac327886b1186 0x3b4091883909be) (w 0x127c02e803911fa 0x7cc04e80628357 0x128c02785f2813b 0x20e43a481aa8e57)) (q (w 0x1447e84a3009e 0xe423e805d0246 0x20c43c788bc80bb 0x97e0a6825e8357) (w 0x17407689471095 0x2772435c03911fa 0x3ac3bf48c381e2 0x7e444048cf81c6))) (q (q (w 0x23f407684a31272 0xe423e886b104a 0x30843dc486b9c22 0x21ae02e803910d6) (w 0x246e327849f0a2d 0x246a4a3c28d12c1 0x297a48dc8fd01da 0x21aa4b0c3b9193e)) (q (w 0x17441880391236 0x27365f3885690d7 0x278e45f8d3f1179 0x128c1e883d9077e) (w 0x3894610884b0936 0xb4401c847d0f72 0x21ae02e881510d6 0x127c6ad874d0cbd)))) (q (q (q (w 0xcb46fe4a178c9e 0x3b40cb8a169433 0xe440a886b11fa 0x3642f9405d80ba) (w 0x285e16585e890d7 0x381a4b7c01912dd 0xd941204ad78032 0x128c1ec88de86cb)) (q (w 0xb0c47e80ed0bd2 0x208c610885908fa 0x23f4078837295c7 0x386c41f84e101b2) (w 0x225c23e88c915c6 0xdce02e80390f8e 0x17a4314858b10b9 0x148c13f8b6295c7))) (q (q (w 0xb0c2f4427f8322 0xd340cb8d2495e7 0x208c1b9864f093e 0x1744788637019a) (w 0x225419388de86e7 0x126c25183b907b2 0x174411803908fa 0x1d2441c437386e6)) (q (w 0x11f4251804f112e 0x1741b9883f11fa 0xe602e88c90072 0x13ec2628d0d11f9) (w 0x176708864f093e 0x1721b9c26d03dd 0x201c40a8e1101ce 0x104202ec0391016))))) (q (q (q (q (w 0x2dec6d787c10892 0x13ec09280d70a4a 0x1adc1ce47498756 0xb140e48959124a) (w 0x18dc1a082e705c6 0x1e9c3d587af0f8a 0x23f402e80cd0e92 0x11f401c89f109f6)) (q (w 0x6f42d4853a95f7 0x2f0c5a88d550a56 0x1f143de87bb0c6e 0xcfc2828af30f4e) (w 0xf0466487af0f5a 0x13ec47e80ed1bf2 0x126c21689f10756 0x2bec24c84e109be))) (q (q (w 0x14ee02e803908fa 0x23f429d88c30f55 0x126c4f883ab09f6 0x11f457d849909c2) (w 0x3e44ee453b8072 0x126c24c84e10a76 0x23f44f883ab15f6 0x14ee01c847d09f6)) (q (w 0x171a461c1f919e9 0x17419f884b055e 0x2d3a2e3c53b0336 0x2d3e0b38afb829e) (w 0xe6c22082ad0121 0x2bec4928b4f02c6 0x6d40e481cf0883 0xcfc0cd8afb85c6)))) (q (q (q (w 0x234a5a7c863019a 0x1cdc2e34b9799a2 0x17429d8b4f0f72 0x14ec418853b10c6) (w 0x1a2c1af82348a77 0x267a11ac2f705f2 0x2bea2e3c9e50dba 0x174073833f033e)) (q (w 0x1dc4f44afb8a76 0x97e081825e93d3 0x2d3e01c84fb10c5 0x2d3a5e1c5a90a81) (w 0xa844924afb95f6 0x2f9e68f83a5169f 0xe427d8afb1061 0xd961b5836495f7))) (q (q (w 0x14ea1b5c0ed0a2d 0x209a48dcafb1236 0x5cc6ad4bfb834a 0x2fec327849f1807) (w 0x319e48d853b15f6 0x343610c8e190441 0x20cc25f85910bed 0x37c3a687b29a3f)) (q (w 0x127c47e80ed01ca 0x17429d8bfb0c9e 0x17648d8afb18ce 0x14ee01c84fb1029) (w 0x243c17d855b1c41 0x1c1c602474d86b2 0x9c4028891b83de 0x129c48782fb0ab6))))))))) (q (q (q (q (q (q (q (q (w 0x8c2004afb88fa 0x38225fdc3c10936 0x192c6414c678782 0x20244108637141e) (w 0x9c448d4c838f96 0x1a5472b84510ab6 0x11f4251804f06b2 0x320a48dc03911fa)) (q (w 0x128c076891b01ce 0x11f4708853b11fa 0x46c3c8453b80ba 0x2a2c2e38c83822a) (w 0x1fac31b8989131e 0x13ec29d88c70586 0x1c043a645c78072 0xbec06b80510d82))) (q (q (w 0x3dc39b8a3716ee 0x1ee42e3884b06b2 0xe427d805d10f6 0x34406b86cc8b8f) (w 0x2bcc4ce88dc8e9b 0x28de4ce88d29313 0x92c692c2450725 0x34ee633849a9a67)) (q (w 0x2bea6aac3a918cd 0x2bee01c83590a02 0x319a6aec42907fd 0x1ee433380f101ea) (w 0xea428084ff09f6 0xe423e80cd0936 0x1ef469f87ba8ccf 0x171e33385c69abf)))) (q (q (q (w 0x2d4a333c01b04bd 0x193c24f840500ca 0x140cb874f0852 0x11c2004b538246) (w 0x2d4a1edc3db094e 0x140427f84fb092a 0x28da6b2c5c70072 0x14ec1df8961193e)) (q (w 0x11f46b284970772 0x212c1df81aa92c3 0x7c436e8d56946f 0x258451b849a993f) (w 0x14ec01c84fb08fa 0x126a4b0c5c701ce 0x11f46338bfb1b56 0x17401c835916ea))) (q (q (w 0x28de57d84a101f6 0x171c091800512c2 0xe402e84ff0a02 0x258613a85d08b8f) (w 0x1d1c2048ac111c6 0x1b9c375849716a6 0xeac4a880fd0782 0x2dc25183d9009e)) (q (w 0xe423e8df911fa 0x2d8a07ec5c70246 0x2dc07e88391322 0x23f4251804f0756) (w 0x11f46fc81230b8e 0x6ac42540fd8072 0x6ac16f85248357 0x3f424d83bf07e2))))) (q (q (q (q (w 0x11f4251864f093e 0x14ec2e388fd01da 0x262442540fd81ce 0x11f4076849b019a) (w 0x1eb457987bc8357 0xb7c13f81aa85bf 0xeac47e80ed07b2 0xe423e8df90946)) (q (w 0x9fe0d68d6c8357 0xefc4ee87c10582 0xb7c0d580f10782 0x3b45e8853b07b2) (w 0x11f4251804f0756 0xe402e85c711fa 0x1742e3891b01fa 0x3f427d883081fb))) (q (q (w 0x180434941ab8072 0xac182853d06a2 0x9f470081f91066 0x209440388291102) (w 0x128c02780ed01fa 0x6ac47e847d0936 0x15da16fc1230072 0x2b0430685c90a52)) (q (w 0x192c0fc8cc90cc6 0x20a420288810852 0x1d4c1e184a307a2 0x35c093874d0582) (w 0x2dc16f87ab0e92 0x201c414849b092e 0x13c5e880fd104a 0x6ac47e847d0946)))) (q (q (q (w 0x2952160c03900ba 0x6ac25182c104fa 0x3f4403847d104a 0x13fc2808a368357) (w 0x3f441481ab1236 0x20aa02ec03900ba 0x65c214840500ca 0xf6c24d80cd173e)) (q (w 0xe427f805d08fa 0x214c46940fd8246 0x11f4712849a8357 0xe427d805d05a2) (w 0xb0627d884a84fb 0x125c01c827d01fa 0x3344ab40fd88fa 0xb7e26d840484fb))) (q (q (w 0xf6e36e8a530481 0x2002227c333089d 0x1d3a26dc1b51c7e 0xea428084ff085a) (w 0x241229dc03909f6 0x42c29d8917019a 0x171e07e864f093e 0xb062e382c10071)) (q (w 0x1ee207ec53b01f9 0x3f46cb803909f6 0x3f6160847d00ba 0x34c06d804f12a1) (w 0x23f424d84a301b2 0x3f402e847d075e 0xaec3898bba8583 0x198c63b8951065a)))))) (q (q (q (q (q (w 0x11f447384e706b6 0x2f44027842d0752 0x14ee1ec83bf0782 0x16442d9863517dd) (w 0x301456045c7811a 0x14ec273835b0f82 0xf0421683a911ce 0x128c01c8df907b2)) (q (w 0x17407e88fd08fa 0x83e1078aca89cf 0xcb415d81c705b5 0x2d8c63b89510dfa) (w 0x12541d4805d09ce 0xefc1e088fd009e 0x11f425180391bf2 0x34fc3be44e781fa))) (q (q (w 0x2ba40a280770ebe 0x48c4a8819f016a 0x1314273820f01da 0x127c1e083bf07b2) (w 0xb0424a83a90c9e 0x128c02783d10246 0x83e07e88fd08fa 0x264a29dcad10d29)) (q (w 0x12b46ba8db106ee 0x1d4e06f87748e8f 0x278c2708cc91abd 0x128c6fc83d107b2) (w 0xea41e083bf08fa 0x3f4160820f085a 0x376c3bd420f8072 0x263405a81a50192)))) (q (q (q (w 0x131427084a313ba 0x139c07688411096 0x193c23e849f11fa 0xb041d484df01fa) (w 0x326091820f10ae 0x128c42584e113b9 0x3243d688fd01e2 0x11f416083a9041e)) (q (w 0x1cac47e40c981fa 0x11f424c8d9701fa 0x1262064c05d0192 0x92c0e3420f8be6) (w 0x139e16d82d90753 0x27745b182bb0dfa 0x11f46fc83c1077e 0xe4160849509c2))) (q (q (w 0x205407e84a3101a 0x83c064805d08fa 0x128c02781b300ba 0x3f406488fd08fa) (w 0x6b46fb8dfc8193 0xd7438487f50c1a 0x1c04383826d0d16 0xf6411a82f905ee)) (q (w 0x2c15b847d0942 0x104207ec50105de 0x3e43668c671aba 0x387c07e84a717f6) (w 0x324177800b08fa 0xe428084ff00ba 0x2b041af85d081fb 0xbbc005874f11c6))))) (q (q (q (q (w 0x388434a41b38ee6 0x91c736420f9402 0xd74139870d0152 0x1014038820f06be) (w 0x6540d984290862 0x1b5c37986d10e02 0x26bc36186bd0d82 0x246c15b849b01b6)) (q (w 0x24bc01c83d91bf2 0x23f407c847d1c3e 0x324177800b00ba 0x319c366827e8153) (w 0xf6405483c1077e 0x387c15b80391bf2 0x24bc177800b08fa 0x32402e88fd01f2))) (q (q (w 0x138418c87388153 0x37e40548b6309c6 0xe4177800b08fa 0x3f4064805d1842) (w 0x13fc2808c668153 0x2c70f84970072 0x2a424c80d305de 0x3f602e80c908fa)) (q (w 0x126407e8903125d 0x387c15b80a9092e 0xe4177800b08fa 0x230a01cc0c900ba) (w 0x338434888d706a2 0x1762ce859b0b3e 0x78c0fc855f11ad 0x2332054c59d0b36)))) (q (q (q (w 0x235c69f80c9891a 0x16742cd859919c2 0x233207ec0391036 0x338446b83bf064e) (w 0xe440d859d0b36 0x33467341958772 0x6ce5fb849b119a 0x2fdc0d986391199)) (q (w 0x167c30682b5032a 0x20dc23e881b0b3a 0x171420b41958072 0x166c02e8ce101fa) (w 0xadc42880a9056a 0x167423e859f0c1a 0xe601c881b032a 0xcca02ec0ed1361))) (q (q (w 0x27bc3fe40fd852a 0x31b20cac1b50f9e 0xb9c5458a850dba 0x6ce16186410c66) (w 0x8d608d81151121 0x1634139cd8d0ae5 0xb06567857284ff 0x6ca18cc99d11d9)) (q (w 0x14f20cac039032a 0x14920d9c8d30d46 0x1d2425144178326 0x20f2214c47d11fa) (w 0x196a218c83b1b6e 0x127c263848d8b2a 0x129e2638c8c8943 0x241a18cc0390631))))))) (q (q (q (q (q (q (w 0x157e1be86dd150a 0x8d418583050c1e 0x38c075889103ee 0xe43fe82c30632) (w 0x7c42af8306846b 0x18cc32082c3150a 0x1df218cc34d1002 0x1d7c18381f91bba)) (q (w 0x6f4320811b0dba 0x141461c81c90586 0x38c0758319167e 0x65611a8633032a) (w 0x2d0418581b70abd 0x18cc32082c3032a 0xed43164195846a 0x22c0b14235876e))) (q (q (w 0x165414c8dec82c7 0x157e70982208633 0xa2422d8241054a 0xc142c6890910ba) (w 0x190418582c90c52 0x17ce27981728b8b 0x65601c81950861 0x2a62218c58d1445)) (q (w 0x424448468b839a 0x25dc22046d18206 0x15ba220c33f11f6 0x33410546d78bb2) (w 0x9043388b688de7 0x1d260c98a7a8e57 0xb9a3fac2990445 0xb1c071814d1b0a)))) (q (q (q (w 0xa640f982209057 0x214e01c88c49073 0xd3428b88fb0da1 0x220601c849f0a2f) (w 0x203a473c0771121 0x137c4c549038a1a 0x1cac2798cf0920f 0x302c4838523069a)) (q (w 0x1f0c0c887fd0d52 0x3dc6b388ef0cd2 0x215442988810f86 0x23ba440c03911da) (w 0x3342483c9411ace 0x241c436491b819a 0x1f0a483c8ed118a 0x220448380f70a2e))) (q (q (w 0x127c01c885511da 0x2e3c3684517832a 0x241e03a8b909103 0x255e2d985910a89) (w 0x61a4bbc34d15dd 0x2a64120498984f6 0x9e44f287fb1616 0x1dea3fdc21f0446)) (q (w 0xabc1cd498b8206 0x26460ca8856931b 0x2daa3fac5950fe9 0x2a1439549dd8c76) (w 0x1f403b87748e57 0x2a1416387f513c7 0x200431982e305d2 0x252c43742c781ce))))) (q (q (q (q (w 0x165427d8a230d72 0x28dc30081b2946f 0x377446e81bd0a62 0x231c31982c7037a) (w 0x6cc4ee88f08367 0x6ce28b89910c66 0xb8a163cc3b0a89 0x28de0738991950a)) (q (w 0x278c111821f04f2 0x234c2c981d11106 0x6ce28b81b31002 0x126a53dc46d198d) (w 0x30c40d94a9994be 0x37744274ac18a2e 0x2bbe1a687fe95d3 0x1bce3798ac10366))) (q (q (w 0x11f4560c9f11179 0xf6431d88d515e7 0x1bcc618863d1196 0x1fea379c1b30a2e) (w 0xf323fdc1d1134e 0xedc69c4afb93fa 0x220c3fd807d00ee 0x18cc379859303a2)) (q (w 0x29820d9c1b30a2e 0x213446587bb07b2 0x145c31984a08de7 0x11f437944a18366) (w 0x18f417480cd0416 0x18cc0ca84a10c3e 0x1ef2250c1b30a2e 0x1fa46dc46f39bba)))) (q (q (q (w 0xad41738a8504ca 0x3dc23e82fb05ee 0x1ffc19f886706b2 0x126c06680d101ae) (w 0x1bcc07b8b2b1bbe 0x18cc005847d15d2 0xefc31e81bd036a 0x145c3198195091a)) (q (w 0x6cc24f84c70942 0x3912250c8d3091b 0x18f46a346f38b2a 0x2ba607b8d668ff7) (w 0x2352379c4c70de5 0x22f439e87fb1b42 0x21343dd80f7098e 0x65424f84a1091a))) (q (q (w 0x6560d985170c66 0x15242a2803f1875 0x186c30f82e9091b 0x164c0e88aa70943) (w 0x145c319849f032a 0x72412041958366 0x6ce17382e3058a 0xa8c4834517950a)) (q (w 0x3ac0718774920f 0x9fc00781e09657 0x183c10f822104a2 0x65441e4b538c26) (w 0x2dd623e849696d3 0x30c243ac8750441 0x13ec65a88350c7a 0x20c401c883b16d2)))))) (q (q (q (q (q (w 0x277441f4b8f832a 0x20ec5b4862f171e 0x125a5b4c1950072 0xd1c4134b8f97ba) (w 0x2e7e57488249723 0xf325ddc9fb101d 0x6344864bdd83a6 0x30166128b3c97f7)) (q (w 0xf7e1ef85010945 0x164c0e884a11441 0x14bc2c3848c984b 0x240a61dc3d911b6) (w 0x2c2c24649038a2a 0x18cc6124c6d813e 0x31de26389b6984b 0x30e4664c5bb1249))) (q (q (w 0x18641a0839d0cf6 0x18cc6188ad5055e 0x90453786d699c3 0x1b7c2ee8d1e99cf) (w 0x34e63e7833b1406 0x183424d82d30a79 0x116c36f855e9a7f 0x17a457182c91212)) (q (w 0x1a4097455f83f2 0x357e0848de29a8f 0x17126b2c5c90ae1 0x11f45cb45c583f2) (w 0x35b63e28b6901b2 0x2d7a6b7c1f904fd 0x1b746914d7d805e 0x262e084898a9b0b)))) (q (q (q (w 0x23b26c6c49f1209 0x2b3c1d94d8f8072 0x171465a88dc9b2f 0x127c47884fb0216) (w 0x1ab46c78801118e 0x105c3d04d9d9b1e 0x379c5b144179b96 0x1fa424d8da19a9e)) (q (w 0x27cc6d1c47d077e 0x224c6d14dab88fa 0x11f44f98b6910ae 0x234c4638d9d1b47) (w 0x1242b04d6d9ada 0x65c4754dcf8802 0x87c13c82069bb7 0x46c3ba42078446))) (q (q (w 0x36742634ddd822a 0x18c42c9849f1b26 0x2a1a6cecd8f1ada 0x35b466185c9041a) (w 0x231c6ce88571b1e 0x23746578a86841b 0x8366c788c7041a 0x2342548c1911521)) (q (w 0x164c48e4d6d99a2 0x14d629a849a923b 0x363c35c820d10dd 0x294e1bd8a52841b) (w 0x35ba4edc19f13b5 0xee43294d6f8c82 0x164c3188c0e9b3b 0x379e2c6865c9bc7))))) (q (q (q (q (w 0x7e46b78b0716a5 0x163421886130c82 0x17cc34f4b079bc6 0x185c3088381127a) (w 0x29262c98a488be7 0x2c1c46e8caf118d 0x2da4168820d1b1e 0x17cc66c4b07893e)) (q (w 0x23c41068d8f0c82 0x368c46345f3960e 0x32bc47845f38be6 0x10c432b88dd0c76) (w 0x17cc46985930c62 0x8364638d8f041a 0x67c5f380fd1481 0x17ce15789da81fb))) (q (q (w 0x276e0da81b70435 0x9fa0f0cded03c1 0xca41b3427f8c7a 0xadc07b890105ee) (w 0xd440c5839e86cf 0x240417b890b0652 0x2372583c2b701ee 0x92c1b14b5391e6)) (q (w 0x240453982f904da 0x7ac6de43639c16 0x35961e88d6499b3 0xd6415b80ed05ed) (w 0x363e0c98c369adf 0x5146ad80771a25 0x13140cb8cdf0da2 0x368e35b886c99bf)))) (q (q (q (w 0xe43e1849f19bd 0x37c3a3889099bf 0x42c0cb8d5b11d6 0x378e310868a8e8f) (w 0x6946ad88eb1a25 0x12641dd874e9a27 0x363c3cf474f8936 0x223c6d54df580fe)) (q (w 0x319c6d084969b57 0x34c27a84f908fa 0x36865b4847d0fd2 0xb6416d832d038d) (w 0xa8c14b82409bef 0x2d8c1ef820e852f 0x353c1ac847d16ea 0x359c07d86c10e02))) (q (q (w 0x83e5b480d301b6 0x24d41efc4fb1189 0x3c423e8d3a96eb 0x37e60c8830c81e3) (w 0x337c0c8830d16d1 0x37f601c885316ea 0x13d46fe80f501e1 0xe4447885309f2)) (q (w 0x3c65b48cdf01b2 0x256422780151559 0x66c1cd899f0542 0xfd4251401586da) (w 0x64424d847d0266 0x52227c47d01b2 0x2154227886d068e 0x214c47e80ed01ee)))))))) (q (q (q (q (q (q (w 0x8345b48cdf01e2 0x215200ac0390ffa 0x13ec4778ba91b56 0xe42798015041a) (w 0x23f4078c85316d2 0x83e1df820e955b 0x4fe2628df5027d 0x272266fc3531bf5)) (q (w 0x36ae32185e30706 0x127c06680ed027d 0x240a09fc1970072 0x4fc1054df5932a) (w 0xcd4492897a827f 0x25ee0cf8be7068a 0x2ab409f8be790da 0x1ff410680f110a6))) (q (q (w 0x3c601c87c3002a 0x1a8430e85e51775 0x16fc50183830d3e 0x18d43fe86790cfa) (w 0x127c440413f8cd2 0x179601c87c3032e 0x904350c5c11289 0x18d46798a531406)) (q (w 0x23bc0cb85e51103 0x1ff410684f309f6 0x3c446887c3002a 0x1d1a2f2c8530072) (w 0x234442a849f0b22 0x294e01c87c301e2 0x2ab604686611295 0x3c44688015041a)))) (q (q (q (w 0x294e52980390bca 0xcec50186df1745 0x1f5436f8cee8677 0xcee2c885b30676) (w 0x1ff400a80f111a2 0x294c27784ed101e 0x240a529c039041a 0x18d409f86790b7e)) (q (w 0x5cc440413f8cd2 0x23bc09f84ef1206 0x8342f2819714a6 0x23443e180150ffa) (w 0x1f0c5f3803901e2 0x5401c87fd041a 0xb2436b824081e3 0x192c36e830f0c52))) (q (q (w 0x13ec5d488ee827f 0x2154429844f09e6 0x3c400a820d0072 0x338c46245e596d2) (w 0x36401c85e501ee 0x1c822f2cb6901e2 0x294e18988818496 0x2e8e3fe819b15f9)) (q (w 0x5b657e866902d9 0x13cc27d8bb111dd 0x3dc47e8bb18ffa 0x21b44298ba310aa) (w 0xe400a80f10bca 0x1acc1064015841a 0x137c24b40f1802a 0x11c4201425f84be))))) (q (q (q (q (w 0x1a5e568869690a7 0x2eee6db8d431095 0x1dc3c887eb04bd 0x3340cb827d00fa) (w 0x11f45dd80ed1c4a 0x13ec10684f305a2 0x319a12fc01516d2 0x34c23e825f0fd2)) (q (w 0x212c27f8501000a 0x36427d820d1b6e 0x22fa12fc01516d2 0x23cc5ddc62f0862) (w 0x3c400a820d08fa 0x303c4274be784be 0x18bc2188cb50b2a 0x13bc1e6854298cf))) (q (q (w 0x1f642d98ddb0c36 0x32bc4658db31492 0x319c6b380ed041e 0x83400a862f0862) (w 0x2da406c800501e2 0x1ef2107cbe704be 0x165432a863d195e 0x18bc24f820f098e)) (q (w 0x364078820d002a 0x2ab2107cbe716d2 0x34ea12fc33b1bca 0x3ec07c8655800a) (w 0x11f428084ff1a86 0x36dc425820f16d2 0x212a27fc015041a 0x14063178595181e)))) (q (q (q (w 0x2ab6078820d002a 0x2ab25f3cdb70015 0x13fe5b484ff1a8a 0xf041df86cd0359) (w 0x2ab6331849b0c1a 0x2ab432a83d3125d 0x3e407d820f08fa 0x32d45b482b711fa)) (q (w 0x545f38db71096 0x140207cc4ff041a 0x83427f80f91842 0x319a07cc0f1002a) (w 0x83400a80f109f6 0x186c4ab43d381f2 0x10c431788cb1492 0x32bc4ad81bd0c5e))) (q (q (w 0x3c45b483d30416 0x3e41068015041e 0x34fc3308b8e81f3 0x11f4107c3bf0a56) (w 0x36dc218884e87a7 0x131c32c44ff8c5e 0x29241e9884c8a03 0x18bc6db88590c76)) (q (w 0x83400a8b6909fe 0xf4a27fc0f901e2 0x292445e46558c5e 0x2eec46486550c76) (w 0x2ab621888de8cb3 0x18bc556862f16d5 0x5407880f91bbe 0x36844794aad841a)))))) (q (q (q (q (q (w 0x196423e82ef0016 0x5407884ff155a 0x196607c8b69041a 0x164c24d8a7d05b5) (w 0x186c32c865511aa 0x3e415b862f1862 0x13fc106801501e2 0x3e6556847d16d2)) (q (w 0x12644bec97d05b1 0xadc317847d0cb2 0x545b480f109fe 0x3e610680f90cd2) (w 0x37942dd85151679 0x3124501867d0cf6 0x25c2106c7a70cd2 0x25ec43244ff898e))) (q (q (w 0x13bc38546598fde 0x29f60da89568e17 0x18ec438880512f5 0x195432c4aad9492) (w 0x2da40788caf155a 0x2dae3f9897a955b 0x3c42188aad10ce 0x2c843e34aad8c5e)) (q (w 0x1ebc3de84c7136e 0x10c423e849f155a 0x1ee44dbc62f01e2 0x218c3f5897a955b) (w 0x26de55680f1136e 0x66c5208b4f073d 0xd1c63b8805155b 0x146c4854b4f8c5e)))) (q (q (q (w 0x2e3e06c8c21122e 0x131c39e897110b1 0x18bc24f8b8f195e 0x13ec5a7473d8246) (w 0x219c091849f1842 0x1cf4427862f0862 0x18bc09184ff0862 0x3c4583473d893e)) (q (w 0x29224b8cb6901b2 0x219426f83291386 0x25c432a89171202 0x3c44db80d90c5e) (w 0x26dc39e88bf16d2 0x18bc078843116d2 0x25c427f884a92e3 0x26dc0918b690e7a))) (q (q (w 0x13fe24f862f01e2 0x20524b8ce4903dd 0x20624dbc4ff195e 0x26dc27f862f194e) (w 0x12462488368936f 0x271a4e1c4ff0f51 0x18bc32b89450be2 0x325427f8823068e)) (q (w 0x17c64db84ff1386 0x19a434e845f16c1 0x13fc2f8880a88bf 0x26de1df8ade8be3) (w 0x17c627f8a570be1 0x17c4091849f094d 0x270e060830a894f 0xe541d183350535))))) (w 0x202214dc36d0342 0x19042f884ff15d2 0xe5627f8815094e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,140204712960220),(5,1491011),(6,1805979735667294212),(9,119860593524869),(10,9150346227178059522133),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(25,32040223829836485148057604),(28,66527433515093),(45,126457663250575),(46,1148518522240155671),(70,1153060609606852828),(78,7305698876042572267655),(79,1031427680908943508),(84,824251651749404776),(92,118478567708927282362368006),(95,26297162090371741957390355),(97,8781695141208258961583),(100,8412201745202163761237),(120,9482387620504831451221),(124,6235476935654773530689),(126,1153027618821652633),(159,70126220757663846895992982),(161,544996034964373574),(177,6936754982421592703109),(182,633902378470036932749730062498),(184,1004423673317326988),(185,83019436843093),(187,436899747497435168),(202,6678482520200327110708),(213,1026908682682105910),(214,224307217989731),(215,16980222145),(216,1148557009912430780),(217,73751411787511295856885908),(223,3837377684775725842509),(226,1315079681447600132),(227,1315106069726666756),(238,887308094182588581),(239,1026918033095172228),(240,574473093641755076055350427813),(246,1324087980348203014),(247,1324114368627269638),(257,1108001519562055830),(258,1035923583082487942),(259,70126183859670450447646854),(260,454910297111961625),(261,55531176370196),(262,77380661434359821083279384),(263,5192923329943018414135599191179317),(264,1044931881915957285),(265,2109625644049131934423140899274756),(266,90713400713236),(277,441403896880578610),(278,1806001728584532012),(281,9003038032051945513128),(282,619044377583409274917980520580),(285,119989023840511190087385094),(287,468430991934283783),(288,102266259734690),(298,139104933036261),(303,348491185207497956487591243124971827290136),(311,30239925592079),(313,74357498236005668575559814),(318,84122706968597),(319,75264155684703894810968198),(320,1107986125795221654),(323,84023517582450822507331602),(331,837766848812695697),(333,9445872482560169492625),(352,609136625549358419929361334407),(355,73753035317191153592598660),(359,77380587539282838314983444),(367,48362678163893037057048644),(368,626473226745202394264494555204),(369,103366241058964),(374,77380587377131808972079252),(376,1153061709118496990),(384,140204713124072),(385,572017632124526614),(386,104465886920854),(390,382835107532316694),(396,1121492525825441925),(397,441397847687389234),(401,8560081976655523029127),(403,1040457421158785193),(408,3910984495093021786156),(409,106115557081250),(413,9445872502352989462690),(414,626471413061253009550160543838),(426,14905541226988472623148),(432,139100503318681),(433,20937491084457670946053846865203634198),(434,869299743725289634),(435,77378373290408619584954393),(436,1148524020670759074),(437,1117010367480012823),(441,1324114369768120326),(458,5132066182198793483474875189993536),(460,54429382639636),(467,80273342496835),(468,1315106070867517444),(471,5704802357),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(478,3837377684776531107872),(481,191321466445903),(484,11953940565911115702276),(486,13691822212),(487,15302434948),(489,5192923329943018414135599325421621),(493,67102135280663800927486102),(495,1116962534630088791),(497,12027736550504854511622),(501,81919790981202),(502,126457663250566),(503,77078356160925530878091426),(507,69826370871355),(515,1837537925454864445),(517,7121289985950399873177),(518,140204712976567),(519,1108005919353659542),(520,15053020595190753755202),(522,923326993851793540),(523,1134986277444894785),(524,932334193106534532),(526,31435797989182994966487072),(527,986377388634980484),(528,1744450652739608897723787269685252),(529,119860593524899),(532,314468810091798113996593373205),(533,468429892288651341),(536,1153058410180960425),(544,7121258456904046477460),(549,57180980633668),(551,29319919505400516070252569),(559,9445881522749001294014),(579,14351972260597132320786),(582,9003056068993060470933),(584,9408979014204631015586),(592,9113790578280315134116),(595,5132066198219495563586441415663680),(598,855784545856987271),(599,468429892288667684),(601,69521167678161807717236870),(602,14966907031),(604,999917878962077846),(607,130304208306228),(617,14757823148216879308818),(618,52896740328292604724740232),(621,125907236102307),(627,10773348928149528936452),(639,626472921746150365419855847488),(640,9445854497302812213400),(642,1031427681043259561),(643,311992929939422362203222278210),(651,9002826355171669590164),(662,140204712976574),(666,3726688205987186515988),(669,2576121063724932449364843182899244),(671,9076798003793396162710),(675,1062977070777794724),(678,30225580658762184805892100),(681,1148518522441482390),(687,70126220897281482859757718),(690,1099004218327802025),(691,7674638252319962136712),(692,936832844864536709),(696,1071984270166769830),(698,17114800357),(715,8191165085936045785140),(720,4501505510174120886311),(721,572024230267854903),(722,134152566628500),(723,8275485590897981956027835883208736),(725,200118431940684),(726,200118431940652),(727,200118431744044),(728,32946918338680239438708780),(738,75264155630643656852258966),(739,9445872502353862099113),(744,1648378493358686254),(745,1648386740299874350),(754,74959636293042663605313601),(755,1144045712428351662),(756,1040432131183288470),(758,6715425574331791884309),(761,1153027619761234073),(765,77380661434337276867190946),(808,495453140528382039),(809,382843355748802585),(810,5192923331454175688653885793804341),(812,77380587534751198255808576),(814,140754200363224),(815,84122639843424),(819,8191345248616261517459),(824,1148555905367113890),(825,8412526029114077519893),(831,1153060608667254972),(833,382838957232504857),(836,4685972948162437439538),(837,9335097462319832473769),(843,172880724449102892452884916941992057323564),(844,1153058409375522969),(848,77380661434358720565313709),(849,138553766617157),(862,1751936540138848260),(863,126457663250599),(864,1769950938648330244),(865,1787965337157812228),(866,9187541525778134745284),(867,1751958533056086060),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,81919790981188),(872,1116976830361927800),(874,1648386740299874343),(875,9076843046387410395302),(876,3350799),(878,105015642783906),(879,102266461036706),(880,3186967),(882,3252503),(884,1153060608666992819),(885,3350807),(886,3219739),(888,88859885128368867582066694),(889,1139547609285075096),(891,3219749),(892,3252517),(894,3350821),(895,3186983),(897,3252519),(899,3350823),(900,1769972931565568044),(901,1139532215585603648),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(905,1842030525603495980),(909,14499618272979467206722),(910,14794766178158820032578),(912,3910998007541573992492),(914,3350845),(915,441397847553171511),(916,70126220825214540153864254),(917,1148517422460141730),(920,3252551),(922,14942340130748496445506),(923,391859900516605972),(924,14610298737421724516418),(925,15052948535398095282194),(926,42540427931292252064597389766715416601),(927,468430992672546863),(928,3318097),(929,9445872482560639369376),(930,3219805),(931,74961961069228146977611896),(932,53332488495121),(933,3318109),(934,15089819494548301324294),(935,262472305868968153700064837652),(936,3318111),(937,1134991228737208452),(939,17114800359),(940,80273342496875),(942,92368775725188),(943,1026900988382969956),(950,80273342496852),(951,864771401797632064),(954,138548264091780),(955,1143994578694602878),(956,963850593599782998),(957,819735405523927094),(958,1035908187637710950),(959,684627416702812184),(961,544992186539229222),(962,1040435979809554582),(967,1031424932129874068),(968,80273342496864),(974,77380661402821426129911970),(978,544996034964398118),(984,544992186538844167),(985,810728206269186100),(992,15089828501747556081668),(996,9187550532977523703905),(998,1148555359436914863),(1000,125906363785389),(1002,1153060608197230779),(1004,139104932896988),(1005,3837377668281373466660),(1007,2150098844208105591415719610859524),(1008,968374537145360519),(1010,1148557009912258735),(1012,47834259185671),(1014,1040449722765156487),(1016,127005338443912),(1018,1121492525825425544),(1020,436899746759057433),(1021,1121530463137759401),(1023,135802303979668),(1025,1108012515215138985),(1031,1117012568181407864),(1038,454899300049461268),(1045,103366240944275),(1052,1044931332159897735),(1057,7969961814377993674887),(1058,8560329705973257527462),(1065,468427692258238472),(1070,8560329705973257527465),(1077,3136189716049103593478),(1082,70126110063686956488917124),(1084,32989040254996),(1086,9408663734191759048854),(1087,9335151479123860553876),(1088,3910998007541573992485),(1089,1031423831812808851),(1090,9445881513402213130416),(1091,9408979010357816631458),(1092,74357498236005667501957255),(1093,9445881513402145570985),(1094,14647138180723541983236),(1096,1116972980930379896),(1098,1144039658134085701),(1100,9002835366219214913669),(1106,9261089781600605954142),(1114,9076667379610442629270),(1121,1040435979809603753),(1127,815235105438089240),(1132,9408979019702054871136),(1137,1010197459362776192571587182654),(1139,74959636504734939191738488),(1141,761196308224721029),(1145,56631157776466),(1146,463924093772251215),(1147,12148121733),(1148,1107989974220185750),(1149,103366241099909),(1150,51682885672982),(1151,69825297276990),(1152,382838957366747161),(1153,1148554259388268664),(1154,1117010365600940180),(1155,779215655006249095),(1156,1071984270166614182),(1157,391843406298685460),(1158,17593863946257),(1159,572017629976780822),(1160,423386197889835033),(1161,34088551882774),(1162,9371810785588281720979),(1163,50583374045204),(1164,9408839395470833500310),(1165,81920394960978),(1166,1121531562515169449),(1167,84122774044758),(1168,15905620052),(1169,9187514495383337353363),(1170,106115691282594),(1171,495453140528439366),(1172,7305658333200229924999),(1173,314473646127153998484904353836),(1174,1148557009576755388),(1175,51682885673030),(1176,1040457422433755271),(1177,77078356174465470442569944),(1178,141295700869184),(1179,106115690905654),(1180,140200014823574),(1181,31435797966661147397955637),(1182,140200014921878),(1183,1139538264443338948),(1184,1148557006153883817),(1185,47834460618772),(1186,9445881522748867313852),(1187,105015239254048),(1188,103908211408944),(1189,572024229194113079),(1190,9408979010355669147810),(1191,1026887242541228128),(1192,19949268380100378662846468),(1193,855768601864618126),(1194,77380587534779238151790760),(1195,9335151505515360886948),(1196,869296994543542434),(1197,30240126828564),(1198,1153027620096778400),(1199,999883789940473998),(1200,1648378493358686271),(1201,136905774579798),(1202,16712114228),(1203,1153060608197492924),(1204,139104663568468),(1205,139104663273524),(1206,262470492037476332793191841836),(1207,119860593524904),(1208,262474118187664802384907116550),(1209,134153036538003),(1210,1153027620231151785),(1211,139100368961689),(1212,9445872513898734166197),(1213,9445872482559229968537),(1214,633901773896676292338353848340),(1215,1148522370866495638),(1216,140203236565190),(1217,95669055668379),(1218,106115154387079),(1219,468430992873914404),(1220,8191151602079091572878),(1221,819739254955474998),(1222,869299194304995488),(1223,1098981675453816980),(1224,815247201072857236),(1225,105015844151461),(1226,140754468577468),(1227,945853788350218387),(1228,945856537129287827),(1229,8781695141206178586793),(1230,139100503318676),(1231,855784546259771542),(1232,1148522920622260386),(1233,436884902143983641),(1234,1107991623487602838),(1235,127554691555464),(1236,571992890495336480),(1237,69825498669118),(1238,116010759012502),(1239,123615875171906914477318165),(1240,1148518522240155798),(1241,30240126844950),(1242,46733808001044),(1243,633901771608996330661837840469),(1244,8560329678483520290951),(1245,1144045712428294318),(1246,1153060608667254963),(1247,76472675441733133845823633),(1248,1153027620230996128),(1249,9076622340864584360083),(1250,118208439959606),(1251,1153060605781213337),(1252,9445881522749001547966),(1253,571992890495352870),(1254,9297848146915528572982),(1255,972865490711019653),(1256,141303955308628),(1257,45633759518740),(1258,274854729019115366590001463342),(1259,21103746043025664075431042373938323519),(1260,572008834085085206),(1261,127555161366691),(1262,140204444647593),(1263,9445881522749001547998),(1264,262468981064678267941168398340),(1265,1135000025098764425),(1266,1139514621721690274),(1267,1121531562716496053),(1268,761196308224704647),(1269,91812912316438),(1270,32989040255012),(1271,1121496924677243028),(1272,572010484829143110),(1273,55531511914578),(1274,141304157642816),(1275,8560081976655388745861),(1276,16980336855),(1277,140202498285778),(1278,9335097462319832735908),(1279,3837386668333064380454),(1280,34088551882790),(1281,139100905914530),(1282,90719708946482),(1283,628940642424331266672850813070),(1284,486445941139333188),(1285,3984965149814021595204),(1286,468429892288643142),(1287,74357940741665912989597844),(1288,604186074354943536038968729682),(1289,9445881521099734106327),(1290,141304223498304),(1291,1040432130579153043),(1292,454899300049502253),(1293,139100503318661),(1294,571992890495377446),(1295,76473634987712128990462130),(1296,1153058410315186357),(1297,1153058410180968679),(1298,98417364082708),(1299,1153060609539883240),(1300,1026926273861558336),(1301,4685909894469454929945),(1302,117661570228358),(1303,77380587633839737786450082),(1304,77380034150470326601253037),(1305,75318694191124),(1306,936845489248256136),(1307,815247201072857241),(1308,1153058409375514776),(1309,16712114344),(1310,4685909891719534927897),(1311,999883239983308942),(1312,140750441808034),(1313,55531511914516),(1314,572013783833829438),(1315,114905475416096),(1316,1153058410315161769),(1317,684599925623136277),(1318,247715573369307155),(1319,999905232900243598),(1320,414377898519330836),(1321,3910998008641286946853),(1322,1026919676791791668),(1324,1071984268623085677),(1325,135252682399907),(1326,73753035317191154129739940),(1327,1026920776303419446),(1328,391858252256043033),(1329,454910295635566617),(1330,9003056068993060806820),(1331,1144039658134380649),(1332,15302434981),(1333,1098981675453816996),(1334,88255422209552704338296836),(1335,1040433780048076967),(1336,105011884277870),(1337,382836208453320729),(1338,572024229798355023),(1339,572024229395554366),(1340,62871226962398830050476096),(1341,32946807658217446583058469),(1342,9335151505515360886947),(1343,67623992074260),(1344,436900845532217353),(1345,554002134774620228),(1346,103915996954786),(1347,17249017982),(1348,9076770979996205498463),(1349,1098977826827509908),(1350,382835108740366361),(1351,139104933036264),(1352,29319661241965289094422553),(1353,47834460635158),(1354,1126004373065261234),(1355,92368640614409),(1356,8412534999478484516884),(1357,69825297104947),(1358,238708374114467845),(1359,436895898602676292),(1360,572010484829167686),(1361,609126650398519927660924878935),(1362,77078356160953568625934498),(1363,9187586568371679445144),(1364,391858252256043027),(1365,869299194305052817),(1366,1153027620096778402),(1367,106115624304816),(1368,117661570228391),(1369,7674638263316085088398),(1370,7674624745369370738828),(1371,1144031964371361887),(1372,1121500773102272665),(1373,1153052362061488304),(1374,1040450824827363480),(1375,4058752127208035762198),(1376,8412287309745652121670),(1377,7674638264415596716168),(1378,631419243840446821342454792354),(1379,972895730301067411),(1380,468429892288282644),(1381,8412580035474758303764),(1382,69825901322327),(1383,1107994922022486151),(1384,314470321470415540720478142508),(1385,468430992404308006),(1386,1139547607808778304),(1387,981897982156128310),(1388,1643872141999194156),(1389,73752444805181622010978437),(1390,414377900465856583),(1392,1153027620096721056),(1393,1040440377856041110),(1394,118209782243481),(1395,9076870067985174544455),(1396,4685909891720541560857),(1397,136904701681880),(1398,140754200355032),(1399,139104798285972),(1400,1153027620096721041),(1401,8412287309745652146246),(1402,1139516820879065248),(1403,13691822217),(1404,56631157776406),(1405,76473118411324069235687556),(1406,77380587377132908953485472),(1407,15089914069593136472110),(1408,1153060609606852796),(1409,90713736257586),(1410,56630687973398),(1412,9445881518900173889726),(1413,124807187701924),(1414,124806717800596),(1415,9408911461862038323366),(1416,1040457422433992870),(1417,73752924623199418436657316),(1418,1040432131183132807),(1419,8191210148874247389329),(1420,1031423832416747653),(1421,77380661434328480908484770),(1422,1040435979809628310),(1423,999899734335553686),(1424,572013784035156050),(1425,56631627538470),(1426,9335151509363249086587),(1427,1148544911525945506),(1428,6494006103054195196039),(1429,138550613024902),(1430,1139516821281816738),(1431,1026920778719633462),(1432,9076870068535266418886),(1433,106115154362518),(1434,77380661402821425928437922),(1435,17614096554156082120668584884350394414),(1436,9261364533069014925476),(1437,140203236565158),(1438,77380661402821424854696098),(1439,1121499673590669476),(1440,1121500773102297238),(1441,17614319707706164455336192668613386246),(1442,125352446599252),(1443,63777589254200074196631684),(1444,1026919679208005684),(1445,138553766912105),(1446,1148544910854791304),(1448,9334921796642577686697),(1449,1135033556243505234),(1450,532369531816794499237045960839),(1451,7047444454062500708488),(1452,69823657410009289765077124),(1453,56826191711672146827321412),(1454,9076766473646993752159),(1455,382843355748802580),(1456,9445881522749001416894),(1457,123314344747336099095494722),(1458,14647012062339038109700),(1459,815233455163998292),(1460,761165517469425716),(1461,77380587543771592724258918),(1462,9445881521099733065823),(1463,14429888659),(1464,25994340335139282386731012),(1465,2287643990609495269397),(1466,9482743412571371135040),(1467,34088551653395),(1468,53332421550148),(1469,572010485097603104),(1470,1153061709319692478),(1471,9445881522747390746814),(1472,1315079681447600149),(1473,140204712845505),(1474,609131789255712075314554159166),(1475,77380587633871627382005948),(1476,981897982156210240),(1477,69822679752751),(1478,121501739794452),(1480,1139514621653680180),(1481,972895730905170070),(1482,69827176046639),(1483,1135032456127856660),(1484,69825296998447),(1485,968379483134885942),(1486,4021795574921199894572),(1487,450664580647670970096684531737),(1488,4021809092317285990449),(1489,77380587624836386956583032),(1490,4021732513529488326700),(1491,1148557009711120606),(1492,1153061709319749815),(1493,1148557008100319422),(1494,1135025315879510148),(1495,30239858483222),(1496,74960522020493774952325207),(1497,468430992672219143),(1498,31435871794158843363450912),(1499,262473817100029646078455365636),(1500,468430992672809039),(1502,1153061709319692471),(1503,138553432137854),(1504,486445941273698372),(1505,1067410293070004260),(1506,141299458506806),(1507,468429892825489444),(1508,17614157431096058850378155918396276740),(1509,423386197419933718),(1510,140204712902839),(1511,8523702366),(1512,69825297129531),(1513,141304223744064),(1514,17248010304),(1515,3837377684776262672452),(1516,454892702778163205),(1517,103908211408928),(1518,1031436478075707557),(1519,572024229395554336),(1520,1004420926618452022),(1521,108312969494662),(1522,468427692124020744),(1524,1148555359436914878),(1525,16443154516),(1526,7932955736241568268438),(1527,9261364533069216522436),(1528,9076766462650871070886),(1529,1783486482179801134),(1530,1148555359906676919),(1531,58830852235332),(1532,69826370846779),(1533,35735805804561),(1534,932341890627543180),(1535,127008023109777),(1536,139104933036263),(1537,614082942920545234711025999957),(1538,9445881518899099697314),(1539,9334899274795613192337),(1540,9076843046387410460847),(1541,140204712566957),(1542,981902380337037398),(1543,1153058410180968631),(1544,21103644601263457654040081686669410348),(1545,1139547059999326328),(1546,76473561164703735578198178),(1547,468429891281420293),(1548,1153027620231151761),(1549,633901773896676370955582980116),(1550,53332488609824),(1551,1031424932129833108),(1552,423386199433338905),(1553,140754468692149),(1554,1153058409173917865),(1555,122408425186410819356295234),(1556,119688342092277903713206338),(1557,121506840191070),(1558,139104932700341),(1559,140202162446514),(1560,139104933036201),(1561,121502545199136),(1562,106115355779234),(1563,53332622442513),(1564,134153036538019),(1565,5030641765662024441819763730735175),(1566,1153027620096835729),(1567,609136625549340423124380074134),(1568,77380661420849020724936866),(1569,140202162446517),(1570,8117490733720645304465),(1571,936844940499099788),(1572,1153061709118619823),(1573,15053002578593220976646),(1574,468427692124086289),(1575,468427692862636064),(1576,1842000837849948164),(1577,119860593524820),(1578,968361891083747464),(1579,1148517422661386385),(1580,3837386691975785865248),(1581,468430991464718404),(1582,463906499438460975),(1583,463901001544548359),(1584,144296838723706290810476723457673614475268),(1585,468430992672694351),(1586,56630687506451),(1588,1765480330611507246),(1589,7674638256168252850309),(1590,73753035317170261797970084),(1591,1148538315999994054),(1592,212945636025596127444004290564),(1593,454914145603756037),(1594,1153058410180829337),(1596,53332622385169),(1597,1099008066954502340),(1598,67102983767830900373586054),(1599,77380661434355418943291554),(1600,9445795942808658911401),(1601,100615448461408),(1602,468429892288561160),(1603,1067410293070250052),(1604,9408979019154983493822),(1605,7969808679346279424133),(1606,1139547611432943809),(1607,6198795139783477764228),(1608,139104932790487),(1609,9335178535360133562461),(1610,136905774923902),(1611,74357424381469331744276614),(1612,1153060606586691772),(1613,118757524643975),(1614,126455112474729),(1615,6752296555481828442265),(1616,7674638263316085088392),(1617,55312193634059060834254911),(1618,9003056068993060610221),(1619,140754200461543),(1620,92369245610118),(1621,14832672933),(1622,9003074085041173471396),(1623,572013784035156053),(1624,1153058410315284709),(1625,9335174031760238092514),(1626,56631157776469),(1627,720660063086321797),(1628,6457112614906776092808),(1629,99517077823622),(1630,91816133959767),(1631,84122639843412),(1632,1153052358302605393),(1633,1121527164602982497),(1634,1153058410180960485),(1635,4021795574921199894565),(1636,1139541010806202530),(1637,10810269458237556883522),(1638,468429893161099300),(1639,1035925232349929606),(1640,55531042127892),(1641,125906229543045),(1642,3984965149813551693844),(1643,52232909922324),(1644,17614360195764928077432756408097587204),(1645,9187509969790390550692),(1646,33539064520742),(1647,14905446628856175190060),(1648,9445872513346360909888),(1649,436884899660742676),(1650,140754602811582),(1651,609136625549358421578226147490),(1652,495453140528439383),(1653,549493036112338997),(1654,391843405828882440),(1656,140754602934447),(1658,1040435979809603750),(1659,9408911461862038323398),(1660,968373436022988947),(1661,631423777755100336306609701014),(1662,9076870068535266394247),(1663,9334935305786890158132),(1664,75323526398020),(1665,1153060608667254977),(1666,633901773896676362166604251298),(1667,1153061705292783769),(1668,140200685936793),(1669,972883632652992660),(1670,54408155911284314405404804),(1671,77078356151936474907336882),(1672,1153060607593193645),(1673,614082944138102403922431885432),(1674,9445872513900344877149),(1675,140204713099439),(1676,9445804952206936891567),(1677,571992890830938160),(1678,17593863929873),(1679,77380033916260054219915316),(1680,9076770979996205965462),(1681,75262642858011976906588310),(1682,292766964148117536),(1683,571992890830938144),(1684,1148545463832068262),(1685,2576128490155799620174094440783916),(1686,1153058410180960472),(1687,9076798003793396162695),(1688,999917878962151559),(1689,35737148104736),(1690,9335151507164830122148),(1691,73753035317191154062360708),(1692,633902378470018913952233979956),(1694,923334691372802184),(1696,571992890495352854),(1697,571992890495377430),(1698,4685864843627626668057),(1699,13745371906055),(1700,140754200232105),(1701,139104060408001),(1702,1148557009039884481),(1703,15089819494550180372486),(1704,981897982155882520),(1705,544991085618315332),(1706,32039855016569794759639046),(1707,104465886920857),(1708,71939646596761015184359593),(1709,9150548918851393994900),(1710,468425493705179204),(1711,138548733993092),(1712,1148522920823586978),(1713,7674633757517434462344),(1714,1044962118283944007),(1715,572010484829167638),(1716,1324087980348203017),(1717,1153060609539629209),(1718,9150611947251380666388),(1719,680113367083835445),(1720,9261373532570816012438),(1721,9335097462319832539309),(1722,8560113501852780404871),(1723,1153061709319692351),(1724,8560081978854747611269),(1725,100617059377302),(1726,3136216737647807332357),(1727,1126004373065261239),(1728,468427692728123400),(1729,436884902009765913),(1730,9187302802008508219542),(1731,140204444541154),(1732,4706086062922787807425692590874760),(1733,9076798001593970114583),(1734,1116976830294949975),(1735,53332622712849),(1736,9408839397120100843670),(1737,1121530463204868279),(1738,13691822245),(1739,74356280534697629862477956),(1740,999903581149773966),(1741,138553096519884),(1742,887255859863134233),(1743,1153060607593250989),(1745,1157564209099112512),(1746,1103508914581086358),(1747,13429698115552707969092),(1748,1148557009912447198),(1749,1153061709319823535),(1750,382838957635182617),(1751,53332622811168),(1752,8560113505701406646407),(1754,1121515609998917656),(1755,139104932520105),(1756,30830043577577798159613956),(1757,12876304794493026664514),(1758,262463237744553761983627837444),(1759,1747451633954234372),(1760,554003234286264358),(1761,9187518998980817395862),(1762,74357719601440899416244374),(1763,1071983720276615337),(1764,6494015113553259995281),(1765,138548129570897),(1766,628944875140655635248625090734),(1767,3837386691973973835783),(1768,89618654216292),(1769,1319590975911280644),(1770,972870438513459345),(1771,32038674285319895036256262),(1772,572017632325853246),(1773,92919001432197),(1774,138550747259012),(1775,136905774579814),(1776,119860593524832),(1777,9335183032362221281449),(1778,1139532215585275928),(1779,1153058409308422313),(1780,2028404388097684947838993942331398),(1781,999917878961954963),(1782,1044931881915957381),(1783,119687567144360528807575596),(1784,981897982156111924),(1785,968389931113570457),(1786,77380661434360919185916024),(1787,88255274473445787856699396),(1788,3579051192005664382998),(1791,8560329705974398263431),(1794,1648378493358686257),(1797,391847256133115929),(1799,163422896224259102404061036553),(1802,1153060608667254845),(1806,14905446628856040955950),(1807,391858251249393671),(1809,9076766458802244731033),(1810,810731502253547541),(1811,972865490711109768),(1813,125907236135081),(1814,382835107062530056),(1815,436895898468458528),(1816,13691822229),(1818,549712177088217122676359151752),(1819,604186074354943536044875022504),(1820,720660063086248069),(1821,7896134314484615553175),(1823,1139536612960837796),(1824,9408663730893022838934),(1827,7969961814378463568008),(1829,4685909891719199383577),(1830,32040297616812779986280454),(1831,1153061707239055513),(1832,70125224696536460587991193),(1835,572008833883758630),(1837,454910295165779973),(1838,92919001407633),(1841,1319612968828518444),(1842,32038674276312695781498884),(1844,135802303979684),(1845,752161617890566214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5427f8c95094d 0x27943508b3c872b 0x202a1c1cb610706 0xda21cac4ff072a) (w 0x271c4a2839f04ae 0x23a412bc347034a 0x1ad43fb862f1ace 0x206a253c39510d2)) (q (w 0x140227fc7bf0e7a 0x1ad4317849f094e 0x206a253c39510d2 0x6944e3813d042e) (w 0x2c8446b4217819a 0x334446645018b0a 0x11f432b82170a02 0x1ad427f86b50c5e))) (q (q (w 0x129c076839510d2 0x233448d89b6842f 0xd04510847d0a02 0x21a435a8217106e) (w 0x18bc12b4217872a 0xe5443486b50fee 0x3dc49b8aa484af 0x13fe47487f70c5e)) (q (w 0x23a427f82570f7d 0xe5443484a7042e 0x1ffa10bc3951182 0xd044bc84df07d6) (w 0x167c23e8ceb106e 0x214430c86b50b3a 0xe5443482170c82 0x95e2dd8368842f)))) (q (q (q (w 0x1acc10b8579144d 0xfae54a8240872b 0x2062253c5790cad 0x18f43de87f312f6) (w 0x33241ce44ff8d6a 0x15f427f45018cf6 0x32ca27fc395042e 0x15e440b85f18c5e)) (q (w 0x197424f84c68d43 0x29f44bd473d8d6a 0x18bc350873d0cb2 0xe5430d82170af2) (w 0x377a27fc4ff0d6a 0x190431e884f15d2 0x13fc1ca863d117e 0x1a8635a8ce08cb3))) (q (q (w 0x196610b857d0cb1 0x186c1b385f11099 0x19642bc86b50c82 0xd9e10b839509fe) (w 0x205c40383411601 0x20ca27fc6b50c32 0x15e427f85f10d42 0x19641b3861b042e)) (q (w 0x15e42f84367872a 0x219c2be821689ff 0x19661ca83670c7a 0xd9c32c84ff10c9) (w 0x85e10b83950c36 0x32621b3c4d9101d 0x1040ee83cd068a 0x16cc2c185430a8a))))) (q (q (q (q (w 0x207a0eec52f0c6a 0xe5610b8039002a 0x1ff43e1897b103d 0x95c2fb44ff842e) (w 0x95e59385d50a5a 0x5cc0a280771a25 0x2dd4262819f103e 0x85c3e1849f09fe)) (q (w 0x13fe64c83cc82e7 0xd14492465983b6 0x1cf631a8d348d43 0x15ba48dc5e31911) (w 0xd0432c49798bc6 0x16cc0ee85450a86 0x327440b86350a5e 0x13fc2a141dd8af2))) (q (q (w 0x14bc4ab85b303a6 0x25ec3dd44ff8c6a 0x15e415789db09fe 0x95c27f8a668cb3) (w 0x115c23c49b78af2 0x17fc2fb81a9086a 0xabc2d98967074a 0x15e432c87bd1196)) (q (w 0x28b222bc58103ba 0x16cc22a87bb0646 0x17642fe85f71ab2 0x29bc15789db165a) (w 0xc8e24f8335068a 0x115c1918b6b0f79 0xe542bc858103ba 0x13fa1cac6b702e6)))) (q (q (q (w 0x206c46686b70646 0x235c01c85790b02 0xc8e10b839511c2 0x2c0426f86211421) (w 0xe5631a85b312ce 0x5cc22bc57f0071 0xf7c47e41738646 0x2ec4462432381ee)) (q (w 0x2d441b28cf487bf 0x246a23cc2c303f2 0x1966596834506d2 0xd9248dcba310a9) (w 0xf7c6104a1196a2 0x190c2488b6087bf 0x137c68889248923 0xe744ae818b0a46))) (q (q (w 0xea44804a27855e 0x27c45e4a5794e6 0xdb452d4a95819a 0x1cde06c873694b7) (w 0xd8e15b80f706c5 0x235c466849111d1 0x12441b185968923 0x171a1b1c17309e6)) (q (w 0x11f44a183b9171a 0x5cc10b83228923 0x85c40f891b0647 0x17dc2ec8b2c8b2f) (w 0xabc27fc4ff1237 0x1f3c5a48835097e 0x16cc27f4aa58af2 0x13fe157884d109e)))))) (q (q (q (q (q (w 0x3b42af84911195 0x13fc57e818b025a 0x124601c8579093e 0x6ec3f78afb09b5) (w 0x124226dc011036a 0x15e40ee84db0afe 0x36439b80390b02 0x16042bf81dd154a)) (q (w 0x1adc0b985970072 0x157e3ea8c348923 0x21522cbc1d118d9 0x15f446d832308f2) (w 0x542bc859711a2 0x12441a08637103e 0xc8e10b87fd11c2 0x1cde1a084fb144d))) (q (q (w 0x213439b8a951215 0x232c4ae84790316 0x18dc0ee84db0b2e 0x15fc2bc85810682) (w 0x124419186b70072 0xf7c42a432382e6 0xdbc32383ee87bf 0x1ff440f83df02da)) (q (w 0x5cc10b893511de 0xd8c610436f8646 0x2f542c0857f1ba2 0x5cc191836f0072) (w 0x13fc0b688de86c7 0x37441b18579136e 0x2f542c081dd0afe 0xd8e1b780390646)))) (q (q (q (w 0x13fc16e81f10421 0xcd459689591202 0x2a9406c83630652 0x15fc6e8857902e6) (w 0xc8c5ea858103ba 0x23520b9c36f0072 0x18dc1a085971282 0x15e45ea81dd02e6)) (q (w 0xc8c1b780390b02 0x904537897882e7 0x16e42ff41dd8c86 0xc8e2c080388423) (w 0xcd610b817310da 0x17e21b1c57f10cd 0x10cc60a85d90532 0x150c0e983cd0872))) (q (q (w 0x219c297868b12ae 0x1f5c2d9880b0afe 0x85c43680390af2 0x5cc19a88650c6a) (w 0x85e2dd824082e7 0x36ac2dd837b0481 0x2b0a0d8c1b10a5a 0x192c6e24335853e)) (q (w 0x18440aa84dc86df 0x9e42fb41558c2a 0x11e66bf824087bf 0x306c06c820d0f8d) (w 0x31fa106c47d0cee 0x83433c44918bba 0x280c1a78490841b 0xa1614283de8923))))) (q (q (q (q (w 0x26842ed83670d3d 0x19f42dd85b918fe 0x1aa433487fd128a 0x9642a243678c8e) (w 0x186430d8b011c6e 0x163c35985b30c6a 0x25146248a0287bf 0x136e2d986350cd2)) (q (w 0x137671b82510a89 0x358227fc1e31ac9 0x3024120467786f6 0x365239bc6210cda) (w 0x188436285451932 0x16cc359862f1602 0x136c42c47d58b1e 0x18bc65849358fa6))) (q (q (w 0x61a1efc6b307be 0x83c40c49418dba 0x11f460785790b12 0xf4a107c6b30c5e) (w 0x19ac4b743d38afa 0x2d0c26f84470cfa 0x208c6b380fb13e6 0x1acc31789950362)) (q (w 0xefc40687cb1036 0x6c6107880908fa 0x359c07d8db91395 0x345c06d80d31046) (w 0x6c4501849b04ca 0x20343e5854f0c7a 0x5cc23e82b7077e 0xf4a07dc20f1012)))) (q (q (q (w 0x3ec40c41b18c5e 0x201c40a86b30362 0x3ec1ef881681f7 0x6c62c18cac81f7) (w 0x51207dc0fb103d 0x1b2470e420f8216 0x170436e847887bf 0x13bc33c44798d02)) (q (w 0x25b24aec5bf12b3 0xc40b849798572 0x5040a386750da2 0x13140cb8dab0f9a) (w 0x1ff45018669093e 0x5c62848d908063 0x255a33ac10b1315 0x6ec53e46d18c6a))) (q (q (w 0x262e3258c0892af 0x27824aec63512b9 0x144c44349b7875a 0x27861248ba4910f) (w 0x2542513c649187d 0xafc05f4951800a 0x17ee35485fa817f 0x95a28bc5a50a2d)) (q (w 0x30e40d942578d62 0x124635484908367 0x1282507c5a5141d 0x163c2f844a18c1e) (w 0x165e31c85968be3 0x27fa26dc6a909b5 0x189445249ff83ce 0x1e761ba879c914b))))))) (q (q (q (q (q (q (w 0x5b2537c35d17f1 0x1aa469c416d8d56 0x238e1d588e28d57 0x24aa23cc63508f1) (w 0xd344b9492b979e 0x18d44ab4a7d8c6e 0x2a562be8ce892af 0x241a05fc485017d)) (q (w 0x37c33349078332 0x11060cd84408ccf 0x1aaa3cec6b10f39 0x2f3c47146ab869a) (w 0x11e6501847891c7 0x1ffa552c63d1801 0x17c23ffc34d01ce 0x28ba12ac2550c36))) (q (q (w 0x11b45ce45f186f6 0x2a946578818945f 0x2b7e6e981c49587 0x2bee1058255102d) (w 0x19f433f866d042d 0x902583ca030cfb 0x11e4310866d0d16 0x1e9c359825e9643)) (q (w 0x744368425f8f76 0x2cf646680f8964f 0x82c180825511a9 0x15e42c98b3c9687) (w 0x2bec0b9820b1686 0x2cf60c68d1c95f7 0x2a825a1c3fd0935 0x2a9441a4b4f87e6)))) (q (q (q (w 0x2a9412a88ca96a3 0xf6412a8af296d7 0x2bce57d820b16d6 0x3e42be8ddf1861) (w 0x2bee46a817311d2 0x2dae30c8625061d 0x16cc354820d06cd 0x103446d857d11a2)) (q (w 0x20ec47786690c8e 0x83647081730bca 0x231410684fb089d 0x1f0c0b980fb1076) (w 0x2a44462420d95e6 0x21521b3c17315e6 0x20ec3e18367041a 0x18d46b6420d95e6))) (q (q (w 0x836579847d041a 0x17942bc849f0e8d 0x3ec57988e102e6 0x1884340420d841a) (w 0x16cc36884df06cf 0xb6c19481bd122e 0x234431a82b705b2 0xcec609444f95e6)) (q (w 0x1d1e3fe80090d52 0x3ec41d820b089d 0x836579820d10aa 0x137c1dc8bef0d01) (w 0x1e3c61d89f0889f 0x11f410588d103a2 0x83457988ef0c6e 0x2bcc42a88c5103e))))) (q (q (q (q (w 0x1b7458b83da8417 0x82c61087c2922f 0xdac6b3420b95e6 0x22421b5c49f118a) (w 0x23ec4b981b31072 0xdac10641b3869a 0x231447784fb0416 0x17c4296420b95e6)) (q (w 0xdae35486691b56 0x186c2be8b2711a1 0xdac4818c4111b6 0x17ec60586a90cd2) (w 0x23840b985e50ffa 0x834105881f0bcb 0x2e1c4a2420b95e6 0x17c60a88182841b))) (q (q (w 0x208a2fdc2391829 0x20e640f88151586 0x8ce31b83390465 0x9044a2825d05c5) (w 0x240e31b85a513ca 0x1a9c31d86370705 0x8cc68b89028707 0xe0c2798cb48467)) (q (w 0x195c11985851032 0x33431d86a70f96 0x20e407d86370416 0x262450340fb903e) (w 0xe0e06c8b9e8467 0x20d441cc6b31a59 0x18bc07d8b690afa 0x15f441c87bc9207)))) (q (q (q (w 0x240c06c87bf01f2 0x82c24f8673098e 0x19ce0b9862f01f6 0x240e317863b1265) (w 0xe0e06c8383107d 0xe0c3e384fb04bd 0x131c6c985ed1206 0x127c33985310b26)) (q (w 0x38940b9862f01f6 0x95457d425f8416 0x235c32a88cc8707 0xc04524857901f2) (w 0x18bc21883830c76 0xe0e07d86b302e6 0x23ac4f489970ef9 0x22fc6b3819701da))) (q (q (w 0x187630f861d019a 0xf641e982551581 0x3e21e9c62f08fa 0xf4c46b861d094e) (w 0x97c317820b0862 0x1acc1c1817301f6 0x2d442be883284bf 0x3ec12f8b6904aa)) (q (w 0x334577865a84bf 0x127c263862f0416 0x15e40ca438384be 0x3ec12f82d10706) (w 0x97c3ff8a8e832b 0x16740644195832a 0x164c07c80c98b32 0x5cc07d81950af2)))))) (q (q (q (q (q (w 0x2ba44ce8854832b 0x65410580cd0f86 0x6ce31b81b284bf 0x23bc27d81971805) (w 0x1f0c24f88c5019a 0xc46fa438381b2 0x23442be88db05e2 0xe0c33486a90e8e)) (q (w 0x82c06680d90f86 0x65447080fb002a 0x29f447d88e68063 0x33412f834d0366) (w 0x3ec00a85790416 0xc441d88c511c2 0x17944774015832a 0x3ec018883b002a))) (q (q (w 0x36e450e4015832a 0x1262018c2650fd2 0x15e423e8943089e 0x205a07dc0150072) (w 0x5401c81958b02 0x82e1c48a7e8367 0x27c472b84ff0d29 0x1144495425f89f6)) (q (w 0x11f427d89f1067a 0xe0e340866102e6 0xb862d9863505c1 0x208a1e9c35904bd) (w 0xe42bc84dd110a 0x14bc2d98635002a 0x1cdc170444f8366 0x150c1dc8d7313ca)))) (q (q (q (w 0x262c32585b30c6a 0x1aa422744a78a5e 0x186436b444f9046 0x279426f8285011a) (w 0x150c1dc8395092e 0xa162d986350a5e 0x113c14286a91045 0xe43e5857908fa)) (q (w 0xe464e81b3002a 0xe0c40a4285802a 0x6c42a7824304b2 0x150c1dc849709be) (w 0x6cc2d986350a5e 0xa1423e80390af2 0xf4c4044259802a 0x5cc3e581b3094e))) (q (q (w 0x11f400a80390af2 0x14bc12c8e37102a 0x18d400a80390af2 0x6ce14281b30b66) (w 0x96630d86290611 0x3272142c3591011 0x6ce00a80390366 0x7721c1ca670071)) (q (w 0x33dc28686df1462 0x14b42ea82f106f6 0x15ba0eec6690d52 0x175432181dd036e) (w 0x5401c85790706 0x16ec44543958366 0x345c1bd86df0482 0x541c186a90a5a))))) (q (q (q (q (w 0xe540dd861b0366 0x3b41e88a9286f7 0x15e40fc813f10ba 0x15ec46f43958072) (w 0xc8c00a444f91aa 0x17962bf88ca894f 0xe41bd84a7894e 0x253c45f437b802a)) (q (w 0xc3c1a886948c3b 0x15cc2b886290b92 0x27c425283d101da 0x22f432ac4fb0c96) (w 0x15e423e81f90646 0xf4c41846738072 0xf4c4264737904a 0x15e423e8323117a))) (q (q (w 0xdec0d986730072 0xe4253801502e6 0x101c6754323802a 0x26bc24b82d7035a) (w 0x250c1ca8859056e 0x6b62a7847d112e 0x27c4252804f12a1 0x30521bdc4fb07a6)) (q (w 0x137c1bd884b0062 0x34c06d80d9092e 0x6b44a183af072a 0x153c298817308fa) (w 0xee40d881bd0d16 0x77431a85b30a86 0x15e40d9852f12ae 0x1cda018c0150072)))) (q (q (q (w 0x774018883f072a 0x1a2c4ab817308fa 0x15e419181b30a5e 0x2c82018c0150072) (w 0x137c00487c7193e 0xee44a1849701b2 0x15e423e868b0a86 0x255c2d986350072)) (q (w 0x4ca0d6c0150366 0x6440eec94307fa 0x540b9803901b2 0xe56085825886f7) (w 0xb821e9c4db0f8d 0xdf47158a030772 0xdec1e983950dba 0x11f40d6861b0c42))) (q (q (w 0x22fa0d6c1b312ae 0xe40d6837b8afe 0x6b600a80310646 0x216447a89af16c5) (w 0x137c00488e911be 0xc8c23e8943092e 0xf7a1cac00b0062 0x317416b80d301b6)) (q (w 0x216415b895b1c3e 0x2c23e88e911be 0xca44f6893487a7 0x186c1e986a9128a) (w 0xee471f8543037a 0x6cc01c8579072a 0xc419185b30c6a 0x1b421cac01502e6)))))))) (q (q (q (q (q (q (q (w 0x186c26d43d39606 0x251415b832907a6 0xe54464884b0d52 0x255c2d98635035a) (w 0x17fa0d6c1b30646 0xe561c9828d148e 0x20fc35486ab1289 0x16cc31a8531035a)) (q (w 0x126a0d6c1b30646 0x1294027886b07e6 0xe423e84fb13e2 0x6f471f43d3802a) (w 0x126c19483b905ba 0x18d40d9847d01f6 0xf4c1bd40fb8b66 0xdee00a803905de))) (q (q (w 0x1a542aa82711b71 0x27640278359143a 0x11f427d89f107a6 0x540b983af0072) (w 0x79c1ef8de887a7 0xd6450e82b71c3e 0xf4c45f88c11096 0x3ec06980db06f6)) (q (w 0xc8c298847d075e 0x3ee0b981ad0062 0xc40b9c57f1069 0xc607d80150072) (w 0x22f207dc57f109d 0xfd44f841ad8b02 0x11f40c889430266 0xee41a682e086f7)))) (q (q (q (w 0x7443688e3f0c42 0xc40d9847d0646 0x6ce2c085e48063 0x6ec40285d5161d) (w 0x16043dd42e1836e 0xf4e2c087ee8647 0x6400e8013076d 0x1a3c5ef89d687e7)) (q (w 0xc440843f591fe 0x129e15d82da87fb 0x207416e81c30fbd 0x19ce08a87b28bcb) (w 0xc2a206c40d1155 0xc3a355c1b9036e 0x1adc4054737856a 0xd940ff87368e8f))) (q (q (w 0xca41a28b2d05b2 0x26c0c347378c96 0x20762c68c0e8fd3 0x2a72435c27b0481) (w 0x97410d488580da 0x18941cb83650cf6 0x2bf40fc85e9060a 0xe5e35a843084bb)) (q (w 0xb645ef835b166d 0x182c301848311fe 0x13ec32a8bd11b5e 0xad44be85229117) (w 0x19a45d489b109e6 0x4b4076888b1156 0x20b444e885f0322 0x7e401888731146))))) (q (q (q (q (w 0x10340c8888a912f 0xc443988a3113a 0x19541d6888a919b 0x23321d6c4fb179e) (w 0x120c1fa488b83f2 0x13ec6d786550c06 0x20a4418883f0322 0x153c354888b106e)) (q (w 0xfd61fe889703f2 0x17242b889091545 0x180c47f868f06a2 0x195632584fb0caa) (w 0xfd443181f917a6 0x22aa1fac3fd112e 0x6441d6812d00ba 0x185c4b5889d10be))) (q (q (w 0xff40fc803107ea 0x18840dd8d0480bb 0xedc1d9885c875b 0x179670e85e487eb) (w 0x17602e858b07f9 0x17a439b861704b9 0x2bf40c5812d01da 0x19640b6425d8d6e)) (q (w 0x20fa0b6c64b14b6 0x7e412e88310caa 0x17452d858b02da 0xc442383fd0c96) (w 0x135c376814a80bb 0xc43da414b894a 0x195202ec05d02db 0xb6212ec1f90b16)))) (q (q (q (w 0x18a467a43fd8572 0xf442e483510aee 0x1294254830311fe 0x2b9c25144d78c96) (w 0x15de34a88ff0b92 0x121405f814b0e01 0x1b41898db903de 0x33b443c826d00d2)) (q (w 0x2c15b8e0b05f2 0xc441680f705de 0xc0a02ec05d0a9e 0x2fe51e8bcb09fe) (w 0x52e1968d2505b9 0x2fe27d80f7017d 0x97a02ec05d02d9 0x243212fc4fb11fe))) (q (q (w 0xc444e44ff81da 0x19560fc86548cb3 0x2fca376c191071d 0x12a4181888d08a2) (w 0x162c32a88468e6f 0xc432c88110062 0x20c0a6876c9117 0x1002446c16702d6)) (q (w 0xc44164897884e 0x239e12e8806919b 0xc0c252827511fd 0x28f444e43038e6e) (w 0x2c0188db900a2 0xadc07b82f905de 0x33c06a8e0b06be 0x233402e888b0a9e)))))) (q (q (q (q (q (w 0x1296248899480bb 0x13cc488840d108d 0x1aa429682f106a2 0x17401888ab0cd2) (w 0x6644df405d82da 0x10360828a1682db 0x355a39bc0950159 0x18d40d8488b83f2)) (q (w 0x240e1ac825e91eb 0x3432486c2050609 0x724172491183e6 0x25d428089250c4a) (w 0xfba280c341055e 0x36a21b4c34506d2 0x32f418343ef8bb6 0x19f6596867c9257))) (q (q (w 0xb92499c37519c9 0x24d60da81b90682 0xed24a7c7030ed5 0xac411049518846) (w 0x25ae14e8b2c92af 0x2be447982f311fd 0xd0471b42f395a6 0x2344b38621068a)) (q (w 0xa7c120497d8b66 0x26761a68b909313 0x13a203cc079191d 0x1cc09e44e99b76) (w 0x26fe5e788e8935f 0x25ea4b0c9610d1d 0x11b420849d78d6e 0x27a635b8c8093b3)))) (q (q (q (w 0x6d40db8dc9003d 0x285e00d8011002e 0x28c62cd8a9511ad 0x2c8c38d827118d1) (w 0xe52518ca31152a 0xe5658084df0652 0x16cc33480090d52 0x12145544a3d8b22)) (q (w 0x9c03886d30d82 0xf6411f83ff0806 0xe044454071800a 0x121635b8500847f) (w 0xb62280cbcd10a1 0xf442b146d392f2 0x284435b89749117 0x1743de49758682))) (q (q (w 0x28462c0886492f3 0x19a42d983950011 0x10dc2198542872b 0x186e30d845e886f) (w 0x1ef2523c57f11bd 0x1f0439647bd8afe 0x296e0368c168e5b 0xf8607a83e10951)) (q (w 0x84e1ec8c650425 0x29fe2b68ab10add 0x1f5a54ac43b0d01 0x1acc6d14aa3926a) (w 0x2ac61ac8a449553 0x2b0614986c70e29 0x1a4a142c2851045 0x2ac2561c66506ba))))) (q (q (q (q (w 0xefc5fb4ab189f6 0x2bbe35f830495cf 0x1402255c4ab1359 0x22cc47288e90a26) (w 0xc140fc881a8a03 0x11746cc49ad8226 0x13cc26089ad0d7e 0x1934184862b060a)) (q (w 0x29c434289bf0226 0x26b6428859b0b3e 0x2cc2538c4f30d29 0x47c25c4af38bae) (w 0x2a42bf88d695f7 0x47c18440a983f2 0x16742cd814291af 0x18ac26484ba8287))) (q (q (w 0x193c32680a917da 0x166c2cf869106a2 0x1a144df811f09e6 0x140445989ad1036) (w 0x36dc47240a990a2 0x1262280c8e11036 0x2a4280459d93a6 0x291445040a990a2)) (q (w 0x140627d810b1b86 0x1f403b89230ed9 0x2bf60cb820e93a7 0x2274280889b13a6) (w 0x22ac1a8810b1b86 0x1db4165893d1572 0x42c57e807d00ee 0x12c45678a2c8a03)))) (q (q (q (w 0x15bc2b9830b0bae 0xefc2be8bc08963 0x1b415b8c7093a7 0x4b409982d9008e) (w 0x295466a88329573 0x2c0e144838495fb 0x2c3e0dc81bb0c59 0x19fa58bc061061d)) (q (w 0x20ba1a2c5bb068a 0x25a2590c82d0062 0x1e4a00ac8b7002a 0xc43b6496980de) (w 0x5c598c7e7164f 0x2f0259bc01b0022 0xc44094b51877e 0x126c2d48a0896eb))) (q (q (w 0x2e1e32983290cfe 0x2042572cae50fcd 0xc46294b7596ea 0x641f64b8d981a) (w 0xf9467b4b8f88aa 0x8c0964b918bc2 0x11c5db4b9f8262 0x2e8e639812d0266)) (q (w 0x74c2a480370439 0x26040308b3a974b 0x188c3308b8480c3 0x9c4db4b858c32) (w 0x4cc24e8499008e 0x2ebc1c84ba9825a 0xaf40248dbc975f 0xbdc17d8b9f0262))))))) (q (q (q (q (q (q (w 0x12da5cfcb77175e 0x12da5d7c61f0c56 0x211a5d8c3b3076a 0x21825ddc8490062) (w 0x15225e5c85f0072 0xa241b74bcd8b0a 0x1e1611781ff0f0a 0x22aa280c5011021)) (q (w 0x274427984fb1c9e 0x35e43b649d189f6 0xc2469182cb054a 0x42c32087e3095a) (w 0x37b43b64bcf8b2a 0xb2417e86df1b62 0x159a17ec7e30596 0x1e4c03f822304b6))) (q (q (w 0x149212dc46508e2 0x20442ca825b13a2 0x64c72e879284b7 0x27463f18d848acf) (w 0x62c2b388eb0ed9 0x159c152825a8acf 0xbf418581f713a2 0x19040858595179e)) (q (w 0x269442f425b9022 0x16545e782fd04b6 0x227408586411022 0x96c6da850084b7) (w 0x2db4254425b8246 0x10cc6e642fd957e 0x1f41fa44a98826 0x10340fc821f1aea)))) (q (q (q (w 0x143c2848df0881b 0x159e15789da8a03 0x269640084c31921 0x1f8c2be80f90eb9) (w 0x6c00880170fee 0x5c4d287e70ede 0x9ca4e8c01b0022 0x27443f9863d0b12)) (q (w 0x1ff44d281bb036e 0x441e64273802e 0x163c2a485450876 0x1fbc0dd8631036a) (w 0x9ce3d387fd04e6 0x1d7247ac5b311e9 0x269600b80110036 0x269c0328c850ed9))) (q (q (w 0xf4c00d80170022 0x6d447a875f134a 0x1de4324857307a2 0x6c0088801164e) (w 0x1fcc0db81bb002e 0x120c26684a2934f 0x2db62168d5c93a3 0x269c3f9858b0f95)) (q (w 0x2f3e1ac890e934f 0x6c2bf80390ed9 0x9cc4d380170022 0x2f9e6318c5a97a7) (w 0x5c008801b0ed9 0x16962d287ce97db 0x20025f7c0e70f9d 0x1f3c5f785a50c6e))))) (q (q (q (q (w 0x16fc2a545a58f4e 0x1424287842297df 0x19a43548b0097e7 0x18d42d9854a9603) (w 0x24b2600c1bb036a 0x36c2104c0389de 0x2002210c2b701a6 0x108443c83291806)) (q (w 0x130430a82f503d6 0x269c2a787dd07da 0x104c3bd82b717da 0x144c086864506a2) (w 0x1694572823d070a 0x9cc5e98779046e 0x1e9c00b80110036 0x238c4d58696847b))) (q (q (w 0x20143f58359184e 0x1fdc3ee89950d52 0x200470e8713084a 0x1a5e194832b065a) (w 0x15fc62e87f710f2 0x5c008877b056e 0x1fdc34b4c098036 0x7ac3d882f88d2f)) (q (w 0x1c3437c86c3038e 0x1082607c7f70fba 0x305e5008c1383d6 0x1f741228c0f06a6) (w 0x34c06d869713da 0x15fc15b8c5d1812 0x1dec5f6876f134e 0x9cc5e985a515ca)))) (q (q (q (w 0x6c00b80110f4e 0xd646098a1c9837 0x1dbc4d38c090fba 0x1694572877b17da) (w 0x443d3827317a6 0x872609c01b002e 0x2842c882b100fe 0x28642898d990fde)) (q (w 0xe341a98c0f123e 0x27b460987771836 0x302406980db0d2e 0x269411e857f18ba) (w 0x8dc0db81b50826 0x2fb43b78779134e 0x2f4c572877b056e 0x5c00887a704e6))) (q (q (w 0x33ea11ec5a50036 0x1186322845d08c2 0x5c21183ed02e1 0x1a5c2308d988d2f) (w 0xd441ac877717e6 0x1a5e00b80110036 0x21e2230c461030d 0x1a5c5f687dd182e)) (q (w 0x2b943bd823d123e 0x153c5e987790b4a 0x6c3b78273134e 0x2fce3d380170022) (w 0xa1a604c9f90845 0x34c11d4c0f8902 0x8f460488008477 0x4400d8bd30ef2)))))) (q (q (q (q (q (w 0x2edc6fb4c09802e 0x7ac14384210006 0x1be470e86cb1402 0x1c4c3ee8b630e1a) (w 0x317460484470fee 0x1fac4d3877b056e 0x2fcc195832d15ca 0x9cc5e98bed0b4a)) (q (w 0x4400d876f0f4e 0x247c34b4bb7802e 0x2b943bd823d176e 0x269c2a78bd30ef2) (w 0x4400d876f04e6 0x1b0a11ec7a7002e 0xffc06980db07ba 0x148461383bb093a))) (q (q (w 0x1c34388871316c6 0x1e9a139c7f70fba 0x158a34bc47105be 0x1a5a4d3c1eb07ba) (w 0x1262572c49d019a 0x35545dbc0d30902 0x1a3427b89a715ca 0x269e23887f70a42)) (q (w 0x33443c824b05b5 0x137c400834702d6 0x15fc2388273134e 0xd741af801f0122) (w 0x11846cc88050136 0x4400d82310a22 0x1e9c0cf82b7002e 0x17c2048c351047a)))) (q (q (q (w 0x67c04884230a16 0x2461a8823d0f4e 0x181c23f873f12d9 0xcba118c7f70fba) (w 0x8c424c8b630e4a 0x21e416d83130496 0x8c615b87f70fba 0x1a5c1a38c45003d)) (q (w 0x6c26f84951002 0x33411e80170022 0x35344d3880495cb 0x5ac0448443003e) (w 0x4400d834709de 0x20042bf823d002e 0x8c4066819f15ca 0x247c04884250afe))) (q (q (w 0x6c00887790f4e 0x24611e8387002e 0x1e9c00b8dd50eb9 0x2820b5c0110036) (w 0x5c4a981830a22 0x1ae41cf40a1846e 0x5040b580a102b6 0x1fac04887fd0986)) (q (w 0x1de411e819f06a2 0x4448f80170036 0x67c4c640918f4e 0x100a0b5c23d0f4e) (w 0x323440042318afe 0x8c43fe82378c7e 0x12e41e887eb08e2 0x1940ad816b02f6))))) (q (q (q (q (w 0x8f43d3819f028a 0x1de411b823c82b7 0x5ae00880170036 0x12e463e845d0301) (w 0x11c45618272846f 0x92c11b84f30fd6 0x22442bf887905b6 0x2841ba880502d6)) (q (w 0x1de40f382b702b6 0x1e9c48f823d033e 0x4400d8017003e 0x56e15782188143) (w 0x6dc0da80a10276 0x1b1a050c7a7047a 0x71c4db86f50e4e 0x92c1e083bb077e))) (q (q (w 0x156443c82db0d2e 0x1fac2bf84710462 0x4f426180651122 0x1fdc00f80a11a16) (w 0x1f2c0f381eb056e 0x247c11e819f0ef2 0x6c00b80110f4e 0x28c1568a168143)) (q (w 0x1f2c0f584210142 0x1e9c3ee80911402 0x4400d876d047a 0x159c11e4091802e) (w 0x115c3fe89a50b2a 0xfb2048c0910fc6 0x19d418240a188aa 0x6c048877b06da)))) (q (q (q (w 0x1e9c0db80170022 0x159a048c5a5047a 0x15f450640a38b2a 0x1f8c3e58a490ebe) (w 0x4400d863b0d5e 0x2441ea8467002e 0x6d40ad416b847a 0x8c4032875d036e)) (q (w 0x4400d816b1122 0x2441ea8467002e 0x180453a415b847a 0x172c1ea857f0aba) (w 0x5ae048815b100a 0x1f2c3f785930acd 0xabc66d4231924e 0x6d42be87ef0f96))) (q (q (w 0x5ac3fe8231036e 0xf540ad88050b96 0x2463f58091047a 0x56e0dd81b514c9) (w 0x6c1ac8bf10ef5 0x6dc00b80110372 0x21fc3e7416b86a2 0x6d40dc80cd01b2)) (q (w 0x8c431b87ce8463 0x47c4d8423181b2 0x9ce08f8916846f 0x1302221c5130981) (w 0x18dc6874457923e 0xecc22b45938586 0x1b2222bc49f076a 0x334233ac0d101ae))))))))) (q (q (q (q (q (q (q (q (w 0x94458946978c06 0x188421c8a948d5f 0x36c0e344398c26 0xcac15c82d705b2) (w 0x41408787788573 0x1dc03e87788f4f 0x1fde06786c08fbb 0x1cfe295873f1769)) (q (w 0x84a257c4af092d 0x26e2109c06d00d2 0xf94579487f80ea 0x22d4164824092a7) (w 0x1a40268130916b 0x93c1248392931b 0x1a40798130934b 0x26c61a88912934f))) (q (q (w 0x199a422c52f1089 0x109c1e44667832e 0x23d45ee8c7a8793 0x14bc5e649b98c6a) (w 0x130c4f34a0d8c62 0x285e06f80ca93cf 0x2996123824505b9 0x1f9641e87e51641)) (q (w 0x13b428083ef1be1 0x1f3c3f28d0509de 0x2c84353866912ca 0x13b46f843ef907a) (w 0x2c841f78b7c8a03 0x20f21f7c83d0d4e 0x4346ea46a7919a 0x64c3d587890986)))) (q (q (q (w 0x11d46f847e58322 0x311a466c5fd1576 0x2a560448a7588ee 0x2b960cc85df1be2) (w 0x1444579c09b140d 0x6644668ae50bce 0x15f42024b138562 0x1f545bec83314aa)) (q (w 0x20f441687cf1406 0x37c419d8b7c976b 0x29525bec7cf09de 0x37c25e6c3b90b8e) (w 0xcec2e385ff0866 0x31342be8833097e 0x2ed414c8b7d179a 0x2c4c3c4806f08e2))) (q (q (w 0x20b42a787cf13f2 0x36dc2ca83ef070e 0x20f43598c750f56 0xcee353882f12ca) (w 0xcea2e3cae51199 0x1acc63a87ab09fe 0x20bc3f2883d12ca 0x2ff42f344ff8d4e)) (q (w 0x66404188cd0b8e 0x1ecc27f87890562 0x27e419d8117023a 0x20f435985950a9e) (w 0xcee1f786a7105e 0x2ab2108c4770421 0xcec41386b5133a 0x1fea19dc83d0f9e))))) (q (q (q (q (w 0x47c2f444ff8986 0x47408b8bb08bcf 0x8446f8411796b2 0x3372108c2b117fe) (w 0xcc406b80f31b72 0x2cf40988291051e 0x1bc4d1838f16ee 0x20a44fc82110f12)) (q (w 0xd6441a883d106e 0x1acc6db8825105a 0x209c3f284ff0f56 0xcec41a83970b1a) (w 0xfbc41f8965107a 0x3342108c6a7105e 0x844403433b9b4e 0xe5e123838e8423))) (q (q (w 0x1f22108c2111061 0x1e721f7c63b1612 0x1ae4576463b8a26 0x1f9635c8d488f3b) (w 0x171c04c81510309 0xacc0d08c190666 0x63c3c441a18f9e 0x11dc6f841a18342)) (q (w 0x2b8414e83328b8f 0x2336520819b0ff7 0x3312527c45d149d 0x2cb42af4ae58c62) (w 0xb34065429d853a 0x157e3248952859b 0xfb22dac5b518f5 0x13024a9cc6f1a5e)))) (q (q (q (w 0x1b0a576c11f0c9a 0x2bc2584c06d00d2 0x63c4138789133a 0x20c43e787ab0322) (w 0x64c23a8788933b 0x26744bd880695e3 0x2bc441386b70f9e 0x20c426f84650a4e)) (q (w 0x16cc4dc8806933b 0x14024dcc1731692 0x14fa4cec435133a 0x267441e4af18992) (w 0x2c4e3fc8826933b 0x13c25bec6b105e1 0xa409944f18836 0x2b62014c06b014e))) (q (q (w 0x9345ce85af0b9e 0x317a053c5390a7a 0x14446f84ad99766 0x64c1c84bb18a16) (w 0xa7635b829c976b 0x2bea5e6cb83107d 0xbfc2604afb89e6 0x26c6f842ff8c56)) (q (w 0x2e9e3228ba697a7 0x9041bb82c917e1 0x19343e7829f0556 0x19fc0aa8216853f) (w 0x26546f884ed160e 0x1a4a0aac7cf1406 0x24941f542179506 0x19f42dd86110c2e)))))) (q (q (q (q (q (w 0xfae50186b71a96 0x176e2ed850f174d 0x2a7a29dcbd10a75 0x160c2af4a838776) (w 0x209c1ad87128abf 0x1a543478d4b0cca 0x14841ff84df08a2 0x16bc27e84670ece)) (q (w 0x16a441b8829173a 0xac0258ade8e27 0x120424e840507fe 0x1c4c0df84e30856) (w 0x20a46668539049a 0x84441d858116f2 0x1d9e4b08692837f 0x1c1f183ff0a32))) (q (q (w 0x1b6c398876901ba 0x37638787390e36 0x119c347845107fd 0xf8c200445189fa) (w 0x37439880010046 0x27cc66884510e72 0x1804303852b1506 0x20a452a8b79037e)) (q (w 0x1604590849f106e 0x376108883b1066 0x20b20dfc0730e6d 0x1b6e418812301ba) (w 0x2c845d385dd02a9 0x2c8428981558d52 0x140236dc6db107e 0x2de41268713084a)))) (q (q (q (w 0x55441f8a0b095e 0x137c418882d14aa 0x84441d88330b02 0x1c4c2158b128a03) (w 0x12bc2d4824d1a96 0x84441d85811416 0x11446288b628e6f 0x14e42a080d70c02)) (q (w 0x20dc414871315fa 0x1eac419858116f2 0x138c52a82111076 0x101428c868e92c3) (w 0x2f243b480690ba2 0x35c30084510e36 0x20a457e8b510a72 0x20cc2c08b79106e))) (q (q (w 0x138c52a82111076 0x352c6c188268ba3 0x17442d4824f0492 0x2de439b8961044a) (w 0x20cc52a8155107e 0x140628086db0f56 0xffc202804b07c5 0x9ce0cc827287c7)) (q (w 0x1b6e27e84670a41 0x6444d28d330a81 0xd0c4884737904e 0x1dc00782af0666) (w 0x35c4db84968687 0x2a7e0c88d269223 0x193416581190615 0x6a415980b295bf))))) (q (q (q (q (w 0x2bf62c885f88353 0x602583c24b0a81 0x254483809d1306 0xe4204ec199023a) (w 0xfb24c1c3551732 0xdb44c281f9149e 0x91c1c849859666 0xd645cf8a9f149f)) (q (w 0x91c5cf4b138322 0x14bc2c3868a9667 0xec21e83cc8d17 0x10f606a87f68077) (w 0x94e18f825310d5 0x2a7406a802512b5 0x21ae2a78a308fef 0x21d24abc07f12ad))) (q (q (w 0x184c13f800f00ee 0x130c31e8a231442 0x39ac5f8427f8b1a 0x12ec25c862b07a2) (w 0x10242724875823e 0xa2418744e589d6 0x30e32581ff0186 0xa26161831f05cd)) (q (w 0x31414480c71639 0x30458e40c58c72 0x18b41908325131e 0xb0c297864b018a) (w 0x123417540c18c72 0x9040eb854504c2 0x18e4161852f03fe 0x270a062c0c10036)))) (q (q (q (w 0x31632580c50586 0x75c2a2826105d5 0x45406140c78c72 0x30406280c70482) (w 0x306161852f0036 0x18e40ed848d1631 0x192c10082c08187 0x1d72062c2c30a5e)) (q (w 0x30c06080c507ea 0x3292060c2c30a5e 0xfa444440c38c72 0x56c69b40c58c96) (w 0x14bc0608011036a 0x287a060c5830c72 0xf2c5f740c78912 0x56e31c81db0026))) (q (q (w 0x1eda0ebc1211629 0x20420ffc7b50062 0x98640982018072 0x20b441d8039105d) (w 0x229c01888b68513 0xc7e1df8a0a8583 0x23d2190c2c91325 0xfd62d98c7b1956)) (q (w 0x27c2b781f51509 0x18e40e8848d0942 0x26ba275c58b0a5e 0x345424c48898212) (w 0x2c3c063847b0846 0xc43bc81bb0372 0x6ee00d8011002e 0xefc24e84df170d))))))) (q (q (q (q (q (q (w 0x18d43e787ef07a6 0x1f8c11881bb0c6e 0x1aa43bc86450bb6 0x4400d8669164e) (w 0x1b5449341bb802e 0x6ec40046d58f06 0xdcc17c47ef847a 0x1204668437385ee)) (q (w 0x1bd437d86bd0cea 0x12724c7c06900da 0x53c0c249119222 0x563178014830b) (w 0x20e249ac6371269 0x1ac449948398c5e 0x26be31b8aa29267 0x1e9a4e1c63f13cd))) (q (q (w 0x184c1d647a78226 0x24d649a8974875b 0x19f24abc59512ad 0x1604642467d8d6e) (w 0x118628a846092eb 0x245a08bc649022d 0x1adc4be49178332 0x10ee21d84a892fb)) (q (w 0x129a254c3bf095d 0x66444644a7819e 0x115e2798456895f 0x1082258c64b0961) (w 0x15fc46e4421800a 0x23742bd88d2911b 0x7347288e2a93cf 0x1f1406c883c943f)))) (q (q (q (w 0x191c4d08b349447 0xdd43f789a09463 0x200c30985168fdf 0xb1a551c64b10ba) (w 0x14bc31c832703a2 0xdc2f58222858f 0x74416384eb0a8a 0xb1e2978639064e)) (q (w 0x1654193c6b91441 0x2c3e018889e89d7 0x3cc3a64b15915e 0x38ba58ec1330262) (w 0x2f246714b2788da 0x2c74036806916ca 0x13840c887390822 0x1d345264b3589c6))) (q (q (w 0x2c7403680690d9a 0x23c2de8444949b 0xc5418982f6888b 0xccc04381688627) (w 0x228218ac371124a 0x2c243864b878062 0x2e1e5c388b09733 0x9025eec3291329)) (q (w 0x9644cf85658aca 0x18a4164856484b3 0xc2416482588acb 0x9b413a856284b3) (w 0x100c1e4840097db 0x14340cb85f08793 0x2fc6351840497df 0x2dda259cacf0965))))) (q (q (q (q (w 0x1af415e80bb0636 0x93453686f50d8e 0x14ac4c38bc10056 0xc6e0fc84b08177) (w 0x234a258c57d11b9 0x19045248acf8afa 0x17142584bf391ba 0x127c40088e501e2)) (q (w 0x3b431888d31042 0x13ec47284289813 0x77401c4c13918e 0x13845e441dd91da) (w 0x23f4291804f0892 0x23942518daf0a4a 0x35c463847d1126 0x4c41fc8a92809f))) (q (q (w 0x13d42d380390f82 0x77406b804f09f2 0x231c23e889311ca 0x185c12c404f91da) (w 0x2aec2868d9a83bb 0x24cc19985dd19e2 0xdd44008c190566 0x21bc0c787a10af2)) (q (w 0xe4463804f0322 0x64443786b111da 0x250a027c8c7009e 0x231c4768039169e) (w 0x13e02788f11826 0x23b401c85790ca9 0x9664788821118e 0x376c25687531ab5)))) (q (q (q (w 0x3b46ec8351032e 0x127c55088fd0aa2 0xe441088c709f6 0x237402787c511da) (w 0x24ba12cc8f104b2 0x240c72b88dd0aaa 0x15e412c885706b2 0x23b447884fb0072)) (q (w 0x223401c4259918e 0x270441043f991da 0x15e412f8351033e 0x23b402787c50072) (w 0xfe642b83f9118e 0x21bc1fc85f31041 0x23c402787c504b2 0xd0c6c489e684b3))) (q (q (w 0x278c3ba822103f6 0x23ac6ad80df01ce 0xabc0d288fd01da 0x13ec12c86bb1042) (w 0x231c24f880111e2 0x1f1447680390af2 0x8541114259809e 0x37c07389e3107a)) (q (w 0x23b401c8579019a 0xd0e42b804f0f8a 0xd5c6fb832d1cc5 0x2ed429b802f0726) (w 0xc444ad89430326 0xac436f886f0f42 0x200447282b7055e 0xa344768039118e)))))) (q (q (q (q (q (w 0xc44073883c8623 0x13c3e288570686 0x9447204311819a 0x1dd44e68d751b62) (w 0x2232128c2ef1002 0x2004128803d081a 0xb2c49e42518af2 0xe41888251020a)) (q (w 0x96402787c511da 0x23b45a5803884a3 0x127c07689048623 0xd0e128804f0f8a) (w 0x9440278d8d0f89 0x74c4c0820684a3 0x9446af810900fa 0xc441a18a9307a2))) (q (q (w 0x1f1401c857905de 0x81e4768259009e 0xe0449e81dd13cd 0x191c400810b047e) (w 0x23b401c820710ae 0x208412c804f0f8a 0x1ab42ea83ee809f 0x19bc286869e83bb)) (q (w 0x37c081813c840f 0x3b4181423f8f8a 0xf4469813d0afa 0x3c4449802103a6) (w 0x231c54384fb11ca 0x1f1403f82b10446 0xf602788210b2a 0x1dd40fb8a1d10ad)))) (q (q (q (w 0x255c0f1823f007a 0x21bc3e2882100fe 0xf60278a870d72 0xf44638dcb0a49) (w 0x13c4638a8709f6 0x1dd40a68a16807b 0x185430b827f03f6 0x23744758ca715ca)) (q (w 0x13ec47e88f301da 0x165432e88c708fa 0x1f140278821007a 0x3e4683886e81e3) (w 0x1d5c46988dd0afa 0xf407888f10aea 0x13c41087c511ca 0x13a01ec7c5032e))) (q (q (w 0x376a078c8210b2a 0x7e43ba88571ade 0x1f144108e5d03f6 0xf446381930f42) (w 0x231c23e84fb16a6 0x94625888d2847f 0x8fc47885750eae 0x3e40c987a112ae)) (q (w 0x13c41087c511ca 0x3f201ec03d118e 0x200401e886f0d72 0xf602788210f8a) (w 0x17145f98c09154d 0x215c320812d01da 0x239407c81911522 0x13c463849f1002))))) (q (q (q (q (w 0x36407881231042 0x1ae451c40f9807a 0x48c07880f910de 0xf6027849f007a) (w 0x2b3a078c123098d 0x1ae431e88dd184a 0x2da4027821109d6 0x105a07cc821007a)) (q (w 0x21bc57487c500fe 0x277447884fb01f2 0x13c01e89651042 0x4ec50740f9918e) (w 0x19046c984c70272 0x15e424f80f910ae 0x2594410821116d2 0x2caa07cc04f007a))) (q (q (w 0x1904410830b03ee 0x13c01e82110586 0x3f40758ddc81fb 0x3f6027803d0422) (w 0x3f450788991bb9 0xf44b282110c82 0x1f1207ec821009e 0x3f442b8ae901ce)) (q (w 0x208410889dd11e2 0x231c027803d12ca 0x1fc40e8825081fb 0x3e407e85170fea) (w 0xf4108896516d2 0x1dd201ec04f1042 0x2912027c111020e 0x3e61ec84fb1946)))) (q (q (q (w 0xb0c07480e11b2d 0xc7c517852681fb 0x2d2c163888c8223 0xe4a09cc8010af2) (w 0x674444423f8316 0x372c4418bf084a3 0x4e4032807f13c6 0xf445c8c551152)) (q (w 0x4e646381971152 0x4e447685951385 0x4e6454803d1172 0x355212cc6a30939) (w 0x4e213fc47f0902 0x9fc24c413981ce 0x4e4410427f893a 0x2c3fb83de8273))) (q (q (w 0x1dcc70242c785de 0xfdc53b81ef0e0e 0x91c198831719ba 0x2c58980f3058e) (w 0x2ddc4d48b8b05de 0xb1e0c88a9f06b2 0x26da181c57b1781 0xefc24e8cd1085e)) (q (w 0xd0e3a68c4a8623 0x104469586eb050d 0xf7e305847f0902 0x100a1f7c7831065) (w 0x1dac38d8b09112e 0x26221fcc5d30ed2 0x104c278440d8556 0x105e52684108827)))))))) (q (q (q (q (q (q (w 0x2ad223ec8e7107d 0x11f441844a3810e 0x119452c853888fb 0x47c09f82a51aa6) (w 0x7e42b785290f9e 0x20ec5a483d10c96 0x162c4cd8a550422 0x2b8a256c82d0a62)) (q (w 0x37b43d9812107d2 0x162c0fc82af15be 0x189c26484bc89d7 0x20ec4ba83d10ae6) (w 0xd52278c82d0422 0x181c3488cd10cea 0x295453644f58c02 0x1a44c784f51692))) (q (q (w 0x4fc12184f100da 0x14c425685c9023e 0x192c41488370f9e 0x162c0fc882d0246) (w 0x84441d84eb104e 0x18b431a883c895b 0x464165830f064a 0x7343d982410916)) (q (w 0x20f20e9c7cf03a6 0x24c436b81d311ea 0x162c25688330a5e 0x11f4417864b03f2) (w 0x15920e9c807107e 0x1f3c2c580dd0f0a 0x17a46d2882d107e 0x74c3d58b210226)))) (q (q (q (w 0x74e418883d100e 0x209a187c1f91272 0x86a23ec2a117f6 0x1eac3c4847d0b16) (w 0x3b40fc807d00f6 0x2d340e9447d861e 0x14c23e8672895b 0x19ca23ec30f095a)) (q (w 0x11f40e58b4d00a6 0x1a9223ec1d3061e 0x90456285e3096a 0x230c31286290592) (w 0x192c3e7847d1342 0x201c18781f903a6 0xc3e01d826283a7 0x55223ec4670a49))) (q (q (w 0x144c41f883d0bb6 0x1aec6604155907e 0x295406e8b5107fe 0x84441886851066) (w 0x38ac21d8a1e895b 0x1b7436f84ad0b22 0x48c41a87cf06ee 0x35ec34289bb07a2)) (q (w 0xfba256c1d30216 0x355c30b81e30aca 0x1f3c1e884ad0612 0x19340e988351076) (w 0x42c6bd82110512 0x122c6ed8b4687df 0x42c3e783ef15da 0xe1c40382110512))))) (q (q (q (q (w 0x556108828902aa 0x74c1588ccf053d 0x5f403f890c853f 0x6fc14f80af0166) (w 0x1e2423b8089188e 0x2ec441881971b1e 0x74c144815509e6 0x20ec0b9810b0422)) (q (w 0x5ca057c1d30422 0x556108883b03a6 0x144c1c08bab1079 0x8440aa8289107e) (w 0x80e326820282fb 0x29b214fc5b715f9 0x14ac52d8975131e 0x20a414f883314aa))) (q (q (w 0x12ca14fc2111076 0x14ea1f7c62b0c9a 0x132459384bb09e6 0x1eac0c88b7b1052) (w 0xa7c1f744ad8422 0x2bec4ce83d11376 0x2e1430a853b0d02 0x16ec26484ad164e)) (q (w 0x90c1468329107a 0xdf436e89a30dda 0x193441487cf06a2 0x1a140aa8289023e) (w 0x20d4418819116f6 0x84405787ab03a6 0x3484577417d82fa 0x74c2648203097a)))) (q (q (q (w 0x554144811f0c9a 0x2be0be80af0422 0xe44133826b0ac5 0x2bc416415597da) (w 0x2bc0cd8826815f 0x1644c2820482fb 0x37cc1828b1f0982 0x47c1b681870c9a)) (q (w 0x1f3c57a883c83a7 0x2be0be80af104e 0x303a0bec3570d8d 0x2dcc08842038c16) (w 0x12a44f9824d0c16 0x20cc5a480dd1486 0x20ec05788251052 0x80a088c83d0422))) (q (q (w 0x2c9c3b081250dc2 0x182c17b85b10b5a 0x1adc1578d1e840b 0x9241278d1b104e) (w 0x1342e4827f040a 0x180c17a82f70d22 0x201c41488370c16 0x444298883d093e)) (q (w 0x1b6c05788251356 0x16aa102c831105a 0x814541870f0ec2 0x20a441b81110a62) (w 0x20c44d586db105a 0x2dc5d98d548223 0x7ac15f8d54840b 0x14a410282fb05ee)))))) (q (q (q (q (q (w 0x18d467f85430afe 0x20cc25f83b90b22 0x20dc4f98499092e 0x20b440380af104a) (w 0x81641e82111076 0x10042368023136d 0x2c4441a424987fe 0xa260f183d10ab6)) (q (w 0x26e42bf842513a9 0x84441d8829106e 0x9241448832853f 0x355413f829f063e) (w 0xbdc3488271009a 0x182c301848105ea 0x1b6c4168837040a 0x2bc41288311356))) (q (q (w 0x682088c111107a 0x1194293852109e6 0x20cc25f859113d2 0x1adc4bd87ab1062) (w 0x686403883d0f9e 0x12a4639824d1cc9 0x25ec3d581a1063e 0x201c41b87cf0d6e)) (q (w 0x209c1af835d06a2 0x20f4057882506b2 0x8142c081a0840b 0x4441a88359104e) (w 0x20ec41680af104a 0x17ec67341118422 0x18d4324852f0d16 0x2d240b984bf0343)))) (q (q (q (w 0x20ec3e785790b02 0x61a0b9c83d0422 0x3b40c4868102ae 0x1a4448784f30cc2) (w 0x1724581828b0d2a 0x209441383590d0a 0x171a0abc239015e 0xf7c2d0418988ea)) (q (w 0x199453782bd19ba 0x13f46138711166a 0x363c5da8291071e 0x27e40c487890326) (w 0x99414c81570bf2 0x138c24f8829106e 0x20946a5882706b2 0x68441a8635015e))) (q (q (w 0x137c4168831107a 0x55e3e788070222 0x280c60a8de30d01 0x201c3e7863502ae) (w 0x55e088883d09be 0x29540c88c4f1669 0x352c413815701ba 0x5cc41e8829106e)) (q (w 0x201c08884df105a 0x55e05788251062 0x48c2e8822512c1 0x20f42d485b301ba) (w 0x2d4439b87128343 0x20d441980dd14aa 0x352c0ab858b0b22 0x20f427084e30342))))) (q (q (q (q (w 0x44426f882d02e6 0x20f206ec831100e 0x2f4a06ec0dd1642 0x1fc05980b10112) (w 0x4460c481970562 0x4420abcd09104d 0x363c3c4880713f2 0x20f4353882f1062)) (q (w 0x37441f880702ae 0x20bc06e8bcc82af 0x2cd20b9c83d0d4e 0x20dc291852508ce) (w 0x64405788251052 0x1eac0b98827105a 0x1402057c83102ae 0x20fc40385db147a))) (q (q (w 0x13cc353882f01ba 0x2be41e8831015e 0x20c44138191105a 0x209a0abc1730f56) (w 0x2be4168173015e 0x27ec33b899d1941 0x444086848917de 0x64c3c4807f0562)) (q (w 0x2bc0c58173104e 0x20fc353882f02ae 0x1f3c418880701ba 0x3760368404815f) (w 0x4ca088c0f31a8d 0x26dc24d41579732 0x16e22e805a82e7 0x22ba0c4c96712a9)))) (q (q (q (w 0xd0405741a18b02 0x8460778c60840b 0x89629785830185 0x199415e835d0639) (w 0x9260c88bda8473 0x22a2144c7fb1481 0x2dd4145c8b9007a 0xbee2f584dc853f)) (q (w 0x17340f389ff04ed 0x2d920f3c35f04de 0x9b4440426f8fee 0x9de17c82f70626) (w 0x244c17c826d19b1 0x30745d14313856e 0xd5e06c8a50863b 0x14e02a80530609))) (w 0x1aec3471831 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(4,140204712960220),(5,1491011),(6,1805979735667294212),(9,119860593524869),(10,139104664338552),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(20,2951623180726640427013),(24,16979255381),(25,32040223829836485148057604),(28,66527433515093),(29,1613965),(30,16912146517),(39,1135025313866244228),(41,104465886683271),(45,15436669071),(46,1139537711398584407),(48,140203236565127),(56,31435871731116694447521808),(60,756688859836850313),(70,1153060609606852828),(72,10939588632),(78,549710364511184978969533415559),(79,1031427680908943508),(80,126457864577158),(81,136902151053475),(83,172881887584471195191372177407473497948218),(84,7181353014),(87,1474612),(92,118478567708927282362368006),(93,1182081070102621274382749162847808695665074182),(95,70126220505421030774726681),(96,127008962437301),(97,1044961022799421613),(98,8560329705974398378119),(99,76473634987712128990503090),(100,125351507066965),(110,468418346275250181),(120,14564376601),(124,6752080345311889596503),(125,1035927977974374454),(126,74356280534699279129976981),(136,30238247649287),(139,8523395679932774629508),(156,16912916633),(159,70126220757663846895992982),(161,66527634972742),(165,292763115857379348),(170,3837386676580475330592),(171,2150098843603384418177577100935186),(173,76473007717344430653874309),(177,6936754982421592703109),(181,9076766447803705073727),(182,9335043388883439091857),(184,1148538315932745878),(185,262468980880201815603684622340),(187,436899747497435168),(190,117571946960034927953240108),(194,999903583431557262),(196,9445872497403912167592),(202,125355600846953),(208,1026938370905677910),(212,7674714813513627435144),(213,1026908682682105910),(214,125352446599264),(215,16980222145),(216,1099008066954502308),(217,126459139006569),(221,1148557004140126233),(223,7674566194725924208775),(226,1315079681447600132),(227,1315106069726666756),(233,69521425950589939625492633),(235,1040449723704950919),(238,9408961001457939103841),(239,1026918033095172228),(240,574473093641755076055350427813),(243,4685941425712012869679),(246,1324087980348203014),(247,1324114368627269638),(255,139102583455768),(256,92367097757783),(257,84023517686049007905202200),(258,139101174472756),(259,1153061708849963198),(260,454910297111961625),(261,4538191810746502094868),(262,77380661434362020106969276),(263,972878135564640392),(264,144296838723706290810476723457673614516228),(265,257522661627167861782427672585),(266,90713400713236),(267,38387379737914290452594750),(274,127008962420909),(277,441403896880578610),(278,1806001728584532012),(280,1139500321626857493),(281,628940642424331268322118254734),(282,619044377583409274917980520580),(283,1148536114761842854),(284,571990141984759834),(285,14647097636781151133702),(286,12886237208),(287,88515048603696),(288,102266259734690),(292,851233660249554969),(296,84122572824711),(297,105016045478050),(298,16980582629),(299,9408979015856448610466),(300,1135032456597643284),(301,136901479833684),(302,8523220013702877814871),(303,70126220505421030774784055),(304,117659019452520),(311,119988322814696793961603095),(313,8191322743263783567505),(315,32038895677778925147430934),(318,84122706968597),(319,3911124121526621863942),(320,1107986125795221654),(322,1144014372185055295),(323,84023517582450822507331602),(324,140750441693344),(325,2064598),(331,837766848812695697),(333,9445872482560169492625),(334,1139536612759576738),(335,1753256),(348,88255274563524378078126124),(352,139104865665144),(355,38387305941928595390128153),(358,7748474768760792842387),(359,77380587539282838314983444),(367,48362678163893037057048644),(368,127558852305022),(369,103366241058964),(374,77380587377131808972079252),(376,1153061709118496990),(377,4685941425714630418487),(381,604186981049308247016756093096),(382,5192928283521803164900275335512086),(383,74357129229051205103542439),(384,140204713124072),(385,544994935452770372),(386,104465886920854),(390,382835107532316694),(391,8707750515283405938852),(392,269902968825057839341090422788),(393,17614360195764928077464281604348329988),(394,66498041382293656504058001),(396,1121492525825441925),(397,70126220951343371025531049),(398,262473817284528615862038634516),(399,486445941139406933),(400,860288146155643045),(401,1026904286045216792),(403,1121531562716307637),(408,3910984495093021786156),(409,106115557081250),(410,936844940499099784),(413,110016086962608883194429460),(414,626471413061253009550160543838),(417,2069018730951779147328130038013958),(418,1153060607593291949),(426,14905541226988472623148),(427,414377898519330841),(430,1153060605781328017),(432,139100503318681),(433,1035933475532513344),(434,869299743725289634),(435,9335151509363719110844),(436,9408979023550479835298),(437,1148557008704020642),(439,8781695141205171814550),(441,10847144912743133528070),(445,38386973832974677137629204),(449,9371972879436846129237),(458,633902378470212595669413666848),(459,292768063928246304),(460,54429382639636),(467,80273342496835),(468,1315106070867517444),(470,9445872501254350430382),(471,5704802357),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(478,3837377684776531107872),(481,191321466445903),(484,97926828761958441661038596),(486,13691822212),(487,15302434948),(489,125355265302633),(493,67102135280663800927486102),(496,463922444504342535),(497,98531291680774055686422596),(501,1139531664957227170),(502,126457663250566),(505,124809201172684),(506,1139544861647347933),(507,69826370871355),(508,171520758116787438012234715197076230316050),(510,32989308690452),(515,1837537925454864445),(517,7121289985950399873177),(518,102266460979345),(519,1108005919353659542),(520,15053020595190753755202),(521,16913244367),(522,923326993851793540),(523,2150158272886700134584118386360345),(524,932334193106534532),(526,31435797989182994966487072),(527,986377388634980484),(528,212951378718396210410770571270),(529,119860593524899),(532,314468810091798113996593373205),(533,468429892288651341),(536,1153058410180960425),(539,9003056068993060839629),(540,1139535514053419196),(541,76775349870719781284741294),(542,14499438108649850052614),(544,869294245227544724),(545,9408947481311798935702),(546,990906280989720749),(549,57180980633668),(551,9371981942711529709673),(552,4686022491057880162372),(555,609131485068645592466734481503),(559,9445881522749001294014),(560,9408807865323961450646),(572,76473782494107423305220258),(574,53332622827552),(578,9335151485721131688098),(579,14351972260597132320786),(582,9003056068993060470933),(584,1148557005885464738),(592,1112516666678747300),(593,936843840987472014),(594,9445881522746249633954),(595,29139474259987),(596,468429892758446116),(597,977399330800853158),(599,8117414150535740702804),(600,138553900998757),(604,999917878962077846),(617,14757823148216879308818),(618,52896740328292604724740232),(619,69822218338743175975985174),(621,1148557009711046818),(622,604186074354943536044875063464),(626,191321466445908),(627,10773348928149528936452),(628,32039965719555534293139522),(639,9187577554024457904281),(642,1031427681043259561),(643,311992929939422362203222278210),(651,1098977826559041684),(662,140204712976574),(666,3726688205987186515988),(671,9076798003793396162710),(675,1062977070777794724),(678,30225580658762184805892100),(681,1148518522441482390),(687,127008962699471),(691,127556302217379),(692,936832844864536709),(696,1071984270166769830),(698,17114800357),(699,609136323133165828765366542398),(713,9408979012556504359093),(715,1044961020249284777),(718,414377898989232148),(720,4501505510174120886311),(721,572024230267854903),(722,10939170840),(727,200118431744044),(730,1099005318041018564),(749,140204712845519),(754,8194355953691415560143200380420102),(755,1040449723704950953),(758,6715425574331791884309),(760,999919526551486614),(781,9445881522747726225598),(782,1035953266741813344),(797,1148553159339679906),(808,495453140528382039),(809,382843355748802585),(812,16979329111),(814,140754200363224),(815,84122639843424),(819,122060555886739),(824,1148555905367113890),(826,14942245541958624911366),(827,140200551743650),(830,9335151500565344010402),(831,1153060608667254972),(833,382838957232504857),(836,4685972948162437439538),(843,67626743799828),(844,1153058409375522969),(848,1139516821416157346),(849,138553766617157),(853,135252212474006),(855,9003042556542897758381),(862,1751936540138848260),(863,126457663250599),(864,1769950938648330244),(865,1787965337157812228),(866,9187541525778134745284),(867,1751958533056086060),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(871,81919790981188),(872,1139536614974103716),(873,17614096554156082120646062487361650708),(874,906210194384796718875747663942),(875,9076843046387410395302),(876,3350799),(877,69825498677327),(878,105015642783906),(882,3252503),(884,1153060608666992819),(885,3350807),(886,436884902144081945),(888,88859885128368867582066694),(889,1139547609285075096),(891,3219749),(892,3252517),(894,3350821),(895,3186983),(897,3252519),(900,1769972931565568044),(901,1139532215585603648),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(909,14499618272979467206722),(910,14794766178158820032578),(912,3910998007541573992492),(914,3350845),(915,441397847553171511),(916,70126220825214540153864254),(917,1148517422460141730),(918,11990775497364351410180),(920,3252551),(922,14942340130748496445506),(924,14610298737421724516418),(925,15052948535398095282194),(926,1139538264443338916),(927,3837386693622905561120),(928,3318097),(929,9445872482560639369376),(930,3219805),(931,141304224088128),(932,53332488495121),(933,3318109),(934,15089819494548301324294),(935,262472305868968153700064837652),(936,3318111),(939,17114800359),(940,80273342496875),(942,92368775725188),(943,1026900988382969956),(947,13503588686185123004494),(950,80273342496852),(951,864771401797632064),(954,138548264091780),(955,1143994578694602878),(956,963850593599782998),(957,819735405523927094),(958,1035908187637710950),(959,684627416702812184),(967,1031424932129874068),(968,80273342496864),(974,136904701575361),(978,544996034964398118),(979,824242854582845526),(984,544992186538844167),(990,1035911485299957784),(996,9187550532977523703905),(998,1148555359436914863),(1000,125906363785389),(1002,139104932896956),(1004,139104932896988),(1005,3837377668281373466660),(1006,7895967656007152246870),(1007,2150098844208105591415719610859524),(1008,968374537145360519),(1010,136903694753961),(1012,8191286718314249896081),(1014,1040449722765156487),(1015,1148522920622260345),(1016,127005338443912),(1019,247727118711201797),(1020,436899746759057433),(1023,139104798285977),(1025,1108012515215138985),(1031,1117012568181407864),(1038,9445854496202427916457),(1045,103366240944275),(1052,139104932913368),(1057,7969961814377993674887),(1058,8560329707622524969126),(1065,468427692258238472),(1070,8560329705973257527465),(1077,311992023466418580665611681858),(1082,4990022473165680848059291466006631),(1084,32989040254996),(1086,9408663734191759048854),(1087,8560329678483520364679),(1088,3910998007541573992485),(1089,1031423831812808851),(1090,29139205824517),(1091,1148557007630278818),(1093,896276805966422054),(1094,138553901129833),(1096,1116972980930379896),(1098,1144039658134085701),(1106,1130504121851306078),(1114,74356059173766546995822742),(1126,17181450402),(1127,815235105438089240),(1131,1108003718585311410),(1132,9408979019702054871136),(1137,15053115172981817532478),(1146,139103724937380),(1147,12148121733),(1148,1107989974220185750),(1149,103366241099909),(1151,69825297276990),(1152,382838957366747161),(1155,95119098388615),(1156,1071984270166614182),(1157,391843406298685460),(1160,262471096758649569837196713990),(1161,34088551882774),(1162,9371810785588281720979),(1163,8191178622027722571921),(1164,9408839395470833500310),(1165,5192923327529889717900547305373858),(1166,1121531562515169449),(1167,84122774044758),(1168,15905620052),(1169,9187514495383337353363),(1170,106115691282594),(1171,495453140528439366),(1172,7305658333200229924999),(1173,74355948493304299130757207),(1174,1148557009576755388),(1178,1139516820879220905),(1179,106115690905654),(1180,140200014823574),(1181,31435797966661147397955637),(1182,140200014921878),(1183,1139538264443338948),(1184,67102135271651103980306574),(1186,9445881522748867313852),(1187,105015239254048),(1188,103908211408944),(1189,572024229194113079),(1190,9408979010355669147810),(1191,3006759),(1192,65894242622850078675615876),(1193,631423777459952433327488295118),(1196,9445872513900345131213),(1197,30240126828564),(1198,1153060609606852813),(1199,999883789940473998),(1201,136905774579798),(1202,16712114228),(1203,1153060608197492924),(1204,79170474549257),(1205,1139516821281841314),(1206,262470492037476332793191841836),(1207,119860593524904),(1208,262474118187664802384907116550),(1209,134153036538003),(1210,544991085953859592),(1211,139100368961689),(1212,9334863232799689334808),(1213,9445872482559229968537),(1214,76473561146694287958220968),(1215,1148522370866495638),(1217,1000293939048493144323469443104),(1219,468430992873914404),(1221,1044962122311065775),(1222,21442624430087),(1224,815247201072857236),(1225,105015844151461),(1226,140754468577468),(1227,945853788350218387),(1228,945856537129287827),(1231,855784546259771542),(1232,1148522920622260386),(1233,436884902143983641),(1234,59927746158624),(1235,30238717452295),(1236,571992890495336480),(1237,69825498669118),(1238,968358041047883830),(1239,139100368953408),(1240,105007051874326),(1241,30240126844950),(1242,46733808001044),(1243,32039670540121858879045636),(1246,1153060608667254963),(1247,17046528094),(1249,1121523864993964185),(1250,118208439959606),(1251,1153060605781213337),(1252,9445881522749001547966),(1253,571992890495352870),(1255,972865490711019653),(1256,51133398310982),(1257,59380540940373),(1258,274854729019115366590001463342),(1259,1139516819939541145),(1260,123314344747334449559617602),(1261,127555161366691),(1262,140204444647593),(1263,9445881522749001547998),(1264,490934144717955118),(1266,1139514621721690274),(1269,91812912316438),(1270,32989040255012),(1271,1121496924677243028),(1272,572010484829143110),(1273,55531511914578),(1274,141304157642816),(1275,8560081976655388745861),(1276,16980336855),(1277,140202498285778),(1278,9335097462319832735908),(1280,34088551882790),(1281,139100905914530),(1282,90719708946482),(1283,628940642424331266672850813070),(1284,486445941139333188),(1285,3984965149814021595204),(1286,1121523316177797284),(1287,9076897063191639670932),(1288,1026926276277772352),(1289,9445881521099734106327),(1290,141304223498304),(1292,454899300049502253),(1293,139100503318661),(1294,571992890495377446),(1296,1153058410315186357),(1297,1135006072345108501),(1298,98417364082708),(1299,70126220933327874010955926),(1300,1026926273861558336),(1301,4685909894469454929945),(1302,117661570228358),(1304,9445881505702342918306),(1305,75318694191124),(1306,936845489248256136),(1307,815247201072857241),(1308,1153058409375514776),(1309,16712114344),(1311,999883239983308942),(1312,140750441808034),(1313,55531511914516),(1314,572013783833829438),(1315,1144040757646008425),(1316,1153058410315161769),(1317,684599925623136277),(1318,15089819494550314680345),(1319,292768064733552672),(1320,414377898519330836),(1321,3910998008641286946853),(1323,88255274563518880117104644),(1325,468429891281559557),(1326,73753035317191154129739940),(1327,1026920776303419446),(1328,391858252256043033),(1329,454910295635566617),(1330,29140346839060),(1331,1144039658134380649),(1332,15302434981),(1333,1098981675453816996),(1335,69826370822199),(1336,122604070223934),(1337,382836208453320729),(1338,923334141616988300),(1339,572024229395554366),(1340,62871226962398830050476096),(1341,32946807658217446583058469),(1342,16980025491),(1343,74357719601440902302318798),(1344,436900845532217353),(1345,53332018872397),(1346,103915996954786),(1347,17249017982),(1348,9076770979996205498463),(1349,1098977826827509908),(1350,382835108740366361),(1351,139104933036264),(1353,47834460635158),(1354,112711687209105),(1355,92368640614409),(1356,8412534999478484516884),(1357,69825297104947),(1358,238708374114467845),(1359,4685909879624235933721),(1361,70126220825223889627193492),(1362,16980582631),(1364,141304223694912),(1365,869299194305052817),(1366,1153027620096778402),(1367,106115624304816),(1368,4685936918815998222391),(1369,7674638263316085088398),(1371,1144031964371361887),(1372,25994340362177373765050388),(1373,1153052362061488304),(1374,1040450824827363480),(1375,4058752127208035762198),(1376,3910970979345934680080),(1377,69825297080375),(1379,972895730301067411),(1380,468429892288282644),(1381,8412580035474758303764),(1382,69825901322327),(1384,314470321470415540720478142508),(1385,468430992404308006),(1386,1139547607808778304),(1387,981897982156128310),(1388,3837386691972967055367),(1389,73752444805181622010978437),(1390,414377900465856583),(1391,118209782268051),(1392,1153027620096721056),(1395,58830852235349),(1396,4685909891720541560857),(1397,136904701681880),(1398,999917328870719671),(1400,74962477614110802160320662),(1401,5152281747273962531056821728362641),(1402,1139516820879065248),(1403,13691822217),(1404,56631157776406),(1407,15089914069593136472110),(1408,140204712960188),(1409,9372022455321329352886),(1410,56630687973398),(1411,3984965149812410785837),(1412,1787965337627672585),(1413,124807187701924),(1414,124806717800596),(1415,139103522553943),(1418,139103523487844),(1419,74356280566225577106915463),(1420,1031423832416747653),(1421,77380661434328480908484770),(1422,123615801299356177861386248),(1423,999899734335553686),(1425,56631627538470),(1426,9335151509363249086587),(1427,53332018831392),(1428,6494006103054195196039),(1430,1139516821281816738),(1431,1026920778719633462),(1432,9335016361237287059588),(1433,17613609744134922034277388468646780950),(1434,2150175606465360032561457183252505),(1435,16980295843),(1436,9261364533069014925476),(1437,140203236565158),(1438,35735805788177),(1439,1121499673590669476),(1440,1121500773102297238),(1441,472924695621173257),(1442,125352446599252),(1445,138553766912105),(1448,486445941273698389),(1450,532369531816794499237045960839),(1451,7047444454062500708488),(1452,69823657410009289765077124),(1453,56826191711672146827321412),(1454,9076766473646993752159),(1455,382843355748802580),(1456,9445881522749001416894),(1457,123314344747336099095494722),(1458,14647012062339038109700),(1459,815233455163998292),(1461,1130507972356915350),(1462,57180846399558),(1463,14429888659),(1464,25994340335139282386731012),(1467,34088551653395),(1468,53332421550148),(1469,572010485097603104),(1470,1148555359436914881),(1471,9445881522747390746814),(1472,1315079681447600149),(1473,140204712845505),(1475,139103657705574),(1476,981897982156210240),(1477,69822679752751),(1478,1139530566855147724),(1479,1035947775090065607),(1480,9408884439714182652111),(1481,972895730905170070),(1482,69827176046639),(1483,1135032456127856660),(1485,968379483134885942),(1486,4021795574921199894572),(1487,2150098845719594947859730302967830),(1488,4021809092317285990449),(1490,604184865318429918686031954053),(1491,1148557009174118615),(1492,262471096758649569834780794900),(1493,1148557008100319422),(1494,1135025315879510148),(1495,999917878962077875),(1497,468430992672219143),(1499,50583239565331),(1500,468430992672809039),(1501,139102583701558),(1502,1153061709319692471),(1503,138553432137854),(1504,486445941273698372),(1505,1067410293070004260),(1506,141299458506806),(1507,468429892825489444),(1508,17614157431096058850378155918396276740),(1509,963875881494577216),(1511,572017630178107414),(1512,69825297129531),(1514,17248010304),(1515,3837377684776262672452),(1516,454892702778163205),(1518,140754468577341),(1519,572024229395554336),(1520,1004420926618452022),(1521,108312969494662),(1522,468427692124020744),(1523,468430992672677956),(1524,1148555359436914878),(1525,16443154516),(1526,468430990793498671),(1527,1148538314254655638),(1530,1148555359906676919),(1531,58830852235332),(1532,69826370846779),(1534,932341890627543180),(1535,127008023109777),(1536,139103590449315),(1537,1148557009576632508),(1538,9445881518899099697314),(1539,9334899274795613192337),(1541,140204712566957),(1542,981902380337037398),(1544,21103644601263457654040081686669410348),(1546,76473561164703735578198178),(1548,1153027620231151761),(1551,1031424932129833108),(1552,423386199433338905),(1553,140754468692149),(1555,122408425186410819356295234),(1556,119688342092277903713206338),(1557,121506840191070),(1558,139104932700341),(1559,140202162446514),(1560,139104933036201),(1561,121502545199136),(1563,53332622442513),(1566,1153027620096835729),(1569,140202162446517),(1570,8117490733720645304465),(1571,936844940499099788),(1574,468427692124086289),(1575,468427692862636064),(1577,119860593524820),(1578,968361891083747464),(1579,1148517422661386385),(1580,3837386691975785865248),(1582,463906499438460975),(1584,144296838723706290810476723457673614475268),(1586,56630687506451),(1589,7674638256168252850309),(1593,454914145603756037),(1596,53332622385169),(1597,1099008066954502340),(1598,67102983767830900373586054),(1601,100615448461408),(1603,1067410293070250052),(1605,7969808679346279424133),(1609,9335178535360133562461),(1611,74357424381469331744276614),(1613,118757524643975),(1614,126455112474729),(1616,7674638263316085088392),(1619,140754200461543),(1620,92369245610118),(1627,720660063086321797),(1628,6457112614906776092808),(1629,99517077823622),(1631,84122639843412),(1633,1121527164602982497),(1635,4021795574921199894565),(1637,10810269458237556883522),(1638,468429893161099300),(1640,55531042127892),(1641,125906229543045),(1643,52232909922324),(1646,33539064520742),(1647,14905446628856175190060),(1649,436884899660742676),(1650,140754602811582),(1653,549493036112338997),(1658,1040435979809603750),(1659,9408911461862038323398),(1660,968373436022988947),(1662,9076870068535266394247),(1664,75323526398020),(1665,1153060608667254977),(1676,9445804952206936891567),(1677,571992890830938160),(1678,17593863929873),(1680,9076770979996205965462),(1683,571992890830938144),(1684,1148545463832068262),(1685,2576128490155799620174094440783916),(1688,999917878962151559),(1694,923334691372802184),(1696,571992890495352854),(1697,571992890495377430),(1698,4685864843627626668057),(1701,139104060408001),(1703,15089819494550180372486),(1704,981897982155882520),(1705,544991085618315332),(1706,32039855016569794759639046),(1713,7674633757517434462344),(1716,1324087980348203017),(1717,1153060609539629209),(1720,9261373532570816012438),(1723,1153061709319692351),(1725,100617059377302),(1726,3136216737647807332357),(1728,468427692728123400),(1731,140204444541154),(1733,9076798001593970114583),(1735,53332622712849),(1741,138553096519884),(1742,887255859863134233),(1743,1153060607593250989),(1747,13429698115552707969092),(1750,382838957635182617),(1751,53332622811168),(1755,139104932520105),(1756,30830043577577798159613956),(1759,1747451633954234372),(1760,554003234286264358),(1763,1071983720276615337),(1765,138548129570897),(1767,3837386691973973835783),(1771,32038674285319895036256262),(1772,572017632325853246),(1776,119860593524832),(1778,1139532215585275928),(1779,1153058409308422313),(1781,999917878961954963),(1782,1044931881915957381),(1783,119687567144360528807575596),(1787,88255274473445787856699396),(1788,3579051192005664382998),(1791,8560329705974398263431),(1797,391847256133115929),(1799,163422896224259102404061036553),(1802,1153060608667254845),(1806,14905446628856040955950),(1809,9076766458802244731033),(1811,972865490711109768),(1814,382835107062530056),(1816,13691822229),(1818,549712177088217122676359151752),(1820,720660063086248069),(1821,7896134314484615553175),(1827,7969961814378463568008),(1829,4685909891719199383577),(1830,32040297616812779986280454),(1835,572008833883758630),(1837,454910295165779973),(1844,135802303979684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c2d9829d0bfd 0xd040c443df8d6e 0x1f120c4c6b7126a 0xe444e43418272) (w 0x12b66d784e887df 0x17fa259c6591159 0x1041e684330d72 0x10ce31886c509ba)) (q (w 0x17c225ac32b1b59 0x17b454c44bf8a1a 0x13764268a5f1412 0x212c40a8db7118d) (w 0x184c30b831a89d7 0x18f454788568637 0xc6c32e44f18b12 0x28ec2c484f1103a))) (q (q (w 0x13b42778c528637 0xc6e18d8ca689eb 0x3142f78ded0765 0x13ac2c487c910ba) (w 0x18a42788adf0636 0x22e441081f90bce 0xc6c35984f11002 0x208427584f104ba)) (q (w 0x2d9a12ec31b0d66 0x97454344eb81d6 0xc401e425d8636 0x18f42c48326807b) (w 0x13c60fa86d68637 0x882280caa511e1 0xa5410d45379466 0x144c08b453b83ea)))) (q (q (q (w 0x155602684208aa3 0xd646a18a1d05b6 0x2a941454565856e 0x7fe0ff87c48ae7) (w 0x16344e18aa50f89 0x29c425b45a78ae6 0x155417a45ab86b2 0x289a2aac2b705ee)) (q (w 0x350c50e80ed03c6 0x18f454787c48b5b 0x361c28045b18b1a 0x272a2e2c4ff0c26) (w 0xadc31e856f03c6 0x17142c684ff0c26 0x29c45ac45c784ba 0x15ac6f683b3020e))) (q (q (w 0x171c2e485ef0b56 0x18546ff85c506b2 0x130c27f865d0c26 0x18f42d380af0b62) (w 0x8f42b9858d04ba 0x1e7443745a7870e 0x16c426184ff0c5e 0x2e4a27fc5a70ae6)) (q (w 0x2d6c0574573821a 0x6fe0ce81be8b4f 0x20822d5ca5d1419 0x20422d8c4ff1072) (w 0x130c14f45c5877e 0x13fc3d484ff0b62 0x16c6009895089ff 0x196a2b8c3e90ae1))))) (q (q (q (q (w 0x2bc319863d0b12 0x161429785aa8b8f 0x217c01888608b57 0x189c6c581308ba3) (w 0x33459e45d38ada 0x21fc314879705ce 0x25cc47d87911bfe 0xe441c7828d0652)) (q (w 0x73c4fb45e386b2 0x2dbc158887f0f22 0x14042f1818d0f2e 0x9742c488150eae) (w 0x218c057863309fe 0x171c07884fe8bc7 0x143c4ef40f18bc6 0x2a1405745e18bc2))) (q (q (w 0x2bc18d80f08bc7 0xc6e18d80ae81e3 0x10422f3c1911015 0x26ac2238a4d164e) (w 0xd64408896f1036 0x1acc6168c230322 0x2bc005882115aa 0xbbc18d84ff01e2)) (q (w 0x16240ee45e984ba 0x77607885e90a02 0x18f4618831b10dd 0xeda2f6c1dd0bd3) (w 0xc6402b84c716de 0x7d440184f10fe2 0x2bc31e85c70246 0xc660ee858d09fe)))) (q (q (q (w 0x1f241db81fb0ae1 0x7ec29b44f18b1a 0x13c42f787750a6f 0x33407580e3098e) (w 0x18cc09183190a2e 0x18f46188a210b8e 0x17b427f8191015e 0x77607881dd0b1a)) (q (w 0x3ac07184f1098d 0x171c05784ff0246 0x2dbc278431981e2 0xc6458681cf098e) (w 0x171c27f81230f92 0xc66057858d01e2 0x3ac07185370469 0x276c1628325019a))) (q (q (w 0x17642f78b030a2e 0x18cc17786ad0632 0x2bc51081dd0636 0x64412e858d0c7a) (w 0x77627f80f10bd2 0x3c627f85e701e1 0x16c211ac489098d 0x77441043198032)) (q (w 0x144454b85d2864b 0x25bc55e85d717fe 0x1acc6168c23098e 0x2bc091863d064a) (w 0x3c42c484ff0b8e 0x1a52078c31b03ba 0x1ce438681dd8b9e 0x2d946a1431b9852)))))) (q (q (q (q (q (w 0xc6a192c2ef0016 0x26ac271832b065a 0xd641928a430d06 0x2c4378a87064b) (w 0x36447282b705de 0x2a9427f825d01e2 0x20846f386b90042 0x2c19244f1954a)) (q (w 0x64444280d905de 0x15442804325856e 0x2394400825d064a 0x145e07884ff154a) (w 0x145c43786b91bcd 0x2a94469882109e2 0x13c655288a915d6 0x18845df8a870d35))) (q (q (w 0x20842c6863d0f92 0x239446983250a02 0x97427f80f1154a 0x21bc19285010baa) (w 0x3c427f88e504ba 0xa22192caa511a6 0xc9428bc19b0d72 0xc9655288a91002)) (q (w 0x24942db84330361 0xccc17d819b0742 0xb4435c85d90862 0x18c4552880101e2) (w 0xc9466185850a5e 0x2e942b584c08363 0x366c2f582350a16 0x28342d58545079a)))) (q (q (q (w 0x3b44108a73037a 0x48c31e85d7061a 0x3c455288a904ba 0x1614297863109e2) (w 0x21bc27f81911986 0x6c61928aa50362 0x7d414a81e10a75 0x1f2c28b41e1845e)) (q (w 0xccc35c8aac846b 0x20542c6856703c2 0x29220f0c0f105a2 0x20540f0863d0d72) (w 0x6c455288c683c3 0x6c455288b88363 0x33e067812c8363 0x13fc12e8589017d))) (q (q (w 0x351443140bf8362 0x13fc12e80f103c2 0x1d5c0d88501017e 0x3c61a9817c817f) (w 0x5f60cc810b196d 0x214a0d8cdaf15a1 0x2ba0f0c787152e 0xcfc057425d910e)) (q (w 0x16a433f882085f7 0x12745a8832909be 0xc9606c857d14c6 0xa2219fc4df1a05) (w 0x208c0cd87cb0d62 0xd4e28a87e88513 0x10c603680d5025d 0x16e4219c9f912dd))))) (q (q (q (q (w 0xcfe1c38747067e 0xe7e1d1896b073d 0x182430385351519 0x2bc44b744f181b2) (w 0xaac5fe80b308ee 0x20243268273010e 0x2a5c0768b650332 0x4cc096806500da)) (q (w 0x193c27981230f96 0x20346148685156e 0x157c0ca44ff9036 0x31ac0404501993a) (w 0x15c05040818162 0x16c0438ab30156 0x16c05080808a6b 0x24940a8817e8143))) (q (q (w 0x17c0588477171e 0x69c29a80a100ae 0x1f2c02d81e10566 0x25f2159c3d10246) (w 0x160c410863507ea 0x14644884537902e 0x25d41ff806908da 0x206c27e8537077e)) (q (w 0xa2611a881f0512 0x26dc4888bc919a1 0xffc034846708da 0xefc52d897516f2) (w 0xcfe19f88208a6f 0x148423283df1041 0xa2429b8817067e 0x203401c881307ca)))) (q (q (q (w 0xf4415987cb1036 0x1d9a11ac235103e 0x119c28c871b0ed2 0x8d611a88108513) (w 0x27e45b7815b0eb9 0xace31a85b482b7 0xacc1dc8c4f02e5 0x364099806d00d2)) (q (w 0x14bc4b7815b015e 0x14dc40b882113f2 0x20341f283e91022 0xf445b681911036) (w 0x2fc40f82351016 0x56e05f881f04c2 0x76c0758c471321 0x204c40b81170106))) (q (q (w 0x204401c85370992 0x1f2c40d880d015e 0x13cc29384650246 0x6640c8815b0a46) (w 0x207c11a880b03c2 0x2ea2130c3d1017e 0x98440882b381b2 0x149c23684671036)) (q (w 0x8d4405819102b6 0x141c3a684fe82b7 0x20344088b270822 0x8d440581911036) (w 0xee4357853484c3 0x2ee422586770a52 0x3b41308823030e 0x1f2c0968cd709fe))))))) (q (q (q (q (q (q (w 0x7840cc820100b6 0x56c40c8191164e 0x204429b88170c6a 0xf4411a880b09e6) (w 0x986410880d1036 0x300c3ae83e712dd 0x30a4171882303b6 0x2bc3618b6f069a)) (q (w 0x33406b80d901a2 0x80440989f904c2 0x205c31a8191164e 0x8d440588110a6e) (w 0x2084406881b07a2 0xee429486ae81a3 0x2024200856104e6 0x269c034898d0142))) (q (q (w 0x205c31a80d1008a 0x20340cc88110a6e 0x64409187cb1036 0x202c0f0815b1032) (w 0x204c41083d1046a 0x612050c4f30402 0x268c4b7835108b2 0x2b4146840d0112)) (q (w 0x1940cc89f90162 0x7840ad805b0f96 0x804409882107a2 0x644050852508ca) (w 0x2042068c2351016 0x3442008133092a 0x6441e880a10a46 0x1a72050c2351016)))) (q (q (q (w 0x3012068c5dd1a32 0x13e423e415b8a26 0x39e07380ae830b 0x254a0f0cb41015d) (w 0x25ba11ac41b0a12 0xcfe26c82618a22 0xe4c134814b0da5 0x184459c4269871e)) (q (w 0x81e1c0820687bf 0x8043f189d700b9 0x2fac242441b8072 0xe43f182010836) (w 0xd1635b83448403 0x376447f855b13e1 0x2acc0bc83148837 0x2ba0bcc925054e))) (q (q (w 0x75405742a78692 0x7260e480ae83ab 0x2ba172c2e5015d 0x23dc05742e985d2) (w 0xd2647c80ae862b 0x2ba173c2e7015d 0xb8c05742eb85d6 0x3ae07580ae85c7)) (q (w 0x2ba071c0e3015d 0x3a405740e181c2 0x112e31b80ae81d3 0x2ba22cc639015d) (w 0xb0c05741cf839e 0xb1616280ae8587 0x2ba19bc337015d 0x74405743398672))))) (q (q (q (q (w 0x76e0ed80ae83a3 0x2ba1a6c34d015d 0x2884057434b8696 0x121653580ae88fb) (w 0x2ba27ccb3f015d 0x286c05744ff941e 0x14ee4f780ae8a6f 0x2ba2b5ca8b015d)) (q (w 0x2c6c057457193ca 0xa0614080ae8b0b 0x2ba2c4cadb015d 0x2c2c057458d9632) (w 0x16c658680ae8b57 0x2ba2e3cb6f015d 0x253405742ed85da 0x174e60580ae8b9f))) (q (q (w 0x2ba2ebcc43015d 0x1f4405745dd9976 0x27e04f80ae8bcf 0x2ba2f4ccf9015d) (w 0x1e3c05745eb99a6 0x17be60f80ae8bdb 0x2ba2f8c883015d 0x322c05745f398ae)) (q (w 0x18ce73480ae8bf7 0x2ba1b0c361015d 0x233c05745538aa6 0x18e639580ae8c6f) (w 0x2ba31ec82b015d 0x110405745058a0a 0x195651b80ae8883 0x2ba250c4a1015d)))) (q (q (q (w 0x165c057465b92ee 0x19763ff80ae8b2f 0x2ba339ca7d015d 0xb444bc436b86d6) (w 0x1a7e4d780ae8d17 0x2ba02ec2d100b9 0x30405745938b26 0x1a961688a228183)) (q (w 0x2ba353caa3015d 0x4e405740c38186 0x3f607e80ae8273 0x2ba1a0c341015d) (w 0x13ac0574327864e 0x6260c480ae89d7 0x1372057c225015d 0x26d45ec422585a2))) (q (q (w 0x182c54642d1878e 0x9601380250936 0x2282013c7a70279 0x137645383c7817e) (w 0xb72356c6e701fd 0x1de216ec0db1afa 0x2d42357c11b022a 0xfca35cc67b0b52)) (q (w 0x10521f9c56f1576 0xcdc17546c5829a 0x16c42a446d3858a 0x1ad635a897a8dbf) (w 0x191433785090d35 0x1b0c6d787388cdf 0x231a092c0d5024a 0xa84557469b8cb2)))))) (q (q (q (q (q (w 0x2cb4326811f116a 0x20543f588ad1096 0x1b8644e88c7007a 0x1c1e12082c90611) (w 0xd6c1af86e110c5 0x1052370c35104ca 0xa2389c0e501be 0xa6149809308de)) (q (w 0x1adc1cf86a115c1 0x27b40788dbe8127 0x1552078c0db0aaa 0xadc16c83590246) (w 0xe7c19486b8873f 0x258c30c86b3002a 0x2fc458857d1862 0x197445b8255115e))) (q (q (w 0x22e443088b71862 0x36dc45c40159136 0x5600a8849116e 0x22dc00a87e70d69) (w 0x17da00ac8131172 0x28021cfc9c904a6 0x27a13ac27104ea 0x1976194881301ce)) (q (w 0x1f7414685910445 0x862350c1d10be2 0x22b214bc29713d6 0xa5c3ca83930326) (w 0x1f7432e87e701da 0xad42f788490be2 0x116407382e9058a 0x4f214bc6a103a2)))) (q (q (q (w 0x39c3508297047e 0x204c2f887dd0cba 0xbec04f8812847f 0x27e11f886101ce) (w 0x2c5a104c9b70411 0x245c3c3423f80be 0x17be02586cc852f 0x75615381d505d5)) (q (w 0x9822f8c2750d21 0xcac1fe42618a16 0xcf45bd81b087fb 0x6c6194832d0712) (w 0x1e1c1ee8d010669 0x15e424a823b182a 0x9a439c82430522 0x17242268ad10bf2))) (q (q (w 0x204440687cb1036 0xca1c4c28d08ca 0x1a3c30282d7048a 0x14946d783930712) (w 0x2f4440d8b7b0a46 0x2a5413040339022 0x1f2c1a78a03122e 0x204401e88131042)) (q (w 0x984452868084c3 0xb7401981930f0e 0xd6c14283610362 0x2f4408688210d0a) (w 0x204401e8813032e 0x9844044033901a 0xb640c985550f0e 0x1a04194834d071e))))) (q (q (q (q (w 0xcc3498a9b0cc2 0x20843d4810d032e 0x2054408803d1026 0x14c441086350b66) (w 0x1e1c0cc80808067 0x9e414181fd18f2 0x1f2c5688243182a 0x2dec5e885b30c6a)) (q (w 0x64429284651b5e 0x2034408811f060a 0xa7c342828506a2 0x20641080330246) (w 0x181419486830699 0x268a0d8c68f067a 0x2b4404081fd872e 0x6445bd8daf0362))) (q (q (w 0x2f442d98635101a 0x205440880331042 0x2062d98d4a8067 0x20441041b19016) (w 0x2082019c0331016 0xcc040c8230012 0xa245018b248067 0x1e1c2918525188e)) (q (w 0x205463c819116f2 0x208c40687cb1036 0x31e43c381991022 0xf342128437102a) (w 0x202c1dc803b0082 0x16cc47a897d18f6 0x1ea429786350012 0x208401988190b06)))) (q (q (q (w 0x311c654816c84f3 0x1041e68437037e 0x31ec3c381970076 0x6c42d988f51b1e) (w 0x1f2c40a88210c6a 0x20642c182790a5e 0x9144f640338066 0x9e631a897c8363)) (q (w 0x13cc022866717c5 0x2dc07f42838066 0x202423d8bcf0936 0x1d741f480c50982) (w 0x192424f82830cce 0x48c1dc82791016 0xf34212871b0dc6 0x10408b84c9021a))) (q (q (w 0x13dc2d9854311ea 0x2fc408881b101a 0x13f441086350a5e 0x17243e5803309e6) (w 0x9e42ea882284f3 0x45c33384c884f3 0x150c2a2804117c6 0x33f431a84f30f96)) (q (w 0x208413c80330a5e 0x20842d980bf0c92 0x3642aa4041902a 0x120415f860c822f) (w 0xa0e39783e284f3 0x74a020c5830081 0x193443a84c9032e 0x2fe4405880906a2)))))))) (q (q (q (q (q (q (q (w 0x74e40c83f714de 0x1f2c41086350cf9 0x99c4a442bf84ca 0x370431a85b30d02) (w 0xd6c34888210cc2 0x20642e682bf1016 0x1f6441042bf8082 0x91416b834c85bb)) (q (w 0x2a0c194896d071a 0x181433086030d02 0x2044406881b0d22 0xa441398786867b) (w 0xe2c593896d0486 0x204440687cb1036 0x64c13087868713 0xca41c483930316))) (q (q (w 0x78c4454389823e 0x1a043118b6b15da 0xd44142811f0712 0x15fc34281d3067a) (w 0xc220e9c819103e 0xffa142c6250c32 0x2b4419ec3bb08da 0xf4414286dd0486)) (q (w 0x188c2bf811f15da 0x64c1488390850b 0xe26527838e8523 0x9ec69e8b8f0669) (w 0x100c0328187070a 0xa443c383890a3a 0x16c19e896d032e 0x206c08684c107a2)))) (q (q (q (w 0x15fc34284f3101a 0x13f427b88111032 0x12da02dc68d070e 0x207c3d484c90142) (w 0x16a13dc6230c32 0x204440687cb050a 0x9ec311861909ee 0x13cc40c881f0afe)) (q (w 0x80c2d089ca80b7 0x3f427f4285857a 0x89c15c82851012 0x30a437d86e500b6) (w 0x13041e8833d184e 0x19b413d8123021a 0x206c30c86230cd6 0x127c279880d0f96))) (q (q (w 0x204440c881f0afe 0x202202dc68d0d0e 0xd34130859d0aaa 0x146c0c9810d0f0e) (w 0x1bb41c787a90316 0x1a3402d86810652 0x204424f84f303a6 0x202a02dc4fd09ee)) (q (w 0xcc298805b1a96 0xb7440f857f057e 0x16cc31a80411032 0x3702019c821102a) (w 0x202020cb9504ce 0xf440940338066 0x9fa019c8110066 0x206c06685dd008a))))) (q (q (q (q (w 0x464260405b9022 0x332a040c64d0916 0xbc0e3847f0776 0x3641ab8499093a) (w 0xd7c0f28a0081fb 0x2804026891283a7 0x13bc2ed896e83cb 0x204c410803309da)) (q (w 0xa5a113c811007a 0xed420181d900ce 0x152c02283dd1012 0x12641dc823b0aaa) (w 0x11ec2458123092e 0x1f2c25c84c10992 0x20642d98635101a 0xf440985010abe))) (q (q (w 0x208427684ef12de 0xcc26f852109e6 0x98640a8811103e 0x1e1c52880670475) (w 0x57c2a580ad037a 0x1ea44af83b900ca 0x115422e83ff0806 0x203413083d10142)) (q (w 0x62c28085b30c6a 0x13b4277896f0a4e 0x13cc01e88131042 0x207c01984df0a42) (w 0x33aa033c8151022 0x100c2b08d690406 0x14a426083d10142 0x157c40c80670c4e)))) (q (q (q (w 0x25bc01e88130a02 0x13cc41084ed09de 0x30a43728c270e0a 0xcc26f85211036) (w 0x208c4068811103e 0x9fa033c815044e 0x47c03340ad8476 0x2b40f288090c9a)) (q (w 0x111c406881b1852 0x208427684ef12de 0x137c290803d1026 0x208c40a88110066) (w 0x28044044067844e 0x11ec1e8855b15da 0x1a1c0338a83067a 0x137c29084f30d1a))) (q (q (w 0x173440a881f0a02 0x157c40c82271046 0xcc27684ef12de 0x204401e88131042) (w 0x43451f875c80cf 0x1ea402282038ad2 0x30a415980ad0136 0x203440d84f30a3a)) (q (w 0x11b423284471022 0x1ea2130c4710f0e 0x118c05083e70406 0x11c43c385110136) (w 0x14042e4806708ca 0x13bc4b7803d1026 0x207c410803309da 0x1572033c811102a)))))) (q (q (q (q (q (w 0x1a3c300860315ba 0xb7a101c81104c2 0x34c3d48d55021a 0xf7413f80cd01b2) (w 0x13bc4b784471036 0x13dc293818b09da 0x98640884df0a42 0x158c61480490159)) (q (w 0x1484130833d0806 0x207c28080670406 0x205426f880d1036 0x25bc2af8819088e) (w 0x208401984ed09de 0x208c408803d1026 0x19e4108255044e 0x281c0af807916ad))) (q (q (w 0x43404d818712be 0x65c3c385c7067e 0x1e626f83870e92 0x202c0d2874705d9) (w 0xf440987cb00f2 0x205436d806700b6 0x137c11388231022 0xcc27684ef12de)) (q (w 0xf9464e40799042 0x76c1758baf0142 0x171c19f8d310eba 0xf440987a90992) (w 0x19c02d834d0c6a 0x204440a881f0db6 0x25bc26f82271046 0x208401984ed09de)))) (q (q (q (w 0xcc1b080788067 0x208412a80671042 0x12742138ba88067 0x19e36782ea80b7) (w 0xa0a03cc19103f9 0x36c16840a18e36 0x1f2c1a7815a82bf 0x10ca0edc6a90c8a)) (q (w 0x1aa42ed81db132a 0x12c35e41db9042 0x10ac19e86f5080a 0xac2408b9d038a) (w 0x12a44f9824f0057 0x7f65bc8a0b0db6 0x2e7437e8b810a81 0x1a02101c4e316c6))) (q (q (w 0x89e3308601190e 0xcea127c24f160d 0x114438782030ec2 0x2de426f84e3044e) (w 0x80e225824f0652 0x7f610181fd0939 0x14f45ce860108a1 0x2e7429c42038a82)) (q (w 0x126c301860708a2 0x24ec271820305aa 0x7f65bc824f03fa 0x1cbc300828907c5) (w 0x2e7438d8b510a72 0x8ec3b1420389c6 0xffc29c83d70b5e 0x80c22884670c02))))) (q (q (q (q (w 0x8e4189424f89c6 0x5241f180ff1012 0x1bbc39986e315da 0x13cc11d8d4f0d82) (w 0x101429083d10096 0x2e7423d842b067a 0x93c50586db13e6 0x2d7c06987db0382)) (q (w 0x203440d815f0ca6 0xcc40b8b79093e 0xac4f941499022 0x2de450586db093a) (w 0x80c11384508057 0x112c5bc802b09be 0x114414480a08407 0xc7c30084e30143))) (q (q (w 0x8e65bc8b510a72 0x282101c24d0405 0x261c2548bc70c02 0xd3411c82030a7a) (w 0x6545bc81fd0292 0x171424f880d1036 0x20844088033102e 0x1ea2050c1db1046)) (q (w 0x171429e41499ad6 0xcc40b857d0a56 0x28440f80bf1032 0x137c3128066832b) (w 0x2d442d4867f0cf6 0x1acc40885c5069a 0x205c2be88210c5e 0x207c05f88190066)))) (q (q (q (w 0x20420edc1bd0142 0x5240198817064a 0x76c05f88190d66 0x205c41085c5032a) (w 0xce050881f0066 0x126c050c47f1739 0x18342688b9c8293 0x52416980a1092e)) (q (w 0x11244ba40a1849a 0xcc40a4149880a 0x65614a8033853e 0x24ec5fb8bd70411) (w 0x70e1df84f10386 0xcc2bc85971689 0x80e0e782e283b7 0x70a130c469136d))) (q (q (w 0xefc5318a7317ce 0x70e15b852b15b2 0x146024805112e9 0x393213dcbc30d01) (w 0x19140ad428383ca 0x15e46ff803282b7 0xa261af85f0850b 0xcc03d80751121)) (q (w 0xa5601c87b48523 0x7fa14bc5ed0065 0x734019429f893e 0xace6188032839b) (w 0xca15ec5910065 0x7e401942bf8a0a 0xffc01185ee83f3 0x3cc35e4023880a))))))) (q (q (q (q (q (q (w 0x1241b942d181de 0x1bfc16889b31c5a 0x22ea024ca570dea 0x122169c8ab0062) (w 0x1fc0194049856e 0xb7e6db803285bb 0x193c00a86f30065 0xc4e1df823885db)) (q (w 0xca013c07f004d 0x26426a43259b8e 0xcfe2c580328677 0xca0e7c1cf0065) (w 0x80c01942238446 0x7260e480328407 0xca03bc0770065 0x74401941fb83f6))) (q (q (w 0x184c31482e683a3 0x24604887f286e7 0x9020cfc19f18a9 0x39c220438596ae) (w 0xe2e01981230b4a 0xca10cc2190065 0x3a410141f583ea 0x2c9c28385228407)) (q (w 0x17cc6508638872f 0x189417343bb866a 0x277401943cd8c22 0x109e48e803287ef) (w 0xe2219c7e50065 0x248a220c8ef148e 0x112626180bf020e 0x2df210fc21f0065)))) (q (q (q (w 0x11362878b910c42 0x115634e89471575 0x117633486451425 0x3032154c2a904c5) (w 0x9a21fc4d9087e 0x1de2013c1a302fa 0x190427f417d8bf6 0x1f84019446392ca)) (q (w 0x11fe1b0813888d3 0xca234c2c308d1 0x6443cb4497933e 0x64c3dc44998f02) (w 0xaac5aa418d831a 0x12de161877f0557 0x12dc0c882ab0f21 0xd2436e8315010e))) (q (q (w 0x193408f85c70d56 0x63424c818b0586 0x241c40a42ab88fe 0x178c18a863d0f22) (w 0x1fac1a482810dba 0x20541e886a68693 0xe454985790c3a 0x320c075858d113a)) (q (w 0xb0c1a484b781da 0x12de16184b68693 0x7fc0c883ef1159 0x14121f7c47f0556) (w 0x187440a8d7b0bc6 0xd2432584b707de 0x7fc0c887eb115a 0x11fc0c684990556))))) (q (q (q (q (w 0x13e44c98b2883ff 0x38c2f180870f22 0xa0436e837701d6 0x19040f084630616) (w 0xaae16187eb118a 0x241c59481df09f1 0x18dc2f185e7010e 0xc2c14086dd01d6)) (q (w 0x1f0c32081e108c6 0xb0c1558191047a 0x12640ff818b070e 0xc1a0efc47f031a) (w 0x1b742f180351972 0x15ac17382e90106 0x1dfc4b2864103c3 0xb0c11e87c30c6e))) (q (q (w 0x190407581e08557 0x1fac4628c8312ca 0x46c08a82ab0322 0xb0c0c6849903be) (w 0x7fc23f818b070e 0x7860fb803283bf 0x140a0fbc1c90909 0xecc57641ff8812)) (q (w 0x251422f843e8557 0x1fbc49686a90b9e 0xb9e59b844b0c8e 0xae2106c6690419) (w 0x138c5b1896d0dfa 0x1cc5ab42b989c2 0x5a40b28a030e26 0x5a604481a302f6)))) (q (q (q (w 0x2ac0bf814f0819 0x4340d18073012a 0x144456b81690112 0x32da055c7d313f2) (w 0x5ee08681698346 0x5940bd814d0ef5 0x68c3e980ab0e26 0x27e42888ad70112)) (q (w 0x53c0ac83848157 0xcc4af8187120e 0x68c3e98bbb0156 0x42604a80730212) (w 0xcec6b18089171d 0x2ac01987ed013a 0x5b403981a313f2 0x1ce5dd87d30212))) (q (q (w 0x394041833b02d9 0x199c019877b00fe 0x1f4c0398bbb0156 0x13b456b40738346) (w 0x79413f407f89de 0x32fa055c555013b 0x164449f4109812a 0x56610e8032829f)) (q (w 0x1d8427b8bd10d8d 0xca0b2c5af173a 0x162c2b3417b8b2a 0xcc048c091047a) (w 0x20043688032830f 0xec41e78be3076e 0xcee18889d285d3 0x13a20b2c9a502c9)))))) (q (q (q (q (q (w 0x149c292834989ee 0xcec0b2853907f6 0x14ac39f8c59077a 0xac410e858b0efa) (w 0x7c023806500da 0x6d459e812d0266 0x1e440c883d3036e 0xcc0dd87770eb2)) (q (w 0x30043af83a70fae 0x59611e877505d2 0x8f40b282310fc5 0x138c52141658eea) (w 0xc341958b650636 0x22140b588791356 0x7043eb823d0322 0x25620b5c2b705b6))) (q (q (w 0x19a42ed84230b72 0x1db4118816b100a 0x31c23e877b0f22 0x18bc31f85951b6e) (w 0x1d640b287fd0d66 0x1d7c0dc83a7076e 0x8f43ba82e91802 0x31e3ba8b310066)) (q (w 0xef462c83490a4d 0x14ac0c7847118f2 0x1adc1a38c3c82cb 0x1df40b2801f055e) (w 0x22441e985670b16 0xe9c3ac80910146 0x1e441748c010ebe 0x2460198775018e)))) (q (q (q (w 0x298a0b2c123030d 0x22441e983bf03fa 0x1dfc019869f0146 0xe9c3ac809102ca) (w 0xe1c1748c010ebe 0x2463ba80c70f22 0x201401e8b830ef1 0x1f8c3ba80c70122)) (q (w 0x16cc10a854a8123 0x1dda051c2e9076e 0x53c01940c784ba 0x24020b5c2e9076e) (w 0x64415b895b04ee 0x3b408f830d0ef6 0x10543ba841f171a 0x1d6406c80910832))) (q (q (w 0x70c3af41878eda 0x19243bd877d0146 0x61c25e860f0c9a 0x107c5c683b50766) (w 0x24420c84150eea 0x48c264876d01b2 0x53c3af40a38c9e 0xba41db85810066)) (q (w 0x28e3ba80a3029f 0x10820b5c16b0ee9 0x1014025877b06b2 0x7c215833d004e) (w 0x93c36d87490142 0x2d7c299824d019a 0x354401e82390fb6 0x106420a841f0146))))) (q (q (q (q (w 0x1d640fe8b790122 0xcc0b5875f077e 0x1dd40a7876d074e 0x7c4eb876e803f) (w 0x107c0518d510eea 0xcc0488419082a 0xe3c16a849a803f 0x1d9466f85411b4e)) (q (w 0x2c9c6278735173a 0xadc50c83bf16f2 0x19140868442804f 0xecc00f877702d7) (w 0x35443ba8b8d076a 0x106420a841f0146 0xaca00fc7910122 0x7c40780a38c7e))) (q (q (w 0x10543ba841f171a 0x2e3200fc0910832 0x10543ba841f0146 0x21ca0c3c0910832) (w 0xf445141b5807a 0x6e600e8318836f 0x1aba00dc01b0121 0x191c1034091823e)) (q (w 0x6360c684988377 0x26620e0c61f05fd 0x190c2f041fd822a 0x8763228234840f) (w 0x301a118c63507e9 0x1aac45a4235869e 0x8f622c86de8473 0xd0a127c581063d)))) (q (q (q (w 0x166c4ea42ff8756 0x10613580408633 0x1b52135c4fb0851 0x24544cb431b8af6) (w 0xd0e354839e863f 0xc420a4c5810291 0x35c01243118b32 0x35e06c8420804b)) (q (w 0xca150c2a10065 0xa9401942a38546 0x72e0e58032854b 0xca156c2ad0065) (w 0x161c01942af855e 0xac615880328693 0xca14cc2990065 0x1ec019407d80fa))) (q (q (w 0x1d603a803280f7 0xca0f8c1f10065 0x86c01941f383e6 0xce11080328437) (w 0xfe2067c0ef019d 0x2fdc05342218b36 0xae1df802a814f 0xd863ba801f06c1)) (q (w 0x1a543008a83014d 0xefc4a588ff17a2 0x137c01540a786b2 0xd34340402b9bc2) (w 0x1df44c3824d0056 0x29c22b86190c92 0xd843bd83130b52 0x378412e877716f2))))))))) (q (q (q (q (q (q (q (q (w 0xe2c3b783bf029e 0x7c22583a70eb2 0x106420f8b8d0062 0x1d7c3ba801b082a) (w 0xae0c388910eda 0x2ec1818ba10939 0xf145d440a78af6 0x1c9c0538493091e)) (q (w 0x1304324877d0a56 0x19945e88a7709e6 0x2e7c19880ed01e6 0xe3c5bd80791716) (w 0xecc0c883591352 0x106420f8b8d076a 0x1dd43af801b082a 0x1db43ac83a7003e))) (q (q (w 0x61c448802b0efe 0x1dbc35b88cc8057 0x31c3ba801b0056 0x106420f8b8d003e) (w 0xae3ba801b082a 0x1e61c88b33071d 0x2e32015c02b0f21 0x105420c841f0556)) (q (w 0x1dec3ba801b076a 0x24445240a78056 0x1db401880a709e6 0x107c5c6864d0c5a) (w 0x112c16184150832 0xac3bd85930eee 0x7c00d83b5076e 0xaf42a1402b8eea)))) (q (q (q (w 0xba41db802b0b66 0x7e3ba801f0896 0xae22c81d10a91 0xeea053c2af0065) (w 0x65c16e807108ca 0xb841d9856c8177 0x31e3bb83b70baa 0xc141cd81f10665)) (q (w 0xbbc08f836d138a 0x31e19f80c6829f 0x31a0c3c2af0745 0x2e5456040c78c86) (w 0x31e06387768557 0x127c5e58201170d 0x7e419f81588403 0x2d2c422888c85c3))) (q (q (w 0xa940e6815885d3 0x17c02b8313827e 0x7845a5888d05d2 0x200418940579002) (w 0x2b7c00f405f823e 0xd8201ac03506c3 0xca4131436180fa 0x22a41dc803b0ca6)) (q (w 0x4fc15285b70a8e 0x47c01a83610f8a 0x15bc22d8a2d00be 0xba432580c10a5e) (w 0x17e4008b4b111a 0xcea174c64d1c45 0x25c031438587aa 0x13043ba84890372))))) (q (q (q (q (w 0x18e5d6864d0102 0x9da04bc2ad029d 0x1ec05941b985a2 0x7a042c0850546) (w 0x15c02f439f83c2 0x184407581d480af 0xa9c0b1405f8c4a 0x3ac0b7867702ea)) (q (w 0x149427e8b6282c7 0xa64120416f8a4e 0xc0e34175854a 0x1b2c36380ff0dea) (w 0xb6c70e832b065a 0x45c17b81eb05b2 0x12920eac2b705ea 0x15644d941eb8d52))) (q (q (w 0xa9e30380f714c2 0x389c0a2810f003d 0xbd603b801e821f 0x1745c3410f821e) (w 0x18a42bb43a3893e 0x3b4182830b06a2 0xe9e32581f909ae 0xc121d5c0df003d)) (q (w 0xeaa090c1e10242 0x44c0a281411086 0x27f40e68c148763 0x7f21d9c6350b7e) (w 0x54c16643b58916 0xede21a867e859b 0x5d21ddc2b10445 0xf1617480330592)))) (q (q (q (w 0xca1e7c1f906c1 0xc86182830b0642 0xb2418281f10481 0x88a1e9c87d1342) (w 0xfd60bd83ef854a 0x24f449c82cb073d 0x102625988c687f3 0x10360fc833f0065)) (q (w 0xb6017802d12b5 0xcfc2ea81f906dd 0x7e41a48844805f 0xc86190821e882b) (w 0xf821ddc07b0775 0xd0c1db43e189f6 0x14246f085b90bea 0x190c3f582f10baa))) (q (q (w 0x271a103c2070cd2 0x19141b442f1855e 0xda6322863a8687 0x19e42b8843501a1) (w 0x112c33485b9041a 0x81e19f820681a3 0x142433788d916fd 0x176c3f581eb1bc2)) (q (w 0x1d8c2d789d2841b 0x227419488790476 0x27e46f08425132a 0x212c15b8ad91432) (w 0x218c2ed887b041a 0x12cc10388bf0a56 0x1fac26d88bd118e 0x81e46384b30c8a)))))) (q (q (q (q (q (w 0xd0c2ed870b0011 0x5c00d420d9602 0x26c45bf40118022 0x12e200bc51301da) (w 0x331a00dc3ed0992 0x14ac4e9898717ce 0xede2ea845c8687 0x88a1f6c3c10a99)) (q (w 0x7cc02a82410392 0x85610a821883e7 0x16cc48d823112cd 0x1b5a14ec29d0b06) (w 0x17da20cc33f03ea 0x106414c8529190e 0x28c220fc33f0bb2 0xca46ce44219b3e))) (q (q (w 0xb3e06c8967059e 0x21342d48e1514c5 0x8963d682cf044a 0xb3e15e81d10a8d) (w 0x170c0ec83cb07bd 0x7ce0f9821a83b3 0x7400c8013003d 0x21c15182628027)) (q (w 0x7342a24019839a 0x7a00ec6350b82 0x30ba1e5c07700fa 0xb2c1e543df8c2e) (w 0x41407084fe8847 0xb0c2c4810e8853 0x154c074839e821f 0x3a6323842909fe)))) (q (q (q (w 0x18ac22d823f0035 0xe0425d8bf50972 0x7da00dc6470a26 0x37da0fbc44b0696) (w 0xe4424423f8c12 0x2f9c19d434b908e 0x75429583bf02be 0xcee08b82b718ba)) (q (w 0xe7e27a8cbf095d 0x8e06984950045 0x10d61a881e50675 0x52c38680ef0d85) (w 0x269c3fb830d18ba 0x6e437a4443896a 0x59412e41b994ae 0x117e5bc834288af))) (q (q (w 0x1fc004884d14be 0x30cc4de4463909e 0x1aa45d5897f09e6 0x148c35f8b5c88fb) (w 0x1ba430a84df05d2 0xe3c194867b0cfe 0xf4c2dd847d06a2 0x1aa433481650226)) (q (w 0x118a23ec5db0c8a 0x142ed847d164e 0x3164050447f8246 0x14ac4e983bf199a) (w 0x2c9c2488b01115e 0x59423f8bbb1162 0x28601c8123000a 0xaf45bc834311a5))))) (q (q (q (q (w 0x72c02182230772 0xf2c00f80e50116 0x144bf81210596 0x44c1e982a50246) (w 0x2c9c46e838102ca 0x10e05088570516 0x115c5dd858505cd 0x4e40b286a90ba6)) (q (w 0x1ca021c0390086 0x2ef403fc78b00fe 0x28635481930bb6 0x2eec3ca82dd041d) (w 0x62c32780a1098a 0x704617420f8326 0xb7469e816900c6 0x1a143d08bbf0a6a))) (q (q (w 0x59408983d3054a 0x64c10788570516 0x10e01c80430316 0x6cc0b284911601) (w 0x4d4087406381f6 0xa5c0748429026e 0x2232074c64708b2 0xc4107406380c6)) (q (w 0x10e0318042821f 0x9c13381d51195 0xd440648a010722 0x13cc26f8b610012) (w 0xe40028d8f0e92 0x34f400940638d52 0xac416e81a3026b 0x324013879913f2)))) (q (q (q (w 0x4de2ed8123000a 0x59635482bd0729 0x5940918063026d 0xd3c0ad40638c8a) (w 0x9c4574137932a 0xe4091800500c6 0x117a031c1650192 0x22bc59381c1877e)) (q (w 0x59403184571162 0x18e01c8123000a 0x21e41c9824501e1 0xe62078c03913da) (w 0x31641e08495038e 0x4d2107c2b9189e 0x1184133c2b105ba 0x372c1a8810d097e))) (q (q (w 0x83c293819703aa 0xcb4195870d0df2 0x23740138c5d01e2 0x1415b88e50516) (w 0x18c09c80390246 0x35dc0ea40638086 0x3c615b88cb18ba 0x21e4107cd77022d)) (q (w 0xae63548b010652 0x1944fc82b10269 0x147c1a184050f36 0xefc2ed818b09c6) (w 0x4d41078a42826b 0x1407883bf16f2 0xe415c86a90326 0x3c601c82b90192))))))) (q (q (q (q (q (q (w 0x13b409acce50025 0x22bc0ea800906a2 0x37ba107c8b30d52 0x2f9c188833b0476) (w 0x286429589d315b2 0x34f410783bf02be 0x1e5462e82b105ba 0x1407888b11166)) (q (w 0x64c0c580390246 0x83e02182b700c6 0x5f211dc9f904cd 0x13143ca8c9b0ce6) (w 0xe4327820f08ae 0x5f603181930316 0x10d423084bf0025 0xac416e810d1a7a))) (q (q (w 0xe409188dd0f42 0x62c02188e50516 0x4e40be80630326 0x186c009406382fa) (w 0x2574276873d06a2 0x27b443c81bd0aaa 0x1aa401886690af2 0x6cc58083290012)) (q (w 0x5f422b809e82fb 0x22340d981230062 0x118a021c04300c6 0x10942ed86a9177a) (w 0xebc2ed821d0026 0xe040dd813480c7 0x1aa40318bbb03d6 0x2f7448040638022)))) (q (q (q (w 0x59406480270f76 0x3c204fc3af0d52 0x874009809f0322 0x594457409f8bb6) (w 0x1edc45881910386 0x193c2648063013e 0x4a031c0430072 0x19142ed821d01a2)) (q (w 0x2c5204fc0110d52 0x6440b28b270382 0x27c3db88b110ee 0xe432784c900c6) (w 0x35c400d40638086 0x193c322811f0a26 0x3260a582108037 0x1f1446e86a50885))) (q (q (w 0x1f12078c2b7075e 0xa2a078c0f10322 0x239407888570036 0x18c021864f0992) (w 0x3c62eb88568037 0x31641dc85290055 0xee411e402b989e 0x2d8c5d48911019a)) (q (w 0x293415e81d10056 0x2c4728b27134e 0x1a8c22f402b85de 0x644593802b11a6) (w 0xbbc00587c511ba 0x18c00d828b01e2 0x2574009401b8086 0x6cc33486a90bb6))))) (q (q (q (q (w 0x15fc458402b843a 0x1324446803d0056 0x6e021801b0c9e 0xae050847d108d) (w 0xadc27484cf0455 0xcac4f08bc08087 0x249c1c7839107e2 0x2e9c5b085c906a2)) (q (w 0x10c293852309e6 0x227c2958c59077a 0x191443988a302ca 0x15fc15b8c5d0d52) (w 0x64c11d879280c7 0x176c01580630316 0x22a400d88a108ae 0x253c0f6402b8036))) (q (q (w 0x2c3c591831b0f62 0x1a140b2818502aa 0x1e4a050c57f07b2 0x62c0c9814505ba) (w 0x191c17e80ed0142 0x19a444d83d91776 0x5da050c57f0d52 0x14ac1de886b0086)) (q (w 0x1a140b28185161e 0x2541cf40438afe 0xcd40588a030136 0x1c415882dd08ca) (w 0x10c0c581930f26 0x21cc45187e30142 0x10e44d81230afe 0xb0c4d0892b161d)))) (q (q (q (w 0x1c62e9864701d2 0xef443589d102ed 0x5940c28b0f0a56 0x2862bf83d90d0a) (w 0x2840c980bb0f25 0x1f8c0218071108e 0x226c091857f10e6 0x193c01584c51152)) (q (w 0x211a015c01b1142 0x27c009806303d6 0x64445087e30bb6 0x193c26488a9043a) (w 0x10e00d802b0f6a 0x10c44d80a11151 0x228401587b50322 0x210200dc01b10e6))) (q (q (w 0x13240898457002e 0x2e241e8821d02e2 0x2de41a18425067a 0x176c1068a2910ca) (w 0x1f5c42d864f0d52 0x217c433857f1796 0x5e00d886f0036 0x6e46386a9040d)) (q (w 0xae1e5813b0769 0x4e200dc57f0035 0xe4456801b08ae 0x231a021c8bf0afe) (w 0x10c264801b013e 0x22fc2bf8039115a 0x5e3278017113a 0x4a00dc9d311a5)))))) (q (q (q (q (q (w 0x13ac17140438136 0x7c1e58e3880c7 0x65431c40718226 0xdd40cd839b0542) (w 0x2c0dc409f85f6 0x29cc48082b705de 0xabc3588a408143 0x108200bc011002e)) (q (w 0x1244009850909da 0x2ee35485db03d6 0xbbc005826f0259 0x2fbc1a9801281d3) (w 0x170400c40f1833a 0x4d60e483ee8033 0x15141dc862900cd 0x2aaa033c4590a8e))) (q (q (w 0x189c0b54139855a 0x33aa09dcb9107ca 0x1b34203891908f6 0x33c18e80ed01e6) (w 0x364342819119c6 0x860108550819f 0x7e408983cf0641 0x5561a4852f018a)) (q (w 0x220b2c3cb0289 0x76436240098462 0x65c33880130306 0xd445df8be917de) (w 0x215c4d98a0101da 0x157c03080110d0a 0x78c321852f0832 0x5c0048b3b03f2)))) (q (q (q (w 0x18600b80090f8a 0x1aa433784550025 0x215c08786690bb6 0xcfc2ea86431096) (w 0x2424174410f802e 0x1aa422e416b83f2 0x137c08b8a4282e3 0x3c424489fb06a2)) (q (w 0xb741588d3d0026 0x64c3d0810d0276 0x2d2c47280270316 0x43c0b888d3118e) (w 0x5c19f85d502d6 0x5c43e24027893e 0x1400b85d5004e 0x2f844ef402780c2))) (q (q (w 0x18634288570d52 0x1840fc8909046d 0x18619f85d50c86 0x23944638bbf019d) (w 0x2c02484f102e2 0x18417789010042 0x13242ea854f0d0a 0x4432780270246)) (q (w 0x2f541db4021802e 0x5c010868510de 0x10fc1d68a7e8043 0xac42fe85f708ea) (w 0x160420f8d8f0f2a 0x2427988af077e 0x22b4354852d13be 0x1754321803d0516))))) (q (q (q (q (w 0x1032004c017067e 0x4141bc83cb02ea 0x7e4484836f19ea 0x22013c5d5067e) (w 0x174443740098042 0xf2a004c0210012 0x860a081470206 0x1ac4337844d0025)) (q (w 0x2aec12b828b0baa 0xabc35885d5067e 0x2600480170022 0x1aa4068866f0025) (w 0xeec3d040618bb6 0x1a8c5d68c4d039e 0x7e4060802f00ae 0xcfc1a088c710ae))) (q (q (w 0x12343698240805f 0x2bc0e884590832 0x18401740c18a5e 0x5c32180110baa) (w 0xb14172402f8012 0x337c0528390819f 0x11ac2088735163a 0x2960c882ef0016)) (q (w 0x66404382a30165 0x29623780a48167 0x14bc05784190c71 0x313c20840af8c86) (w 0x2c9c5a586a316f2 0x2394177800b149a 0xd044378191015e 0x18632185d500c2)))) (q (q (q (w 0x190c20c86210f99 0x240088060815f 0x302017c017005e 0x5c3218009067e) (w 0x178c1b940618022 0x17546948cf703ea 0x7d401940c1867e 0x17a2019c33f0532)) (q (w 0x9040e780c702a6 0x19409a80330caa 0x3041e883e912ea 0xce19f868501ce) (w 0x12e429f83e50025 0x98c5f485bd02c6 0x724152808b00be 0x2bc31c85510bc6))) (q (q (w 0x22f401984c90a26 0x190c004864f00c2 0xbe0178011002e 0x24008836b0515) (w 0x27a017c017005e 0x26004802f0022 0x7ec03a811d1251 0x5c4454402f87d2)) (q (w 0xce00b85d50012 0x44013805d1151 0x24019889b002e 0xa940f183f2804f) (w 0x19dc28a850d1402 0x1aa429689df06a2 0x22a419f85d50c86 0x9c42380170022)))))))) (q (q (q (q (q (q (w 0x4400b836b0012 0x3112004c0091152 0x37e43d640278346 0x338a019c0ed023e) (w 0x2c364867501de 0x324671405d85de 0x17e0c882b718ba 0x17a030c06f1c1d)) (q (w 0x6443fb88790656 0x74415e815880bf 0x27e0c78d1c8117 0x34f2057c01106d1) (w 0x27e447840c18346 0x78425584c0818f 0x202064c64d07ce 0x1941e5840307a2))) (q (q (w 0xe440208afe8103 0x3460a58355071e 0x122c08380df0599 0xea425340f18482) (w 0x30a410486f91612 0x40e034802509fa 0x149423383fb02e5 0x41e2ab8278820b)) (q (w 0x43e4388bd505e1 0x7e41e28adf0795 0x14a45dc4135867e 0x18d42da854311be) (w 0xee444a85b9057a 0x27e42238c4f0026 0x149c26688f10a0e 0x2c9c00488e9093e)))) (q (q (q (w 0x26c26580128277 0xac406080b1072e 0x14643d182dd0346 0x4ec232847108ce) (w 0x4ee00488e9093e 0x4a087c10f11e1 0x304058809b13f2 0x23c416e81a30562)) (q (w 0x149423284710f46 0x2445587c70276 0x1814155413b800a 0xefc1c8828f1bee) (w 0xd541958e1d0782 0x3440a5826907c6 0x2c9c5bd84110046 0x39400f40d18a4e))) (q (q (w 0x54e09e80c9028f 0xa1c0f2810703dd 0x8a43328cdd14de 0x21e4125832f1a56) (w 0x41e00282b712b6 0x41c42081531c8d 0x4344fc86670026 0x13f4279849f10de)) (q (w 0x30a438186e509be 0x65c0028c270e46 0x56635b82f082a7 0x6f40e68ac90355) (w 0xf6c152808f04c6 0x2e6c2dc8b1f1406 0x13cc43781531082 0x309c3918107032e))))) (q (q (q (q (w 0x1461486e50e06 0x23e008849f09fa 0xabc0ac814f10ad 0x2104040808e82a7) (w 0x3440cb810702a6 0x1c0c39887230046 0x309c20886e50df2 0x2dec002849f1852)) (q (w 0x149c27e84f3164e 0x58e0ac8868811f 0x166c47289ad0b46 0x23e047816b8b3e) (w 0x290c0a581c714a1 0x5ce089813c82e3 0x43419a8af300fd 0x5de0cb88570f16))) (q (q (w 0x5da0bec3590155 0x1e2a0bbc19702e6 0x5dc16e83cb076a 0xe1c0b880cd02fa) (w 0x11942798009093e 0x2b400086f908e2 0x146427e8b271852 0x3c20b8c005011e)) (q (w 0xac40598a79066a 0x440cb878d05ba 0x127c08381528167 0x30a438186e509fa) (w 0x3c60028c270e46 0x199c0a6841318f9 0x67c16e83cb021a 0x2cc0ac80f1019a)))) (q (q (q (w 0x30a4056804502e2 0x13cc5938b7b000a 0x65c28c846509fa 0x23e0b5808f08e2) (w 0x9cc6f58085003d 0x5f40cc80450f5a 0x11c428c8781015a 0x13cc24f80d108ca)) (q (w 0x1cc437c8c2709fa 0x2c9c00287bf1852 0x8c08340858022 0x2dec00284110a4e) (w 0x1adc3a140d1964e 0x146405583510f8a 0x66c0a787ad01a2 0x1c8c04287af055e))) (q (q (w 0x30a461386e50e06 0x13f404787bf0992 0x2c9c002849f0c9e 0x260c60840858276) (w 0xf746e7408f8e6a 0xb5c30286090ece 0xe4c6a78495048a 0x148c047832d0296)) (q (w 0x119c39a87710822 0x23e5938b7b0a4a 0x3464ad888110f1 0x1641b282151789) (w 0x58400f8139074a 0x13c09e80cd01be 0x6a40588083010e 0x6940ac87a105ba)))))) (q (q (q (q (w 0x13e0598011055e 0x85a02cc52508ca 0x16a43dd8351077e 0xd1c6a589671832) (w 0x1ebc3c087c50d6e 0x11c426f808f00b2 0x2144df85250a46 0x16609d80050012)) (q (w 0x20e0b980c9197d 0x21636180b71bed 0xc0c042800301fd 0x1c3472686f50dce) (w 0x2e2c19586c7045a 0xd641c88389071e 0x211c15b8d41143a 0xf4402585730106))) (q (q (w 0x2db46c0842f0026 0xf2c2748425085a 0x1424f84df0cce 0x13dc27e84f31146) (w 0x27e43da810d032e 0x10c058404b9152 0xb7415880c10087 0x149c3a484650f26)) (q (w 0x65c45489f90096 0x564454404b8f6a 0x1ed4025808390be 0x22a419a816c8097) (w 0xb740d180b10212 0x137c3c980110562 0x1494291846508e2 0x4ec02c87b50096)))) (q (q (q (w 0x111c06380128097 0x126c2838a8080b3 0x1645d489b709c2 0x1e8c15881991a7a) (w 0xebc004849f11d2 0x1b40328b2701b2 0x12202cc06900de 0x40c0a180a915ce)) (q (w 0x13cc25c8ab907a2 0x3b459383af093e 0x364099806d061a 0x2144df8104810b) (w 0x4cc036806900b2 0x16600480d9164e 0x26c23a82b11469 0x3604009806512d2))) (q (q (w 0x22a427489f9084a 0x10a042c8731146 0x211a021c1991a7a 0x3345b2848b03fa) (w 0x4cc0988a9d003e 0x10c032807500f6 0x11b43c98c290562 0x27e4293846508e2)) (w 0x13f427b88a9010a 0x16445588731146 0x12c32781230992 0x858012)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,548888),(4,2089081),(5,1491011),(6,1805979735667294212),(8,163),(9,14631420108),(10,117658012811350),(11,17114644601),(12,1139536612423999633),(13,1135032457671532629),(14,1139538264443338925),(15,9798992004),(16,118757994471572),(17,1012666387638228292889223798805),(18,382835107062423557),(19,8117490733720175542417),(20,3390080791251400998552736499807778050679029765),(21,977399328921559177),(22,37936842579973),(23,127008022601863),(24,16979255381),(25,532360161645212480273008476213),(26,7932924201697455186054),(28,66527433515093),(29,1613965),(30,712789),(32,572014334193311791),(33,981899079788404872),(36,252569994295951702154945961988),(37,64984227384779846969458712),(39,7933036784534535184400),(40,544991085953605639),(41,104465886683271),(43,9298203948879618973801),(44,4381532825179496928096573678944281),(45,262471096758663081733174534164),(46,1002760751408522934170427637764),(47,2150190462954056241911740909166612),(48,19949084011750378711433225),(49,846766898892406836),(51,584377824689692690899568074804),(56,7932924198398115070086),(57,9335043393280881598518),(58,9731907719),(59,10268778631),(60,262463238002880242657853120534),(61,9731907717),(62,10268778629),(63,9334980342886097666064),(64,67103315912806467946479696),(65,10268344384),(66,64984227384779849788203040),(69,1031421082832273460),(70,1153060609606852828),(72,100615448461398),(73,139101174251680),(75,968380035038970001),(78,262471096758649562139743133716),(79,53327991832593),(80,262473514610225737154884214788),(81,16980582615),(82,17614238560736589261707130940143378449),(83,127556302192776),(84,7181353014),(85,2150163224949346994430907441913880),(86,982956431121395484359301439494),(87,17114521793),(92,118478567708927282362368006),(93,1148557007630295202),(95,2040039),(97,1044961022799355956),(98,8560329705974398378119),(103,1098981675722113076),(104,32038895664268126466719764),(107,25995041347460474903633926),(110,468418346275250181),(112,84122639949876),(113,10000425012),(115,10268876852),(116,14646962521644095184916),(117,10000310324),(124,6752080345311889596503),(125,1035927977974374454),(126,2150183033803364289939448478924825),(135,139648245416000),(136,30238247649287),(139,3173222820734921252885),(144,118210252169351),(146,1182071540700742911100902374766373612128714758),(154,1040449723704819865),(155,9445881522746920902818),(159,70126220757663846895992982),(161,66527634972742),(163,84122639941766),(164,4464566976134622248968),(165,292763115857379348),(167,968380035039101088),(170,9076838541687533265049),(171,2150098843603384418177577100935186),(172,16980123801),(173,1153061706769203362),(175,55531041890309),(177,139098489446464),(178,972865490711134354),(180,84122707042437),(183,1010197459362789708318875598880),(185,7932924198398115086472),(186,12483698850),(188,66498594793639010098217105),(189,2040041),(190,21103644596310488829342369638659825688),(194,53332153065504),(195,140750441922720),(196,1139531664957300788),(198,83572547919905),(202,12953460911),(207,968380033025605768),(208,1026938370905677910),(214,125352446599264),(215,16980222145),(216,270246217769164845),(217,126459139006569),(218,712771),(219,876631),(223,936832844864520327),(225,31435871794169838010015769),(226,1315079681447600132),(228,11611185204),(229,11611185285),(230,15369347237),(231,11074052148),(232,15369281588),(233,571987392802971655),(234,144296839413377551044330620662847837159448),(235,1040449723704950919),(237,846743257446252596),(238,572008835024666671),(239,100609676443681),(240,12282290311),(242,34088551882759),(243,4685941425712012869679),(247,1324114368627269638),(248,12282355879),(249,70124560519167617329586228),(251,139100503253044),(252,15503646887),(255,12913153249393488019533),(256,9334597494033395408960),(257,103364361756724),(258,139101174472756),(261,4538191810746502094868),(265,257522661627167861782427672585),(268,96768164659336),(269,127555161342116),(271,127554490237064),(272,20937592538597162213959809439333818386),(273,127555161325704),(274,5192923322692341409201353841360949),(275,626471412470813048267707555908),(280,139103724937437),(281,628940642424331268322118254734),(282,1139507474359156881),(284,9076667379610174193814),(286,8560320682279046381620),(287,88255274626574772458389508),(288,102266259734690),(292,851233660249554969),(295,544994935318478933),(296,84122572824711),(297,105016045478050),(298,16980582629),(300,1135032456597643284),(301,136901479833684),(302,1148557007630123060),(303,70126220505421030774784055),(304,262468981064691778736762175492),(309,38387305919405101037068309),(313,8191322743263783567505),(314,61026586763311),(315,32038895677778925147430934),(316,549493036313665555),(317,5132068673496107718014827326111780),(318,84122706968597),(319,3911124121526621863942),(320,1107986125392363572),(321,2150187976495581556580910224474151),(322,1040455773166035049),(323,84023517582450822507331602),(324,572024226576769071),(325,2064598),(328,1116972981668618360),(330,684613670793830424),(331,125906363514932),(332,1450159),(333,9445872482560169492625),(334,9445872503453977682082),(335,10201260056),(336,12953460909),(338,1450157),(339,3800475183379724541977),(340,8707732500884695056524),(343,1581233),(344,1450129),(345,16980582646),(350,1908965),(351,125906699345972),(352,139104865665144),(353,12282388532),(355,38387305941928595390128153),(359,129757741613108),(360,14351864157159685283844),(361,139654957023358),(366,10268844169),(367,16980582583),(368,1040432131049029768),(369,103365100077108),(372,968374537145335961),(373,9002857882567748780084),(374,139104932773974),(377,4685941425714630418487),(378,84122438541444),(381,12953559092),(383,252565763055637102942576877574),(384,140204713124072),(386,104465886920854),(390,382835107532316694),(391,8707750515283405938852),(393,574474002143932228149154332808),(394,11610923060),(396,33551455035463848864268334),(399,628937015646912955181301923987),(400,9076843019995104592008),(401,1026904286045216792),(402,130857387729079),(403,1121531562716307508),(408,3910984495093021786156),(409,106115557081250),(411,12685107252),(412,139100906020916),(413,144297005627724252969769744910572125880326),(415,1908967),(416,16911859736),(417,257522661737861847470404304962),(418,139102986444973),(420,15638257893),(421,963870383936438326),(422,16980090932),(427,414377898519330841),(430,1153060605781328017),(432,7932924201696649879686),(433,1035933475532513344),(435,9335151509363719110844),(441,124807187431476),(445,38386973832974677137629204),(449,9371972879436846129237),(450,262474421894980842871523950596),(452,35738289020960),(453,12953264180),(465,1139494275454263349),(467,1040432127760121943),(469,84122639843460),(471,5704802357),(472,7969961814378463568004),(473,626467786025566787825887985826),(474,118209782120595),(477,127554355863685),(481,191321466445903),(483,16710942804),(484,97926828761958441661038596),(485,10268852361),(486,138001326964788),(495,140204175974583),(496,4685936918815997894663),(501,1139531664957227170),(502,247613700076690809788850913286),(506,136900808835208),(507,17114800372),(508,140200014692484),(510,35738087759892),(516,1753184),(517,7121289985950399873177),(518,127005875372168),(519,1108005919353659542),(522,127008962560183),(523,2150158272886700134584118386360345),(524,135255434215599),(525,38387195238944507204976679),(526,31435797989182994966487072),(529,100617327681673),(531,136905708314840),(533,468429892288651341),(536,29138736037893),(537,16711876801),(539,9003056068993060839629),(540,1139535514053419196),(541,76775349870719781284741294),(542,14499438108649850052614),(544,9372063008604333727829),(546,990906280989720749),(548,136903627317395),(549,16980549684),(551,9371981942711529709673),(552,4686022491057880162372),(556,16443547700),(564,118209782014004),(572,76473782494107423305220258),(579,14351972260597132320786),(587,104465886994582),(592,1112516666678607924),(593,936843840987472014),(595,29139474259987),(596,468429892758446116),(598,2150175606767886689423385835356192),(600,138553900998757),(601,16980295776),(617,14757823148216879308818),(622,8053899348),(626,191321466445908),(627,10773348928149528936452),(628,32039965719555534293139522),(629,81922609545268),(639,9076897063189559279668),(651,16711688354),(667,139100502925364),(669,1121496923536261172),(675,1062977070777794724),(687,127008962699471),(690,314462765019847561098163421208),(696,1139514621251829812),(698,17114800357),(718,414377898989232148),(721,572024230267854903),(723,56823350899569048402034740),(725,124807187562548),(726,4706091023448653364388929567383605),(727,200118431744044),(728,124805576818740),(739,14429610036),(744,139102583783488),(749,140204712845519),(753,103915527094324),(754,8194355953691415560143200380420102),(757,125906027847732),(793,135802303840308),(795,684629065969598488),(808,495453140528382039),(812,16979329111),(813,139099228020788),(815,84122639843424),(825,16979746868),(826,14942245541958624911366),(833,382838957232504857),(836,4685972948162437439538),(837,9334737104521325355032),(843,67626743799828),(844,1153058409375522969),(845,786519),(849,138553766617157),(854,14757782581731278340102),(862,1751936540138848260),(864,1769950938648330244),(865,1787965337157812228),(868,1823994134176776196),(869,3318039),(870,1842008532686258180),(875,9076843046387410395302),(876,3350799),(877,69825498677327),(878,105015642783906),(880,69825431330863),(885,3350807),(888,88859885128368867582066694),(891,3219749),(892,3252517),(897,3252519),(899,74355948493302104738513046),(900,1769972931565568044),(901,1139532215585603648),(902,1783483730447679532),(904,1819512527466643500),(905,923326994321678470),(910,14794766178158820032578),(912,3910998007541573992492),(914,3350845),(915,441397847553171511),(916,70126220825214540153864254),(918,11990775497364351410180),(922,14942340130748496445506),(925,15052948535398095282194),(926,1139538264443338916),(928,3318097),(930,3219805),(932,53332488495121),(933,3318109),(935,262472305868968153700064837652),(936,3318111),(947,13503588686185123004494),(978,544996034964398118),(979,824242854582845526),(984,544992186538844167),(990,1035911485299957784),(1002,139104932896956),(1007,2150098844208105591415719610859524),(1019,247727118711201797),(1020,436899746759057433),(1031,1117012568181407864),(1084,32989040254996),(1090,29139205824517),(1094,138553901129833),(1098,1144039658134085701),(1106,1130504121851306078),(1126,17181450402),(1131,1108003718585311410),(1137,15053115172981817532478),(1146,139103724937380),(1151,69825297276990),(1152,382838957366747161),(1157,391843406298685460),(1167,84122774044758),(1168,15905620052),(1170,106115691282594),(1179,106115690905654),(1184,67102135271651103980306574),(1189,572024229194113079),(1197,30240126828564),(1202,16712114228),(1206,262470492037476332793191841836),(1208,262474118187664802384907116550),(1210,544991085953859592),(1221,1044962122311065775),(1233,436884902143983641),(1235,30238717452295),(1236,571992890495336480),(1237,69825498669118),(1241,30240126844950),(1243,32039670540121858879045636),(1247,17046528094),(1253,571992890495352870),(1255,972865490711019653),(1260,123314344747334449559617602),(1270,32989040255012),(1272,572010484829143110),(1273,55531511914578),(1274,141304157642816),(1276,16980336855),(1280,34088551882790),(1281,139100905914530),(1282,90719708946482),(1288,1026926276277772352),(1290,141304223498304),(1294,571992890495377446),(1298,98417364082708),(1300,1026926273861558336),(1301,4685909894469454929945),(1308,1153058409375514776),(1313,55531511914516),(1314,572013783833829438),(1315,1144040757646008425),(1317,684599925623136277),(1318,15089819494550314680345),(1321,3910998008641286946853),(1323,88255274563518880117104644),(1327,1026920776303419446),(1328,391858252256043033),(1330,29140346839060),(1331,1144039658134380649),(1332,15302434981),(1335,69826370822199),(1337,382836208453320729),(1338,923334141616988300),(1341,32946807658217446583058469),(1347,17249017982),(1348,9076770979996205498463),(1350,382835108740366361),(1357,69825297104947),(1359,4685909879624235933721),(1364,141304223694912),(1368,4685936918815998222391),(1375,4058752127208035762198),(1377,69825297080375),(1379,972895730301067411),(1381,8412580035474758303764),(1382,69825901322327),(1384,314470321470415540720478142508),(1385,468430992404308006),(1391,118209782268051),(1396,4685909891720541560857),(1402,1139516820879065248),(1403,13691822217),(1404,56631157776406),(1407,15089914069593136472110),(1410,56630687973398),(1412,1787965337627672585),(1422,123615801299356177861386248),(1427,53332018831392),(1430,1139516821281816738),(1431,1026920778719633462),(1434,2150175606465360032561457183252505),(1438,35735805788177),(1441,472924695621173257),(1442,125352446599252),(1445,138553766912105),(1457,123314344747336099095494722),(1458,14647012062339038109700),(1464,25994340335139282386731012),(1467,34088551653395),(1468,53332421550148),(1469,572010485097603104),(1475,139103657705574),(1477,69822679752751),(1483,1135032456127856660),(1485,968379483134885942),(1486,4021795574921199894572),(1491,1148557009174118615),(1497,468430992672219143),(1499,50583239565331),(1500,468430992672809039),(1501,139102583701558),(1506,141299458506806),(1512,69825297129531),(1514,17248010304),(1516,454892702778163205),(1519,572024229395554336),(1522,468427692124020744),(1523,468430992672677956),(1526,468430990793498671),(1546,76473561164703735578198178),(1548,1153027620231151761),(1552,423386199433338905),(1555,122408425186410819356295234),(1556,119688342092277903713206338),(1557,121506840191070),(1563,53332622442513),(1574,468427692124086289),(1575,468427692862636064),(1584,144296838723706290810476723457673614475268),(1586,56630687506451),(1593,454914145603756037),(1596,53332622385169),(1609,9335178535360133562461),(1611,74357424381469331744276614),(1646,33539064520742),(1649,436884899660742676),(1677,571992890830938160),(1680,9076770979996205965462),(1683,571992890830938144),(1694,923334691372802184),(1696,571992890495352854),(1705,544991085618315332),(1751,53332622811168),(1756,30830043577577798159613956),(1760,554003234286264358),(1771,32038674285319895036256262),(1778,1139532215585275928),(1787,88255274473445787856699396),(1797,391847256133115929),(1806,14905446628856040955950),(1816,13691822229),(1818,549712177088217122676359151752),(1821,7896134314484615553175),(1829,4685909891719199383577),(1830,32040297616812779986280454),(1835,572008833883758630),(1837,454910295165779973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4cc00f80cd0769 0x19403a807b108e 0x27e433180431296 0x2445588a909d2) (w 0x148c6d788731146 0x21e158852508ca 0x5e445486b706b9 0x137c043885f034e)) (q (w 0x148c23284670f26 0x164042852518f2 0x193c02581230992 0xac4021404b8022) (w 0x11d4009405985ba 0x10e1588d3d0086 0xb74478808593f2 0x1f1c0c581930f46))) (q (q (w 0x243e3810f0012 0x215c039878a810f 0x5a41d5817280e7 0x25c443c408f85ba) (w 0x1a5408b833b04ea 0x159450e8359009a 0x1365e882b71a82 0x48418482cb00e1)) (q (w 0x23c3cd40718c9a 0x862047c1f903c2 0x2b7c1e58173140a 0x5d41218ad1011e) (w 0xddc36e8a9b0d2a 0x434039807106a2 0x138c4df8bd1009a 0x127c26f851b09c2)))) (q (q (q (w 0x64c002818b0012 0x8cc71a40b18022 0x1fc03982dd0136 0x7a039c8570f16) (w 0x37c072827f008a 0x144403940b3819a 0x1ce086885700fe 0x1cc0b9802b0281)) (q (w 0x127c0be810d0166 0x64c1c3818b0012 0x166c2d180a880ff 0x1b6c03f40b78b3e) (w 0x1fe24f80b70162 0x100c00f83d1158d 0x10c032807500f6 0x146c02687ad0163))) (q (q (w 0x127c05b818b0a3e 0x1fc3e289f9031a 0x4fc1dc8444809b 0xcfc0fc840108ee) (w 0x325c1e88de50026 0x7c2458ac71a42 0x10c032807500f6 0x5f43d680330c9a)) (q (w 0x1f144fc804d0db6 0x2dc03f84c9031a 0x21c0c5849f0c9e 0x51a019c0110096) (w 0x92c197404d81be 0x1c94011887912b6 0xd7c13a869480ff 0x11e447f8aca8183))))) (q (q (q (q (w 0x1c4452835106fa 0x44086886f1082 0xabc0a78bc4818f 0xffa064c011119a) (w 0x8c24a835111c6 0x32442080c700e2 0x21c002818b021a 0x146c28f84df0066)) (q (w 0x26ca011c4e30096 0xf5c6dc800d0d5a 0x36c24a83ff07aa 0x2d8c06080d101a6) (w 0x26fc0118ac300fe 0x2424f851f0a36 0xcc0258087000a 0x8e0408172801b))) (q (q (w 0xf44065861f0981 0xf2c201848b029a 0x21040cf810d00ca 0x62c279851d0046) (w 0x1194238804e8047 0x2cc011804f8a42 0x21c36d849f0152 0x5341e5813c8047)) (q (w 0x2ac1a8810d0306 0x2cc0c5849f09e6 0x8c043804f0db6 0x8c0b188e48047) (w 0x36019804b001a 0xa840ca811f0471 0x1eb4326836d0736 0x4a011c7af0316)))) (q (q (q (w 0x111c0b38151035e 0x1fc0688b63019a 0xd1c0118ac30182 0x137c28f851b0f8a) (w 0x1ebc3df80050316 0x1fe1a387c4809f 0xd441d086b70f89 0x1b6c3df818b0156)) (q (w 0x13c03f8023055e 0x21c019800d0f5e 0x1c2006c04b093e 0xb4360402386da) (w 0xa1c08b86e3093a 0x2edc15b800503ca 0x1e8c04b88588067 0x147c058404f90e2))) (q (q (w 0x103c0c7878d0316 0x6445cd88410c9a 0x290c12580fc80ff 0x20636d83570b3a) (w 0x2a41d780d900fe 0x6440c7804f093e 0x89203fc0090316 0xabc0a78857178a)) (q (w 0x340c8812309be 0x1fc040804b0316 0x2424f80a9009e 0x12c0c781910316) (w 0x193c09184c901b2 0x282027c00d075e 0x4a420283c1077e 0xadc0c8851f04ee)))))) (q (q (q (q (q (w 0xfb203fca731202 0xebc5db849d1486 0x146c4df807e8103 0x29cc088824b0102) (w 0x12c004804f1202 0x212006c00d01b2 0x1e4c454804f85ba 0x1fe3da818b0326)) (q (w 0x88a040c0830f69 0x1fc0404083839a 0x24a03fc00d0096 0x217c45480818022) (w 0x62c006807f0322 0x7c4596400d8096 0x1a3c10586948097 0x299c324815480ff))) (q (q (w 0x2452388590f8e 0x21e1d98012810b 0x157c29789f90832 0x2cbc07d88570c92) (w 0x24e00884df0af2 0xc840b981e10099 0x122c18f40978c9a 0xdf403b83cb009a)) (q (w 0x4340498071012e 0x342bc8009032e 0x5cc0228360809b 0x30a4039808f015a) (w 0x15fc59387490166 0x127c05483870012 0x148c27e810d032e 0x2140028387009a)))) (q (q (q (w 0x3794043404d801a 0x14bc4c5840f00ae 0x193408f81f90abe 0x13243d687bd0646) (w 0x342bc864f009a 0x5541b1404d8022 0x151a02bc64d1422 0x16dc0e682a90076)) (q (w 0x14bc20c83330816 0x210415786490077 0x442bc8b2f01f6 0x15c0d2802280ef) (w 0x21600680770226 0x7e420680350435 0xdb43de8121055e 0x13404287af0f5a))) (q (q (w 0x1ca026c00d0af2 0xac1d84073870e 0x434039809700fa 0x62c2bc80090326) (w 0x44c011805680e7 0x62c006807300ee 0x743e24023809a 0x14bc0fc811f027e)) (q (w 0x1eb43de83230022 0x8e00685790046 0x16cc00e84191829 0x14bc026c2310c6a) (w 0x2cbc07d88570c92 0x305202bc0110af2 0x18d42d98073803a 0x2dc42408b4280ef))))) (q (q (q (q (w 0x4b40998047004a 0x127c0068191075e 0x32012c02301b2 0x7e4189404780ae) (w 0x442bc8a1106c6 0x8e4157808280af 0xc840fc81f10366 0x4cc076806500ae)) (q (w 0x20e06c8579025a 0xbc437803511e9 0x2e6c3c681f900ae 0x20c0c78a1106c6) (w 0xabc0a740578c9a 0x1934041818b00ae 0x340118025008e 0x14bc02688f08047))) (q (q (w 0x245238a670c92 0x96008800d0af2 0x18d42d983670e79 0x11e2bc81b3111a) (w 0x9c41c8851b00fd 0x11c2a78e4d1716 0x6f412583290656 0x45c2b284df10f2)) (q (w 0xd6450e81e50066 0x3424f8025016e 0x160452b40258046 0x1fdc079805d0df6) (w 0x9406c819119c6 0x1da012c023001a 0x157c43780110e16 0xd8c29786490832)))) (q (q (q (w 0x3401285791422 0x1ef40ac888c808f 0x56401d8b4a809b 0xee00882af0af2) (w 0xc8c3e286b70539 0x13432480110076 0x23c201dc00d008e 0x6f45238a6711ea)) (q (w 0x1c82023c2b7151a 0x180c4df8ac30512 0x1fdc24e849b0a36 0x2a3412580d9005a) (w 0x122026c901056e 0x1604177800b0afe 0x9401d8047009a 0x8e011800d0012))) (q (q (w 0x2484118863500e5 0x1064008852f1152 0x160445086490a5e 0x15e40118b450afe) (w 0x29d4009400d801a 0x9cc0bf851102ba 0x280c1a7837d0132 0x444fc8199023e)) (q (w 0x128c28889408047 0x66408f84750136 0x6fc38940258022 0x4c0448477004e) (w 0x444fc80250046 0x8c27780128047 0xb6a011c9f9004a 0x592013c2d914a6))))))) (q (q (q (q (q (q (w 0x65c08684c30892 0x11e5268b628077 0x664021404989fa 0x55a02bc065009b) (w 0x77202ec32d0322 0x174023807789fa 0x3641fe82b70d06 0x6441ac830d01de)) (q (w 0x1de1ac807680bb 0x28c44788e100b9 0x25b4233816e80bb 0x21e419683fd15fe) (w 0x1e7c14783908107 0x2d41e58043010b 0x10e3e1819701fe 0xcfc2d9852f00e5))) (q (q (w 0x27e402140738022 0xbdc1ac849f03a6 0x2d8c3758359056e 0x223c470808300ee) (w 0x17427084e30146 0x349c16a85648087 0x10e02e849f0086 0x62c0c9804f0f3d)) (q (w 0x1743e18043009f 0x4dc40740438146 0x23bc35485db13f2 0x4405188550086) (w 0x4cc02b879e8087 0x36402bc9f9167a 0x65c038405d8146 0x21203bc11306a2)))) (q (q (q (w 0x4d2011c0770046 0x2bfc1c740838022 0x172c34a408591c2 0x8c042408789fa) (w 0x20c46d808716c6 0x10c05d88ef00ee 0x44051888f11c2 0x8e051805d0f86)) (q (w 0x10e0c8804f0f85 0x1e7a011c0a30046 0x13e232847100b2 0x18842ef84370025) (w 0x1e7a02cc5ff0bee 0x8c453405d986e 0x1de47680238146 0xfda042c03b0f89))) (q (q (w 0x14e2044c8f107be 0x22145b287630b5e 0x224c46986a30a56 0x7341878546811f) (w 0xc32049c2a50b6e 0x24c469857d011e 0x23740c8817b0652 0x240412188a9017e)) (q (w 0x23c4044885702b6 0x4454388a909c6 0x22434c87c48113 0xfd2044c17b150e) (w 0x90409981cb00ca 0xb2c16481f1003e 0xd440908309060a 0x23e00881910c7e))))) (q (q (q (q (w 0x25e00886dd0e0d 0x99404b80930035 0xca41968b9d12da 0x23c1c7808707fa) (w 0x5ec31f8857023e 0x2fc46e88e51126 0x6e45480d90322 0x6c1ac8087008d)) (q (w 0x64445484e109c6 0x2fc46e88e51126 0x8c03b80850112 0x9440b4801e8037) (w 0x661a780188047 0x11e00d80a3118d 0x231203bc075003d 0x145a00dc01b008e))) (q (q (w 0x145c43740478022 0x216008801b0146 0x16604685b300b1 0xe82044c497012d) (w 0x172046c19b06e2 0x2341f5405d831e 0x2361578011068e 0x21443684df1552)) (q (w 0x44466401b8036 0x21400d88ec811f 0x2161e080dc8037 0xdb4182804b0739) (w 0x202025c011023e 0x26647680818336 0x23b406c819100ad 0x264462886d114e)))) (q (q (q (w 0x103c00940578f86 0x902012c64d004a 0x4449240998022 0x2860088a028137) (w 0xcca054c0110bc5 0x442b840ab8022 0x2c6008825c815b 0x102a059c01115e9)) (q (w 0x4436e40b58022 0x306008829a8177 0x94a063c011027d 0x440ba40c98022) (w 0x4600881f28197 0x5140a080df0795 0x15c0ac88ec81a3 0x13c29340d390da))) (q (q (w 0x34c00d804313f2 0x10e46288ed00ae 0x17542898ba711d9 0x15e06c8258809f) (w 0x34e44e8a4b1485 0x2bda06dc25b108d 0x73411185470876 0x37611782a50b6e)) (q (w 0x10c051804710dd 0x237419487d481bf 0x3c605f88df1a4e 0x3ee4808a9f1155) (w 0x26ac0438a4d13b1 0x23c447283590ff2 0xbbc00581911152 0x3c407d83290faa)))))) (q (q (q (q (q (w 0x47c04440f18322 0x215c044c0dd0176 0x28c2c7863f017e 0xacc46340dd81e2) (w 0x379206ec63f01ba 0x1640c685ff08ea 0xca40508d270532 0x27e435987d50b66)) (q (w 0x166318858f0f8a 0x1f1c02c80890f59 0x163c31f80bf01ba 0x28c02b88a880b3) (w 0x1f1202cc05900af 0x6c02c80898146 0x15a02cc0df0086 0x6c02180590aea))) (q (q (w 0x10c01d80430112 0xee02e879e8037 0x132021c07b003d 0xee01d80578522) (w 0xc8202cc1f9018d 0xcfc0fc830b0846 0xb04476405d8c96 0x78418240898036)) (q (w 0x5600a87b68143 0x82063c2ed1171 0x45400f4021832e 0x3761fc811b07f2) (w 0x10ca06dc0db0f69 0x1acc4fa40df898e 0x3ee023808881e3 0x224091817b1471)))) (q (q (q (w 0x1ec03b40ff8036 0x1ee07d885e80ef 0x3fc359801b0515 0x9c42b040fb8112) (w 0x40e1e3808881ff 0x1ec4558ab101b5 0x6c07d80150206 0xc04145407b8112)) (q (w 0x22403d801b02f6 0x5203dc01b0812 0x1ec00d80fb007a 0x8a40f78cdc802b) (w 0x1c7c360832f0e02 0x2c13b82d101de 0x2f6400dc24b05de 0x1ee15b811105b6))) (q (q (w 0x2372044c00d0029 0x40421840db970e 0xebc43940ef8006 0x1a403687de81f7) (w 0x7c418341038266 0x49c39683c8820b 0x231c47a88bc820f 0x4cc00d818f17b2)) (q (w 0x44443c82b700de 0x6e59e895b037a 0x4263c682c70f2d 0x280466e835f0e41) (w 0xac410d81e31396 0x92c0de801b0212 0xcfc15b887912b6 0x22fc00688b08213))))) (q (q (q (q (w 0x3444d410f802a 0x1e52088c015113a 0x45600a8797001a 0x1ec45c88f5115d) (w 0xd1203dc015001a 0x22f404d80d309be 0x231c50a88f51832 0x364087838700f6)) (q (w 0x45408483290222 0x2404539801b037a 0x6e087811101b2 0x6c425800d1091) (w 0x3445d401b802a 0x1ee00a80091192 0x18a40eb401b8036 0x29c10d8035018a))) (q (q (w 0xd60fc833f055e 0x6f417082a500b1 0x1b40768b71094e 0x4cc096806500d2) (w 0x1112053c33f05de 0x8d4277847714d2 0x47c02c80250032 0x2cf408a82b1067e)) (q (w 0xd406c88c710c6 0x13240878111001a 0x6600a801b0c9e 0x62c0c880b310c1) (w 0x22e408880d9014e 0x64456887701b6 0x3446040198036 0x5400c801b9166)))) (q (q (q (w 0x9600488aa8033 0xa2a01ac00911e1 0x6600c849f0746 0x22aa02cc0091191) (w 0x29e00a8009007a 0x70c36d824301f9 0xe8408884df0136 0xd1c157819b011a)) (q (w 0x22445c88610d6e 0x2c00a80190afe 0x36404e408985de 0x137c088844706a2) (w 0xd1c04680130742 0xabc0cd89f9035e 0x231c4568a1510c6 0x3043ca40138112))) (q (q (w 0x22e41a5809f0d6e 0x15fc088800d01b2 0x2182044c0150032 0x4c00a8089001a) (w 0x212c157804a8113 0x231c4568a1510c6 0x5400d80130112 0x364088401380f6)) (q (w 0x11cc0ff807e8037 0x101420083d50ab6 0x1d440748b09005a 0x17c3868c610e82) (w 0x2ddc125832b1c3a 0x256c43c8a1d0016 0xbbc15b81e706b2 0x5459e80b70afe)))))))) (q (q (q (q (q (q (q (w 0x1e9434489a2805b 0x1c5c6fb82930a56 0x1c343848dd70df2 0xd6c4d1404b802a) (w 0x2f402540418082 0x40c5b8832b0576 0x4b40168b3d016e 0x4cc03680690296)) (q (w 0x542bf80410322 0x8fc5d9404181f6 0x4bc08080010f62 0x1be400a857f1612) (w 0xe1427280d28003 0x1c15d8df70de2 0x1be438180010006 0x1c4438686cb0e96))) (q (q (w 0x5400980190afe 0x3bc0698df68003 0x1bdc3a286eb09ca 0x1d3c0f487550eb6) (w 0x198c6e08bb90a06 0x1a4430286010c06 0x15fc2e686e10d2a 0x6405b8041005a)) (q (w 0x2dc00080150026 0x4c1fe8041005a 0x193446b40018032 0x22b416c82b51096) (w 0xcb4532838d06a2 0x4c020802d0002 0x1ec00d80fb0032 0x182c13680268003)))) (q (q (q (w 0x13ec4f88ad3148a 0x541ec81430afe 0x172c09240038d36 0x13ec1f0865115f2) (w 0xf640a18c650afe 0xc34d8015159a 0x28ac0c284ac8007 0x215a003c4fb0322)) (q (w 0x1c34d40139776 0xc566857f0072 0xe00a83d90286 0x182429586fb09cd) (w 0x3d403682130d92 0x15fc485812d0266 0x21e2003c01518ca 0xadc07b895b04ee))) (q (q (w 0x217c49b81868037 0x15fc01c8bd50036 0xc00a83d90286 0x1c0c880070316) (w 0x2ee411040078d36 0x2be455f8bed0906 0x3dc70582a714c2 0x5463283d90afe)) (q (w 0x114c07f82208037 0x2c1455f86070906 0x31941ec857f15f2 0x10f405c4027802a) (w 0x6c01380f5020e 0xf64001800701aa 0x6d400a857f0072 0x1ee2000c0190002))))) (q (q (q (q (w 0x5400087b7001a 0xcb40d88d1a8007 0xc34587c4800f 0x243e340198002) (w 0x15fc14a80028037 0x600080150032 0xe1ac82831439 0x1ca200cc00911a9)) (q (w 0x28742d681e309e6 0x6dc459402786b2 0x10600482d2805b 0x682025c119003d) (w 0x6cc00080150106 0x38ec02e405f802a 0xc9420a815508b6 0x17c45f80010c96))) (q (q (w 0x1b60d6801480bf 0x27b419482310d01 0x23d404c81bd0cda 0x106431a85b3003a) (w 0x1024324884b118e 0x1b402f85790a5e 0x42c02e401d917e 0x126c130879680bb)) (q (w 0x230408b89f9009a 0x57c032842b03ca 0x4441df84011aa6 0xd6401388c707a2) (w 0x212c00e8059067e 0x5400088bf0106 0x9e0ac88c6803b 0x102445e801d10c6)))) (q (q (q (w 0x1f44e7401d8002 0x17e00080d10f4e 0x18d436b823100e5 0xd2450e88c703c6) (w 0x55442580590a5e 0x420488bf0c92 0x2d2036c015003a 0x106415780ab0126)) (q (w 0x22fc324852f0692 0x1b4431801d0812 0x1b634d801d8002 0x22ba039c33f04bd) (w 0xc47a82890d2e 0x35c2b283fd037a 0x1c12f81e50222 0xb42e882d306b2))) (q (q (w 0x4091833f0516 0x542a7806d0012 0x542a7806d001a 0x84072891e8007) (w 0x564145400781a2 0x2001c0030002 0x340014007800e 0xe00a854f00da)) (q (w 0xc000805d0025 0x542a7806d001a 0x8627d82f28007 0x82016c4411155) (w 0x36c00986590afe 0x193c01680150516 0x5e00a8003002e 0x3e2010c41b1cad)))))) (q (q (q (q (q (w 0x29c00b802d8afe 0x12cc00a800301b6 0x131400340038516 0x4001864f032e) (w 0x540068003802a 0xcc1e1874e800f 0x1d2c24082790cc6 0x14ac72d85e50d92)) (q (w 0x79444e811703aa 0x1415b835903ce 0x1c00e80010246 0x212c001849f016e) (w 0x1640038863000e 0x72002c007002a 0x127c00a80070afe 0x2002c0050006))) (q (q (w 0x160028007004e 0x7841748a250431 0x44c0b9827d0cbe 0x40018005032e) (w 0xc0158000801b 0xa940064015800a 0x1c402f80bb002a 0x40028113032e)) (q (w 0x6001849f000e 0x86c10f80c900a5 0x324c033400383c2 0x18841a6800108b2) (w 0x4002c5b30e7a 0x7c0708636800f 0xce401f82990022 0xb3c2d585b1015a)))) (q (q (q (w 0xaf40e885b30e7a 0x3600083410002 0x92200ac0010681 0x5e00488ab06b2) (w 0x7617584391c61 0x1cf41678629002e 0x116429888a91242 0x5e00082bd03a2)) (q (w 0x1942938b1d16c5 0x78c2fe808b08ca 0x29bc66e8bdf0b92 0x91c35d8331062e) (w 0xe3c003828d1716 0x241ac89a9016e 0xaf40e88191070e 0x12003c001002e))) (q (q (w 0x1600082bd03a2 0x2400b800711e2 0x211c0028856800f 0x1e006800b000e) (w 0x5e0048e4b1155 0x5c0188ae911e1 0x9ac1bd40178012 0x5c423885110b2)) (q (w 0x1e00680070012 0x1c6458e806b0525 0x30a46138b630d86 0xcc418b8ac317be) (w 0x36000824709c6 0x29433a87190525 0x148c29384fd00b6 0x2e2c12380f3001a))))) (q (q (q (q (w 0x2dec03c838f16ee 0x6441ac80b71352 0x417d8062801b 0xabc10d822300aa) (w 0x217c00081d1057a 0x16ac061809a802f 0xabc17d819b0736 0x415e81d110de)) (q (w 0x1e0038017000a 0x7200bcb7b082d 0xd3439e82cf0c52 0x74415e88ed0b66) (w 0x1e003800108b2 0x1c00082550681 0x419b80ce803b 0x3ac01b823c804f))) (q (q (w 0x32c0088223003e 0x74422c85c7004e 0x128421384c70002 0x1c091858f03a2) (w 0x31a003c01d0002 0x418a4011807a 0x9e00082e2803b 0x2592015c0010389)) (q (w 0x422540318002 0xde00082c28067 0xd3201fc0010409 0x427f40538002) (w 0x16e000853680ab 0x14ea02ec0010151 0x4140405f8002 0x19e00085b080c7)))) (q (q (q (w 0x169a035c0010b8d 0x4058406d8002 0x1ee000833080e3 0x17aa03ec00105f5) (w 0x4319407f8002 0x226000865a8107 0xc9a045c0010ce5 0x4275408d8002)) (q (w 0x26600081888127 0x39a04ec00101c5 0x4075409f8002 0x29e00081d0814b) (w 0x76a054c0010715 0x41b940ab8002 0x2c600083cc815b 0x77a05ac001039d))) (q (q (w 0x40e440b98002 0x30600082be817b 0x80a061c001052d 0x40fb40c58002) (w 0x600084688193 0x231c00380051139 0x29400f4005800e 0x11ec54488fe800f)) (q (w 0xa2c00882c08197 0x9601288a6819f 0x7a068c01b0f85 0x30c01b807f013a) (w 0x29c15e8003000a 0x33a001c0050182 0x132002c28b0082 0x25403a818102a2))))))) (q (q (q (q (q (q (w 0x4f2020c199023a 0x65c05a807585ea 0x434044806b013e 0x226c3da88a900ff) (w 0x1b34014871c812b 0x1cec26987150db2 0xb1a014c191090e 0x2f7c01487270a56)) (q (w 0x91c03d86651586 0x2ddc5c589ab01e6 0xd644d18079071e 0x2c44f88a3108e) (w 0x217c00180950322 0x24c0134029913a 0xd441c780bd0652 0x40318309012e))) (q (q (w 0x193405c8037023e 0xa642f889b0052 0xd0c03d831914dd 0xe245938c4f1716) (w 0xd644d58391071e 0x1fc00a4063877e 0x63403b804c80f3 0x544fc806300ef)) (q (w 0x2c03c87bb00d6 0x18e0018029016e 0x18c3d6807f10ad 0x18c03c832280c7) (w 0x137c13d40638006 0x22403680b1037a 0x1fe019809f00a6 0x18e03180790f71)))) (q (q (q (w 0x132044c4e30839 0x213c4fc802f0086 0x2c9c3c5834310ae 0x1ac52f8b2f189a) (w 0x6440068b7b109a 0xbfa021c0030016 0x52466e8a6f0ab6 0x18403d89750266)) (q (w 0xe3c1c489a71716 0x2dc1ac8b771352 0x27e40918077077e 0x22f442588c700d6) (w 0xa4031800b0086 0xca403640438006 0x1e7c0328be4809b 0x27c0cb8023027a))) (q (q (w 0x43446883bf00d6 0x7a011c0030f86 0x22c06280ad050a 0x1f0c00a809f00a6) (w 0xc468857d11b6 0x10c46280290046 0x15e02b879e8047 0x12403589f90075)) (q (w 0xee0c888e111da 0x23b44fc874900ad 0x2154005803b00d6 0xa40218023118a) (w 0x28a403f80148047 0xc3d788651422 0x1dc411387668077 0x1cd41a1803300a6))))) (q (q (q (q (w 0x148c62784df10de 0x21944318869164e 0xec43640438006 0x2b2a01dc0230052) (w 0x4ac0348451136e 0x14c0428405044e 0x21bc271851f0066 0x218c434886509be)) (q (w 0x29ea019c0031452 0x148412784a90db6 0x2de450880430066 0xc43288631452) (w 0x138c28d80168067 0x14417c401789fa 0x120437a82d10d7a 0x27cc126802b0c16))) (q (q (w 0x5c639824f0952 0x218c01d8a110066 0x2194420886910da 0xc014800b0046) (w 0x7c00e80ba802f 0xdc08f806b0612 0x5c011c0010c9a 0x22c02d801e802f)) (q (w 0x31448f80748057 0xa2c04f80530116 0x3400b87b7032e 0x218401488ad10ee) (w 0x244050400d802e 0x32402d802b0176 0x5c00688490516 0x66c04d839a801b)))) (q (q (q (w 0x204454401780fa 0x32c5cb4029801a 0x20c00f80cd023a 0x2f400e8351004e) (w 0x1ac15780170736 0x2a4264807d0336 0x3401480810006 0x1e04e8006802f)) (q (w 0x5c04786b70515 0x2d41dd400d801a 0x234a00bc041003e 0x21c59a401d8006) (w 0x148c43788dd11ca 0x21ba014c2ef0016 0x2fc454802906b2 0x6444374029801a))) (q (q (w 0x12a014c0150052 0x1c02f8055016a 0x631f80310002 0x34000802910ad) (w 0x21bc4728b348053 0xd64026838e8057 0x22a400e83bf01e2 0x5ec018863f0cae)) (q (w 0x22a400e802b0962 0x4005802909fa 0x7600680bf002a 0x63c3c6806b002d) (w 0x7442b40178322 0x401484f3002e 0x6006817b002a 0x400bc0c70019)))))) (q (q (q (q (q (w 0x28c1764001918e 0x232000c00d0002 0x34000863f02f6 0xd640104001802e) (w 0x427d849f0ba2 0x308442f400d802a 0x427d800d1c96 0x22841ac8072801b)) (q (w 0x34000849f0ba2 0x36000803d002a 0x3401e8e4b10bd 0xe9c06d400d8002) (w 0x13ec24f8013005a 0x5624f82c08027 0x3400988ed0002 0xb7c42340138002))) (q (q (w 0x127c008800d0516 0x802006c0130002 0xe1c07b80ab15f2 0x127c145803f007a) (w 0x2cc61580988027 0xa7c4538013108e 0x13ec24f803d0516 0x4e000800d0152)) (q (w 0x4c054849f01bd 0x434d8001001a 0xc00c88d08003 0x400d400d8002) (w 0x9403c80048027 0x105a00bc00101a2 0x1640c8808916f2 0x2164474889517ce)))) (q (q (q (w 0x2c2bd80250012 0x400b800d0a56 0x1c445b400b8006 0x400588ed11de) (w 0x2e00588ed002a 0x191c01b837f0209 0xe401188ba801b 0x153c0128009089e)) (q (w 0x5600180010016 0x1e003805d004d 0x2c00a80dd11dd 0x2d400340178002) (w 0x23bc0068017001e 0x2e000800b002a 0x2cf40a482ff12e9 0x11401787a300de))) (q (q (w 0x237c44a806b003e 0x9446a88bb0016 0x92006c0030002 0x225403f40158002) (w 0x4c46a801514ce 0x447880030002 0x1c03384188027 0x3400780b5014a)) (q (w 0x237c45d86490026 0xe0a003c0010016 0x1c01280030002 0x22da001c0090002) (w 0x2c46d88ef009e 0x12003c0030002 0xc00384dd093e 0x22aa001c0010016))))) (q (q (w 0xc01883f70002 0x18fc15988f0800b 0x400180050022 0xe001803107ee) (w 0xc43880810069 0x1600088ef0002 0x2400180af10d9 0x5400480cf000a)) (q (w 0xfdc4384005800a 0x400180050062 0x5008e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h112 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4014 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,Z982,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2923 57)⟩,⟨⟨(R Z191 u100 100),Z4088,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1166 85),(R u57 Z2074 57),Z3209⟩,⟨(R Z538 u15 15),Z1384,Z2399,Z3500⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),(R u36 Z2661 36),Z3895⟩⟩,⟨⟨⟨Z35,(R (R Z4032 u20 20) u62 62),Z35,Z35⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨(R Z349 u69 69),(R Z4117 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1219,Z2188,Z3261⟩,⟨Z558,(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u79 Z811 79),Z1656,(R u101 (R u85 Z2736 85) 101),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u121 Z3029 121)⟩,⟨⟨(R u65 Z434 65),(R Z4135 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,Z2222,Z3319⟩,⟨(R Z614 u92 92),Z1539,(R (R Z2567 u58 58) u178 178),Z3694⟩,⟨Z901,(R u36 Z1727 36),Z2797,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3105⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,Z1331,Z2330,Z3422⟩,⟨(R u78 Z714 78),(R Z1574 u15 15),(R (R Z2618 u59 59) u179 179),Z3810⟩,⟨Z934,Z1785,Z2849,(R Z3995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4018 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1016,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z288 78),Z4092,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3226⟩,⟨(R u79 Z543 79),(R Z1390 u92 92),Z2420,Z3517⟩,⟨(R u79 Z776 79),Z1609,(R u120 Z2678 120),Z3901⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨(R Z377 u136 136),(R (R Z4122 u62 62) u106 106),(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3292 120)⟩,⟨Z570,Z1500,Z2488,Z3612⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),Z2753,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z449 65),(R Z4140 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3325⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2591,Z3742⟩,⟨Z920,Z1737,Z2806,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4073,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1131 21),(R u36 Z2018 36),(R u121 Z3132 121)⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,(R Z1338 u92 92),(R (R Z2354 u14 14) u62 62),Z3428⟩,⟨(R u78 Z721 78),Z1583,Z2636,Z3820⟩,⟨Z955,Z1811,(R u120 Z2887 120),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4023 u20 20) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1027,(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121)⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1196,Z2124,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1447,(R u79 Z2426 79),Z3524⟩,⟨Z796,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4041 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u37 Z1914 37),(R u121 Z2974 121)⟩,⟨⟨Z404,Z4126,Z404,Z404⟩,(R u120 Z1227 120),Z2205,(R u120 Z3299 120)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1525 u14 14) u62 62),Z2541,Z3645⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2778 u62 62),Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u37 Z1970 37),Z3084⟩,⟨⟨Z463,Z4145,Z463,Z463⟩,Z1288,(R u37 Z2284 37),Z3351⟩,⟨(R u79 (R u78 Z648 78) 79),Z1553,Z2600,Z3747⟩,⟨Z924,Z1765,(R Z2829 u56 56),Z3985⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4078,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u21 Z1142 21),(R u36 Z2029 36),(R u121 Z3144 121)⟩,⟨⟨Z516,(R Z4167 u62 62),Z516,Z516⟩,Z1353,(R (R Z2376 u106 106) u112 112),Z3449⟩,⟨(R u79 Z757 79),(R u79 Z1587 79),Z2643,Z3824⟩,⟨Z967,(R u36 Z1819 36),(R u120 Z2898 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4027 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z334 79),Z4102,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3241⟩,⟨Z554,(R u21 Z1461 21),Z2437,Z3550⟩,⟨(R u79 (R u78 Z805 78) 79),Z1647,(R u37 (R u21 Z2710 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z414 1),(R Z4131 u62 62),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),Z2218,(R u120 Z3308 120)⟩,⟨Z600,Z1533,(R (R Z2562 u58 58) u178 178),Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u120 Z2793 120),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R Z3101 u92 92)⟩,⟨⟨Z475,Z4149,Z475,Z475⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3390⟩,⟨(R u78 Z702 78),Z1560,Z2610,Z3756⟩,⟨Z928,(R u36 Z1773 36),(R u120 Z2839 120),Z3989⟩⟩,⟨⟨⟨Z178,Z4084,Z178,Z178⟩,(R u85 Z1156 85),(R (R Z2059 u100 100) u112 112),Z3205⟩,⟨Z528,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,Z3491⟩,⟨(R u79 Z764 79),Z1592,Z2647,Z3868⟩,⟨Z971,(R u36 Z1828 36),(R u120 Z2908 120),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,Z983,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z284 78),Z4089,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1167 85),(R u57 Z2076 57),Z3210⟩,⟨(R u79 Z539 79),Z1387,(R Z2404 u15 15),Z3501⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R u120 Z2674 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4033 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z353,(R Z4118 u106 106),Z353,Z353⟩,Z1220,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨Z565,(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3603⟩,⟨(R u78 Z814 78),(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),Z3917⟩⟩,⟨⟨⟨Z87,Z4051,Z87,Z87⟩,Z1076,(R u101 Z1941 101),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z437 65),(R Z4136 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),Z2259,Z3321⟩,⟨(R Z615 u92 92),(R u78 Z1540 78),Z2588,Z3697⟩,⟨Z903,(R u36 Z1728 36),Z2798,Z3937⟩⟩,⟨⟨⟨Z139,(R Z4070 u112 112),Z139,Z139⟩,Z1128,Z2009,(R u57 Z3117 57)⟩,⟨⟨(R u78 Z491 78),Z4157,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1335 u92 92),Z2340,Z3424⟩,⟨(R u78 Z718 78),(R Z1577 u15 15),(R (R Z2619 u59 59) u179 179),Z3813⟩,⟨Z936,Z1791,Z2850,(R Z3996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4019 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1021,(R u37 Z1878 37),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z290 78),Z4093,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3227⟩,⟨(R u79 Z544 79),(R Z1391 u92 92),(R u79 Z2421 79),Z3519⟩,⟨Z777,Z1614,(R u120 Z2680 120),Z3902⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4037,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨⟨Z400,(R Z4123 u106 106),Z400,Z400⟩,(R u120 Z1224 120),Z2200,Z3294⟩,⟨Z576,Z1501,(R u57 Z2490 57),Z3613⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R (R Z2774 u56 56) u62 62),Z3923⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4056 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z3040 121)⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R u121 Z1277 121),Z2276,Z3326⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1544,Z2592,Z3743⟩,⟨Z921,Z1757,Z2823,(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z152,Z4074,Z152,Z152⟩,(R u21 Z1133 21),Z2020,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z502 78),Z4161,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1339,(R (R Z2355 u14 14) u62 62),Z3430⟩,⟨(R u78 Z723 78),Z1584,Z2639,Z3821⟩,⟨Z956,(R Z1813 u100 100),(R u120 Z2889 120),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1028,(R u101 Z1889 101),(R u121 Z2932 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4099 u62 62),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1205 u20 20) u56 56),Z2126,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z548,(R u21 Z1449 21),(R u79 Z2427 79),Z3525⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2688,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),(R u121 Z2976 121)⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,(R u120 Z1228 120),Z2211,(R u120 Z3301 120)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1529 78),Z2548,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2790 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u37 Z1972 37),Z3090⟩,⟨⟨Z469,(R Z4146 u62 62),Z469,Z469⟩,Z1296,(R u37 Z2287 37),Z3352⟩,⟨(R u78 Z650 78),Z1554,Z2601,Z3749⟩,⟨Z925,(R u36 Z1770 36),(R Z2830 u56 56),Z3986⟩⟩,⟨⟨⟨Z172,(R Z4081 u106 106),Z172,Z172⟩,(R u21 Z1143 21),(R Z2035 u56 56),Z3199⟩,⟨Z520,Z1358,Z2382,Z3471⟩,⟨(R u79 Z760 79),Z1588,Z2644,Z3825⟩,⟨Z968,(R u36 Z1821 36),(R u120 Z2903 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4028 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z335 79),(R Z4114 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3258⟩,⟨(R u79 Z555 79),(R u21 Z1462 21),Z2439,Z3559⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1653 u92 92),(R u37 (R u21 Z2716 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4047,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u121 Z3026 121)⟩,⟨⟨(R u1 Z415 1),Z4132,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1245 57),Z2219,(R Z3313 u112 112)⟩,⟨Z606,(R u78 Z1536 78),(R (R Z2563 u58 58) u178 178),Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1723 36),(R u120 Z2794 120),Z3932⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R Z3102 u92 92)⟩,⟨⟨Z479,Z4151,Z479,Z479⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3412⟩,⟨(R u78 Z703 78),Z1562,Z2613,Z3757⟩,⟨Z929,(R u36 Z1774 36),(R u120 Z2840 120),Z3990⟩⟩,⟨⟨⟨Z179,(R Z4085 u112 112),Z179,Z179⟩,(R u85 Z1157 85),Z2064,Z3206⟩,⟨Z532,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,Z3495⟩,⟨(R u79 Z766 79),(R u79 Z1595 79),Z2649,Z3870⟩,⟨Z972,(R u36 Z1831 36),(R u120 Z2909 120),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4016,(R u1 Z7 1),(R u1 Z7 1)⟩,Z985,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2925 57)⟩,⟨⟨Z285,Z4090,Z285,Z285⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3211⟩,⟨Z541,(R Z1388 u92 92),(R Z2406 u15 15),Z3505⟩,⟨(R u79 Z774 79),Z1601,Z2675,Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),Z1905,(R u121 Z2941 121)⟩,⟨⟨Z372,(R Z4119 u106 106),Z372,Z372⟩,(R u120 Z1221 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨Z566,(R u85 Z1488 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u78 Z815 78),(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101),Z3920⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u21 Z1077 21),Z1957,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z441 65),(R Z4138 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3322⟩,⟨(R Z616 u92 92),Z1541,Z2589,Z3703⟩,⟨(R Z904 u20 20),Z1729,Z2799,(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,Z1129,Z2011,(R u57 Z3118 57)⟩,⟨⟨(R u78 Z496 78),(R Z4158 u62 62),(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1336 u92 92),(R (R Z2352 u14 14) u62 62),Z3425⟩,⟨(R u78 Z719 78),Z1580,(R (R Z2620 u59 59) u179 179),Z3816⟩,⟨Z953,Z1808,Z2852,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4020 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z291 78),Z4094,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1182,(R Z2112 u106 106),Z3231⟩,⟨(R u79 Z545 79),(R Z1392 u92 92),(R u79 Z2424 79),Z3521⟩,⟨Z794,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2682,Z3903⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4039 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R u121 Z2945 121)⟩,⟨⟨Z401,(R Z4124 u112 112),Z401,Z401⟩,Z1225,Z2201,(R u120 Z3295 120)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1511,Z2511,Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R (R Z2775 u56 56) u62 62),Z3924⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u121 Z3041 121)⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3327⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1545 78),Z2593,Z3745⟩,⟨Z922,(R (R Z1760 u100 100) u106 106),Z2824,Z3983⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4076,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1140 21),(R u36 Z2022 36),(R u121 Z3138 121)⟩,⟨⟨Z512,(R Z4165 u62 62),Z512,Z512⟩,(R Z1340 u92 92),(R u78 Z2365 78),Z3443⟩,⟨(R u79 Z751 79),(R u79 Z1585 79),Z2641,Z3822⟩,⟨(R Z957 u20 20),(R Z1814 u100 100),(R u120 Z2892 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4025 u20 20) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1031,(R u101 Z1890 101),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z331 79),(R Z4100 u62 62),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1213,Z2135,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),(R u79 Z2428 79),Z3545⟩,⟨(R (R Z800 u14 14) u15 15),Z1634,(R u120 Z2691 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u121 Z2977 121)⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1235,Z2214,Z3303⟩,⟨Z592,Z1530,Z2551,Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u120 Z2791 120),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u101 Z1985 101),Z3099⟩,⟨⟨Z473,Z4147,Z473,Z473⟩,Z1305,(R u37 Z2290 37),Z3357⟩,⟨(R u78 Z654 78),Z1557,Z2604,Z3752⟩,⟨Z926,(R u36 Z1771 36),(R u120 Z2837 120),Z3987⟩⟩,⟨⟨⟨Z173,(R Z4082 u106 106),Z173,Z173⟩,(R u21 Z1144 21),(R u120 Z2047 120),Z3200⟩,⟨Z521,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3488⟩,⟨(R u79 Z762 79),(R u79 Z1589 79),Z2645,Z3854⟩,⟨Z969,(R u36 Z1822 36),(R u120 Z2906 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4029 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z343 79),(R (R Z4115 u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u120 Z1217 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3259⟩,⟨(R u79 Z556 79),(R Z1470 u157 157),Z2444,Z3560⟩,⟨(R u79 Z808 79),(R Z1654 u92 92),(R u37 (R u21 Z2719 21) 37),Z3913⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4048 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u121 Z3027 121)⟩,⟨⟨(R u1 Z421 1),(R Z4133 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1248 57),Z2220,Z3317⟩,⟨(R Z612 u92 92),Z1537,(R (R Z2565 u58 58) u178 178),Z3668⟩,⟨Z883,(R u36 Z1724 36),(R u120 Z2795 120),Z3933⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R Z3103 u92 92)⟩,⟨⟨(R Z480 u14 14),(R Z4152 u62 62),(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2325,Z3415⟩,⟨(R u78 Z705 78),Z1566,(R (R Z2615 u59 59) u179 179),Z3773⟩,⟨Z930,(R u36 Z1775 36),(R u120 Z2841 120),Z3991⟩⟩,⟨⟨⟨Z181,(R Z4086 u112 112),Z181,Z181⟩,(R u85 Z1158 85),(R u57 Z2067 57),Z3207⟩,⟨(R Z533 u15 15),Z1378,Z2390,Z3496⟩,⟨(R u79 Z770 79),(R u79 Z1596 79),(R u36 Z2650 36),Z3871⟩,⟨Z979,(R u36 Z1834 36),(R u120 Z2910 120),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4017 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1169 85),Z2086,Z3225⟩,⟨Z542,(R Z1389 u92 92),(R Z2408 u15 15),Z3506⟩,⟨(R u79 Z775 79),Z1606,Z2677,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨(R Z375 u136 136),(R Z4121 u106 106),(R Z375 u136 136),(R Z375 u136 136)⟩,Z1222,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨Z567,Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u78 Z817 78),Z1659,(R u101 (R u85 Z2746 85) 101),Z3921⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4054 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),Z1958,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4139 u62 62) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3323⟩,⟨(R Z617 u92 92),(R u78 Z1542 78),Z2590,Z3706⟩,⟨(R Z906 u20 20),Z1732,Z2804,Z3939⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4072,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1130 21),(R u36 Z2016 36),(R Z3129 u62 62)⟩,⟨⟨(R u78 Z497 78),(R Z4159 u62 62),(R u78 Z497 78),(R u78 Z497 78)⟩,(R Z1337 u92 92),(R (R Z2353 u14 14) u62 62),Z3427⟩,⟨(R u78 Z720 78),(R u79 Z1582 79),Z2630,Z3817⟩,⟨Z954,Z1809,Z2858,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4021 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,(R u37 Z1882 37),(R u121 Z2930 121)⟩,⟨⟨(R u78 Z293 78),Z4097,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1190,Z2122,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z546,Z1393,Z2425,Z3522⟩,⟨Z795,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2684 120),Z3904⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z2973 121)⟩,⟨⟨Z403,Z4125,Z403,Z403⟩,(R u120 Z1226 120),Z2204,Z3297⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u62 62),(R u121 Z2516 121),Z3644⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R Z2777 u56 56) u62 62),Z3925⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u37 Z1969 37),Z3052⟩,⟨⟨Z462,Z4143,Z462,Z462⟩,Z1282,(R u37 Z2281 37),Z3328⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1546 78),Z2594,Z3746⟩,⟨Z923,(R (R Z1762 u100 100) u106 106),Z2826,Z3984⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4077 u62 62),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1141 21),Z2026,(R u121 Z3143 121)⟩,⟨⟨Z515,Z4166,Z515,Z515⟩,Z1341,(R u78 Z2375 78),Z3445⟩,⟨(R u79 Z756 79),Z1586,Z2642,Z3823⟩,⟨(R Z959 u20 20),(R Z1815 u100 100),(R u120 Z2894 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u101 Z1892 101),(R u121 Z2934 121)⟩,⟨⟨Z333,Z4101,Z333,Z333⟩,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),(R Z2429 u112 112),Z3546⟩,⟨(R u79 (R u78 Z804 78) 79),Z1640,Z2700,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u101 Z1934 101),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),Z2217,(R u120 Z3305 120)⟩,⟨Z595,(R u78 Z1532 78),Z2557,Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u120 Z2792 120),Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4063 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R Z3100 u92 92)⟩,⟨⟨Z474,Z4148,Z474,Z474⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2291 37),Z3385⟩,⟨(R u78 Z700 78),Z1558,Z2607,Z3755⟩,⟨Z927,(R u36 Z1772 36),(R u120 Z2838 120),Z3988⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,(R Z1154 u151 151),(R u120 Z2053 120),Z3204⟩,⟨Z522,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,Z3489⟩,⟨(R u79 Z763 79),(R u79 Z1591 79),Z2646,Z3866⟩,⟨Z970,(R u36 Z1825 36),(R u120 Z2907 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4031 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z346 79),(R Z4116 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1218 120),Z2170,Z3260⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),Z2450,Z3598⟩,⟨(R u79 Z809 79),(R Z1655 u92 92),(R u37 (R u21 Z2720 21) 37),Z3915⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R u121 Z3028 121)⟩,⟨⟨(R Z429 u137 137),(R Z4134 u112 112),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1251 57),Z2221,Z3318⟩,⟨Z613,(R u78 Z1538 78),(R (R Z2566 u58 58) u178 178),Z3670⟩,⟨Z900,(R u36 Z1726 36),Z2796,Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4068 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R Z3104 u92 92)⟩,⟨⟨(R u78 Z486 78),Z4153,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1322,Z2329,Z3420⟩,⟨(R u78 Z706 78),Z1571,(R (R Z2616 u59 59) u179 179),Z3774⟩,⟨Z932,Z1782,(R u120 Z2842 120),Z3992⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,(R u85 Z1159 85),(R u57 Z2070 57),Z3208⟩,⟨(R Z534 u15 15),Z1381,Z2394,Z3498⟩,⟨(R u79 Z771 79),Z1597,(R u36 Z2655 36),Z3872⟩,⟨Z980,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2911 120),(R Z4013 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
