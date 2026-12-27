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
private def s2715724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925155) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 5436399685) (lf 9372022478413690945710)) (node (node (lf 684626317392527492) (lf 15302418532) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 1712209) (lf 1153058410180968664)) (node (lf 47832447000599) (lf 30239992635415) (lf 14832853147) (lf 3326235)) (node (lf 12819112087) (lf 12953575599) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 873787397950718084) (lf 15436415078) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121808009) (lf 745539) (lf 1153052362329948336)) (node (node (lf 1187857) (lf 16643981396) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 5839151123) (lf 8188166204)) (node (lf 14429642899) (lf 1531963) (lf 53332690001999) (lf 3195179)) (node (lf 1297071879269580816) (lf 292768064666468384) (lf 9076870067985174806694) (lf 9664225296))) (node (node (node (lf 7231862348606289805445) (lf 136351522422836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 7315529805) (lf 2023651)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 47834326425623) (lf 9445881521099197104318)) (node (lf 119307280507029) (lf 35738222026805) (lf 53332690051153) (lf 3178821)) (node (lf 417827) (lf 1630403) (lf 16712016041) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 12885590080) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 7449747535) (lf 16712130743)) (node (lf 10182836929063844724740) (lf 29140480991253) (lf 136903762043033) (lf 3326211)) (node (lf 1532059) (lf 1564735) (lf 55531981545509) (lf 3227987)) (node (lf 125906229469349) (lf 125357547602052) (lf 15906676909) (lf 12885426211)))) (node (node (node (node (lf 548871) (lf 16644333688) (lf 548871) (lf 548871)) (lf 127005875314855) (lf 7047012361) (lf 16040927409)) (node (node (lf 13758505101) (lf 1597547) (lf 13758505101) (lf 13758505101)) (lf 16040468655) (lf 5436448785) (lf 1007675)) (node (lf 10256777027746147745798) (lf 30239925518358) (lf 53332555817045) (lf 3326241)) (node (lf 12819030159) (lf 140200551866551) (lf 468430992672604198) (lf 3285391))) (node (node (node (lf 4630585349) (lf 17047027838) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 1679555) (lf 1007699)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953460911) (lf 14430134419) (lf 2089087)) (node (lf 14429905047) (lf 8254906427) (lf 69825364418639) (lf 3178801)) (node (lf 1319057) (lf 141300197744817) (lf 8121032807) (lf 9664462864))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 14027432133) (lf 2056403)) (node (node (lf 14161207443) (lf 15435915366) (lf 14161207443) (lf 14161207443)) (lf 3959873587) (lf 47834259308566) (lf 141304358969537)) (node (lf 119307280490633) (lf 4362575925) (lf 53332622934096) (lf 3211591)) (node (lf 1466531) (lf 5704884293) (lf 876643) (lf 125354526933016))) (node (node (node (lf 13745036271623) (lf 126456722931776) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 7449862223) (lf 16577781975)) (node (lf 99516071190675) (lf 29140413874196) (lf 1794139) (lf 3227925)) (node (lf 14698373275) (lf 69823350956087) (lf 468429893160960036) (lf 3244383)) (node (lf 125906229436549) (lf 6912925767) (lf 69826438291535) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 12215189558) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 57179973926980) (lf 17248919761)) (node (node (lf 9731956871) (lf 17046683715) (lf 9731956871) (lf 9731956871)) (lf 12819226767) (lf 14027448465) (lf 17114816699)) (node (lf 118207768879251) (lf 105015642742935) (lf 6510321749) (lf 3309861)) (node (lf 999903581619568790) (lf 17114325175) (lf 128108608413863) (lf 3219847))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 1794255) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686313) (lf 51132995510293) (lf 69827176546366)) (node (lf 13745439023113) (lf 16845873339) (lf 140202699612375) (lf 3277107)) (node (lf 12953329809) (lf 9445602264933595480224) (lf 136904835916005) (lf 136349106503696))) (node (node (node (lf 4765048839) (lf 125356540198966) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 15906480325) (lf 1728691)) (node (node (lf 1220629) (lf 16643981419) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 119311441649815) (lf 3162371)) (node (lf 972865490711134356) (lf 106115557187765) (lf 1859683) (lf 3162443)) (node (lf 55528894341157) (lf 5704818693) (lf 1925347) (lf 136349643374616))) (node (node (node (lf 9739988966106397196292) (lf 139650862661696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 14966989007) (lf 141303956299993)) (node (lf 99516071190661) (lf 846776247694688404) (lf 6241869851) (lf 3162391)) (node (lf 14832328845) (lf 11732417495893935570990) (lf 8707908163813707907236) (lf 3195235)) (node (lf 8412526040113556504708) (lf 56630687883271) (lf 13503584176538449985582) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 1376340) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 57179973910536) (lf 17248690353)) (node (node (lf 11745222791) (lf 15301640276) (lf 11745222791) (lf 11745222791)) (lf 1450033) (lf 5839167571) (lf 8255283261)) (node (lf 100615582834823) (lf 1107989974220161174) (lf 14832845004) (lf 3227943)) (node (lf 35736342700049) (lf 35738356260897) (lf 9076870068535266394278) (lf 11275468816))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 483373) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 5570207763) (lf 1925216) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 50583239688212) (lf 141304358756543)) (node (lf 13745371906056) (lf 12550824091) (lf 14967038159) (lf 3309885)) (node (lf 106113677861009) (lf 581699) (lf 136904835915945) (lf 11275534360))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 8707854109071898083468) (lf 16443547829)) (node (node (lf 29138736029701) (lf 139654620758136) (lf 29138736029701) (lf 29138736029701)) (lf 12550824083) (lf 9076798002144061571222) (lf 3252619)) (node (lf 155035032051730) (lf 12953559221) (lf 1876069) (lf 3293515)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 7315693613) (lf 12080021539))) (node (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 13893165199) (lf 1153058410315284712)) (node (lf 30238247673875) (lf 9002857884217955877012) (lf 4501428942933745877018) (lf 3293463)) (node (lf 990895282853200020) (lf 140200686117051) (lf 1892455) (lf 3211625)) (node (lf 56628003266567) (lf 127007486173319) (lf 17114718415) (lf 15301640227))))) (node (node (node (node (node (lf 155653) (lf 1335403) (lf 155653) (lf 155653)) (lf 96218610196615) (lf 7047012421) (lf 17248936173)) (node (node (lf 9731940485) (lf 15435874371) (lf 9731940485) (lf 9731940485)) (lf 4058562945784431820814) (lf 6510223439) (lf 2056315)) (node (lf 47832446984211) (lf 34638307581975) (lf 14967070875) (lf 3178785)) (node (lf 14966841505) (lf 140200686117039) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 1089541) (lf 1376363) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 876635) (lf 1153052362061512880)) (node (node (lf 44533509398537) (lf 17046683732) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 6107586579) (lf 8188035132)) (node (lf 118209782145171) (lf 4228358203) (lf 69825498701911) (lf 3244331)) (node (lf 1297089471455625232) (lf 35738289045536) (lf 1908841) (lf 13087408144))) (node (node (node (lf 1105927) (lf 139650057355316) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 6241755205) (lf 2023635)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 119307817394327) (lf 4362575931) (lf 53332690051105) (lf 3227973)) (node (lf 811043) (lf 1728707) (lf 1925227) (lf 10201235480))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 6375989319) (lf 17114783975)) (node (lf 10182981044251920580612) (lf 33538661720085) (lf 16644776150) (lf 3350935)) (node (lf 1794203) (lf 35738356244535) (lf 59930162274341) (lf 3342675)) (node (lf 125905424130181) (lf 1630279) (lf 15906480301) (lf 12886237248)))) (node (node (node (node (lf 286739) (lf 17046683683) (lf 286739) (lf 286739)) (lf 127004935774343) (lf 7047094341) (lf 17248936145)) (node (node (lf 11610988677) (lf 1925315) (lf 11610988677) (lf 11610988677)) (lf 12819226791) (lf 53331750395921) (lf 8523833435)) (node (lf 10256777044238822162438) (lf 34088551759894) (lf 6510321755) (lf 3178789)) (node (lf 14966841487) (lf 17114325179) (lf 495453140528185382) (lf 3342703))) (node (node (node (lf 2483200005) (lf 100067638165556) (lf 2483200005) (lf 2483200005)) (lf 1044931881915957412) (lf 1794253) (lf 1007667)) (node (node (lf 7674566190327676371080) (lf 14362173526) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 981902380672499858) (lf 69827243532351)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 12913153249393756520526) (lf 3211569)) (node (lf 1581217) (lf 869299194305052832) (lf 8121032805) (lf 125353990062096))) (node (node (node (lf 4764852231) (lf 12214501430) (lf 4764852231) (lf 4764852231)) (lf 1925295) (lf 14832771277) (lf 2056371)) (node (node (lf 12013756563) (lf 15772467302) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 51682885550102) (lf 17249067201)) (node (lf 119307817394313) (lf 4362575917) (lf 53332622934048) (lf 3227975)) (node (lf 1859747) (lf 6778626117) (lf 1007723) (lf 126454038577176))) (node (node (node (lf 1677795335) (lf 12885778496) (lf 1677795335) (lf 1677795335)) (lf 15906349229) (lf 7449731087) (lf 16577781943)) (node (lf 12147925139) (lf 32988905898004) (lf 6376104027) (lf 3277077)) (node (lf 12550627475) (lf 69823350956079) (lf 486445941139210276) (lf 3293535)) (node (lf 6641602578041397330052) (lf 5839052807) (lf 69826438291503) (lf 1597603)))) (node (node (node (node (lf 1335429) (lf 12886278208) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 43985163288584) (lf 17248919729)) (node (node (lf 113809185431687) (lf 17047249022) (lf 113809185431687) (lf 113809185431687)) (lf 16040583343) (lf 14027432081) (lf 16846119099)) (node (lf 10268893319) (lf 135801968320663) (lf 6510321741) (lf 3326245)) (node (lf 999903581619568782) (lf 17114325167) (lf 127008828350631) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 12080283700) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 1925327) (lf 67076786634802)) (node (node (lf 1204243) (lf 15301640288) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 50583239802948) (lf 69827176415294)) (node (lf 18143619768329) (lf 12819325107) (lf 14967070935) (lf 3309875)) (node (lf 10805780625) (lf 1153027620231053472) (lf 128108608659625) (lf 139647641436176))) (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 3288703013) (lf 13758931085) (lf 9224480056518695862450)) (node (node (lf 29138736029715) (lf 16644923512) (lf 29138736029715) (lf 29138736029715)) (lf 12148170899) (lf 122609976533143) (lf 3187075)) (node (lf 972861642219094152) (lf 12953559227) (lf 6913040483) (lf 3195211)) (node (lf 55528894275589) (lf 6778560517) (lf 2056427) (lf 139648178307096))) (node (node (node (lf 84122371432583) (lf 688195) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 16040730831) (lf 141303956283609)) (node (lf 12147925125) (lf 1098981675319574692) (lf 6376087635) (lf 3211543)) (node (lf 12684796045) (lf 11732696719620923932718) (lf 9003056068993060733092) (lf 3228003)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 17114718439) (lf 14362632278)))) (node (node (node (node (lf 1597575) (lf 14362673238) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 647245) (lf 1153052362330144976)) (node (node (lf 13892706439) (lf 15435874388) (lf 13892706439) (lf 13892706439)) (lf 35737416622097) (lf 6107603027) (lf 8255152189)) (node (lf 118207768879239) (lf 1107986125593821334) (lf 1826911) (lf 3309863)) (node (lf 53328528744465) (lf 35738221944865) (lf 8781695141208057757862) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 1679437) (lf 2007251)) (node (node (lf 1812127763) (lf 16643981408) (lf 1812127763) (lf 1812127763)) (lf 12953460905) (lf 1761367) (lf 9445881521099734106334)) (node (lf 17593863946248) (lf 16845856923) (lf 17114587351) (lf 3211583)) (node (lf 1335331) (lf 680003) (lf 16712016101) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 139650191573046) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 1695823) (lf 17114800375)) (node (lf 46730922074117) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 3260675)) (node (lf 155037179535378) (lf 12953559213) (lf 57731139264549) (lf 3342667)) (node (lf 95119098552453) (lf 125907840311429) (lf 7315497005) (lf 12080930868))) (node (node (node (lf 92918464454789) (lf 786499) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 14966972559) (lf 1153058410315284696)) (node (lf 47830433718291) (lf 1098981675319459988) (lf 14967087323) (lf 3326231)) (node (lf 990895282853200012) (lf 106115691372719) (lf 61029942616135) (lf 3178861)) (node (lf 56628540137479) (lf 127008023044231) (lf 17114718383) (lf 15302156388))))) (node (node (node (node (node (lf 155655) (lf 1925283) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 4765294601) (lf 16040960177)) (node (node (lf 95117487743109) (lf 15436636262) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 53331750412305) (lf 1040507)) (node (lf 47832446984199) (lf 34088551858214) (lf 9224371956933029675162) (lf 3211553)) (node (lf 12819062935) (lf 17114341567) (lf 495453140528414790) (lf 3211631))) (node (node (node (lf 1409359877) (lf 1925288) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 12175328519692063703106) (lf 1153051262549885104)) (node (node (lf 114908697059469) (lf 14362083414) (lf 114908697059469) (lf 114908697059469)) (lf 11879702697) (lf 102157552558725185994768402) (lf 67077457805372)) (node (lf 12282159239) (lf 4094124083) (lf 69825498701903) (lf 3309867)) (node (lf 1297089473536073744) (lf 35738154827808) (lf 66527500755045) (lf 9664364560))) (node (node (node (lf 1543577607) (lf 105565330604086) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 7315497029) (lf 2023603)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 51682885648454) (lf 9408965512754617893054)) (node (lf 119307280507017) (lf 4094124085) (lf 53332689952801) (lf 3293509)) (node (lf 1351843) (lf 1859779) (lf 893035) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 12885688384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 7449731143) (lf 17114783959)) (node (lf 10182981059645083369476) (lf 32988906012708) (lf 14564376728) (lf 3211529)) (node (lf 12550627475) (lf 69823350956091) (lf 486445941139456068) (lf 3178845)) (node (lf 99517413499013) (lf 5839118407) (lf 1067481769849749676) (lf 548899)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046986878) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 5436383241) (lf 17248936113)) (node (node (lf 13758734477) (lf 16643981379) (lf 13758734477) (lf 13758734477)) (lf 11745419407) (lf 6510223377) (lf 8523833403)) (node (lf 10268893331) (lf 105015642841255) (lf 6241869909) (lf 3195173)) (node (lf 855771900466610318) (lf 12819292335) (lf 495452590436827174) (lf 3252619))) (node (node (node (lf 4630683653) (lf 105565196386356) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 1925325) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 51132995624981) (lf 69826438225983)) (node (lf 1253401) (lf 12819341499) (lf 12913288357932669026382) (lf 3309873)) (node (lf 10805780625) (lf 1153027620231151792) (lf 1621361843598311524) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 15906513101) (lf 1859795)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 119311441748167) (lf 17249018049)) (node (lf 720660063086346376) (lf 4094074925) (lf 53332622835744) (lf 3260743)) (node (lf 1351717) (lf 5167947781) (lf 1941739) (lf 10201423896))) (node (node (node (lf 1677795333) (lf 15772155968) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 4058707078566841466894) (lf 16577650871)) (node (lf 10268876933) (lf 99517816152213) (lf 6241869907) (lf 3293461)) (node (lf 10403094669) (lf 69823216705591) (lf 9003074085041039229124) (lf 3318163)) (node (lf 8412526040113757855906) (lf 6912794631) (lf 13503584176538450182222) (lf 688163)))) (node (node (node (node (lf 1597573) (lf 1376323) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 57179302821896) (lf 17248886993)) (node (node (lf 11745239183) (lf 14362001492) (lf 11745239183) (lf 11745239183)) (lf 16040452239) (lf 114912791199888) (lf 1144052309766652090)) (node (lf 12282175639) (lf 855784546461073558) (lf 6241820749) (lf 3162407)) (node (lf 999903581619536014) (lf 9371810785588751548590) (lf 131407143297191) (lf 9663963152))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 1794243) (lf 2023669)) (node (node (lf 1543675923) (lf 15435874400) (lf 1543675923) (lf 1543675923)) (lf 12953460909) (lf 50583239802900) (lf 69826371108926)) (node (lf 18143619751945) (lf 12819325083) (lf 17114587355) (lf 3178813)) (node (lf 12953329817) (lf 1153027620096835744) (lf 16712016103) (lf 10200834072))) (node (node (node (lf 10134560903) (lf 12214689846) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 14832738445) (lf 16712114405)) (node (node (lf 46730922074131) (lf 17046683755) (lf 46730922074131) (lf 46730922074131)) (lf 12550856883) (lf 9076798002144061571270) (lf 3195139)) (node (lf 972865490711134344) (lf 12685107381) (lf 106993846205060452603936802) (lf 3244363)) (node (lf 10773132750418740527108) (lf 55531042086981) (lf 1941613) (lf 1376291))) (node (node (node (lf 92918464454791) (lf 1597524) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 14966972615) (lf 141303956185305)) (node (lf 810731505810817156) (lf 1098981675319574676) (lf 8255168603) (lf 3227927)) (node (lf 846764701211852940) (lf 106115691405495) (lf 9003074083391570215076) (lf 3309923)) (node (lf 30239724199943) (lf 127008023109831) (lf 16040911055) (lf 786467)))) (node (node (node (node (lf 1335443) (lf 1376352) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 745549) (lf 1153052362330144944)) (node (node (lf 13892968591) (lf 876628) (lf 13892968591) (lf 13892968591)) (lf 35737416605713) (lf 5704933395) (lf 7315628093)) (node (lf 118209782161559) (lf 1107989974220062870) (lf 53332690034775) (lf 3326247)) (node (lf 53330676293657) (lf 35738289143856) (lf 9076843046387410583718) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 876603) (lf 5436448837) (lf 2007219)) (node (node (lf 5570224147) (lf 17046683744) (lf 5570224147) (lf 5570224147)) (lf 11879653521) (lf 52232641470535) (lf 9445881521099734106302)) (node (lf 17593863929864) (lf 9224227824150620029082) (lf 17114587343) (lf 3326271)) (node (lf 303139) (lf 811075) (lf 15638241449) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 5436465223) (lf 16712130791)) (node (lf 46732801155093) (lf 1482805) (lf 9076798002144061472918) (lf 3293443)) (node (lf 155037179789339) (lf 12685058221) (lf 59930162520133) (lf 3178833)) (node (lf 125905692598437) (lf 112163408068740) (lf 13429720636300764741676) (lf 12214255651))) (node (node (node (lf 92919001325701) (lf 1597536) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 16040714383) (lf 1121531563521933528)) (node (lf 30238247673863) (lf 1499191) (lf 14832853203) (lf 3195163)) (node (lf 990895282450497676) (lf 12953575607) (lf 61029808365639) (lf 3195245)) (node (lf 10846928735012479320070) (lf 963883583311200390) (lf 140203773452495) (lf 15435874339))))) (node (node (node (node (node (lf 286727) (lf 16643981347) (lf 286727) (lf 286727)) (lf 100616656707719) (lf 5436399625) (lf 17248936169)) (node (node (lf 11611021453) (lf 1925187) (lf 11611021453) (lf 11611021453)) (lf 12819243183) (lf 6510223437) (lf 1007707)) (node (lf 10256632912558071889926) (lf 34088551858198) (lf 1810525) (lf 3293473)) (node (lf 14966546575) (lf 12819325111) (lf 495453140528414758) (lf 3244399))) (node (node (node (lf 2483101701) (lf 16644374648) (lf 2483101701) (lf 2483101701)) (lf 128104984289417) (lf 1695949) (lf 1007715)) (node (node (lf 114910844559503) (lf 125358687682646) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783057) (lf 14698602707) (lf 7248511036)) (node (lf 14429642887) (lf 4228341811) (lf 69825364451415) (lf 3326251)) (node (lf 1319065) (lf 141300197744829) (lf 7047274597) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 7315628109) (lf 2056419)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 51682885648406) (lf 17249067257)) (node (lf 119307817394325) (lf 35738221977645) (lf 53332555735073) (lf 3342661)) (node (lf 1368227) (lf 1613893) (lf 909419) (lf 10201333784))) (node (node (node (lf 1122313) (lf 125357211287616) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 5302181903) (lf 17114783927)) (node (lf 10268876947) (lf 32988906012692) (lf 16644776088) (lf 3178773)) (node (lf 14698111123) (lf 35738356211759) (lf 486445941139456036) (lf 3211615)) (node (lf 125906229502117) (lf 6912860231) (lf 1957999) (lf 1597475)))) (node (node (node (node (lf 1106053) (lf 12080971828) (lf 1106053) (lf 1106053)) (lf 127005875298439) (lf 7046995977) (lf 17248919785)) (node (node (lf 918828891648401540) (lf 16644595832) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 12396644407632502292496) (lf 17114816731)) (node (lf 100615582834835) (lf 100617327796375) (lf 53332555767885) (lf 3227941)) (node (lf 999887088542466190) (lf 140200551833775) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 1695939) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 136353804124246) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 46734814781461) (lf 69827176546398)) (node (lf 18143619768341) (lf 12685107355) (lf 12913288357382577635406) (lf 3227955)) (node (lf 12953329817) (lf 1153027620231151776) (lf 15638257893) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 12214599734) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 14832738501) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 139653412798566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 122610110881991) (lf 141304291852480)) (node (lf 7969714099905612644488) (lf 11658630518499585720364) (lf 53332488618016) (lf 3293511)) (node (lf 29140078338053) (lf 6778691653) (lf 1958123) (lf 15771828248))) (node (node (node (lf 1677860873) (lf 136352327729216) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 14027448519) (lf 2039929)) (node (lf 12147957909) (lf 103915996881045) (lf 8255152219) (lf 3326229)) (node (lf 12684845205) (lf 69823216672815) (lf 9003074085041039229092) (lf 3342687)) (node (lf 8412490009117514285188) (lf 56630687948871) (lf 13503516619794991923246) (lf 1335380)))) (node (node (node (node (lf 1204359) (lf 1597608) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 57179973926920) (lf 17248886961)) (node (node (lf 13892722831) (lf 786516) (lf 13892722831) (lf 13892722831)) (lf 8781505959783715618958) (lf 1728595) (lf 8255283293)) (node (lf 14429659287) (lf 1107989974220161190) (lf 12839366271999406669900) (lf 3211559)) (node (lf 1318945) (lf 1581121) (lf 9076870068535266394310) (lf 10939924496))) (node (node (node (lf 10000375941) (lf 12080382004) (lf 10000375941) (lf 10000375941)) (lf 368675) (lf 1925339) (lf 2056437)) (node (node (lf 3422724115) (lf 876640) (lf 3422724115) (lf 3422724115)) (lf 11879686289) (lf 46734747664404) (lf 141304358985919)) (node (lf 17593863946260) (lf 16845889723) (lf 140202699579599) (lf 3277117)) (node (lf 12953329809) (lf 565315) (lf 15638257833) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 15772074038) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 15906480269) (lf 16712114357)) (node (node (lf 46732801122323) (lf 17047576702) (lf 46732801122323) (lf 46732801122323)) (lf 12282388627) (lf 8191327264458147414166) (lf 3227907)) (node (lf 972865490711117960) (lf 106115557138605) (lf 15504023779) (lf 3260747)) (node (lf 10773348923200854310916) (lf 55531042021381) (lf 7315693645) (lf 1376419))) (node (node (node (lf 92919001325703) (lf 14362001475) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 16040714439) (lf 9445854497302812360920)) (node (lf 1237015) (lf 1098977826827436180) (lf 6376087579) (lf 3277079)) (node (lf 990879889287708812) (lf 12953575611) (lf 9003074085041038983332) (lf 3342691)) (node (lf 56628540203047) (lf 118211393151111) (lf 16040911023) (lf 1335392)))) (node (node (node (node (lf 1597587) (lf 15302197348) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 745551) (lf 1071986469257216176)) (node (node (lf 927837190414786694) (lf 1925204) (lf 927837190414786694) (lf 927837190414786694)) (lf 1369121227842879504) (lf 6107619411) (lf 8188166236)) (node (lf 12282159251) (lf 9076653868811560468630) (lf 69825498701915) (lf 3162411)) (node (lf 53330676293649) (lf 35738289143840) (lf 9076870068535266164902) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 15772057652) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 6241787981) (lf 2056439)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460881) (lf 52232641470487) (lf 9445881521099733975230)) (node (lf 88520954929301) (lf 1548349) (lf 1144036915530088654) (lf 3350935)) (node (lf 319523) (lf 1614019) (lf 136904835899561) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 6376005711) (lf 16712130775)) (node (lf 46732801122309) (lf 33538661834773) (lf 9076798001593970114710) (lf 3318163)) (node (lf 1269907) (lf 864795044787683500) (lf 59930162520101) (lf 3211601)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 15906676941) (lf 12215148598))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 4228243471) (lf 8781650092566125265038) (lf 1153058410315186392)) (node (lf 47830433718279) (lf 34638307680279) (lf 16846135515) (lf 3244315)) (node (lf 990895282853150860) (lf 140200686117047) (lf 61029808365607) (lf 3244397)) (node (lf 10847144907794593103878) (lf 1035941177349128326) (lf 140203773452463) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x131246dc3e90989 0xc7246ec3ef0a42 0xbea18ac3150c8a 0xd74178c2f10c7a) (w 0xc6217dc0f303ca 0x77c178431d859e 0x1a1435948df81e6 0x238e24c84c691c3)) (q (w 0x2396132826702e9 0x239e34f86290965 0xde61bc8383049d 0x23a474c6290d65) (w 0x37417348eb88a6 0xd6417a48ed8586 0x114c227817c91df 0x15c431c857682fb))) (q (q (w 0x1b4c38581d68ae3 0x27a2bbc00d0da2 0x193c2cc48f1852a 0x40409b48f38c8a) (w 0x23de037813a91eb 0x131a47cc62b060d 0xb0c18348fb8c62 0xb6416b839491fb)) (q (w 0x240624c84b491ff 0x45c481c66509b1 0x3a40788020920b 0x4340898020920f) (w 0x135c32184dc9213 0xddc1c0824e89af 0x13762a9858486ef 0x1a0634086350cfd)))) (q (q (q (w 0x1312485c7910ea5 0x1e44390490d8932 0x244631684c4921f 0x15a2489c3910629) (w 0xe4418c49158c5a 0x16fc43349178cce 0x1aba48cc81310de 0x18a4357491b8d0a)) (q (w 0x12da48fc4c5123b 0x1a1435849218932 0x249616789169247 0x7640f088c3049d) (w 0xda43594927838a 0x93a495c6851253 0x82c032492d8406 0x24c62d288b2925f))) (q (q (w 0x41a37ec7910df9 0x69c0c649338de6 0x24de32282f4926b 0x93a49cc1a70299) (w 0xb0c174493b855a 0x9fc13d8304927b 0x9fe15d83b484f7 0xe8a49fc1a7031d)) (q (w 0x1b7c37c494186c2 0x1be615d861c8dbf 0x1094392876d0eb1 0x17ec1274943847e) (w 0x81c18d49458b9e 0x252632b880e928f 0x247a4a5c2d305e9 0xbc2233c46708d6))))) (q (q (q (q (w 0xe141d9446b83b2 0x1b8c393491f835e 0x18ec26d4727847e 0x253e3338318929b) (w 0xc524a8c8e90989 0x25561be8953840e 0x15a24abc2d70631 0x14ec48249598c5e)) (q (w 0x1bd63c686f4920b 0xc6a4adc0ef1065 0xb3c17a495d8c7a 0x60e0c184d892bf) (w 0x93a37dc6e30df5 0x223c010496184be 0x57c067488f9012 0x167a4b2c2d712c7))) (q (q (w 0xc524b3c2090cd6 0xe2412749698402 0x25b61be831892d7 0xe8a4b7c2bb0465) (w 0x1a2c359497186d2 0x190c328831a92e7 0x25de0d7814c92eb 0x12da4bcc6670635)) (q (w 0x1c9411f497b8c62 0x25f610582308e4b 0xeca4bfc4770c01 0x23a426349818576) (w 0x1fcc43c89089307 0x19b418d4909822e 0x71c0e487df130b 0x4640878020930f)))) (q (q (q (w 0x22c24c4c89310b6 0x262e35186850d8e 0x187a4c6c2091035 0x1a14351498f8bca) (w 0x264e1b483049323 0x1a8c28886cd10c1 0xa2c14283aa932b 0x3b40738020932f)) (q (w 0x266e1a489909333 0x265e19f81b5132d 0x228a4cec0ed02ad 0x140c29f499f8d8e) (w 0x140e0ca818d08ea 0xb9a4d0c6930ca5 0x242c3c249a38c62 0x24a24d2c5ef084a))) (q (q (w 0x26a64c989a78c56 0x1e3436b49ab8a46 0x26be0068723135b 0x1d524d8c6950ca5) (w 0x26b6212800d135a 0x194c18c83370d29 0xcec34a49b385ae 0x26d61698653019e)) (q (w 0xc224dbc3490d41 0xb0c17249b983e6 0x26f603384129377 0xbda4dfc6270acd) (w 0x148c26249c1859e 0x27161e784b29387 0x19543e489c78a22 0x12ec272867d0932)))))) (q (q (q (q (q (w 0x27263e185910cba 0x14124e5c07b0465 0x18bc18249cd82c6 0x27461618304939f) (w 0xe524e9c1e10add 0x27560ca818f066a 0x33a370c6e30dc1 0x184c11946e385a6)) (q (w 0x1f4a309c1e10ade 0x1b3436387bf1336 0x276606884b893af 0x26d24edc9d70f75) (w 0x764127869313b2 0x194c28887cf038e 0xcc4179469385a6 0xac412782d10ca6))) (q (q (w 0x175434f49b58466 0x77c349802093bb 0x19f426684d1136a 0xf0436389d70f76) (w 0x14443e78063038e 0x1a4e1f189bd0f86 0x1a7a4dec65713b5 0x133416c86530d06)) (q (w 0x175433e824f0042 0x15cc2b681dd03c6 0x1a4c1e383cf0f92 0x18c0e383c1137a) (w 0x1a4e3e185110f9e 0x26f6259862d0ac9 0x27724ebc3cf0821 0xaf43e9861f0d0a)))) (q (q (q (w 0x120424687930d8e 0x164432e82050d26 0x14443e285930b2a 0x99412746938f86) (w 0xc7417b82f5070e 0x3ac01049db859e 0x2786268867c93bf 0x1a4e4e486930f71)) (q (w 0x844a5c0eb1295 0x93a4f1c8df1393 0x1a1434f49e585aa 0x27a61b489d093cf) (w 0x19e24f5c6570cf1 0x27be2c889ed8cba 0x73417449f18d26 0x27d61a486a293e7))) (q (q (w 0x8441278375075d 0x187414282bb056a 0x1a8c34f833f0baa 0x164403187cf038e) (w 0x1efc34286930b2a 0x195c3dd85111336 0x6ac3e187d313e2 0x1eec288899b0f7e)) (q (w 0x1f0c3e989f10cae 0x18dc29d86ba93ef 0x12643e2867913f3 0x13144fc87c493f7) (w 0x146c3e189fb07c6 0x19744f886370d76 0x16442ca869313ee 0x27c61e788668d27))))) (q (q (q (q (w 0xff24fbc19d0a95 0x14ec23a89f98782 0x178c21c49fb80c6 0xf04311861d08de) (w 0x27fe080830a93fb 0x27ec35d86370cf1 0x27ee2ca85910cba 0x179431182630c35)) (q (w 0x11d41fe461b8c36 0x280e27286809403 0xe92502c691049d 0x4042654a078692) (w 0x212a505c5231413 0x7cc40c820913d2 0xecc1ad8376941b 0xeba507c1ab076a))) (q (q (w 0xab4127837706a6 0x814508c1ab141e 0x218440c889f038e 0x19e432b8833141a) (w 0x27ec45185910cba 0x284e1e784b8941b 0x25c237cc5d50df1 0x175430e4a15833a)) (q (w 0x285614c8a14942f 0x1a7c37c8a17105a 0x195c41588430d0a 0x82428885950b22) (w 0x2866240854e942f 0x164432e8a170cf1 0x286e32a8678942f 0x23b250ec9dd0add)))) (q (q (q (w 0x28864388a1f8692 0x288e342851113e9 0x284a512ca1310a1 0x28a62888a2781ba) (w 0x284643388c31421 0x1b5e36c86d70019 0x8140e38a291421 0x18a425a46d99446)) (q (w 0x28ae2888a118d3e 0x165437c8a2d81ba 0x216c5108591142e 0x285c4f786550db2) (w 0x19542b646d98412 0x27be0d581948df3 0x285e17486310969 0x19745148a1b103d))) (q (q (w 0x27ec50686d90b22 0x11342f24a218d26 0x6422f2c61d0c46 0x252433c4a2f82c2) (w 0x283436c85910cba 0x1b66510869313f6 0xf72506c33f0d45 0x15bc30f803f0892)) (q (w 0x268625389a09443 0x17842ef824f0872 0xf3c41c4a318b9a 0x14444fa880e9467) (w 0x28de393878a946b 0x187a51cc9931021 0x18c451c4a3b8baa 0x1e4436a4a398966))))))) (q (q (q (q (q (q (w 0x171c2f7800d0f0a 0x1ac40e080fd0a4a 0x28f6182830b1252 0x1a7a51fc3cf10a1) (w 0x9dc1d14a41888a 0x12d406d8a3d0d62 0xedc0ce85110d0a 0xc14318830b01f2)) (q (w 0x290e14c83a2947b 0x277a51ec1f31479 0xb3c17a82f30076 0x71c5198a3f0cae) (w 0x19540f489c893bf 0x20ac104880e9393 0x277c32a85731392 0x15e451e839f067e))) (q (q (w 0x27d41e3819d038e 0xc624e4c6850a22 0x277e0e3820d13ca 0x277c41581e11021) (w 0x19f42b985cd09a2 0x197432a86f90bc2 0x28f61e385930b22 0x28fc32b89e10639)) (q (w 0xd841b48a3d1466 0x19741e089f51392 0x1a142c9859100c6 0xc3451849c98a22) (w 0x17840e3820d13be 0x288437c49e18b9a 0x85c1084a218caa 0x17542b78a21050a)))) (q (q (q (w 0x18c0e383c10d3e 0x1a142c985950b22 0x26ca510c6550a22 0x841ee842b085a) (w 0x26ce37c856f007e 0x13442668a2113c2 0x19741e086550cfa 0x164c2c88063038e)) (q (w 0x187a4f0c6a907ea 0x28c62888a219432 0xc742e98337049d 0x97c0f682cf0ca6) (w 0x28f616782f283db 0x12e2522c48d0f35 0x3744074a478a22 0x291e1308a3d148e))) (q (q (w 0xb54524c3370ca5 0x8340e3824f13be 0x7b452388251497 0x19cc26884cd1462) (w 0x16542c881c70cba 0x834104819d0b26 0x28d63428a3483db 0xda418286310965)) (q (w 0x28d4104882b148f 0x14444fa89c903e6 0x86c4da4a358d0a 0x824dac1c7042e) (w 0x293617a88df05a6 0x144442b89b51441 0x14440f98205148e 0x13340f68a39033a))))) (q (q (q (q (w 0x197451a86570cfa 0x164c2ca859103e6 0x7b64f089c90a22 0x7b24dac205049d) (w 0x1a1436c869313ba 0x1b3441641ed8a22 0x278636688129393 0x27824d9c6551365)) (q (w 0x13344d94a218412 0xf0432a867d09a2 0x28d61b086b09367 0x1be251cc0dd1279) (w 0x291e288868513ba 0x2724527c0dd0971 0x291e52383c70a22 0xdbc528c5250d65))) (q (q (w 0x1c7c3a8823f084a 0x1c2c0eb8a1694a7 0x1fe44608a530da6 0x126c1e883cf0792) (w 0xd3425c84b5076e 0x37434286a3068a 0x26bc11f4a538a22 0x29564f884b8935f)) (q (w 0x144406e8a531449 0x16445108a471392 0x7b436c86930b26 0x28860f38a3c9393) (w 0x15cc01a845107b9 0x195c0f086130ade 0x9244d98210944b 0xb4c21586530d2a)))) (q (q (q (w 0xfc01083dd0952 0x71c1e086f90ade 0x2772215c65500c6 0x10aa4d9c6850a22) (w 0xfc0f083dd085a 0x27244d986f90ade 0x164432e83c10d52 0x153a215c6550b26)) (q (w 0x1b1c41449b3891a 0x294e1e08a25148f 0x37452bc62b05cd 0x203c52cc9f50692) (w 0xf1c25c4a5b9026 0x297e32a857314bb 0x144452c86c710e1 0x298e363884294c3))) (q (q (w 0x73450b4a6194c2 0x1b2442180dd14be 0x16442158a5314c2 0x1b6428886930b26) (w 0x294e50988c68857 0x272452986c914a9 0x1a4c16e80dd14b2 0x297e21586d90a22)) (q (w 0x1592391c723047d 0x1b1c5294a618c4e 0x1b3452a4a538a22 0x1d542124a658a22) (w 0x299e1a8824e8eab 0x1b6452981ed14c9 0xd54127442b8856 0x8145268a5386ba)))))) (q (q (q (q (q (w 0x195c366886d13c2 0x71c1e081ed1392 0x10ac06886d900c6 0x27264368a5283db) (w 0x293452986c711ad 0x18c0e383c1040a 0x18a435149e18cae 0x291a534c4b314cb)) (q (w 0x7b453180d113c2 0x7b636c8a5f0856 0x10ae34785351399 0xbd24e6c0670279) (w 0x99417a49e18076 0x297e06e82e8948f 0xcf2065c0cb05b5 0x1bc3cc4a6b82c2))) (q (q (w 0x29be31586b294db 0x32538c50f0965 0xbd2368c6d30da2 0x57c0c846d381a2) (w 0x29d61be83aa94e7 0xeaa53bc1010991 0xdfc35e4a79867e 0x144406e890094f7)) (q (w 0x29fe291890c94fb 0x2522540c0f70995 0x82440d820914fa 0x296436688629293) (w 0x2a0e32b8511106a 0x126453e8a771055 0xf8c32b89491506 0x28162e98a049293)))) (q (q (q (w 0x297a541c5110a95 0x1b12542c1bd0382 0x139433e4a878a6a 0x25242c8865d1513) (w 0x264c45849498db2 0x7b44a44a8b90c6 0x6c41d541ed8d26 0x252610488128d27)) (q (w 0x1532546c2091051 0x34409b4a8f881a 0xd9451b4a9181ee 0x1abc35982810bde) (w 0x2a4e1618308946f 0x132454ac6310611 0x2a6631884c8952f 0xb4c01081e9131d))) (q (q (w 0x263e32b82f505e2 0x278a54bc101152d 0x195c0e3820514a6 0x18c1e0881913c7) (w 0x206254dc1ed113e 0xe443624a9d840a 0x2a8631e8318953f 0x228a551c0d90279)) (q (w 0x1b34363886113d2 0x2a9e0d583aa954b 0x243e11f890f0ecd 0x20641048aa51095) (w 0x7b40f988330db2 0x146c26c41ed9536 0x2a6e03189f88db3 0x2b2552c361073d))))) (q (q (q (q (w 0x18ac3514aa9810e 0x148c2a44aab85ce 0x2abe15b80ac955b 0xc6412186b70d29) (w 0x192c32485d31496 0x206c29188288d6f 0x2ac6291854a9497 0x93c559c38b0d89)) (q (w 0x25244224ab5940a 0x33606684aa9293 0x194a55bc0790155 0x3dc0a64ab98956) (w 0x2af6270867c9577 0x5e255fc07f015d 0x57c0c64ac182c6 0x2b160d980b09587))) (q (q (w 0x21c2563c1f313d1 0x69c0a84ac98d9a 0x3dc566c9991597 0xf041f181c70992) (w 0x2b3e339849900c6 0x55c484807d1035 0x2b3c4cc81a7159a 0x7b403183c1038e)) (q (w 0x86c0ab4acf8ce6 0x265c1d582111332 0xd840d78995067e 0x7cc4d586b310c2) (w 0x19cc03183c1038e 0x225445185230d0a 0x2b324cac1ed159e 0x18c1e081c7022e)))) (q (q (q (w 0x7b44ca8673132f 0x27d43668844932b 0x212c42d85110d0a 0x34425a4995932a) (w 0x2b3e28886a29357 0x4541e086731599 0x7b403181c7132a 0x57c1868ab8932b)) (q (w 0xf040d3893f0a06 0x19f4270881a9573 0x7b42c8865d0412 0x3343294acd932a) (w 0x63c19a80cb0d2a 0x2a2a065c3c10a06 0x10c423c80cb035e 0x213445683fd0586))) (q (q (w 0xf040e381f309c2 0x280433e82dd00c6 0x2b3403183c1157a 0x16441f1865d14fe) (w 0x3364ca81ed0b26 0x11d423c86b71571 0x19f427083fd0862 0x164403183c10cba)) (q (w 0x1a564ca81ed0b26 0x32c0d789e910c1 0x13841fe843108f2 0x7cc33e889f1096) (w 0xb7403183c1038e 0xf0455e83fc8d6f 0x1a5435b847500c6 0x7b42c985910cba)))))))) (q (q (q (q (q (q (q (w 0x26c2066c0cd132a 0xce4329469585b6 0xccc52443398676 0x12ac34a83390326) (w 0x10c423c8115021a 0x19f4270814307fa 0x18c1e0865d038e 0xb740f685930b22)) (q (w 0x28020a1c0cd132a 0x18c199c3c109a6 0x10cc08b83fc8677 0xf04066833b0286) (w 0x32a066c1ed00c6 0x71c26480f7034e 0x126446b82dd07c6 0x532065c8a31162))) (q (q (w 0x2a34065414380ce 0xff4218847508f2 0x2654066867d09c2 0x164403183c10cba) (w 0x1d9a065c1ed0b26 0x14bc066c4251216 0x1a560418ab68677 0x2aca35bc32f06bd)) (q (w 0x1f4010490b8d22 0x13224cac14d02be 0xa3404f49b181ee 0x32e36380ca9403) (w 0x2652524c5110a9d 0x195433e49959332 0x2a2e32b867c9333 0x265e0f684e1132d)))) (q (q (q (w 0x265649f81a71329 0x20cc1f18a7f14c5 0x32e0658997106a 0x294a531c35714cd) (w 0xff421981c7153a 0x32c4cb80630782 0x794142898e94cf 0xb4c16780210422)) (q (w 0x71c52682f105ea 0x1754353498f8cae 0xa1419f861f149b 0x11bc4c78a670a22) (w 0x265c1fe8433084e 0x32c0f681c7120e 0xf0403185910b2a 0x2a7615e8abe951b))) (q (q (w 0x12aa4c5c5111315 0xcb432989df0192 0x2704132824f0662 0xf0432e81c7059e) (w 0x231a559c6570b26 0x126453f8ab7938a 0x289428886c71316 0x299c5468ab30422)) (q (w 0x10c4237898f067e 0x241c1fe8433084e 0xf8c0e389970196 0x164c2c880630782) (w 0x2642065c1ed0b2a 0xd6c12745938a22 0x11bc30d490786a6 0x13841fe8433084e))))) (q (q (q (q (w 0x197433c867f0caa 0x16542c880630782 0x29da065c0cb03da 0x22c445181ed8932) (w 0x32c4fd88bc8cff 0x15cc228856e9317 0x265e24c84c8931f 0x225a4fdc0cb1179)) (q (w 0x2652512c0cb01ba 0x12640e384c901ee 0x20741f18897132b 0x22941fe847908ea) (w 0x299e03183c10196 0x213c4528a970f8d 0x8241f181f314ce 0x278a533c0cb103a))) (q (q (w 0x207445c80630782 0x289417349e38196 0x278c41b83490586 0x82442786c910ca) (w 0x32c4c589fb103a 0x278c55e87c693c7 0x32c2c8865d14ce 0x11d423c89948b23)) (q (w 0xf8c48288a507fa 0x18ec40e80630782 0x27ec2c888970ce6 0x1f1a1fec0cb1316) (w 0x20dc1a483fd11da 0x213c2c88657112e 0x1b24432881d0412 0xff6065898b13f6)))) (q (q (q (w 0x18722c8c1150631 0x20d24c5c623089a 0x18b42c2499589aa 0x25405749e38992) (w 0x16c42ab859c93f7 0x21c0bf4a258cba 0x2a362ff824e94cf 0x278616789e11479)) (q (w 0x12da559c3c70ae9 0x154c2c34ab993e2 0x184031831a957f 0x17a42f58942959b) (w 0x2b4e316858895a3 0x55256ac5570b31 0xcc17b4ad780ae 0xeca56cc0f102ae))) (q (q (w 0xdec4834adb8552 0xdda56ec3b3076a 0x2b7e1d783b5056a 0x1682570c11d130d) (w 0x2b962f38ae387c6 0xc6a573c36111c1 0x542574c1f301ee 0x2662575c1550062)) (q (w 0x1a02576c65d0b62 0xacc1bb4aef8b6a 0x93a578c3af076a 0xed41ba837b056a) (w 0x2b4c2644af3875e 0x2bde1f484ca95eb 0x2be6333837f062d 0x2bee018803305e1)))))) (q (q (q (q (q (w 0x84257ec16102f1 0x2bfe145831100be 0x2582580c3e90991 0x1642ce4961850e) (w 0x2c1604c81949607 0xbca583c6470d79 0xbda584c6390c9e 0x32585c6390c9e)) (q (w 0x198c2cc46e18dc2 0x16bc334859c961b 0x83c18d4b0f8aae 0x2c4e04a81949623) (w 0x25aa58ac091015d 0x7a417b496b871e 0xa3c18b4b178cb2 0xc74145831a9633))) (q (q (w 0x19ac18e4b1b859e 0x291e52382f6963b 0xe3418a828d0329 0x2c864b5831c963f) (w 0xfa4591c5530b11 0x276e58d89da964b 0x1af2590c6671641 0x16c0544b27940a)) (q (w 0xfa44cb4b2980ae 0x2cb602f83169657 0x1af2570c2fd15c1 0x155c2cb4b2f8c96) (w 0x2cce1be83149663 0x281259ac2630add 0x2cde36186bf0bf6 0x2ce61678115122d)))) (q (q (q (w 0x2cee1ab82b50769 0x2814127838b0d7d 0x1b0431f86c2967b 0x1b0e23e88f08d83) (w 0x2802475c03911d5 0x71c57f48f180b6 0xb6e0e482da9403 0xffa300c5cf0c01)) (q (w 0xf0c25543ff8782 0xf761df83dc8957 0xf821efc3bf07bd 0x71c10843e1877e) (w 0x8560e382148423 0x7ba109c1c70425 0x7140f541ef838a 0x7c60e281f083d7))) (q (q (w 0x28f24bfc5cf12fd 0x198418e4aff8cae 0x270632b89c0967f 0x25825a0c66113d5) (w 0x3bc4774961838a 0x17762e285dc9687 0x7fa0fec1bf03f9 0x70416641ff837e)) (q (w 0x12961dd84a4859b 0xfca1ecc3b707b1 0x6f40ea43f38772 0x17c62e385f083ab) (w 0x17ba2f6c5c70bd9 0x17242aa45ef8b8e 0x75e0de81d68aab 0x26224aac12512a9))))) (q (q (q (q (w 0x1f8c4e44989901a 0x164633085909393 0x2a8234ac1b30d29 0x169c5924aa18cc2) (w 0x277e33589de968b 0x2bc24fec24513f9 0x14a42334af18362 0x2b462e38ad088cf)) (q (w 0x15da309c6570c25 0x1b740064577837a 0x1b5636a800c8dbb 0x8fa006c6db0019) (w 0x1c8411f46db8e3e 0x1c7e39782cc847f 0xb32390c7310599 0x1d4421242cd8e66))) (q (q (w 0x1cc63a984248e5f 0x1092399c7570849 0x1d6c21247518eb2 0x1d4e3b084a4884b) (w 0x1552252c7630949 0x1ddc2aa47578ee6 0x1d6e3b885548eb3 0x1bc22aac7750aa9)) (q (w 0x1e3c38a46f18f1e 0x1b6e3c786da8e2b 0x1c32397c78f0e5d 0x1e443be470d8f22) (w 0x1b563c886d48ec3 0x1cc211fc791047d 0x1e443ad47318f22 0x1ba63c686e88eb7)))) (q (q (q (w 0x1c62387c78d0e1d 0x1e343a147198f1a 0x1d2e3c6874a8e87 0x1d4a38fc78d0e3d) (w 0x1e343ab47538f1a 0x1d363c4874c8eaf 0x1cca006c7890019 0x1db437647338f12)) (q (w 0x1c1e3b687068ddb 0x1d3a3a2c76d0e89 0x1db43b5474f8eda 0x1b763b686dc8ec7) (w 0x1cf23a8c76d0ea1 0x1cfc389473d8e7e 0x1c0639f87008e27 0x1bba38ec73f0e39))) (q (q (w 0x1cfc38446ef8e7e 0x1cfe44580208e13 0x82217c42f0041 0xefc01043c38786) (w 0x1dae3f38020877f 0x823b6c8890041 0xf1401043c18782 0x10a62148020878b)) (q (w 0x8221ac4350041 0x22040104771902e 0x1dd643a80208ee7 0x823bbc85f0041) (w 0x21e4010477d9126 0x1e3642480208f13 0x823c7c8850041 0x21f401047918f82))))))) (q (q (q (q (q (q (w 0x1f9e41880208f83 0x10e2010c7a30041 0x1fac21c401f803e 0x5600a84388f47) (w 0x1e8a00dc01b0871 0x201439f4439900a 0x1dae0dd876a8e7f 0xf123b6c8030ed9)) (q (w 0x195c4f043c58396 0x1d660e187588f47 0x1d6a2aac1c30aa9 0x70c3ab475b8386) (w 0x1dc63eb87708eaf 0x1dd23b9c7fb0ee5 0x1f8c3bb47758fde 0x1df6406877c8eef))) (q (q (w 0x1e323c4c7f30f11 0x1ffc3c7478d8fbe 0x1e463db87908f1f 0x1f9a3e0c7f70f81) (w 0x1e5c01047e78fb6 0x1fae4ef83148043 0x15d2309c5bf0c25 0x26ba40bc6a70baa)) (q (w 0x223a418c2c7058a 0x234c00a801b003e 0x824335859c9093 0x21d616182e690bf) (w 0x21e60f082d305ed 0x20ea43ec96b129d 0x17cc30e488187d2 0xfac36b48858b6e)))) (q (q (q (w 0x222626384cb0942 0xbda445c3cf118d 0x231a449c2cf03be 0x16ac42849df8b56) (w 0x2d1e2d5889893c3 0x2d264ba82070785 0x25825a5c5ab1071 0x8c411783170712)) (q (w 0x199c2f985b711e6 0x16dc4794b4d8412 0x8145024b4f8be6 0x221435e85990bc2) (w 0x16f42ab86630be6 0x2d4e104859896a3 0x16f42ab8b558be6 0x2ca418d4b578cce))) (q (q (w 0x1a7a5acc66d0256 0x26b25adc5670c4e 0x15a24d6c49d0936 0x18b41788b5d839a) (w 0x2d7e25c84b301a2 0xc724bdc97b05cd 0xa9c1274b618252 0x3e436b42a78566)) (q (w 0x2d8e1b083aa8567 0x1dd24b9c51f12e5 0x2ec0ad4b6581d6 0x2d9e1688a6a8177) (w 0x2da62548121019d 0x2dae075815f05a6 0x202446982a70f61 0x42c00686f696db))))) (q (q (q (q (w 0x2dc6097830696df 0x3e45b9c2cb060d 0x2dde2ae863296eb 0x152a5bcc5090965) (w 0xc1a5bdc5090a3e 0x2dfe25a8b7d8c62 0x1baa5c0c0910329 0x97c0f746eb801a)) (q (w 0x2e0e0d4879e83df 0x212629c85331091 0x5400d801f0eed 0x2e1e04180b0970b) (w 0xec25c4c62b0609 0x21c0544b8b870a 0xaca5c7c091171b 0x73451e42b381fa))) (q (q (w 0x17142e586a09723 0x1cd639a834e9727 0xcea5cac5cb0d3d 0x2e5e4c886a30d0e) (w 0x1a8a5ccc2c90c65 0x19943624b9b8d12 0x484093888e973b 0x9d413b86b0973f)) (q (w 0xeec1db84b29743 0x2e9624d89c49747 0x9d41398b891741 0x2e2e3658b8a9713) (w 0x2cda3aec72f0eb9 0x1b2c1bf83ad06ae 0x9d4139830a974f 0x2e562e28b949753)))) (q (q (q (w 0x26f25d5c2550d4d 0xcea5d6c5d707aa 0xd0c5cd4ba5974a 0x10f4530869e975f) (w 0x1bac0724bb18bae 0x2ece0d58b8a8dd7 0x16225dac53b10e1 0x9cc55f4bb7809e)) (q (w 0x154c2b34bb984ee 0x118c23485849777 0x2ede0268bb6977b 0x188a5dfc02d0ad1) (w 0x154c2b24bc18be6 0x2f161bf83ac9787 0x2f1e2e585c70d5d 0x2f261b2868d0d65))) (q (q (w 0x2eda5e5c4470ac9 0x11843574bcd8aa6 0x1a825e7c5250a9a 0xe7a5e8c5d904aa) (w 0x157c3194bd386ca 0x29843504bd58d2e 0x2f5e01f83be94c3 0x2f425ecc48d0831)) (q (w 0x10924dfc5d9137e 0x95c5d54bd1888a 0x2f6e21e84b29757 0x23825eec5f30d89) (w 0x2443ba4bdf8a36 0x7145eb4be196d6 0x2f8e094831e97af 0x1afa5c2c86d1709)))))) (q (q (q (q (q (w 0x11044de4be58d96 0x1a0c3624be7887a 0x2fae3c385ee97d3 0x2fb62e285c90ac9) (w 0x2b25f7c68d0d61 0x28d25f8c0970922 0xfd423f4bf38bce 0x14e404b84910bea)) (q (w 0x10f422088e688ff 0x2cdc15a83b097eb 0x2fde36583850356 0x2fe63a887810bb9) (w 0x1e2c2f74bfb84ba 0x1b1450084de97fb 0x2ffe1a589ae9403 0xe8a5e9c34317a5))) (q (q (w 0x8342cc4c0186d6 0xad459b4c038bee 0x1b2c333837f174e 0x5400d8788974f) (w 0x392602c8ad003e 0xcfc4c840e5816a 0x302632386c4980f 0x135a605c49b0965)) (q (w 0xc1a606cb9f1092 0x189c35249a7934e 0x95c12982550ace 0xaa41bc8b268d4b) (w 0x1052593c6cb056a 0xf8c26b4c0f87a6 0x304e22f854a9823 0xf7a60ac5f70b3d)))) (q (q (q (w 0x191c2cc43df802a 0x16d436385f30d76 0x1aec3238596982f 0x16d460b85f30196) (w 0xe4c59b4c178d8e 0x306e1ae8a531833 0x3076292851f0ea1 0x307e292851f0ea9)) (q (w 0x228a5bcc49b16f1 0x4a448b4c218a76 0x3096245854e9847 0x309e15a82a9049d) (w 0xbca614c48d0a99 0xbda615c1c9038a 0xf8c26f4c2d8c96 0x137c326859c985f))) (q (q (w 0x30ce19f8a689863 0xd641784c3596be 0x30e615f83b4986f 0xe9261dc3591855) (w 0x58c0ba4c3d8696 0x269e1b489a6987f 0x16742cb828f0421 0x310628d854c851f)) (q (w 0xf0a621c33f0d4d 0xb3c6114c458952 0xaac04a80ac988f 0x17ec1c986bc9893) (w 0x313604880a89897 0x313e32d86c70ced 0x1a8c4b585fb17d1 0x314619f835d14a6))))) (q (q (q (q (w 0xf4c629c71303a9 0x1a1c12c8565084a 0x1a7c5ad86a70c4e 0xe7c13a829e98ab) (w 0x315e2ec869d074a 0x4ea62cc5111031 0xf4c206813d01ca 0x316e035813a81cb)) (q (w 0x1e3a352c6a51879 0x2bc05880910106 0x4ea61ec1a916d6 0x2ee41d14c5d880e) (w 0x159262fc3671773 0x21ca1e5c3cb0bae 0x1e5c55a4c619746 0xac415e82a50f5e))) (q (q (w 0xa9412747978c3e 0x2ad630f890b0562 0x1b12631c2bd1475 0x12cc4504c658a76) (w 0x187c2ea869f0c52 0x123420587b1057a 0x169c46685f30902 0x3942b24c678b56)) (q (w 0x1d5439586e918ae 0x142c28985110e62 0x1b40ea4c69891a 0x29842b584150696) (w 0x165c62b80e507c6 0x154439586e90e1e 0x144463487310eaa 0x396246850b0a26)))) (q (q (q (w 0xef43d08c630ac9 0x12042f980e5076e 0xedc20840e5891a 0xd9c11f47a18772) (w 0x315c1cf872b06c6 0x2f8262bc5d90d3a 0x6a405880af0106 0x318e2a98bbc97c3)) (q (w 0x1042635cbbd0a99 0x17cc55a4c6d87ce 0x175c1ea88e6956b 0x304e609854e98df) (w 0x31c61b381f70609 0xacc639c1fb0611 0x31d639287230dba 0x31de230845d0b09))) (q (q (w 0x16dc55a4c6b98d6 0x2440418776956b 0x1dda63cc0af0162 0x206263dc07500f6) (w 0x153c2a58487174a 0x208c3548c591826 0x2e96367881f102a 0x31541db83bd0ac9)) (q (w 0x120424687970baa 0x16dc2f98bb1172a 0x31445c847978a36 0xedc1de88470ad2) (w 0x212a423c7e9110e 0x311c51f4b91988e 0x2e5c19f8b9116be 0x2ec42a5851b108e))))))))) (q (q (q (q (q (q (q (q (w 0x153c22f8665172a 0x1e3a423c5ab0a96 0xaf45b58c3d00ea 0x103409e4c3d8f5a) (w 0xbcc06881cd0ad2 0x154c31982c105ea 0x13cc19f88df187a 0x2e5419d8b970d0e)) (q (w 0x243a5cbcbb10902 0x1084441852f18be 0x12345cb44218fca 0x152c35284210a9e) (w 0x17c2210cb95175e 0x1e5c21046a58f0a 0x153c33286a905ba 0x211c60985ab0a96))) (q (q (w 0x1dcc03a8b148843 0x6a4351833f11be 0x2dac3d58687057a 0x1204243848d0676) (w 0x21fc609854f0a96 0x108635484211182 0x2e42072c5b701c9 0xcfc46f47978a22)) (q (w 0x189c2a986a1187a 0x31a41db85648fcb 0x12340728c570fca 0x14443f6866505ba) (w 0x14443cb889d0902 0x1dd2072c4830842 0x7640ef824f0406 0x182c11982311216)))) (q (q (q (w 0x2dac15e8be10c2a 0x1bc3f7889f0f4a 0x146c332841700ce 0x1e8419d854d08c6) (w 0x1aa444e80e50a9a 0x108428585130a22 0x108428888990b56 0x10861e78c3481cb)) (q (w 0x319a3cbc8c51142 0x23143cb854f0b46 0x16dc2f9861e8f2f 0x1f9628888a08f43) (w 0xe92072c0e50f2e 0x80418b4797853a 0x21fe34386a2908f 0x2e92487c3cf14d1))) (q (q (w 0x1352072c6cf01ca 0x31ec63c4b158a62 0x1e7c15e8b6b1706 0x204c2a78481091a) (w 0x2e5e12d81d49723 0x3945c8851110c1 0x77c496843481cb 0x8cc4858b8503b2)) (q (w 0x182c24984910462 0xaf463d8c790c2a 0x21b45da879f16d6 0x6740cd88130fc6) (w 0x199435480e5032e 0x16dc5aa40e58d9e 0xf5c06d84b88c2b 0x165c1fe8598925b))))) (q (q (q (q (w 0xffa1fec65b0d52 0x163e2c78b5588ee 0x19ea199c0610665 0x177233dc65f09c2) (w 0x41a5c8c6db0ef6 0x30a25d2c00d0dee 0x3bc17a4bb18336 0x63c148809e97c3)) (q (w 0x44c3b84c358322 0x12ac3294c3d821a 0x31461f488208957 0x2c9a588c66b1621) (w 0x1052593c6630be6 0x1641ff4c55879e 0x2c0e02b8b0298af 0x55a62fc5df0ae1))) (q (q (w 0x32c18d4c6780f2 0x4744ba84da98d3 0x31ee363868092eb 0xffa63ec51b0a91) (w 0x31fe26d84d908ea 0x1dc2640c65f0952 0xf9c2c24c8380f2 0x2cec1bc83ae990b)) (q (w 0x32262d48820990f 0x15ca645c6cb123d 0x1b0c3624c8d9616 0x324604380b0991f) (w 0x236a647c64b191d 0xc540f98ad395a6 0x238457b836101ee 0x15ba649c3e90b52)))) (q (q (q (w 0x50a64ac5e103ce 0x16d433c4c9781a2 0x32c2cc4c998cba 0x155c2b74c9b8b2e) (w 0x327e2d58420993b 0x20a4650c3e914fd 0x197432d88211947 0x1b1c2dd8678994b)) (q (w 0x32a624c88da994f 0x32ae07680790299 0x32b62d885570df1 0x32be04a82850151) (w 0xa4c58c4cb18422 0x32ce07587709633 0x2cfa65ac20f1449 0x2cb61678661165a))) (q (q (w 0x32de2ea84810c41 0xa9e1a982a7141d 0x19742d885571935 0x19742d886789973) (w 0x3ec07f86e09977 0x32f63aa84251112 0x1d52233c46708d9 0x32fe0ea846d8e1e)) (q (w 0x15a2153c2a715e1 0x154c2d38af1879e 0x330e36486be9983 0x12da662c2850425) (w 0xd745104cc7879e 0x33260798b169443 0x152a659c0f31965 0xe92665c50b0a3a)))))) (q (q (q (q (q (w 0x12d25d5c34b1756 0xc12666c4eb09e6 0x21ea667c1bf0382 0x18ca668cc610a22) (w 0x1f44ce4cd38d0a 0x335e2888ba299ab 0xbc417a82d317ad 0x336e0ce813699b3)) (q (w 0xeec66ec2c30c65 0x17ec3604cdf877a 0x338e3318bdc99c3 0x1aea672c1e105e1) (w 0x270a673c6630be6 0x2ad2674c3bb0772 0x85c2cc4ab58cc6 0x33b6033841499d7))) (q (q (w 0x136a43cc65910f1 0xaec48f4cef8cd2 0x542679c6cb19e3 0x21ca67ac0f7035e) (w 0x14f43604cd199a2 0x1c3c0eb4cf78bf2 0x33ee0d3815699f3 0x4f267ec3690739)) (q (w 0x6bc1d74cff80de 0x136423a84da9a03 0x341603f814c9a07 0xda41cf4d07835a) (w 0x342e1a4839e9a13 0x329a686c2b11315 0x16d433b4ca78caa 0x18426c4d0f8cba)))) (q (q (q (w 0xfdc26b4d1189aa 0x15ca68ac1271a27 0x33a443d4d1787ba 0x3466291892a99d3) (w 0x194a68dc3770755 0x19246884d1d8582 0x82c5874d1f8c7e 0x44c0a64b0f87f6)) (q (w 0x348e1ac8ce49a43 0x33a692c1e105ed 0x44407482d30952 0x8ac14583b29a4f) (w 0x344e08d8d129a53 0x1b02695c5570ae5 0xc1a239c47108e6 0x404696c2c306d2))) (q (q (w 0x34462538d109a5f 0x1a02698c5b90cf9 0xd241724d338b82 0x34de04480b09a6b) (w 0x7342b84d398926 0x34f610885989a77 0xc2269fc5110965 0x14cc26c4d4181ee)) (q (w 0x129c26c4d43894e 0x351e16b831a9a8b 0x26626a4c209045d 0xd841ce4d4b8cc2) (w 0x353e336831e9a9b 0x2a7a6a8c27d0be1 0x194418c4d538cce 0x355e104831a9aab))))) (q (q (q (q (w 0x19b402b805912e9 0x35366a6831492eb 0x356642f864f0635 0xb3c6adc65905ed) (w 0x78407482f69abb 0x4540a64d5f8cb2 0x59e0b380ce9ac3 0x16126b1c5a90b11)) (q (w 0x17842b74d658b52 0x35a60f08d5c9acf 0x23be16780d111dd 0x2d9a6b5c8fb0611) (w 0x28145298b678716 0x35b615b82ab049e 0x135c26c83fb1889 0x2444974c458cd2))) (q (q (w 0x3b43ba492f87f6 0x2d44d74d6f81ce 0xc14638830906c6 0x78416882f2935f) (w 0x24ee150893a9ae3 0x35ce10282a50461 0x165a6bac66b062d 0x19a44fc4d778cc6)) (q (w 0x10926bcc5990b36 0x167a6bdc44709d6 0x250a6bec5f30cc6 0x7f26bfc36d06de) (w 0x36062c2858904fa 0x1b826c1c55710bd 0x29a26c2c0d701be 0x23ec1834d878a22)))) (q (q (q (w 0xcb412748fb8202 0xac3708d7a9b13 0xb9435182e70d42 0x363608a83149b17) (w 0x363e01d80310451 0x2c52418c83105cd 0x1a8a58ac665094e 0x11ec26f4d91869a)) (q (w 0x291a6c9c09f07ea 0x138c0a84d9581e2 0x366620085489b2f 0xb0c163802f1749) (w 0x2e9625882e705d6 0x2e426c1c5b31b05 0x1a842238bd504b6 0x33e43914b918d46))) (q (q (w 0xb9412d86a699f3 0x1442644d9b869a 0x260a6cec1050612 0x202a4c1c3690a46) (w 0x70469a4d9f9326 0x12643194da1837a 0x369629188e29b47 0xc226d0cda10fb1)) (q (w 0x1f746d3c1c1037e 0x1daa6d4c0f7022a 0x3cc3b54dab824a 0x36be52685709b5b) (w 0x1f526d8c3e90b11 0xdec4234db38b82 0x36de0dd8a529b6b 0x36c60e181bf1b61))))))) (q (q (q (q (q (q (w 0x1f526dcc5071321 0x2bc43fc4dbb8b7a 0x168c0e181bd1b76 0x36f609589469b77) (w 0x2bc26ddcdbb0fd9 0xc6a6dfc1c3037a 0x36fc3fc4dc18252 0x371652982f09b87)) (q (w 0x36b26e3c63b019d 0xb3c18d820701d6 0x77c018822e9b93 0xc446d5cdab0063) (w 0x36b2188c0c11b76 0x304188831700be 0x36aa188c2cf1b92 0xc446dd80c10626))) (q (q (w 0xbcc4008db68627 0x36ae16783110c6a 0x80418a82870455 0x36ae1898dbb1b56) (w 0x36b6100838d0629 0xcf410380c30ed5 0x36b41278387062a 0x36ac01d82ef03b2)) (q (w 0x6ec188863f0626 0x334a177c2cf1002 0x70c0e087ed0932 0xc4e0ef8dc48623) (w 0x47c09282010ed6 0x199c48b8391062e 0x20040dd83111016 0x8aa188c2ef059e)))) (q (q (q (w 0x48c143876b03be 0x36ec1008b1b062e 0x18fe167866d1b7a 0x334e18881290fe1) (w 0xbbc40081bb0625 0xc4e18887f10c7e 0xcd412781d91b89 0xc4c3b584a9019e)) (q (w 0x36f431f8cd3063a 0x6ec18887f10cda 0xbbe17782cf1002 0xc46362851b098d) (w 0x1f52189c20d15a9 0x247426342ef85de 0x7040df8992866b 0x24761b08cce8c7f))) (q (q (w 0x369a497c075125d 0x11142084ad58202 0x19ee32b867a99a7 0x17046d5c6c70cf1) (w 0x197c32b87d51b6f 0x371622883dc9b77 0x192426f4dc9806a 0x192426c4dcb8d8a)) (q (w 0x1f746dd8d9e9b9b 0x367e0df81c105de 0x195c6d986cd0cf1 0x367e6cf87e10cbe) (w 0x368e0e181c11b45 0x1f542dc8db10ff9 0x36c66cf87f10b46 0x36ce34285230d5d))))) (q (q (q (q (w 0x19744058ca10ff9 0x1a146d14dbb8cb6 0x36ec33c86c71016 0x36c46cf87f10cae) (w 0x24026cfc7ed0fea 0x3443f68db18a22 0x153c28887ec9b77 0x341c3ca819f091a)) (q (w 0xbbc3ee830901ee 0x1a826e7c1c1037e 0x373c3ea4dd18bba 0x1f7456a87b51b76) (w 0x163256ac7f505de 0x30be2f38649185e 0x8142b785e11409 0x16bc323863703c2))) (q (q (w 0x3942d785990faa 0x1b1436086370c8e 0x19941cb81bb0be6 0x1fd456a87f10a76) (w 0x18fc4058ccf06c2 0x1ed417787dd1b3e 0x1b0461786be81cb 0x30be33281c3037e)) (q (w 0x1fe431d864d13a5 0xf8c2d284df0faa 0x180c303858d0b0e 0x201c0e181bf0bce) (w 0xf8c6b1458d9b3e 0x1634362864909be 0x14ec33281c3185e 0x333c1b08ad50fe2)))) (q (q (q (w 0x7040df830901ee 0x367c403863f1016 0x1ff22c6c2ef0fba 0x201a072c58d01ca) (w 0x16363fe8d9f0b52 0xf8c332853b1b95 0x202c07b83610bce 0xc2466785870b12)) (q (w 0x6fc3fe858d0c7e 0xbbc3ee81c30382 0x14ba2c6cad50fe2 0xe642a5854f08be) (w 0x1a0c31986a30936 0x1fb43b7851117ba 0xd84084853b0df6 0x18fc1848ccf1016))) (q (q (w 0x1c0e081bf0fea 0xbbc3ee81c30016 0x163433480e5025a 0x93a072cad50fe2) (w 0x1784297ca631ae2 0x784115856f040a 0x1f5415d86590aae 0x6ec2d185ab0ff2)) (q (w 0x1f846cf88071002 0x814297458d81ca 0x6ec15d85e10456 0x15bc07287e11002) (w 0x16cc2ab865903c2 0x2a9c3f0452f8faa 0x254040460781ca 0x18fe6df87ec8103)))))) (q (q (q (q (q (w 0x14be2c6852f0ff2 0x137a2c6c2051829 0x17cc2f249d381ee 0x6bc68d4aa78d96) (w 0x19641a88d7095ab 0x1f841ac860686a3 0xbbc3ee891d01ca 0x3943f083511276)) (q (w 0x3963ea88010376 0x2cec531837915b5 0x169431f41bb990e 0x14bc3fe80e50ff2) (w 0x27e2072cd9f100e 0x532177c59908ee 0x1daa1a8c11900ee 0x53418d807d05ae))) (q (q (w 0x14be335820906a2 0x181e15d85b70461 0x1f5231fc2bb0fa9 0x3946d0476b8a5e) (w 0x2b6e177885e9003 0x2cee03e81db0465 0x2eca5eec5f307f9 0x1f8419f880b0c7e)) (q (w 0x368c40082e50d0a 0x3943ec81bd0382 0xb5418b463f8fda 0x30be0f18570982b) (w 0x36fa643c6610cf9 0x7041744d1b8b56 0x358e07287d9037a 0x28226b8c0dd0969)))) (q (q (q (w 0x36862918d9f87d2 0x18ca6d1c2a313f5 0x19ac1894dbb8d16 0x132c57283348627) (w 0xc5418b80f70c9e 0xff2572c5230cd6 0x16d42f986790c72 0x6741d24dbf8d8e)) (q (w 0x2f762da8bdc9b9f 0x1ed2482c4e11209 0x13843fc87f51452 0x19e434087ed0caa) (w 0x197c07287d90b82 0x1f84366863f0fe2 0x2aaa3f8c7d51002 0x45c56547f98a22))) (q (q (w 0x374e03e81569597 0x1fb26eac03f07b9 0x2a1607287d9150a 0x370e2d185bd1b85) (w 0x6ac400827f0fc1 0xcfc40087e10faa 0x3943ec81bd05ca 0x4246d3427f8382)) (q (w 0x2e31f800b000e 0xaec3ee891d0755 0x16a43fe87d50a5e 0xfca297c7f1100e) (w 0x152420886ad0b0e 0x1d342ee841b17ea 0x2c37986f70ec2 0x8dc00381bf199e))))) (q (q (q (q (w 0x144434f8d1b0c7e 0x1a140e18633095e 0x1fc44038d630382 0x370c15d861e800f) (w 0x10642f387d50902 0x5343fe80670b0e 0x14bc00387dd0ed6 0x1a7c257833f0baa)) (q (w 0x358c068863305ca 0x6fc35486850d9e 0x1fc40e181bd0382 0x1ed46d480e50fb2) (w 0x1e3fa851104fe 0x2e40086cb0fc1 0x65c003880b04fe 0x1c005880a81cb))) (q (q (w 0x153c24687950366 0x1fd428887b501ca 0x1e54287ed04fe 0x1d5a005c3bd0aa9) (w 0xef43ac40e5877a 0x6fe1de875a837b 0x2c8a0e0c6631b7d 0x169455f41c38b4a)) (q (w 0x9fe2d28bcc846f 0x326a257c663182d 0x198c30a452f8cba 0x185632c8a208aab) (w 0x36f231fc65b1985 0x49c497474d8cda 0x1d662db8d728eaf 0x24da3adc5c51af5)))) (q (q (q (w 0x16dc2c647618c6a 0x1dae2d28bba8b1b 0x32023cac51518dd 0x1b2c0dd47b5802e) (w 0x1f561508d288377 0x26fa3ecc6691b25 0x199450047dd84a6 0x1fb60d48c788fc3)) (q (w 0x166e2cd86410b3d 0x357a2cfc65b194d 0x14545d647f185a6 0x1ff621f8be68feb) (w 0x236a400c51517e9 0x114c0bd48078a46 0x143c212480b889e 0x4a4422491d8a12))) (q (q (w 0x1b840de8632925f 0xfac1f4810305fe 0x334426284c711c2 0x12641e783d1000e) (w 0xba217fc4990966 0x12644e2493783a6 0x28063308678937f 0x7b2510c10111c5)) (q (w 0x361448e4a8587d2 0x2c8e00389c5096e 0x2eb625080fb0991 0x17045004bbb87d2) (w 0x7dc1918c74979b 0x2f9e0038309060e 0xc125fac5bf0455 0x161a60bc323064a)))))))) (q (q (q (q (q (q (q (w 0x273e13b8275139e 0x154c637c3e90b09 0x3206080813898f3 0x8ba64dc62d0969) (w 0x1df2653c077040e 0x14b2661c11b0222 0x153a667c7310ece 0x129c26f4d1b8a0e)) (q (w 0x69c0ca4d298cca 0x40c16583089abf 0x145452084b29ac7 0x1a8c0168bfe9ae7) (w 0x2ffe00384b50966 0x1c36886e701c1 0x243422f84169af7 0x3c46334d9387ca))) (q (q (w 0x369e2ff86c498cf 0x1f026d4c10f0f81 0x2a326dec113021a 0x2a3633185a10b9e) (w 0x36fe31e86351aad 0x40408181051af5 0x13b427985489b87 0x37661a586a29baf)) (q (w 0x36223cbc1990f2d 0x5dc0bc829104d2 0x422134c191127e 0x36261838305009a) (w 0x376e02f806309ad 0x250a6eec8f90d61 0x377e00385270a52 0x152a6f0c5ab0821)))) (q (q (q (w 0x26f26f1c54d087e 0x1c51b4de58b4a 0x2b460038ad0946f 0x32368c0070da1) (w 0x1c36a400d800e 0x26b600389ac8dab 0x1b5a370c0070dc1 0x1c36e46d7800e)) (q (w 0x1c9600387248dbb 0x1c8a393c0070e4d 0x1c36d4723800e 0x8fe003823e8db7) (w 0x2dba444c0071111 0x1c4a14b6f800e 0x1bae00386ea9287 0x31d2159c0070565))) (q (q (w 0x1c65e4c75800e 0x26be00389ae997b 0x2e926bfc0071afd 0x1c4184ba5800e) (w 0x362e0038d8a9063 0x36125c8c0071721 0x1c67c4d85800e 0x33e62418942800f)) (q (w 0x379e03b82070461 0x321c33e865d10a5 0x225427087c29bd3 0x39c076888e9bd7) (w 0x1b7438d81fe9bdb 0x37c636e87249bdf 0x250a6f9c70b03ad 0x16e46434df5853a))))) (q (q (q (q (w 0x23cc18d4df79b7e 0x8242d985989bf3 0x36142124dfb8aae 0x37fe300861e9bfb) (w 0x6cc700c07f02a9 0x1c8c38c81fc9c07 0x381e2df8d4a9c0b 0x233a704c55315e1)) (q (w 0x1f02705c65b0cba 0x22e400f80150036 0x383e37084249c1b 0xbcc57d82d30f21) (w 0x12e41718a649c23 0xdbc4e84e138a22 0x48c26c4e1583ee 0x250a70bc4a90cda))) (q (q (w 0x1a9c34486870bae 0xcc1154e198d46 0x9ac0bf4e1b8462 0x71c4da426d84da) (w 0xc6270ec59b136b 0x387e3288643023a 0x145e39787650a2d 0xac2bb44f189e2)) (q (w 0xec23b2c2e505ce 0x15aa131c26b04c6 0xf3c2d584b705c6 0x7e42f5858a8ad7) (w 0x1d546c280e507d6 0x13120fcc943084a 0x6f2710c52907ca 0x388e1f483eb1b0a)))) (q (q (q (w 0xb92499c6d51265 0xfec2ce4e2583a2 0x35ea713c6690416 0x14743aa4e29816a) (w 0x9dc2f74e2b8a42 0x279610089e49c5b 0x38be33083150632 0x279618a89e510f9)) (q (w 0x355a718c3c91c1d 0x4041834d578cd6 0x8242d04e338586 0x38de15d88249c6b) (w 0x10b42b68dd50add 0x37ea6eac5d10b9a 0x148c4704dfb8cd6 0x36fe08e8dbe9c73))) (q (q (w 0x230a71dc05913f1 0x19ac5a94e3d8ae2 0x38fe2d7859896a7 0x33aa720c5b30add) (w 0x33ae2e885cf0446 0x390e2cc80630b2d 0x2092722c5d10b9e 0x3bc0a64e47843a)) (q (w 0x392e07787ce9c93 0x1682726c27d03fd 0x47418d4e4f93f2 0x1a1429182fe9ca3) (w 0x395647e88569ca7 0x395e0aa80c102ad 0x396608781190e7d 0x4e272dcad10d61)))))) (q (q (q (q (q (w 0xc5c42b4e5d81ba 0x297652e85709cbf 0x384e2888e130965 0x21d2730c3450e49) (w 0x198c35e4e63868a 0x399e1f1859a9ccb 0x148c734c1011ad5 0x165c0f98669115a)) (q (w 0x39ae2e885cf0b36 0x2a02736c72717f9 0x29da540c31f07c6 0x18ca737c3090c62) (w 0x3b40a64e718172 0x1cfc72c89569ce7 0x39d608184c692af 0x39de07480f10e7d))) (q (q (w 0x39e602f805b1abd 0x2b5a73dc3cf1185 0x126444f4ad780be 0x18402e89d49cfb) (w 0xf1c1e78e3c9cff 0x146c54f4e3d8b9a 0x39fa54fc5cf0ba6 0x269a73fc24b0352)) (q (w 0x34f2740c5230202 0x39144fc4d3d87f6 0x3a0e2db88249c8b 0x1664104897110ad) (w 0xa6429188ad0cd2 0x21b42e885cf104a 0x25043624e859c6e 0x174c74288d70cc6)))) (q (q (q (w 0x38dc43685cf0532 0x3a1615e87ae9283 0x21b44a08e87833e 0x20942db88251c6e) (w 0x249c2b749419172 0x1734126824b1186 0x173c5a949278ba2 0x39fc6bc4b538ba2)) (q (w 0x67c3d784330b36 0x2d4c42b83690746 0x17442e78e8311ae 0x38dc43688b90532) (w 0x29bc1824e7f904a 0xda473f81f31d13 0x2d4c42b894111ae 0x38dc4368e83104a))) (q (q (w 0x20fc72582f09283 0xe8c4e8833f033a 0x16641b081f3073a 0x250433186c519d6) (w 0x22e47418b5310ae 0xa642e885cf0ba6 0x25064128e3710da 0x33ae0808b7d14ed)) (q (w 0x198c46b836912a1 0x3a0c5a9859910ae 0x173c03183fb115a 0x209471b886d0ba2) (w 0x25461f189410a36 0x235a73fc53b1281 0x21b473f8e8b9352 0x7cc4a0851b1c6e))))) (q (q (q (q (w 0x19a42e785d10b32 0x67445c4e7f9d06 0x65c0aa87cf1d1b 0x89c18a83610746) (w 0x39fc42b820916a6 0xccc4a889f9099e 0x38dc43682990866 0x38d2113c941104a)) (q (w 0x133e2e885cf0cd6 0x25462e78e830b35 0x7cc10e8d771d15 0x173c267885712a2) (w 0x209471b886d0ba2 0x89e11389410a36 0x38dc4368e871171 0xa641b489418746))) (q (q (w 0x38d671b886d12a3 0x19b44568e391171 0x3a1273fce3510ae 0x3a163e78e838332) (w 0xd8471b886d1b1a 0x38dc4368299074a 0xbd454883149d17 0xcfc1cc8349107e)) (q (w 0xd846c687cf1d16 0x21b471a88571cfe 0x2a4632286351c6e 0x4da71ac33f17c1) (w 0x38d43e781010da6 0x38dc436833f0732 0x232c595889e8da7 0x235c33288ad044e)))) (q (q (q (w 0xc0c5a24e7f9522 0x215c33288ad1cfe 0x249c54888d70cce 0x39fe11388cb0c6a) (w 0xe8c1ce8e351d09 0x18d432282991cfe 0x386273fce3710da 0xfbc27a852d0a86)) (q (w 0x128426484c70c66 0x221c18481fb0dae 0x8fc3b387230aa6 0xc0c4d74e858b86) (w 0x7440e98e85020a 0xe9417282e706c6 0xa6444385c3073a 0x89c46582c318e2))) (q (q (w 0xd24742ce3710da 0x34d2745ce3710da 0x3a2c461856f039a 0x215c73f883f0586) (w 0x235c3328667115a 0x17442e686351522 0x397a548ce3710da 0x73417282c10586)) (q (w 0x5fc15e88ea9cbf 0x29a44bd850701a2 0x15c41e3889f06be 0xe941b081971cbe) (w 0x17341268245073a 0xb7471b886d0532 0x38dc4368a910692 0x397e71e889e91d7))))))) (q (q (q (q (q (q (w 0x39fe71b834910d9 0x31961b48c6511ad 0x6743e78d8d10ae 0x22e41b085cf0ba6) (w 0xa6473f839d074a 0x3a2e71b886d1522 0x1f3c1a48e830749 0xa641b488571b1a)) (q (w 0x3a3e1b08e3710da 0xa64743ce870745 0x3a4645c8e3710da 0x215c749cd8d0f9d) (w 0x39fc1d28e85033a 0x22e474883611d1e 0x23ac4618e8b115a 0x23ae71b886d0532))) (q (q (w 0x434742c1df0e7d 0x341c11781131d17 0x67c3d780ef00fe 0x38dc4368299074a) (w 0x3a3c6e787ce9d1f 0x38dc43682991172 0xc5a747c8eb107e 0x19644934e91859e)) (q (w 0x49439f49279186 0x3a5618d88df023e 0x24a449185eb1bbd 0x1a1474a885706d2) (w 0x38dc43688870b86 0xc2a74bc2271196 0x14b274cc1c30986 0x2ffc1f785110a1a)))) (q (q (q (w 0x18cc16583010992 0x38dc43688870b86 0x89c46581fb03ee 0x159c1eb81d48603) (w 0xc0434c869b1bca 0x1c8c11f870f0ece 0x154c2e18e9903ee 0xd2c11388cb0b4a)) (q (w 0x236c71b886d0686 0x22e2180c2271196 0xe64362851b1506 0x173c2e9830106c2) (w 0x215c46b8e3710da 0xd0c3fa8e971d2a 0x18f473e889f0696 0x169441f8e3710da))) (q (q (w 0xc0619f82271196 0x39f434cc0f71601 0x232c167831b0d37 0x33aa3b3c8ad044e) (w 0x38d436987cf07d2 0x752369c2271196 0x7341174de58056 0x146c2a688b89cfb)) (q (w 0xda41cc88d70d8a 0x3a562e785d306c2 0x1f3c0a682ed045d 0xc1c0cb80f70202) (w 0x38dc43682990746 0x1d9c42b86d30582 0x22b44938e8f0602 0xbb654888eb107e))))) (q (q (q (q (w 0x34403b8c810f9d 0x88457d82f10e7e 0x31dc3524e9780ce 0xda474a825d047e) (w 0x39f4176856706c6 0xb4c6388c6f1d2e 0x1d9c42b86d30582 0x22b4747833f0602)) (q (w 0x2a4471b886d0b86 0x20fc49385a50aa6 0xbb611388cb11d6 0x173c2e9836118c9) (w 0x96412e85668603 0x1d9e08b814c8da7 0x6643e78c6581de 0xe8c0cb82bd0f5e))) (q (q (w 0x38dc43682990602 0x3a141174e7d907e 0xc6c09182cf0e9a 0x2a4473e8857059e) (w 0x39f617688eb107e 0x1eba6e0c2cf1b81 0x1cfc3e780750332 0x2bec17880eb01de)) (q (w 0xc041ce83a3067e 0x39f41108dc110ae 0x2a44475883f05da 0xbb671b886d0532) (w 0xc041b4866511ad 0xd841a4839c8603 0x174c4f586bd107e 0x21b432d82990b9e)))) (q (q (q (w 0xbb446986c71c6e 0x37061c88d8c9523 0x21b273ec19d0745 0x22b250ace37142a) (w 0x89c46584e11942 0x28543e74e859172 0x285644f88b91d0a 0xd84747c1290629)) (q (w 0x215c14c84e50746 0x234c54888d7142a 0x21b40ce812d05da 0x1c9a50ac8b91c6e) (w 0x363274ac341068e 0x3a143e74e9786c2 0xbb4469889f142a 0x236a50aca9111ae))) (q (q (w 0xdc0bc4e8591d2 0x296439f850702f6 0x47c0928181030a 0xc6c1af883f113e) (w 0x321c31e8657062e 0x21b412682450cc2 0x195c50f883e806f 0x22e20bdce3710da)) (q (w 0x19f432f88ad1d02 0x227c0bd8e3710da 0x235c50a803710ae 0x38dc17688d31522) (w 0x5ee1a48cfc806f 0x18f41afc1150635 0x20fa74cc661190e 0x21b414c865702f6)))))) (q (q (q (q (q (w 0xa640bd4e9b9c6e 0x3a7e07782f69d3b 0x3a7c11080ef19f5 0x19f432288eb107e) (w 0x1f3c74c88571d36 0xbb44698a15006e 0x296201bca9111ae 0xfa456942ed8a22)) (q (w 0xfc40828af491d7 0xde01b8824942b 0x22b41f4890d113d 0x1af436086650a36) (w 0x89c46585cf0ba6 0x2a441b08e869523 0x209471b886d0532 0x2b4e073873e9523))) (q (q (w 0x2bd6073810d1a0d 0x185e01b86171521 0x2a46343850d0d3d 0x209230bc6171171) (w 0x3a3c42b4cfb8b82 0xbca743c36106d2 0xe8a747c6350c8a 0x3a0e3e788251d06)) (q (w 0x3a663d782bd1049 0x315e26d8c57029d 0xa644128e871281 0x185c46b8e3710da) (w 0xa6471a839c9283 0x3a6271ace3710da 0x38d47414e878332 0xc5418d83610c6a)))) (q (q (q (w 0x1a6c71b886d0532 0x250445682271196 0xd2474383a48d37 0x38dc436883f0532) (w 0x353271ac69b0f9e 0xa6471a81150692 0x38dc436869b107e 0x1a6c4a888568d37)) (q (w 0x38dc436861711ae 0xd84749469b904a 0xe941ce88570332 0x38dc436829919fa) (w 0xaf43d7861711ae 0x377c4954951904a 0xb3c1a183cb10ae 0x25441a486d3107e))) (q (q (w 0x230c2a98c790bd6 0x232c44385c30b7a 0x1a6c4a088ad044e 0x21b401b85a3104a) (w 0xde30b88d71c6e 0x55456b811d0429 0x15c10d82128c2f 0x87410b856e8437)) (q (w 0x1a6e01b85d10b9a 0xffa4a0c7270f15 0x16a4465495180c6 0x3536723803699fb) (w 0x18ac71e81cd05c9 0x14441a486a31b0e 0x35346ea8659107e 0x38dc43688b9113e))))) (q (q (q (q (w 0x38d649388249a9b 0x1b940cf819d00e1 0x121c36a83a50832 0x74c4d6849d1cfe) (w 0xf3c1f685691646 0x227c14c88870b86 0x70c55f84650aa6 0x38dc43688b90b4a)) (q (w 0x89c4658d4d1186 0x397a591c03703e6 0x391e01b821d042e 0xbc406885111425) (w 0x22e46a688c3113e 0xdc10b8b23107e 0xcfc7238d869647 0x209445c889f1646))) (q (q (w 0x314079873e9647 0x198416789c10ca6 0x174412585d3042a 0x234c32b8217044e) (w 0x392a6a6c0371646 0x21b45218e47833a 0x1f3a521c8b91c6e 0xc0445680ef11ea)) (q (w 0x21b40688e471486 0x353410388571c6e 0x373a521c0371172 0x22e471b886d0532) (w 0x85c52182f1067e 0x2d144564d4d806e 0x19f46a687cf09c2 0x249c52182f70c8a)))) (q (q (q (w 0x89c0f988cb0cae 0x85c10e8b2311a6 0xa645034a43806e 0x392e71b886d1a9b) (w 0x19cc33884e10955 0xb6c725819715ae 0x174c17e8215002e 0x174421b824d0496)) (q (w 0xdc59188d3044e 0x230a255ca43107e 0x19c6339869b168a 0xdc0f982271196) (w 0x1cfa339cb2311a6 0x19cc0ab8e5701da 0x92c113821b115a 0xdc2558857040e))) (q (q (w 0x138430b4673832e 0x89c10d81970ce6 0xdc59188d30496 0x18ec0c18aa08c2f) (w 0x4742708c8702aa 0x87412582270436 0x12ac42b8661006e 0xe820c1cb2311a6)) (q (w 0x185c14c8aa106c2 0xdc10e8c870692 0x2c8c46984ab10ae 0x38dc4368a43107e) (w 0x19c42558857022a 0x89c4658183115a 0xdc59188d303e6 0x126471e84b28307)))))))))) (q (q (q (q (w 0x22e444f88ad0a22 0x234c0c1868109c2 0xdc10b821d1646 0x290c527883e8307) (w 0x87410b889f1c7a 0x14440c187cf006e 0xde412889f1172 0x18720c1c6850d41)) (q (w 0x86e2e685cf006e 0x248210ec0dd198d 0xe8606e8227879e 0x86a255c65f1579) (w 0x1b1c10d46178d9a 0x232c650889e8437 0x22b42e785d10a5e 0x86c46b86570956))) (q (q (w 0x19c62c9889e8957 0x235c30b886d0692 0x22e4255883f0436 0x360436e871a8437) (w 0x173c0ce8a308957 0x185c43680370b9a 0x22e444f821b0f9e 0x185e2858ad08437)) (q (w 0x159210dccfb0435 0x18b46374673879e 0x3744bd469b91b6 0x28c602e83fe9243) (w 0x173436588851049 0x199c53d4885806e 0x22b2521c5cf0ba6 0x1b04332851b1b3e)))) (q (q (q (w 0x173c2e983850d7a 0x290c42b88851196 0x1b415945d38d96 0xc1c2c18c1f082e) (w 0x170c4e8892311d2 0x31d2442c2c3110e 0x227a521c0d901a6 0xacc3914a7b879e)) (q (w 0x249c53d8de09543 0xf8c10d88d30902 0x73451c889e94f7 0x1c8a55ec5cd0ae2) (w 0xacc49e82e704b2 0x221c2e1806d0262 0x2af44614ad78586 0x105c20985ab078e))) (q (q (w 0xc241b7836d15ae 0x389c6bc81f313a2 0x173c53d883f0586 0x234c24085d10866) (w 0x19a469e83e30436 0x39ac1f18a0b115a 0xdc30f85d10496 0x235c17e85cd0b9e)) (w 0xa7b8ba6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32040223829836485148057604),(5,222108194734179),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,8560104494653659848837),(27,1925297),(64,6457045051565979779204),(93,155037179535383),(101,1121523314164293729),(102,12950091770787864870978),(114,218259904036963),(161,720660063086346249),(179,8080619758073133826195),(189,571992890495377456),(190,923346238124015764),(193,8523710524),(221,9408893426019696132256),(222,224307217989731),(223,216060880781411),(224,17114800359),(225,544992186539229222),(234,1315079681447600132),(235,1315106069726666756),(245,810742502202318980),(246,391859901523484697),(247,1026918033095172228),(248,1026919682631049348),(252,778587062877608577486785420080947178257873043168740868117),(254,1324087980348203014),(255,1324114368627269638),(264,819750800968704134),(265,1035923583082487942),(266,1035927981531652230),(269,2040043),(270,454910297111961625),(275,55531176370196),(283,544996034964398118),(287,1769972931565568044),(305,9445800424966601416864),(308,4746633559128831132590811559149716),(310,1067474069577007252),(317,30239925592079),(319,544992186538844167),(327,609136625549358428175966994566),(339,1153050160420634769),(345,14647012062339038109700),(358,14905230450026009223186),(365,837769598330101906),(374,436895897461628953),(375,609136625549358436973200851078),(376,103366241058964),(381,12148121733),(383,38387896201707409774387255),(384,1058464114294644791),(392,631424986976139899957829845014),(393,8781695141208258961583),(394,104465886920854),(398,1107989974220185750),(409,14966907031),(410,572017632124526614),(412,9076897086833086128283),(413,311992929939422362203222278210),(424,6752269527285920596103),(431,1107986125593821337),(443,1053948428495978658),(444,9408893426020367302818),(464,454911396824915993),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,57181383442509),(492,11953940565911115702276),(494,13691822212),(495,8634103167071704154309),(496,15302434948),(505,12027736550504854511622),(510,9408961004756541432034),(511,126457663250566),(528,815208713937453141),(530,15053020595190753755202),(532,923326993851793540),(533,140202498285778),(535,932334193106534532),(538,986377388634980484),(540,119860593524899),(563,38387453479846891496267846),(565,846776247359185044),(566,10810269458237556883522),(569,1153061706366836926),(575,127008023109777),(594,15052948535398095282194),(597,2109625644049131934423140899274756),(599,1148554809681100897),(615,1058472919314129065),(619,999917878962077846),(622,495453140528439366),(632,262472305979644112343537303579),(641,76774685648313290471948430),(651,262472305979671137239970709570),(663,9187550532977523703905),(682,1148544913740587177),(693,36573990994972750910038069),(696,1062977070777794724),(699,30225580658762184805892100),(710,1108012515215138985),(711,131407277514886),(712,1121500773102272665),(713,69825498619964),(717,1071984270166769830),(719,17114800357),(745,140203504705561),(750,1639370194458083372),(754,77380034159485224383545516),(758,1648386740300070990),(759,1648378493358686254),(760,1648386740299874350),(768,1144045712428351662),(771,1040437628137422984),(777,77682671420237203461447816),(778,125906363785389),(779,2576140873485902440565880637571116),(781,77380034159485224383807692),(799,9408965514402811355326),(824,129201139884092),(825,486445941139456085),(829,1153058408234393753),(831,9371909829038640128025),(832,140754200363224),(841,869299194305052817),(842,936832844864536709),(844,83020040822866),(845,495453140528382039),(850,1765480330611507246),(859,864795044384964763),(864,1153061708313116862),(865,131401304367238),(872,1751936540138848260),(873,468429893160902701),(874,1769950938648330244),(875,1787965337157812228),(876,9076770979996205498463),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(884,3252501),(885,25389877416323669033009156),(886,3318037),(887,3350805),(888,3186967),(890,3252503),(892,9187541525778134745284),(893,3350807),(894,3219739),(896,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(910,3350823),(911,14646976032994075500562),(912,14757656497436332810258),(913,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(919,14352044320389790793794),(920,14499618272979467206722),(921,14794766178158820032578),(922,14314961665113761153068),(926,3350847),(927,129202415255684),(929,3252549),(930,3318085),(933,3252551),(934,968374537145360519),(935,3318087),(936,14942340130748496445506),(937,14647120165776485146642),(938,14610298737421724516418),(939,1040449722765156487),(940,127005338443912),(941,15053034108739421585474),(942,12433582936723997425730),(944,135802303979668),(945,3318111),(946,247607957346947703477347958790),(947,968361891083747464),(949,544994935452770340),(950,80273342496875),(952,92368775725188),(953,1026900988382969956),(954,80273342496852),(955,864771401797632064),(958,1143994578694602878),(964,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,684627416702812184),(970,6778691661),(971,292766964148019217),(976,9408902454111483855017),(977,1121499673590669445),(986,9187514495383337353363),(992,80273342496864),(1002,77379812613877415105822880),(1004,571993285661066193087746924678),(1006,57181383041069),(1008,5172633490890096238072543470485671),(1010,136347495702621),(1011,810728206269186100),(1013,8634116662475879710870),(1014,62871226962398830050476096),(1016,1031423831812808851),(1018,57181383336013),(1020,436895897126084628),(1022,468429892288651341),(1024,5704917069),(1027,572013784035156050),(1029,923346238124064922),(1035,73752924623199417563578428),(1048,2150098844208105591415719610859524),(1059,9076653868811560542377),(1060,1117015317564457080),(1071,8560329705973257527465),(1082,32989040254996),(1084,1031423831812767891),(1086,77077654900915705845399702),(1087,6174761020),(1088,1035926876180766772),(1090,2620510441551797329448424545082052505296609305),(1092,14647138180723541983236),(1093,1144039658134085701),(1095,1116972980930379896),(1097,9002835366219214913669),(1133,56631157776466),(1134,463924093772251215),(1135,103366241099909),(1136,8523595838),(1137,51682885672982),(1138,779213455983067284),(1139,59379802611780),(1140,69825297276990),(1141,468430992404308006),(1142,382838957366747161),(1143,1098984424232886293),(1144,113260906021007),(1145,1071984270166614182),(1146,391843406298685460),(1147,17593863946257),(1148,67624126308374),(1149,423386197889835033),(1150,34088551882774),(1151,9371810785588281720979),(1152,50583374045204),(1153,9408839395470833500310),(1154,1148554808607260825),(1155,1053948428361777314),(1156,84122774044758),(1157,1148553160883421371),(1158,51682885673030),(1159,55531511914556),(1160,54432134520902),(1161,140200014823574),(1162,468429892154327076),(1163,140200014921878),(1164,1049444274347475008),(1165,8523726942),(1166,123314344747336099095494722),(1167,1153061705292841113),(1168,382843355748802585),(1169,8523726910),(1170,140200014946454),(1171,1058473467928977508),(1172,572024229194113079),(1173,69825297129527),(1174,454914145603756037),(1175,968379483134885942),(1176,1026887242541228128),(1177,19949268380100378662846468),(1178,855768601864618126),(1179,454892702778163205),(1180,84122707067016),(1181,8633945523490613698722),(1182,30240126828564),(1183,999883789940473998),(1184,1652879341253935148),(1185,262470492037476332793191841836),(1186,1148549309102653602),(1187,9076622340864785694855),(1188,1040437078246555702),(1189,134153036538003),(1190,9076901584935490994326),(1191,1148522370866495638),(1192,126457663250599),(1193,855784545856962695),(1194,106115154387079),(1195,74357608731798882516779140),(1196,468429891147554852),(1197,84122639433780),(1198,1108020210789826710),(1199,1098981675453816980),(1200,1053947328648847525),(1201,945853788350218387),(1202,945856537129287827),(1203,8781695141206178586793),(1204,855784546259771542),(1205,9408893424920318804130),(1206,1107991623487602838),(1207,1044941227764777096),(1208,571992890495336480),(1209,69825498669118),(1210,7969961814377993674887),(1211,869278850789572744),(1212,1148518522240155798),(1213,382843355748802580),(1214,8560329678483520290951),(1215,1144045712428294318),(1216,1153027620230996128),(1217,4685909891719199383574),(1218,968374537145335958),(1219,118208439959606),(1220,9371635123209427206198),(1221,1153052362061488304),(1222,1040449173949046870),(1223,9003056068993060806820),(1224,8523579452),(1225,571992890495352870),(1226,609133602681335011797570863156),(1227,47834460635158),(1228,1121531562716602584),(1229,69825162911797),(1230,972865490711019653),(1231,141303955308628),(1232,74357940935341591244529842),(1233,45633759518740),(1234,274854729019115366590001463342),(1235,572008834085085206),(1236,572008834085085222),(1237,81919790981202),(1238,262468981064678267941168398340),(1239,144296838723723621971026709771024144056324),(1240,83018967040070),(1241,53332488224785),(1242,8634116660276118233255),(1243,67077457584181),(1244,91812912316438),(1245,32989040255012),(1246,3984965149814021595204),(1247,55531511930965),(1248,1121496924677243028),(1249,572010484829143110),(1250,55531511914578),(1251,55531847458898),(1252,864795044452089920),(1253,8560081976655388745861),(1254,75318694191124),(1255,3837386668333064380454),(1256,34088551882790),(1257,9076798001593970114583),(1258,628940642424331266672850813070),(1259,468429892288643142),(1260,81919790981188),(1261,609140252437304072374580330644),(1262,15905800284),(1263,1144039658134380649),(1264,1026920778719633462),(1265,4058752127208035762198),(1266,631420149206578397316054794390),(1267,8523710556),(1268,571992890495377446),(1269,1153058410315186357),(1270,1153058410180968679),(1271,999905232900243598),(1272,1026926273861558336),(1273,90713266470932),(1274,67076383842357),(1275,436900847075991577),(1276,117661570228358),(1277,7674638264415596716168),(1278,77380034150470326601253037),(1279,391847256132993049),(1280,1153058410180968631),(1281,1153058409375514776),(1282,1148555905367113890),(1283,35737685065760),(1284,423386198426705945),(1285,4685909891719534927897),(1286,12684574812),(1287,1153050160420749474),(1288,59379802611732),(1289,55531511914516),(1290,3837386685925653004295),(1291,414377898519330836),(1292,114905475416096),(1293,1153058410315186405),(1294,73753035317191151377662044),(1295,382841706145816601),(1296,423386199433338905),(1297,572010484694786101),(1298,1121523316177813670),(1299,454914145603985433),(1300,454916894383054873),(1301,59380138156052),(1302,486442091774648345),(1303,999903583431557270),(1304,126457663250575),(1305,1026919676791791668),(1306,105011884277870),(1307,314473646127153998484904353836),(1308,382836208453320729),(1309,1071984268623085677),(1310,1098981675453816996),(1311,1026920776303419446),(1312,67076383940677),(1313,144296838723706290810587421937615168020501),(1314,810727104274112564),(1315,1098977826827509908),(1316,53332018855968),(1317,1144031964371361887),(1318,15905554492),(1319,414377899526103065),(1320,572024229395554366),(1321,1053946228801650850),(1322,8412580039323250327572),(1323,67623992074260),(1324,414377899324776473),(1325,7084360464602545954841),(1326,71335183677927803335647252),(1327,382835108740366361),(1328,486445941139210300),(1329,8633945525140149616802),(1330,6174695484),(1331,8117414164280642797713),(1332,50583239688252),(1333,1126004373065261234),(1334,92368640614409),(1335,69825297104947),(1336,436895898602676292),(1337,999903581619536019),(1338,869298094457880736),(1339,391858252256043033),(1340,869299193499615293),(1341,71032952232047288550613017),(1342,436896998315434009),(1343,572010484829167686),(1344,609126650398519927660924878935),(1345,53332622876704),(1346,463918596079673369),(1347,9408965512754617868478),(1348,9187586568371679445144),(1349,1121531562716496053),(1350,631419243840446821342454792354),(1351,436900845532217353),(1352,7248502869),(1353,30240126844950),(1354,45633423851542),(1355,391851654179504153),(1356,47833453846550),(1357,117661570228391),(1358,7674606730971398152334),(1359,1148553160681775199),(1360,2150098843603716468584700197396484),(1361,238708374114467845),(1362,105007723020320),(1363,631420150756321103077707219116),(1364,7674638263316085088398),(1365,50581561843732),(1366,572010485164728400),(1367,7674624745369370738828),(1368,572010485164728352),(1369,9003074083391569952837),(1370,631420755293017883389604470946),(1371,9371972879434899955794),(1372,8412580035474758303764),(1373,720660062952030231),(1374,71032952223041735744725017),(1375,495453140528439334),(1376,990912327162527892),(1377,855771900198150286),(1378,7674638252319962136712),(1379,752170961121763381),(1380,1157564758922084416),(1381,118761685459092),(1382,1107994922022486151),(1383,67076719550524),(1384,314470321470415540720478142508),(1385,1058430035071910020),(1386,70729281737441757120184473),(1387,581849349917893705504368287753),(1388,73752444805181622010978437),(1389,4990047236500344315675665480597638),(1390,77379886400858108460286112),(1391,9445786914167584997536),(1392,118209782243481),(1393,9076870067985174544455),(1394,69822476669742844266422359),(1395,12818833502),(1396,1107986125592780823),(1397,972865490711134341),(1398,136904701681880),(1399,140754200355032),(1400,468429893161099300),(1401,77379886400860857709117600),(1402,92919001407633),(1403,56631157776406),(1404,1148524020133937318),(1405,103366240837765),(1406,990895284665188500),(1407,1121499673590669476),(1408,56630687973398),(1409,9076843046387410083975),(1410,8191210148874247389319),(1411,9445881518900173889726),(1412,124807187701924),(1413,124806717800596),(1414,9408911461862038323366),(1415,1040457422433755271),(1416,1040432131183132807),(1417,8191210148874247389329),(1418,1148538315999994054),(1419,1031423832416747653),(1420,1108016912255041711),(1421,1107986125795221654),(1422,1040435979809628310),(1423,999899734335553686),(1424,77077654900917355112841366),(1426,468430992874070054),(1427,9408893446911222489250),(1428,6494006103054195196039),(1429,56630687997974),(1430,1121500773102297223),(1431,9445881518900173586611),(1432,9076870068535266418886),(1433,106115154362518),(1434,73753035317191152250495140),(1435,77380661402821425928437922),(1436,140200014946457),(1437,8560081978854747611269),(1438,633902378211967181993612247202),(1439,1121500773102297238),(1440,1153058409375260853),(1441,1098984424098644121),(1442,56631627538470),(1443,125352446599252),(1444,63777589254200074196631684),(1445,1026919679208005684),(1446,9408893446910551335048),(1447,1148544910586355878),(1448,633902377658542324192136994978),(1449,1058473471284535465),(1450,131407076188294),(1451,1148544913941913769),(1452,532369531816794499237045960839),(1453,486445941139406884),(1454,743151119899574340),(1455,56826191711672146827321412),(1456,1108003718585311413),(1457,869298093987987519),(1458,815233455163998292),(1459,1148555356550946997),(1460,968371786755506323),(1461,14429888659),(1462,9150454357554480742416),(1463,25994340335139282386731012),(1464,2287643990609495269397),(1465,34088551628819),(1466,34088551653395),(1467,4501496501875354673202),(1468,53332421550148),(1469,572010485097603104),(1470,45633893752854),(1471,3394583749619435618324),(1472,8191210140627239051399),(1473,105563921317904),(1474,981897982156210240),(1475,7674638256168252801157),(1476,69822679752751),(1477,1148524020469465248),(1478,6494033124651959435400),(1479,6494033124651959386247),(1480,302089409145388850703717744677),(1481,876604),(1482,876636),(1483,1315111018065862660),(1484,549493036112371767),(1485,6174507067),(1486,9408965508355497582782),(1487,1117010915222388856),(1488,69827176046639),(1489,6174711875),(1490,1886474563802689492889026456379398),(1491,9408839382824302059682),(1492,30239858483222),(1493,50581897322528),(1494,47833453633555),(1495,6174548027),(1496,53332622385169),(1497,140200686092464),(1498,1004420927289540672),(1499,468430992672219143),(1500,31435871794158843363450912),(1501,56630687506451),(1502,468430992672809039),(1503,3837377684772437008389),(1504,9445881511203122577584),(1505,486445941273698372),(1506,9445881489759759950000),(1507,8523702366),(1508,69825297129531),(1509,3837377684776262672452),(1510,1153058410180567209),(1511,572024229395554336),(1512,123314455468331288261861442),(1513,69823350923296),(1514,4021845122763840700453),(1515,108312969494662),(1516,468427692124020744),(1517,414377900465856589),(1518,140204444541154),(1519,14966317118),(1520,1098981675319574681),(1521,9076766462650871070886),(1522,9408965512753543913662),(1523,144296838723713718450712426721678192689156),(1524,9408947493956987895931),(1525,1783486482179801134),(1526,58830852235332),(1527,69826370846779),(1528,932341890627543180),(1529,131404458352762),(1530,9187509969790390550692),(1531,9408947485158948700322),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,1837529677708247086),(1535,166075409194554278433489542603624016920582),(1536,571992890025566240),(1537,9076843046387410460847),(1538,981902380337037398),(1539,12684615772),(1540,9408947493957323702462),(1541,50583642480708),(1542,74961370777932934717407352),(1543,468429891281420293),(1544,999917878961684551),(1545,53332488609824),(1546,1107989974488637606),(1547,33539064520742),(1548,77380661402821424921804962),(1549,633902378211967181994618953890),(1550,122408425186410819356295234),(1551,119688342092277903713206338),(1552,122609975935060),(1553,140202162446514),(1554,436899746557460497),(1555,1053948428160475298),(1556,53332622442513),(1557,134153036538019),(1558,1130537659036631188),(1559,8707908163811694420101),(1560,609136625549340423124380074134),(1561,103910023536708),(1562,67102983767830900373586054),(1563,106115020128404),(1564,1153027620096704657),(1565,134153372082339),(1566,92369245626500),(1567,986391683225780364),(1568,122602056712224),(1569,12684460124),(1570,69823657410009289765077124),(1571,140202162446517),(1572,936844940499099788),(1573,1153061709118619823),(1574,6493974569610130817159),(1575,1148554810553598168),(1576,126455112196167),(1577,1842000837849948164),(1578,468429892288561160),(1579,40878426359450087458638480498427609236),(1580,11275083869),(1581,17593863946247),(1582,364830604627484694),(1583,1044961021390258340),(1584,753731),(1585,468430992874135631),(1586,968373436425642120),(1587,7969808679346279424133),(1588,616568497025317755590928416865),(1589,3837386691975785865248),(1590,468430991464718404),(1591,495453140528414807),(1592,463906499438460975),(1593,463901001544548359),(1594,144296838723706290810476723457673614475268),(1595,468430992672694351),(1596,495453140528439383),(1597,140204444549336),(1598,122602056810576),(1599,74357424381469331744276614),(1600,391843405828882440),(1601,6198795139783477764230),(1602,495453140528414799),(1603,1121530463204868279),(1604,126455112474729),(1605,140200685994137),(1606,73753035317174659844440212),(1607,631423777164660390964994629766),(1608,7674638263316085088392),(1609,6752080354657738408023),(1610,9003056068993060610221),(1611,720660063085305865),(1612,140754200461543),(1613,54432000286740),(1614,9003074085041173471396),(1615,815218059786289237),(1617,9371702650813209567317),(1618,9187591030180804223061),(1619,8560113501852780404871),(1620,56631157776469),(1621,720660063086321797),(1622,1121526065091354820),(1623,6457112614906776092808),(1624,450660955346235410771977764998),(1625,99517077823622),(1626,9187519006128649724039),(1627,1153052358302605393),(1628,1121527164602982497),(1629,1153058410180960485),(1630,2150168177918503742550628370685956),(1631,2150158270771006118238528899162116),(1632,56631627522084),(1633,9371914347487110922366),(1634,1035925232349929606),(1635,55531042127892),(1636,125906229543045),(1637,53332421566496),(1638,52232909922324),(1639,311992929976338370547801489474),(1640,67),(1641,490949539357368390),(1642,972870438983245957),(1643,6510256195),(1644,9002898420463094104198),(1645,436884899660742676),(1646,549493036112338997),(1647,67074706038837),(1648,1153061707239112879),(1649,1148555359436914878),(1650,1031427680908943508),(1651,1153061709118496990),(1652,8523538499),(1653,391851654649405465),(1654,75323526398020),(1655,8523368657784919343254),(1656,1153061705292783769),(1657,140200685936793),(1658,972883632652976151),(1659,140754602811582),(1660,2150175605558518084890695901233196),(1662,129208052293737),(1663,17593863929873),(1664,1153027620231151769),(1665,9076770979996205965462),(1666,6235720156976914792593),(1667,761192459732680849),(1668,571992890830938144),(1669,35738289086496),(1670,9445804950007712161961),(1671,1153058410180960472),(1672,9076798003793396162695),(1673,8191327264457945718919),(1674,999917878962151559),(1675,73753035317191154062360708),(1676,572010484829003831),(1677,121502545084448),(1678,9224480056518695862323),(1679,1130525566757953671),(1680,720660062952030343),(1681,1031430429688012948),(1682,9003042531802678108308),(1683,968373436022988947),(1684,9408839397120100843670),(1685,9003056070092773687460),(1686,571992890495377430),(1687,4685864843627626668057),(1688,9187586568371612352681),(1689,140754200232105),(1690,35737685082148),(1691,7674768869354546274440),(1692,923334691372802184),(1693,1062977070777794597),(1695,53332018872388),(1696,83016819294246),(1697,1108005919353659542),(1698,9076798003793396162710),(1699,1107986124788383891),(1700,8560329682331811217544),(1701,1121523865933775031),(1702,97311141568544),(1703,7932955736241568268438),(1704,1648386740299874343),(1705,1148555359906676919),(1706,1108001519562055830),(1707,1040432131183288470),(1708,609136625549232319139190980758),(1709,1031423832416878740),(1710,1031424932129833108),(1711,999903581149773966),(1712,824246703007891592),(1713,47832447107091),(1714,544996034964373574),(1715,9003056068993060544676),(1716,1031424932129874068),(1717,423386197419933718),(1718,9408893419422357930129),(1719,84122639843412),(1720,414377900465627161),(1721,67075914219597),(1722,1040435979809603750),(1723,9408911461862038323398),(1724,71939646596776409689276550),(1725,19949194593122984313012228),(1726,1148545463832068262),(1727,2576128490155799620174094440783916),(1728,88859885128367218314625030),(1729,1040457421293019305),(1730,15089819494550180372486),(1731,53332018757692),(1732,84023517582450822507331602),(1733,20272877106370138091793196425368715270),(1734,104465886920857),(1735,792726454291046533),(1736,67076383744045),(1737,468422195707240456),(1738,9002826357370961207429),(1739,9150548918851393994900),(1740,436900847076040773),(1741,50581092057133),(1742,391858251249369095),(1744,4685936918815998140441),(1745,7674633757517434462344),(1746,572010484829167638),(1747,77078245480481981489201327),(1748,6752197464742805143648),(1749,1148554810687914216),(1750,100617059377302),(1751,8560320682279045922876),(1752,53332153114644),(1753,69826371133527),(1754,9076667379610442653865),(1755,1148554810687914153),(1756,14832099388),(1757,572011034853392434),(1758,84122774044768),(1759,9039945045841385169049),(1760,140200014823577),(1761,26296571794562482562048004),(1762,15906414724),(1763,9039706321523815121043),(1764,15906414729),(1765,631423777755100336306609701014),(1766,9261373532570816012438),(1767,436884902009765913),(1768,13429779179795774930988),(1769,7969754636150751002757),(1770,134156191072485),(1771,53332421533776),(1772,67076383842349),(1773,999917878961823879),(1774,572017629976780822),(1775,2576128491667288936085707345477676),(1776,544991085618315332),(1777,53332622811168),(1778,1315079681447600149),(1779,8560113505701406646407),(1780,9187577554574280278070),(1781,1121515609998917656),(1782,1116976830227726456),(1783,30830043577577798159613956),(1784,262463237744553761983627837444),(1785,1747451633954234372),(1786,17614096554156082120668583234478915601),(1787,9187518998980817395862),(1788,74357719601440899416244374),(1789,1071983720276615337),(1790,2150158272886700134584118252052486),(1791,628944875140655635248625090734),(1792,7969754636150751019153),(1793,972870438513459345),(1794,32038674285319895036256262),(1795,1121522215793647785),(1796,468430992874053668),(1797,136905774579814),(1798,119860593524832),(1799,262470492037476332790507159556),(1800,604171565363247490315808981016),(1801,436895897662955557),(1802,572013781216305199),(1803,999917878961954963),(1804,262473817099998114286678687788),(1805,1044931881915957381),(1806,589330189420618157237992784041),(1807,968389931113570457),(1808,69824827506767),(1809,247617931981227830882779701269),(1810,454896551270432813),(1811,8560329705974398263431),(1812,19949194593124084025966596),(1813,119687567288493311217205314),(1814,1648378493358686257),(1815,616564868735153834017265303702),(1816,2150158272886700103058918511525892),(1817,391847256133115929),(1818,129208187002980),(1820,69825498636350),(1821,117661570228361),(1823,9076870067985376362662),(1824,73753182900152593737392292),(1825,9076870068535266394247),(1826,74357608920976459239637191),(1827,8670784948096169680929),(1828,815239503753166984),(1830,1324119320187691014),(1831,609138438938087858917432672390),(1832,9076766458802244731033),(1833,4685909894469455093815),(1834,1058445972151377942),(1835,972865490711109768),(1836,1058446528014901380),(1837,2576168108166508387948204992708652),(1838,382835107062530056),(1840,14905446626656480772140),(1841,32439284441108),(1842,9445881521099197178046),(1843,1071984270166507591),(1844,423386197419933721),(1846,33551602663459632861003820),(1847,3210048751038498021398),(1848,549493033964576787),(1849,720660063086248069),(1850,423386199232012307),(1851,1058445428503257222),(1852,999903582089322631),(1853,129207917781061),(1854,436884902143983641),(1856,4685909891719199383577),(1858,572013783833829438),(1860,572008833883758630),(1861,71031070384913203875471494),(1862,129196978610201),(1863,135802303979684),(1864,1107989974220185766),(1866,15089914069593136472110),(1867,100616455266367),(1870,797206957395468341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715724,get4 s2715724 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715724 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307c3aa850b0a91 0x39c2591c8870b86 0xacc36b81390596 0x8ca650c41907a6) (w 0x3284033840516ba 0x221c1f683e71646 0x16941e58685006e 0x2d7610d88d30aa6)) (q (w 0x105c0f980670461 0x249c2d28b5d0386 0x173c01b861f0902 0x232c2e988d70b9a) (w 0x249e10d88d314f6 0x38925aec0f9026d 0x2b446424ca1869a 0x22141b68ca11286))) (q (q (w 0x154c31983cb1bae 0x385416188870b86 0x86c46985a90d0a 0x4c47318ad6910b) (w 0x34c1a68be695af 0x8b40e6893d05ca 0x1b456b830903e6 0x2af41e3841900ce)) (q (w 0x38542d488851186 0x170c493883f0586 0xdc30f8481110e 0x174c46b85cd0b9e) (w 0x86c4698a7b1196 0x144464f4927904a 0x2af62918c9294f7 0x227a56bca7b113d)))) (q (q (q (w 0xcfc3384be78a22 0xdf401b81b70756 0x187c4938857092a 0x1734219842d0b9e) (w 0x22e42e988d7006e 0x2f4319467190da 0x1b5c06982c70272 0xb9a05ec41907a6)) (q (w 0xb1c0db892794f2 0x1bc36b87af01a6 0xf9c59180bd00da 0x1a1401b888707da) (w 0x235c46585530796 0x360438c8b22817b 0x105c2c2806b0bd2 0x232c2a983cb017a))) (q (q (w 0x2f646b885706fa 0xb9c31980d30ea5 0x1abc3aa8ad1064e 0x142c28885d911c2) (w 0xcfc4c886a10a82 0x12343d781b70756 0xdf455e80bd0906 0xdc44385c310ae)) (q (w 0x232c2a983cb0d0a 0x2f646b821b11a6 0x34c28586e10949 0x1d4e44388751322) (w 0xeac63a836116e9 0x74c3a9833f068a 0xfb420085691c26 0x368401b88870b86))))) (q (q (q (q (w 0x18cc6508e15110a 0x6ac2a986850586 0x21d406c875294f3 0xd844b9475391da) (w 0xcfc1a283ab1286 0x29e40e181fb0ea6 0xf2c01b88870b86 0x22142418e151b42)) (q (w 0x1a1416186331942 0x86c46981ab0aa6 0x232c46b85a3017a 0x15a45cb8564817b) (w 0x2f456b883e8ea7 0x174c2db85bd1186 0x2f610d88d31172 0x20922e9c2c505c9))) (q (q (w 0x2f64368671017a 0x19c629285e90d5d 0x153a05ec0bd0f9d 0x1f3c0ce888597ce) (w 0x17342e7861f0902 0x227a53cc0bd006e 0x2c8e3e780bd05da 0x24b45d58cbf0ad1)) (q (w 0x170c28883cf16f2 0x227c1e5819d110e 0x16f4461855318d6 0x86c46985a9033a) (w 0x1f3c53c8b23104a 0x12044424a79817a 0x67401b85cd0f42 0x1b3c53c88cb104a)))) (q (q (q (w 0x1f3c10d80bd072e 0x3741e7897a94f3 0x2e5e13f86dc9647 0x302a642c71103a9) (w 0x324e1e78c0b8a1a 0xfa424f85270989 0x33ee36d877a9943 0x123a69ec2c716dd)) (q (w 0x29e445c475d8eba 0x130c0808d8094f3 0x70a6cfc55304fe 0x221445c4da187e2) (w 0x29e431084811d1a 0x2f401b85cd0b9e 0x1b5439540bd8f9e 0x221613e87268f9f))) (q (q (w 0x1a7a53cc5150d3d 0x1b826ebc68709d6 0x1a82709c0fb01fe 0xb9271bc689068a) (w 0xf8c2674e3d8ac6 0x9436b4e4b9196 0xc5403089f89cbf 0x133e2198209099e)) (q (w 0x342a731c6590ae9 0xfac36b4e6b833a 0x316e07f8c5a9ce3 0x148c46b8667153d) (w 0x1240238e6e953f 0x8fc38b4e7f8202 0x117c23184109d07 0x3a0e74181fe9d0f)))))) (q (q (q (q (q (w 0x1c92746ca0d0755 0x84a749c36b06ca 0x39e44788e771a0e 0xc7418a81950cd6) (w 0x2f408a84330496 0x39e613f89969cef 0x27a74cc4991ae5 0x92c683814d00ee)) (q (w 0x275407780bd0866 0xeaa74dc24b017a 0x3bc05e4e9f86b2 0x1cfc07380bc9d43) (w 0x45405e4ea380ee 0x3a9e0f9858a9d4b 0x38d2754c1f30615 0x168c10d88d30b56))) (q (q (w 0x153424687ae9c6b 0x39dc1b08e849d57 0x3a941678d571196 0x10cc29f8523104a) (w 0x22e446b84bb086e 0x65c0d68eaa9cef 0x22e446b85231cee 0x37d43d74e77817a)) (q (w 0x6b42328de30746 0x3a6c13e89c3032e 0x3a2447486b512e6 0x215c4d3836901ee) (w 0x170c1cb8bc91cee 0x10cc29f80bd110e 0x235c29184bb086e 0x365a21bc8251172)))) (q (q (q (w 0x3dc0da853f81de 0x10dc436889f11c6 0x235c29184bb017a 0x161a21bc21b1172) (w 0x23ac4654df58c4e 0x12ec6c684cf03e6 0x236c72544cf817a 0x133c1b088e91386)) (q (w 0xb92725c8b90a46 0x8fc36a8347039e 0x9f42c181ff0e2e 0x41447486b51386) (w 0x269c4f483690206 0x2f2444385c30586 0x215a0e7c8b90a46 0x235c41281cf1c96))) (q (q (w 0x133a0e7c437107e 0x133e45c852306fa 0x128439186e901c5 0x14443508b9104b6) (w 0xb9401586851322 0xdbc1d5833f10ea 0xdc2e1836106da 0xb0c45c80bd025a)) (q (w 0x6bc267885711c2 0x20fc45c88d70a46 0x21b405e8825086e 0x39142cb41cf839e) (w 0x23ac0f98dc0886f 0x174441285551196 0x22e40e78a9f017a 0x235e03e8e72899f))))) (q (q (q (q (w 0x8cc11485b70429 0x2bd4089873f03be 0x1ebc4d3c07f1a0e 0x22e401b824b033e) (w 0x92c4d34a9f817a 0x22e24d3c0bd006e 0x144c6124b919852 0xa741b18942984b)) (q (w 0x170c1d2839f04ea 0xa762678857110e 0x1c9c14d83670745 0x109414e83430696) (w 0x2e44290851d184a 0x3a8454f89a70f5e 0x221c2e1886d104a 0x20fc26788571172))) (q (q (w 0xe140d78e9e853b 0x20fc14e80bd006e 0x41436b429d839e 0x2a7e1b18722934f) (w 0x173c2db8663086d 0xa7a21bc5d10866 0xe7c3958253033e 0x40c18186d5073a)) (q (w 0x31c447581fb15ee 0xb9401584371196 0x73c25d888705ce 0xa7426788570586) (w 0x12d221bc8b9104a 0x1c9448e86dd01be 0x170c63888dd0e4e 0x126416188b9110e)))) (q (q (q (w 0x2e46271815491bb 0x232c5468d77043e 0xf8c07b810311ba 0x243447181a71b3a) (w 0xd1c1a0889f0932 0x20142e78245086e 0x12ec05e85d1049a 0x133c42b82c3039e)) (q (w 0x87e412821b053a 0x93605e8037123d 0x93221bc1b50755 0x73c10f886d0d96) (w 0x9360fd8a14843f 0x144c3878e1903ad 0x221c2e189430e46 0x150c1d245c39172))) (q (q (w 0xd9c2e182531b36 0x170e45c82c306c6 0x41408187cf053d 0xc1c1398253033e) (w 0x170c1ce839f13a2 0x221c17382e50056 0xa7426788570586 0x21b410f851d0a42)) (q (w 0xa7443683491172 0x9e41408586853b 0xe1436586c0899f 0x73c10f851b053a) (w 0x2dac39f41cf8b9e 0x5343d7805700f2 0x2f40cb819f1c8e 0xc6c1b0839f1172))))))) (q (q (q (q (q (q (w 0x2f408e82cf063a 0x87e0e788ad0cda 0x65c14ecbe70a95 0x1cfc068807d029a) (w 0xb0416b820705ce 0x22e44128319062a 0x22b433680bd023a 0xd8410f883f039e)) (q (w 0xb043a645c390da 0x34407682e70e7e 0x67c3d78d0715ea 0x22b408e88b9073e) (w 0x20943e7c0bd039e 0x21b410f883f0b86 0x362400686f6843f 0x13405a802b0b87))) (q (q (w 0x21d447e89d105ca 0x319441f88058586 0x65c0cf87af00fe 0x2f40968887073e) (w 0x73c45683011172 0x87c42b882511bb 0xd41ee421f90da 0x2f4216814d123f)) (q (w 0xdc0cb8e9e942b 0x87c1b088b9053a 0xb9c0688976853b 0x81c160895700fa) (w 0x47433683150632 0x20940e788ad06c2 0xa7441f821f017a 0x27c561873e92ef)))) (q (q (q (w 0x53403e807f00ee 0x2f4219824b032e 0x6e4682424b81a2 0x92c2a6848d0f5e) (w 0x92e06880bd1172 0x1cfc0f9807d0451 0x3dc08d81110612 0x73412580bd006e)) (q (w 0x215c161887505ca 0x73c456836112ee 0xa7441f821f104a 0xa760da80bc8497) (w 0x12343f88e7b0831 0x1fc03b87af0e7e 0x22e405e806700fa 0x227c14e8e4912ef))) (q (q (w 0x2f44128117017a 0x2b0e10f81cf115a 0xc5410380ed12ad 0x2f9e1be866d017a) (w 0x255c03e829d0299 0x2f43368315040e 0x215a5f3cbe706fa 0x4b44438be7100a)) (q (w 0x20fc12581cf115a 0x87c05e88251586 0x3dc08e8e54843f 0x73c45680bd043e) (w 0x87e561883f0496 0x22e410d8ad711a5 0xcfc7508ce51186 0x20fc125c825043e))))) (q (q (q (q (w 0x2b0e16089f2900b 0xdc103874d0452 0x53256bc0bd00ee 0xf4425c4be780fa) (w 0x5e436a850701be 0x221c084815f0de6 0x221e05980bd025a 0x21b44028349043d)) (q (w 0xdc14e8a74900b 0x3196402821f067e 0x24f40e68ea30451 0x2f401b80d11b1e) (w 0x1dc443873e9a0b 0x134682814d00fa 0xd844e8830703e6 0x2f401b829d0756))) (q (q (w 0x73c63288570586 0x92c41f821f067e 0x221e44f8805104a 0xc1c1b0829d0755) (w 0x201410f833f006e 0x47442b82c301ee 0x73c45680bd110e 0x245210fc24b107e)) (q (w 0x3b4569424b879e 0x25dc49c429d817a 0x201641280bd01de 0x221e0688ad70539) (w 0x5fc0cf848d1a35 0x1f403f808f0f5e 0x2f42168245029a 0x69c05e42459172)))) (q (q (q (w 0xd841a88956922b 0x91403e833f0f9e 0x19b44438915029a 0x20940e788ad017a) (w 0x215c1a488dc848b 0x2094402883f048a 0x7cc4e8424590da 0xeac11483610f9f)) (q (w 0xb9c49e833f039a 0x1dc4aa88570586 0x6d401b80d1053a 0x8942ba4887817a) (w 0x137c46186351baa 0x105c20c83e3079e 0x1ebc39f848d0952 0x19c03e807f00ee))) (q (q (w 0x20fc4438a15029a 0x17442e681b5100a 0x87c28d81cf115a 0x209405e82451172) (w 0x73c4568117113e 0x2d4c67e41cf817a 0x86c46981cf0b46 0xd24173421f904a)) (q (w 0x3bc41f82458586 0x69c6cb80bd01a2 0x86c10f8857017a 0x1ebe71a81ce8e7f) (w 0x35e2402c0df0dad 0x7cc2d488cb1c4e 0xc043d7883f13a2 0x209410f88570e7e)))))) (q (q (q (q (q (w 0x168c2e884330b9e 0x87e10d88d3039e 0x8cc42b81cd1279 0x34414e80771bce) (w 0x2f40e785a3006e 0x1fc24a861e853b 0x20fc14e814d0603 0x10b42e781b50f5e)) (q (w 0x168c01b85cd0866 0x21b405e8825039e 0x17c745421f843e 0x209405e82310466) (w 0x87c0e785a3006e 0x78c2d288c2853b 0x234c5a98e591196 0x73c2d180bd0436))) (q (q (w 0x86c54988568437 0x8cc0f9829d107e 0x73c2d180370462 0xc04412821f01ee) (w 0x10cc21685cf104a 0x168c05e80370b9a 0x3ac3b94037839e 0x13c71440bd81e6)) (q (w 0x1b841f884c8839f 0x2f2c259421b9c26 0x1c84319421f87aa 0x18ca14ec5cb047a) (w 0x119448d430189de 0x10ce1f88e78885b 0xa72277c0eb019d 0x143443f429d8b92)))) (q (q (q (w 0x117428487548b9b 0x15342628de30a96 0x1ff42a745cf8932 0x173c2908e2b123a) (w 0x384c36b800d053a 0xa760ce849901fe 0x17463708c930849 0x12ca390c5d90d41)) (q (w 0x1b8448e842507aa 0x132402485210a3a 0x67414e813b11c6 0x35440a8823103a) (w 0xb7424c822701b6 0x1cfe48e881c853b 0x118c66886e1138a 0x404471849914ee))) (q (q (w 0x208c11380d501b6 0xa7453b83eb053a 0x384c48e429d8932 0x12d42a18521026e) (w 0x384c39f47af8932 0x126425a84b707ae 0xfbc4778823102a 0xc7431a866b1042)) (q (w 0x238c26280f706fa 0x204414e88130932 0x20745d38a4a8e7f 0x12ec408873f0a36) (w 0x1cfe14e88130fae 0x87c212851d1039 0x208c40a85530436 0x238c24c8a7708c6))))) (q (q (q (q (w 0x198c5fb421f8202 0x35fc36987208ffb 0x1ff441446d38a4e 0x18ac317830b0da6) (w 0x1f5c2e88d9d00a2 0x146c24c8a7708c6 0x36c06a821f1042 0x238c40a8823044e)) (q (w 0x1cfc1ac87f50202 0x374210fc29d1026 0x1cbc4a1877b0d12 0xb3c4bc429d8a1a) (w 0x1cfe34486a08da7 0x20723fec3690d61 0x1314202813d033a 0x4e2412c499096e))) (q (q (w 0x4f241fc4c9080a 0x12d43d785430052 0x209440e8499096e 0x6323d7c823102a) (w 0xa1402d824f02c2 0x29d418a86151966 0x404408895f06fa 0xd6432c87d701ee)) (q (w 0x20fc25b4825806e 0x6ac412483f8932 0x207c3d78813107e 0x2f6c2a747af843e) (w 0x14847158825923a 0x384c36b881d0b9e 0x205424c80ff025e 0x1ebc06a80db1046)))) (q (q (q (w 0x10941f586e08b9f 0x1b84412842490af 0x67428e813b0092 0x208c40a8813103a) (w 0x118c3d780d501b6 0x173c47184990992 0x21b67388e2a904b 0x1ce41a7823506e5)) (q (w 0x367436a86dd0e76 0x1a9c315868911f2 0x143c25984451d32 0x204440e852310da) (w 0x20941cb835912be 0x3542e788e30992 0x19643d780d101b6 0x87c40a8823103e))) (q (q (w 0x210a10fc49905ba 0x1a741754235922e 0x19ac33388ce86e7 0x1b74166450f8636) (w 0x2fdc1ad8b36859b 0x1a1474c84248b9f 0x153a39cc5270a52 0x74417547af833a)) (q (w 0x1cf41b84825868e 0x2072436c281084a 0x203c06e84b50a22 0x1c8210fc499043e) (w 0xd0c14e47218696 0x1cfa14ec50d1286 0xf94707487f8686 0x83c2ce488787a2)))))))) (q (q (q (q (q (q (q (w 0xdec0e3824e913f 0xdc18c831b06ea 0x22e63ae8418915b 0x230e2e585c90c65) (w 0x1092465c3c90849 0x388c6dd48d38d16 0x12641e783c9110e 0x24403248dd81ae)) (q (w 0x1a3419186b291df 0x17cc2ab8d76922b 0x2a4bbc5af12af 0xf941f48a158ea2) (w 0x14343aa4ad38c66 0xd142e94ad78a2a 0xca619486328ba7 0x73a59bc62b0d3d))) (q (q (w 0x238c25984c5005a 0x105a0e7ccd10932 0xfac4434b53808a 0x71c18b48878792) (w 0x40c05f4ba78392 0x2f2e08184c8817f 0x198c2ab85f31c7d 0x118c08384c897b7)) (q (w 0x361400684250dee 0x35c06f8cd10932 0x1bde2d7856c801b 0x20ea5b9c10316e5) (w 0x2fde41c884317b6 0xde237bc5570ded 0xdc1274379806e 0xdde01b8376849f)))) (q (q (q (w 0x276a3f5c0370fd5 0xdc50749db806e 0x179601b85e4941f 0x298a529c03714a5) (w 0xdc4834a63806e 0x186e01b861a920f 0x2b7a56ec03715b9 0xdc4b04adf806e)) (q (w 0x25ae01b896a92c3 0x2cf2579c03715e5 0xdc5904b3d806e 0x21f601b887c9643) (w 0x525a6c0371699 0xdc00d4015806e 0x7e01b801e8037 0xf7a60dc0371835))) (q (q (w 0xdc55a43df806e 0x309e01b8c26956b 0x2c9a0ddc0370375 0xdc1534b27806e) (w 0x24ee01b893a854f 0x9a2632c0371ad9 0xdc56a4269806e 0x2a9e01b8aa695ab)) (q (w 0x387267ec0371c5d 0xdc4da4d05806e 0xde01b89e4936b 0x24ca4f2ccd11af5) (w 0x1ffa499ccd1016a 0x71c3fd880d17b6 0x2e663448b989a37 0x1bbc58080b501c1))))) (q (q (q (q (w 0x35b60168cd1084a 0x1f9a6c7c1af0f8d 0x19645a14dc1802a 0x37461b387249687) (w 0x1cd234bc69716ed 0x35fc66747358db6 0x87e10f87b896ef 0x3541ea821b0849)) (q (w 0x24b425a84b31746 0x6ac5c14dd58932 0x1c6c11d81fc9707 0x161c1f886dd059a) (w 0xb320fec55309ba 0x17c411d827d1b42 0x2dc10d878b03fa 0x1264319892d096a))) (q (q (w 0x16dc6be41fd8aa6 0xf546ce8dfc8e37 0x1eec69f8db10586 0x1efa6d0ccd10932) (w 0x1f4a6fec82d1ae2 0x3672707c8431ae2 0x38766c28e198586 0xecc1da835706f1)) (q (w 0x298c1bc83ae86af 0xd5e1ab82a1055a 0xecc1da835b06f1 0x388e3fb86cb0576) (w 0x32324d8c3e31361 0x32360f085bd0cb2 0x32343fd81ab06ad 0x126469f83c70d96)))) (q (q (q (w 0x126425a80d1043e 0xf1c0688c8c86af 0xd5c4638d3f1b62 0xd5e10f89bf0932) (w 0x87c0688d231165 0x298a1abc357137e 0xd5c4804d238402 0x2ecc2fd890686af)) (q (w 0xe1436582bb0d82 0x38be10f87b71767 0x38bc06e87db1765 0x1264707821f0a36) (w 0x6c6e0435786ae 0xab41bc4dc1803e 0x359a717c3af076a 0x24026b3c5bd03ba))) (q (q (w 0x18242b6435786ae 0x17ec4838b8b0c0a 0x173c36086350c82 0x1f5c28d86cb070a) (w 0x207c25981b5078e 0xd5c4df84991052 0x7146ad87fa8c13 0x138c66a4d5b8392)) (q (w 0x191436183109c6b 0x64c19e80f70226 0x24ec50281610322 0xeac15082b9055a) (w 0x1d92188c385036a 0x1dc10a4e3f9b36 0xd5c67986089c8b 0x7742f085709c8f)))))) (q (q (q (q (q (w 0x366c4a14e498b7a 0x9c43158689088a 0xcfc48386a30d4e 0x32344218e4915aa) (w 0x148428e8d3f078e 0x20340688cd10932 0x1a2645e88c70576 0x2c2c40bc33f102d)) (q (w 0x392e0f0865919ca 0x2d4e22f8b530991 0x18244df8e470d11 0x21a21abc90106ae) (w 0x219c40985b31602 0x175462182f88c13 0x18242b985710c9e 0x211408084b3078e))) (q (q (w 0x7843df80d11ad2 0x12646fe86591026 0x24044df835710ce 0x1a261c880368c13) (w 0x36144654c43822a 0x126462188451c32 0x392c41687e310ba 0x204c43380d1078e)) (q (w 0x245c32586be9197 0x310e33381150722 0x34fc1e38e491195 0x204c24c85210a3a) (w 0x26fc304886510ce 0x8ca1abc35710e2 0x652304c3dd00fa 0xe4448b8d07191e)))) (q (q (q (w 0x232e3338351022a 0x323e20d841d0a59 0x1f1a1abc3571201 0x24ec1d54d3f81ba) (w 0x1dc2723c3771bfb 0x24ea72ac015003e 0x39661da83af06ea 0x3382625cc4b1679)) (q (w 0xe4c1274ce18726 0x39e607b8b2a9cef 0x37542ea8ab510a5 0x87c3de885116b6) (w 0xb444a286c496b7 0x3743de49458c96 0x1f2a73dc82b1bab 0x3746c287c90866))) (q (q (w 0x3a2e6718a330867 0x1eec41d80d50435 0x126470e4e9b8932 0x4ec73f86d69c3b) (w 0x38743dd80d50566 0x4145d44e9f9cf6 0xd9c5b983a30dae 0x3a8e5d587249d43)) (q (w 0x1b142fd824f0642 0x1d844a282f50c6e 0x1c9a752c2f1038a 0x1b5c12a8d9d0592) (w 0xd845b983a3073e 0x10943a88ea11d4a 0x146c21e85451c56 0x1264259851d0a42))))) (q (q (q (q (w 0x27143e44ea59746 0x1322756c7af1d57 0x2c84757c0f70802 0x3ab42408ea516b6) (w 0x32340e281cd03b2 0x1474290851b05e2 0x12cc01683c701a2 0x2d6e10f89010932)) (q (w 0x15147158e9f0849 0xb428e8521087a 0x35c1618e3e9d3f 0x36843dd83491c32) (w 0x148473d8e9f0f5e 0x126425989010a3a 0x3abc01b4da19746 0x39ee3338ba70932))) (q (q (w 0x191c2aa84331d35 0x109473d8e491d16 0x10ce01683c7087a 0x39243e58699006d) (w 0x10cc3d78ead16ae 0x36843338391174e 0x2e8c28e85210a36 0x240424c84b3078e)) (q (w 0xd8c7514037843e 0x24040168ea1073e 0x1264259843d0ea2 0x3abc18c44339746) (w 0x28fc5528667059e 0x10f42a28e2b0866 0x32345ad8ead067e 0x34428e8521006e)))) (q (q (q (w 0x126425983c71746 0x3a8a01bc21f1202 0x2a967508433975e 0x2a9451f4b5b9022) (w 0xf1c0688b5b191a 0x2edc6c04b5b805a 0x1d4459c8b5a9b43 0x148421e85451c56)) (q (w 0x12cc5d189010a3a 0x319a5adc0370932 0x434089877109c6 0x7fa633c7991b2e) (w 0x2dcc6b183671ada 0x1ba438c80e1000a 0xb428e85211c56 0x35b604180408dd3))) (q (q (w 0xf243748b39147d 0x65c0cf8c67191a 0x12ec16e8b5b0a9e 0x12cc1e38ba301a2) (w 0x4b433789010932 0x75a5adc357006e 0x366c3878c678ac6 0x11143158e2b05ca)) (q (w 0x203c1a486a70d46 0xe9413a839e9cf7 0x2a9441583490866 0x1264259802d1746) (w 0x69c46544339202 0x38ac3a884331d17 0x148428d843d0a8a 0xb473d80d10a3a))))))) (q (q (q (q (q (q (w 0x12642598ba31202 0x1fc27181568867 0x1ba274fc0d10f3a 0x12ec2128e9f1c3a) (w 0x2e8c28e85210cde 0x65c09684990966 0xd243534e9f833e 0x23e2751c82b1d43)) (q (w 0x23e674c86a70732 0xb473d83c91d3d 0x232c24c84b31746 0x39ec219854f032e) (w 0x2e8c068851b16b6 0x240424c84b3005a 0x132201bc357006e 0x384c09d86e10092))) (q (q (w 0x10ce24c819d01aa 0x23e2465ce4b10a1 0x23e624c84b3088a 0x1eea5adc62b05c9) (w 0x10f421249f593ea 0xb45d187af0866 0x10ce48084990966 0x1ba41ea8e4b118d)) (q (w 0xf1c5d180d105ba 0x1ba641484990966 0x210c70e8bd11d41 0x240401b885b0dd2) (w 0x10cc5d184990966 0x1ba61ab85210a3a 0x4545e8c1a71b2d 0x12ec01b87d31c3b)))) (q (q (q (w 0x10cc48080d10cde 0x1ba41ab85210a3a 0x10ce6688cce806f 0x344374c3cf1195) (w 0x126425983c71202 0x13246688dc3043e 0x12cc016843308c6 0x240424c803705ba)) (q (w 0x232e24c8eaa8867 0x126426484050965 0x93c1c58a6a880b 0x2ffc17a82710c6e) (w 0xc2c18380510582 0x354202813b0732 0x213c6e184c91196 0xbc40e281e103b2))) (q (q (w 0xd5c5d786a3067e 0x34416e8cd1006e 0x240424c84b3005a 0x10ce21984f5043e) (w 0x240406886e91021 0x1ba624c84b3078e 0x232e0a680671b25 0x364e2318dc30991)) (q (w 0x1264259802d05ba 0xd9c1854e4b9202 0x35ec37380510db6 0x1c9c0de4d7b81c2) (w 0xd9c2ae85811cf7 0x2dc5b98d630c66 0x37646e184c91af6 0x35ee66784f51bae))))) (q (q (q (q (w 0xd5c5d786e91c96 0xb416e8cd1006e 0x4b448084990966 0x2a92219c4330dd3) (w 0x14b447c87690ec6 0x107420d802d1b86 0x12ca20dc4990966 0x1742296c4990792)) (q (w 0x78418588c700a2 0xcfc09d82f10732 0x118c66785cd080a 0x1f4c06a8a770202) (w 0x10cc414885b0dd2 0x334401b83570a5a 0x1264259802d01a2 0x4c420b44339202))) (q (q (w 0x14b6231845f0992 0x1264259802d1b25 0x17442ee46e99202 0xc2c02886d70efe) (w 0x3764202813b0732 0x333c27a8dd70b9a 0x17462d98d2a880b 0x15c42c285b310a5)) (q (w 0x333c428846308d2 0x189c17281cd0ac6 0x175435185cd0c56 0x20444158ea30692) (w 0x12cc1e38cd1006e 0x1d8e24c83570866 0x366c17285630ec9 0x38641618ea10692)))) (q (q (q (w 0x126425984b501ae 0x29dc080840491f3 0xb43dd86e901aa 0xd5c24c84b50966) (w 0x35ec24c8d92880b 0x1d8c47c8405025a 0x12cc0168cd1006e 0x10cc5d78499096a)) (q (w 0x3a8420d440586ae 0xdc20284451d46 0x10cc25984b519a2 0xe72202c49906ae) (w 0x106e172876504a6 0x1c92219c58103fd 0x3aaa374c341068e 0x14b466747639ad2))) (q (q (w 0x12645d180370a5b 0xf5445947659202 0x87c6b487630eca 0x12cc48080d1006e) (w 0x20a23b2c4050932 0x231a47cc4051672 0x23e46b489bf1672 0x1d94202890101a2)) (q (w 0xe641cd82828ecb 0x144024804b0276 0x1e1c39184c90bda 0x18cc166871f01fe) (w 0x2ebc5d181fd0aba 0xb7424c84b3005a 0x240406a8dd90d46 0x49408f87728097)))))) (q (q (q (q (q (w 0x77c02588c7122e 0xbf424c821f0ec6 0xcfc17a865905e2 0xb3c48080d10d46) (w 0x12c59c888a8097 0x1a8c19f82f50cb2 0x1d9420f84f51bae 0x24040688405059e)) (q (w 0x12e24c83570966 0x7f63e380dd106d 0x18ac75083491c79 0xc7a1ccc9f50f76) (w 0x20ec1c88209169e 0x11a426484dd01ee 0xe6406e8ccf08c6 0x12cc5d1803707aa))) (q (q (w 0x199c10f83571202 0x101424c804b1c1e 0x15c42d987ca8733 0x118c23481cd0b0a) (w 0xd2466785d505ca 0x1f2431586271d42 0x2e8c01b89f50f76 0x12641ab84b3078e)) (q (w 0x14b41cc821f0096 0x240424c8ba3006e 0xf563b78c8e8737 0x107e1f18d831d36) (w 0x107c2648e1307a9 0x111475087bb1072 0x101401b83990736 0x1264259802d1746)))) (q (q (q (w 0x87c02583571202 0x12cc2ac8a328733 0x13d44fa80dd0932 0x12c1ab89010732) (w 0xf56580883a8737 0x12641f184c31b06 0x1e0c2ee441f9072 0x107c2648e130a5b)) (q (w 0x27d46ec80dd0736 0xe6420e84f51bae 0xb45d18405043e 0xd5c48084990966) (w 0x2d6c35143998096 0x333c2318b528737 0xd2422285cd001a 0xbf4407841d9d42))) (q (q (w 0x12c1cc812d1746 0x101448084990966 0x210a20fc357006e 0x344025851b1d16) (w 0x10141cc841f1202 0x2e8c1cc812d083a 0xd5c24c89010966 0xde20282fd006e)) (q (w 0x12e08283eb0991 0xd5e0e481c505ed 0x1f221ccc5530ad1 0xe4c6d3440581ba) (w 0x414580441d8cc6 0x35d4327859c883f 0x1d8e28880368bdb 0x1d9612783931609))))) (q (q (q (q (w 0x118c4278a770f8d 0x33442758499199e 0x1dbe3b180370a2a 0x13ac47cc515199d) (w 0x27d63b18cd1006e 0x3dc0d380ef1195 0x1dbc4fa8463132e 0x232e1a1839e8edf)) (q (w 0x2a9632c81e10ba1 0x7cc104858b1169 0xe442318469062e 0x145443d8667199e) (w 0x1dbc167803709d6 0x211a3b1c763103a 0xb3c1ae89c912d6 0x11aa3b7c7e30cce))) (q (q (w 0x2c161c7896b14a6 0x23e6275851111f1 0x2d3e0f68463006e 0x1d8c01b8511106d) (w 0x2d4e271814e8ec7 0x2202034c0690275 0x20c25d1c3e31b06 0xd241d287970536)) (q (w 0x6ac0d488650f52 0x4dc09e80ff0052 0x22d23cbc87b032e 0x18bc4bc85850412) (w 0x21941a482e70582 0x11a426480f71c46 0x12dc3cb88f908c6 0x1f1c0fe8b4f109e)))) (q (q (q (w 0x21ec3b182dd0932 0x1e5e01b8511103a 0x1f0247cc11912a5 0x1f024a9c0e701da) (w 0x57c0b7809917ce 0xe140c88195120e 0x118c264831101ee 0x207428d849913ea)) (q (w 0x14443cb81a70fee 0xac41274311806e 0x2e947434b4f854a 0xd24096887b1c32) (w 0x126423184c90a22 0xe4447c8952974b 0x27d45d2884f1d16 0x20743cb831110ca))) (q (q (w 0x1d8c01b851b0a22 0x1d8e080883e8623 0x28f2219c4330c65 0x22b23cbc65903c2) (w 0x27d6178876103b2 0x2e961c68387049d 0x22f25f3c5531b01 0xde18880370a22)) (q (w 0x2e42188c1611bf9 0x3dc4714b9180ee 0x12dc44384c4991f 0x35ee06f8932999f) (w 0x360624c8d990965 0x36026c9c63d14d5 0xdc24c84c50a22 0x366638b8be69b03))))))))) (q (q (q (q (q (q (q (q (w 0x152c6d3c1971b2d 0x19bc25d890101a2 0x14fa6fec8e301ee 0x76451e453f834e) (w 0x20dc6b488b29c47 0x392e0af82689c7b 0x360407b8925109d 0x1e42492c03711c6)) (q (w 0x2202745c0eb01e6 0x3dc26289130412 0x1264492882b11c6 0x1f1a492c21f006e) (w 0xdc4928e9b9442 0x12ec29f49259b02 0x3a7e47180f70cde 0x32361e38c8d147d))) (q (q (w 0x20dc01b8e9f1249 0x360c45949259b02 0xf8c1f483cf116a 0x288442784b7098a) (w 0xdc24c87c703fa 0x360440e892505ba 0x12dc1638886924b 0x3a8e2e6849905ce)) (q (w 0x12ec6cb8b9112a5 0xd1c7124ea58cde 0x3dc0d38ea49d57 0xdc40e892511c6) (w 0x3746bd49259b02 0xb5c6ab4d81809e 0x395600d8e549d4b 0x233a1bac375049d)))) (q (q (q (w 0x3dc6ab84c507d2 0x216c24c82cf11c6 0x333a756c8291442 0x142406e88e301f6) (w 0x22f47568e0f1086 0xdc3e988910932 0x14446fe4891924a 0x193c2db885e999f)) (q (w 0xb3c6ab4dfd9aae 0xdc66788bc9c1f 0x238a01bc9251122 0x12ec29184e319ea) (w 0x7fa448c21f0cde 0x358c5b9892584f2 0x87c0778890999f 0xdc409880f103a))) (q (q (w 0x384c22e8424843f 0x36c2a68b7b1bc6 0x22461dc8523025e 0x22442918511039d) (w 0xdc4e1852311c6 0x221a0e7cdb10932 0x8246ba4cf58206 0x149c1dc88569d5b)) (q (w 0x36c06a8e990a52 0xdc0e786850f8e 0x3344709873890af 0x1f1c06d88570992) (w 0x215e01b81cf0932 0xd6442782bb14e9 0x3abe0e781ab043e 0x1f1a723c1611c8d))))) (q (q (q (q (w 0x215c0e78eaf0ec6 0x5e242bc1cf10ca 0x215c41b4eb19c8e 0xae40474857839e) (w 0x3ac40ba83ab08aa 0x77c723ce4706ee 0x3ace17881c503b2 0xc24355836f0865)) (q (w 0x15f40054433860e 0x1cfc19386970c66 0x2e34286af122a 0x1abc23283b710d9) (w 0x2c67a8499098a 0x1abc1db84650ea2 0x145428684b7098a 0x1a14470890111c6))) (q (q (w 0x3aba193c0370932 0x1a5e42b81cf1d36 0xc7410089c90ec1 0x238c1b080f7062a) (w 0x288442280d111c2 0xdc34b87bf064e 0x73c41b8857043e 0xd640d78eb2839f)) (q (w 0xc9e0e7821f01de 0x392a34bc0771a41 0x148c432473f821a 0xdda193c327006e) (w 0x34041da8857855a 0x148c193883690db 0xdec1ba4327806e 0xc9c74f81ce86eb)))) (q (q (q (w 0x27260da882c86f7 0x19bc25d8c8f1b2d 0xdec0e783271392 0x39c5c887e699eb) (w 0x12ec47180f701da 0x87c0e789c90cde 0x73e1bd832719ea 0x87e01b85231039)) (q (w 0x377418585831c99 0x1c745fe432786d2 0x9f4028837b83fe 0x13246ee830b0b06) (w 0x9420a49c98932 0x38c25c8c3d1096e 0x2c746284bfd87a2 0x314640888e106c2))) (q (q (w 0x11942c1827d06f5 0x13c1b486b51d12 0xdc4718499098a 0x131407b8c5106f7) (w 0x73c24c821f11c6 0x18d4423421f806e 0xbec17b8a53174a 0x314616781df11be)) (q (w 0x33d608f81250f81 0x33d470783e91169 0x148c10f87f718a2 0x383c45a4d01806e) (w 0x1c742648d9f01ee 0x126471e87391a02 0xdc291887b043e 0x1b5438b83269a03)))))) (q (q (q (q (q (w 0x2dd418580db00a2 0xda4080876303da 0x21ec3e38d01109e 0xc9e01b8523039e) (w 0x1d8e06a80db0dc1 0x2ff2680c2530749 0x14a44e44d21876e 0xa724e4c03706d2)) (q (w 0x10fc208429d8bd6 0x3ec07f8bfc9b3f 0x149c29187c7107e 0x34425b83b70a52) (w 0xc9e19380370932 0x37644f383cf0bb9 0x3a643a887810962 0x1d645294e318d0a))) (q (q (w 0x1cfc3c6807d11be 0x146c3ef88530d2e 0x31443c74e4b834e 0x2fcc2d04e4d8ffe) (w 0x39343358209062e 0x2cc05b86330aa2 0x1cfc3c740b3859e 0x4547074bf38ffe)) (q (w 0x2cc070802317e6 0xf8c5808e4b06a2 0x4b4342851b0992 0x407040b3834e) (w 0x141c05980b5020e 0x87c24c8e310966 0x1bec37785290a4e 0xc9c0968cd10e72)))) (q (q (q (w 0x3232059c037039e 0x1cfa5f9c3cf1c7a 0x2fcc25b4c8d803a 0xdc29184990166) (w 0x11420a40b3843e 0x2ca5f9c3eb0992 0x12da059c32701de 0x12645fe8b911b86)) (q (w 0x73c01b836916e6 0xc9e4e484c3020a 0x149c2948cd10166 0x2ffa059c037039e) (w 0x41c1b586f515ae 0xee45e4868511c2 0x238c24c84c5009e 0xa042f74107806e))) (q (q (w 0x238c05a81068bdf 0x4b401b84991c42 0x2b4a37ac1cf0166 0xee424c86850a1a) (w 0x2b4e71e884e9393 0x10045698da70a99 0x12ec37a84b7079e 0x3dc24c84c50cde)) (q (w 0x3bc10f80b311c6 0x109406d8e128deb 0x1a1474c81070a1a 0x2d425984c50772) (w 0xdc4718499096e 0x1ef470787ca820f 0x1264710810695a7 0x6f46dd4107806e))))) (q (q (q (q (w 0xf3c4438e13059a 0x2b4c08380fb07a2 0x3dc5e4821f07d2 0x1264262804f0772) (w 0xdc0e780b311c6 0x78469540fb8dea 0x2cc1bd80fa843f 0x148c41b40b3839e)) (q (w 0x1bd601b80b301f7 0x28ca083c1cf020e 0x1bd426281071746 0x2cc40784991056) (w 0x149c2948326820f 0x2cc417810706f6 0x3582059c037039e 0x69c21f841900ce))) (q (q (w 0x2fcc25b80d1001a 0xdc29380b30932 0x7f425b400d825a 0x148c05982dd0932) (w 0x148c4274107806e 0xdc083800d039f 0x24e2006c4990966 0x38b41ce410781a2)) (q (w 0x50c20c41fd8d62 0x2e94517824e8287 0x241c1888190864f 0xdee5d0839c8623) (w 0xa720fcc55d03f1 0x7f41288ea317ce 0xd845d283490d62 0x10c4aa88f910ca)))) (q (q (q (w 0x365c06889531202 0x1cc438e81a70f0a 0x12ec3428e990e72 0x14a429380b30cde) (w 0x4543fb800d076e 0x2f420fec0370a46 0xb1c4e4429d81a2 0x10fe1e783b7110e)) (q (w 0x18ca2aec2bb141d 0x364416f834503f2 0x7e64c8890113ce 0x73e0fe81cf006d) (w 0x319a0fecb1f0621 0x1a84175825b005e 0x3dc0fe42df8692 0x1fdc1be81ab107e))) (q (q (w 0x12c416f88650f8e 0x1a140e785230a36 0xdc39c87130166 0x149c0fc800d076e) (w 0x3a6400683b70a52 0x126405980370d0a 0x73e29187c6801b 0xdc291800d109d)) (q (w 0x3601b8523103a 0x35c06f86d715ad 0xdc20fcc4b70966 0x1c3c39d800b05be) (w 0x143456b87310ea2 0xa043428e990962 0x13c48d846503f2 0x2e24c8cd1098a))))))) (q (q (q (q (q (q (w 0x245406b80df1be1 0x2c4c884b51b22 0x131448d804f0502 0x1a144708cd111c6) (w 0x3405980370932 0x7246ab87fe8017 0x8fc39d8370801b 0x7e4286843e83fb)) (q (w 0x126471086851d32 0xb7e12c81d683f3 0x18cc0de856b1c49 0x1aac1b6823f0eb6) (w 0xc1c38b871d04f2 0x130c1f484330612 0x14a466882c30932 0x2ff46cf84248623))) (q (q (w 0x13245c881030dc2 0x334424c8e190622 0x14a429380b30016 0x7e401b4311806e) (w 0x2cc24c8e19121a 0x7e6188800b19a2 0xdc293852917f9 0x35c6688e190966)) (q (w 0x2c24c81f9096a 0x237448643118166 0x7e425984b50622 0x334424c8e190586) (w 0x2e00580b3006e 0x1ac446483611d59 0x17242e385cb18de 0x8242c388c8806f)))) (q (q (q (w 0x2ce2e485c703e6 0x23246c186731181 0x17242e385c518de 0x23020fcc00b1046) (w 0x31bc46483cf154a 0x2c41185c90b8e 0x3446924311878e 0xede5f684b71182)) (q (w 0x2fb41db86591181 0x172c31982c10622 0x20f424c88230b92 0x26c428743118016) (w 0x171c01b8c6f03f2 0xb0c42a80b30582 0x172424c85cb0c66 0x2e00588230622))) (q (q (w 0x241a01bc0f712f1 0x396456e80b38542 0xc4616188c283f3 0x7143ed89c11011) (w 0x294c5d28846876f 0x198432b82f5148e 0x47c4474433859e 0x8241ea443f824a)) (q (w 0xbbe177859c87ab 0x10cc41b450f8b72 0x2c06883b71176 0x31c19e456b8a46) (w 0x18dc0ec888f049e 0x294c4af82f111be 0xc7418b8201040e 0xb3c46c8667160a))))) (q (q (q (q (w 0xcf6566859c818f 0xf52355c433018d 0x126411a831701ee 0x210442183910cc2) (w 0x1b1c35f42358016 0x19841c882350c96 0xedc35588411086 0x15ac11ac51b0016)) (q (w 0x365c3e843d581a2 0x10fc5418197033a 0xedc25d88bb18a2 0x15ae00583d501a2) (w 0x2c219c3b70865 0x1bd61c683168d57 0x198432b8c8f13b5 0x3441db856b0e73))) (q (q (w 0x1eea2b5c3d50016 0x1cee2a5819d022a 0x35623adc88114fd 0x1cec3ad85b90412) (w 0x19842888a7f07c6 0x1e6c0cf854c8e77 0x2244262475b9a0e 0x20da423c49911c6)) (q (w 0x15ac42083d50e76 0x674541456b8016 0x26243e988bd0e77 0x80458d8317071e) (w 0x270417a81df14a6 0x2c06386610cae 0x3441c7c2cf05fa 0x23760e0883a9123)))) (q (q (q (w 0x4546838a450eb5 0x19f23adc83701a2 0x12ec27289158b82 0x1d6c39d87ba9313) (w 0xf542b58891106e 0xf5600580d1076e 0x47c18b8d230eed 0x276c1678125174a)) (q (w 0x270417a8a4703be 0x148c45d86610cae 0x22b22b5c2cf01a2 0x1d8446f81d9087e) (w 0x21bc167835905e2 0xedc2b5873901a2 0x201c41d456b81a2 0x1f43f382d71aae))) (q (q (w 0xd4441b8115029a 0x1cd239cc499036a 0x201e140875b84ba 0x1ce43dd8847106d) (w 0x15ac41680d101f6 0x15ae06880c681f7 0x1ce61ac876f10e1 0xbd23b7cdb514c5)) (q (w 0xb3c2b586570e72 0x6ac0fc456b81a2 0x210441688430d92 0xedc1ea80fb0ad6) (w 0x387207dc00b01a2 0x144455841f98976 0x22ec2b5c19d07ab 0x7e600581f90fa2)))))) (q (q (q (q (q (w 0xe345d28a531c45 0xc6c18a86350e73 0x3cc4478207087e 0x202416781f901d6) (w 0x10fc18d41f98016 0x3ac079888f040e 0x199c40482cf018e 0x31e00581f911b2)) (q (w 0xc5a0fcc0ef0865 0xb3c52982010e72 0x1f02423c6570cc2 0x211c3db80190ad6) (w 0x1e3a448c0f301d6 0x1dcc18b82091c12 0x7343308125174a 0x30ac4d8c1d9059e))) (q (q (w 0x3cc4488aff0f2e 0x7e432b86ab01d6 0x1ce20fcc00b018e 0x7e459f831b038e) (w 0x31c32b8661059e 0xedc11a838e83f3 0x80450242358016 0xf141e183170ca6)) (q (w 0x7640928ba50efa 0x1984167884715fe 0xe3e07980eb0cae 0xe3c4068391174d) (w 0x764590438f8cc2 0x81c529877d15fe 0xe3c58d831b038e 0x7e411a80eb01e6)))) (q (q (q (w 0x31e0638661059e 0x7e61e283c30ca5 0x2c1ac88df087d 0xe3e16789f4846b) (w 0x3a3c1dbc1d906e9 0x223c103831b062a 0x237c11a838f01d6 0x2c404886f06b2)) (q (w 0x1e5c4d84235859e 0x3cc075884715fe 0x10fe61d87e2871f 0x81c57f83b70eed) (w 0x2cfc58d831b14a6 0x3ac079843f071e 0x8d433086570866 0x31e06382cf0016))) (q (q (w 0x5d211ac2cf0edd 0xa9470d438f8116 0x69c1a843b78b82 0xac471d823086a3) (w 0x217c1498477049e 0x193c18a85b911e6 0x10ce330831b05aa 0x20dc21fc5110969)) (q (w 0x31e07d80c70932 0x1ec207dc5b913d9 0x44c44746ab80de 0x11ac7234739821a) (w 0x1662235c35911be 0x14fc3e8476f8bee 0x28145b348478202 0x31742a74891849e))))) (q (q (q (q (w 0x26c6080819d14ee 0x10824e4c19f1365 0x108600588bb0a22 0x22424f6c2a50465) (w 0x6ac1d582ad0542 0xbd24fac359070a 0xb4c075815f1b8e 0x298e00588ba948b)) (q (w 0x223a569c3e91199 0x2b7634b814d00fa 0x2b72582c4410821 0x1ce256ec7f101de) (w 0x12ec29f81a71c6a 0x19141c989448a7f 0xbc417b8a5306ba 0x12d42a580d10a36))) (q (q (w 0x236429f87d1033a 0x196440484991b4a 0x211a29fc51103c2 0x2164531853f01ee) (w 0x108446280c70976 0x1d45c7453f8016 0x36944fa88d8908f 0x14fc43788091176)) (q (w 0x6bc56e49458016 0x251407b81010fa2 0x31c42c853f10de 0x10860058421118a) (w 0x1e3229fc2870329 0xaec1d54945821a 0x12644e3884e93eb 0x17044f64add818e)))) (q (q (q (w 0x1f045b3c07d13db 0x1a8c28881a70d2e 0xd5c1788a53067e 0x3bc32b82f705a6) (w 0x146c46d4b8f8d0a 0x1dbc28388b50e7e 0x864321864d0d46 0x534371833f14a6)) (q (w 0x1f04086815f148a 0x3bc24c81a70d2e 0x1444729421983be 0x53411282189723) (w 0x69c34b87c1021a 0x77c34280ef1722 0x3bc1ab8add171e 0xff210cc4210cae))) (q (q (w 0x36da1fec5b90bfe 0x195c45e8add8cb6 0x22425c7c499138e 0x8645c7489194a6) (w 0x1dc3be42198842 0x17046db8b4f0466 0x15bc2888a4c971f 0x3394585833f109e)) (q (w 0x195c42885bf03c2 0x184c33c4a4d81de 0xbdc3e0864500fa 0x7843f886971616) (w 0x195c45981a70b7e 0x2e3a5d1cb9101de 0x67c2a54b6796ce 0x2d9a5e4c51b171f)))))))) (q (q (q (q (q (q (w 0x294c1aa864505a6 0x3bc1ab82f105ee 0x195c56e4b678cae 0x2e8c5b381e1118e) (w 0x86421080c7149a 0x29366e2856e8433 0x2d9e0778a5305e1 0x29da5d1ce0910a5)) (q (w 0x214445f87c907d2 0x2fb60f9822e97cf 0x26225f9c511137d 0x262610c84210cae) (w 0x344113849917cd 0x2624322865d05ee 0x8642108657018e 0x262670487ca844f))) (q (q (w 0x294c138804b1bdd 0xc2c18382c105ea 0x21a41b481010932 0x35406d876106b2) (w 0x2cac70584b701a2 0x12645d189890202 0x7340e2865719a2 0x31c48a83cf0cba)) (q (w 0x139411384210cae 0x231a113c2190976 0x21444598b9115ba 0x108432b80c7044e) (w 0x1d862dc8de8844f 0x15ba4c4c65d1a61 0x87c07d86131b92 0x7842df86570aae)))) (q (q (q (w 0x15bc01e8dc4843f 0x191417b8ba38ae6 0x7845448be78c82 0x195c25d82270b7e) (w 0x93a10cc2190842 0xbd417882d103b2 0xabc423422794a6 0x211e08687e68843)) (q (w 0x20e424c89c7106d 0x3c0f84bfd8432 0x8bc118825f0a1e 0x12ca12fc6390c6a) (w 0x31462888bff8932 0x20dc5c8859f1085 0x21045fe80c71056 0x18fa063c00b0432))) (q (q (w 0x66447b4219870a 0x2ff660c8b3c8c7f 0x16fc0f08be713d5 0x33945848ba29833) (w 0x306632b8c1898bb 0x319e12789b50edd 0x18cc25b82e10ad1 0xf3c06384990aa6)) (q (w 0x323e294892a8ad3 0x26da1bdc36b06f5 0x4e252bc34914ae 0x179c2cd4d2380d6) (w 0x34ae10484329a4b 0x2cd60ee8b350459 0x34c615282b1064d 0x34b408281030835))))) (q (q (q (q (w 0x3566161834906d2 0x2c446888714d1 0x143e104850e910f 0x33f26b0c02f12f5) (w 0x19042b94d83974a 0x44c4a24da78c6a 0x36de1e78d86928b 0x22ec0638349118a)) (q (w 0x255c5694dbb8016 0x126407b84c907c6 0xf1c6c349578b7a 0x2f426e2ce4915a7) (w 0x255c55580d10976 0xd2428887d11b76 0x2c45d86cf05da 0x22f24abc397018e))) (q (q (w 0x216a5e8c84f1a5a 0x36dc4634dbb9322 0xd246dd8b911b8f 0x4545e88dbb8a22) (w 0x2f4607b80c70d8e 0x31c6e4c3491b6d 0x13241f58e3e9bd3 0x21441618aab01ae)) (q (w 0x3dc2888cd11bd2 0xfae24c80c70692 0x22d25e8cbd112ad 0x15a445a4e099656) (w 0x22f469586850ad3 0x382e25d87f71166 0xd247058a231b8d 0x157c3504dc7818e)))) (q (q (q (w 0xb0c342863305ca 0x126442788b3117a 0x36ec0634e0b8692 0x255c0638dc71c16) (w 0x27243d54bd197a2 0x37a455580d11a0e 0x36ee28880c70692 0x2f464ab86c717a1)) (q (w 0x371e06383491645 0x1f1a70ec8ed109d 0x371e5e888b31b8e 0x371c1768de90f91) (w 0x13925e8c0c717a2 0x16fc64384bb022a 0x255c5e88dc78caa 0x1cfc46b87c09c47))) (q (q (w 0x1fdc28d81a706a2 0x254c6988de686a3 0x1fdc28d8351034e 0xfa44c88507098a) (w 0x13942df83490932 0x12ec45e8d2b116a 0x1fdc32a85bf190e 0x235c16b87c086a3)) (q (w 0x77465381a7122e 0xd4427287f70d12 0x321c06384bb1c46 0x255c5e886550b7e) (w 0x20346e28d8286a3 0x1cfe0d388d68d13 0x371c1a4859f0d11 0xd44511895717a2)))))) (q (q (q (q (w 0x1b1c45e4351818e 0x213c06385591ab2 0xd446688bd112ae 0x183465c82148d13) (w 0x78c119822f13da 0x44c086877d00fa 0xa1410a49ed8b7e 0x3716119822f1a63)) (q (w 0x255c5e886c713d9 0x1a241a4859306a2 0xfc471f49ed818e 0x31c06b82c30a22) (w 0x1f2c4dc8a249b8f 0x2aac26483e31b8e 0x12644f687bd0586 0xd245e8855912ae))) (q (q (w 0xbb4288835119a2 0x27b607b80c70d12 0x1eca512ca2310b5 0x34468c8d071392) (w 0x14441a48a251556 0x388e06386c71b8f 0x38fa3d6c9c90f59 0x35c1618b2b020a)) (q (w 0x144406383491556 0x2aac0688d070f5a 0x1eb628880c70692 0xd242ac804b1c7d) (w 0x1ef455580d70586 0x144417689ed1c46 0xd241a88cd10d12 0x2f444ab80c70932)))) (q (q (q (w 0x1a26366886486a3 0x255e28a850d1285 0x22ea4ccc5bf1331 0x1a261a8800b0d12) (w 0x2d8a2b0c561096d 0x335439c49ed867e 0x2c25d84e3035e 0xd4443787d10e73)) (q (w 0x144424c8d710016 0x365a5e8c0c70d12 0x126425d81af1356 0x1a2443789ab8a22) (w 0x2c3e8835117a2 0x2f46063868914fa 0x29fa67dccfb0bb9 0x14444808d7b009e))) (w 0x240643880c705fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,32040223829836485148057604),(5,66527433515093),(6,824251651481321574),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,8560104494653659848837),(27,1148518522240155671),(37,47834259185671),(52,144128933447737351),(64,6457045051565979779204),(89,869298643810984098),(93,155037179535383),(94,1026920230843105380),(95,26297162090371741957390355),(99,6235476935654773530676),(101,1121523314164293729),(102,12950091770787864870978),(114,218259904036963),(125,1153058410180960425),(131,84122706968597),(161,48362678163893037057048644),(179,8080619758073133826195),(189,571992890495377456),(190,923346238124015764),(193,8523710524),(221,1148524019999588512),(222,224307217989731),(223,216060880781411),(224,17114800359),(225,544992186539229222),(231,684616968724733976),(234,1315079681447600132),(235,1315106069726666756),(245,810742502202318980),(246,391859901523484697),(247,1026918033095172228),(248,1026919682631049348),(252,619044377583409274917980520580),(254,32038895686787773938122796),(255,1324114368627269638),(264,819750800968704134),(265,1035923583082487942),(266,1035927981531652230),(268,1148555360644874433),(269,1012666085185398941849200246788),(270,454910297111961625),(271,1121523316177674409),(275,9002826355171669590164),(282,74356059200793093166407842),(283,544996034964398118),(287,1769972931565568044),(290,35737819324436),(293,468429892288667684),(294,468430991934283783),(295,102266259734690),(303,41377191133632403310563221115025801352),(305,9445800424966601416864),(308,549711874340253387154758221972),(310,1067474069577007252),(317,30239925592079),(319,544992186538844167),(327,609136625549358428175966994566),(334,1117010365600940053),(339,140750441693329),(345,14647012062339038109700),(358,163425616602537183589726994436),(365,837769598330101906),(367,1315106070867517444),(374,436895897461628953),(375,74357498236005668575559814),(376,103366241058964),(381,12148121733),(383,38387896201707409774387255),(384,441403896880578610),(392,58829375463477),(393,8781695141208258961583),(394,104465886920854),(398,1107989974220185750),(403,67102135280663800927486102),(404,441397847687389234),(409,14966907031),(410,572017632124526614),(412,9076897086833086128283),(413,311992929939422362203222278210),(414,609136625549358419929361334407),(424,77679719387175579248402497),(427,134152566628500),(431,1107986125593821337),(441,490943490231140372),(442,869299743725289634),(443,106115691282594),(444,1148524020670759074),(445,572024227247915055),(455,6936754982421592703109),(460,468430992873914404),(461,50581561843748),(464,454911396824915993),(475,1121492525825441925),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(485,57181383442509),(490,572010484829167648),(492,11953940565911115702276),(494,13691822212),(495,1026940575633998021),(496,15302434948),(501,37886689696887341121102816104797610049),(505,12027736550504854511622),(510,9408961000907847622825),(511,126457663250566),(514,8412399899736201928725),(525,2028404388097684947838993942331398),(526,1148555359436914863),(527,463918595878346759),(528,779215655006249095),(530,15053020595190753755202),(532,923326993851793540),(533,140202498285778),(534,69825297244231),(535,932334193106534532),(537,616563962926232836933973983382),(538,986377388634980484),(539,869299194305052825),(540,119860593524899),(543,53332018872340),(563,38387453479846891496267846),(565,7121258456904046477460),(566,10810269458237556883522),(569,1153061706366836926),(575,127008023109777),(594,15052948535398095282194),(597,2109625644049131934423140899274756),(599,1148554809681100897),(615,468430992672546863),(619,999917878962077846),(622,495453140528439366),(631,7748447760357436604563),(632,262472305979644112343537303579),(641,76774685648313290471948430),(647,616568497025439369823633350790),(651,262472305979671137239970709570),(662,1837528578062385196),(663,9187550532977523703905),(671,8191151602079091572878),(682,1148544913740587177),(686,140750441750690),(688,3726688205987186515988),(692,4665372669449311332460492980150357),(693,4685909891720541642777),(696,1062977070777794724),(699,30225580658762184805892100),(710,1108012515215138985),(711,131407277514886),(712,1121500773102272665),(713,69825498619964),(717,1071984270166769830),(719,17114800357),(737,1744450652739608897723787269685252),(742,6107603004),(743,77380661402821426129911970),(744,9003051565391419875492),(745,3959857188),(750,1639370194458083372),(754,9445804950009255690412),(758,74357498235990273802297510),(759,1648378493358686271),(760,1648386740299874350),(768,1144045712428351662),(771,1040437628137422984),(772,70125224696536460587991193),(777,77682671420237203461447816),(778,125906363785389),(779,2576140873485902440565880637571116),(781,9445804950009255952588),(799,35735805804561),(824,572024229798355023),(825,486445941139456085),(829,1153058408234393753),(831,9371909829038640128025),(832,140754200363224),(836,77679719387175579852398677),(841,869299194305052817),(842,936832844864536709),(843,761196308224704647),(844,83020040822866),(845,495453140528382039),(850,1765480330611507246),(853,1116971880478351369),(859,864795044384964763),(864,1153061708313116862),(865,131401304367238),(872,1751936540138848260),(873,1148518522441482390),(874,1769950938648330244),(875,1787965337157812228),(876,9076770979996205498463),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(884,14905446628856040955950),(885,25389877416323669033009156),(886,3318037),(887,3350805),(888,3186967),(890,1107986125593895078),(891,1099008066954502340),(892,9187541525778134745284),(893,3350807),(894,3219739),(896,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,1148544911861424294),(910,3350823),(911,14646976032994075500562),(912,67076987822125),(913,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(919,14352044320389790793794),(920,14499618272979467206722),(921,14794766178158820032578),(922,32038895677780574549164076),(924,614076596392033652884569251925),(925,436900846606229529),(926,3350847),(927,92919001432197),(929,3252549),(930,3318085),(933,3252551),(934,968374537145360519),(935,3318087),(936,14942340130748496445506),(937,88255422209552704338296836),(938,14610298737421724516418),(939,1040449722765156487),(940,127005338443912),(941,32947139582506186584784942),(942,262472305868950137102397882384),(944,75264635322568908907266102),(945,15089819494548301324294),(946,631416522281496055744790970503),(947,968361891083747464),(949,544994935452770340),(950,80273342496875),(951,9076843046387410395302),(952,92368775725188),(953,1026900988382969956),(954,80273342496852),(955,864771401797632064),(958,1143994578694602878),(964,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,684627416702812184),(970,6778691661),(971,1031427681043259561),(976,9408902454111483855017),(977,1121499673590669445),(982,21010970657878739017561675792665787936241617477687),(983,436899746759057433),(986,9187514495383337353363),(992,80273342496864),(999,91813382119477),(1002,77379812613877415105822880),(1004,571993285661066193087746924678),(1006,57181383041069),(1008,5172633490890096238072543470485671),(1010,136347495702621),(1011,810728206269186100),(1013,1040435979809554582),(1014,62871226962398830050476096),(1016,1031423831812808851),(1018,57181383336013),(1020,436895897126084628),(1022,572024230267854903),(1024,5704917069),(1026,119989023840511190087385094),(1027,274855635860936928313903366196),(1029,923346238124064922),(1035,73752924623199419241889884),(1042,454899300049461268),(1048,2150098844208105591415719610859524),(1055,391859898503315476),(1059,6641517000300547833908),(1060,1117015317564457080),(1067,869299743322611874),(1071,8560329705973257527465),(1078,77378373745318368619266201),(1082,32989040254996),(1084,1031423831812767891),(1086,9408663734191759048854),(1087,7248289851),(1088,1035926876180766772),(1090,15089936610131060293671),(1091,41208218062269715923098984096673005586),(1092,14647138180723541983236),(1093,1144039658134085701),(1095,1116972980930379896),(1096,1148517422460141730),(1097,9002835366219214913669),(1103,74357498236005667501957255),(1110,9076667379610442629270),(1116,17614380552460606341468262458105921544),(1121,7181320242),(1125,35738289135648),(1129,123315119627687931564097602),(1131,761196308224721029),(1133,56631157776466),(1134,1148554806257565748),(1135,103366241099909),(1136,8523595838),(1137,51682885672982),(1138,779213455983067284),(1139,59379802611780),(1140,69825297276990),(1141,468430992404308006),(1142,382838957366747161),(1143,7305658333200229924999),(1144,113260906021007),(1145,1071984270166614182),(1146,391843406298685460),(1147,17593863946257),(1148,855784545856987271),(1149,423386197889835033),(1150,34088551882774),(1151,9371810785588281720979),(1152,2832456007480702812992667796171891936556417047),(1153,9408839395470833500310),(1154,1148554808607260825),(1155,106115557081250),(1156,84122774044758),(1157,1148553160883421371),(1158,51682885673030),(1159,55531511914556),(1160,54432134520902),(1161,140200014823574),(1162,1121531563521802409),(1163,140200014921878),(1164,1049444274347475008),(1165,8523726942),(1166,123314344747336099095494722),(1167,13691822217),(1168,382843355748802585),(1169,8523726910),(1170,1324114369768120326),(1171,58337681351875366213795860),(1172,572024229194113079),(1173,69825297129527),(1174,454914145603756037),(1175,968379483134885942),(1176,1026887242541228128),(1177,1992356458997481521156),(1178,855768601864618126),(1179,454892702778163205),(1180,84122707067016),(1181,869296994543542434),(1182,30240126828564),(1183,999883789940473998),(1184,1652879341253935148),(1185,262470492037476332793191841836),(1186,819739254955474998),(1187,9076622340864785694855),(1188,1040437078246555702),(1189,134153036538003),(1190,9076901584935490994326),(1191,1148522370866495638),(1192,126457663250599),(1193,84122639843424),(1194,106115154387079),(1195,262471398990104467996261335084),(1196,468429891147554852),(1197,84122639433780),(1198,1108020210789826710),(1199,1098981675453816980),(1200,105015844151461),(1201,945853788350218387),(1202,945856537129287827),(1203,8781695141206178586793),(1204,855784546259771542),(1205,1148522920622260386),(1206,1107991623487602838),(1207,1044941227764777096),(1208,571992890495336480),(1209,69825498669118),(1210,7969961814377993674887),(1211,140203236565190),(1212,1148518522240155798),(1213,382843355748802580),(1214,8560329678483520290951),(1215,1144045712428294318),(1216,1153027620230996128),(1217,4685909891719199383574),(1218,968374537145335958),(1219,118208439959606),(1220,1121530463137759401),(1221,1153052362061488304),(1222,1040449173949046870),(1223,9003056068993060806820),(1224,8523579452),(1225,571992890495352870),(1226,609133602681335011797570863156),(1227,47834460635158),(1228,1121531562515169449),(1229,69825162911797),(1230,972865490711019653),(1231,141303955308628),(1232,74357940935341591244529842),(1233,45633759518740),(1234,274854729019115366590001463342),(1235,119989097627488584571437060),(1236,572008834085085222),(1237,74960521948452673588748373),(1238,262468981064678267941168398340),(1239,144296838723723621971026709771024144056324),(1240,29319845718422571964620825),(1241,53332488224785),(1242,1040433780048076967),(1243,67077457584181),(1244,91812912316438),(1245,32989040255012),(1246,3984965149814021595204),(1247,55531511930965),(1248,1121496924677243028),(1249,572010484829143110),(1250,55531511914578),(1251,55531847458898),(1252,53332488495121),(1253,8560081976655388745861),(1254,75318694191124),(1255,3837386668333064380454),(1256,34088551882790),(1257,9076798001593970114583),(1258,628940642424331266672850813070),(1259,468429892288643142),(1260,81919790981188),(1261,74357940741665912989597844),(1262,15905800284),(1263,1144039658134380649),(1264,1026920778719633462),(1265,4058752127208035762198),(1266,1918569481602930360324),(1267,8523710556),(1268,571992890495377446),(1269,1153058410315186357),(1270,869291495843684413),(1271,999905232900243598),(1272,1026926273861558336),(1273,90713266470932),(1274,869299194304995488),(1275,436900847075991577),(1276,117661570228358),(1277,7674638264415596716168),(1278,77380034150470326601253037),(1279,391847256132993049),(1280,1153058410180968631),(1281,1153058409375514776),(1282,1148555905367113890),(1283,35737685065760),(1284,423386198426705945),(1285,4685909891719534927897),(1286,12684574812),(1287,140750441808034),(1288,59379802611732),(1289,55531511914516),(1290,262474119626695511910847709250),(1291,414377898519330836),(1292,114905475416096),(1293,1153058410315186405),(1294,73753035317191151377662044),(1295,382841706145816601),(1296,423386199433338905),(1297,572010484694786101),(1298,76773504597267680332267573),(1299,454914145603985433),(1300,454916894383054873),(1301,59380138156052),(1302,486442091774648345),(1303,999903583431557270),(1304,126457663250575),(1305,1026919676791791668),(1306,105011884277870),(1307,314473646127153998484904353836),(1308,382836208453320729),(1309,1071984268623085677),(1310,1098981675453816996),(1311,1026920776303419446),(1312,67076383940677),(1313,144296838723706290810587421937615168020501),(1314,103366240944275),(1315,1098977826827509908),(1316,53332018855968),(1317,1144031964371361887),(1318,73753035317191153592598660),(1319,414377899526103065),(1320,572024229395554366),(1321,103915996954786),(1322,8412580039323250327572),(1323,59377990410260),(1324,414377899324776473),(1325,7084360464602545954841),(1326,71335183677927803335647252),(1327,382835108740366361),(1328,486445941139210300),(1329,1116949888635691093),(1330,6174695484),(1331,8117414164280642797713),(1332,50583239688252),(1333,1126004373065261234),(1334,92368640614409),(1335,69825297104947),(1336,436895898602676292),(1337,999903581619536019),(1338,869298094457880736),(1339,391858252256043033),(1340,67077457748045),(1341,815218059786330197),(1342,436896998315434009),(1343,572010484829167686),(1344,609126650398519927660924878935),(1345,53332622876704),(1346,463918596079673369),(1347,9408965512754617868478),(1348,9187586568371679445144),(1349,1121531562716496053),(1350,631419243840446821342454792354),(1351,436900845532217353),(1352,7248502869),(1353,30240126844950),(1354,45633423851542),(1355,391851654179504153),(1356,47833453846550),(1357,117661570228391),(1358,7674606730971398152334),(1359,119687567144360528807575596),(1360,2150098843603716468584700197396484),(1361,238708374114467845),(1362,1040457421158785193),(1363,77077581330139682321072300),(1364,7674638263316085088398),(1365,50581561843732),(1366,572010485164728400),(1367,7674624745369370738828),(1368,572010485164728352),(1369,9003074083391569952837),(1370,77077728904088974469177506),(1371,9371972879434899955794),(1372,8412580035474758303764),(1373,720660062952030231),(1374,6752080354657738432599),(1375,495453140528439334),(1376,990912327162527892),(1377,98417364082708),(1378,7674638252319962136712),(1379,752170961121763381),(1380,1157564758922084416),(1381,118761685459092),(1382,1107994922022486151),(1383,67076719550524),(1384,314470321470415540720478142508),(1385,108308405592124),(1386,7121289985950399873177),(1387,14610298739071461736514),(1388,73752444805181622010978437),(1389,4990047236500344315675665480597638),(1390,140204444647593),(1391,1153027620096721056),(1392,118209782243481),(1393,9076870067985174544455),(1394,69822476669742844266422359),(1395,12818833502),(1396,1107986125592780823),(1397,972865490711134341),(1398,136904701681880),(1399,140754200355032),(1400,468429893161099300),(1401,9445602263833748193440),(1402,92919001407633),(1403,56631157776406),(1404,1148524020133937318),(1405,103366240837765),(1406,990895284665188500),(1407,1121499673590669476),(1408,56630687973398),(1409,9076843046387410083975),(1410,490949539155984452),(1411,9445881518900173889726),(1412,124807187701924),(1413,124806717800596),(1414,9408911461862038323366),(1415,1040457422433755271),(1416,1040432131183132807),(1417,8191210148874247389329),(1418,1148538315999994054),(1419,1031423832416747653),(1420,1108016912255041711),(1421,1107986125795221654),(1422,1040435979809628310),(1423,999899734335553686),(1424,9408663735841026490518),(1425,454910295635566617),(1426,468430992874070054),(1427,1148544911525945506),(1428,6494006103054195196039),(1429,56630687997974),(1430,1121500773102297223),(1431,9445881518900173586611),(1432,9076870068535266418886),(1433,106115154362518),(1434,604184865318429917036764512392),(1435,7248511027),(1436,140200014946457),(1437,8560081978854747611269),(1438,77380661402821424854696098),(1439,1121500773102297238),(1440,1153058409375260853),(1441,1031430429688086681),(1442,56631627538470),(1443,125352446599252),(1444,63777589254200074196631684),(1445,1026919679208005684),(1446,1148544910854791304),(1447,102266461036706),(1448,633902377658542324192136994978),(1449,74961296743230619606220936),(1450,131407076188294),(1451,1148544913941913769),(1452,532369531816794499237045960839),(1453,67623992074276),(1454,247715573369307155),(1455,56826191711672146827321412),(1456,1108003718585311413),(1457,869298093987987519),(1458,815233455163998292),(1459,815247201072857241),(1460,968371786755506323),(1461,14429888659),(1462,9150454357554480742416),(1463,25994340335139282386731012),(1464,2287643990609495269397),(1465,47832917008403),(1466,34088551653395),(1467,17614218290707897049534109230584750124),(1468,53332421550148),(1469,572010485097603104),(1470,45633893752854),(1471,3394583749619435618324),(1472,8191210140627239051399),(1473,10805051408),(1474,981897982156210240),(1475,7674638256168252801157),(1476,69822679752751),(1477,1148524020469465248),(1478,6494033124651959435400),(1479,436900847075991569),(1480,572010484829167671),(1481,876604),(1482,876636),(1483,1002768005627685544232784904196),(1484,53881573171255),(1485,6174507067),(1486,9408965508355497582782),(1487,1117010915222388856),(1488,69827176046639),(1489,9003056068993060470933),(1490,105015642783906),(1491,135252682399907),(1492,30239858483222),(1493,50581897322528),(1494,47833453633555),(1495,6174548027),(1496,53332622385169),(1497,1148539963723554978),(1498,1004420927289540672),(1499,468430992672219143),(1500,31435871794158843363450912),(1501,56630687506451),(1502,468430992672809039),(1503,3837377684772437008389),(1504,9445881511203122577584),(1505,486445941273698372),(1506,9445881489759759950000),(1507,8523702366),(1508,1004356049392115729),(1509,391858252256043027),(1510,1153058410180567209),(1511,572024229395554336),(1512,77682634256467102534393941),(1513,69823350923296),(1514,4021845122763840700453),(1515,108312969494662),(1516,468427692124020744),(1517,140203236565158),(1518,140204444541154),(1519,14966317118),(1520,1098981675319574681),(1521,9076766462650871070886),(1522,9408965512753543913662),(1523,9113790578280315134116),(1524,9408947493956987895931),(1525,1783486482179801134),(1526,1044928033289469991),(1527,69826370846779),(1528,932341890627543180),(1529,55531847475285),(1530,9187509969790390550692),(1531,6641575533349660557364),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,9445881518899099697314),(1535,50583374045252),(1536,571992890025566240),(1537,9076843046387410460847),(1538,981902380337037398),(1539,12684615772),(1540,9408947493957323702462),(1541,6107603012),(1542,74961370777932934717407352),(1543,468429891281420293),(1544,999917878961684551),(1545,53332488609824),(1546,1107989974488637606),(1547,33539064520742),(1548,1153058409173917865),(1549,77380661402821425861402786),(1550,122408425186410819356295234),(1551,119688342092277903713206338),(1552,122609975935060),(1553,140202162446514),(1554,53331481591825),(1555,106115355779234),(1556,53332622442513),(1557,134153036538019),(1558,1130537659036631188),(1559,8707908163811694420101),(1560,609136625549340423124380074134),(1561,103910023536708),(1562,67102983767830900373586054),(1563,106115020128404),(1564,1153027620096704657),(1565,134153372082339),(1566,92369245626500),(1567,986391683225780364),(1568,122602056712224),(1569,1153061707239055513),(1570,69823657410009289765077124),(1571,140202162446517),(1572,936844940499099788),(1573,77380661420849020724936866),(1574,6493974569610130817159),(1575,1148554810553598168),(1576,53332153114692),(1577,1842000837849948164),(1578,468429892288561160),(1579,40878426359450087458638480498427609236),(1580,11275083869),(1581,47830903496711),(1582,73753035317170261797970084),(1583,1044961021390258340),(1584,753731),(1585,468430992874135631),(1586,1148517422661386385),(1587,609136625549358421578226147490),(1588,616568497025317755590928416865),(1589,3837386691975785865248),(1590,468430991464718404),(1591,495453140528414807),(1592,463906499438460975),(1593,463901001544548359),(1594,144296838723706290810476723457673614475268),(1595,468430992672694351),(1596,495453140528439383),(1597,140204444549336),(1598,122602056810576),(1599,74357424381469331744276614),(1600,391843405828882440),(1601,6198795139783477764230),(1602,1819482839713095684),(1603,1121530463204868279),(1604,126455112474729),(1605,140200685994137),(1606,8191345248616261517459),(1607,572004986733994039),(1608,7674638263316085088392),(1609,6778740821),(1610,9003056068993060610221),(1611,720660063085305865),(1612,140754200461543),(1613,54432000286740),(1614,9003074085041173471396),(1615,815218059786289237),(1616,69825901322327),(1617,9371702650813209567317),(1618,9187591030180804223061),(1619,8560113501852780404871),(1620,56631157776469),(1621,720660063086321797),(1622,1121526065091354820),(1623,6457112614906776092808),(1624,450660955346235410771977764998),(1625,99517077823622),(1626,9187519006128649724039),(1627,1153052358302605393),(1628,1121527164602982497),(1629,1153058410180960485),(1630,2150168177918503742550628370685956),(1631,2150158270771006118238528899162116),(1632,56631627522084),(1633,9371914347487110922366),(1634,1035925232349929606),(1635,55531042127892),(1636,125906229543045),(1637,53332421566496),(1638,52232909922324),(1639,10847144930335655092230),(1640,67),(1641,490949539357368390),(1642,972870438983245957),(1643,6510256195),(1644,9002898420463094104198),(1645,436884899660742676),(1646,549493036112338997),(1647,67074706038837),(1648,140754602934447),(1649,1148555359436914878),(1650,1031427680908943508),(1651,1153061709118496990),(1652,8523538499),(1653,391851654649405465),(1654,75323526398020),(1655,8523368657784919343254),(1656,1153061705292783769),(1657,140200685936793),(1658,100615448461408),(1659,140754602811582),(1660,2150175605558518084890695901233196),(1661,32947139744644019507281964),(1662,75262642858011976906588310),(1663,17593863929873),(1664,292766964148117536),(1665,9076770979996205965462),(1666,71939646596761015184359593),(1667,761192459732680849),(1668,571992890830938144),(1669,35738289086496),(1670,9445804950007712161961),(1671,1153058410180960472),(1672,9076798003793396162695),(1673,8191327264457945718919),(1674,999917878962151559),(1675,73753035317191154062360708),(1676,572010484829003831),(1677,89618654216292),(1678,9224480056518695862323),(1679,1130525566757953671),(1680,32039855016569794759639046),(1681,13745371906055),(1682,1044962120431878255),(1683,968373436022988947),(1684,9408839397120100843670),(1685,75264155630643656852258966),(1686,571992890495377430),(1687,4685864843627626668057),(1688,1035927981732978822),(1689,140754200232105),(1690,35737685082148),(1691,7674768869354546274440),(1692,923334691372802184),(1693,1062977070777794597),(1694,212945636025596127444004290564),(1695,684599925623136277),(1696,83016819294246),(1697,1108005919353659542),(1698,9076798003793396162710),(1699,1107986124788383891),(1700,8560329682331811217544),(1701,1121523865933775031),(1702,97311141568544),(1703,7932955736241568268438),(1704,1648386740299874343),(1705,1148555359906676919),(1706,1108001519562055830),(1707,1040432131183288470),(1708,38387084513428674034720821),(1709,99516742271076),(1710,1031424932129833108),(1711,999903581149773966),(1712,3136216737647807332357),(1713,47832447107091),(1714,544996034964373574),(1715,1099004218327802025),(1716,1031424932129874068),(1717,423386197419933718),(1718,7231862348606625349765),(1719,84122639843412),(1720,414377900465627161),(1721,67075914219597),(1722,1040435979809603750),(1723,9408911461862038323398),(1724,71939646596776409689276550),(1726,1148545463832068262),(1727,2576128490155799620174094440783916),(1728,3136266277794537988117),(1729,9187302802008508219542),(1730,15089819494550180372486),(1731,53332018757692),(1732,84023517582450822507331602),(1733,20272877106370138091793196425368715270),(1734,104465886920857),(1735,106113677393944),(1736,67076383744045),(1737,1126034609769251003),(1738,9002826357370961207429),(1739,9150548918851393994900),(1740,118478567708927282362368006),(1741,50581092057133),(1742,391858251249369095),(1743,468425493705179204),(1744,88859885128367218314625047),(1745,7674633757517434462344),(1746,572010484829167638),(1747,1112516666678870180),(1748,6752197464742805143648),(1749,1148554810687914216),(1750,100617059377302),(1751,8560320682279045922876),(1752,53332153114644),(1753,69826371133527),(1754,9076667379610442653865),(1755,55531847458876),(1756,14832099388),(1757,37886425985948110160800232336465240129),(1758,84122774044768),(1759,9039945045841385169049),(1760,981897982156111924),(1761,26296571794562482562048004),(1762,70126183859670450447646854),(1763,42206680683188923794231944156652511285),(1764,454916894383153205),(1765,631423777755100336306609701014),(1766,9261373532570816012438),(1767,436884902009765913),(1768,122105418783589787358388268),(1769,7969754636150751002757),(1770,6715299436706505596949),(1771,7248535643),(1772,67076383842349),(1773,999917878961823879),(1774,572017629976780822),(1775,2576128491667288936085707345477676),(1776,544991085618315332),(1777,53332622811168),(1778,1315079681447600149),(1779,8560113505701406646407),(1780,418455773650056004815137972289),(1781,1121515609998917656),(1782,1116976830227726456),(1783,30830043577577798159613956),(1784,262463237744553761983627837444),(1785,1747451633954234372),(1786,554003234286264358),(1787,9187518998980817395862),(1788,74357719601440899416244374),(1789,1071983720276615337),(1790,1040440377856041110),(1791,628944875140655635248625090734),(1792,7969754636150751019153),(1793,972870438513459345),(1794,32038674285319895036256262),(1795,1121522215793647785),(1796,1035880696692514838),(1797,628942455443738449740678307893),(1798,119860593524832),(1799,1040432131384615062),(1800,604171565363247490315808981016),(1801,15089828501747556081668),(1802,572013781216305199),(1803,999917878961954963),(1804,391858251249393671),(1805,1044931881915957381),(1806,6715047235127775502361),(1807,968389931113570457),(1808,69824827506767),(1811,8560329705974398263431),(1812,19949194593124084025966596),(1813,119687567288493311217205314),(1814,1648378493358686257),(1815,77380661164111952570761376),(1817,391847256133115929),(1819,7248240693),(1820,69825498636350),(1821,117661570228361),(1824,73753182900152593737392292),(1825,9076870068535266394247),(1826,69519950026403262925840521),(1828,125907236135081),(1831,609138438938087858917432672390),(1832,9076766458802244731033),(1834,119860593524904),(1835,972865490711109768),(1837,2576168108166508387948204992708652),(1838,382835107062530056),(1839,14647012043646870560774),(1840,14905446626656480772140),(1841,8707894651363544965284),(1842,9445881521099197178046),(1843,1071984270166507591),(1844,423386197419933721),(1845,436884902144024601),(1846,33551602663459632861003820),(1847,3210048751038498021398),(1848,14647106646730057334788),(1849,720660063086248069),(1850,423386199232012307),(1851,1148522920823586978),(1852,83020040822869),(1853,32040297805993102333558828),(1854,436884902143983641),(1855,391843405828792327),(1856,4685909891719199383577),(1857,32040297616812779986280454),(1858,572013783833829438),(1859,57180980633668),(1861,815235105438089240),(1862,7121298993148848980060),(1863,135802303979684),(1864,1107989974220185766),(1865,14905541226988472623148),(1866,15089914069593136472110),(1867,100616455266367),(1868,67076048461901),(1870,797206957395468341),(1872,59379802447925),(1874,1040432130579153043),(1875,752161617890566214),(1876,91813382119446),(1877,454899300049502253),(1878,1040435979809603753),(1880,544751954893114210583598858388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715724 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36944808b911089 0x31c24c8d7110e2 0x1b1c34483510a22 0xd465e886cd17a2) (w 0x221a344c38b145d 0x35c26488e30a3a 0xd2424c80f71556 0x38ea443c511018e)) (q (w 0xa74555490188ee 0x31c1a484bb110e 0x298c288800b0fa2 0x298a14ec00b10de) (w 0x31c437829d05da 0x1ce44d5429d8016 0x2c14e87d11176 0x31c53e88ba853b))) (q (q (w 0x216214ec29d0016 0x19842874739822a 0x221e0c580ac8a1f 0x2ae24d5c1250a1d) (w 0x19545004a2f8932 0x2c0c12f4a638b7e 0x18e433082090a1e 0x143e2dc80fb04bf)) (q (w 0x143a1d0c3a1018d 0x288c2b4450f94c6 0x22f22b4c0c70d0a 0x16422b4c56917e6) (w 0x143c2b48b038722 0x31c16e84bb1406 0xd445e6863d0b82 0x2c0c463450f853a)))) (q (q (q (w 0x143c45987c91446 0x298c0638bcd0c7a 0x219a287c351053a 0x12642878865138e) (w 0x143e1a8829d14c6 0x31c17683a11165 0xe861a8829d14c6 0x3741d08a63145d)) (q (w 0xa741a880c70a1e 0x12dc67681068743 0xf3c59583e901ee 0x143e24c87c7116a) (w 0x143a2b4c3eb1b75 0x704705450f9bd2 0x143c6f48559018e 0x356445e450f853a))) (q (q (w 0x16fc32a86790cb6 0x271e66888b3109e 0x196c517c5bf1435 0x371a512ca2510a2) (w 0x346424c88cf0d32 0x28bc1f54699818e 0xd4434c865b0f5a 0x19da1f5ccd1053a)) (q (w 0x1f4c2df86550cb6 0xfac34cc7c909ca 0x271c5128d190976 0x31c1a8829d0a1e) (w 0x214432a80fa87d7 0x3ec32a85688f5b 0x1eb468c84bb0d32 0xa7428789c707d6))))) (q (q (q (q (w 0x38721f5c0c706a2 0xd241f5850f85da 0x21921f5c3a1018e 0x21c22b4c3eb17e6) (w 0x195433c865b1722 0x2c2b4891910ce 0xe84422829d06a2 0x283a1d0c3eb10ca)) (q (w 0x1792059c86d0166 0x6bc05943eb8526 0x15a64838e2e8167 0x1a6642981c110b5) (w 0x1eb60da89070769 0xeca2b4c1b50ad1 0xe0e2b483830542 0x8aa1f5c24107d5))) (q (q (w 0x7c22b4c1c5038e 0x15a450749199c36 0xa741d085c10576 0x17dc3d6429d86a2) (w 0xe0e0da838286a3 0x34921d0c1fb1be1 0x67c61449c787c6 0xba41a381d6944b)) (q (w 0xa8c1274b2b85ce 0xd8c6e842a3855e 0xb543b7824e97a3 0x19ac5d2831f0c9e) (w 0x33b624684169853 0x6ac5078857075d 0x165c1f184c890af 0x349602e89f88993)))) (q (q (q (w 0x33726acc0c10635 0x12ec2724d718932 0x132607b84c89af7 0x16626d2c099049d) (w 0x16a40054dbb8bfe 0x28e416f88ec9b8f 0x37a666e883c9ba3 0x36ea62ec1e118b9)) (q (w 0x36ee331824f136a 0x21a2705c5ab0015 0xaac4fd4e1d8b52 0x37e63358df893f7) (w 0x271a0b4c1690a09 0xd94568450583e6 0x39da4e3c6b30d5e 0x2e940ca4e238716))) (q (q (w 0x32762d78c9c9c4b 0x15323f5cba50fd5 0x4540aa4e2f890a 0x38d629a8e549c63) (w 0x164271ec2c51285 0x38fe5d2824f05aa 0x27404c82951c9d 0xa562988d28813b)) (q (w 0x300a4a2c1151289 0xeec4d64c038cd6 0x30c63348c30935b 0x2fa694ccd11c51) (w 0xd5c11340bf8596 0xb2e1ab89da844f 0x2f9a436c1af10d9 0x196462e49db8c6a)))))) (q (q (q (q (q (w 0x276146809c97cf 0x9a217fc68505fd 0x7dc4e74269834e 0x173e1c285ce939f) (w 0x2fba62ec005199d 0x16e412f4bef86da 0x333e0d58eb084bf 0x31e251bcbc7146d)) (q (w 0x128405f4c798b4e 0x10860d48420817f 0x11aa646c0e71919 0x1b2c2e7446b8356) (w 0x97e32a825e8b9f 0x33fa65acacd1969 0x103c25b4e298332 0x391e2018a7e881f))) (q (q (w 0xc9e5d28b13064d 0x24d2589c1630321 0x1e40a74e4b82de 0x14fe29f89d49c9b) (w 0x207a727c2d50545 0x11241ee4e538b56 0x190432783189cb3 0x3a261b488109cef)) (q (w 0x22d274dc5a9117d 0xd8435a49319262 0x166c32785e7063e 0x131c1f180f70b3a) (w 0x270e291866b1386 0x131274fc5a91169 0x16a441d4ea38af6 0x3ac6092877c9d5f)))) (q (q (q (w 0x89a759c5a910a5 0x12644d84eb581de 0x1f242d287ca9363 0x3ae62d588b29d6f) (w 0x2c3274dc5ab1d35 0x71c0e5880d0be6 0x3aee2d587c8961b 0x17dc3ac8e3b1a09)) (q (w 0x16ac3fd42498492 0x211e08988469a0b 0x20c2163c2c705d1 0x209641282eb03a6) (w 0xc6a71dc11f0fcd 0x1fac75ec1c9038e 0x16e450047eb8cd6 0x15e400684329403))) (q (q (w 0xa1c127400d8412 0x8243358ada850f 0x2b6e0368aa28867 0x179c2cd88f31501) (w 0x18a447486af06c2 0x270e33585231386 0x2a061e283c110bd 0x2a045d281db1a91)) (q (w 0x2e126a4c125023e 0x1a2c27c4b85812e 0x24dc1e9895889f3 0x1bf40ae43d383a6) (w 0x270a0aec4c709ee 0xb9a27bc2090b6e 0x193c6ba4959858a 0xf8c2f383610b42))))) (q (q (q (q (w 0x131c265833511d2 0x2b8c26245a18cd6 0x2b8e35a88e90bce 0x37742f38e6719d5) (w 0x37760808ea90202 0x128405f815d0e2d 0x1b41918def03fe 0x320443a827900d6)) (q (w 0x33441618e330612 0x12846f740bf8202 0x1416282833482bb 0x572733ca0b1ad6) (w 0x23ec6b584c706de 0xbaa0aec10119a2 0x399a680c3471a02 0x132a733c5230202))) (q (q (w 0x4141848ea980a2 0x3b0610489c29d7f 0xcd4444846517d5 0x1d041ec48898996) (w 0x2fae21e84148e83 0x23a2761c4f7101d 0x222419a84c70502 0x35ac754815c9113)) (q (w 0x9e46f7415d8202 0x3b1616189b89d53 0x149c763c49f098d 0x1b4437380e29d93) (w 0xac1724ecb99a2 0x128473a4ecd9d96 0x24cc25084c69ceb 0x43c75249339d96)))) (q (q (q (w 0x3b3e04880aa9d4b 0x21d2047c243011d 0x2aca766c2c31d9a 0x84c18a4ab38baa) (w 0x3b4e67f87989da3 0x1ffa76ac9b90b39 0x2d1276bc1cb17ba 0x2ba61f484cb15d2)) (q (w 0x4ea76cc4390785 0x146c2654edb8202 0x3b7e15e82309dbb 0x38d2770c36d0e49) (w 0x179c63c4e358a7a 0x3b9613e89429dc7 0x632773c55318d5 0xaac127432f865e))) (q (q (w 0x3bae73a8eca9dd3 0x1f6a776c1151665 0x1cc0a64c2b9856 0x3bc65e388d49ddf) (w 0x132a2f7c5ef0d5d 0x236c1f4862d1b42 0x3bd60cb83b29de7 0x23224d3c103134d)) (q (w 0x3a0a77bc5c718f2 0x23f4184836706c6 0x1cc413e86a49df3 0x1a9677b8c79168a) (w 0x105c208802907b1 0x12c0238a9498f3 0x1b542508bca8097 0x3b52038c0710dca))))))) (q (q (q (q (q (q (w 0x1c2261c3e30986 0x93420884170052 0x1b82038ccd107d2 0x1612372c0d901a6) (w 0xb9a25ec62d097a 0x47c7584a959c7a 0x38f62d588669797 0x113622684490ad9)) (q (w 0x3ac61b0851b11f5 0x1f2a76ac5a9119d 0x3bee0ce8ef78b52 0x2c023a3ce130e8d) (w 0x269c6394b7d96fa 0xd8c5e887230dba 0x303e0368c0e9dfb 0xfc607f83f10995))) (q (q (w 0x12ae1f48bbb0955 0x33ac57b86ad13c5 0x2a6c2cc4eff8202 0xda46ee4a9b8b2e) (w 0x3c0e0f98d6a9e03 0x3a46104866b1d21 0x1f02782c0b51d95 0xa241164f0780ee)) (q (w 0x3c261b48e848513 0x1ca614f86db0e51 0x20a2574c66115d1 0xdb43594e899d12) (w 0xd041724f0b8d1a 0x37bc38b81d3047e 0xc1c0828eab03fe 0x7fe16189d116e6)))) (q (q (q (w 0x1462784c5231e11 0x5d42258f0d8a02 0x93a787c0b102fe 0x1a44601859713fa) (w 0x2c9c73286470d1e 0x27f61bf86cb0be6 0x19b4270894d190d 0x25464a88314929b)) (q (w 0x22dc44e85111729 0x20f44db886a9ccb 0x3c4e28d86b49e23 0x137a598c5f51661) (w 0x171c6b24f1587fe 0x268c25a4d658b92 0x3c5e2ea89b69347 0x334436b8ad71d95))) (q (q (w 0x3c66015800695af 0x177278dc11d063d 0x117c4884f1d888a 0x3a1444d491198ee) (w 0x3a1629181151bee 0x1f403b87b50ee9 0x3c860d38e309e3f 0x225c74288951e3e)) (q (w 0x228c1b081151bee 0x1dd416b89170b22 0x454790807d00ee 0x3a162e08c7a9bef) (w 0x17d42688acd13f1 0x3c7e2cc859d0636 0x27a55fc1f7157d 0x64449a847b00a6))))) (q (q (q (q (w 0x18dc6c94145828a 0x165c03182109b27 0x169c5e142118b32 0xb0c69e4f21879e) (w 0x4f4173804500da 0xa4c1ca4d3d826e 0x3c96031831e9e47 0x4f4793c06f0f49)) (q (w 0x3cae1e78bc29e53 0x1afa570cae10fe5 0x35da305c6c50c16 0x4da796c5fd07ea) (w 0x377a797c13b004a 0x1c8a798c34b0686 0x8b2799cbab175e 0x78c2b98f35806a))) (q (q (w 0x25dc0318bda9e6f 0x24ce775893280c7 0x26b2775c50b0849 0x12e425a80450052) (w 0x162279cc137027a 0x9fc09d80470092 0x2ea65d483a29e77 0x4ec16480471be1)) (q (w 0x2ea4183830b1e5e 0xf0c26a4df196ea 0x2c4314f3d8782 0x16c42b94f3f90c2) (w 0x32e065895c9e83 0x228a4aecdf71031 0x267c28d85231886 0x2cec3ba499f8a46)))) (q (q (q (w 0xc6467e82d70562 0x45433087ef11f2 0x386c3ba48f98b82 0xb541868b4f1bce) (w 0x2b12186c7ef05ae 0x1e9403f823304ce 0x1532133c481091a 0x20642e08267133e)) (q (w 0x67c57a87a484cf 0x2bd63f78d82933f 0x65c4cf88d70ee9 0x267c1588266933f) (w 0xc3418d820715ea 0x198408a85c111f2 0x25b443042679032 0x170447c830d04ce))) (q (q (w 0x225c08a86611032 0x99c6f5895c84cf 0x3a1440c4267825a 0xc3613384bb09ca) (w 0x139440c85c1190d 0x2ba247cc2670976 0x226447c863d0a46 0x2062186c30d1146)) (q (w 0x226c25d865704be 0x206417e876084bf 0x1394186889b04be 0x2e9212fc2670976) (w 0x225a186ce1b0562 0x3c5c2b8425f84be 0xbac17381cd0c56 0x11246ff47618692)))))) (q (q (q (q (q (w 0x1f454048f9884e 0x3a94104822f194e 0x25b603e8f0692bb 0x286a4cfc5c10ad1) (w 0xaec2b44a1b8b76 0x4c742877095d3 0x2bd6270801d0032 0x261c3eb8e9d133d)) (q (w 0x1ddc54587e7022e 0x197c00c8013003a 0x267e57a880d09c2 0x4c00e85c10ee1) (w 0x1dc24cfc99f0032 0x200c3f785a7053a 0x1fcc00e80130032 0x16d41774af5933e))) (q (q (w 0x71c57a87ff0cba 0x64404899f0396 0x114400983dc933f 0x7142dd85730ade) (w 0x267c3fd81cb0caa 0x1dc24cfc7b71012 0x2bd600c8013003a 0x3c6c3c683691619)) (q (w 0x4c0e4801d06c2 0x2cee0e386690032 0x16642f389231619 0x2cec0e381cb0cd2) (w 0x641774b3b8ffe 0x3412177c1cb038e 0x109c00583dd1b4e 0x248c2f38d790fde)))) (q (q (q (w 0x19ac406878d06d2 0x2cec3f982ef0cc6 0x1ddc0e581c7038a 0x7400c80130ffe) (w 0x2cee2218d9e85df 0x1ffc621c5b70fad 0x33429542ef85de 0x329e1818af6819b)) (q (w 0x742d4800b0ee9 0x1edc17780190026 0x31dc6364cfd933e 0x4c00e877498db) (w 0xd5c3ed4c778032 0x341607787da86af 0x19643b98a7b0fed 0x4c00e8d0506ae))) (q (q (w 0x267c3ed8c770032 0x14dc21c43578f6e 0x37c2e14d058a62 0x9142e1c2c301ae) (w 0xbbc3f4830503f6 0xd843c682c318ee 0x267c67e835715c2 0x64009801d0eee)) (q (w 0x118c4a14d798f6e 0x4c122878c9b3f 0xc226fbc01d0032 0x1b5c0eb81fb04fe) (w 0x200c3f487230e1e 0x3a760fd85c29bff 0x37fc1b18f0793a2 0xd244dd87e904a6))))) (q (q (q (q (w 0x31c46fb80d701be 0x31dc3bb82ef0586 0x33f41ab8ae10f1a 0x6400987b7133e) (w 0x3a744f44f17803a 0xbbc6fb87e906d2 0x2b843c68c770eee 0x1edc4cf8cfd06ae)) (q (w 0x3a7600e80190026 0x16f415e807f0459 0x14ec6af87fb013e 0xd8c6ff89091d56) (w 0x3a743be8f17073a 0x35c06f83491376 0x2bd46bc8c711bee 0x91c0e381c5084e))) (q (q (w 0x31dc3bb878905de 0x33f4570878d0586 0x6400987b7133e 0x372a6bcc357003a) (w 0x11f6332847908fa 0x6421c83ff0529 0x37dc23e8d5e9bef 0xd841b4877d1a0a)) (q (w 0x341600c8013003a 0x21d223ec47d0329 0x341463b87e91e0e 0x2b843c68d791212) (w 0x15e467e878906ae 0x743bb899f05de 0xbbe3db80190026 0xbba402c0d71009)))) (q (q (q (w 0x743bb83570692 0x1eda177c0190026 0x162a0a1c48d0286 0x50a1abc1fb07da) (w 0x12d20a1c4b901a2 0x2b8606b899f893a 0x147c1ab81431a42 0x123440185490d5a)) (q (w 0x25c01085a90a22 0x14e423e8d5f101a 0x6bc00c8013003a 0x50e1b082ef0f6e) (w 0x50c21c85331625 0xd8417787b7035e 0x123463e81948287 0x4c00e8021013e))) (q (q (w 0x203221cc2470032 0xecc19f86cb1322 0x144421c82bf0756 0x50c2138361035e) (w 0x4c3c487b71212 0x50e1778019003a 0xece26b847907fd 0x1edc00c8e030ee1)) (q (w 0x27a21cc013003a 0x6449a81910a72 0x1b341d74247848e 0x54421c824702de) (w 0x1fdc0a1880909c2 0x1e2417781af06c2 0x4c4848019003a 0x6bc4fa41438f6e)))))))) (q (q (q (q (q (q (q (w 0x91e2d4841682df 0x8fc379899f0211 0x1444555834d068a 0x200c3fb81f703f6) (w 0xebe15d82288213 0x27440fd85c30211 0xb0c3f48143060e 0x64009801d0eea)) (q (w 0x170457482ee8213 0x1fbc6e3880915ea 0x11bc1ff41098212 0xdf44a283148287) (w 0x4c00e81090f1a 0xbbc3db81c70032 0x12d419f8a648213 0x356c32c80d11856))) (q (q (w 0x1fdc2888a7b0ff6 0x10e608487db0fde 0x10e440486571875 0x42608487db05de) (w 0x28bc3b985a713ad 0x196c36487ef0fae 0x120c00c8013003a 0x10e6177810907ce)) (q (w 0x1dc40e381c5075d 0x10e4447824700ce 0x120c00c8013003a 0x91e177810907ce) (w 0x16a42c286270ce1 0x91c40685e907ce 0x16fc57443af8212 0x10e626e87d70ff6)))) (q (q (q (w 0x1fec3eb82bb17e9 0x10e40e381c50b4e 0x20342f483af1012 0x42417783e7048e) (w 0x7144c741098fee 0xd8473542478396 0x10e60948978875f 0x1edc17780ef186d)) (q (w 0xdf46ba4809838a 0x4a41be831e928b 0x4a419349798cda 0x267e29d84de864f) (w 0xf0c1e0890909bd 0x12ec48449d78976 0x35406d86dc93eb 0x2fd604a890695eb))) (q (q (w 0x30ae27585150199 0x86631b853b0431 0x84a61bc08702e9 0x18a44e24c3b963e) (w 0x31f6326852e98ef 0x1e2263bcc770d3d 0x1e2267ec0e901e2 0x1e22682c10f0232)) (q (w 0x1b526adc07700fa 0x133c5dc4d5f81a6 0x92c2594bb98aa6 0x35e65dc89428497) (w 0x12aa5e5cbcb0635 0x25f2255c06d00d6 0x144c2a7497d80ea 0xfd45984dc7890e))))) (q (q (q (q (w 0x37fe3668a1a9bef 0x177c2b64e038cc2 0x14842654e9d8b76 0x22b416a824e9e0f) (w 0x1ac026813a915b 0x97412b83a49e2f 0x1ac07e813a9e37 0x31765dd8c5c9e87)) (q (w 0xa7a7a2c2c31a69 0x1b7439580ff00d2 0xe7c13a8725047e 0x69c6464069874a) (w 0x5dc35b817e991b 0xf6621e83d88d6f 0x3d0632a85571e81 0x8aa7a3c4e11515))) (q (q (w 0x23940f54f498576 0x1444400854e83d7 0x11c42258dc091cb 0x4443f3447189f6) (w 0x13844c444fb8236 0x3d360948d569e97 0x311409381211e79 0x30e60db8c389e7b)) (q (w 0x343e687863917b9 0x152a7a7c3ed0829 0x18e42974f518a36 0x3d4e32e85b50cf2) (w 0x2c1e32d8b070a5d 0x23727aac53b0b9d 0x28bc06388390b4e 0x203c063c65b107a)))) (q (q (q (w 0xdb41b7873491bb 0x14bc31c867c9eaf 0x148c4ca4f598cba 0x1b3457749958a36) (w 0x34ce3668d3295df 0xaec36687db141d 0x17dc2f24f5b9082 0x37021adc90706b6)) (q (w 0xaa44834f5d8926 0x283c0d582a995be 0x3d6e7ad880e95bf 0x32ea4f7c47913dd) (w 0xb640674cbb8caa 0x37de3348df69ebf 0xffa7b0c5df0ded 0x137a7b1cb151a22))) (q (q (w 0x1b5a7b2c1290cda 0x20ca7b3c06d00d6 0x3dae41a8f698016 0x28627b6c07f101d) (w 0x64a7b7c8370a0e 0x3cf25fac3ab17ea 0x2d2c137866903c6 0x184441a84e71d5e)) (q (w 0xe9c04388430a46 0xa9c5fa8377070a 0xae441b866f0fb6 0x1e6c0ce882d0a92) (w 0x3dbc0cb87bb0336 0x11c422585190a02 0x203c41b85070902 0x2d2c5ab880e854f)))))) (q (q (q (q (q (w 0x13c69443a79d5e 0x13e26288e3005a 0x203c46b8ea51501 0x125475783fb0366) (w 0x20d4336811d09be 0x1f6c1d38843155a 0x168c23885070902 0x93a1d3c44b106e)) (q (w 0x392407380cf05b2 0x235e3ed83dd0fce 0x235c0768a0d1e1d 0x2940538091101e) (w 0x1a1424a8b4b1eda 0x14040c8818f0522 0x2ab441a811708e2 0x20dc2838481034e))) (q (q (w 0x112c28c843109fa 0xcfc78740a7854e 0x235c35180ed0106 0xc2c18280f70c56) (w 0x203c30c81f3040a 0x339c5ed806306c2 0x2d2c7b6860b0366 0x141c33284951d5e)) (q (w 0xe9c415850108e2 0x10c427f84fd054e 0x29c421844b0a32 0x25dc03189f8854f) (w 0xa9c7578b4b074f 0x146421880a71086 0x2ab442140a78896 0x182e3d7882c854f)))) (q (q (q (w 0x30ba30cc6cb19cd 0xf1c519880f0b5e 0x279c2088f3d0baa 0x1eec30586191086) (w 0x351426a83e3022e 0x10d2305c6690fb6 0x2940ba80e701da 0x45c26f818f07f6)) (q (w 0x19a43ed8991067e 0x182c27381b30a02 0x20dc41984ff09fa 0x12042838471014e) (w 0x146421884950cde 0x392465847af8896 0xf1c1e78a3317ee 0xf8c1fd80a50822))) (q (q (w 0x107414a818f049e 0x1f6c08b890b1aa6 0x3db428086690af2 0x13f430584e70366) (w 0x141c05388371066 0x10c424a866f0902 0x13fc3d788430be6 0x13fe238844b0a32)) (q (w 0x3daa305c1171a89 0x63a27fc0a709fe 0x1ebe0a180610122 0x5d47ab80d116fd) (w 0x279c041833f04ba 0x210c41584351322 0x3d9407b8121024e 0x139c3d784d7162a))))) (q (q (q (q (w 0x370428084fd1066 0x66c0ce879b0922 0x11c43ed883d025a 0x153c0cb866f0896) (w 0x10d6283848109fe 0x235e06883c90971 0x14944838f0f0e62 0x6444218291014a)) (q (w 0x1ebc3828295127e 0x20f441781a1022e 0x13fc23885070fb6 0x1eec7b680a1032e) (w 0x20cc1cb850109d2 0xafc22584911b82 0x5d446b8942941b 0x149419685eb1bb2))) (q (q (w 0x210c1ca89230d0a 0xa5414880a506c2 0x1ebc49f81911eca 0x20cc4168baf022e) (w 0x13a428084fd141a 0x20f441784911b82 0x65c2a4844b08e2 0x120427f883b0a9e)) (q (w 0x29621a87bb0a0e 0x1254148c4310a31 0x3482052c44b014a 0x29441b443587ce) (w 0x12561b48f56814b 0x29605380a51ed5 0x344458a84af0285 0x210432d883708e2)))) (q (q (q (w 0xa7440740a7814a 0x343c41e883b0b4e 0x29c41a80a51082 0x16ec33b40a79066) (w 0x20e227fc65b0caa 0x29442084ff014e 0x138446e8834814f 0x292227fc0a51082)) (q (w 0x13fc3dd87af833a 0x20dc24080a71066 0x29e0528f5b105a 0x6742408a491065) (w 0x2947ad882d106e 0x197c270860a89ff 0x182c55688348c17 0x29c42184ff0f76))) (q (q (w 0x20dc23885070902 0x112c28c80a51082 0x120436382a6814f 0x29442088370a0e) (w 0x346442140a7814e 0x13fe2258290854f 0x235e0ce860b0f75 0x37047ad882d1ede)) (q (w 0x20dc053883509fe 0x112c23880a51082 0x29e5db8c72814b 0x11c629985391b81) (w 0x137a27fc1210fcd 0x3702187c651061e 0xb545f148dd812e 0xaac15b824f070e))))))) (q (q (q (q (q (q (w 0x29c2155c66d0fb6 0x16bc6fb4a0d8792 0x17be2f786b294e3 0x120c35784650821) (w 0x1cc76746af8a4a 0x106402483f2955b 0x6a41934b158822 0x2dfe2418548864f)) (q (w 0x201c48d4bf58a4a 0x23844c883230d3e 0x1ec5c348078d0a 0x1f6c483886c970f) (w 0x127424d843490db 0x326c25a84b90b12 0x3444ad8eaf0a22 0x10c41e81b5029a))) (q (q (w 0x20ec02f81f300ee 0x17e41b8f5b0416 0x1f6c43682a1141d 0x2647258ad4886b) (w 0xa8442386970702 0x6d400787db0482 0x1f6c483816e908f 0x7741bb416f908e)) (q (w 0x5bc1d48229108f 0x1f6c21a805f00ee 0x2bc44ad869682df 0x154c15d8229039a) (w 0x1dc757816f1072 0x20ec7ad81b500be 0x17e03b805f0c0e 0x5be06d89ad0965)))) (q (q (q (w 0x17c7ad866f09cd 0x1894365860080bf 0xe145c043a98c3e 0x66c3cd853b024e) (w 0x347c5f24435832e 0x203c02f83850cca 0x2fd469084b280bf 0x241c046817f0a0e)) (q (w 0xe041bb897316ea 0x20ac0d5819506c2 0x125c4bc883301ea 0x344426c8dc10ca2) (w 0x4b40218017107a 0x1f6c6ed805f1086 0x135c02e83f7001e 0x17e60782b280bb))) (q (q (w 0x34221fbc3fb19dd 0x6744034601833a 0xb5c091831a8c0f 0xafc058486d8cda) (w 0x26cc3cd41b98372 0x26ce3fe882a92f3 0x187a1fbc12707ed 0x49c27f4b818b7a)) (q (w 0x5ae0b58b6889ff 0x3b92403c92b100d 0x248c183830b0592 0x201e403851f1afe) (w 0x152a5f2c4cf0d61 0x27bc1ff46078c0e 0x2ccc1be89550412 0x23de0cd88f692ab))))) (q (q (q (q (w 0x37c24f7c0910159 0x1f746bc4b3384aa 0xaf40d48b868fbb 0xe422983dc97ef) (w 0x30be06c8d5e88a7 0xa1a22ec45d1221 0x2702143c32d04c2 0x77c10485b90062)) (q (w 0x364013893c8063 0xccc18f49119546 0x16dc10488f30b36 0x15e43524aa38cd6) (w 0x31ce03f8ede8d4b 0x19441f18ea717c5 0x32c609484d909ae 0x132c262862d1b41))) (q (q (w 0xc4c149831e898b 0xbd2677c66b041a 0x2c72688c2cf065a 0x19640628d110192) (w 0x257c0608b1c818b 0x3143298331066e 0x196416785570cd6 0x9ac5d182f88183)) (q (w 0x83412781e70ade 0x7432c82cf0aae 0xb3c6ac40c58182 0xbe2062c66b018a) (w 0x19640f3856f04d6 0x93c08f8cee8193 0x7406080c50192 0x2c5a060c2cf0aae)))) (q (q (q (w 0x31632c81e91746 0x155c335820f0679 0x2a043b8420d859e 0x155c06280c1041a) (w 0x196464a40c1859e 0x19ac1fd889e818b 0x7141238d16841b 0x19642ab80c10026)) (q (w 0x46458840c18b5e 0xcc60958b10841f 0xcf640d800b1031 0x20cc420800b1069) (w 0x11a427589a48ca7 0xe7435986b104ee 0x1a144db84471726 0x258244fc3491322))) (q (q (w 0x11044a14b1185aa 0xe941cf86a704ea 0x1d6a58ecbab175e 0x814529475b8646) (w 0x2e8c4ed8ce50b32 0x16dc2ab865903c2 0x191c3488dba9727 0x32560898eee8d23)) (q (w 0x310e3ff8c431619 0x33be2d585a91a35 0x1372621c6a91885 0x1062688c1c31aa2) (w 0x12742888f67091e 0x1d8c7148cc70972 0x1d7c3c28d1107da 0x31b43aa84250e62)))))) (q (q (q (q (q (w 0xf3c3fa8c930aa6 0x1d7e28887f6891f 0x361c3fb4d178972 0x1f6c32c82f9067e) (w 0x72468b80d101ba 0x310c24787fb038a 0x1aa43f4880319de 0x196440b82f89a2f)) (q (w 0x34406e84b10fb6 0xf1c0e581c50392 0x1f6c2ea8e62902f 0x72c0e28a591422) (w 0x1fec1e388170ebe 0x200c6778c43091e 0x1fbc68b86a90fd2 0x33e20e5c2ef0fc6))) (q (q (w 0x378c2a5854d0a16 0xc1c4928308891f 0x2bd424e8cc68ebf 0x1b438587110da2) (w 0x5bc25c47e980d6 0x1fee25487e682df 0x200e7168b891281 0x1b744f383cd1609)) (q (w 0x17ac56887251676 0xe7412b86a0879b 0x15fc18248178696 0xf3425f82c91732) (w 0x23845b98b7d0a4e 0x9341f48cd10b8e 0x236c24f83cc8aff 0x15fc1b686ad1cea)))) (q (q (q (w 0x33442e383e9049a 0x279c2208cd2879b 0xa0448d457f9676 0x64a46dc8e10d5b) (w 0x197c7a3492582c2 0x2c1608e8d049283 0x182a59dc6c71a1d 0xb640b5460b8a66)) (q (w 0xb6608e894c82d7 0x3a724a6c5af1661 0x19b45f14b318caa 0x2f8e2e08c729733) (w 0x27f2621c5ab18a9 0x14f423e49fd8cce 0x31563348f3c88fb 0x39b23adc5c50eb5))) (q (q (w 0x114447c4c738b8e 0x23e61f28f0688a3 0x922125c3cf0495 0x34c16342498482) (w 0x2ea61b38ba8858f 0x315a4ebc51b13ad 0x19ac78f4c579a06 0x33e65ca8f3299a7)) (q (w 0x3cea2e1ccd10b85 0x2e5458e4d058b4a 0x7743048e48963b 0x17246f488548c13) (w 0x175469d4d0f8b96 0xf1c2588ea10736 0xdd47564d178692 0x17147884d1b85aa))))) (q (q (q (q (w 0x166414282109a53 0x3a8c48d42858c3e 0x30564b58c149aa3 0x72e1c281cb12d5) (w 0x217c2c68639044d 0xd41194d598cd6 0x18ca6bcc3dd1abf 0x2932461c8c3142a)) (q (w 0x155c32c8aa503c2 0x109429385ee942b 0x18141194a4d8f16 0x28545c9856f006a) (w 0x155c32c8aa503c2 0x234e4698a4c8c0b 0xd340c1825b1375 0x2e4e36689ea949b))) (q (q (w 0x13ac3514da18b82 0x3f43b14ddb8d0e 0x3d9c6f4c13d0276 0x37de2928c1f084a) (w 0x1ac370876316b9 0x11623b1cde900da 0x159a5aec08d0bc6 0x48c78a456784a6)) (q (w 0x363a716c66d002e 0x46c3e04d8f825a 0xc8c1834e4b8222 0xfe44a64325864a) (w 0x19742ab8b310036 0x78472c828487f3 0x32742ab866903d2 0xa1632c85af0dee)))) (q (q (q (w 0x246a216c4630859 0x93a230c46108be 0x253632782d51ace 0x2cc613c82810b15) (w 0xf6620b83d90829 0x14d472cc1a71625 0x26b47b38f4e9cc7 0x126c24e8c6d0eaa)) (q (w 0x39d608b81549cdb 0xb2405c832916e9 0x1d4c38586db0da2 0xe645e1802b04b6) (w 0x160c19a40b98aa6 0x8e41b18df08653 0x1b345e64239847a 0x2f361048cd2847b))) (q (q (w 0xaec365838516a1 0x37c66388efc96a3 0x164274ec087049d 0x17cc583459186fa) (w 0x14d435f4b078d8e 0x391c2594ea38d1e 0x1b340594e478932 0x3a9609684e48167)) (q (w 0x2f02025c0450095 0x65c1d24bc18d96 0x32560d68c949d4f 0x3482616c6371859) (w 0x12e425a849b093a 0x261616789849d9f 0x200a27cc49b09f1 0x1a14491834314a2))))))))) (q (q (q (q (q (q (q (q (w 0x18044b8825506d2 0x16945e14601833a 0x143428a875c9007 0x35fc37d8d888ebb) (w 0x18c424d849d084a 0x3b7e0e188389787 0x173a46dc52311b5 0x1e2a772c6650fb6)) (q (w 0x16a47b44885910a 0x3d9c5f584169ddf 0x17c43c287870e62 0x2fae28888328be3) (w 0xc1a53cc5d714f1 0xadc7744a999532 0x3bf657a87249dd3 0x1362783c9570d3d))) (q (q (w 0x14cc46b4f1189fe 0x12345fb879a91af 0x20cc288854f0902 0x19bc7ad882d11ae) (w 0x14447a84bf7906e 0x197c27f88331a8a 0x19bc7ad882d11ae 0x1eea46bcbf7106e)) (q (w 0x136c2a5819d022e 0xffc33e863b132a 0x19bc7ad882d084e 0x20cc41b85c10a22) (w 0x23946fb4bf78cbe 0x27dc4b9813701aa 0x3dc08b87bb033a 0x20bc41e863b1a06)))) (q (q (q (w 0xda441985110cbe 0x19bc7ad882d106e 0x235c5fb8dc10cfa 0x2fde32f85c1001e) (w 0xfd42fa8c7d1329 0x27124cac65f106e 0x31f641b8511092e 0x136408b87630f75)) (q (w 0x109432f883918fa 0x32b263ec82f107a 0x10ec63e85df07b6 0x146c2928995002a) (w 0x170446b89730a96 0x20dc1b488330a22 0x2fdc3378f5b105a 0x1eec08b873e91af))) (q (q (w 0x20b441b88d7033a 0x313a46bc66f1eb6 0x17e430d49958c76 0xffc0a18655084e) (w 0x197c4ca84d5189e 0x170459d86c7001e 0x186e46b88430a76 0x31fa46bcbeb106d)) (q (w 0x18f431d8f4d0252 0x3c2e0865f0cfa 0x245230dc61b1056 0x197c78849158cbe) (w 0x265648a863b0c36 0x67c3dd8e010f35 0x134c2a58197033a 0x235c3378f5b105a))))) (q (q (q (q (w 0x26564ca851b106e 0x18ec4ca84ff09b5 0x186e32f861b122a 0x203a148c4270521) (w 0xa9c41544278c36 0x20b432a8e07189e 0x20d441b866f1eb6 0x20ca153c5c1084e)) (q (w 0x109c41a883717e6 0xa9e40782a71072 0x4543f58251146d 0x20ac1f2888107d2) (w 0x1a142918b9114fe 0x20dc3378f5b105a 0xa9c27088351066 0x203c36380c687cb))) (q (q (w 0x20d441983e51086 0x1baa063c2a709c2 0x26ac69543e5975a 0x210c68c882b101e) (w 0x20dc3ed883517ba 0x109e3378f5b105a 0x21b41588e1b0fcd 0x1f6c09482091b06)) (q (w 0x1d8c212461b8b6a 0x3d6c4d9882c9103 0x203a48ac6850cde 0x179c48a820d0c36) (w 0x210c41b85b50a5e 0x210a213cbdd084e 0x20dc50086c71d82 0x186e40788350b6a)))) (q (q (q (w 0x210c2578eb1160d 0x20d430d882b1a32 0x3d6c41688370f76 0x20da30dc5b50cde) (w 0x19bc7ad882d13ee 0x1d8c415499591ae 0x20b441b819d105e 0x3d924d9c66f1eb6)) (q (w 0x10944d9812918d2 0x146c292851f11ca 0x674417883d132a 0x19bc7ad882d106e) (w 0x210c419864d0c9e 0x109c31c861b0382 0x1b82213c0c70f76 0x1ac7a7461b98b6))) (q (q (w 0x304c3ca883d02de 0x3d6c416819d0b4e 0x20cc51988370cde 0x20e406387bb11ae) (w 0xa9a4cac4271076 0x35e2153c0c71af6 0x77472482b108a2 0x16fc0948dad1b06)) (q (w 0x232c4728ad09367 0xd2c48a836912e6 0x210c4d9882b1322 0x1eec0ce882f0fb6) (w 0x3d6c4168837018e 0x2654213883b0cde 0xa9c41a883311ae 0x11242158dc0818f)))))) (q (q (q (q (q (w 0x187431285f9014a 0x359c72482b10c9a 0x14ec6708b3d0bc2 0x20d432a86c70fb6) (w 0x31c4ca85bf054e 0x177454840c7901e 0x20d2153c783084a 0x197c41588431a32)) (q (w 0x20b406386610cb6 0x31e41b866f1eb6 0x1a8a213cf1b0305 0x1d6e34289e70eb6) (w 0x2aba48acec31085 0x245441b4995810e 0x120451d8564922b 0x4a461482b11bc2))) (q (q (w 0x8242cc85510fb6 0x21045a583e30cd6 0x16dc4b38a33018e 0x37f22b2c8330ab2) (w 0x386c3f3812b07f6 0x16dc10482bb10da 0x193427384da9367 0x210462183e30b3a)) (q (w 0x3a4a51bc833018e 0x18b43588cc715ea 0x28cc3a94a3b8c4e 0x1ac3f48a3b1696) (w 0x30a41288a3700da 0x15642b285e70252 0x19ac417883d0fb6 0x16dc1048833025a)))) (q (q (q (w 0x31c42089b3105a 0x26ce31e894c8acb 0x179c49183611732 0x20e42ab8dfb0ede) (w 0x1f6c10485b70aca 0x210c48a88350cd6 0x2b9c5724565901e 0x16dc6fc49158a46)) (q (w 0xc541b086b10bce 0x1a1448a8835023a 0x203c10485650f76 0x244c2b2c8371086) (w 0x18fc4164a378412 0x16dc1154a3b855a 0x1ec3dd879b1476 0x28dc07b820900fa))) (q (q (w 0x2abe5a685649477 0x2abc02a8a3b1c75 0x15471d4a3b946e 0x28dc51d81db169a) (w 0xccc3624a3b8aca 0xb541278a8d0bfe 0x25ac756864b0c9e 0x159433587db1476)) (q (w 0x1d4a2b2ca370412 0x331c03687e90c5a 0x159440747e9827a 0x28de229826e8acb) (w 0x25e251dc4830a99 0x308a4bcc197035a 0x17e41ff8f650ca2 0x19247b24a8d8a76))))) (q (q (q (q (w 0x2a3423e83ff0d8a 0x6544e4879b0122 0x19b408a851112f2 0x1594421853b0722) (w 0x1b3c65b4979906e 0x20e45198f2b0822 0x1822519c0c70d52 0x28cc2de8e4908a2)) (q (w 0x1f6c1c38ba5169e 0x1aa44bf83e31076 0x25fe2b281151b5a 0x18f40f9894d1dbd) (w 0xf8c4bf83191b1a 0x159441d88410fb6 0x36b406386530cda 0x1cfc5a4494d822a))) (q (q (w 0x1f6c4a68f650952 0x203c0638653022a 0x31c3298979072e 0x25360768e4c8e7f) (w 0x159415e8cc50555 0x62c03f8ed08557 0x2ab415580ad0162 0x1e6c24980891892)) (q (w 0x11c441b81a7144a 0x1594329873f0a36 0x21047578115018e 0x279a155c565018e) (w 0x19c44728bab17f2 0x1a140ce851116f6 0x21042b28eae88e3 0x18f42b6473f818e)))) (q (q (q (w 0x16f47248e7710fa 0x3414166863292f3 0x20ec17e882f0aa6 0xb3606388410aca) (w 0xb3441c8979101d 0x2a445bc85d5078e 0x36c06a86870936 0x117c5d78f390676)) (q (w 0x2a0c3d7851111ca 0x20bc41e87db033a 0x210400582ab0f76 0x194c42183910252) (w 0xb3641b80c70e7e 0x2e02343c66d1aa9 0x19c43ee49798bc2 0x1a14238879517a6))) (q (q (w 0xd8473e819d16f6 0x20dc39f882f107a 0xaac3dd85651076 0x340c4a842cd859a) (w 0x1594273868709b6 0x1cfc32981290cda 0xaae16682ab018e 0x162a166cb1d0a9d)) (q (w 0x2cc41d1827304ee 0xaae155883288e3 0x144c2a484410d3d 0xaac0d5882c8883) (w 0x20ec777883489b7 0x387c273458b8aca 0x255410946879eca 0xc5458f84df00b6))))))) (q (q (q (q (q (q (w 0xdf40ca866d1c3e 0x1741d9473f8252 0x65439f87bb09ce 0x19b41be8565018e) (w 0x17609482ab105a 0x1e6c15f8c070755 0x14ec2a48843091a 0x20b41be805d0a36)) (q (w 0x21042c584db0556 0x17641b8beb018e 0xaae5fc8bc31389 0x20bc3aa82b3100d) (w 0x181c28f805d1056 0x20bc5fc892d107a 0x20f430385250a3e 0x2dc21d9c8330a22))) (q (q (w 0x111431884b9092a 0x20ac41e88e51ae6 0x974342851100ba 0x15966e1899689b7) (w 0x1d6a2c5c3670db5 0x20ac288836906de 0x1e54568460780ba 0x16dc2de883b1072)) (q (w 0x1b3c3cd82bd0c3a 0x20bc1cb8baf1392 0x20cc41b86a9101e 0x179c06389e70baa) (w 0xaae1d982aa8e7f 0x20f42de88390f2a 0x20cc25d880f105e 0x1a8c4f3825d17ea)))) (q (q (q (w 0x17441588370d0a 0x20bc41e82aa8767 0x9745fa88330976 0x20ac34286a313ce) (w 0x182466742ab80ba 0x12e43dd80d10876 0x1e541e484db1072 0xecc30f80a50556)) (q (w 0x1f6c39f882d0576 0x175419f8833101e 0x1a1435189e704ba 0x25cc49185e7106e) (w 0x20cc41b8607106e 0xece2488f5c8557 0xaae41b8beb0555 0x20ca26dcca711d5))) (q (q (w 0x20ac15588351722 0x2602155c83700ba 0x22446e46078d96 0xaf403f80b1015e) (w 0x319a1d9c3b3034e 0x198c724853d1216 0xf1c1d385570be6 0x12cc2d18b4b1d5e)) (q (w 0x1f6c41986530932 0x12ec1558843101e 0x182646b80c71082 0x1f9a329ccf31059) (w 0x368c74e473f94e6 0x14442a484810162 0x14ec08b86890546 0x1fc15588430fb6))))) (q (q (q (q (w 0x28943cd81b3101e 0x20dc30488351066 0xaac421880f0ca6 0x2e1c27f873e8ca7) (w 0x12043cd83850572 0x15240cb819b086a 0x20cc2888a830a76 0xaac421880f106e)) (q (w 0x194c3dd8609106a 0x20b439d8832886b 0x20dc32987bb086a 0xa9c3178d04886b) (w 0x33e43938c750dae 0x35406d8bab175e 0x16a44e744ff9e72 0x20ec27f83670746))) (q (q (w 0xcec54885d5156a 0x23943d7848108be 0x20bc41e87db0a22 0x18241558843101e) (w 0x1eec0ce84350a36 0x20dc416882b1066 0x17602e80c71082 0x210c3048ee51069)) (q (w 0x31e21a851b0556 0x1fec26f405d80ba 0x210c33284790126 0x13ec21a851b0556) (w 0x24e02e8609106a 0x24c6e084e90675 0x2a745c380b10112 0x1e6c03f81b3057a)))) (q (q (q (w 0x153c240845f091a 0x20bc41e851111ca 0x10d4155880f106e 0x24e304805d1066) (w 0x10ac71180a51921 0xecc08b84a71cc6 0x67c3cd807f057a 0x24c0cb80c7105a)) (q (w 0x210c304883500ba 0x1f6c41b880f0556 0x24e64982a680bb 0x3b3c052c0fd1a45) (w 0xaae4d684b6818f 0x1721d9c4791461 0x110c52041bb8376 0x10d63f989068857))) (q (q (w 0x1baa221c4791a49 0x16bc06244fb9ac6 0xdb419544ff8aae 0xb2a304c68d0592) (w 0x2a7a329c63b0c86 0x1bb40718b7306ce 0xac0eb87110e1e 0x1cfe75f89328ddb)) (q (w 0x2384358846917f1 0x1e6e0ce813c8eb7 0x282a154c2a9141d 0x3743fc45838b06) (w 0x23842208d7e8f77 0xa0a3edc685149a 0x9ec2f581f7139e 0x2444159427b86de)))))) (q (q (q (q (q (w 0x1f761a28b9a8507 0xe823f3c497087d 0xb0c47e830904f2 0x19942988d4484f3) (w 0x10947158e2e8743 0x64423d818c8ff3 0x1fee06e8a1688f7 0x201e2ea83c71a75)) (q (w 0x15602b80550629 0xeaa407c42d18e5 0xdf408a87eb056a 0x59e16b81668fd7) (w 0x60c415c25b05d5 0x27b44c84183869a 0x2c44b482d91c2 0x185e2898616905f))) (q (q (w 0x361a419c2ed1089 0x78402e88358692 0x211437c856f078e 0x14bc32a86cd0c06) (w 0x32ec2d88557109e 0xbb43de48379096 0x20de41b88109073 0x18342b489b31799)) (q (w 0x155c2d88c0314c6 0x1741608d349077 0x32d241ec1cd0182 0xebc18c48418cba) (w 0x20f442083bf023e 0x180c37c856f007e 0x155c29786550cba 0x32ec060805d0b62)))) (q (q (q (w 0x30402e82ed0fde 0x20f613387c2807f 0x32ec3018ad30df1 0xd242ab85b10a5e) (w 0xfc41e80c100ba 0x364d5800c807f 0x1ee237cc5111d41 0xfc41b484185da)) (q (w 0x20ee41d8e06807f 0x16c42ab852f1026 0xfe41b8e03007e 0x321a421c5351625) (w 0xf6c00a48d789c2 0xfe01f881c91bb 0x20dc01f883b1bf5 0x217c268800c807f))) (q (q (w 0x197418b83150c9e 0x362dc8c870412 0x20de13082650455 0x186a07dc6c901f5) (w 0x109409b80d901a6 0xa74426461b91f2 0x20ee42a84e11096 0xbd2475c34b0e4d)) (q (w 0x1f1a4a8c0d114a6 0x36fc7a549559646 0x25561a4889712aa 0x18e4006830d19e9) (w 0x16d44aa8d2b1356 0x82401f88b30fee 0x2f32006c84f103a 0x2bbc186c6390c7a))))) (q (q (q (q (w 0x20740068865047a 0x383a006c84f0b6a 0x17440e803119ea 0x2252006c84f001a) (w 0x391c41d423d84be 0x1744a08a8b109a 0x97e42585111b92 0x1b3415d83511ea5)) (q (w 0x1a6412f884506a3 0x16d432e85790f7a 0xfc42887df001a 0x28a4425425f9022) (w 0x16d432e8b9300ba 0x3412f803f10a2 0xe7c1b588248fbf 0x3a4c735483b8692))) (q (q (w 0x20ec06c80d30dba 0x20ee390819d18b6 0xbd24aac2ed1095 0x1e34713864f13b2) (w 0x1a8c19f88df1296 0x1a144258511079e 0x1a644aa805d0cae 0x204412f87df108a)) (q (w 0x16d4006803f10a2 0x195c4c484e50af2 0x4b4408895500ba 0x1f7c422800d04be) (w 0x2804186868084bf 0x280a186c5b504be 0x288c41446998b6a 0x1a6413385911026)))) (q (q (q (w 0xc3412f8b4100ba 0x3431c8bdd0c7a 0x30e453645918b6a 0x2bcc0cb80dd027a) (w 0x1a663dc87bb067e 0x206434c88411025 0x1a042708cd3038e 0x97c5a0805d001a)) (q (w 0x18e431e830d0b6a 0x166a0e3cc990b22 0x321a186c5f507ea 0x34ac27289ab0c72) (w 0xf022c8c25f0b6a 0x217c106860d1c36 0x71c00685b50a5e 0x386a2fac25f10da))) (q (q (w 0x134454089670c1a 0x193c6438d570e9a 0x164443685f50c72 0x97c2da88131292) (w 0x4b40e386cd0fc6 0x47406582d88d33 0x2fcc43180cb91ae 0x219c34c87bf04ce)) (q (w 0x342da803f0cba 0xb660e386cd04be 0x342da865d0195 0x288c02e40cb84be) (w 0x3416c825f059e 0x32c4c6825e8d33 0x1a6412f865d06be 0x1fcc2c8881a8d33)))))))) (q (q (q (q (q (q (q (w 0xcfc65982f48b23 0x195c16783311322 0x1b3412f87b914b6 0x1f7e0068511038e) (w 0x321c19883c51799 0x16d432b82cf0062 0x210612f820910da 0x17d67a6864f0be9)) (q (w 0x210402e82ed05de 0x1b3412f800d0412 0x16443ef82d9038e 0x1a6640c85918d32) (w 0x1f7e12f803f0479 0x8243ef87ef0be9 0x164634c859104be 0x13de006825f09ee))) (q (q (w 0x1a14411883b103d 0xb6401f84f7102a 0x99a16cc00d0b22 0xfc40f87b917e6) (w 0x13dc2c8825f001a 0x195c54442d985b2 0xb2a27bc5b50cba 0x20f45f98115017a)) (q (w 0x164401f812d041e 0x195c12f82cf001a 0x13dc32e82d900ba 0x164425d82d900ba) (w 0x2f60798b64807f 0x20a2107c2ed1145 0x97c06581151a56 0x1b1c01f85b5161a)))) (q (q (q (w 0xfc45140cb838e 0x2f2a16cc1c70d8e 0xbb402e82cf0062 0x1f4c414820905b2) (w 0x1b1c01f88710196 0x3412f81c70d9a 0x181455b400d8cba 0x22c424c880d0a22)) (q (w 0x20fa018c8bd0b72 0x32ec55b403f81ba 0x32e45e85110932 0xd246c38d171115) (w 0x2b2428883491556 0xc402e88bd0196 0x2e4a018c5b91162 0x5d2065c65d0b6a))) (q (q (w 0xc441441c79e1a 0x138451387d28063 0x37fc5778511118e 0x1dba12fc0310cba) (w 0xbb443842d9840a 0x222c41a44f784be 0x13dc3e984e115da 0x22f4018825f10e2)) (q (w 0x13de32b898884bf 0x195c0188f4b1051 0x21c22c8c25f00ba 0x197412f805d1b42) (w 0x273411845f59052 0xbd430680d10d33 0x389c1fd864f0b36 0x237c4a5877d0416))))) (q (q (q (q (w 0xfec5b5877c8fbf 0xd544da858d076e 0x20343ef835d14a6 0x17d40ce86570062) (w 0x1744f585910fa6 0x20a42dc865d04be 0x1cc1e14031917a 0x3b1a12fc14f129a)) (q (w 0xa8411543c38a3a 0xc4451451d840a 0x1646301856e8063 0x232a2edc5db0d4d) (w 0x241c42b45f586c6 0xff42bc8ed70d92 0x164207dc0fb0c72 0xff62ab8cb903c2))) (q (q (w 0x31520ffc27303fd 0x35bc56545918a76 0x37ac7a586391c4e 0x1b262dc87c3112a) (w 0x343648d19112d 0x41401586dc8d93 0xb941738eab17a2 0x33444e883091ac6)) (q (w 0x70401847df8586 0x2ca364c6c9101b 0x1b2443087c30fde 0x1b265c880308167) (w 0x2cc00687c501f6 0x3ee2dc8ae906a2 0xaec6ff835b0769 0x2ba432e8d8f0d9a)))) (q (q (q (w 0x3ee07d87c70b72 0x26ea1a8c6851ae1 0xd461a483510ab6 0x16b43bc81bf19b9) (w 0x15e4337829d06a2 0x1a1424c800d116e 0x10ba0dfc1c10062 0x16341db8475191a)) (q (w 0x3ad434b82050492 0x16e428381a701de 0x3ad2124c65d0cae 0xbfc3518f3104e2) (w 0x18144598a790492 0x1a140df805d0cae 0x229443281c10062 0x3466888b70f8e))) (q (q (w 0x3ec17780b30b72 0xd244c8880c837f 0xa760e086c88493 0x92605985110491) (w 0x6fc059829d0019 0x2f8c5638030853b 0x27243d3800d0382 0xbfe431851100ba)) (q (w 0x33f40ef89091a0d 0x2f8c15e820b0466 0x1e9a1a8c5b900fe 0x218c17f83511392) (w 0x3ec0598511053a 0x1342e1429d837e 0xa7427284f685ff 0xd44124805c86a3)))))) (q (q (q (q (q (w 0x6fc14e80fb0f7e 0x1e4c5e48c3081f7 0xfec3ab81270416 0xcfc5b588df0f22) (w 0x1f1c288880d1322 0x2cc07d85b91282 0xda478984d4837f 0xa7628880b28493)) (q (w 0x1f1a1a8c5e70ff9 0xbfc182429d853a 0x2aac17fc2c3060e 0x6fc02e829d0692) (w 0x3405980fb0976 0xd6c1b08b0686b7 0x16e43e3899b0062 0xa760df805d053a))) (q (q (w 0x26d412782890b31 0x18e45ee80308513 0x2b1c2cc435b9e96 0x16640f98992885f) (w 0x3d2c31c82c30cba 0x13de006835b0b72 0xf040888f131889 0x183412485951c36)) (q (w 0xd6c1b484f70bce 0x1a0431c863b1c4e 0x17414e84e11e96 0x16e4006865d037e) (w 0x6fe1cb82ef01f6 0x6c43c9848d1491 0xcfc6c341b1832e 0xf3c0d883b50493)))) (q (q (q (w 0x1b3415d8dff0f92 0x2cc32e87bf0f8e 0x1b0c0c641b1837e 0x54403f87770186) (w 0x179c51a815515d6 0x146c5418197022e 0xc4342811709b2 0x2cc32e8aef0382)) (q (w 0x3d2c31c8e270c76 0x3ec0d884e11eb2 0x2192059c1bf0b72 0x542061c0b3037e) (w 0x6d44a98cd51c96 0x18e471380b30186 0x3ec0d884e11e96 0x30e40e80b38b72))) (q (q (w 0x2bba07dc0b31025 0x2d7c02e41b189c2 0xa76059881a837f 0x2e4440c41b18362) (w 0x2cc00681c10062 0x3ec0d880c306b7 0x2ab207dc0b30f72 0x2c1c01841b1835a)) (q (w 0x341b08369076b 0x16d407d80c309ef 0x165662c89908ab7 0xa722d6c2730739) (w 0x2d7a14ec0c306b6 0x1ee21adc5110492 0x16d414e80b31282 0x39c6dc81768b87))))) (q (q (q (q (w 0x6c40568429030e 0x25342498089188a 0x138430581171caa 0x7cc3dc8799061a) (w 0xa741cb82ef13d2 0xe7c0cf81970b6a 0xd24061839d0532 0x3ec2ad85c300ba)) (q (w 0x704018800d0166 0x30e1e788188167 0x3ee04a83930325 0x5de4488a53186d) (w 0x61e075815f01f6 0x1a3c0b1841d02ed 0x5d4043889082ef 0x5476c429d81f6))) (q (q (w 0x156e1fd859a861b 0x195c32e85b50cf9 0x7a446e8f408b87 0x170e2e1805c8d2f) (w 0x165c32689d30275 0xbd40688e288d93 0x389c4be864f0f52 0xcfc4a588df0f82)) (q (w 0xda41d1839f0532 0x1f040ef89ca8ef3 0x1ea45b582bd12fa 0x70401887790332) (w 0x2cc00685b5103a 0x706432805d0cae 0x7042e18ea50165 0x1de6529805c8383)))) (q (q (q (w 0x70602e80cb0381 0x3262065c0cb00b9 0xed2406c05d0cae 0x704059800d1cce) (w 0xed62e1880d0cea 0x35ea33ac19d1025 0x20362e180b3025a 0x65c06881a91da5)) (q (w 0x294c19c880b02fa 0x2684538801b07f2 0x13fc127865705a2 0x139465c85f700ba) (w 0x7042e180b3025a 0x29aa0bec5570cba 0xb44529817d0c92 0x17dc02e84ff049e))) (q (q (w 0x13ba0bec1c11972 0x133426883c10672 0x268434b817d051e 0xbf432e824f05a2) (w 0x155c2da8657001a 0x1394538805d09fe 0x17dc2e180b3025a 0x3d020bec1c11972)) (q (w 0x4c0e2824707ba 0x16d402e865702fa 0x152c292888082fb 0x91e288879512e6) (w 0x208c40c819d06d2 0x33440be881f1026 0x3406580b30382 0xc42da8b0682fb))))))) (q (q (q (q (w 0xa5a0bec1c102fa 0x1d641db83fb0102 0x8142c682a50bee 0x27c428889d9044e) (w 0x4b4431821f10c2 0xed406586570166 0x7040be805d0cba 0x13945b583c48103)) (q (w 0xb643ac83b700b2 0x170c09682050b1a 0x16e4059805d0cba 0x82c2ad428f82fa) (w 0xce62dc852f078a 0x307a1dac20b0d31 0x2a0c09e80f91ece 0x2f43b68795026e))) (q (q (w 0xce430683b50ee6 0x34407980eb09ca 0x4b4668828f044e 0x19744f585c30cae) (w 0x204059819d00ba 0x16e45838031001a 0xff2040c1c102fa 0x1744f581c10cae)) (q (w 0x5f404085b90cba 0x3ac19c84e48103 0x174059812d01e6 0xce20bec1c10b86) (w 0x89c1028293076e 0x27c45b5851113b2 0x195c4318861043e 0x203404080cb0382)))) (q (q (w 0x2dac19c421f80ba 0x5f458581df09ca 0x170c059812d0a5e 0x5f602e85b90382) (w 0x3cc07583b503f1 0x15a4168833701a2 0x17dc3068f23044e 0x195c17e86c702fa)) (w 0x1744f580810196 0x67400685b90cba 0x5f605981c1043e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,32040223829836485148057604),(5,66527433515093),(6,16711999542),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,139654688727166),(27,1148518522240155671),(31,391859900382388246),(37,47832446869511),(39,232759024658543935502294384661),(42,104465886683271),(46,1474612),(47,982955826990459509779267264535),(49,140203236565127),(52,144294180267732053650733324577071138226180),(56,31435871731116694447521808),(64,136904701362228),(71,918837137985609860),(73,1010191111948780362260334264364),(78,9076838540038198648975),(82,30238247649287),(83,3837386691972967055367),(89,16711999512),(92,1182081070102621274382749162847808695665074182),(93,155037179535383),(94,99515802632276),(95,3763527634444456501268),(96,127008962437301),(97,11275116613),(98,1044961022799421613),(99,32039928803546088658378772),(100,70126147164347284642439316),(101,136904701386804),(102,262472306053458114634320543810),(114,218259904036963),(125,9408839372927153684625),(131,84122706968597),(132,10939588632),(161,126457864577158),(162,537323407446474332455985873033),(174,38387158331941710465277956),(179,8080619760821912895635),(180,9224371956933029675195),(181,118210050556051),(183,262471096758649569837196713990),(187,5172586444332789281550360187666577),(189,571992890495377456),(190,136904701190196),(193,69822545502228),(195,77077212170041940662968465),(216,936832844864520327),(220,7674714813513627435144),(221,1148524018724503604),(222,224307217989731),(223,56823350899569048402034740),(224,136904700592180),(225,544992186539229222),(227,8154379718268437037196),(229,1148522920622260345),(231,684616968724733976),(234,1315079681447600132),(235,1315106069726666756),(245,54407860731848989053452420),(246,391859901523484697),(247,1026918033095172228),(248,1026919682631049348),(254,32038895686787773938122796),(255,144296673280162957671179105701973771821095),(262,8560329705974398378119),(263,9371513496328177360921),(264,609138438975003871658447847592),(265,1035923583082487942),(266,1035927981531652230),(268,1148554810620567745),(269,1012666085185398941849200246788),(270,454910297111961625),(282,74356059200793093166407842),(283,544996034964398118),(284,19949674366113580356673558),(286,1121521665903616084),(287,1769972931565568044),(290,35737819324436),(291,21103644618596734082429109972278444057),(292,103910359081028),(293,468429892758446116),(294,468430991934283783),(295,102266259734690),(303,4381522934052738583677898633396369),(305,9445800424966601416864),(307,136901479833684),(308,67103500285672163697148052),(310,1067474069577007252),(316,17614360195764928077464281604348329988),(317,4685941425712012869679),(319,544992186538844167),(321,119988322814696793961603095),(322,71939794170730649237242037),(323,105016045478050),(324,40878466961410819600947843893285896328),(328,1810639),(330,1148538315932745878),(334,5172564151134810639861969258184849),(337,837766848812695697),(339,1010191112280821755587106193452),(340,140750441693344),(341,262468980880201815603684622340),(345,14647012062339038109700),(355,29139474259987),(357,9076897063191639670932),(358,240188176235980160128348815392),(364,9076843046387410395305),(365,837769598330101906),(367,1315106070867517444),(374,436895897461628953),(375,12886237208),(376,103366241058964),(381,12148121733),(383,25995041347460474903658517),(384,441403896880578610),(390,8043730788922128744582),(391,74357129229051205103542439),(392,58829375463477),(393,8781695141208258961583),(394,104465886920854),(398,1107989974220185750),(402,33539064520726),(403,8191322743263783567505),(404,38387195225429858958237718),(407,7010614031154278482062),(408,1040449723704950919),(409,14966907031),(410,572017632124526614),(413,311992929939422362203222278210),(414,117659019452520),(424,1076430138117726263),(427,495453140528062471),(429,6678189784575951675460),(431,1107986125593821337),(441,490943490231140372),(442,869299743725289634),(443,106115691282594),(444,1148524020670759074),(445,572024227247915055),(449,9445881489758484709529),(455,6936754982421592703109),(460,468430992873914404),(461,50581561843748),(464,1148538315999994006),(467,1148544913942167758),(468,584377824726676274136057512110),(471,860240859504222233),(473,15436669071),(479,887298196832829572),(480,896305396087570564),(481,53332421566486),(482,124804368744580),(485,57181383442509),(486,38387490418379831751663660),(489,468429890140667909),(490,572010484829167648),(492,97926828761958441661038596),(494,13691822212),(495,1026940575633998021),(496,15302434948),(498,1764777630602932318444260060872708),(501,9445777926209985183919),(504,463922444504342535),(505,12027736550504854511622),(507,1040450275608510599),(511,126457663250566),(514,8412399899736201928725),(519,472924695621173257),(525,2028404388097684947838993942331398),(526,1148555359436914863),(527,463918595878346759),(528,95119098388615),(530,15053020595190753755202),(531,571992890830856224),(532,923326993851793540),(533,8187912261),(534,8523472967),(535,4990062092083231716595760881918005),(537,70126220951341721758015622),(538,963876435814367318),(539,869299194305052825),(540,1148536114761842854),(543,53332018872340),(544,67076719624269),(545,14362927247),(550,9003056068993060839629),(552,76775349870719781284741294),(553,1613965),(558,468430991934496847),(560,8523489359),(563,38387453479846891496267846),(565,869294245227544724),(566,10810269458237556883522),(568,3837386676580475330592),(569,1153061706366836926),(573,932349587209011350),(574,9408807865323961450646),(575,127008023109777),(583,262472608247911428357827690528),(586,38387305766268418042265644),(594,15052948535398095282194),(597,257522661627167861782427672585),(599,1148554809681100897),(606,4058752127208572772435),(609,4990047236500343779694526687797298),(610,88859885128365020432351286),(612,609138438975003871656366760018),(615,468430992672546863),(619,999917878962077846),(621,3837386689776091390007),(622,495453140528439366),(632,262472305979644112343537303579),(635,9187523510821009760319),(636,4685896383670841417754),(637,1764777629393600670467156101611524),(639,127008962420909),(641,76774685648313290471948430),(642,574473998380395573308752715798),(647,6714997684536758149145),(651,262472305979671137239970709570),(654,8560329687829772050596),(662,1837528578062385196),(671,628940642424331268322118254734),(682,1148544913740587177),(686,140750441750690),(688,3726688205987186515988),(690,215427259092164416837213396996),(691,3984965149814423953453),(693,4685909891720541642777),(696,1062977070777794724),(699,30225580658762184805892100),(703,69825968316486),(705,314470321470447071964445335577),(709,117571946960034927953240108),(711,131407277514886),(712,9408879927867479441540),(713,69825498619964),(714,92367500353596),(717,1071984270166769830),(719,17114800357),(720,69822218338743175975985174),(726,292768064666460199),(742,6107603004),(743,1148553159809441954),(744,9003051565391419875492),(745,3959857188),(749,50582702751789),(750,1639370194458083372),(754,9445804950009255690412),(758,74357498235990273802297510),(759,13503588686185123004494),(760,171520758116787438012234715197076230316050),(762,35738087776288),(768,38387305941928595390128153),(770,8560329707621384003746),(771,1148524020603625632),(772,571990141984759834),(773,136903896260761),(777,77682671420237203461447816),(778,125906363785389),(779,314470321470447075263718572076),(780,1148555359436914881),(781,17614238560737193540154000016945651734),(799,35735805804561),(809,950360138837049492),(824,572024229798355023),(825,486445941139456085),(826,864783493941698585),(829,1153058408234393753),(831,9371909829038640128025),(832,140754200363224),(835,74961592147875065801195703),(836,1148539963320828054),(840,77078282310919730769502370),(841,869299194305052817),(842,936832844864536709),(845,495453140528382039),(850,311992023466418580665611681858),(853,1116971880478351369),(854,69825297113135),(855,4686022491057880162372),(859,66498004439271410741969036),(864,1153061708313116862),(865,131401304367238),(868,40878588658345834075174910438184001544),(872,1751936540138848260),(873,1148518522441482390),(874,1769950938648330244),(875,1787965337157812228),(876,9076770979996205498463),(877,1751958533056086060),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,7748447747163028619411),(882,15089733919008555704326),(884,14905446628856040955950),(885,25389877416323669033009156),(886,17614299400537457159210365072445734933),(887,3350805),(888,3186967),(890,1107986125593895078),(891,1099008066954502340),(892,486442091774746677),(893,3350807),(894,3219739),(896,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,1148544911861424294),(910,3350823),(911,14646976032994075500562),(912,67076987822125),(913,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(916,3910970979345934680080),(919,14352044320389790793794),(920,14499618272979467206722),(921,14794766178158820032578),(922,32038895677780574549164076),(924,1116976830361829430),(925,436900846606229529),(926,3350847),(927,232759024621528839717696741380),(928,14315123807345938309124),(929,3252549),(930,3318085),(931,11990775497364351410180),(933,3252551),(934,968374537145360519),(935,3318087),(936,14942340130748496445506),(937,88255422209552704338296836),(938,14610298737421724516418),(939,1040449722765156487),(940,127005338443912),(941,21103969156960153774326526741991374892),(942,262472305979648617592566333456),(943,10847144912743133528070),(944,8560320682272401825812),(945,15089819494550314680345),(946,631416522281496055744790970503),(947,968361891083747464),(949,544994935452770340),(951,9076843046387410395302),(952,92368775725188),(953,1026900988382969956),(954,80273342496852),(955,864771401797632064),(956,103915527094324),(958,1143994578694602878),(964,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,684627416702812184),(970,6778691661),(971,1031427681043259561),(973,436884899660726280),(976,9408902454111483855017),(977,1121499673590669445),(982,9445602257236074447001),(983,436895898468360217),(986,9187514495383337353363),(989,436895897126084633),(992,80273342496864),(999,91813382119477),(1002,77379812613877415105822880),(1004,571993285661066193087746924678),(1005,2576128492272010163367046256451637),(1006,6174498869),(1007,262473816915472123455556984870),(1008,5172633490890096238072543470485671),(1010,136347495702621),(1011,116004986986516),(1012,2109620688359892092177103074828308),(1013,8523265060148270596249),(1014,62871226962398830050476096),(1016,1031423831812808851),(1018,57181383336013),(1020,67798659881706363680014104443079622673),(1021,414377898519330841),(1022,572024230267854903),(1024,5704917069),(1025,544994935452770372),(1026,14647097636781151133702),(1027,1044961014946766885),(1028,12148039704),(1031,38387490409355038364647468),(1035,67074571878445),(1042,2150185501824687082370019671310342),(1045,490925348289355796),(1046,7121235933955757949020),(1047,66527433588823),(1048,2150098844208105591415719610859524),(1049,58035154393240927386116121),(1051,1044939029009997990),(1052,55011733039559932614459445),(1057,1148538314254712982),(1059,8449478085501760348322),(1060,1117015317564457080),(1067,1153027620096778402),(1078,118209782268051),(1082,32989040254996),(1084,1031423831812767891),(1086,9408663734191759048854),(1087,7248289851),(1088,2150158272886700134584118386360345),(1090,13540410107939457957927),(1091,67405289149334536252956812),(1092,38387158331941711203450884),(1093,1144039658134085701),(1095,1116972980930379896),(1096,1148517422460141730),(1097,9002835366219214913669),(1103,4685932398172464201781),(1110,74356059173766546995822742),(1116,17614380552460606341468262458105921544),(1121,2474706541639984282934696663859250),(1125,35738289135648),(1129,1010197459362812227416389943362),(1133,69825498636335),(1134,1031444175261311109),(1135,103366241099909),(1136,8523595838),(1137,51682885672982),(1138,53332018831392),(1139,59379802611780),(1140,69825297276990),(1141,15089914069593136513070),(1142,382838957366747161),(1143,7305658333200229924999),(1144,113260906021007),(1145,1071984270166614182),(1146,391843406298685460),(1147,53327991848977),(1148,53332153065494),(1149,423386197889835033),(1150,34088551882774),(1151,9371810785588281720979),(1152,131406002446473),(1153,9408839395470833500310),(1154,1148554808607260825),(1155,106115557081250),(1156,84122774044758),(1157,1148553160883421371),(1158,51682885673030),(1159,55531511914556),(1160,247727118711201797),(1161,140200014823574),(1162,8523220012053610373207),(1163,140200014921878),(1164,574473093641755076055350427813),(1165,8523726942),(1166,123314344747336099095494722),(1167,13691822217),(1168,382843355748802585),(1169,8523726910),(1170,999903583431557262),(1171,58337681351875366213795860),(1172,572024229194113079),(1173,69825297129527),(1174,454914145603756037),(1175,968379483134885942),(1176,1035953266741813344),(1177,28412966872728175315566596),(1178,855768601864618126),(1179,454892702778163205),(1180,84122707067016),(1181,869296994543542434),(1182,30240126828564),(1183,999883789940473998),(1184,1121523864993964185),(1185,262470492037476332793191841836),(1186,1040437629077045414),(1187,9076622340864785694855),(1188,1040437078246555702),(1189,134153036538003),(1191,1148522370866495638),(1192,9002826357371028389909),(1193,84122639843424),(1195,262471398990104467996261335084),(1196,32989308690452),(1197,84122639433780),(1198,70126220757662197494333593),(1199,1098981675453816980),(1200,105015844151461),(1201,945853788350218387),(1202,945856537129287827),(1203,8781695141206178586793),(1204,855784546259771542),(1205,1148522920622260386),(1206,761192459464155232),(1207,1044941227764777096),(1208,571992890495336480),(1209,69825498669118),(1210,7969961814377993674887),(1211,140203236565190),(1212,8781681617761436278953),(1213,382843355748802580),(1216,1153027620230996128),(1217,4685909891719199383574),(1218,968374537346662550),(1219,118208439959606),(1221,1153052362061488304),(1223,9003056068993060806820),(1224,8523579452),(1225,571992890495352870),(1226,936843840987472014),(1227,47834460635158),(1228,1121531562515169449),(1229,69825162911797),(1230,972865490711019653),(1231,9408947481311798935702),(1233,414377898989232148),(1234,274854729019115366590001463342),(1235,14647106643980540108804),(1236,572008834085085222),(1238,32039670540121858879045636),(1239,144296838723723621971026709771024144056324),(1240,29319845718424221232062489),(1242,1040433780048076967),(1243,67077457584181),(1244,91812912316438),(1245,32989040255012),(1246,3984965149814021595204),(1247,55531511930965),(1248,1121496924677243028),(1249,70126220757660545743331415),(1250,55531511914578),(1251,2576168108166656024956687278940204),(1252,53332488495121),(1255,468430989786751023),(1256,34088551882790),(1258,628940642424331266672850813070),(1259,609131485068645592466734481503),(1260,81919790981188),(1261,1112516666678747300),(1262,15905800284),(1263,1144039658134380649),(1264,1026920778719633462),(1265,4058752127208035762198),(1266,1918569481602930360324),(1267,8523710556),(1268,571992890495377446),(1270,869291495843684413),(1271,7674638256168252833927),(1272,1026926273861558336),(1273,90713266470932),(1274,118207768879236),(1275,436900847075991577),(1276,117661570228358),(1277,936844940499099784),(1278,9408884439711967797410),(1279,391847256132993049),(1281,1153058409375514776),(1282,1148555905367113890),(1283,35737685065760),(1284,423386198426705945),(1285,4685909891719534927897),(1286,53332018872397),(1287,140750441808034),(1288,59379802611732),(1289,55531511914516),(1290,8560329707621384003716),(1291,414377898519330836),(1292,114905475416096),(1293,140754200477925),(1294,73753035317191151377662044),(1295,382841706145816601),(1296,423386199433338905),(1297,572010484694786101),(1300,454916894383054873),(1301,59380138156052),(1302,486442091774648345),(1303,1153058410315161769),(1307,8707750515283405938852),(1308,382836208453320729),(1309,53332622827552),(1310,1098981675453816996),(1311,1026920776303419446),(1313,144296838723706290810587421937615168020501),(1314,103366240944275),(1315,1098977826827509908),(1316,53332018855968),(1317,1144031964371361887),(1318,69822679785517),(1319,414377899526103065),(1320,572024229395554366),(1322,8412580039323250327572),(1323,59377990410260),(1324,414377899324776473),(1325,7084360464602545954841),(1326,71335183677927803335647252),(1327,382835108740366361),(1328,486445941139210300),(1330,6174695484),(1331,8117414164280642797713),(1332,50583239688252),(1335,69825297104947),(1336,127008962699471),(1338,869298094457880736),(1339,391858252256043033),(1341,815218059786330197),(1342,436896998315434009),(1343,572010484829167686),(1344,574474000446768720772995268740),(1345,53332622876704),(1346,463918596079673369),(1347,9408965512754617868478),(1349,1121531562716496053),(1351,436900845532217353),(1352,7248502869),(1353,30240126844950),(1354,17614096554156082120646062487361650708),(1355,391851654179504153),(1356,391851654649405462),(1357,74357719601440902302318798),(1360,2150098843603716468584700197396484),(1361,8781690633207967834281),(1362,1040457421158785193),(1363,77077581330139682321072300),(1364,7674638263316085088398),(1365,50581561843732),(1368,572010485164728352),(1369,9003042556540749717573),(1372,8412580035474758303764),(1373,720660062952030231),(1374,6752080354657738432599),(1375,4058752127208975163439),(1376,990912327162527892),(1377,98417364082708),(1378,7674638252319962136712),(1382,1107994922022486151),(1383,67076719550524),(1384,314470321470415540720478142508),(1386,7121289985950399873177),(1387,262471398731606831842753298436),(1388,73752444805181622010978437),(1389,29139205824517),(1390,140204444647593),(1391,17181450402),(1392,50583239565331),(1393,609136323133165828765366542398),(1394,69822476669742844266422359),(1396,127556302217379),(1400,468429893161099300),(1402,14942245541958624911366),(1403,56631157776406),(1404,1148524020133937318),(1405,103366240837765),(1406,990895284665188500),(1407,1121499673590669476),(1408,56630687973398),(1409,1148554806459515033),(1410,824242854582845526),(1412,124807187701924),(1413,124806717800596),(1414,127558852305022),(1415,1040457422433755271),(1416,860288146155643045),(1418,98531291680774055686422596),(1419,1031423832416747653),(1420,1108016912255041711),(1421,1107986125795221654),(1422,227808171048175156737998290976),(1424,9408663735841026490518),(1425,454910295635566617),(1426,468430992874070054),(1427,1148544911525945506),(1428,6494006103054195196039),(1429,88255274473445787856699396),(1430,1121500773102297223),(1431,9445881518900173586611),(1432,468430990793498671),(1433,17613609744134922034277388468646780950),(1434,604184865318429917036764512392),(1435,7248511027),(1436,140200014946457),(1439,1121500773102297238),(1441,1031430429688086681),(1442,56631627538470),(1443,125352446599252),(1447,102266461036706),(1448,9408879935012828684450),(1449,74961296743230619606220936),(1450,131407076188294),(1451,1148544913941913769),(1452,532369531816794499237045960839),(1453,67623992074276),(1454,990906280989720749),(1456,1108003718585311413),(1457,869298093987987519),(1459,815247201072857241),(1460,968371786755506323),(1461,14429888659),(1462,9150454357554480742416),(1463,25994340335139282386731012),(1464,2287643990609495269397),(1465,47832917008403),(1466,34088551653395),(1467,17614218290707897049534109230584750124),(1468,53332421550148),(1469,572010485097603104),(1470,463918594536169494),(1471,53332622934095),(1473,10805051408),(1474,8043699256024196309056),(1476,69822679752751),(1477,1148524020469465248),(1478,6494033124651959435400),(1479,436900847075991569),(1480,572010484829167671),(1481,1121531562716307637),(1482,876636),(1483,1002768005627685544232784904196),(1484,968378385771675814),(1486,9408965508355497582782),(1487,1117010915222388856),(1488,69827176046639),(1489,9003056068993060470933),(1490,105015642783906),(1491,135252682399907),(1492,292764215503224854),(1493,50581897322528),(1494,47833453633555),(1495,6174548027),(1496,53332622385169),(1497,1148539963723554978),(1498,1004420927289540672),(1499,468430992672219143),(1500,3837386693622905561120),(1501,56630687506451),(1502,468430992672809039),(1503,3837377684772437008389),(1504,9408884439712974512304),(1505,172881056411278590383521238513996748128280),(1506,9445881489759759950000),(1507,8523702366),(1511,572024229395554336),(1512,14905446628856175190060),(1513,69823350923296),(1514,4021845122763840700453),(1515,108312969494662),(1516,468427692124020744),(1517,140203236565158),(1518,140204444541154),(1519,14966317118),(1520,1098981675319574681),(1521,1121489227089125521),(1522,38387896273771601955930159),(1523,1044961020249284777),(1524,9408947493956987895931),(1526,1044928033289469991),(1527,69826370822199),(1528,932341890627543180),(1529,55531847475285),(1530,69825498677327),(1532,269902968788186869195566759980),(1533,269902968788186869195566759997),(1534,9445881518899099697314),(1535,50583374045252),(1536,571992890025566240),(1537,1044962122311065775),(1538,981902380337037398),(1539,12684615772),(1540,9408947493957323702462),(1541,6107603012),(1542,74961370777932934717407352),(1543,468429891281559557),(1544,999917878961684551),(1545,53332488609824),(1546,77078097640790622163222690),(1547,33539064520742),(1548,1153058409173917865),(1549,77380661402821425861402786),(1550,122408425186410819356295234),(1551,119688342092277903713206338),(1552,122609975935060),(1553,140202162446514),(1554,53331481591825),(1555,106115355779234),(1556,70126220757663846895992982),(1557,262472306053471625433672433730),(1558,138000857333908),(1559,14499438108649850052614),(1561,103910023536708),(1562,67102983767830900373586054),(1565,569519520206528565907847037062),(1566,92369245626500),(1567,986391683225780364),(1568,122602056712224),(1569,544991085953859592),(1571,140202162446517),(1572,936844940499099788),(1573,77380661420849020724936866),(1574,6493974569610130817159),(1575,1148554810553598168),(1576,53332153114692),(1577,1842000837849948164),(1578,8523395679932774629508),(1579,4990042280206309504203040901742740),(1580,11275083869),(1582,1324106122893926419),(1583,1044961021390258340),(1584,753731),(1585,468430992874135631),(1586,1148517422661386385),(1587,609136625549358421578226147490),(1589,3837386691975785865248),(1590,468430992672677956),(1591,495453140528414807),(1592,463906499438460975),(1593,4095636594410358423596),(1595,59380406648917),(1596,97926828761958442332684358),(1597,140204444549336),(1600,391843405828882440),(1601,6198795139783477764230),(1602,1819482839713095684),(1604,126455112474729),(1605,140200685994137),(1606,122060555886739),(1607,572004986733994039),(1608,7674638263316085088392),(1609,6778740821),(1610,84122572824711),(1611,720660063085305865),(1613,54432000286740),(1614,1099008066954502308),(1615,815218059786289237),(1616,69825901322327),(1617,9371702650813209567317),(1618,9187591030180804223061),(1620,56631157776469),(1621,720660063086321797),(1623,6457112614906776092808),(1624,4990022473165680848059291466006631),(1625,99517077823622),(1628,1121527164602982497),(1630,2150168177918503742550628370685956),(1631,2150158270771006118238528899162116),(1632,56631627522084),(1633,9371914347487110922366),(1636,125906229543045),(1637,53332421566496),(1638,52232909922324),(1640,67),(1643,6510256195),(1644,9002898420463094104198),(1645,436884899660742676),(1646,549493036112338997),(1647,67074706038837),(1649,1148555359436914878),(1650,1031427680908943508),(1651,1153061709118496990),(1652,8523538499),(1653,391851654649405465),(1654,468427692258238472),(1655,89618654371945),(1656,1153061705292783769),(1658,100615448461408),(1659,140754602811582),(1660,1783476034336047136),(1661,32947139744644019507281964),(1662,7896021699202881994838),(1663,17593863929873),(1664,292763115857379348),(1668,571992890830938144),(1669,35738289086496),(1670,9445804950007712161961),(1671,100067638599762),(1672,906210194384796718875747663942),(1673,8191327264457945718919),(1674,999917878962151559),(1675,70126146529278156947759125),(1676,572010484829003831),(1677,69822587368231033902538914),(1678,9224480056518695862323),(1679,1130525566757953671),(1680,32039855016569794759639046),(1683,968373436022988947),(1684,105565196861547),(1686,571992890495377430),(1687,4685864843627626668057),(1688,1035927981732978822),(1689,136903694753961),(1690,35737685082148),(1691,7674768869354546274440),(1692,923334691372802184),(1694,25994340362177373765050388),(1695,684599925623136277),(1696,83016819294246),(1697,1108005919353659542),(1698,9076798003793396162710),(1699,1107986124788383891),(1700,574474000741979680196495859848),(1701,1121523865933775031),(1702,97311141568544),(1703,7932955736241568268438),(1704,4685945929314257789010),(1705,1148555359906676919),(1708,70126220825223889627193492),(1709,7895967656007152246870),(1710,1031424932129833108),(1711,8560176556096189923461),(1712,3136216737647807332357),(1714,66527634972742),(1715,1099004218327802025),(1716,1031424932129874068),(1717,423386197419933718),(1718,7231862348606625349765),(1719,84122639843412),(1721,67075914219597),(1722,1040435979809603750),(1723,9408911461862038323398),(1726,1148545463832068262),(1727,2576128490155799620174094440783916),(1728,3136266277794537988117),(1730,15089819494550180372486),(1731,53332018757692),(1732,84023517582450822507331602),(1733,20272877106370138091793196425368715270),(1734,104465886920857),(1736,67076383744045),(1737,134702926627003),(1738,9002826357370961207429),(1739,9150548918851393994900),(1740,118478567708927282362368006),(1741,50581092057133),(1742,391858251249369095),(1743,2150170653798176453410861072367660),(1746,837764099563708551),(1747,1112516666678870180),(1748,6752197464742805143648),(1749,1148554810687914216),(1750,100617059377302),(1751,8560320682279045922876),(1752,53332153114644),(1753,69826371133527),(1754,9076667379610442653865),(1755,55531847458876),(1757,631419546256495266526410383522),(1758,84122774044768),(1761,26296571794562482562048004),(1762,70126183859670450447646854),(1763,6510190624),(1764,454916894383153205),(1765,631423777755100336306609701014),(1766,9261373532570816012438),(1767,436884902009765913),(1768,88255274563518880117104644),(1769,7969754636150751002757),(1770,6715299436706505596949),(1771,7248535643),(1772,67076383842349),(1773,6376087612),(1774,70126220505415531538866201),(1775,2576128491667288936085707345477676),(1776,544991085618315332),(1777,53332622811168),(1778,1315079681447600149),(1779,8560113505701406646407),(1780,123615801299356177861386248),(1781,1121515609998917656),(1782,1116976830227726456),(1783,30830043577577798159613956),(1784,144296839149656702550584573363150118862852),(1785,1747451633954234372),(1786,554003234286264358),(1788,8781695141205171814550),(1789,1071983720276615337),(1791,136905708314817),(1794,32038674285319895036256262),(1796,1035880696692514838),(1797,66527232188501),(1798,119860593524832),(1799,1040432131384615062),(1800,604171565363247490315808981016),(1801,15089828501747556081668),(1802,572013781216305199),(1803,999917878961954963),(1804,391858251249393671),(1806,1035933475532513344),(1808,69824827506767),(1809,140200551743650),(1810,67102135271651103980306574),(1811,8560329705974398263431),(1812,35735805788177),(1813,119687567288493311217205314),(1814,69521425950599287018021011),(1816,972878135564640392),(1817,391847256133115929),(1818,140202699489448),(1819,7248240693),(1820,69825498636350),(1822,1026926276277772352),(1823,9187302803108221173913),(1824,73753182900152593737392292),(1825,9076870068535266394247),(1826,69519950026403262925840521),(1828,125907236135081),(1830,65287897906426778783719557),(1831,6752314572629116993681),(1832,9076766458802244731033),(1833,125355600846953),(1834,119860593524904),(1835,972865490711109768),(1836,999919526551429270),(1837,2576168108166508387948204992708652),(1838,382835107062530056),(1839,14647012043646870560774),(1840,14905446626656480772140),(1841,1148538314254655638),(1842,107),(1843,70126220505421030774726681),(1844,423386197419933721),(1845,436884902144024601),(1846,144297005627753963531376739881365729910788),(1847,3210048751038498021398),(1848,14647106646730057334788),(1849,720660063086248069),(1850,972895727750684808),(1852,83020040822869),(1853,32040297805993102333558828),(1854,436884902143983641),(1855,391843405828792327),(1856,4685909891719199383577),(1857,32040297616812779986280454),(1858,140204444418217),(1859,57180980633668),(1860,1144014372185055295),(1861,815235105438089240),(1862,7121298993148848980060),(1863,135802303979684),(1864,1040435979809628329),(1865,14905541226988472623148),(1866,15089914069593136472110),(1867,100616455266367),(1868,67076048461901),(1869,126459139006569),(1871,126451958227040),(1872,59379802447925),(1873,1153061708849963198),(1875,88515048603696),(1876,30830043654138991824912388),(1881,1035927977974374454),(1882,1098977826559041689),(1883,8486529178192438960152),(1884,125352446599264),(1885,1026904286045216792),(1886,135252212474006),(1887,423386197420032007),(1890,91812912341014),(1892,69825095983126),(1893,3099161102320341663748),(1894,25389656068923175989297158),(1895,3911124121526621863942),(1898,1144040757646008425),(1901,391843406298685448),(1902,122601385541654),(1904,122106193731488467680346156),(1905,131398552559703),(1907,3837386693625053306912),(1908,102266460979345),(1909,123314344747336098625716290),(1910,106115154362521),(1912,17046528094),(1913,10847153946333620658230),(1914,1153027620231053345),(1915,1035911485299957784),(1916,2150187977402165231818591191613446),(1917,69518842983032871031676961),(1918,2150145887743171632728846970822662),(1919,38387232159450402956697625),(1920,70126220505415531740192793),(1921,752152820656300054),(1922,3099161103420054618116),(1923,2474721398733659951458205332521004),(1924,4685936918815998222391),(1925,69825297080375),(1927,56826007496458830945026184),(1931,21442624430087),(1932,32040223829836485148057621),(1933,59927746158624),(1934,1639370194458026028),(1936,59380540940373),(1938,74356280566225577106915463),(1939,79170474549257),(1940,648564527977406484),(1942,9408884439714182652111),(1943,17593863946245),(1946,70124966347539987987464325),(1947,604184865318429918686031954053),(1948,262471096758649569834780794900),(1951,963875881494577216),(1953,30238717452295),(1954,35737819324452),(1956,1044941227764793508),(1960,122602056810528),(1962,1148553159339679906),(1967,7748474768760792842387),(1968,1099005318041018564),(1969,631423777459952433327488295118),(1970,999917328870719671),(1971,1787965337627672585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715724 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8447d853b1035 0x34059817d0102 0x7e60e084af0a36 0x87e05986750381) (w 0x89e065817d1025 0x32147c01b0619 0xc4342822706a2 0x91c40c422783f2)) (q (w 0x89c65c881f1046 0x34059836119a2 0x32c040817d043e 0x2060e081f90062) (w 0xaa2065c5331c19 0x28720bec1ab0d9a 0x2f74018868513e6 0xb0c32a85570b62))) (q (q (w 0x2cc28880dd001a 0xacc47e40318102 0xc452a41c19afe 0x2cc06e851105da) (w 0x7e643080318102 0x87e0408e6b0165 0x206410f85b909ed 0x1472018c03103f2)) (q (w 0x90410282a11232 0x2ba4366855c83f3 0x1f5c0be421f8b72 0xc6018821f044f) (w 0x7e448386cd10ad 0xb7440e85b915d2 0x1b3451741f98102 0x30fa0fcc1f90cba)))) (q (q (q (w 0x7e440e421f8356 0x34476889683f3 0x20443283490166 0x2060f98d7c801b) (w 0x3601881f90019 0x674018c3491a11 0x7e639787408167 0x162a123c3c70ec1)) (q (w 0x454655429386c6 0x14cc0b4430d8352 0xd6402e4169894e 0x6dc15f8d36866f) (w 0xd64476805c857f 0x1b2c1544339867e 0xaa641481ab0fae 0xd4603680d90271))) (q (q (w 0x7ee0fb81fb1df9 0x158c39b87fb069d 0x9742158bf90e66 0x158452f434f949e) (w 0xd6606e862f0c5a 0x2aa405480590285 0x279a02cc3b3010e 0x14442bf8acf17f6)) (q (w 0xed6292851f0d0a 0x2c721dbc4271d25 0x2fc472a43f99bb6 0x296c48287b887fb) (w 0x1444113863b0cae 0x30c6c344279032 0x138433b85bb103e 0x204c17683490f72))))) (q (q (q (q (w 0x12be40c865f044e 0x324c496846d0ea5 0x30c2d385531826 0x344108823102a) (w 0x19ec3dc819d0a22 0x206421384af00ba 0x89c40986c70876 0x12be29d8bfc884f)) (q (w 0x109c266c59f103d 0x204c1a48594884f 0x13462138829044e 0x2064277c0c306b5) (w 0x16ec40f89410b46 0xd0c72d44f79282 0x144434289910696 0xd845b08e888a3b))) (q (q (w 0x14442a5851f0a3a 0x13dc3dc819d1032 0x109c41484d100ba 0x204c0068821102a) (w 0x109e32f843b044e 0x1332268c5211475 0xfa453f8829137e 0x109c40d800d1042)) (q (w 0x2012213c8190a22 0x2044266ce2b083e 0x208c40a81150a96 0x133454144f78932) (w 0x30ec48944cd8932 0x13dc40288110086 0xd2455581a7099a 0x344108823102a)))) (q (q (q (w 0x133628882271026 0x17227bcdb11035 0xd2455540ef81de 0x206428880ef0a5f) (w 0x156e06882271026 0x20622aecb3f00b9 0x137a2b0c0d109ee 0x2b3439d851b0fce)) (q (w 0xb3c4c28b1b0426 0x197c40980d1001a 0x20642888a5b0ac2 0x84e07b87b9044e) (w 0x63c0b1816d07f9 0x5b665981a90122 0x5b40488c650a7d 0x296c3eb8cb30352))) (q (q (w 0x38a43cc821301ee 0x89c40988190a22 0x109c2ad87b901a2 0x2064288819d1ea2) (w 0x156c3dc82271026 0x204c0ce80d1026e 0x5b62ad87b9044e 0x13843da825f18ad)) (q (w 0x6743cc87b9022e 0x343eb8197033e 0x84e32f82271026 0x1e620d6c1ad1c99) (w 0x344c3b881ad1392 0x45c72a87b50a72 0x89c409800d0c16 0x1384213816d0a22)))))) (q (q (q (q (q (w 0x4a416541ad9032 0x147212fc6570cbe 0x20544148e8912e6 0x89c409800d1042) (w 0x207c2d184ee87fb 0xff4363859f0cf2 0x1ee452d865704be 0x144432f8227035a)) (q (w 0x20640b6821311ca 0x10c42988f62835b 0x97e169805c8427 0x1ee40af8c3d0dc5) (w 0x340454a42d3833a 0xff61cf83a504ea 0x328a218c50b0a95 0x206400688211c6a))) (q (q (w 0x13be0d6881b084e 0x250a28ecbbb1ecd 0x32543b8453f90fe 0x67c3cc819d0f72) (w 0x1a522adc2271026 0xa44646855b0922 0x1e640b684ef012e 0x204c0ce87b9033e)) (q (w 0xa1c054455b844e 0x1b1c75140a98326 0xcb468c88290cb6 0x1f5c71f824f1022) (w 0x31420c9c2271026 0x64c1328041078e 0x20c0ba80a9012a 0x58c3cc87d700f2)))) (q (q (q (w 0x175c71540799036 0x15d440f8ca90d4e 0x21c0ba826b07ba 0xd242978e23100a) (w 0x18f432788ff083e 0x33c408805d03d6 0x13f43b8816705a6 0x63c1348091012a)) (q (w 0x126403c8c3d1cb2 0x1f5c41188151032 0x1e640cb800d1042 0x58c0ce87b9033e) (w 0x206c11388131caa 0x6b40b684270ab6 0x204a03ccc5909de 0xa72054c2271392))) (q (q (w 0x1b1c02e8c4b06ba 0x23943cc8e2b099a 0x1f5c41188151392 0x20a42a58ca5034e) (w 0x3441083e914fe 0x20a434782271026 0x3441083e914fe 0x59e40d881902c6)) (q (w 0x1e6460d81a90539 0x206452d80a90d8e 0x1f5c74088290cb6 0x1ee40b182271026) (w 0x1b12054c81b02ce 0xe3458c8a4b0d1e 0x195c16789510a96 0x89c3eb84f714b6))))) (q (q (q (q (w 0x204440c86610f72 0x152a054c1670152 0x2a472a41679496 0x313c2dd881e8153) (w 0x152c52584e5137e 0x89c3dc8a5b0cae 0x319431041939036 0x1334240879900ba)) (q (w 0x35cc715854f1392 0x388c341826d1506 0x17e43638cf70d76 0x204c3eb8823102a) (w 0x196c0d38499044e 0x206c148819302ce 0x13bc62c80790152 0x1e6213816d035a))) (q (q (w 0x2062054c6c719ed 0x1e8c02e407980f2 0xfa42d48efe82cf 0x26dc1298b5a82db) (w 0x64e1a38f1b074a 0x7ae0c9819d112d 0x172113c35d00b9 0x76402e41e583ca)) (q (w 0x94e16e82da83b3 0x172134c2f300b9 0xbec02e426d85ee 0xb6e18e805c85a7) (w 0x172179c2f500b9 0xbc402e42f585f2 0xbde46f805c85e3 0x17207ac2dd01e9)))) (q (q (q (w 0x3ac02e40f381e6 0x3a6074805c81d7 0x172078c0f100b9 0x196402e42f98cae) (w 0x77e0ef805c85f7 0x172167c2cf00b9 0xd5402e42d185a2 0x7860f0805c863b)) (q (w 0x1720f3c1e700b9 0xb740f841e983d2 0xcb651e805c83e3 0x296a1a3caff00b9) (w 0xb2c02e435585ba 0xd76309805c8597 0x172213c9c100b9 0x2bec02e44cd9516))) (q (q (w 0x13de59c805c89df 0x17227eca4700b9 0x2c6c02e455b9642 0x15a656c805c8ac3) (w 0x1722bacb1700b9 0x2c2c02e458b9612 0x16565b5805c8b1b 0x1722d8c87900b9)) (q (w 0x2cb402e45b592be 0x170e623805c8b73 0x1722fcccb300b9 0x339402e460b8c2a) (w 0x184e66c805c8c1b 0x17230acd2700b9 0x365402e463b9992 0x19666b4805c8caf))))))) (q (q (q (q (q (q (w 0x17232ecd5d00b9 0x319402e46758fe2 0x19ee5f0805c8cef 0x17234acc9f00b9) (w 0x3a3c02e46979c22 0x1b8e53d805c8d33 0x172369c6d300b9 0x2d0c02e4235846a)) (q (w 0x1cde745805c8e67 0x1723a0ce0f00b9 0x224402e476d954a 0x1f9e522805c8f47) (w 0x1723cbc79700b9 0x2d9c02e446b88d6 0x202e4ed805c8fe3 0x172406c94b00b9))) (q (q (w 0x2f9c02e48359832 0x20f6748805c9077 0x1ada41fc94100b9 0x202402e46b785ba) (w 0x306060805c9013 0x172420c2dd1a51 0xb7468748579ab2 0x326064805c85bb)) (q (w 0x17242fca1500b9 0x31402e46058c0a 0xa16142805c818b 0x17243ccc2d00b9) (w 0x2e4c02e48919126 0x235e67e805c9127 0x17246fceb500b9 0x2f402e46538ca6)))) (q (q (q (w 0x13fe27f805c817b 0x1721adc35b00b9 0x5dc02e4187830e 0x17614e805c82ef) (w 0xa7625b863114bd 0x532014c029004e 0x3444d48fb960a 0x33248cc8a1120b)) (q (w 0x1a1435888e108d2 0x11842168416819b 0x37c6b082ea925b 0x49408f87889283) (w 0x19343f0859a9297 0x3cb42fe89670c8e 0x1e8a2fec3f50a6e 0xbd23f0c77914ce))) (q (q (w 0x15ca4a6c2d1063a 0xd0c475458d8b1a 0x17407d877891d7 0x1c6c0f984fa80bb) (w 0x17c425e40fb90e6 0x2df426d83e91776 0x12f608083c31602 0x226c07d83e307c9)) (q (w 0x260c4518ba9097a 0x23d440c8873113a 0x4ec73f88f91e5e 0x2ecc45140fb8202) (w 0x1d546f1851b0a46 0x23e443987ef113a 0x1c6462e8f6687cb 0x2064439813b07ca))))) (q (q (q (q (w 0x218444a81010786 0x34c0f5806887cb 0x7ae439889d0692 0x3ec37584091759) (w 0x3cbc025823903d6 0x21cc1f288f50276 0xa5a025c8950202 0x146c2fd80951e06)) (q (w 0x2e2c5d98385120e 0x16dc73340958576 0x254451816d1136 0x6740cd88610f4a) (w 0x4043f7804b032e 0x132a025c819112a 0x225a04acd6b0a0a 0x20dc277404b8096))) (q (q (w 0x4945d28d491502 0x8243a0883d023e 0x155c17d8e4081f7 0x7ae12b856682db) (w 0x199434785310d75 0x228c61085ce8473 0x185c44b43e58fde 0x21cc3fe887f0696)) (q (w 0x10264f386850d42 0x225a25ec5bd1075 0x12f226dc89d0c02 0x674735839f067e) (w 0x12f61b488971032 0xd2c56885d70811 0x23841cf88cb0a3e 0x225c44c819d1246)))) (q (q (q (w 0x21cc1b484db097a 0x1b5c6f187548813 0xc62097c0d9025e 0x9b225ec24f05aa) (w 0x2e3226dc6350c8a 0x13ee12187b116da 0x14161198e450455 0x159e15d86cb1789)) (q (w 0x12d425c84451785 0x173e31587fc888b 0x1a8c4db84470bb9 0x307424746018692) (w 0x1c665e789428dd7 0xd7238dc2c104d9 0x1e9a1aec6751ab6 0x342c0f9819f17c6))) (q (q (w 0x22bc1b488a513d2 0xcba1aec8af06ba 0x2d3c0a3814100b6 0x9a46e2822f050e) (w 0x7846ad823304da 0x14444cd87f30cea 0x1904327867d1bd6 0x34096865506ba)) (q (w 0x22bc2e088a505fa 0x51e1e7835a80b7 0x2254511832f8b4e 0x22bc00688a9114a) (w 0x16e431805b114e 0xd764528a231129 0x225441a832f114d 0x34454805b06ba)))))) (q (q (q (q (q (w 0x16e4528863115e 0xd7645782f915b9 0x22bc0968deb1d09 0x20de1498df2906b) (w 0x232e06f82ff1376 0x20d42cf8db7114d 0x16c458835d0692 0x16e4578863114a)) (q (w 0x3a1445885931129 0x218c1a488a5115e 0xc6c727822886bb 0x23ec0738789040e) (w 0x6cc03f87f3160a 0x10840f84593861a 0xb541518de70b7e 0x39c3c482070636))) (q (q (w 0x164c1868b0511f6 0x198403f81b30fe6 0x7c6457805b109a 0x229409685111bd5) (w 0x67c2a788af06ba 0x7c43d3848d10c6 0x2c144a341f1914a 0xc3616780f111ae)) (q (w 0xc344488b050595 0x213433081f105f2 0x37fc02dc8af00b6 0xfac4c041f1915e) (w 0xc3615d81b50f5a 0xc321aec7d50a09 0x16c3f986cd0b82 0x7c60f8830d915e)))) (q (q (q (w 0x26041ae88470619 0x1fcc15d86cd0b82 0x7c4330805b001a 0x206c02d81af115e) (w 0xd2468b8d8680b7 0x27420f8c5110a5e 0x1832140c27d0502 0xc3619f881b01de)) (q (w 0x356c14c85bd0465 0x8a21aec1e10cea 0x2292151c2a31372 0xa8c3d383a5033e) (w 0x356c18687f301ee 0xb0432e884d0cea 0xbec077826d05a2 0x532151c35d03c2))) (q (q (w 0x3bc1ae82a31d4e 0x206c33a8d5b061a 0xcdc306881a8547 0xa8e151886301de) (w 0x6bc1c286071035 0x26b410e430d90c6 0x6ac21a83b0843b 0x218c15d86cb070a)) (q (w 0x14d4602435d8bf6 0x188c4c583eb88e6 0x124c1f545058d82 0x14d615d8ef487d7) (w 0x344409d82b30f0d 0xbc6358401081a 0x16ac2a988030ed6 0x175442686a910ee))))) (q (q (q (q (w 0x2ec43d383eb0c42 0x4ee360851b0a9a 0x14d409d85bd114d 0xe1428285b71152) (w 0x1b2c15d835d114a 0x206c18687c510c6 0x17ec5978db48277 0x199c40d8567086a)) (q (w 0x218c365813b06fe 0x1b2c2e08a028277 0xc3409d88af1036 0x18ac350413b90c6) (w 0x3a8c3018a86861b 0x1860308f2486bb 0xdfe2f081e70ae1 0x307c2a189110381))) (q (q (w 0x5720e0ccd10a4a 0x4047348a0b0652 0x30220aec0d90a46 0x2e9418a43298c82) (w 0xcd6291833487d7 0xe7a21ac0d30dad 0x4041b843b7876e 0x234c24f873d098e)) (q (w 0x79c3d14371934a 0x1b82263c77905ea 0x79417a45058092 0x2f4c38c41e5844e) (w 0xe94289850b04ae 0x26444db819d06f6 0x10c212bc6850692 0x1ab44b945358a3e)))) (q (q (q (w 0x1e045fc86db183a 0x1a742ee8bf50ef6 0x164e14086b08acf 0x2072266c6610999) (w 0x6b440e460780f2 0x181e3038826835b 0x1104191825d0acd 0x2384567851113ce)) (q (w 0x208c40e83238d0a 0x18362ac8819102a 0x6c60d88c830161 0x20c04387650ee1) (w 0x32343448ee90362 0x18863eb853b022e 0x1e643108c890679 0x65c0ce819f0f72))) (q (q (w 0x14442a4854b0902 0xaa440988290af2 0x209a320c8190c1a 0x190640e864100f2) (w 0x248232ec0dd1c51 0x91e1a480dd048e 0xaa233ac73b1031 0x208c33a88130646)) (q (w 0x207440c8559102a 0x14445c746ad8f72 0x120431047199032 0x65c48685491036) (w 0x1e6440c85110a96 0x204c1f1881d0e32 0x183441482a912ee 0x183635686411042)))))))) (q (q (q (q (q (q (q (w 0x7c4628804f087d 0x206c24c881d0cea 0xa9a027c8131032 0x23945d5876308be) (w 0x14440ce87af0c43 0x20a474489228c83 0x30233ac5e70be6 0x206433a86ad83e2)) (q (w 0x204c35688188ceb 0x1a7c5f488288d5b 0x1754142471993ce 0x84414581f10e32) (w 0x204c33a85990d5a 0x19a42ab860d0a36 0x652142c8190a22 0x28340cb86311a82))) (q (q (w 0x204460b894311ca 0x9c41898381051a 0x2b3c12e88151046 0xaa428889e70d0a) (w 0x1ee2145c1f31032 0xd141a781ab0fd6 0xe5c40a88230182 0x2b3c19f851113ce)) (q (w 0xc4e40c82a90d0a 0x155c2cc828b0421 0x2b0472a42118626 0x65c25c8a7101a2) (w 0x35fc21d88e50792 0x204410885e71246 0x2b3c19f825d0626 0x1a1428f852513ce)))) (q (q (q (w 0x208c28882850552 0x19a4306851b102a 0xdcc3fd42119032 0x84440e428581ba) (w 0xf1c0e6829c8423 0xa2e06e856d0ade 0xbfa14ecab30971 0x16bc108431381ba)) (q (w 0x19b43438cb08423 0xdbc598881107c6 0x146c49185eb06c2 0x844410860d0bd6) (w 0x10421b9c81d00f2 0x2042343c3c9090e 0x39844f246ad85fe 0x127401281350dba))) (q (q (w 0x121c6b988e50832 0x9747678bf90792 0x2b3c1da89e707da 0x16a428f85250a22) (w 0xfb472f43b58d0a 0x20042bf849d0832 0x3c742ee84b90966 0x20722eec5a913ce)) (q (w 0x209c2d48373076a 0x206440a8823035a 0x844410860d0ab2 0x2e841398df4835b) (w 0x96c5068bf886e7 0x3a84532839b1bb6 0x156440a88230692 0x1f8238cc8190a22))))) (q (q (q (q (w 0x3440d48cfb04e2 0x13d46668a911bb2 0x20543eb88230676 0x204c2888baf1052) (w 0x279227ac8190552 0x12743d783ed004a 0x121c34384190972 0x1a1e28883c9141a)) (q (w 0x27243cc871909ea 0x1e428888270b52 0x208425d860d0ab2 0x6b415488130422) (w 0x325c64d44f59032 0x1ee42c28417022e 0x16a42a78197033a 0x120c03c8511104e))) (q (q (w 0x206427a846908c6 0x204c10888210c1a 0x6b640e81ad0552 0x84619e85791911) (w 0x370c59b84c3132d 0x3042b688110baa 0x84441085570cc6 0x7c41e3802d05f6)) (q (w 0xaa44098c511b62 0x20742918a4b0a22 0x183440a833d0b46 0x181c40c81ad1036) (w 0x8460218ece835b 0x206441180d10bf2 0x12a409184de8987 0xf2423644f58cda)))) (q (q (q (w 0x12e401781d70936 0x11b606e87fb096a 0xc9418581f50e69 0x13447e41f581fa) (w 0xdf4356432593a2 0x146425c8e5906c2 0x292c21d83c9022e 0xc8c2b3851b0a46)) (q (w 0x26444f3825d068a 0x205441182a90d52 0x6b440c85070ab2 0x232a2c2c7b9103a) (w 0xd2429782c31b36 0x75c389852c8bf3 0x18a41cd8a0d1d42 0x37c1a48559159e))) (q (q (w 0x18ac6cd452d8a5e 0x14b61a48acf0a5a 0x141c40c85851026 0x1bda2c2c81d035a) (w 0x361c35383c70baa 0x2074283881905f6 0x1dc2303c585035a 0x2a6c72185010c2a)) (q (w 0x15cc33a851903d2 0xa4440e85af1ec2 0x161417d87b9035a 0x113c0e341e98aae) (w 0x292c02741c788a6 0x7a42d786690cc6 0x3bc303833f038e 0x27243cc81b3072e)))))) (q (q (q (q (q (w 0x6b440e85070b0a 0x1a1c2b3404f8f72 0x1a144c889e71bb2 0x5c40d841e9975e) (w 0x19dc2ca853b00ba 0x3bc3eb85490902 0x141c4e487990366 0x165433b81b0889f)) (q (w 0x14040b88e550896 0x209c19e81b30fae 0x3bc3eb805d00f2 0x141c4e487990366) (w 0x209c19e844f0a36 0x32240f4882900f2 0x2054411804f1042 0x6b414885070ab2))) (q (q (w 0x209c40c85850f72 0x2b52027c81d00f2 0xbc416881e7184e 0x13c40983370e66) (w 0x1f5c3dc858501de 0x18c45b888e4809f 0x25cc69084b302de 0x31c24a80d503ea)) (q (w 0xcfc41185b51022 0x2fd44f3899104ba 0x23942b3405d9032 0x130c02e819d0686) (w 0x9745fa846d05f6 0x2054411899113ce 0x6b440c85070ab2 0x131a02ec04f103a)))) (q (q (q (w 0x1c9c4088271059e 0x2ebc54182a70c82 0x120c2438bab0986 0xd540ce82fb0a9e) (w 0x17441482a91026 0x20543eb8823009e 0x20740d685070ab2 0x2014767404f9032)) (q (w 0x12e421e8f3880bb 0x117c1a483f8818f 0x5c64ec82f481ab 0x1c2c3978e8716fd) (w 0x92c1a5802b03aa 0x37246c387950972 0x209c7298b790a22 0x1aa4154881300f2))) (q (q (w 0x207c06188151046 0x314a0d6c819009e 0x12e4212802b05c6 0x175c2ec824b16f2) (w 0x279c4c88bf51ca6 0x208c03c8511104e 0x13c40f80c3102a 0x13e0d688291032)) (q (w 0x1e606d8af51909 0x30e31f8e2904fe 0x12dc099849b1171 0xe6413f80790fd2) (w 0x39b203cc55318da 0x6b625b8139004e 0x29920d8c34912f5 0x2f5425941d5895a))))) (q (q (q (q (w 0xb8c17081d583aa 0xfcc62141b18362 0x1d243a98001004e 0x126c21287310e26) (w 0x12e20f3c62d15e2 0x13c40e41e98d3a 0xbc20fac2a1009f 0x144621425d83be)) (q (w 0xd9c2d6427f808e 0x1405a8ef88543 0x128458040058586 0xaa66688df10606) (w 0x9341548b731d95 0xb8633284ae8553 0xcf62d18e27009d 0x223a1aac36f0b25))) (q (q (w 0xe66027807b00ea 0x1f0a1f9c83d009d 0x3ec3dc43f98016 0x3ee3db83f90b46) (w 0x119a21ec659009d 0x112e23085e90a52 0x1f1c3cb833f159d 0x1f0c00587b91d6e)) (q (w 0x3ee3e9868501f6 0x13a227c1dd009d 0x1d0402744678b7a 0x2b3c3e283490252) (w 0x238434287c70a46 0x12561be87bf06c2 0x18cc38f80b70969 0xd0c3918ad109e6)))) (q (q (q (w 0x17ac2eb85d90692 0x238449189e71322 0x334424a87cb0aa6 0x1efc17e83610f9a) (w 0x1f1a05bc68506fa 0x30205bc0b70a22 0x12566688579113e 0x1772250c87f1e0d)) (q (w 0x1a7447587230f06 0x14545fc44af8686 0x128425789911bb6 0x1acc35885e90bd6) (w 0x1a143e68cd1102e 0x2dc3e484950f96 0x1f0c1be87bf06c2 0x12563cb804e816f))) (q (q (w 0x2ebc5558f190735 0xe443e944a18692 0x82402740b7816e 0x10440128504895f) (w 0x1244f244c38832 0x12620c8411004a 0x10463df81f10f85 0x16cc7248b4f1abd)) (q (w 0x131e0ee82430f6e 0x90c7248b4f1e69 0x2d3c11544f383ba 0x16cc0ee82430f6e) (w 0x241c1b487be8a03 0x1e842f387d31246 0xf74137844912f2 0x3924263824108a6))))))) (q (q (q (q (q (q (w 0x1edc5a781dd0bc2 0x140410487bd0486 0x11263e7859883bb 0x1122263c9230bce) (w 0x17cc2ab85b30cd2 0x16cc2ab84c70fa6 0x1a4467144498cd2 0x2840d045018a76)) (q (w 0x179c2cc88f1091e 0x11ec28d891b0f8e 0x6ac381818d0322 0xdb452687bf0db6) (w 0x14043e9836906de 0x155c224836102be 0x1f343db8cd10b66 0x486090866903ba))) (q (q (w 0x1edc3e38b510821 0x2e443e3418d8b66 0x14063e987c30893 0x48609087c5031a) (w 0xb5c05b811f063d 0x4843de866b0412 0x217a090c00d0fa2 0x484008818d8b66)) (q (w 0x2642fb82968023 0x77449d824f06ee 0x18d463341218f6e 0x24ec09087911e6e) (w 0x7743db85b30aae 0x2d4428041218022 0xcfc6c9431f8f6e 0x8c79b81d71376)))) (q (q (q (w 0x2c3c263879106c2 0x1c8c3e2870f0cd2 0x1a145268355063e 0x1f342d985570ab2) (w 0x2d443e983210022 0x48468d87bd0576 0x364a090c7b703ba 0x7cc1a989d106c2)) (q (w 0xe410f88dc863f 0xd4c18f8ba30ba2 0x1f4c22487c514e2 0x1e440f187c316a2) (w 0x82410589b50f7a 0x1edc2d985570242 0x1f1a008c01103ba 0xda444f41218822))) (q (q (w 0x442d98120843f 0x3cda090c18d0023 0xf44a689b5169e 0xbec0f0876d0242) (w 0x155c3db81dd0022 0x13ac29540118b66 0x12cc3708769123a 0x11a431880fd0566)) (q (w 0x7cc4d489930616 0x33446ee8b75045e 0xd420485c706d2 0x78c01185b3078e) (w 0x369c21741218022 0x6362d985570eda 0x4845f685cf1325 0x78c2d9818d006a))))) (q (q (q (q (w 0x198c1f1867e8243 0x6362cc859b0cd2 0x228c45e85111361 0x77633486631162) (w 0x242c6dd8a1f09fd 0xf8c00981ed1162 0x16cc0ee859708ea 0xb04064431f8aae)) (q (w 0x4046dd8a930612 0xc7c45188951216 0x3c00989f908ea 0x7cc01e81dd0b2e) (w 0xc7e2ab85b3031a 0xd8471189d10189 0x316451868f150e 0x274418282fb1a39))) (q (q (w 0x1a3c29886c506c2 0x13fc4da4353894e 0x287c17d894d0823 0xc7c1fa8015018a) (w 0x6340f981e30026 0x155c2d981dd0b2e 0x2a82062c03d07b6 0x21fc182830906ce)) (q (w 0x1e8c12880c90582 0x4c2d985571146 0x78c0b685d50046 0x4409080c482db) (w 0x225461086c4818b 0x1b743888dd11146 0xd8408080f901fa 0x15cc4e88a930c6e)))) (q (q (q (w 0x7cc0ee80c50eda 0x155c2ac8121031a 0x33440f180230b66 0x3f436840c58022) (w 0x11c3af412181f2 0x1c540908a931cba 0x12a023cdd10e16 0x3b82025c5990cd2)) (q (w 0xf94090c36f149a 0x3f444a86dd0cd2 0x2744549810101f2 0x2274430804b03e6) (w 0x155c2bc8559008e 0x12e66880230b66 0x279c4518bff1161 0x212a0c6c6690cc6))) (q (q (w 0x29c444a431f8a22 0x398c7658015020a 0x2a4c1b080f7016a 0x21d45ed81f313a2) (w 0x1444430821f1146 0x4b466880230af2 0x4c2d9895d063e 0x18121f2c1e307b6)) (q (w 0x52217c0130b66 0x65472c809f1a72 0x153c2a481970a36 0x112607b8361001e) (w 0x12343cf80831589 0x29c45a945018902 0x14042a78449032e 0x8144e88a9301ee)))))) (q (q (q (q (q (w 0x34076822d03e6 0x78c03e896f085e 0x3b142cd44498b66 0x27c361847901ee) (w 0x27e0b089250322 0x21c4741868506a9 0xd841c589d1064a 0x15240cb851b013e)) (q (w 0x366c43585790a9e 0x1e7c24683210586 0x4c5a782bd054a 0x78c03e896f001e) (w 0x27e224842f0b66 0x366c4e883670941 0x22742ac838b8586 0x2f6c4c888a28893))) (q (q (w 0x16cc0f8844903e6 0x27e217809f0692 0x27c42281f11095 0x1f44b7801312ba) (w 0x27e21785b303c6 0x11262bc85111231 0x1b141ae84750029 0x274431b845706c2)) (q (w 0x7cc2b985710082 0x2f6c2f9897707ca 0x15e410f88a30cc6 0x25742ab831f19a2) (w 0xd240078d6f0026 0x25bc04f851110c2 0x10bc2d981e300fa 0x29c40b480148083)))) (q (q (q (w 0x64c03441698c6e 0x5a444a876101a6 0x21cc430819d0692 0x319c1908511113a) (w 0x8c0098e490bbe 0x15c42ab85730a0e 0x1db40f185b31b4e 0x5b2034c0410022)) (q (w 0xa242ff8b3503e6 0x31420481dd1146 0xbec060894d063e 0x78c00985b30aae) (w 0xf401a80410022 0x2184439889d00d2 0x3534119403d8a22 0x1444430819d007a))) (q (q (w 0x78c2d98069006a 0x3d2201ec0410022 0x1a60f185b30412 0x142c52681c11235) (w 0x227445185e70a26 0xb0c5a880470096 0x8c00985590af2 0x33441cb80410022)) (q (w 0x112401e8069063e 0x10419b883a8083 0x63401ec5b3007a 0x15bc2ea8da7078e) (w 0x78c2ab85b30c6a 0x279c2ea8a5c8083 0x12e425885b1baa 0x147c292834f10c1))))) (q (q (q (q (w 0x1a144f3899104ae 0x3065ca8c611236 0x30445181f110e1 0x13cc2f38c670642) (w 0x12c1048dfb00d2 0x16cc2ab809f0022 0x10401e81e30026 0x42034cb570097)) (q (w 0x212c04f8b511066 0xf4009804b00d2 0x1a60e3817e8097 0x15e4023809f0021) (w 0xb0c01e80230ab2 0xa22023c04b19a2 0x364c01a803904de 0xd842ea856f0ae2))) (q (q (w 0x228c48384c713ce 0x155c5a882d90576 0xf40f180130b66 0xe602580470082) (w 0xd241c582a10941 0x22746cd803910c2 0x156402582c3008e 0x1d643bc4039807a)) (q (w 0xbec5d1800f0c26 0xd42ab81e30b66 0xe600980390eda 0xf600a88dd18bd) (w 0x1322020c03910c9 0x1f40a786630be6 0x440d388bd01a2 0x213c123821f10ea)))) (q (q (q (w 0x229424c843309c6 0x16cc2ab8579001a 0xd2444b887b001e 0x11e21780410072) (w 0x17cc5ed81f306a5 0x2574427821f117a 0x155c2bc82470022 0xe444b887b0026)) (q (w 0x78c538803d0cd2 0x10bc02080470b66 0xe603f804e8023 0x157c56b841f01c9) (w 0x26dc4c885cd0eaa 0x1a1474c8cdd1376 0x35c06f84990692 0x1061a48875191e))) (q (q (w 0x69c23d88f11269 0x12e2db804e808f 0xedc4758ba11801 0x309429a8751084a) (w 0x13a03fc685033e 0x8cc027409f83be 0x31612e804e8183 0x16ac02785b11165)) (q (w 0x5a60ec804e829f 0x13a03bc077009d 0x82c027416d8b7e 0x7060f0804e831b) (w 0x77631c864f05e5 0x9b2084c1090ffd 0x2f0a0f0c0e904be 0x1d9a105ccd117ea))))))))) (q (q (q (q (q (q (q (q (w 0x1a543ba4233835e 0x2024077846a84bb 0x1582144c04f025a 0x46c44742a1823a) (w 0x8a4027434f8222 0xd4e102804e8453 0x152a062c0f10189 0x1ec21aec8e50676)) (q (w 0x144464a838b9392 0xa2445d88a110de 0x19dc64887a2876f 0x2b7402743e593f6) (w 0x10ce4cc804e885f 0x22cc4638b9110a1 0x8d611a804e88af 0x2a235cd33009d))) (q (q (w 0x22ca23ac8d91daa 0x13a23cc8b50c0a 0xe0c027447b99e2 0x340848ade8707) (w 0x1ed2250c6cd025a 0x131e270800d0222 0x13a264cdd3009d 0x11bc311422f845e)) (q (w 0x25dc2f983a7164e 0x1862237c5af0d96 0x13ce29b8f2d0c8e 0x262c5e084731c19) (w 0x1af434787f7164e 0x1b2c2f98663070a 0x16ac41744738096 0x22941d385019166)))) (q (q (q (w 0x3445d853b0a7a 0x3bc4b6814c8a0b 0x1a540d38507191a 0x22ec2bc87f708f2) (w 0x2f5223cc897001a 0x1a8c4db88b3095a 0x18dc34186911ace 0xbfc1b08ce30652)) (q (w 0xb0c1a48d3510ea 0x4b408b889708f2 0x14142f984bb0fee 0x12b623988650b6e) (w 0x9441b383631541 0x7cc4da89d10612 0x21d40e6822b0056 0x146616183491a6a))) (q (q (w 0x124c159863f0f51 0x1c8c2d587a1181e 0xf8c70688b30baa 0x3cb46b386a104a2) (w 0x1a0c34786910b2e 0xd8c67183290c6e 0x21ec45b836106ce 0x242c5a7800d1176)) (q (w 0x141423988650b6e 0x1f1c3fb85f30cc6 0x34e41ef452b895a 0x3cc03d8d6d02ee) (w 0x1f04008817783be 0x1ea42ca847f0eae 0x14ac1cf81970332 0x11cc432890b169e))))) (q (q (q (q (w 0x1fdc2f986630a0a 0x1f02008c4ad0f8e 0x11fc0d4875702ee 0x17cc331890b169e) (w 0x1c8a0bbc5950fee 0x1b2414d83e300be 0x664037863f0746 0x22cc2d581770f52)) (q (w 0x22ec331887b116e 0x12b43e385b7001a 0x17cc008834b0686 0x17e23988650a0a) (w 0x242c02f841117b5 0x17e2f986630a0a 0x7643e080f305e9 0x18dc32586911c86))) (q (q (w 0x17c1b08ce30652 0x1464008833f0b2a 0x242c5a784ad0f8e 0x17cc43d87f7116e) (w 0x16dc23988650cc6 0x39ba008c84f0a0a 0x165c2cc83e303e6 0xf8c040405f8202)) (q (w 0xca41b08ceb0616 0x198c2f9810100be 0xcfc1a4867a80bf 0x8aa040c64f0c72) (w 0x7fc4e8417783b2 0x1fdc0bb8e2283bf 0x81446f41778b6e 0xe740ef829902ee)))) (q (q (q (w 0x155c1b088b30102 0x21ec45b86390652 0x17c3e385f30af2 0x16dc23988650a0a) (w 0x274407b84788103 0x3a41e041779532 0x18dc0ec88790cae 0xd243ef41d98c96)) (q (w 0x18dc6b388b303b2 0x93c0bb836119c6 0x390c1f181f31216 0x2042cb82d90b32) (w 0x44452805f0f8e 0x17cc3fb88b70a0a 0x219442785b70cc6 0x34340e5401188e6))) (q (q (w 0x14c45518e0d0d72 0x17f42f9800d1176 0x17cc6a980110b6e 0x20600885550c8e) (w 0x155432385f31aa5 0xdc26541778022 0x20445281770a36 0x8244b388f307c6)) (q (w 0x13c2f985b70022 0xde08e855a8023 0x9ba040c5390195 0xde41d840cb856a) (w 0x11a463941778d96 0x18ac53787fd0397 0x77e0158f0483b3 0x22a20ffc8fd064a)))))) (q (q (q (q (q (w 0x8043bc4205801a 0x8261678ba7062e 0x1e8c0418033195d 0x47c21384fd0f22) (w 0x16e42ae83170e6e 0xe4433382cf05f2 0x18ec75b83f8856b 0x1f14092811f0f22)) (q (w 0x1f4416785c3122e 0x67c27b8793056a 0xad61cb82ef032e 0x245a16cc4f70f8e) (w 0x82417b42f5859e 0x199c67a8391103a 0x82616c819d05ea 0x82416cc39107e5))) (q (q (w 0xc6c31a84fc8413 0xb3c02a8057174a 0x136c2b087f085eb 0x65c078814d0066) (w 0x4541cb812d05de 0xbd44b287c085ef 0xbbc077814d0ca6 0x19841654343825a)) (q (w 0x1d34027434b85f2 0xe5c0cb834286f3 0x23821a1c2f7022a 0xd844b1877d13ae) (w 0x1cc6cb866d05b6 0x53409682ef059e 0x82039c34b0ca6 0x194c03982f512ca)))) (q (q (q (w 0xd0c0cf80ef029a 0x4b41778209032e 0x8617b8115072e 0x13a039c2cf06f1) (w 0x3ec3e242f592d2 0x1e4c0ce87a881f7 0x6640cf87c685ef 0xd0e15b8b588333)) (q (w 0x1f021bcc2cf0f22 0x21c1bc819d0686 0x3af416d8ba505a6 0xb3c33681290b2a) (w 0x840cc82f7032e 0x1f04210881c8687 0x2e943bc82d30fce 0xde63fb82db0ac2))) (q (q (w 0x24c440e83e310ad 0x225c00589970b46 0x3dc67a80f30aea 0xde616783790763) (w 0x22921d8c2cf0761 0xd0c07d819d105e 0x1e5a1efc2090042 0x24c440e8dad0ef2)) (q (w 0xde433583b107be 0x3ec0ce87f7114a 0x8240cc82f70686 0x258459440fb8042) (w 0x1de404387c1068e 0x2e941c380f301d6 0x15741a5831b0ac2 0xb3c3fb88bb0cc2))))) (q (q (q (q (w 0x2ca40f783468413 0x1de430580870842 0x15845d280f30e6e 0x19842ae834b0636) (w 0x8240ce82ef0fa2 0x3ec0cb8397059e 0x7be010819905ee 0x1de40198caf062d)) (q (w 0xbcc1368083174a 0xbe4330820989fa 0xbbc3e887370f22 0x3cc10442f3859e) (w 0x22ec67a82f90cc2 0x47c179819d0fee 0x66417b81ef024a 0x840cb8397059e))) (q (q (w 0x81c027402181f6 0x57c075817881f7 0x7be0d98caa824b 0x81e17f83251d9d) (w 0x10c2104c22d009d 0x1704027422d9bb6 0xbbc2db8ae885e7 0x5c2177c04f0212)) (q (w 0xd0e53482ff867e 0xbfe28882ff1b0d 0x175406e8c9d0211 0x144447382ff0972) (w 0x114c03441098392 0x3743bb87b7036a 0x12e419f834901a2 0x144408482fb1b0e)))) (q (q (q (w 0x1f045eb83c70eea 0xbba084c3bf07c2 0x45c4cf41c9825a 0x7c14742ef8cca) (w 0xd2e29c8d14851f 0xbda1bcc1291295 0x191418741998332 0xc3e2e5884085ef)) (q (w 0x84a08fc11f12c9 0x124c15f42138cca 0xe1e2548e2c857f 0x33ea1d8cebd1159) (w 0xbec2c643bf8b8a 0xfce2f58abe87bf 0x2fe2208c5c71349 0x740c344218b8a))) (q (q (w 0xdce13b8372830f 0x34420a2c14b0289 0x14443ae414b8b4a 0xdee342837a88f3) (w 0x112a256c8ff12c5 0x16a41e643ef87de 0xa606d8028879b 0x13a06dc2ad009d)) (q (w 0xac402742ad855e 0x76e0ed804e855f 0x13a158c2b9009d 0x16cc02742b98576) (w 0xaf615e804e8577 0x13a10bc217009d 0x88c02742a5854a 0x886110804e8447))))))) (q (q (q (q (q (q (w 0x13a03ec07d009d 0x1d4027407b80f6 0x806100804e80eb 0x13a101c203009d) (w 0x89402741e383c6 0x8ae115804e844b 0x17c2027c231009d 0x17143ad42318b8e)) (q (w 0xe8c599839e8897 0xbec0e0857289b7 0xcfc0bb877c89fb 0x2b543c8417793ce) (w 0x113c1cd87fb067e 0x1a9a282c2b9039a 0x15c42ea85e102ee 0x1ddc15c81ab0a0a))) (q (q (w 0x42427e851103e2 0x1f042338775078a 0x141615c804e82ef 0x2f9228cc4af0b39) (w 0x12041f2452b8bd6 0x14c60d3803900e2 0x1dca1c1c6cb0705 0x119c27e45358dc6)) (q (w 0x14dc12e87728a6f 0x1f0212ec109078a 0x1dd412e853d8a22 0x361c1718a1284bb) (w 0xb8e1e785110496 0x5dc3b985558b56 0x1dd412e81c90ab7 0x1466335851884bb)))) (q (q (q (w 0x1e2212ec25d0f81 0x133441f878d1722 0x1a04363877d1446 0x1dd417984a10eee) (w 0x157e12e888f0f82 0x1dcc17c85a705c5 0x196c363859f0cf2 0x1e241f48a7f0efa)) (q (w 0x1f043ba855f09c2 0x223c006878f05e6 0x14f4508425d84ba 0x7142b885d501ba) (w 0x1e44233810902ee 0x16ac3b9417784ba 0x2c341e08596838b 0xf063be83c50be6))) (q (q (w 0xf3c79081e91645 0x7a4490453d81ba 0x19cc06e82850ac6 0x9743c881c506b2) (w 0x1e420e2c1770ee6 0x343c7825d0a7a 0x71444781770ee6 0x80448341778eea)) (q (w 0xdf44c383150756 0xf020e2c2fd0252 0x196c6d541e98096 0xd6628985da850b) (w 0x33e414f85130ff1 0x30bc36b86e10e56 0x8b441280d901a6 0x39ac13a819d0692))))) (q (q (q (q (w 0x7a633181e88783 0x1dcc3e0832f0ee9 0x5dc1e281090a6e 0xcbe447800d0f1e) (w 0x7622afcba10e51 0xc1c18582c904fa 0x117c6ed82cc83b3 0x14dc29a43078a9e)) (q (w 0x1f040bb83c50212 0x1df2084c775065e 0x86c3c541e983d2 0xfa4352814b093e) (w 0x11941b8430b9776 0x36cc50584411e16 0x148c68c8e3911b6 0x1c840ec43718d0a))) (q (q (w 0x76634283690ffa 0x1441f483511bdd 0xabc227820880a3 0x21b408443c59852) (w 0x14d2019c0330a6b 0x19b4728453580fa 0x159e15881c48a6f 0x214156807b0161)) (q (w 0x15d607d8108810b 0x192c31b80f303c9 0x614113838e83cb 0x60607981811c46) (w 0x343e584a110d1 0xabc152824e830b 0x29dc2c08a92844f 0x4221c7c62d0202)))) (q (q (q (w 0x160672b81550232 0x16162c080770211 0xc6c1b0864f15c5 0x12bc2d080f7062a) (w 0x142c3ed458d8cd6 0xb9c01581d68b27 0x8fc1a282c50ba6 0x39c08442c58e1a)) (q (w 0x3ec09583148b2f 0x5444ba85968257 0x47a2cbc11d02aa 0x5947af459d8952) (w 0x16961b08ce28b43 0x89a23dc6cb08f5 0x16b629b804f05aa 0x255a2d8c16d1a95))) (q (q (w 0x12bc29a45b38bd2 0xc6c0f98b248a6b 0x1f43e0810f05ae 0x22d42d3866100ee) (w 0x1dc4a945b5801a 0x13222dbc15102aa 0x16dc0898dbd12a6 0x34c411744c9834e)) (q (w 0x39e445a45b98182 0x13a2dec897001a 0xc6e18a831b1622 0xc542dfc201049d) (w 0x170643e896b05aa 0xbcc2e5c2af0181 0x1fdc12987f08b9b 0x5e00b82430482)))))) (q (q (q (q (q (w 0x9a4129c1070489 0x5b432a80c104c2 0x9865a288b282db 0x85403b801702da) (w 0x219400688b503e6 0x213c12085bd0942 0xbcc157822a802f 0x47a00bc01702db)) (q (w 0x19542f0856f0c9a 0x17340a485b51166 0x5b407d87c105e6 0xcba00bc4c9002e) (w 0xb4412f824f0406 0x19bc3fb80ef04da 0x80471f411f85f2 0x21ec020811e82db))) (q (q (w 0x1284432812d116e 0x5c0b6884f112e 0x167c13040418fee 0x10445e800d116a) (w 0xbcc117404183e6 0xbe40f0832f00ee 0x219208fc0410cde 0x22f210ac4a104a6)) (q (w 0xa940bd81451c46 0x57c179822b0532 0x85403b80390f82 0x132425088650fee) (w 0x47c02080170b7a 0x47c1f5884e823f 0x16f43fb80170082 0x10666088b2802f)))) (q (q (q (w 0xc545d2811f889e 0x3445a87f7109e 0x3694197417b839a 0x6440ca815f02c2) (w 0x12847a28864842b 0x94c0e0804084a7 0x73444b800d116a 0x47c0b64253802e)) (q (w 0x734129884f02f6 0x3445a87f7002e 0x10200bc5bd112e 0x3445a81cd03c6) (w 0x8ba020c017112e 0x1fdc17985cd02da 0x47e020801700fa 0x10408f82f30b71))) (q (q (w 0x3400b800f00fa 0x464087832e801f 0x3c41788ba802f 0x3c45d85a90083) (w 0x21ec74b889e8233 0xd7a08fc8b5095e 0x22d4257866b059e 0x12bc776416d8232)) (q (w 0x47c43288b502f7 0x351a08fc11902da 0x1dc03e8109021e 0xd145b98d8a82db) (w 0xb0c3428f0b06da 0x141c0d38afc84a7 0xdec34f824f067e 0x1c9c064844b04e2))))) (q (q (q (q (w 0x230c21282c10592 0x24a440b80ef0a4e 0x21ec144886506d2 0x155c2ac88b70fee) (w 0x1a1474c8119116a 0x1264710800b0b46 0x22ec08f884f112e 0x94c73d40c9801e)) (q (w 0x29341aa8e1919ba 0x225c24c8e210192 0x1a1445b887b0ab2 0x32608f884f0232) (w 0x1a142eb8ddf0bdd 0x225a129c7270f16 0x22dc129869f12ae 0xd5452680c91166))) (q (q (w 0x213c08c887b0d0a 0x74c5df4253823e 0x132c4d385ab126e 0x3884294842d0c5a) (w 0x22cc45b872304a6 0xd541618a4d0192 0x47c427887b0d0a 0x362a0e9c00f1176)) (q (w 0xd142948b73064a 0xb0c0e98f0b06da 0x213c34288b710f6 0x175c20841d3823e) (w 0x1a143fe823b10fe 0x1ff41bd8c728477 0x94e1b48685102e 0x14a4342881718e5)))) (q (q (q (w 0x42404d8e0c84bf 0x584127808b011a 0x4940bf817902c6 0x14c5a9409b8fee) (w 0x14e4ea815f0212 0x5d41ca8455011d 0x8c05080530322 0x109438486e10346)) (q (w 0x26c28389e70bae 0xe8c07b810513aa 0x97c1388b8903b2 0x94c19f81a701de) (w 0x146c29385290476 0xda449487fd16e6 0x22cc0e9828910ca 0x46408f884f0192))) (q (q (w 0x22dc43d86a90d0a 0x14e00784bb025a 0x23e257804b009d 0x78c07d8da90b81) (w 0x119c060804f089e 0x23c45a82371166 0x9cc14d87a90072 0x26e3fb829904ee)) (q (w 0x254c084807d0299 0xc5448b80fb05ae 0xe740cb8361022a 0x26e1a4809b140e) (w 0xb6017802d1279 0x22f2050c34512b1 0x3a7a064c05308f6 0x5b40274119895e)))))))) (q (q (q (q (q (q (w 0x199c02085a30232 0x14c45e800f1176 0x22d45ed88b28083 0x3c45d85a90b56) (w 0x24e208cc053117a 0x20ba08fc09f1b7a 0x46600788bb0232 0x1f4084814f105d)) (q (w 0x3bc00788bb00ee 0x22cc5a288b4824b 0x47a0a7c4670096 0x3040e68f4501de) (w 0x11a08fc0c910ca 0x36f44e8836102be 0x1f401c81250212 0x53c0f9811f00ee))) (q (q (w 0x104427811903e6 0x2a4c07b80468083 0x1fdc3f881611c46 0x11e0f98053117a) (w 0x11c42781150b81 0x14c45e87f7042e 0x4563338c14808f 0x1f40a28dbd02a1)) (q (w 0x7441544119834e 0x53c00588b3116a 0x22dc2d184670096 0x91401582c3025a) (w 0x22f43fb87a31e8a 0x10415282af00a6 0x324432800f1176 0x388c08c822e801f)))) (q (q (q (w 0x9140e680d1001e 0x213c3d181611e8a 0x219402988bd022a 0xaf415280470192) (w 0x10415787f7044e 0x33d45d282da801f 0x1063fb809f02d2 0x8ba023c0751899)) (q (w 0xa1c11540538636 0x133c6cf40c9862e 0x2b4435884dd1236 0xfc208ac6850aa6) (w 0x5a41ba41198a46 0x4963328f54823f 0x5161ff84e709ad 0x3020a7c3d10aed))) (q (q (w 0x80c02b824f02d2 0x5fe0b4822a82db 0x68e02583530edd 0x74e23381c10ae1) (w 0x5bc13f83ed0385 0x219c2a987f518da 0x5be2d4886b13e2 0x303c20b845d0615)) (q (w 0x16a41f484ab0796 0x22140a542178aa6 0x8aa0a5c1c309ba 0x54084416d82da) (w 0x5da00ac01f0036 0x6e00e80130032 0x8d41d6811f0659 0x1f40bb401f8572))))) (q (q (q (q (w 0x163c17b411f80ee 0x244c6118d530256 0x308a0e1c53b0722 0x3a416542378c7a) (w 0x15a42c240e9821e 0x3c42ba423b859e 0x199c07482cb0da6 0x11dc030814481e3)) (q (w 0x13646a984d70ca2 0x186333853b0722 0x14446e4852d114d 0x3c45241458016) (w 0x212c005884c84a7 0x9860a2889484bf 0x9b606b84b10985 0x372413bc5110bf1))) (q (q (w 0xaa60b487f084ff 0x192468f8b5509a9 0xb6e33286bf0d82 0x70415e80390181) (w 0xc2e428879d08ce 0xc7c2968dc910a1 0x1444183854a862f 0xaa218dccd10692)) (q (w 0xc2c01bc0370542 0x27240a386650392 0x6cc2c041478a22 0x1e9c271825f0072) (w 0xcfc06289c9028e 0xc6c288854b060e 0x51e0058cd10cde 0x38c2150c6e30615)))) (q (q (q (w 0x1c3c3bf430b8072 0x361c78e832d83ae 0x372428889410736 0x170412883490df2) (w 0xc5c0a281c9023a 0x51415a82a0828b 0x5160968147033e 0x3a40a0813f0475)) (q (w 0x199c17d843d01e2 0x3c62d181f081d3 0x51474d8eb301d2 0x22fc0e087f081d3) (w 0x9c41b383a3139e 0x1b8c66882a70e4e 0x152c5d78b9508be 0x14444728bab0a9e))) (q (q (w 0x4fe07481c90636 0x50623e88430029 0x3a4096830f04fd 0xf1c12440e98016) (w 0x119c0e083df05e2 0x51e01c8766828b 0x74a0e4c1450f56 0x72211dc5d5078e)) (q (w 0x229a0e4c6e301de 0x72415182498d2a 0x65c0cf80e90a22 0x12e2074c00b027e) (w 0x5140688a2b0476 0x168c74d851103e2 0x373403040e981d2 0x19bc33281290a76)))))) (q (q (q (q (q (w 0xc6c0ce827e80c3 0x184130413f8016 0x139c187813f062e 0x186074800b0cde) (w 0x302c548823b10a1 0x2c732833b1926 0x152c22f88e519ae 0x1aa42e185110a9e)) (q (w 0x67401087bc827f 0x8ec3e4413f827e 0xcec6498c0b1522 0x5162888b950016) (w 0x5143b1809306b9 0x23945ca8cd10016 0x153c2a5845f1756 0x180c5ce40938a22))) (q (q (w 0xdfc32382e11c46 0x119c29d84fd03a6 0xcfc0688068828b 0xf1c2298d870972) (w 0xac65f40698a22 0x2bc450985d918da 0x1e546498c770aa6 0x1a40a287c9079e)) (q (w 0x65c0ce88090f96 0x33442888b950126 0x229a09fc6a9027e 0xd7419f84951926) (w 0x24c22f830704be 0x67454187af0a22 0x4fc3e288ab10ee 0x3a4354800b00c2)))) (q (q (q (w 0x24e0788e9a80c3 0x125406482010ef1 0x3a6c0e085a3059e 0x3263548cef0cce) (w 0xc14160840b05fd 0x1c9c1b383a304e6 0x2eac2a7845f054e 0x2ebc66b854b11ca)) (q (w 0x3acc77d8511172a 0x24c0e082fb0192 0x3a40308e9b0b56 0x24e276830080c3) (w 0x47c0ed81c30181 0x4ac32582d702ee 0xd241cf8361129e 0x3263f7811d0b82))) (q (q (w 0x16461182f71225 0x65c0cf87a51842 0x4742e082af0192 0x250a064c7ef0d52) (w 0xd8c41b848f18c6 0x342c0c98dc7045a 0xac1618c710692 0x3a62d482451e8a)) (q (w 0xe41b08d390281 0x67c3d281ff057a 0x91408b80e9032e 0x2274064884b1e8a) (w 0x32644d812d10e6 0x3a633287ef006d 0x5b4060807d0211 0x3bc3f8894d054a))))) (w 0x70417d81e108ce 0x1e3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,262474118335225248024327528467),(3,32040223829836485148057604),(5,66527433515093),(6,2040039),(7,10268442711),(8,17114652768),(10,14631420108),(11,824242854582845560),(13,1335349),(15,77380329352404956513321012),(16,100609676443681),(20,382835107062423557),(22,37936842579973),(24,571992890495377440),(25,7932924201697455186054),(27,77078097766891411058401332),(28,10268844169),(30,8560320694376492990597),(31,391859900382388246),(32,1107986124720832564),(35,792721505079361671),(36,31435023095305515644919826),(37,1908967),(39,127555161342088),(40,1764745442952505436582666146332690),(41,9076843019995104592008),(42,104465886683271),(44,8486398587000874860689),(45,117658012811350),(46,982956431121395484359301439494),(47,77077581330136376671658009),(48,77077507367464171700133953),(49,140203236565127),(52,108312633548885),(56,31435871731116694447521808),(57,118209782014004),(58,9731907719),(59,10268778631),(60,741807169896860698727238703141293305346082322544890929168),(61,9731907717),(62,10268778629),(63,38387305919400151960002577),(64,122609976574048),(66,936843840987472005),(71,127005875372168),(73,53882311630898),(74,70126220505419381507285014),(77,631404734037039984374251429935),(78,9076838540038198648975),(79,11074052148),(80,3959857172),(82,30238247649287),(83,3837386691972967055367),(84,140204444344510),(89,4685909879623900373017),(91,860288144343244824),(92,1182081070102621274382749162847808695665074182),(93,155037179535383),(94,81922609545268),(95,3763527634444456501268),(96,127555161325704),(97,164713781448913786833308508560618141458449),(98,103364361756724),(99,262471096758663081733174534164),(100,5172583966334655285994762801782837),(101,8707732500884695056524),(102,314468810054886610900305330238),(106,28715382781584863520006176),(109,12953460909),(114,218259904036963),(116,9408807852127338266676),(117,10000425012),(119,10268876852),(120,125904954269748),(121,10000310324),(122,684629066775560245),(125,12282290311),(131,84122706968597),(132,9798992004),(138,21103644626026188297274718012517597228),(140,4685936918815997894663),(143,84122438541365),(144,14905541226988338339893),(146,140202162528418),(149,118210252169351),(151,1182071540700742911100902374766373612128714758),(157,140202094542912),(160,9408807863674694008982),(161,126457864577158),(162,9408870920117193818164),(163,968361891083747473),(165,20937795367649191050651043086161362988),(167,247613700076690809788850913286),(174,38386973832958183657906197),(179,1121499673590276148),(180,11611185204),(181,118210050556051),(182,70124560519167617329586228),(183,564558690818050894736956850201),(184,604171565252566992884712636468),(187,80273342496821),(189,127006546518169),(190,16711688354),(191,1044931882184392756),(192,9408699754191275466804),(193,69822545502228),(194,136896043286552),(195,9408839364679943987252),(198,15503515783),(201,35737685041184),(204,83572547919905),(209,135255434215599),(214,1182081070102560469246922337766894136847417364),(216,32946955209644890424516645),(220,7674714813513627435144),(221,1148524018724503604),(222,224307217989731),(223,56823350899569048402034740),(224,15369281588),(226,968380035039101088),(227,995403832161992852),(229,4095636603756207259692),(231,684616968724733976),(234,269901457077410939608659959829),(235,1315106069726666756),(236,4685932417413917630486),(238,124807187431476),(239,3099219650765100589062),(240,1098968479300739124),(241,15369281669),(242,138000320208948),(243,11053788213384889786734847766940676806559675203636),(244,1040411787265081470),(245,468429893160804397),(246,391859901523484697),(247,84122707042437),(248,8560320627847918526517),(250,12953460911),(252,2150183033198864486649485104529412),(253,17614360242809067532637432951517421589),(254,32038895686787773938122796),(255,25389729855899471699968021),(256,12282355879),(257,11745419399),(258,136903559790678),(259,2150163224949346994430907441913880),(260,1044931881714614408),(261,172881056634402428091192259159963864498200),(262,8560329705974398378119),(263,9371513496328177360921),(264,4981098332045319979028),(265,1148544363515281623),(266,549702807765550169407727108216),(267,311997463706443362386831654937),(268,1148554810620567745),(269,1012666085185398941849200246788),(270,2150185507567564412943017328033796),(271,4685932398172464144437),(272,11879620745),(273,15637815461),(274,15637717129),(275,12483698850),(276,96768164659336),(277,127555161342116),(278,53332421345312),(279,127554490237064),(280,20937592538597162213959809439333818386),(281,968380033025605768),(282,9076667382909312974900),(283,140204175974583),(284,1153061708313092311),(286,1121521665903616084),(287,1769972931565568044),(290,35737819324436),(291,8560320621249506484249),(292,68916667469483548865110068),(293,468429892758446116),(294,468430991934283783),(295,102266259734690),(297,14362550368),(299,38387305919393554823028761),(302,84122438516868),(303,963870383936438326),(305,9445800424966601416864),(307,136901479833684),(308,1098981675118133300),(310,1012666387638228292889223798805),(315,2150183035314558489470530136481816),(316,17614360195764928077464281604348329988),(317,4685941425712012869679),(319,262472607952849095420289654808),(320,61026586763311),(321,119988322814696793961603095),(322,140204444647656),(323,105016045478050),(324,12953264180),(325,604186074354943536038498705433),(327,119860929085644),(328,1810639),(329,14352044306644888641580),(330,1148538315932745878),(334,604183958513105483256189067284),(337,1031441972680376372),(338,1450159),(339,1010191112280821755587106193452),(340,783721453791158324),(341,262468980880201815603684622340),(342,11879686289),(343,1450157),(344,12953460881),(345,14647012062339038109700),(348,1581233),(349,15638257893),(350,1450129),(351,112712895045768),(354,14499618278475347378220),(355,29139474259987),(357,9076897063189559279668),(358,240188176235980160128348815392),(359,12282388532),(360,12550823988),(361,11610923060),(364,140203236188212),(365,77380661330763833635692734),(366,100062739447861),(367,1315106070867517444),(368,1153061706769203362),(369,468429893093990453),(374,436895897461628953),(375,1148536116573946009),(376,103365100077108),(377,2040041),(378,104465886994582),(380,16712114228),(381,16443547700),(389,972878135564640401),(390,7248248883),(391,12885778485),(392,58829375463477),(393,3173222820734921252885),(394,104465886920854),(397,436895897461628960),(398,12685107252),(399,100062068449334),(401,38387305932921398081790018),(402,34088551882759),(403,8191322743263783567505),(404,1148548762098712766),(406,1643868842524712964),(408,1040449723704950919),(409,14966907031),(410,572017632325853206),(411,12953559092),(412,869298637636034585),(413,311992929939422362203222278210),(414,1040455773166035049),(417,73751042776023542385901620),(419,1121499673590530100),(421,118761685901447),(423,9150553418602596302968),(424,29138736037893),(425,15503581351),(426,572024226576769071),(427,495453140528062471),(428,53331481821229),(429,3837377684225969913908),(430,20937491109218588311316098979652452384),(440,314468810276279065531296178201),(441,572014334193311791),(443,106115691282594),(444,100615448461398),(449,140200685879449),(451,8486502191234995904659),(453,9150233644883486933057),(455,3800475183379724541977),(460,1116972981668618360),(464,1148538315999994006),(467,1148544913942167758),(468,584377824726676274136057512110),(471,860240859504222233),(472,9076667379610174193814),(473,15436669071),(474,21103948867122003192610645817491472430),(475,9150274192675846422580),(479,4021840609816753848364),(480,144296507045533846142088270494606446239750),(481,53332421566486),(482,574474002143932228149154332808),(485,57181383442509),(486,38387859384786503334289452),(489,468429890140667909),(490,572010484829167648),(492,97926828761958441661038596),(494,13691822212),(495,8560320682279046381620),(496,15302434948),(498,77076695575638383357132852),(503,69825901289551),(505,4685941425715099918383),(507,1040450275608510599),(508,684613670793830424),(510,17614096554156082120668584334258864148),(514,8412399899736201928725),(516,572003336526946329),(519,472924695621173257),(520,33551455035463848864268334),(525,2028404388097684947838993942331398),(526,1148555359436914863),(527,463918595878346759),(528,32946918338680239438708780),(530,15053020595190753755202),(531,1121496923536261172),(532,923326993851793540),(533,8187912261),(534,8523472967),(535,17114800372),(536,53332622925856),(537,136905708314840),(538,119988322805674200805720068),(539,869299194305052825),(540,1148536114761842854),(542,125906363514932),(543,53332018872340),(544,67076719624269),(545,14362927247),(546,1416245700832809237442638720038019368633958420),(548,127001646866525),(550,9003056068993060839629),(551,15369347237),(552,76775349870719781284741294),(553,1613965),(555,9371972910221762420821),(560,8523489359),(563,1908965),(565,16711876801),(566,2150183033803364289939448478924825),(567,9408879935014238167202),(568,3837386676580475330592),(569,140203236270176),(570,9372063008604333727829),(572,32039965697035886888763408),(573,17114341529),(575,127008023109777),(586,125906699345972),(592,16711688345),(594,15052948535398095282194),(598,628937015646912955181301923987),(599,15503646887),(606,74355948493302104738513046),(610,88859885128365020432351286),(611,136903627317395),(614,1121523865061089332),(616,53332153065504),(619,999917878962077846),(621,262463238002880242657853120534),(631,103363288014900),(632,262472305979644112343537303579),(633,9408884439713444389057),(634,999917328065290387),(635,140200014716980),(636,4685896383670841417754),(637,614076596539639125725982687248),(639,127008962355252),(640,125352446525527),(641,76774685648313290471948430),(642,127556302192776),(647,6714997684536758149145),(651,262472305979671137239970709570),(652,1044962122311188663),(654,14647178713120188342281),(661,4686022491058282971183),(663,50581897388052),(664,347114934229839580685038467919974796296208),(666,8523364136589280223366),(667,968374537145335961),(670,463926292661051417),(671,2190762707686417882119096800493612),(682,544991086759288885),(685,401136703465201096464129499189),(686,1121500773102043188),(687,38387896255731911054688272),(688,1107986125392363572),(690,215427259092164416837213396996),(691,968380035038970001),(693,4685909891720541642777),(696,1062977070777794724),(703,69825968316486),(705,314470321470447071964445335577),(709,124807187562548),(710,1040432127760121943),(712,9408879927867479441540),(713,2576128492272010176877845138563125),(714,14429610036),(715,7969961814378463568004),(717,1071984270166769830),(718,118209782120595),(719,17114800357),(720,945858736152543379),(722,1148555359436914751),(726,70125630461850189386948744),(728,136904567357623),(729,21103746043025966417597930172785737772),(731,972865490711134304),(732,8560325178182092259462),(735,837770147548946594),(736,1148518521837469846),(737,140202162446388),(741,127554959999112),(754,9445804950009255690412),(758,74357498235990273802297510),(759,13503588686185123004494),(762,35738087776288),(768,13429779179795036676140),(772,571990141984759834),(778,968358592548855860),(779,314470321470447075263718572076),(780,1148555359436914881),(781,17614238560737193540154000016945651734),(784,1182075624587707907497890176788866167447224345),(797,125906027847732),(814,382841706011369489),(824,572024229798355023),(836,1148539963320828054),(841,869299194305052817),(843,604171564736004140367616573464),(844,135802303840308),(845,495453140528382039),(850,311992023466418580665611681858),(853,1116971880478351369),(855,4686022491057880162372),(859,66498004403236015847866421),(872,1751936540138848260),(874,1769950938648330244),(875,1787965337157812228),(876,9076770979996205498463),(878,1823994134176776196),(879,3318039),(880,1842008532686258180),(881,544991086759288884),(882,15089733919008555704326),(884,14905446628856040955950),(885,67294743415103637411727715431889600544),(886,17614299400537457159210365072445734933),(887,3350805),(888,3186967),(890,1107986125593895078),(893,3350807),(894,3219739),(896,3350811),(899,3318049),(903,3252517),(905,3350821),(909,1098968478964416563),(910,3350823),(912,67076987822125),(913,1783483730447679532),(914,1819512527466643500),(915,1842030525603495980),(920,14499618272979467206722),(924,1116976830361829430),(927,232759024621528839717696741380),(929,3252549),(930,3318085),(931,11990775497364351410180),(933,3252551),(935,3318087),(936,14942340130748496445506),(937,88255422209552704338296836),(938,14610298737421724516418),(943,10847144912743133528070),(945,15089819494550314680345),(956,103915527094324),(958,1143994578694602878),(970,6778691661),(973,436884899660726280),(977,1148513574035144756),(983,436895898468360217),(989,436895897126084633),(999,91813382119477),(1004,571993285661066193087746924678),(1005,2576128492272010163367046256451637),(1006,6174498869),(1010,136347495702621),(1014,62871226962398830050476096),(1016,783716505988833332),(1018,57181383336013),(1021,414377898519330841),(1022,572024230267854903),(1027,1044961014946766885),(1029,1112516666678607924),(1030,134153036259380),(1031,38387490409355038364647468),(1035,67074571878445),(1045,490925348289355796),(1046,7121235933955757949020),(1048,2150098844208105591415719610859524),(1051,262473513872351470606270898180),(1052,55011733039559932614459445),(1055,1121523864993734708),(1060,1117015317564457080),(1078,118209782268051),(1082,32989040254996),(1084,137999716352052),(1088,2150158272886700134584118386360345),(1091,67405289149334536252956812),(1092,38387158331941711203450884),(1093,1144039658134085701),(1097,1121531562716307508),(1103,4685932398172464201781),(1133,69825498636335),(1136,8523595838),(1137,51682885672982),(1138,53332018831392),(1139,59379802611780),(1140,69825297276990),(1141,1842030526073380910),(1142,382838957366747161),(1143,7305658333200229924999),(1144,113260906021007),(1145,1071984270166614182),(1146,391843406298685460),(1147,53327991848977),(1150,34088551882774),(1152,131406002446473),(1153,9408839395470833500310),(1154,16710942804),(1155,106115557081250),(1156,84122774044758),(1157,1148553160883421371),(1158,51682885673030),(1159,55531511914556),(1160,247727118711201797),(1162,8523220012053610373207),(1164,8053899348),(1165,8523726942),(1167,13691822217),(1169,8523726910),(1171,58337681351875366213795860),(1173,69825297129527),(1174,69825968332808),(1175,968379483134885942),(1177,28412966872728175315566596),(1179,454892702778163205),(1182,30240126828564),(1183,999883789940473998),(1184,46733271146501),(1185,262470492037476332793191841836),(1186,1040437629077045414),(1188,1040437078246555702),(1190,1098981124422664244),(1191,1148522370866495638),(1193,84122639843424),(1197,84122639433780),(1201,945853788350218387),(1205,1148522920622260386),(1208,571992890495336480),(1209,69825498669118),(1211,140203236565190),(1213,382843355748802580),(1221,1153052362061488304),(1223,9003056068993060806820),(1224,8523579452),(1226,936843840987472014),(1227,47834460635158),(1229,69825162911797),(1230,972865490711019653),(1233,414377898989232148),(1235,14647106643980540108804),(1238,32039670540121858879045636),(1239,144296838723723621971026709771024144056324),(1243,67077457584181),(1244,91812912316438),(1245,32989040255012),(1246,3984965149814021595204),(1249,70126220757660545743331415),(1250,55531511914578),(1251,2576168108166656024956687278940204),(1252,53332488495121),(1256,34088551882790),(1262,15905800284),(1263,1144039658134380649),(1264,1026920778719633462),(1265,4058752127208035762198),(1267,8523710556),(1270,869291495843684413),(1271,7674638256168252833927),(1272,1026926273861558336),(1274,118207768879236),(1275,436900847075991577),(1277,936844940499099784),(1278,9408884439711967797410),(1279,391847256132993049),(1281,1153058409375514776),(1282,1148555905367113890),(1283,35737685065760),(1284,423386198426705945),(1287,140750441808034),(1289,55531511914516),(1291,414377898519330836),(1292,114905475416096),(1293,140754200477925),(1294,73753035317191151377662044),(1296,423386199433338905),(1297,572010484694786101),(1300,454916894383054873),(1301,59380138156052),(1302,486442091774648345),(1307,8707750515283405938852),(1308,382836208453320729),(1311,1026920776303419446),(1313,144296838723706290810587421937615168020501),(1316,53332018855968),(1318,69822679785517),(1320,572024229395554366),(1322,8412580039323250327572),(1323,59377990410260),(1324,414377899324776473),(1327,382835108740366361),(1328,486445941139210300),(1332,50583239688252),(1336,127008962699471),(1338,869298094457880736),(1339,391858252256043033),(1342,436896998315434009),(1343,572010484829167686),(1345,53332622876704),(1346,463918596079673369),(1351,436900845532217353),(1352,7248502869),(1353,30240126844950),(1355,391851654179504153),(1363,77077581330139682321072300),(1368,572010485164728352),(1372,8412580035474758303764),(1373,720660062952030231),(1374,6752080354657738432599),(1377,98417364082708),(1383,67076719550524),(1384,314470321470415540720478142508),(1386,7121289985950399873177),(1389,29139205824517),(1391,17181450402),(1392,50583239565331),(1394,69822476669742844266422359),(1400,468429893161099300),(1402,14942245541958624911366),(1403,56631157776406),(1404,1148524020133937318),(1408,56630687973398),(1409,1148554806459515033),(1410,824242854582845526),(1418,98531291680774055686422596),(1425,454910295635566617),(1429,88255274473445787856699396),(1432,468430990793498671),(1442,56631627538470),(1443,125352446599252),(1454,990906280989720749),(1457,869298093987987519),(1460,968371786755506323),(1463,25994340335139282386731012),(1467,17614218290707897049534109230584750124),(1469,572010485097603104),(1473,10805051408),(1474,8043699256024196309056),(1476,69822679752751),(1480,572010484829167671),(1482,876636),(1483,1002768005627685544232784904196),(1484,968378385771675814),(1486,9408965508355497582782),(1487,1117010915222388856),(1489,9003056068993060470933),(1490,105015642783906),(1493,50581897322528),(1495,6174548027),(1496,53332622385169),(1498,1004420927289540672),(1499,468430992672219143),(1500,3837386693622905561120),(1501,56630687506451),(1502,468430992672809039),(1504,9408884439712974512304),(1507,8523702366),(1511,572024229395554336),(1512,14905446628856175190060),(1513,69823350923296),(1516,468427692124020744),(1517,140203236565158),(1519,14966317118),(1527,69826370822199),(1528,932341890627543180),(1529,55531847475285),(1530,69825498677327),(1537,1044962122311065775),(1539,12684615772),(1541,6107603012),(1542,74961370777932934717407352),(1544,999917878961684551),(1550,122408425186410819356295234),(1551,119688342092277903713206338),(1552,122609975935060),(1556,70126220757663846895992982),(1557,262472306053471625433672433730),(1559,14499438108649850052614),(1561,103910023536708),(1562,67102983767830900373586054),(1568,122602056712224),(1569,544991085953859592),(1572,936844940499099788),(1576,53332153114692),(1578,8523395679932774629508),(1589,3837386691975785865248),(1590,468430992672677956),(1591,495453140528414807),(1592,463906499438460975),(1596,97926828761958442332684358),(1597,140204444549336),(1600,391843405828882440),(1605,140200685994137),(1606,122060555886739),(1609,6778740821),(1610,84122572824711),(1614,1099008066954502308),(1616,69825901322327),(1620,56631157776469),(1630,2150168177918503742550628370685956),(1633,9371914347487110922366),(1637,53332421566496),(1640,67),(1645,436884899660742676),(1647,67074706038837),(1649,1148555359436914878),(1651,1153061709118496990),(1652,8523538499),(1654,468427692258238472),(1655,89618654371945),(1663,17593863929873),(1664,292763115857379348),(1669,35738289086496),(1675,70126146529278156947759125),(1676,572010484829003831),(1686,571992890495377430),(1687,4685864843627626668057),(1690,35737685082148),(1692,923334691372802184),(1694,25994340362177373765050388),(1695,684599925623136277),(1697,1108005919353659542),(1698,9076798003793396162710),(1703,7932955736241568268438),(1704,4685945929314257789010),(1714,66527634972742),(1717,423386197419933718),(1719,84122639843412),(1722,1040435979809603750),(1723,9408911461862038323398),(1726,1148545463832068262),(1727,2576128490155799620174094440783916),(1728,3136266277794537988117),(1730,15089819494550180372486),(1731,53332018757692),(1732,84023517582450822507331602),(1734,104465886920857),(1736,67076383744045),(1737,134702926627003),(1740,118478567708927282362368006),(1741,50581092057133),(1742,391858251249369095),(1751,8560320682279045922876),(1752,53332153114644),(1753,69826371133527),(1755,55531847458876),(1763,6510190624),(1764,454916894383153205),(1765,631423777755100336306609701014),(1767,436884902009765913),(1768,88255274563518880117104644),(1771,7248535643),(1772,67076383842349),(1776,544991085618315332),(1778,1315079681447600149),(1780,123615801299356177861386248),(1781,1121515609998917656),(1782,1116976830227726456),(1788,8781695141205171814550),(1791,136905708314817),(1794,32038674285319895036256262),(1796,1035880696692514838),(1797,66527232188501),(1798,119860593524832),(1801,15089828501747556081668),(1802,572013781216305199),(1803,999917878961954963),(1804,391858251249393671),(1806,1035933475532513344),(1809,140200551743650),(1810,67102135271651103980306574),(1813,119687567288493311217205314),(1817,391847256133115929),(1819,7248240693),(1822,1026926276277772352),(1841,1148538314254655638),(1842,107),(1845,436884902144024601),(1848,14647106646730057334788),(1849,720660063086248069),(1850,972895727750684808),(1854,436884902143983641),(1857,32040297616812779986280454),(1859,57180980633668),(1862,7121298993148848980060),(1865,14905541226988472623148),(1866,15089914069593136472110),(1869,126459139006569),(1872,59379802447925),(1873,1153061708849963198),(1876,30830043654138991824912388),(1881,1035927977974374454),(1884,125352446599264),(1885,1026904286045216792),(1887,423386197420032007),(1890,91812912341014),(1892,69825095983126),(1894,25389656068923175989297158),(1895,3911124121526621863942),(1898,1144040757646008425),(1901,391843406298685448),(1902,122601385541654),(1905,131398552559703),(1907,3837386693625053306912),(1909,123314344747336098625716290),(1912,17046528094),(1913,10847153946333620658230),(1915,1035911485299957784),(1920,70126220505415531740192793),(1924,4685936918815998222391),(1925,69825297080375),(1927,56826007496458830945026184),(1931,21442624430087),(1934,1639370194458026028),(1936,59380540940373),(1939,79170474549257),(1940,648564527977406484),(1942,9408884439714182652111),(1943,17593863946245),(1948,262471096758649569834780794900),(1951,963875881494577216),(1953,30238717452295),(1954,35737819324452),(1970,999917328870719671),(1971,1787965337627672585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715724 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe941cf81eb17a1 0x4fe212875111d6 0x31464a818704b9 0xcfc3d281a70a36) (w 0x142c11689c90a96 0x154c5dc8c6b027e 0x371c07780f11132 0x16a4439889d0fde)) (q (w 0x1e944ad81468387 0x212c0e18197033e 0x18444d80c901d2 0x67c29887a48193) (w 0x1a94210853e81d3 0x371c26884711996 0x51e2d483e90326 0x1c401585451265))) (q (q (w 0x212c7a28245049a 0x65c0cf87a50616 0x4b4439889d028e 0x3a40e140718b52) (w 0x225403884f71096 0x19bc09680c909c6 0x226c2d487ef0d52 0x3044676407180c2)) (q (w 0x23dc037851b01ee 0x3b9c162406f9762 0x9d414f872b0e62 0x39ac5038193045a) (w 0x422064c19d0692 0x5401e849313de 0x7040a2845317e2 0x4f2074c2bd08ce)))) (q (q (q (w 0x52c20384010172 0x142c5d7854f1756 0x154c5dc8c6b027e 0x16540d480e91132) (w 0x3242e1884b1e86 0x84c6e3806f0f4a 0x21cc44e87ef0d52 0x1f0c0ce866f09ce)) (q (w 0x18444d85a900e2 0xb342a08c788173 0x8c447587430d36 0x332c35284250eaa) (w 0x2eec26884711b8e 0x67405c889507d2 0x226c2d480710f86 0x1aa4030889d10e6))) (q (q (w 0x30422785c080c3 0x1c63f18845023a 0x17434f8627014d 0x366c2d487550842) (w 0x13a45c240a78586 0x6cc69c80af014e 0x1e7c15e803900e2 0x153c2408483091a)) (q (w 0x1444435885d11ca 0x16a4171886708ce 0x29e034857080e3 0x2e623385e1089e) (w 0x93c1d985fb1b95 0x45c7118689032a 0x19943f186a9176a 0x219c03881970172))))) (q (q (q (q (w 0x21a42d48f3f05c6 0x219a038c06110c2 0x1f8c03886e301e2 0x12e2038c06110c2) (w 0x3263fd8a2b100e 0x3a209fc51101ba 0x1bc3cf85951706 0x84c0b78467027e)) (q (w 0x144403884e70f7e 0x218443485a91e7e 0x18633780610fc6 0xb5c173811f020d) (w 0x4741b0894f0582 0x47c0a4859c80e3 0x254c0218830828f 0x16dc0a3814d01a2))) (q (q (w 0x944038839f032e 0x21ec04d811d0b82 0x2c45287f7116e 0x1c61a489410b52) (w 0x2f4441b8b9704f1 0xd240c9839f06c6 0xa34104409b9e8a 0x47c1288227049e)) (q (w 0xd8441b8689032a 0xc4c08b853b191a 0x119c68b8a690a0e 0x22943fb88b70ab2) (w 0x9147a281cd0692 0xf3c0d88f208297 0x26c0cb814b1166 0x213c7a2824501ae)))) (q (q (q (w 0x21ec1a4894100e2 0x16a40058865116e 0x19943fb803680e3 0x26e3fb80f0806f) (w 0x1c9c00182c91b11 0x1bec5e882710ea6 0x10943a887f10e26 0x2bc463685d9039a)) (q (w 0x1e5464985531e42 0x213c04d88b3079e 0x21ec0968071006e 0x229443287f7116e) (w 0xde45a85a90016 0x14f44598467048d 0x170c452407190ca 0x263a04dc5a90016))) (q (q (w 0x116c6368e0d0aa2 0x7ec16089ae8297 0x2eac1a184b90046 0x10ec28a83dd175e) (w 0x302c7a18763084a 0x61c074416f878e 0x52c0b781970332 0x70417d8145078e)) (q (w 0x213c29d87f708ce 0x1f1c43d88b70136 0x225c2d4800b114a 0x1c4c6f281ac8137) (w 0x1764061842500f2 0x154c7908af118da 0x22cc1e787951926 0x1f1c10980710136)))))) (q (q (q (q (q (w 0x2c452803709ce 0x225c45a88650b52 0x19bc030887b116e 0x1861968600806f) (w 0xbc2038c0970029 0x9f47024079817a 0x30e15487a28137 0x4740bb811f1ce5)) (q (w 0x36c0fa87a281d3 0xcdc1c281ab0756 0x52e23d8036828b 0x139c1c2853b05b5) (w 0xdc365866f0296 0x5be0da899c8297 0xdc15c86cb141d 0x3b6c759401b8036))) (q (q (w 0x202c00f819700ce 0x70417d81bb0182 0x168c74d8cef1dee 0xae4365813b0016) (w 0xa240a583970d52 0x226200fc0370036 0x2be424a81f3168a 0x1fbc33382cf046a)) (q (w 0x132c23482308333 0x7dc4f18bbb0786 0x6644258101152e 0x225c3e183e90b52) (w 0x7c439889b112a 0x6c144814b0d52 0x7c4428401b806e 0xa0c09b401f9b92)))) (q (q (q (w 0x150c6cd403799a2 0xb0c376873f0326 0x52e1228f450056 0x5c20ccc1690b95) (w 0x15c42b783c70c9e 0x6b62ea817185f6 0x7400980190211 0x29a41e38dae8027)) (q (w 0x80c04c82968033 0x388c08485fb054a 0x760b4809f0f46 0x1a4a04cc31f0191) (w 0xcfc0d640c98562 0x2841a68006835b 0xbba0d8c875127a 0x70e79683f50c9a))) (q (q (w 0x14a0e4c2530f8d 0x834257811d0a6a 0x29820e9c2bb0aae 0x47c0aa41d583aa) (w 0x7ae0f8884e83b7 0x14ec646803d0851 0xd840d38e630282 0x2a4c4e8850701ee)) (q (w 0x7ac7a281cd0032 0x18c02580130692 0x2f6c25781f314e2 0x9dc3de403d8036) (w 0x12bc01e87c70f9a 0x12ec00d855917b6 0x12bc4798536807b 0x28fc18f8a6880c7))))) (q (q (q (q (w 0x16ac0ea41eb909e 0xc3c13f88b3079e 0xd241618f45048a 0xca42698d4e83ab) (w 0x2dc6be859911e6 0x7540f584af00c6 0x17cc331803d0692 0xf625d801b0096)) (q (w 0x2f6c25783490a1d 0x23cc21c40638036 0xbb400840b7895e 0x3272008c01b007a) (w 0x18dc502844f0bc2 0xc141b08bb5173a 0x68c0f989490586 0x4c354855717b6))) (q (q (w 0xf600d85f30cc6 0x219401e855510cd 0x20e442740118022 0x7de02581f0807b) (w 0xe2408f8227011d 0x23cc6fc8d75021e 0x43e2f9804b095e 0x43c3e28e0b0809)) (q (w 0x144429781f703d6 0xd2400d801305da 0x2c0318eb883d7 0x20da031c8a50392) (w 0x16ac16e841b1b36 0x37c00584991b3a 0xbf41618f4501ae 0x7ac668852f03aa)))) (q (q (q (w 0x18c176851103ee 0x18e008801b0692 0x40c6cd86e1054d 0x12cc4cb83d10792) (w 0x252422d82c31c32 0x25dc5ed83a707c6 0x21ac42e85ab10ce 0x3cfc28888630932)) (q (w 0x6c008806310ca 0x55c086811e8023 0x13cc00a406382a2 0x35e2f986cb0472) (w 0x1524341851b0c31 0x12042ea85110d3e 0x12c2398bc10c3a 0x6c15c86cb0be6))) (q (q (w 0xf1c47340118022 0xbec2b785730baa 0x93a06fc5570382 0xbec0d18ba3129a) (w 0x4362ab84ff0382 0x9a20abc04b0026 0x28c1d141d585a2 0x10943a88de917a2)) (q (w 0x28e0ce8cd1090a 0x6a404382ad0161 0x28e24580a283d7 0x1e8a06fc2bb01bd) (w 0x198c2ab84ff0346 0x68c323841c83ef 0x14ec06181fb8cc6 0x79c24180488407))))))) (q (q (q (q (q (q (w 0x1fd44e28a13093a 0x14443e485ab079e 0x39f450285a48093 0x187c14c82af054a) (w 0x117c19d8a910baa 0x152c47284810a36 0x3344354819d0f5e 0x14445ca804b0be6)) (q (w 0x15e4101804883cf 0x2e5406f8cd10976 0x12625d81e70a22 0x144406f86e310cd) (w 0x6c00880130092 0x44025810c8093 0x436009801b0cc6 0x35dc1a9877903b9))) (q (q (w 0x79e02585f31afa 0x12c1528353009d 0x7a40b286148407 0x80c3f8824f013e) (w 0xfec62180670332 0x1aa407781e707c6 0xfd400a41658096 0x178c0c084d71a8a)) (q (w 0x22c0f2826f19c6 0x16443bc8169055e 0x139c29d81fb0f46 0x19bc08688b302ca) (w 0x4c00d86630022 0x278412f40498092 0x4406f82d9021b 0x59602485110036)))) (q (q (q (w 0x2c66884030ac9 0x9246288db107a2 0x440b2851101be 0x17a06fc01b0092) (w 0xb644278a210a36 0x12c06f88a50392 0x126008801b0092 0x4402480130289)) (q (w 0x12c4c580d68023 0x12615c86cb0be6 0x63403a812711dd 0xa4c37340d787f6) (w 0x37e01580e303fe 0x37a071c0471add 0x160a581d1000a 0x6345498d6f1575))) (q (q (w 0x17cc05b40df83e6 0x34e205bc01b0096 0x89c2cc88f10072 0x242c1948141032a) (w 0xd8461081a70386 0x1aa4096811703fe 0x17cc1228f450026 0x2dc42586630096)) (q (w 0x6c024801110c2 0x8ac1598ec48283 0xd9c1b182990e46 0x6747358dcf0326) (w 0x73401581410f86 0x212c1a48f45048a 0x22740248861016e 0x12c008889710e6))))) (q (q (q (q (w 0x3fc76e40498036 0x64c1b083c10652 0x6745038349073e 0x16643e1889907c6) (w 0x43c4308bdb1afa 0x198c00989fd095e 0x17cc44b8873113a 0x12444a801b0096)) (q (w 0x1412240b78022 0x227400d85791e8a 0x212c0248895112e 0x2182002c011016e) (w 0x4c09680050706 0x3afc75440058022 0x146c06c80d31526 0x17c05f81011c66))) (q (q (w 0x212c16180050f86 0x15e40248895016e 0x6c025801110e6 0x2741118296800b) (w 0x1074194859910f2 0x3bc2ff83530726 0x93a024c6630186 0x68c25481110b42)) (q (w 0xbc40ee81e902d2 0x7ea04ec0ef018a 0xfec04e87791842 0x198c00280ef03ce) (w 0x4435480130036 0x184403d81ea813b 0x1bc673826f0f4a 0x740f2808b0ef2)))) (q (q (q (w 0x7ec5a38227049e 0x7dc48585950b22 0x2743e184e71842 0x17cc44b86a90cde) (w 0x4c00d8663000a 0x89c0bf401d8022 0x12bc6ba838912d6 0x54204ec04b059e)) (q (w 0x1240d381e70666 0x146c65e404981de 0x17c2688dc71996 0x1f0c0ce81011e5e) (w 0x227433784e30092 0x7444a804b10e6 0x6c002809d1096 0x12600888970026))) (q (q (w 0x120444b8c4100bd 0x1f0c0dd8bc1032e 0x12443082890572 0x212c00e88950096) (w 0x4c00d8005013a 0xa7451540058022 0xa243de40118a22 0x3c74353401d908a)) (q (w 0x336a024c5111b0e 0x334436e8af501f2 0x9140ff8f4480bf 0x2de0cd8cfe813b) (w 0x3d92061c2b31525 0x6cc69c40f980b2 0x279c6c88420821f 0x39c076877c8283)))))) (q (q (q (q (q (w 0x105c1f184f4828b 0x3a520a5c067023e 0x3a4c1cf83a306e6 0x39c2d041659a02) (w 0x5fe12784a90222 0x1c3c7b382df058d 0xa42928c1f043a 0x1034155419580d6)) (q (w 0x4aa0ccc54d0906 0x21b408f41bb86fa 0x70e02584af0b5a 0xd7404b84e90029) (w 0x6cc15e810f015e 0x120c2a087b30072 0x12ec5248481091a 0x11e2087c00511aa))) (q (q (w 0x15342a5848d0906 0x228c3e9810f03a3 0x43e668800511aa 0xa6c595862b0abd) (w 0x1ba41e883cf0746 0xff458a8e930682 0x109413681651a02 0x5962a788e516f6)) (q (w 0x5320f3c0ed0ab5 0xda410341e9823a 0x1fb44fd817e83ef 0x1e7c01c82bd03d6) (w 0x5020bfc013034e 0x334450984b50c52 0xa4461a41eb8a4a 0x47c08b8c8d02be)))) (q (q (q (w 0x7ac06882330072 0x174021831b02fe 0x23945bd8cd1183e 0x150424085250a36) (w 0x2e54524848d034e 0x156a0f5ca490a82 0x1ef41938e17010a 0x1740fb81a90086)) (q (w 0x120424685410f26 0x149428d84bb02ca 0x307c3a5870f183a 0x4c4728cd10f9a) (w 0x15040908206810b 0x6ac0e287bd1492 0x307404287bf0572 0x14940f587cd09ce))) (q (q (w 0x239466884bb0cde 0x3bc40e84085821e 0x2166688005010a 0x5965e9807f0abd) (w 0x64e3428a070326 0x64a038c071015d 0x2be292889d19a2 0x23f405d83450c11)) (q (w 0xd546bf87011286 0x371c3428a4d084a 0x218415c81c51096 0x149428f81a7015e) (w 0x2be3e1889d19a2 0x53205dc89d0325 0xd844fa80c902e6 0x20c05d886111c2))))) (q (q (q (q (w 0xe40d982bd0162 0x120424684830f4a 0x2143e180af0a9a 0x2922042ccd1021e) (w 0xcec54740af8906 0x3ce44d68509096e 0x1425d88d5015e 0x1b447280dd19a2)) (q (w 0x39940ca40af80d6 0x239466884bb1a7a 0x66205dc0dd027a 0x1ac05780bb1de2) (w 0x374472813d00da 0x10d401b40af800a 0x7144258f431222 0x21845c18c1f0572))) (q (q (w 0x227412b8dc700de 0x2bc00288a310e6 0x6a469c807080df 0x4b4273806e80e3) (w 0x228a037c0850cde 0x21cc44e800504ae 0x7142c9884a8177 0xaf405d8861036e)) (q (w 0x2ec42a584830f4a 0x2274439806f0a9a 0x1404280af1146 0x1a14171814080df) (w 0x512042c51f0a4a 0x2be0a581e90376 0x2ee06882110289 0x6440af811f0466)))) (q (q (q (w 0x2bc42d820706c2 0x146c46a84bb022e 0x2ea057c0050fa6 0x9fc42d40bb91aa) (w 0x12ec05d81e90193 0x143e9803911aa 0x222c23381f0821f 0x67c3d9810f1d0e)) (q (w 0x43e0028543032e 0x8cc0e680d1142d 0x105c23380670182 0x2bc1718463118e) (w 0x151408788710572 0x143e981970a86 0x2e941568058815f 0x24409580fb00ca))) (q (q (w 0x45c0f4814501ae 0x52032c0130072 0xaf469c80710922 0x1ecc03280c880e3) (w 0x23540cb84bb033e 0x330a032c0050fa6 0xe40dc814d0106 0x123424187b30176)) (q (w 0x21c428885490902 0x143e980af00ca 0xb5c0744065832e 0x2be336812b0632) (w 0x3b476780430ab5 0x10e00980d101ce 0x2ee0378a2300c9 0x32600980e703cd)))))))) (q (q (q (q (q (q (q (w 0x35e1b782810d69 0x137a074c14b03d1 0x57c1f180cf0c8a 0x19c08f84170952) (w 0x3a44228233022e 0x33e0cb851b0a8a 0x12340bf82b91059 0x10c06785490902)) (q (w 0x1945fa81971cca 0xf243a78b14819f 0x2141718121076a 0x532042c36f17ea) (w 0x45c0c8815f023e 0x12ec28d820706c2 0x10e5fa8043032e 0x81c0d087070241))) (q (q (w 0x12ec0218549091a 0x2e54067806517ea 0x10e05d806f0a22 0x36c0fa81290761) (w 0x19b41be83ab019f 0x36e3df81970f7a 0x33442a28085040d 0x13e2042cbf50f9a)) (q (w 0x1c1437e873102b2 0x3c2c24684870342 0x301c06d80850a92 0x1f342888ae117ea) (w 0x12ec03280bb0086 0x2ba021ccd100de 0xb436a406586fa 0x362418986f30972)))) (q (q (q (w 0x2b841618cd1064a 0x1ecc2b3885a810b 0x96423640bb90e2 0x2fd43fd89a31426) (w 0x1473280bb0a22 0x1bc0cd819d032e 0x2ee0218cd101ba 0x2b8425c8a13029d)) (q (w 0x964074c51119a2 0x2ec4768a39014a 0x2182021c04301ba 0x38c0f440bb86fa) (w 0x2e9401c8087055a 0x4c0cb819f0f4a 0x65c08e80af0176 0x12c06f85048177))) (q (q (w 0x2b4420b889b00ce 0x1f6c2168a4d1236 0x24ac43085130a16 0x65c2a385431e16) (w 0x144518873113a 0x228c1b4809c81bf 0x113c060409d800a 0x19c2338ad501c7)) (q (w 0x175c20c88990572 0xd5419f89430856 0x26444f387dd149a 0x22742a2851f0d0a) (w 0x1f0c4308bf510e6 0x13a4398410f8026 0x68401c80710e0a 0x152424684870f4a))))) (q (q (q (q (w 0x37c5fa809d021e 0x65c3e180bb1096 0x228c439889d00de 0x1d7a04ec0050086) (w 0xb420b82b300d6 0x1c8c35784650e2e 0x246c30b87db047e 0x35c342850b149a)) (q (w 0x22742a385431e16 0xb0c00288a310e6 0x1e9415881c51096 0x65c0ce88610336) (w 0x1b409a81b08177 0x250c21585d70832 0x279c3ee8a4d06aa 0x22742a2851f0d0a))) (q (q (w 0xac40e2884b10e6 0x674430819b0f4a 0x228c05d8bf5032e 0xac405d882d000a) (w 0x6740cd88610f4a 0x1402188a3013a 0x8a2021c06f032e 0x3ec064406f8f9e)) (q (w 0x276336805303d2 0x47c06484a90959 0x2bc04e838d00ee 0x140d38117063e) (w 0x153a05dc0430b46 0xe5c05d854b01aa 0x7c475d40bb99a2 0x2ee02185a30176)))) (q (q (q (w 0x19b471e81d31c39 0x32c22985708193 0x2b5406ac5e1089e 0x19a42ab81a3120e) (w 0x278475988450572 0x19206bc0130b46 0x35c08e80c9036a 0xcc11540df8086)) (q (w 0xae4257808f021f 0x1ef41be8ef70256 0x168c05d80df0f7e 0x51c2cb40bb8086) (w 0x45c00f809d00fa 0x32200fc1970b46 0x7c06b811d00ca 0x7e05d81970086))) (q (q (w 0x7c43df890701b5 0x3bdc75d85571806 0x168c05d801f0f7a 0x103a00fc0130086) (w 0x1140148b6f093a 0x6746688137027a 0x7c06e84bb0086 0x168c04c89e08053)) (q (w 0x11600f80dd0086 0x38f470e84af0789 0x38a032c0130b46 0x80474d83b10572) (w 0x19c0328053095e 0x168c09b813d01ee 0x4fc71e405381ba 0xae40e240658b46)))))) (q (q (q (q (q (w 0x19b4029819700ca 0x10c00f8029008a 0x12ec46a827e803f 0xa6511801f000a) (w 0x17c38885ab1ba1 0x67466d891101fa 0x7c021802901ba 0xeac1b080848053)) (q (w 0x155c28881a3120e 0x277c33481b50572 0x12ec76a88710fa6 0x93a022c013000a) (w 0x1a41b0856d1b26 0x21419f85d50172 0x14444c889e7034e 0x38742ab86690346))) (q (q (w 0x168c25d87bf1c7a 0x10c00f8029008a 0x27b404240538026 0x3bdc0da85111322) (w 0x78c2b8405f8572 0x6ac28d806918aa 0x139c75d85ab0646 0xcfc2ea8361086e)) (q (w 0x2e544c889e7010a 0x14c15c805f0a22 0x168c25d866f008a 0xa400f8cd10086) (w 0x29407440298026 0x297c12c80dd008b 0x7c01488ed0586 0xa615c83aa803f)))) (q (q (q (w 0x1f0c439889d04ad 0x14451866903a6 0xae4087850480a7 0x12bc106805310c2) (w 0x3440b540538aae 0x7340f1893d02ee 0x2e8c0e3817880bf 0x125c1fb805f0ae6)) (q (w 0x1c9c27381bd0c66 0xc846c98161086e 0x3540d5824f06ee 0xd5443082b9120e) (w 0x19bc3428a4d043e 0x144518873113a 0x226c33485570346 0x14c42580130586))) (q (q (w 0x2d1c2d485ab1136 0x7e02185a3003e 0x25c4ca85391c49 0x4c0d481290922) (w 0x94416a85be8087 0x76a029c319062a 0x69c08b84e1098e 0x21c711821480bf)) (q (w 0x39d2032c0130106 0x131c08f8069834e 0x1a601c8068810b 0x1c204bcbb70215) (w 0x119c46240998352 0x2e600981c2813b 0x1e943e18deb00d1 0x1a625d819f033a))))) (q (q (q (q (w 0x10ba05dc3af1731 0x3c9c20b40c9846e 0xf9c2f186250926 0x3a8c4a180150906) (w 0xd841b383630152 0x9443638873113a 0x169c226889881ab 0x191c2f180d50c4a)) (q (w 0x3a8c35f80150c6e 0xabc68583610152 0x32418f8c2105c2 0x142c28982f30cbe) (w 0x144445186c700d2 0x37ac63d40a98026 0x12ec48c88a30152 0x2a628887e505e6))) (q (q (w 0x8041278251138d 0xd8418c831505aa 0x35600986851cd6 0x4c1b080531d25) (w 0x4a406a8c1d073e 0xd2432f80b31096 0x21cc44e850b0a26 0x37ac04240538a22)) (q (w 0x246403480530f86 0x14443f284bb0152 0x113c51b857080a7 0x12f2042c2af0bc2) (w 0x422054c013174a 0x225a059cc9503de 0x3d435b40d580a6 0x116422883db056e)))) (q (q (q (w 0x177c24980891892 0x35e02181a9002a 0x124c04488870631 0x35c00a838705ae) (w 0x6a4094865f001a 0x3e419340d78086 0x4c0d484a70a66 0xf845ae80a881b7)) (q (w 0x124c044807b1892 0x36c00a807101ae 0x3415e81a90086 0x10e09482f30cbe) (w 0x1ea2030c3d100c1 0x1f1c1cb80430cba 0x91442740438d52 0x141c69f804301af))) (q (q (w 0x34fc06480d68087 0x14c06a8043117a 0x69c08b85b68087 0x10e029804309c2) (w 0x22ea06ac3690199 0x2192021c0530086 0x35e43080538a22 0x35a06dc01302f9)) (q (w 0x10e009804302fa 0x2ae1d981430155 0x24bc5d282f50151 0x37e009865f05fa) (w 0x228a071c5110f85 0x4c56f40e98a22 0x3e60d581c481eb 0x10e02187e51175))))))) (q (q (q (q (q (q (w 0x43e03382bf0d55 0x33e33680cf01f1 0x371c60e40f990b2 0xd141a687250a96) (w 0x62427d412b90ea 0x212460684d700f6 0x4c3d883770356 0x4fe355813c826b)) (q (w 0x4aa087c10f0279 0x10c4668e15111a 0x4c09288d911a2 0x4ae0d58028824b) (w 0x178c1d4822504dd 0x2fc409a82bf0926 0xe041bb8059010e 0x4940cd87b10256))) (q (q (w 0xcfc0d582b909ce 0x4c3e888bb10ea 0x1ec50c80b080b3 0x4c4248c550106) (w 0x6ac15c84e7021e 0x10c3e888bb027e 0x26e4104408780b2 0x1ec0ba80f70076)) (q (w 0x31540b18d450106 0x6ac15c8849002a 0x4c23f804b0cd2 0x31540c583aa8077) (w 0xafc04480ad00f6 0x1ec4273803b0926 0xb0c15c80870336 0x22ec43a833f0356)))) (q (q (q (w 0xee00980590fa2 0x1661a2834d0e45 0x1f4401d80dd1141 0xbb4450403b81f2) (w 0xec45d886f00f7 0xf24210403b8fa2 0x12d425c869f0936 0x21e009824e8107)) (q (w 0x1de2044c01306ed 0x4c48340ad8026 0x3e60098ad48163 0x1e8a087c0131749) (w 0x4c61441258026 0x4d60098c548257 0x164209ec013050d 0x4c170413f8026))) (q (q (w 0x50e009846e8283 0x3c20a2c01307c9 0x4c11340f18026 0x53e009816c8297) (w 0x24fa009c0130301 0x12a40af84df0766 0x258c08f4159822e 0x191432181170466)) (q (w 0x3441088dec82c3 0x39c08f416b91a2 0x5ba073c15502a2 0x39c088834f023e) (w 0x47c5ef815882a3 0x22840b5823302c2 0x233401d86850ce2 0xd8474641558086))))) (q (q (q (q (w 0x1a1415c81b502aa 0x5420aac0430076 0x23620a8c03b036a 0xec15c81551916) (w 0x10c4cd415590de 0x2aa0b5c8d902aa 0x1c40328295008e 0xe2c29d86890296)) (q (w 0x45c29d8159023e 0x19940aa8043034e 0x11e45d803b02d6 0x13a038c15110dd) (w 0x13e0a48ded031a 0x5d40c7808d1091 0x68c05880870fb2 0x16840af8b690c9e))) (q (q (w 0x47c03b80390952 0x13c0da8669029a 0x12c038886f0572 0xec08b803b008e) (w 0x13c51188d8809f 0x99405340719142 0xe478788c504d6 0x27243d880651b92)) (q (w 0x52c043852f01a2 0x1c429d868903f6 0x13c0258043034e 0xec45080471176) (w 0x37240f888c48073 0xec08b8038808f 0xee1b483128073 0x284a027c0cf109d)))) (q (q (q (w 0x296443840659a7e 0x19445940719146 0x99c4254065912e 0x164052805c814f) (w 0x217443080dd0f76 0x1a143388e1510d6 0x3432f8dff10d2 0x15c4228891e80b3)) (q (w 0xabc2f0844f0182 0x211406f805d8482 0x37fc43882f300b2 0x1efc432800d0cbe) (w 0x219a02cc65f1bfe 0x28a443040ab81b6 0x16405580db0f7e 0x16403280390086))) (q (q (w 0xa1202cc0390086 0x2952055c2f30432 0x1efc43080dd1436 0x164363865f0156) (w 0x1c202cc0390086 0x1c61cb83491322 0x1f4c3e18a230f8d 0xf4425407180e2)) (q (w 0x1640218070807b 0x1b745e88e6a80e3 0x227456d824501a6 0x502055c19d1e86) (w 0xf417680ab04a2 0x1c436380c919a2 0x19201ec03900b2 0x1c4021803d0b3e)))))) (q (q (q (q (q (w 0xd24487403d8072 0xf43e1859f0f92 0xe4021805900e2 0x1e6a01cc03900be) (w 0x38ac2128f670dca 0xf60ce8ccb0a42 0x19ac257804b0bd9 0x22bc01f87d08087)) (q (w 0xeaa01fc8a10072 0x80402cc1ab0162 0xdf407b82b9062a 0x1f4401f810110b2) (w 0xfe01c88af10de 0x109430d8adb1c25 0x1a1455886710a26 0x1ec45d405f833a))) (q (q (w 0x18201fc7d1007e 0x25ec59182eb04b6 0x4aa030c34914ae 0x110c2814065895e) (w 0x2e4439c80e680e3 0x322c46c88a109c6 0xfc01c88af035e 0x27201fc86f0572)) (q (w 0x228401f80471b92 0x12843e9403f9176 0x1284433404790e2 0x1284430407b8f92) (w 0x18f4581409d8f86 0x32602d87c48157 0x8f2031c1a700c5 0x1c8a067c4e50b62)))) (q (q (q (w 0x34c36b803d06b2 0x3d0c63885f501b2 0x6741a482c311ea 0x33e067884a807b) (w 0x1ef427285b10f91 0x4ae068806281bf 0x1e0c6e48d9b0091 0x1264161841f1b0a)) (q (w 0x29c3e140498692 0x3743428060814f 0x54601c88948283 0x218c0aac4e508d5) (w 0x50401f8039025a 0x14f4453415f82a2 0x22a40af88b10b3e 0xfc01c8151001a))) (q (q (w 0xcd42c18d6a82a3 0x36c01f415f8a46 0x4b41798a0281b7 0x21820b5c039007e) (w 0x4b40aa40db81b6 0x21a20b6c03f0072 0x211401f800d150a 0x5ce06d816d02a2)) (q (w 0x5cc3308a1b1571 0x37424c803f02da 0x12d20b6c15101b6 0x3740b686cd00a6) (w 0x54401f80db0932 0xfa401e8a0880a7 0x334446788d5117a 0x148c218805e807b))))) (q (q (q (q (w 0x34697885280bf 0x5b601f815100a6 0xc442a805f109d 0x5b4029815119a2) (w 0x674697884e8063 0xc60a880530062 0x34018803d10b5 0xfc0b586c700a6)) (q (w 0x374030403182a2 0xbf40968039019e 0x1a14029803f0062 0xc410788bc8063) (w 0x14c01f816b0d8e 0xf613e85888063 0x29a029c905007d 0x14c06d88a31e12))) (q (q (w 0xfc01c80310192 0xc457b80c880a7 0x3b8c35d405f8072 0x1b1c01c80310192) (w 0xfc32d842f0c6e 0x40c0828ecc80c3 0x324030851b00be 0x24142cf8899014e)) (q (w 0x14c04e80390692 0xc40e4803f0062 0x12429740538072 0xfc0068047119e) (w 0x3245c8851119a2 0x17e02980390062 0x144424c89c500f5 0x3402488be80c3)))) (q (q (q (w 0x3242888cd1007e 0x14bc4e280390062 0xfc02f859f00c2 0xc406485110932) (w 0x11a024c0530072 0xfc03d859f14fe 0x14c01c80310192 0x11c2ac8060808f)) (q (w 0x32401f818507d2 0x11e02980390062 0x1a1446780ab0509 0x343e588530d46) (w 0xfc17980490a22 0xc402980470692 0x5c087831880bf 0x15c42b681e30c9e))) (q (q (w 0x29a475083c70baa 0x17432a83490a22 0x216c33082f3001a 0x32402f83e914fe) (w 0x14c02380390062 0x29fc463803f0092 0x37c064805f07d2 0xe402980310092)) (q (w 0x2c0c4284017807e 0x5c142859f0c7a 0xfc179804901be 0xd246db80390062) (w 0xc40e48053008e 0x57405f40178072 0x1c8c74180c28063 0xacc37f403999a2))))))))) (q (q (q (q (q (q (q (q (w 0xcac28f88fd02b6 0x33443468f0b06da 0xb9c06989bb0056 0x1ac20b403f8586) (w 0x42c1a8404787da 0xd3401c40038006 0x75a01cc875014a 0x39c420a40038006)) (q (w 0xf62024c1f90eaa 0xc3417340538e8e 0x14e098805280bb 0x7f447081cb1245) (w 0x694244841280bf 0x2cc449140618856 0x15fc0c18ad11286 0xfa42d483ef1942))) (q (q (w 0x45203dc0170142 0x12431887dd1b36 0x36428e821b0a2e 0x15fc03d8755084a) (w 0xfa42d483ef1942 0x22a2024c0171776 0x27600b88b5003e 0x5c44b801f1129)) (q (w 0x213c00f884c8157 0x32609d88b08187 0x1445e801f1161 0x1442d40cf802e) (w 0x834327833081b7 0xae4282822b0066 0x228a019c4af0096 0xd4444440df800a)))) (q (q (q (w 0x41623085ee8207 0x2ac06e80451471 0xf4c01c4045949a 0xa2a085c0170b56) (w 0x68c04385df1b26 0x155c04283610102 0x8c45989d1026a 0x29401c810b1d06)) (q (w 0x2ac06e83390142 0x2294432866909ce 0x87c1aa8045116e 0x5c342866f149a) (w 0x30c04e804b19a2 0x284c0414023802e 0x374288818317ea 0x217201cc6850156))) (q (q (w 0x12bc01982c10176 0xef444188770c66 0xe634280390776 0x158c1f184811bc1) (w 0x34d428c83bf0c4a 0xb043278251055e 0x111c0948b9900ca 0x26dc4c883610baa)) (q (w 0xd2444f836b06ca 0x12bc01986cf10ca 0x21ec45a88a50096 0x1aa433780230072) (w 0x182011c0170d0a 0x14a45bb870700d6 0x48436e8f1700a2 0x34c7648a930206))))) (q (q (q (q (w 0x38cc1aa88b701b2 0xc405f8a4d0202 0xd4c02c40318d0a 0xd8407b80710b36) (w 0x6ac47081030bce 0x12c2918db30572 0xc4429884f108a 0x334401184bb0d52)) (q (w 0x60c050805e8063 0x225c572889a8067 0xae41be80590402 0x21944a489148073) (w 0x162022c2fd10d2 0x22da028c37d04e2 0xe202cc5c71b66 0xbf4028803301ba))) (q (q (w 0x8c02c80450572 0x95c44b40318062 0x5046748397061e 0x21c2011c0230062) (w 0x7c0644031800a 0x5c00288bd002e 0x2aa01cc0230067 0x1445e404585da)) (q (w 0xe400b804500a3 0x29f445140398046 0x8c00b8005117a 0x7c43140238072) (w 0xfe1a2803e8073 0x452022c2c31485 0x154c1e586330946 0x1141a882790362)))) (q (q (q (w 0x9ec526868519be 0x17e00b82c30b52 0x121c2a383bf13cd 0x4cc01689370832) (w 0x11401b805f0566 0xb0c2d4827b0e46 0xfc3428cdf149a 0x28b4252403f802e)) (q (w 0xc0c09b80d30dca 0x248c1ab85870a86 0x17245ca8bc70622 0xfc2e284230b8e) (w 0x5c3428cdf0b52 0x246c2be8092807f 0x1d441df8dd713ce 0x105420c83e70912))) (q (q (w 0x4cc0d2802d126e 0x17c38380370566 0x9ec05087250e46 0x337c52682c30b52) (w 0x13c201bc0170d0a 0x2fbc30484470bd2 0x1141a28e370fba 0xfc45b803701ba)) (q (w 0xb0c13d8a4d19be 0xde34280170b52 0x121c2eb80470005 0x238430b8c1d13ce) (w 0x7f436f870f1246 0x39942d487250e46 0xe00b81830142 0x1b7c7b380970271)))))) (q (q (q (q (q (w 0x18bc29587250e46 0x5c2d482c705d2 0xd84493403f9cca 0x17ac29589230c5e) (w 0x16a45c1803f0006 0x2dc01b82b90d0a 0x5c01181830142 0x16242958e048007)) (q (w 0xc1dc8009077a 0x5c2d480a10306 0x8c01b8e650d0a 0xc06e80aa8007) (w 0xc02788a48007 0x5a001c023006e 0xcc00188650072 0xc0a080aa8007))) (q (q (w 0x359403d4003819e 0x4ba004c01707d2 0x46434d8af70bd2 0x35945dd85a90a46) (w 0x12400b8ca107d2 0x35942d4800b0012 0xf62004c01707d2 0x1c44368874500d6)) (q (w 0x13404d40338e16 0x18c463785891602 0x16a40eb82e90c5e 0xde00b83e91aca) (w 0x21d41a8825904f1 0x35945dd8101127a 0xe600b80a107d2 0x18bc637809b0b11)))) (q (q (q (w 0xbc17582e9069a 0x16a4000806d082a 0x5c05083e91aca 0xd34415805c805f) (w 0x85c0178033006e 0x2c1f480a10072 0x2400b8bbb0b52 0x127c5de8230805f)) (q (w 0x29dc57b89e31662 0x16a40808e33071e 0xce00b8bbb07d2 0x127c234803d0461) (w 0x2bdc58089e30c5a 0x5c5dd83e90b52 0x14c6178d98806f 0x364019803701fe))) (q (q (w 0x2c1f48009005e 0xc66880170b52 0x7c3e340038046 0x2600b80030f8a) (w 0xc00483f9002d 0x10c48088f28047 0x12bc1be808f1aea 0x1efc15c804b0f7a)) (q (w 0x12fc0828412805f 0x9c319875f0982 0x1c0728001005a 0xb0c49e80a10e46) (w 0xd5416287170f0a 0x9420940018d0a 0x269c2168461005a 0x3c2c04a85ef0e46))))) (q (q (q (q (w 0x40e7868506aa 0x16ac1aa82c50f0a 0x1f3466886850046 0x1f2c25d802f0096) (w 0x600b80090006 0x187455381ab04c5 0x17cc0a186cb070a 0x12ec3df82b90096)) (q (w 0x1e00480030f96 0x1c3e98a4d0001 0x2425d87cb005e 0x270c3e340018006) (w 0x334410f87bd095e 0x400187cb0096 0x143e940018012 0x600b80030002))) (q (q (w 0x26ec192803b03bd 0xd241b48d2d048a 0x16a41fc8008800f 0x600180170002) (w 0x3baa001c005118d 0x48c08440098a26 0x9612980008047 0x46c08f816f0211)) (q (w 0x3782013c0e70222 0x248a016c42d08c2 0xf3c0168d7f0822 0xd5405587951926) (w 0x22dc6688685149a 0x22d405c884f00a2 0x944598001002e 0x2c1403e899c804b)))) (q (q (q (w 0x2016c00101ce 0x12bc6c6402f822e 0x87c44f884d06c2 0xce454800119a2) (w 0x1a013c0270001 0x74c4278051025a 0x412988b50cd2 0x3e201bc017004a)) (q (w 0x68c15c80b1010a 0x22d433485570576 0xdc432802504a6 0x400780258002) (w 0x4096873e801f 0xb0c17382e50056 0xd8419f80288057 0x148c470802b035e))) (q (q (w 0x6d401340298002 0xae0bd884c804f 0xde68c8b9110c1 0x12640f889c508ad) (w 0xdc45180e910e2 0xe600b82fd000a 0x22c4019c03310c5 0x15e400780050072)) (q (w 0x3c00f804b002e 0x36c201cc0170af2 0x1445188b10256 0x5c33784e30002) (w 0x243201dc579001e 0x36cc0148f0b101e 0xd54526800f0a46 0x3b4484403d8d0a))))))) (q (q (q (q (q (q (w 0xf401fc0e700c6 0x138c0008039035e 0xec2bc80170cde 0xfe01f80008073) (w 0x15e4007801f0071 0x7c44ef4039802e 0x21c4458800b0b46 0x10e00b80051146)) (q (w 0x2114022ca231095 0x3c29180390b1a 0x15e400780430af2 0x15e400780430066) (w 0x4342ac83228067 0x33442c680591096 0xec29180170072 0x238a01dc579001e))) (q (q (w 0x29fc2918db11b02 0xcc01d802a8087 0x3c00f80390002 0x1ba007c0170af2) (w 0x29341e6402b86c2 0x5c6d98869108a 0x1c5c65087308067 0xfa42f4857f098a)) (q (w 0x214c42a8eb31236 0x334400b85230052 0x11d44514029801e 0xcc68c80448073) (w 0x6c01c800104a6 0xce00b800f0cde 0x2c7598d510079 0x5c29180290932)))) (q (q (q (w 0xe40198253001e 0x3c00d80010cde 0x19bc01c4029802e 0x6e00b800f0036) (w 0x3c55e80431135 0x6c01482fd002e 0xfa00dc00104a6 0x6c33781a709c6)) (q (w 0x7c00dc0170002 0x1c427401f802e 0x6c25d8001025a 0x7c028801f10ca) (w 0x9c0004007802e 0xac1d540278036 0x21d4174833f039a 0x40d782c3020e))) (q (q (w 0x3c2c2d9882c8053 0x5840ac851b1236 0xae4014811f0292 0x9c45b802f112e) (w 0x334413d8a4d035e 0x941618001001e 0x942d4801b0976 0x14400d84bb002e)) (q (w 0x1e0038017003e 0x1e003801f109d 0x3ec29b8ac30451 0x4740f4810712a6) (w 0x400d8007034e 0x6c0a38000801f 0xabc0074017800e 0x2bc016810f002e))))) (q (q (q (q (w 0x4003811d034e 0x600d84bb003e 0x1f12003c3f5051d 0x3c2007c0010546) (w 0x162c2b740178002 0x39f200dc33f0baa 0x67440b8a5102ca 0x7e3428cd106d2)) (q (w 0x404668815f06e1 0xc24068871a804b 0x8ac03381f31902 0xbec23382b90182) (w 0x9e00081010382 0x3bca012c0590049 0x142c38e84110b52 0x134446d80590012))) (q (q (w 0x148c6d984410a96 0x4f402a40098d0a 0xa607d822b045e 0x16e2015c1ad13cd) (w 0x62016c10900fa 0x1f4c07189e70036 0x70417d80170f86 0xe2a00cc00108ce)) (q (w 0xb403b80c1057a 0x1f4428881e102ae 0x6400286651142 0x3c0e082fb08ce) (w 0xac4c8400f8002 0x3bc05940198002 0xc7c4e4879d0b2a 0x2b3a00dc001022e)))) (q (q (q (w 0x218406b802b8056 0x1a5a017c0010d0a 0x304115833f00ae 0x38c3df82b91322) (w 0x119c0e082fb002e 0xa243e940338002 0x1401980010062 0xa244374031801e)) (q (w 0x3c01880338fa2 0x34643e9400f8002 0x3c00280170f7a 0x44c07781528063) (w 0x202c0ab802d00ee 0x70423381e109c6 0x3c25d87d105f6 0xba016c0010062))) (q (q (w 0x12ec79f85a30382 0x4144800510e2 0x1f0c5c887d2805f 0x740078005005e) (w 0xb40198001005a 0x1024451400f8002 0x399400f401d800a 0x1ebc3108a82803f)) (q (w 0x7400f88d501d2 0x760ce80050ab2 0x212c06d831f0031 0x7040078cd1003a) (w 0xa7a00ec00108ce 0x31c0518af50e5a 0x14442a5854f0a4a 0xe7c5c4825501fa)))))) (q (q (q (q (q (w 0x39944b88b7b09b6 0x1e200fc19d06d2 0x30402b8001066e 0x70423382b90456) (w 0x1444016c8610002 0x1a14015402f803a 0x704233802f0002 0xae000801d005a)) (q (w 0xbc42c580d10021 0xcdc00082fb0382 0xb401588710002 0x422008c01d000a) (w 0x419b880d09de 0xae411580c100ae 0x417d81c108ce 0x1e940cd8f28803b))) (q (q (w 0xb65bd88808057 0xcfc00089dd02e1 0x434281c11322 0xc62c58a1c805f) (w 0x1f94233802f1141 0x40d48144805f 0x6a40c383988067 0x146c4e487b10066)) (q (w 0x22843d7854b0902 0x67401788d90fca 0xbe00e886f0002 0xc600082fb0061) (w 0xb65fa8dc70059 0x3e008802f001d 0x1a140e08c070061 0x4071800f0b76)))) (q (q (q (w 0x167c3e94011802e 0x4600780170022 0xbe000831d03a9 0x424079803507bd) (w 0xbc0a5814f0182 0x40e082fb0b2a 0x1392019c5bb0063 0x70440584330062)) (q (w 0x1b3432f8a028063 0xc201ac0011126 0x4007812d0b76 0x4169400f8022) (w 0xc600082f08023 0xbe201cc00101c1 0x417d403b8002 0xfe00082ce807b))) (q (q (w 0xd1a021c00112b5 0x42ae40458002 0x12600082ca808f 0x109a025c0010159) (w 0x40b3404d8002 0x14e0008560809f 0x6fa02ac0010b29 0x419b40578002)) (q (w 0x176000863a80b3 0x1b8a02fc0010d31 0x409240618002 0x196000883e80c7) (w 0x224a035c0010999 0x405e406d8002 0x1c600080ea80df 0x3ba03bc00106b5))))) (q (q (q (q (w 0x407940798002 0x1f600081c080f7 0x772040c0010511 0x404f40838002) (w 0x23e00083b6810b 0x5a2010c0010041 0x424a40938002 0x25e000843c812b)) (q (w 0x10204dc0010189 0x40a740418002 0x27e0008de4813b 0x4a039c00100e5) (w 0x40f240138002 0x3c00b87c68003 0x11a46158018802f 0x24ac3fe807d08ce))) (q (q (w 0x1a1444b88b719a2 0x3c00288bd0976 0x6400e88648033 0x1ff44324019801e) (w 0x7b401386850af6 0x5c00c88a50016 0x3c44b8005117a 0x3c040138864803b)) (q (w 0x22d42d78019114a 0x5c00288bd003a 0xcc45d4019801e 0x27fa00ec00f0032) (w 0x52c1b4822b03e6 0x1f4217802f117a 0x9e00785bb007a 0x2294013803510c9)))) (q (q (q (w 0x6445d85bb003a 0x5e00b812d001e 0x6634584eb0d65 0x7628a850d01a9) (w 0x213a013c07b0211 0x23a2007c00f002e 0x22ba00bc4970db2 0x37c450402f840a)) (q (w 0xd602888ba8067 0xfc02e80710211 0x119c014800f012e 0x3e007809500fa) (w 0x1d40c781630131 0xf60d481270122 0x1e94033892d00fd 0x1540d380b3029a))) (q (q (w 0x1f0c08b8b470086 0x22840078cd1113a 0x3a4a021c861112a 0x157c1d1836b0dd6) (w 0x2f4c3908bcf00fe 0x212a02ec6851b8e 0x225c43080430812 0xcfc03780308087)) (q (w 0x2a41b0839f0126 0x4a403980530632 0x10c3368021007e 0x1792021c861112a) (w 0x5340498221044a 0x179c06881a70062 0x1b3c5288445067e 0x376434f89911246)))))))) (q (q (q (q (q (w 0x399435486850a22 0x10c08b836919a2 0x2d401c4053801e 0x12cc0ec86ef07ae) (w 0x11141058ad1084a 0x2ebc491879514a2 0x38c3428dd90d3e 0x39943e4836912e6)) (q (w 0x10c6688053001e 0xe400d87bc8073 0x3624378870a8037 0x18c424e825b013e) (w 0x12cc25c89bd0496 0x1e540664039879e 0x16ac01c801900a7 0x3c1b488b71166))) (q (q (w 0xe664980528033 0x334400d8019109d 0x17442840198086 0x3994668819d003e) (w 0xda401c401b801e 0x334400d88b3109e 0x3c02180191cca 0x6e19f80568033)) (q (w 0x5343d8806717b1 0x15403c81a70166 0x1f4408b88c5079e 0xcf4084401f801e) (w 0xcfc04d808300aa 0x1f4422480791322 0x3c46285a7119a 0x6445d8043003e)))) (q (q (q (w 0x6743ca8880803f 0x14442a5852500a7 0x6744b988d119a2 0x3c462885906d2) (w 0x10c00c801f1176 0x219c03088648033 0x64021886f001e 0x424008810e8033)) (q (w 0xfc09480550632 0x6400fc0730cda 0x15e03088a68033 0x22bc02188a5001e) (w 0x2241d540198032 0x1f0a021c0590356 0xf4015405d8102 0x42435980d10a36))) (q (q (w 0x24c00883610062 0x6ac02a80430756 0x17434282b900b2 0x10fa015c8970032) (w 0x4240688127002e 0x441b0803100be 0xae402183ab0126 0x139c02c81ab00aa)) (q (w 0x5e00c802b0102 0xe2013c071004d 0x1640d582b916c6 0xac45b887b1166) (w 0x5e00780170032 0x5c45280571129 0x2340654017801e 0xd2c6a1860f002a))))) (q (q (q (q (w 0x42402f809d173e 0x139c12180930022 0x16402180f500aa 0x5c45782b90102) (w 0xf3c03b40118032 0x1f243e585a7002b 0x19f4032800d1bd6 0x3c01d82f30cbe)) (q (w 0x3c4958866802f 0x2a0c49588608033 0xe62d380768057 0x674434886113e2) (w 0x5c00680190056 0x214200cc00f0022 0x8a00fc00f003e 0x9c0268049010a))) (q (q (w 0x8e32f803b00e6 0x64422831f13ed 0x660088023002e 0xfcc21288eb073d) (w 0x154c015c5a70796 0x226444e806906d2 0x334433788611232 0x1444016403d801e)) (q (w 0x3c4608867033a 0xf46688015005b 0x23240294043802e 0xb402185a710d2) (w 0x6428f8525007a 0x44006801719a2 0x214c51f8038802f 0x8c00b801f1096)))) (q (w 0x5e0078011001a 0x24ac28f85250055 0x154c0ce88ab10ee 0x1f141b488a7005e) (w 0x44007866f00b6 0x33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,16845742213),(1,125352782274660),(2,2089081),(3,8523377664984241242311),(4,38387859321727311048785952),(5,66527433515093),(6,2040039),(7,229),(8,16644038742),(9,140200551571589),(10,57181383434325),(11,968379481524543574),(12,7895778474032449986615),(13,3837377681477190844477),(14,2576128491969741796964691324969015),(16,12281454625),(17,16711868599),(18,572010484828921881),(19,1220742),(20,1044939029681045639),(24,12617810068),(25,16644030548),(26,16644030560),(27,864760953953771575),(28,463926293466619972),(29,2040053),(31,1499315),(32,135252212490336),(34,136901815623844),(35,136901949841558),(37,1548462),(38,136901479923860),(39,136901815623813),(40,8456708192),(44,1581245),(48,66527232270421),(49,17114185900),(53,136904768684215),(54,136905708339393),(60,1253525),(64,1581209),(65,15235252372),(66,1351813),(67,12483674284),(71,1116976830160625784),(73,1417381),(77,12617719941),(83,136894835245080),(132,9798992004),(134,1026938374999449654),(135,12819292332),(159,1148544913069760644),(165,1523889),(170,136903560536216),(194,136896043286552),(209,135255434215599),(228,14362083352),(253,140203236507823),(256,12282355879),(286,1121521665903616084),(348,1581233),(377,2040041),(423,9150553418602596302968),(444,100615448461398),(464,1148538315999994006),(490,572010484829167648),(535,17114800372),(548,127001646866525),(599,15503646887),(619,999917878962077846),(640,125352446525527),(693,4685909891720541642777),(710,1040432127760121943),(720,945858736152543379),(890,1107986125593895078),(1093,1144039658134085701),(1153,9408839395470833500310),(1157,1148553160883421371),(1164,8053899348),(1186,1040437629077045414),(1224,8523579452),(1338,869298094457880736),(1374,6752080354657738432599),(1529,55531847475285),(1561,103910023536708),(1620,56631157776469),(1640,67),(1649,1148555359436914878),(1796,1035880696692514838),(1885,1026904286045216792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2715724 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x24c1bc810f008d 0x1bd200fc045009e 0x198400f804b0402 0x218c00c884d007e) (w 0x264200bc011002e 0x213c00e83cf0036 0x225c45b887b0046 0x22d445988a50b4e)) (q (w 0x21940078011001a 0xbcc0364017802e 0x6600880170cbe 0x4400b808102a9) (w 0x5e01b80118032 0x432004c0210011 0x3344004800f0976 0x2af42c688688013))) (q (q (w 0x262918009108a 0x216401083d51141 0x5c008800910de 0x6665488528013) (w 0x148c00c80210a95 0x660538511001a 0x29c00c8ca90309 0x15ac42540198a46)) (q (w 0x6c1ea823c8037 0x4400c84bb033a 0x1394035401b801e 0x64096801b108a) (w 0x5c00884bb05e6 0x3aec00540098012 0x3c04087d10f86 0x22fc25789448017)))) (q (q (q (w 0x226a00bc00f007e 0x148c00b80610b1a 0x3c25d810d157a 0x6ac15c8a74802f) (w 0x9400b885900b2 0x2e00480110016 0x2c04084bb02a9 0x42004c0110012)) (q (w 0x2e00780090a02 0x2c45d800d1c11 0x225c25d81c90202 0x9a008c0110012) (w 0x10402680450052 0x2c45d866105e6 0x260048011109e 0x2400780031189))) (q (q (w 0x169c00a80328007 0x2401a80090006 0xcc03080508007 0x140078009118e) (w 0x12a42d08086800b 0xd3c08480930346 0x23c04d80310106 0x1e445788d90cc6)) (q (w 0xf3c61980090fa2 0xd446289190892 0x3c0048003119a 0xe84003400b800a) (w 0x4c2f184d71206 0x40458ce304de 0x21402580630296 0x14ec09f81fb1216))))) (q (q (w 0x17cc005812d09ce 0x22bc00188cd0cc6 0x6004800511b2 0x23140008bf31231) (w 0x22ec0078003000a 0x244514001800a 0xe000803b085e 0x16000803b085d)) (q (w 0x233c463888b0071 0x240018001001a 0x401d842f001e 0x28009117a) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h78 h79 h92 h100 h106 h112 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4006,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,(R u36 Z1819 36),Z2858⟩,⟨⟨(R Z189 u100 100),Z4088,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1144 21),Z2011,(R Z3104 u92 92)⟩,⟨Z522,Z1355,(R u101 Z2311 101),Z3449⟩,⟨(R u79 Z756 79),(R u79 Z1587 79),Z2610,Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4027 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1027,(R u37 Z1882 37),(R u120 Z2909 120)⟩,⟨⟨Z353,(R Z4121 u106 106),Z353,Z353⟩,Z1213,(R u57 Z2080 57),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1447,Z2387,Z3519⟩,⟨(R (R Z798 u14 14) u15 15),(R (R Z1630 u64 64) u160 160),Z2646,Z3904⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2185,Z3261⟩,⟨Z595,Z1501,Z2437,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4068 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u121 Z3029 121)⟩,⟨(R Z480 u14 14),Z1296,Z2259,Z3327⟩,⟨(R u79 (R u78 Z647 78) 79),Z1553,Z2551,Z3701⟩,⟨Z924,(R (R Z1762 u100 100) u106 106),(R u120 Z2792 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4012,(R u1 Z11 1),(R u1 Z11 1)⟩,Z971,(R u36 Z1828 36),(R u120 Z2892 120)⟩,⟨⟨(R u78 Z288 78),Z4093,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1159 85),(R u36 Z2024 36),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z534 u15 15),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3475⟩,⟨(R u79 Z767 79),Z1592,(R (R Z2618 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4033 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨⟨Z400,Z4126,Z400,Z400⟩,(R u120 Z1217 120),(R u121 Z2106 121),Z3211⟩,⟨(R u79 Z557 79),(R u21 Z1462 21),Z2399,Z3545⟩,⟨(R u79 (R u78 Z805 78) 79),Z1641,(R u36 Z2655 36),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3297⟩,⟨Z606,(R u62 Z1513 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),Z3932⟩⟩,⟨⟨⟨Z146,Z4072,Z146,Z146⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u121 Z3039 121)⟩,⟨Z488,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3415⟩,⟨(R u78 Z654 78),Z1560,(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨Z929,(R u36 Z1773 36),Z2823,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,Z983,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2899 120)⟩,⟨⟨(R u79 Z331 79),Z4101,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1169 85),(R u120 Z2047 120),(R u121 Z3144 121)⟩,⟨Z542,Z1384,(R u62 Z2341 62),Z3495⟩,⟨(R u79 Z773 79),(R u79 Z1598 79),Z2630,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),(R u101 Z1895 101),(R u57 Z2928 57)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,(R u120 Z1221 120),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z567,(R u85 Z1482 85),Z2420,Z3559⟩,⟨(R u79 Z811 79),Z1656,Z2675,Z3915⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,(R u121 Z1268 121),Z2205,Z3317⟩,⟨(R Z614 u92 92),Z1527,Z2488,Z3661⟩,⟨Z901,(R u36 Z1727 36),(R u101 (R u85 Z2745 85) 101),Z3937⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4078,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1129,(R u101 Z1986 101),Z3084⟩,⟨Z499,(R Z1335 u92 92),(R u37 Z2285 37),Z3422⟩,⟨(R u78 Z706 78),(R Z1574 u15 15),Z2590,Z3767⟩,⟨Z934,Z1785,(R Z2830 u56 56),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4023 u20 20) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u120 Z2905 120)⟩,⟨⟨(R u79 Z343 79),(R Z4116 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1182,(R u57 Z2067 57),(R u62 Z3167 62)⟩,⟨Z546,(R Z1390 u92 92),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3501⟩,⟨Z794,Z1609,Z2642,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z415 1),(R Z4136 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3247⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u79 Z2426 79),Z3603⟩,⟨Z820,(R u37 (R u1 Z1672 1) 37),Z2682,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),Z1957,(R u121 Z2981 121)⟩,⟨⟨Z473,Z4166,Z473,Z473⟩,(R u121 Z1280 121),Z2219,Z3322⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1538 78),Z2541,Z3668⟩,⟨Z920,Z1737,(R u62 Z2771 62),Z3983⟩⟩,⟨⟨⟨Z178,Z4084,Z178,Z178⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R Z3100 u92 92)⟩,⟨Z515,Z1339,(R Z2299 u173 173),Z3428⟩,⟨(R u78 Z720 78),Z1583,Z2594,Z3794⟩,⟨Z955,Z1810,(R u120 Z2840 120),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4007,(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,(R u36 Z1821 36),(R u120 Z2887 120)⟩,⟨⟨(R u78 Z284 78),Z4089,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1154 u151 151),(R u36 Z2016 36),Z3105⟩,⟨Z528,Z1358,(R u101 Z2317 101),Z3469⟩,⟨(R u79 Z760 79),Z1588,Z2613,Z3817⟩⟩,⟨⟨⟨Z35,(R Z4028 u20 20),Z35,Z35⟩,Z1028,(R u37 Z1885 37),(R u120 Z2910 120)⟩,⟨⟨Z372,(R Z4123 u106 106),Z372,Z372⟩,Z1214,(R u57 Z2083 57),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z554,(R u21 Z1449 21),Z2388,Z3521⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2647,Z3905⟩⟩,⟨⟨⟨Z88,Z4049,Z88,Z88⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),Z2188,Z3262⟩,⟨Z598,(R u62 Z1504 62),Z2439,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2700,(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R u121 Z3036 121)⟩,⟨(R Z481 u14 14),Z1305,(R (R (R Z2270 u100 100) u106 106) u112 112),Z3328⟩,⟨(R u79 (R u78 Z648 78) 79),Z1554,Z2560,Z3706⟩,⟨Z925,Z1765,(R u120 Z2795 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,Z972,(R u36 Z1830 36),(R u120 Z2893 120)⟩,⟨⟨(R u78 Z290 78),Z4094,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1166 85),Z2026,(R u57 Z3117 57)⟩,⟨(R Z538 u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2332 62),Z3488⟩,⟨(R u79 Z770 79),(R u79 Z1595 79),(R (R Z2619 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4034,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u92 92),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨⟨Z401,Z4127,Z401,Z401⟩,(R u120 Z1218 120),(R Z2112 u106 106),Z3227⟩,⟨Z558,(R Z1470 u157 157),(R Z2404 u15 15),Z3546⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1653 u92 92),(R u36 Z2661 36),Z3910⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4054 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z609,(R u62 Z1515 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3933⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4073,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1111 85),(R u37 Z1974 37),(R u121 Z3040 121)⟩,⟨(R u78 Z491 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3417⟩,⟨(R u79 Z656 79),Z1562,(R (R Z2567 u58 58) u178 178),Z3755⟩,⟨Z930,(R u36 Z1774 36),Z2824,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,Z985,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u120 Z2900 120)⟩,⟨⟨Z333,Z4102,Z333,Z333⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u121 Z3150 121)⟩,⟨(R u79 Z543 79),Z1387,(R u62 Z2343 62),Z3496⟩,⟨(R u79 Z774 79),(R u79 Z1599 79),Z2636,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4039 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u101 Z1896 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z406,(R Z4133 u112 112),Z406,Z406⟩,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z570,(R u85 Z1484 85),(R u79 Z2421 79),Z3560⟩,⟨(R u78 Z814 78),(R Z1657 u92 92),Z2677,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨⟨Z462,Z4157,Z462,Z462⟩,(R u121 Z1271 121),Z2214,Z3318⟩,⟨(R Z615 u92 92),(R u78 Z1529 78),(R u57 Z2490 57),Z3663⟩,⟨Z903,(R u36 Z1728 36),(R u101 (R u85 Z2746 85) 101),Z3939⟩⟩,⟨⟨⟨Z172,(R Z4081 u106 106),Z172,Z172⟩,(R u21 Z1130 21),(R u101 Z1987 101),Z3090⟩,⟨(R u78 Z502 78),(R Z1336 u92 92),(R u37 Z2287 37),Z3424⟩,⟨(R u78 Z714 78),(R Z1577 u15 15),Z2591,Z3769⟩,⟨Z936,Z1791,(R u120 Z2837 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4024 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,(R u37 Z1873 37),(R u120 Z2906 120)⟩,⟨⟨(R u79 Z344 79),(R Z4117 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1190,(R u57 Z2070 57),(R u62 Z3168 62)⟩,⟨Z547,(R Z1391 u92 92),Z2382,Z3505⟩,⟨Z795,Z1620,Z2643,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),Z1905,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z417 1),(R Z4138 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1226 120),Z2170,Z3258⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1493 85),(R u79 Z2427 79),Z3608⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R u120 Z2684 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),Z1958,(R u121 Z3026 121)⟩,⟨Z474,Z1282,Z2220,Z3323⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1540 78),Z2545,Z3670⟩,⟨Z921,Z1757,(R u62 Z2773 62),Z3984⟩⟩,⟨⟨⟨Z179,(R Z4085 u112 112),Z179,Z179⟩,(R u21 Z1141 21),(R u101 Z1999 101),(R Z3101 u92 92)⟩,⟨Z516,(R Z1340 u92 92),(R u101 Z2304 101),Z3430⟩,⟨(R u78 Z721 78),Z1584,Z2600,Z3810⟩,⟨Z956,Z1811,(R u120 Z2841 120),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u36 Z1822 36),(R u120 Z2889 120)⟩,⟨⟨Z285,Z4090,Z285,Z285⟩,(R u85 Z1156 85),Z2020,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z532,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3470⟩,⟨(R u79 Z762 79),(R u79 Z1589 79),(R (R Z2615 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4029 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1031,(R u37 (R Z1888 u5 5) 37),(R u120 Z2911 120)⟩,⟨⟨Z383,(R Z4124 u112 112),Z383,Z383⟩,(R u120 Z1215 120),Z2086,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u79 Z555 79),(R u21 Z1452 21),Z2390,Z3524⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2649,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4050,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3263⟩,⟨Z600,(R u62 Z1507 62),Z2444,Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3930⟩⟩,⟨⟨⟨Z139,(R Z4070 u112 112),Z139,Z139⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R u121 Z3037 121)⟩,⟨(R Z484 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2271 u100 100) u106 106) u112 112),Z3352⟩,⟨(R u78 Z650 78),Z1557,(R (R Z2562 u58 58) u178 178),Z3742⟩,⟨Z926,(R u36 Z1770 36),(R Z2804 u126 126),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u36 Z1831 36),(R u120 Z2894 120)⟩,⟨⟨(R u78 Z293 78),Z4097,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1167 85),(R u36 Z2029 36),(R u57 Z3118 57)⟩,⟨(R u79 Z539 79),Z1378,(R u62 Z2335 62),Z3489⟩,⟨(R u79 Z771 79),(R u79 Z1596 79),(R (R Z2620 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4035,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,Z1219,Z2124,Z3231⟩,⟨Z565,(R u85 Z1475 85),(R Z2406 u15 15),Z3550⟩,⟨(R u79 Z808 79),(R Z1654 u92 92),(R (R Z2669 u20 20) u56 56),Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z450 65),Z4151,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1256,Z2198,(R u120 Z3308 120)⟩,⟨(R Z612 u92 92),(R u62 Z1518 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨Z883,(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4074,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R Z1983 u167 167),(R u121 Z3041 121)⟩,⟨(R u78 Z496 78),Z1322,(R u37 Z2281 37),Z3418⟩,⟨(R u78 Z702 78),Z1566,Z2588,Z3756⟩,⟨Z931,(R u36 Z1775 36),(R Z2827 u56 56),(R Z3995 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2902 120)⟩,⟨⟨(R u79 Z334 79),(R Z4114 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1171 85),(R (R Z2059 u100 100) u112 112),(R Z3155 u126 126)⟩,⟨(R u79 Z544 79),(R Z1388 u92 92),(R u62 Z2346 62),Z3498⟩,⟨(R u79 Z775 79),Z1601,Z2639,Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1898 101),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z408 1),(R Z4134 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1223 120),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z576,(R u85 Z1487 85),(R u79 Z2424 79),Z3598⟩,⟨(R u78 Z815 78),(R Z1658 u92 92),(R u120 Z2678 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4059,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u121 Z2974 121)⟩,⟨⟨Z463,Z4160,Z463,Z463⟩,(R u121 Z1274 121),Z2217,Z3319⟩,⟨(R Z616 u92 92),(R u78 Z1532 78),Z2511,Z3665⟩,⟨(R Z904 u20 20),Z1729,Z2753,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z173,(R Z4082 u106 106),Z173,Z173⟩,(R u21 Z1131 21),(R u101 Z1995 101),Z3095⟩,⟨(R Z509 u106 106),(R Z1337 u92 92),(R u37 Z2290 37),Z3425⟩,⟨(R u78 Z718 78),Z1580,Z2592,Z3773⟩,⟨Z953,Z1808,(R u120 Z2838 120),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4025 u20 20) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u37 Z1875 37),(R u120 Z2907 120)⟩,⟨⟨(R u79 Z346 79),(R Z4118 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1196,(R u57 Z2074 57),(R u62 Z3178 62)⟩,⟨Z548,(R Z1392 u92 92),Z2383,Z3506⟩,⟨Z796,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2644,Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1057 21),(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨(R u1 Z421 1),(R Z4140 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1227 120),Z2181,Z3259⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1496,(R u79 Z2428 79),Z3612⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z2686 120),Z3924⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u121 Z3027 121)⟩,⟨Z475,Z1288,Z2221,Z3325⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1543 78),Z2547,Z3689⟩,⟨Z922,(R (R Z1760 u100 100) u106 106),(R Z2776 u56 56),Z3985⟩⟩,⟨⟨⟨Z181,(R Z4086 u112 112),Z181,Z181⟩,(R u21 Z1142 21),(R u101 Z2000 101),(R Z3102 u92 92)⟩,⟨Z520,Z1341,(R u101 Z2307 101),Z3443⟩,⟨(R u78 Z722 78),(R u79 Z1585 79),Z2606,Z3811⟩,⟨(R Z957 u20 20),(R Z1813 u100 100),Z2849,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4011,(R u1 Z10 1),(R u1 Z10 1)⟩,Z970,(R u36 Z1825 36),(R u120 Z2890 120)⟩,⟨⟨(R u78 Z287 78),Z4092,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1157 85),(R u36 Z2022 36),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z533 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3473⟩,⟨(R u79 Z765 79),(R u79 Z1591 79),(R (R Z2616 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4031 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1034,(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨⟨Z389,Z4125,Z389,Z389⟩,Z1216,(R u121 Z2102 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u21 Z1458 21),Z2394,Z3525⟩,⟨(R u79 (R u78 Z804 78) 79),Z1636,(R u36 Z2650 36),Z3908⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨Z604,Z1511,Z2450,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R u37 (R u21 Z2716 21) 37),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R u85 Z1108 85),(R u37 Z1971 37),(R u121 Z3038 121)⟩,⟨(R u78 Z486 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3412⟩,⟨(R u78 Z651 78),Z1558,(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨Z927,(R u36 Z1771 36),Z2806,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4017 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,Z982,(R u36 Z1834 36),(R u120 Z2896 120)⟩,⟨⟨(R Z296 u69 69),Z4098,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R Z2035 u56 56),(R u121 Z3143 121)⟩,⟨Z541,Z1381,Z2340,Z3491⟩,⟨(R u79 Z772 79),Z1597,Z2626,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1894 101),(R u57 Z2927 57)⟩,⟨⟨Z404,Z4130,Z404,Z404⟩,Z1220,Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z566,(R u85 Z1481 85),(R Z2408 u15 15),Z3557⟩,⟨(R u79 Z809 79),(R Z1655 u92 92),(R u120 Z2674 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4056 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u121 Z1265 121),Z2201,(R (R Z3313 u112 112) u126 126)⟩,⟨Z613,(R Z1521 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3649⟩,⟨Z900,(R u36 Z1726 36),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4076,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,(R u101 Z1985 101),Z3052⟩,⟨(R u78 Z497 78),Z1331,(R u37 Z2284 37),Z3420⟩,⟨(R u78 Z703 78),Z1571,Z2589,Z3757⟩,⟨Z932,Z1782,(R Z2829 u56 56),(R Z3996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4021 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2903 120)⟩,⟨⟨(R u79 Z335 79),(R (R Z4115 u106 106) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1180,Z2064,(R u62 Z3166 62)⟩,⟨(R u79 Z545 79),(R Z1389 u92 92),(R Z2351 u14 14),Z3500⟩,⟨Z777,Z1606,Z2641,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4041 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1045 21),(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z414 1),(R Z4135 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1224 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3241⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2425,Z3602⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1666 1) 37),(R u120 Z2680 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u101 Z1941 101),(R u121 Z2976 121)⟩,⟨⟨Z469,Z4161,Z469,Z469⟩,(R u121 Z1277 121),Z2218,Z3321⟩,⟨(R Z617 u92 92),Z1537,(R u121 Z2516 121),Z3666⟩,⟨(R Z906 u20 20),Z1732,(R u62 Z2770 62),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z175,Z4083,Z175,Z175⟩,(R u21 Z1133 21),(R u101 Z1996 101),Z3099⟩,⟨Z512,(R Z1338 u92 92),(R u37 Z2291 37),Z3427⟩,⟨(R u78 Z719 78),(R u79 Z1582 79),Z2593,Z3774⟩,⟨Z954,Z1809,(R u120 Z2839 120),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4026 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R u37 Z1879 37),(R u120 Z2908 120)⟩,⟨⟨(R Z349 u69 69),(R Z4119 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1205 u20 20) u56 56),(R u57 Z2076 57),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z550 79),Z1393,Z2385,Z3517⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2645,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨(R Z429 u137 137),Z4141,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1228 120),Z2183,Z3260⟩,⟨Z592,Z1500,(R Z2429 u112 112),Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2688,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u121 Z3028 121)⟩,⟨Z479,Z1294,Z2222,Z3326⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1548 u126 126),Z2548,Z3690⟩,⟨Z923,(R Z1761 u100 100),(R u120 Z2791 120),Z3986⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,(R u21 Z1143 21),Z2009,(R Z3103 u92 92)⟩,⟨Z521,Z1353,(R u101 Z2310 101),Z3445⟩,⟨(R u78 Z723 78),Z1586,Z2607,Z3813⟩,⟨(R Z959 u20 20),(R Z1814 u100 100),Z2850,Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
