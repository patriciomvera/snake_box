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
private def s2716051 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 4501428942933745877018) (lf 9664659472)) (node (lf 1216014783430647814) (lf 855784546461073558) (lf 8121032807) (lf 117659824472116)) (node (lf 14429659287) (lf 6778560517) (lf 8389615675) (lf 126459138850916)) (node (lf 125905692598437) (lf 5302181903) (lf 3178801) (lf 125905692598437))) (node (node (lf 1409359877) (lf 1369121227842879504) (lf 1827035) (lf 10201530392)) (node (lf 936845489248256136) (lf 16845889723) (lf 68726792429613) (lf 15772074038)) (node (lf 17593863946260) (lf 98531217821735768159698950) (lf 69827176546366) (lf 1925246)) (node (lf 127005338443943) (lf 14027448465) (lf 3227975) (lf 127005338443943))) (node (node (lf 1543577607) (lf 12282405043) (lf 59930162520101) (lf 14362001443)) (node (lf 46732801122323) (lf 1564735) (lf 1958097) (lf 1597524)) (node (lf 103364428988556) (lf 647245) (lf 3227925) (lf 103364428988556)) (node (lf 1044931881915957412) (lf 46734814781461) (lf 3293533) (lf 1044931881915957412))) (node (node (lf 1677795335) (lf 1098981675319574692) (lf 56631493189671) (lf 1376323)) (node (lf 1237015) (lf 35738154827808) (lf 2023651) (lf 1597566)) (node (lf 1335331) (lf 6241787981) (lf 3178789) (lf 1335331)) (node (lf 4094042157) (lf 9076798002144061571270) (lf 3260783) (lf 4094042157)))) (node (node (node (lf 548883) (lf 4228243471) (lf 68725718605909) (lf 11275534360)) (node (lf 13892706439) (lf 1107989974220062870) (lf 15638257833) (lf 15772057652)) (node (lf 12282159251) (lf 97926681115943859833552900) (lf 16846119099) (lf 15301836900)) (node (lf 99517413499013) (lf 14027448519) (lf 3227955) (lf 99517413499013))) (node (node (lf 4630683653) (lf 97318390276241) (lf 14967038159) (lf 1376419)) (node (lf 3422724115) (lf 68723839311931) (lf 15906676909) (lf 548928)) (node (lf 119307280507017) (lf 127008023044231) (lf 3187075) (lf 119307280507017)) (node (lf 127005875364007) (lf 1712273) (lf 3244363) (lf 127005875364007))) (node (node (lf 4764917767) (lf 12282388627) (lf 486445941139456036) (lf 15436374118)) (node (lf 46732801122309) (lf 69823350956087) (lf 1007715) (lf 15302418532)) (node (lf 120958896734348) (lf 876623) (lf 3211543) (lf 120958896734348)) (node (lf 1044931881915941000) (lf 46734747664404) (lf 3277151) (lf 1044931881915941000))) (node (node (lf 92918464454791) (lf 1098981675319459988) (lf 468430992672604198) (lf 15302197348)) (node (lf 47830433718279) (lf 680003) (lf 2056371) (lf 876628)) (node (lf 811043) (lf 7315628109) (lf 3326245) (lf 811043)) (node (lf 7315365933) (lf 9076798002144061472918) (lf 3252619) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 1810651) (lf 10201096216)) (node (lf 26940249612297) (lf 4094124083) (lf 909419) (lf 12214337590)) (node (lf 14429642887) (lf 1630279) (lf 68727664902236) (lf 15436021862)) (node (lf 1368103) (lf 13893165199) (lf 3277117) (lf 1368103))) (node (node (lf 11074084997) (lf 1466419) (lf 1777873) (lf 12215148598)) (node (lf 10134659219) (lf 68723839311917) (lf 61029808201775) (lf 15301640256)) (node (lf 118757524684936) (lf 4765294601) (lf 3260675) (lf 118757524684936)) (node (lf 8486285992611741450374) (lf 5704933395) (lf 3178833) (lf 8486285992611741450374))) (node (node (lf 11208302727) (lf 33538661720085) (lf 9003074085041039229092) (lf 1335416)) (node (lf 10268876947) (lf 11732417495893935570990) (lf 811059) (lf 1925187)) (node (lf 122056126677134) (lf 1679555) (lf 3326231) (lf 122056126677134)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 3228003) (lf 10994736881380318609442))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 9076870068535266394278) (lf 1376376)) (node (lf 10256632912558071889926) (lf 1728707) (lf 9224480056518695862450) (lf 1032276)) (node (lf 1859747) (lf 15906480325) (lf 3309863) (lf 1859747)) (node (lf 11611185293) (lf 1794139) (lf 3342715) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 69825364418639) (lf 125354526933016)) (node (lf 2951695242168969052172) (lf 4501284810151336230938) (lf 1958123) (lf 117659958689846)) (node (lf 18143619768341) (lf 5839052807) (lf 69827243663455) (lf 1925240)) (node (lf 10846928735012479320070) (lf 5436448785) (lf 3178821) (lf 10846928735012479320070))) (node (node (lf 11074183301) (lf 3959873587) (lf 106993846205060452603936802) (lf 1597475)) (node (lf 7748434236364146507923) (lf 11658900734477227950124) (lf 16040911023) (lf 983104)) (node (lf 1532059) (lf 43985163288584) (lf 3350935) (lf 1532059)) (node (lf 128104984289447) (lf 102157552558725185994768402) (lf 3227987) (lf 128104984289447))) (node (node (lf 13355901063) (lf 32988905898004) (lf 9003074085041038983332) (lf 1335422)) (node (lf 12147957909) (lf 35738356260897) (lf 2007267) (lf 1597560)) (node (lf 35736342700049) (lf 1794243) (lf 3211553) (lf 35736342700049)) (node (lf 1925307) (lf 51682885550102) (lf 3244397) (lf 1925307))) (node (node (lf 95117487743109) (lf 34088551759894) (lf 9076870067985174806694) (lf 12080119860)) (node (lf 100615582834835) (lf 6778626117) (lf 16577650871) (lf 15772336214)) (node (lf 55528894275589) (lf 6376005711) (lf 3244331) (lf 55528894275589)) (node (lf 8707709976289488437388) (lf 6241869851) (lf 9664225296) (lf 8707709976289488437388))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 16846119067) (lf 9664692240)) (node (lf 9731956871) (lf 1107989974220161190) (lf 8121032805) (lf 125356405981236)) (node (lf 100615582834823) (lf 55531042086981) (lf 8523833435) (lf 15301697636)) (node (lf 99517145063557) (lf 7449862223) (lf 3211569) (lf 99517145063557))) (node (node (lf 2483101701) (lf 97318524493969) (lf 14967038159) (lf 10201563160)) (node (lf 936845489248239752) (lf 9224227824150620029082) (lf 13429720636300764741676) (lf 12214796342)) (node (lf 13745371906056) (lf 127008023109831) (lf 69827176415294) (lf 1015928)) (node (lf 100616656707719) (lf 1712333) (lf 3342663) (lf 100616656707719))) (node (node (lf 2617319431) (lf 12550840499) (lf 55531981545509) (lf 14362632278)) (node (lf 29138736029701) (lf 35738356244535) (lf 1941713) (lf 14362001475)) (node (lf 120956615032972) (lf 745549) (lf 3277077) (lf 120956615032972)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3342685) (lf 8560081976655523119240))) (node (node (lf 1677795333) (lf 1098981675319574676) (lf 61029808136231) (lf 1597608)) (node (lf 30238247673875) (lf 1597507) (lf 2023635) (lf 14362001492)) (node (lf 303139) (lf 7315529805) (lf 3195173) (lf 303139)) (node (lf 7315267629) (lf 8191327264458147414166) (lf 3285391) (lf 7315267629)))) (node (node (node (lf 9518817198302440767492) (lf 7449600047) (lf 68725718556749) (lf 98966247473176)) (node (lf 13892968591) (lf 9076653868811560468630) (lf 15638241449) (lf 12080578612)) (node (lf 14429642899) (lf 125907840311429) (lf 68727732019293) (lf 15301853284)) (node (lf 125906229502117) (lf 14027448463) (lf 3309875) (lf 125906229502117))) (node (node (lf 4630814725) (lf 11879686313) (lf 1827033) (lf 12080021539)) (node (lf 5570207763) (lf 68723570860085) (lf 1957999) (lf 1597504)) (node (lf 84122707067016) (lf 963883583311200390) (lf 3195139) (lf 84122707067016)) (node (lf 127005875298439) (lf 1728595) (lf 3260747) (lf 127005875298439))) (node (node (lf 4765048839) (lf 1482805) (lf 468429893160960036) (lf 1925155)) (node (lf 10182836929063844724740) (lf 69823350956079) (lf 1007699) (lf 15435874371)) (node (lf 10403111055) (lf 876635) (lf 3227927) (lf 10403111055)) (node (lf 483375) (lf 50583239688212) (lf 3293535) (lf 483375))) (node (node (lf 92919001325703) (lf 1499191) (lf 495453140528185382) (lf 15436415078)) (node (lf 47832447000599) (lf 811075) (lf 1859795) (lf 1925204)) (node (lf 1351843) (lf 6241755149) (lf 3162407) (lf 1351843)) (node (lf 11879686309) (lf 9076798001593970114710) (lf 3187075) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 1810637) (lf 13087473688)) (node (lf 44532435656713) (lf 4228341811) (lf 876643) (lf 12214362166)) (node (lf 14429905047) (lf 5839118407) (lf 68727664902204) (lf 15436054630)) (node (lf 56628540203047) (lf 14966972559) (lf 3211583) (lf 56628540203047))) (node (node (lf 13221568645) (lf 3691421747) (lf 122060556402896) (lf 524323)) (node (lf 10403094675) (lf 68723570810925) (lf 13503516619794991923246) (lf 15435874368)) (node (lf 118757524668552) (lf 5436399625) (lf 3293443) (lf 118757524668552)) (node (lf 97318121824421) (lf 6107619411) (lf 3211601) (lf 97318121824421))) (node (node (lf 13355786375) (lf 32988906012708) (lf 8707908163813707907236) (lf 1015843)) (node (lf 99516071190675) (lf 12819325111) (lf 679987) (lf 1597547)) (node (lf 122058542629014) (lf 1925325) (lf 3162395) (lf 122058542629014)) (node (lf 1433773) (lf 51682885648454) (lf 3309923) (lf 1433773))) (node (node (lf 756683911430455428) (lf 34088551858214) (lf 8781695141208057757862) (lf 1376380)) (node (lf 10256777027746147745798) (lf 1859779) (lf 16443547829) (lf 125358687682646)) (node (lf 1351717) (lf 13758931085) (lf 3326247) (lf 1351717)) (node (lf 12684992653) (lf 6376104027) (lf 11275468816) (lf 12684992653)))) (node (node (node (lf 1597587) (lf 1450033) (lf 1576312102422495310) (lf 126454038577176)) (node (lf 792713258540826760) (lf 12819341499) (lf 1925347) (lf 125356540198966)) (node (lf 13745439023113) (lf 6912794631) (lf 69827243532351) (lf 1015915)) (node (lf 10847144907794593103878) (lf 1513254010252525584) (lf 3293509) (lf 10847144907794593103878))) (node (node (lf 13221666949) (lf 3691405331) (lf 15504023779) (lf 1335363)) (node (lf 1220629) (lf 12685107381) (lf 16040714415) (lf 1015872)) (node (lf 1794203) (lf 57179302821896) (lf 3178761) (lf 1794203)) (node (lf 128104447402121) (lf 14698602707) (lf 3277139) (lf 128104447402121))) (node (node (lf 13356032135) (lf 99517816152213) (lf 1892455) (lf 12080971828)) (node (lf 99516071190661) (lf 35738289143856) (lf 2007251) (lf 1015875)) (node (lf 158331889188880) (lf 1053962173398220994) (lf 3244321) (lf 158331889188880)) (node (lf 1053944579064430754) (lf 122610110881991) (lf 3309933) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 105015642742935) (lf 1908841) (lf 12080144436)) (node (lf 118207768879251) (lf 5167947781) (lf 2056315) (lf 14362280022)) (node (lf 10773132750418740527108) (lf 7449747535) (lf 3260715) (lf 10773132750418740527108)) (node (lf 1433647) (lf 6376087635) (lf 9664364560) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 3154436111) (lf 9224371956933029675162) (lf 9664708624)) (node (lf 11745239183) (lf 1107989974220161174) (lf 15638257893) (lf 126455917625396)) (node (lf 118207768879239) (lf 46734412128261) (lf 8523833403) (lf 15772450916)) (node (lf 125906229469349) (lf 7449731087) (lf 3326257) (lf 125906229469349))) (node (node (lf 4630585349) (lf 11879702697) (lf 1827031) (lf 10201579544)) (node (lf 1204243) (lf 1548349) (lf 13429788191944845393964) (lf 12214829110)) (node (lf 17593863946248) (lf 118211393151111) (lf 69826371108926) (lf 1032312)) (node (lf 127005875314855) (lf 14027432081) (lf 3162443) (lf 127005875314855))) (node (node (lf 4764803079) (lf 12148170899) (lf 59930162274341) (lf 15301640227)) (node (lf 46730922074117) (lf 69823350956091) (lf 1908913) (lf 14362894422)) (node (lf 120958896783508) (lf 647235) (lf 3293461) (lf 120958896783508)) (node (lf 1044928033423917192) (lf 50583239802948) (lf 3211615) (lf 1044928033423917192))) (node (node (lf 1677860873) (lf 1098977826827436180) (lf 495453140528414790) (lf 1376340)) (node (lf 47830433718291) (lf 565315) (lf 2023603) (lf 15301640276)) (node (lf 319523) (lf 6241755205) (lf 3227941) (lf 319523)) (node (lf 4094009381) (lf 9076798002144061571222) (lf 3309935) (lf 4094009381)))) (node (node (node (lf 1106053) (lf 4058562945784431820814) (lf 1567303803656110156) (lf 100065759117336)) (node (lf 927837190414786694) (lf 1531963) (lf 1925227) (lf 12080611380)) (node (lf 118209782145171) (lf 112163408068740) (lf 68727731888189) (lf 15435915366)) (node (lf 125906229436549) (lf 14966972615) (lf 3326259) (lf 125906229436549))) (node (node (lf 9463472261) (lf 11879686289) (lf 1827025) (lf 12080930868)) (node (lf 1812127763) (lf 35738221977645) (lf 69826438291535) (lf 688192)) (node (lf 972861642219094152) (lf 1035941177349128326) (lf 3227907) (lf 972861642219094152)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 3293515) (lf 6715398561535624495238))) (node (node (lf 9597689991) (lf 33538661834773) (lf 486445941139210276) (lf 1335403)) (node (lf 10182981044251920580612) (lf 69823216705591) (lf 1007667) (lf 15436636262)) (node (lf 14966546575) (lf 12175328519692063703106) (lf 3277079) (lf 14966546575)) (node (lf 876591) (lf 1761367) (lf 3318163) (lf 876591))) (node (node (lf 92918464454789) (lf 34638307680279) (lf 128108608413863) (lf 1376363)) (node (lf 47832446984211) (lf 1614019) (lf 1859763) (lf 983124)) (node (lf 1368227) (lf 14027432133) (lf 3211559) (lf 1368227)) (node (lf 12685025453) (lf 14564384921) (lf 3219847) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 1826911) (lf 10201235480)) (node (lf 44533509398537) (lf 8254906427) (lf 1007723) (lf 13087719478)) (node (lf 118209782145159) (lf 6912860231) (lf 68727664771132) (lf 15436071014)) (node (lf 56628003266567) (lf 8781650092566125265038) (lf 3326271) (lf 56628003266567))) (node (node (lf 11074117765) (lf 3959857203) (lf 1859683) (lf 1335360)) (node (lf 14161191059) (lf 11658630518499585720364) (lf 13503584176538449985582) (lf 876608)) (node (lf 155037179535378) (lf 7047012361) (lf 3318163) (lf 155037179535378)) (node (lf 92919941079177) (lf 5839151123) (lf 3293521) (lf 92919941079177))) (node (node (lf 13355835527) (lf 32988906012692) (lf 9003056068993060733092) (lf 1335420)) (node (lf 12147925139) (lf 12819292335) (lf 67076786634802) (lf 1925315)) (node (lf 122058542629006) (lf 1695939) (lf 3195163) (lf 122058542629006)) (node (lf 1925293) (lf 51682885648406) (lf 3342691) (lf 1925293))) (node (node (lf 756688309476966532) (lf 34088551858198) (lf 9076843046387410583718) (lf 1376382)) (node (lf 10256777044238822162438) (lf 1613893) (lf 16577781975) (lf 126458199326806)) (node (lf 29140078338053) (lf 1695823) (lf 3162411) (lf 29140078338053)) (node (lf 15906349229) (lf 6241869907) (lf 98965710602256) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 35737416622097) (lf 1576329145188302926) (lf 10201423896)) (node (lf 936828446616682632) (lf 16845873339) (lf 1941613) (lf 126456051843126)) (node (lf 18143619768329) (lf 56630687948871) (lf 69826438225983) (lf 1925244)) (node (lf 100617059377319) (lf 1712335) (lf 3342661) (lf 100617059377319))) (node (node (lf 13221798021) (lf 3959840787) (lf 1876069) (lf 688163)) (node (lf 29138736029715) (lf 12685058221) (lf 1076488969238724782) (lf 1032256)) (node (lf 10403094669) (lf 57179973926920) (lf 3244303) (lf 10403094669)) (node (lf 97318121808009) (lf 14430134419) (lf 3178845) (lf 97318121808009))) (node (node (lf 7305658333200028598407) (lf 103915996881045) (lf 61029808365639) (lf 12215189558)) (node (lf 12147925125) (lf 35738289143840) (lf 2007219) (lf 1597564)) (node (lf 158333969637400) (lf 1679437) (lf 3293473) (lf 158333969637400)) (node (lf 1417261) (lf 122609976631495) (lf 3342701) (lf 1417261))) (node (node (lf 13758505101) (lf 135802505322663) (lf 66527500755045) (lf 13087703092)) (node (lf 10268893319) (lf 6778691653) (lf 8523849851) (lf 14362312790)) (node (lf 10773348923200854310916) (lf 6375989319) (lf 3309867) (lf 10773348923200854310916)) (node (lf 3288719399) (lf 8255168603) (lf 117657408552976) (lf 3288719399))))) (node (node (node (node (lf 548871) (lf 7449468967) (lf 1810525) (lf 10939990040)) (node (lf 13892722831) (lf 1107986125593821334) (lf 128108608659625) (lf 12080472116)) (node (lf 118209782161559) (lf 55531042021381) (lf 114248139091603012690067514) (lf 15301804132)) (node (lf 125905424130181) (lf 4058707078566841466894) (lf 3195187) (lf 125905424130181))) (node (node (lf 2483200005) (lf 11879702673) (lf 1827023) (lf 1376291)) (node (lf 1543675923) (lf 35738222026805) (lf 15906676941) (lf 12214845494)) (node (lf 17593863929864) (lf 127007486173319) (lf 3162371) (lf 1032316)) (node (lf 127004935774343) (lf 14027432081) (lf 3195211) (lf 127004935774343))) (node (node (lf 2617434119) (lf 12550856883) (lf 486445941139456068) (lf 15302156388)) (node (lf 46732801155093) (lf 35738356211759) (lf 1071986469257216176) (lf 15301640259)) (node (lf 120958896783500) (lf 745551) (lf 3326229) (lf 120958896783500)) (node (lf 1044931881915957384) (lf 50583239802900) (lf 3244383) (lf 1044931881915957384))) (node (node (lf 9739988966106397196292) (lf 9002857884217955877012) (lf 495453140528414758) (lf 14362673238)) (node (lf 30238247673863) (lf 581699) (lf 2056403) (lf 15435874388)) (node (lf 417827) (lf 7315497029) (lf 3309861) (lf 417827)) (node (lf 7315234853) (lf 9076770979996205891734) (lf 3342703) (lf 7315234853)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 1567320846287716428) (lf 10201071640)) (node (lf 1187857) (lf 4228358203) (lf 893035) (lf 12080627764)) (node (lf 12282159239) (lf 125357547602052) (lf 68726792364093) (lf 15772467302)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 3178813) (lf 8412490009117514285188))) (node (node (lf 10000343173) (lf 11879653521) (lf 1810649) (lf 12214255651)) (node (lf 3422740499) (lf 68723839311925) (lf 69826438291503) (lf 14362001472)) (node (lf 118757524684948) (lf 7047012421) (lf 3252619) (lf 118757524684948)) (node (lf 8486322024707362447522) (lf 6107603027) (lf 3342667) (lf 8486322024707362447522))) (node (node (lf 10134560903) (lf 29140480991253) (lf 9003074085041039229124) (lf 1925283)) (node (lf 10182981059645083369476) (lf 69823216672815) (lf 811091) (lf 876611)) (node (lf 104463940632718) (lf 1695949) (lf 3293463) (lf 104463940632718)) (node (lf 876603) (lf 52232641470487) (lf 3342687) (lf 876603))) (node (node (lf 92919001325701) (lf 30239992635415) (lf 9076870068535266394310) (lf 1925288)) (node (lf 47832446984199) (lf 1630403) (lf 1728691) (lf 1015892)) (node (lf 1466531) (lf 14832738501) (lf 3227943) (lf 1466531)) (node (lf 12684992677) (lf 14564376728) (lf 3309947) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 69825364451415) (lf 117657945423896)) (node (lf 44533509529617) (lf 3959840795) (lf 1941739) (lf 12214501430)) (node (lf 1253401) (lf 6912925767) (lf 68726725247036) (lf 983147)) (node (lf 56628540137479) (lf 1712209) (lf 3350935) (lf 56628540137479))) (node (node (lf 13221601413) (lf 3557187603) (lf 6913040483) (lf 548899)) (node (lf 14161207443) (lf 11658900736126696767532) (lf 16040911055) (lf 1925184)) (node (lf 1269907) (lf 57179973926980) (lf 3326211) (lf 1269907)) (node (lf 97318121824393) (lf 6107586579) (lf 3342673) (lf 97318121824393))) (node (node (lf 11208417415) (lf 29140413874196) (lf 9003074083391570215076) (lf 1032227)) (node (lf 10268876933) (lf 105015844192430) (lf 2023669) (lf 983107)) (node (lf 122058542596238) (lf 1925327) (lf 3326235) (lf 122058542596238)) (node (lf 1925295) (lf 47834259308566) (lf 3178861) (lf 1925295))) (node (node (lf 9731940485) (lf 30239925518358) (lf 9076870068535266164902) (lf 100067638165556)) (node (lf 10268893331) (lf 5704884293) (lf 16577781943) (lf 14362173526)) (node (lf 55528894341157) (lf 5436465223) (lf 3195179) (lf 55528894341157)) (node (lf 15906218125) (lf 8255152219) (lf 100065222246416) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 35737416605713) (lf 14967070935) (lf 15771828248)) (node (lf 936845489248256140) (lf 12819325083) (lf 68726792429645) (lf 12214689846)) (node (lf 18143619751945) (lf 56630687883271) (lf 69827176546398) (lf 1032299)) (node (lf 96218610196615) (lf 14027448465) (lf 3211591) (lf 96218610196615))) (node (node (lf 1105927) (lf 92484965266054652776169490) (lf 59930162520133) (lf 1335380)) (node (lf 46730922074131) (lf 103916332548268) (lf 16040960177) (lf 688195)) (node (lf 14832328853) (lf 57179973910536) (lf 3178773) (lf 14832328853)) (node (lf 792726454291169416) (lf 51132995624981) (lf 3277149) (lf 792726454291169416))) (node (node (lf 1122313) (lf 846776247694688404) (lf 61029808365607) (lf 1376320)) (node (lf 810731505810817156) (lf 35738289045536) (lf 2056439) (lf 1032259)) (node (lf 158333969637392) (lf 5436448837) (lf 3326241) (lf 158333969637392)) (node (lf 3288703013) (lf 122609976533143) (lf 3211631) (lf 3288703013))) (node (node (lf 918828891648401540) (lf 135801968320663) (lf 7047274597) (lf 12080283700)) (node (lf 12282175639) (lf 5704818693) (lf 8389615707) (lf 14362329174)) (node (lf 99517413531813) (lf 7449731143) (lf 3326251) (lf 99517413531813)) (node (lf 4228259887) (lf 6376087579) (lf 15771762704) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a283c4950a0d 0x13941444729862e 0x31c09042818502 0x97c26e82688513) (w 0x3740c482bd04bf 0x9a612082848313 0x1cae06e818304bd 0xf52396c4fd0a45)) (q (w 0x7c40a0472f875a 0x132c1e241f183de 0x132c29147318a22 0x1cd61b9807e8e67) (w 0x1cde11980c704a9 0x1ce623484d104ed 0x114e22984d908b1 0x149c294856102f9))) (q (q (w 0x13b423844598016 0x194092473b89ca 0x1cfe26682748e7b 0x1d06213842106b5) (w 0xf1a3a1c23304e9 0x3540a04745875a 0x138c1f44747826e 0x10dc23243e387c6)) (q (w 0x1d262f685a687d3 0x112a3a5c3ad07a5 0x13f428f474d899e 0x1d4621283e48e9f) (w 0x1d4e1e984cb0a3d 0x14823aac3ad0791 0x1c140ed475789fa 0x1d660b5817f030a)))) (q (q (q (w 0x13f43adc2c90a45 0x1d7e0d3805c8ebb 0x3c22aac5ed0aa9 0x139413145498a92) (w 0x1d8e11982568ec3 0x816104820504e5 0x16b229ac5350a9d 0x7441a6857d0b9a)) (q (w 0x1d960d182868a9f 0x1d4a3b3c24504c5 0x15fa1c0c381070a 0xf4a1c2c1d10a72) (w 0x68c140457f8e66 0x1d4e268844a8e67 0x98a2a5c5e90a95 0x14e42a847698482))) (q (q (w 0x7ae0f581da8aa3 0x1b6632886d90039 0x1dae12481370171 0x1db60d284f708ed) (w 0xb7a3b7c19d0501 0x10941f147718592 0x138c27782868ee7 0x1dde26983c88eeb)) (q (w 0x5422bec57d03a1 0xe3c25e47798276 0x18c427c8286897b 0x9e23bdc16d02de) (w 0x13f428a477d8592 0x1e0616482728eff 0x13c23c1c0d70265 0x1d242ef47858a12))))) (q (q (q (q (w 0x1e262598787869a 0x1e2e3c084cd0eb5 0x15e43c6c5e90a59 0x1e342d4478f8016) (w 0x144a3c6c34d0016 0x8cc1294791855e 0x1e5626484488f27 0xf123cbc2a50a25)) (q (w 0x1344139479985fa 0x1e7611982728f37 0x55c0a8829f05ad 0x14de29c85368f3f) (w 0x144229cc0bb0795 0x133c22347a1893a 0x7bc0ed47a3878a 0x9a4132826305a6))) (q (q (w 0x91c27847a58482 0x1d9a284c3bb0a12 0x91c0ed476781aa 0x1ea627e85108f4f) (w 0x14523d5c2c90f39 0xbf435847ad855e 0x1ec6177832a8f5f 0x492195c38d0655)) (q (w 0xabc39b438d81c2 0x14bc296800a8f67 0x95c26983c68a5b 0x1ed609c81528a5f) (w 0x1a0a3c2c3bb0f09 0x127426347b785fa 0x1eee17e869a8f73 0xa123dec3670a21)))) (q (q (q (w 0x1e9e0b681a90f4e 0x76a3dfc24104c1 0xb0429047c18342 0x1f1606387628f87) (w 0x1efa3c7c78f03a1 0x133412a47c78316 0x1eb415780c70f93 0x1f2e32f865b0f5b)) (q (w 0x111a2bcc57903a1 0x16a41a647cd8992 0xaf415d81da8b53 0x14523e8c6b70f9f) (w 0x1f561e287d38996 0x98a3ebc4070291 0x31c12b41ef83de 0x1f6e17a83c88fb3))) (q (q (w 0x2a3eec4cd0a45 0x98a293c5290a4e 0x3ac1eb45298176 0x1f8616082688fbf) (w 0xd6a3f1c1a50cbd 0x2ec09047e58276 0x8cc13b47e781c2 0x1fae26983d68fd3)) (q (w 0x27a3f6c0c3024d 0x133428a47ef80f6 0x17ac2a947f184aa 0x1fce116809e8aa7) (w 0x1eaa3f1c7e30d21 0x2ec1e347f58322 0xbbc1ef832a8fef 0xf7e02f812a8657)))))) (q (q (q (q (q (w 0x1d261a687490b89 0x5423fcc0e107ad 0x127428b47fb826e 0x1ffe1d687de8ffb) (w 0x55c0a983910fc9 0x11423a0c2ef0e82 0xf5a3f2c45506e2 0xe242194801875a)) (q (w 0xf5c26784648713 0x201604280a09007 0x119a403c7af0791 0x16c1434809886e) (w 0x12bc2a7480b80b2 0x133c234480d895a 0x204621d8470901f 0xa1a3bdc1070ef5))) (q (q (w 0x4ba236c3e708da 0xa0a409c131005e 0x203c1eb48158352 0x205e18b83d8901f) (w 0x2066017803104bd 0x7aa40dc31707ad 0x13b413241eb8422 0x14dc005481d89b2)) (q (w 0x121427a84748a6f 0x144143481f8876 0x208e04281569043 0x2096279818d04c9) (w 0x9041348213050d 0x20a627b8268904f 0x1aca0f7c1ef04c9 0x8540ab482b862e)))) (q (q (q (w 0x20be16a882d8502 0x11a2418c3a90145 0x20d618b8833886e 0xcea3d2c8270f49) (w 0xc5c4004837862e 0x1dee135877a9073 0x1c2241dc43b08dd 0xdc39a483d85fa)) (q (w 0x6be0b681ae8e6b 0xc32196c2ef0659 0xbb4187430d85da 0x6b60b681ac861f) (w 0x63a0d8c16d0361 0x126425e418f82d6 0x7ae0b581ea897b 0x128a252c48f0949))) (q (q (w 0x5940cc44a3891e 0x66e0b2819a8333 0xee211fc167047d 0xb9418443b985d2) (w 0xc8617383208613 0x12d20bdc16302f5 0x124425944b58922 0x10e624984388967)) (q (w 0x1f420bec16302f9 0x11fc41a47d18c6a 0x1e9e27b87a6906b 0x20321c0c4190701) (w 0x58c22c480d8922 0x14ce299800a88b3 0x2a295c52b0015 0x15d40e8400b8a62))))) (q (q (q (q (w 0x15d62bb81d08a63 0x8fa0e8c57b03a1 0x161c11f45778b12 0x161e2c5823e8af7) (w 0xd3211fc58d047d 0x169c1a645898b4a 0x16362d5834c8b17 0xd322d2c5ad0699)) (q (w 0x16e41dc434d8b5e 0xee62dd83b88b4f 0x10e22d5c5d10871 0x174c21c45ad8baa) (w 0x16be2f885068873 0x15aa283c5ef0a0d 0x17ac298456b8bd6 0x16262f585888a63))) (q (q (w 0x14aa2b1c5ed0ac5 0x17b42ba452b8bda 0x15ee2f6857a8aeb 0x15022c5c5ed0b15) (w 0x17a42b245418bd2 0x15be2f4856e8acb 0x15da2d0c5e90b41 0x17a42d345778bd2)) (q (w 0x16ae2f485aa8b4f 0x2a2dcc5e30bc1 0x178c0e8400b8bc6 0x16362f1858c83a3) (w 0x15722a2c5cd0a89 0x17342cd455d8b9a 0x16d62e685b48b37 0x172a2ddc5cd0b81)))) (q (q (q (w 0x173429945c18b9a 0x16962e685a48a67 0x15a22cac5970b29 0x165c2ab45698b2e) (w 0x15ce2cb85728aaf 0x157a2a3c5970a8d 0x165c2c2455f8b2e 0x8fe2cb823e8b0b)) (q (w 0x722cbc6d50039 0xbc400e435586aa 0xbb6176801c85e3 0x722e5c6390039) (w 0xb8c00e45cd8da6 0xbbe177801c85c7 0x72179c2f30039 0xd6400e435186a2))) (q (q (w 0x1746331801c86b3 0x722e9c6c90039 0x1aac00e45d58d82 0x178e36e801c8bc3) (w 0x722f4c6e10039 0x1a5400e45eb8d8a 0x17be366801c8bdb 0x722f8c6130039)) (q (w 0x6c1ad401d8cfa 0x46008835a8037 0x165a00bc01706b5 0x5842e5435b8c9e) (w 0x172e32685cc8b2f 0xbca171c63b05c5 0x5a42d642f382e2 0x10e60b484388b5b))))))) (q (q (q (q (q (q (w 0x17422d5c1690b55 0x191c2e945cd8c52 0x174e31f85d48ba3 0x178a2eac6350bc1) (w 0x19642f445e18caa 0x17a632185ea8bc7 0x17ba2f5c6310bd9 0x181c2f845ed8c92)) (q (w 0x76316801c8bdf 0x115a2f8c7a70501 0x184e28b8457893a 0x1e3a31cc75304a5) (w 0x63a326c237046a 0x63e13281ef0062 0x4400b801b0db1 0x13dc23a46638e32))) (q (q (w 0x95234ac1a50cfb 0xc5c34246ab8466 0xed418c852c8d83 0x1c2a362c3d507b2) (w 0x60c13246c985fa 0x120c38546cd8482 0x1b56241869a8da7 0xbc236ec4830dc9)) (q (w 0x1a0a370c7750346 0x120c38447a78906 0x21060d28470907f 0x1e32421c03904c1) (w 0x112a3c6c3b1075e 0x2ec267825f02e6 0x952422c3cb078a 0x38c29648478eee)))) (q (q (q (w 0x212e06a85d29093 0x2e2056c0ad0269 0x4dc12283bd0216 0x8ec13a484d81aa) (w 0x1352428c0e3109f 0x2ec1e44853887e 0x215e269827490ab 0xae615c81d10b21)) (q (w 0x148a42cc00b0a85 0x1dc051485b882a 0x217e266827290bb 0x26e041807b0135) (w 0x1c6a424c0e71091 0x218624784950a26 0x144215ac58f0569 0x8e426a458f892a))) (q (q (w 0x2196280851490c7 0x219e0ff82010a41 0x21a617482e50789 0x123c2c485d70949) (w 0x7f442f8866894b 0x16242d8485f83fe 0x21b62bb857890d7 0x7f413c486f8526)) (q (w 0x123c2c7487183fe 0x21ce0f085168b1f 0x1e8e24f83030f45 0x33a43ac2a910c9) (w 0x124234485990b2 0x8040fe880890ef 0x21e621b84489013 0x21ee1be838308c9))))) (q (q (q (q (w 0x111a43bc04710ed 0xda4226487d886e 0x1414291487f86ca 0x10dc43b4881858a) (w 0x12840f085129107 0x221e16282dc910b 0x2226285844109a9 0xbb23e6c7cd0a25)) (q (w 0x143c226488b807a 0x12843ca8884911b 0x21ce0f188728f2b 0x222a442c2c10a45) (w 0x44c145488b82d6 0x123c2498446911f 0x224e28285209123 0x1cc23e1c4ab0f85))) (q (q (w 0x128a44ac35f06c6 0x12ca44bc5a50bb6 0xac43c748998bce 0x221e15488868f1f) (w 0x226e25c81a908e1 0x6c00880170bd1 0xebc1e2489d8df2 0x2286180833a913f)) (q (w 0xf12451c5e50965 0x12e423b48a58756 0x22a617a833a914f 0x22ae070831107d5) (w 0x22b61f584eb08e9 0x211642282a50fa9 0xbc2421c84304c5 0x21404f48af877a)))) (q (q (q (w 0xb5440a48b1844e 0x168e2d18320902b 0x111a459c80905bd 0x1afa45ac2f9093e) (w 0xb9419b48b790d2 0xc5419b48b985ce 0x127c18187309177 0xb1c0c982728607)) (q (w 0x21240cb8276917b 0x22fe2be85790a66 0x23061bd837708c9 0x27a461c5df0969) (w 0xb82016c0a1005a 0x67414148c5843e 0x23263f38268918f 0x5ea465c4ff0a29))) (q (q (w 0x12ac23348cd83ce 0xcae02c832a919f 0x234629885d70945 0x234e005854d01e1) (w 0x23246ac0d904c5 0x235e0a98151042e 0xcea46cc3170cd5 0x4043a848db85fa)) (q (w 0x41c1f2475187da 0x41c3ba83e691bb 0x2386240866a91bf 0x1142471c81d08a9) (w 0x1732472c4a90316 0x1142473c0d101ae 0x3542e648e98876 0x394074853691d7)))))) (q (q (q (q (q (w 0x1b162d4834d0d8a 0x16a21c0c381070d 0xcf21c3c17b0aca 0xbf422548ed862e) (w 0x23c621b847f11df 0x1f1a479c2fd0791 0x37441247c7857a 0x23ae06e88ea91eb)) (q (w 0x21ce158887305c1 0x14ac20583050795 0xfec1e343058b16 0x1942fc48f787e6) (w 0xb9c1cb83a90672 0xb9c3ef48f985ca 0x31c1e448fb85d2 0x1b7a47ec2e505d2))) (q (q (w 0x13f426a48ff8592 0x240e1cb83389203 0x1352482c3c90d7d 0xbac17489078466) (w 0x23fe47f82dc9213 0xe22485c18504bd 0x17c48143898846 0x404212812d0866)) (q (w 0x21541f682e505ce 0x240e35f82e505d2 0x243617482e707ad 0x4ac487c06f0cc1) (w 0xb9435f87550176 0x240c361890d01c2 0x240c09b82e29207 0x244620388b69207)))) (q (q (q (w 0x17c19d49039206 0xe2e1c581569227 0x2412487c90f0265 0x23f435f49058176) (w 0x245e2b2817c922b 0x2094276848b08a9 0x24662798661031a 0xe5c032809d0bf1)) (q (w 0xb9417388b90676 0x684191881e9237 0x22c48d84810d96 0xc2c0a480110f9e) (w 0x198448c8033006e 0x22dc20386d10c76 0x23ec361813705c6 0x374171430b8c22))) (q (q (w 0x19ea185c30b0166 0xc2e308830b122a 0x111c08f850f11fd 0x22dc1e484830676) (w 0xb9417482e70d7e 0xc2c36388ff85d6 0x1b6c48186110276 0xb6a185c6930d52)) (q (w 0x19409349038592 0x216e42d83e4922b 0x1b0a48cc0710255 0x384080891b921a) (w 0x247e3ae86de923b 0xf92185c30b0dad 0xf8a490c3e100b2 0x24960888923864a))))) (q (q (q (q (w 0xfaa493c415123d 0xc3422a49298222 0xb9417488549257 0x2154096492d8d7e) (w 0x1982497c2e505d2 0x69c40f493180d6 0x207e24086cb0652 0x28403d822303b5)) (q (w 0x1942fc8083013a 0x23e440f833b00be 0xb9c33088ff0d8e 0x1b0c17286d10c76) (w 0x207e09c822391f6 0x23e607081051235 0x23e4498892f0d7d 0x4aa47fc81f0c22))) (q (q (w 0xb943aa80bb11f2 0x23fc1f686c30d7e 0x1b5c36d881f0c22 0x184449886930616) (w 0x1b6c349830b103e 0x3f4095430b8dae 0xc2e18586a8903f 0x49416080e102a5)) (q (w 0x17e40ac806505ba 0x213411182e300ee 0x50c15282bb124e 0x1b6c47d86c3028a) (w 0xba448286930616 0x1afc47e867b05ca 0xf7a111c6a91222 0xcec1efc0bb01c2)))) (q (q (q (w 0xba417383c9121a 0x1afc1f686c305ca 0x9922fcc2230c22 0x23fe27988f9830a) (w 0x242426a867b0462 0x1b6c36f80bb09fa 0xbac17282e90eaa 0x17e433084830d8e)) (q (w 0x18441f686c30d7e 0x1b6a111c6930446 0x10cc20a86a9123e 0x113c0c6830c8bf3) (w 0x17e41d184c308a2 0x130e111869309e6 0x19840c2885504c9 0x13cc17282e90d7e))) (q (q (w 0x1982261c4c309da 0x17e2261c4c30916 0x1b1c24188b9072e 0x244411186930986) (w 0x215608289228987 0xcea45cc43b08a9 0x17e2482c2e505ce 0x1fa488c3a30826)) (q (w 0x5140f983a9121e 0x101c0a189110bf2 0xc2c47e8611116e 0x130c49686bf0cf6) (w 0x240203fc6930446 0x10ca111c2eb05d2 0xb2413a430b8826 0x3ac2fcc2330987)))))))) (q (q (q (q (q (q (q (w 0x101620884048d27 0x94a03fc07f0dad 0x1f4051490f855e 0x5cc2294911874e) (w 0x1ac03782e29237 0xb9423e8446923f 0xeec1f2492385d6 0xa0412381ea924f)) (q (w 0x6940e281c7050e 0x1b4424086cb0cc2 0x924143492d80fe 0x19840d2891f125f) (w 0x247e03f84810d96 0x4aa498c4870cc1 0x17c1e489338176 0xb941748905126b))) (q (q (w 0x24dc48f892c926f 0x1fc27b891d0d7e 0x24da48fc9310dae 0x81c25a492d8902) (w 0x221644282809263 0x1b2c48e892d0d7d 0xa1248fc6d7123e 0x247449a492d89de)) (q (w 0xba435f8483120a 0x247c36386d705ca 0x247e0d28286923b 0x237a49ac1070261) (w 0x237e27c805100a6 0x24de160821b05b5 0x90449cc4f304c9 0x61406982649277)))) (q (q (q (w 0x3fc095493d89e6 0x25062408464927f 0x15c24a1c05502ad 0x12a422849458b6a) (w 0x86c24481c2928f 0x21b24a4c07f034a 0x18dc43782dd0522 0x1fc13580090d9e)) (q (w 0x18de0c2893a8013 0x23f433d86cf8cc2 0x18441e480bb00fe 0xba435f82e5123a) (w 0x2408f833a90db 0x79c10386db1112 0x20cc491844b08ca 0xb9c43686c708fa))) (q (q (w 0xf2445b88fd05d6 0x247430882e905ca 0x252417040098d7e 0x2414330805f023e) (w 0x111c0b986db0a1e 0xf2445b82eb0896 0x247430882e905ca 0x120c00486cb0d7e)) (q (w 0x2436786c68013 0x23f433d83c90176 0x1fc17282e90d7e 0x26354891d0c22) (w 0x5c008801b0ba5 0xca445746cf8dd6 0x21b627a83e307ca 0x1d7e19480830ebd))))) (q (q (q (q (w 0x21be0d08225038d 0x1ec2457c4f70505 0x22de238847309ea 0x248e1b483f30699) (w 0x24ee16682cf0a9d 0x119423482070331 0x252e21d86949293 0x253606080c90a6d)) (q (w 0x248a4a7c29b03b5 0x95428980270a6e 0xa024a8c2530a2a 0x193412a495381fe) (w 0x255615985148c9b 0x234191839307d5 0x8dc01588d292af 0xf0c12a82590466))) (q (q (w 0x252e243894a91a7 0xda444481e711a1 0x15e2468c5150a26 0x79c28b4917922e) (w 0xf5a4acc2b304a6 0x256e07782770096 0x18ac0b18167121d 0x243e06d88248c57)) (q (w 0x165a4aec10f0b2d 0x1ff4229495f81ba 0x258618b84688ffb 0x1dfa4b1c1610f9d) (w 0x122c3134965880e 0x259c477864492cf 0x58e23d816902c6 0x18f208ac1150ec9)))) (q (q (q (w 0x44c143416382c6 0x1d9627b88148c8b 0x2e240ac7cf04bd 0x3544af496789b6) (w 0x25a612082870346 0x25740c1802f0389 0x2c40b1827b005f 0xa0c02b895e84f7)) (q (w 0x9044b480b104f6 0x2c413f802e84f7 0x258a017c27b02c6 0x9ec26b82610c96) (w 0x8440e0427f8482 0x58c13f819d0502 0xb54140427f805e 0x2cc2cb495d833a))) (q (q (w 0xb4c14082a30346 0x9740bf895d03b6 0x137c017827f0072 0x904325816104f6) (w 0x194c1d68900805f 0xe60b481670c7a 0x195a0b4c1831029 0x60c0e040398072)) (q (w 0xa0c08682110b2e 0x4540b1819d104e 0x19020b1c24109f2 0x5a212ec0390226) (w 0x58c017864b02c2 0x20520b4c0390c82 0x2e414f81db02fe 0x9a40b48597077a)))))) (q (q (q (q (q (w 0x13e408a816304ba 0x192c0b080390c82 0x2042017c02f0482 0xbc31340398352) (w 0x59c0b28780805f 0x58e034875e82c3 0xc320b2c367066d 0x128c289416786e2)) (q (w 0x18bc0b0865682d3 0x204c436402f805e 0xbc31941618202 0x9760d088a6805f) (w 0x1ec213dc7870969 0x4aa13fc471071e 0x18aa14fc10300d6 0x9fc34a402f805e))) (q (q (w 0x194c01786328547 0xdc606383c6805f 0xe22cbc50309a9 0x2474308403989ee) (w 0x10e617584388c23 0x16b22d5c2eb0b55 0x23ec30845ad85d6 0x18ae47e86108c4f)) (q (w 0x220a317c47d1065 0x13cc3e3463388fa 0x45627c81148c7b 0x21ba0b1c11102c5) (w 0x123c49146418912 0x194e26b87608c97 0x21e212ec48904b9 0x102c181465788fa)))) (q (q (q (w 0x1d7e27a89568607 0x1e52236c4f708d9 0x138423b476183be 0x91449e447388e6) (w 0x1e5620587a288ef 0x1a423d1c40b1129 0x16b426a47c78226 0x3b413685371023)) (q (w 0xf543968319062e 0xbc135807f07a6 0xf141d682fd05fe 0x5e412b426d875a) (w 0x20ce1d68798902b 0x1ffa437c0eb0e5d 0x3941eb4879862e 0x9ca441c317076a))) (q (q (w 0x119a44ac28f0522 0x7fe10081ff0f36 0x10dc3cdc31708c9 0x23ee0758122914f) (w 0xf5247ec0430331 0x68c0e2490181ca 0x3ec2f1491d80d6 0x171420e4923820a)) (q (w 0x1b7c38f85c58b16 0x3b411d8276927b 0x102c3de83c492af 0x1454014878e92bf) (w 0x1e3e01783c7078a 0xbc293853f0195 0x25a61bc833c92c7 0x4ba4b5c3130e96))))) (q (q (q (q (w 0x258a4b6c0fb01a6 0x25be07580ed01de 0x14521dcc3fb0771 0x56446249718562) (w 0x85c0f9894e918b 0x54c0a88143028a 0x9cc02380f283e7 0x105c28f40f384ea)) (q (w 0x1cfc29042178a06 0x105c20c854e929f 0x120c19b4973805e 0xe941cf801092eb) (w 0x2036017880c92ef 0x2a293c02f0a4d 0xbc295400b805e 0x1e36017878c8a57))) (q (q (w 0x14b229bc02f0a6d 0xbc299452d805e 0x15f6017857c8a67 0x15e21c2c02f0709) (w 0xbc2984579805e 0x15d601785748a63 0x153a0e8c02f03a1 0xbc15c454f805e)) (q (w 0x216601788588573 0x22fa424c02f1091 0xbc18248bf805e 0x1b1601786c4860b) (w 0x234a49dc02f1275 0xbc32648d3805e 0x254601789508c9b 0x2532468c02f11a1)))) (q (q (q (w 0xbc48b494d805e 0x34406b86d8805f 0x25e6299857c922f 0x11c24bdc56102f9) (w 0x25f621d81a5090e 0x6662bc856f0331 0x94a4bfc5370699 0x134415782c511a2)) (q (w 0xf92468c4cf0992 0x26061de84f9021a 0x10323e0c16d0f81 0xfe44c1c5890b7a) (w 0x21b419683e287f3 0x9540138458930b 0x944226445984a6 0x261e17e84830792))) (q (q (w 0xc640ca84af08d5 0xd342d4894d0b56 0xc4c1e941958a9e 0x25342d649898832) (w 0x15224c5c3170632 0x5dc12945498a56 0x69c1948474931b 0x29c4b1498f89ea)) (q (w 0x264e10084b29323 0x247a4cac2f712fd 0x69423c491f89ee 0x266627b897c932f) (w 0x21024cdc0530f61 0x16c237484189ee 0x202c23c499d88e2 0x267e24d84990356))))))) (q (q (q (q (q (q (w 0x24a24d0c0d90255 0x81c0cd49298652 0x269606381229347 0x22624d3c31108e5) (w 0x35c09549a9870a 0x26b607683d49357 0x26be06980db06b5 0x1e7a4d8c3ad0dd5)) (q (w 0x19ba4d9c05900aa 0x8bc2ff49b58912 0x1c143ac8450936f 0x126c24b81d903ae) (w 0x126c24c88409373 0x26ee3ee82729083 0x11bc05980dd05dd 0x97c13084d702a6))) (q (q (w 0x9e4152823101c2 0xb5c16489030f02 0x6440d381b30e42 0x7640eb864f0932) (w 0x9ac337821b0936 0x215c3ef40b38d6e 0x26cc45b42d781d6 0x75c24c80b308e6)) (q (w 0x2ce135849b06ae 0xb6c4dec2af0e39 0x270635b821b137f 0x1a224e1c2c90e41) (w 0x1adc4e180b31382 0x1a22059c66f0912 0x1dd41f249c1937a 0x2cc08986a087cb)))) (q (q (q (w 0xbf44de8846938b 0x1a24375861f018e 0x247c1f2824107da 0x1c140d286b7138a) (w 0x1a8424c84f712fa 0x1a221f2c66f0166 0xa0412082c1137e 0x1ec402c899f12fb)) (q (w 0x13dc0d2847907ca 0xd5c24c80b30d42 0x19bc35b821b0936 0x1c84164857e8167) (w 0x1be44da88410d42 0x105433786b70652 0x1c821f2c3110166 0x105435b857f8f16))) (q (q (w 0x126c23881910166 0x1e2e4da84f50932 0x694420897d08d9 0xf6c1ee878b0d42) (w 0xd5c19583e50f62 0x2cc33786b70436 0x126427b89968657 0x26d423943db8936)) (q (w 0x6442bf43dd8932 0x1adc1ed86a107ba 0xcac05984150cde 0x187c46a89c08167) (w 0x8bc2ff832b82b2 0xb2448182df054a 0x139426b86b70436 0x139426b832a87bb))))) (q (q (q (q (w 0x1adc10d82df054a 0x1adc10d89b705b6 0xf960ac89b68657 0xb0435b89530c3e) (w 0x11b635b821b05c2 0x1a2413187e70501 0x11b415282d9137a 0xcac16089530c3e)) (q (w 0x135c35b83dd0d42 0xa9446a432b89ca 0x3ac294812087bb 0xa9416c83dd0c3e) (w 0xcac390446d8d6e 0x26f41f282e08657 0xb2435089530c3e 0x1c8416086b70436))) (q (q (w 0xf9635b821b137e 0x1ada294c18306b5 0x904141457f926e 0x1c842bf89030d42) (w 0x1a2419586b70436 0x13cc4dc457f87ca 0x43c1ad478b8e0a 0x1f9e143872b0212)) (q (w 0x1d6c3ab84af12e5 0x13f43f386a10592 0x1c3c35b86d1091a 0xaa43ca87210166) (w 0x137438e86eb0562 0x1c3c23e86890d6e 0x206a3adc2a50166 0xa1c4d887e781c2)))) (q (q (q (w 0x1be4059870f0482 0x24de18b82d691ab 0x1c3c1ee846d0c3e 0x9c0bd446d8166) (w 0x4ac12d81c492fb 0x9d407080eb0c3e 0x2354350846d0462 0x1be43c5857f0eb6)) (q (w 0x96e19583e50d12 0x2ec03588fb0c3d 0x6f440c825f06b6 0x270c12d48fb80be) (w 0x1a84236824511f6 0x15fc152875b11aa 0x1e2c19586b70df2 0x112212dc3e50d12))) (q (q (w 0x4aa224c1e503d2 0x56430f80d90202 0x270c16f822f0bfe 0x11b634486b70436) (w 0x90408a85290389 0x1a841208287021a 0xf94344832b08da 0x904322452984b6)) (q (w 0x1a40ac85fe8aff 0x35406c835b0c3e 0xb7c152881904be 0x15fc35089c305b6) (w 0x1a2412d8529037a 0x1adc10d832b07ca 0x1ac4b6835a837b 0x6f60de871884b7)))))) (q (q (q (q (q (w 0x712195c41912a1 0x9921f2c06f0306 0x1374141452981b2 0xc7c077880e8aff) (w 0x6f60de866e8c8b 0x1d6e27f84090a21 0x203e26b84e504c1 0x6c20dec4c50379)) (q (w 0x11420dbc051036e 0x126c24b81b90366 0x1eac23644c5837a 0x6dc0c886a1035e) (w 0x1adc0eb80b3037a 0x11b61c285e6835f 0x114a46ac05b0659 0x19bc47dc1b90366))) (q (q (w 0x125c1a9800d061a 0x1f5c28a4951837a 0xec38e82af09fa 0x1cd434482bf061a) (w 0x6e4117878b11f6 0x75438289510362 0x125c1a981d903ae 0x75635b80b3037a)) (q (w 0x564032838d07c5 0x187a15fc6b7084a 0x8bc2ff82bf126a 0x75c05981bd036e) (w 0x20d437c81af0cde 0x1c3c1ab88d503aa 0x6be0de81910166 0x31c14280ff0c3d)))) (q (q (q (w 0xabc16d88470582 0xbd43d5871d0d42 0x23ec34484d709ba 0x125c382878b098a) (w 0x1adc37581910436 0xb820dbc1bd0372 0x6e635b821b137a 0x7561f683170df1)) (q (w 0x97c350880f1191 0xa9416082c90d12 0x86c17082df0372 0x75430f81590366) (w 0x8bc2ff81af0c5e 0x1adc0de8191036e 0x1c8433780b30e1e 0x6be3c5866e8167))) (q (q (w 0x144a059c0b30e31 0xbf43aa41b389fa 0x11c43fa86a0836f 0x6e624d84991082) (w 0x6f64a485330ae1 0x111a0eac8bd117d 0x31c42342bf85fa 0xe3602a832c86a7)) (q (w 0x131606180bd117d 0x1baa39ac3e30df1 0x38c090478b85fa 0x112c46684468faf) (w 0x232611a82528feb 0xcf418883170e69 0x1e7a39ac7190902 0x3ac37c898f011a))))) (q (q (q (q (w 0x1cd438788410d42 0x1940ac812501c2 0x10b421883a90bfe 0x75c24c84c7072e) (w 0x2cc24d849706ae 0x31c17e8846885b 0x125e15786eb0863 0x25e224cc78b067d)) (q (w 0xb7c42884af0ec2 0x1b4424682c90eae 0x12841c3449b910e 0xcdc223844b062a) (w 0x1bac17e88450812 0x1b44246849900c6 0xe1e3448437116a 0x128424cc56702f5))) (q (q (w 0x314223844b0a66 0x29c31986eb05fa 0x1c643688125024e 0x25222ffc705086e) (w 0xccc24d839b128a 0x22d4031806500c2 0x1c142ff84371182 0x126e204889e8667)) (q (w 0x105c1e945ff85fa 0x1baa39ac3170766 0xe6c2d9858b0bfe 0xe1c460833302b2) (w 0x1c1421b88b5092e 0x11ec244848b0e1e 0x1c84368848d085a 0xe1e29885d68667)))) (q (q (q (w 0x19ba216c86b0735 0xcce35b861f0666 0x18cc1e880eb1291 0x2fc0914497886e) (w 0x14ac2c1461f81ca 0x1d86110806300c2 0x224a199c3330e39 0xfcc288478b858a)) (q (w 0x3a429b484589fe 0xaac289486b81ca 0x8429648fb8a02 0x251602c87b0926b) (w 0xd5c0d283db0502 0x254617a875487b7 0x16fe2c685bf081d 0x15b24c7c3190a59))) (q (q (w 0xdf419b49978aea 0x265c0cd499f86f2 0xb2c162857c932f 0x133c28e83d29363) (w 0x1c3c18b846908d6 0x9a414084f70322 0x1444d049b58582 0x26de19981d70362)) (q (w 0x18bc4d786370e09 0xccc38c81910346 0x252431988008e0b 0x10dc32585730dd6) (w 0xf743ac877f0a26 0x1c1414384d70a52 0x19bc48f870f062e 0x9ac36881d903ae))))))))) (q (q (q (q (q (q (q (q (w 0x1cb420c84fd0482 0x1c7419980ff136a 0x96c4db41d98e32 0x10940b081311026) (w 0xfb427c8107050e 0x193c12081d90df2 0xeb44af41d98666 0x4ac035808c84b7)) (q (w 0xccc1ab81d71232 0x75c199879f01b2 0x1bc0c181be83af 0x3f413c835b0322) (w 0x19bc0eb80e101ee 0x105416483330166 0x1adc0ec86a10eba 0x2d43a840b38e3a))) (q (q (w 0x204c09788df06b6 0x41c27c83ed0262 0x1c3c0c8896083af 0xb2c46883db12a6) (w 0xf34199848d0582 0x25c04888ec83b3 0xb6c10084b302b6 0x17940ec852105ba)) (q (w 0x26241a685a50abe 0x123437583ad0812 0x1dfc1b481170da2 0xabc19984fd0a26) (w 0x1adc38e80b30d12 0x75c37c40918cde 0x260a048c3330122 0xfcc3258047129a)))) (q (q (q (w 0x1aac13a85210706 0x8cc16487ab0eba 0x1dfc1b480910d42 0x1c7427e82af0a26) (w 0x1a24368848d0d6e 0xdfc1a640918166 0x2ce0c88278812f 0x6ba048c0910e41)) (q (w 0x24423d87190906 0x2442408718835f 0x7660ef825283af 0x1cb402380ed0655) (w 0x13f415787ab04ea 0x1b4424682c90e3a 0x1c3c42086a10466 0x24423d866f03ae))) (q (q (w 0x6e2195c1af0d12 0x1c3c19586f909ea 0x24423d866f03ae 0x1c8435b81af0d12) (w 0x6be26484668123 0x19120dcc06f1355 0x82c23341d7832e 0x2c2a6432b8406)) (q (w 0xbf43a640f381e6 0xd5e1be83d68667 0x21ac29b831f07ad 0xd6e1f9889e863f) (w 0x135214bc2970801 0xdfc3a743db87ee 0x100620c83d307bb 0x232a246c347081d))))) (q (q (q (q (w 0x17fc1a645298812 0xeb41e983130c8b 0x1912327c66d0cc2 0xf444b4866d0cc2) (w 0x21ac33987950c9e 0x6dc06286610236 0x191629b86448c9f 0x1912337c4a10a25)) (q (w 0xdf433987950632 0xeb4327872f07ae 0x19b433080bf018a 0xa5c2c341b7836e) (w 0xa4c2c34297899a 0x24ec224866e8c9f 0x16f42074689882e 0x175c28081688d43))) (q (q (w 0x5a620485890a9e 0x1a8235bc5010a25 0x14820b4c58902d2 0x16b41ed46a18592) (w 0x170c2c38317081e 0x3ac1b2886b0a66 0xeb417f80e901ca 0x12ca368c6610496)) (q (w 0x177c11f84d508ba 0xdfc1058305069a 0x13f4204874f0e5a 0x6dc12588810da2) (w 0xf241b2866d0cc2 0x3ac1d683d3078e 0x19d439780e901ca 0xd3420c8674847f)))) (q (q (q (w 0xd94336866110d6 0x23dc1d683c70792 0xeb41e482ff047e 0xf5c1988122847f) (w 0xeb41e4823f060b 0xc1618283c8847f 0x8fc32f45df875a 0x135427f8672847f)) (q (w 0xc4c2d6834d052e 0x92c1e1831705ee 0xf4c33085330cda 0x193c26a4297875a) (w 0xd341fb86750a46 0xc4c19f85ad06c2 0xf4c14b83c5062e 0x14cc336824b075a))) (q (q (w 0x1ea433942978cc2 0xd041a18367083a 0x25c425188448c9f 0xde41a683fd0ce6) (w 0x19b41e1864f067a 0xcec33085dd0b9e 0x21ac32f829707a2 0x198407580e90236)) (q (w 0x8fc05f80c5036e 0xd3420b8674836f 0x19b433083190a6e 0x118c13c429786fa) (w 0x1cbc17b82968c9f 0x2fc06283ad07ae 0x14da14bc1b7047e 0x19b4330834d0632)))))) (q (q (q (q (q (w 0x1b461f983d706fa 0xf14368840b0ce5 0x8fc05f80c5052e 0x6de1d681b70e5e) (w 0x1c5211fc50f04b1 0x164214bc28709ee 0xd3215bc2b703a2 0x14cc2c345918626)) (q (w 0x13f412d834c8b0f 0x1642368c4170832 0x9622c8c2e710d6 0x25a0bbc2ad02ee) (w 0x26c4291852507ee 0x19ac16085f0812f 0x25c18b852303ba 0x21ac2c8853307ee))) (q (q (w 0x3841b2866d0cc2 0x3ac32e80e901ca 0xb643ee40978122 0x25c01587d904b2) (w 0x197c33a8331024e 0x196c06383c70792 0x6dc39783ad07a6 0x964157840e812f)) (q (w 0x162443585bd0056 0x177c33a8419069a 0xd9433686610cbe 0x23dc1d683c70792) (w 0x6dc32d80c7012e 0xd342ca82d0812f 0xac433741b78416 0x153c15481688b23)))) (q (q (q (w 0xaa435b41698812 0xbfc189897e8cdf 0x1be60d584748dd7 0xc4c382c42d067d) (w 0x125424984d48e1f 0x1c76281834c8e33 0x1c86292852306fe 0x1494281837f0b7d)) (q (w 0x262c2cb474d8a46 0xeb417e82f70dd6 0x20c02e47958182 0x1414147852280bb) (w 0x16f418985889083 0x10e2207c365081e 0xc4c18b85bd8b4a 0x10242d4489f89aa))) (q (q (w 0xaac46448cb8816 0x12361a0848c9193 0x1352040c2090101 0x10419e4209852a) (w 0xbdc18c86ea91a3 0x135414a85ae8dd7 0x8cc3ce846b0b5a 0xdf407883d6852b)) (q (w 0x2534005834d0a9a 0x3040648611075a 0x16be076884e8017 0x17c20edc09103b5) (w 0x2443d245f18122 0x1f3e04887ce8f4b 0x7aa3a0c0910e81 0x24400841eb8122))))) (q (q (q (q (w 0x5e04880168023 0x25da00dc0910035 0x2440f9484f8122 0x24604887c083e7) (w 0x15223e0c61112c5 0x218a46fc611014e 0x17c41b45018a02 0x1a4430780ff0256)) (q (w 0x218e3f3812a906f 0xa02476c0110039 0x142c4294919821e 0xad629882b490a7) (w 0x18224a9c01b0bc1 0xdc43124961812e 0x8cc4ad49698d1e 0x1fe24bfc94d12ef))) (q (q (w 0x13cc47147f98622 0x23b2471c1850916 0x251a476c01b002e 0x191a4a3c48b0302) (w 0x24e60b7816b1272 0x6044c5c4a908a5 0xa9430949ab8916 0x614279890b103a)) (q (w 0xde446883d68c27 0xd041a1841c935f 0x4400d85cc936b 0x25fe1d6897e936f) (w 0xb7c29680ef10e1 0x15f2438c2c70b5e 0x21c6438887510e6 0x5f24dcc8771291)))) (q (q (q (w 0xabc28b49bd888a 0x270633b86a5137f 0x96c28b82d90e7d 0x1a94309869a8a2f) (w 0xf141b385168c27 0x13341294517875a 0x184e17e86128e7f 0xeb41eb83310789)) (q (w 0x2ec309865c9387 0xeb41e282f50e8a 0x25ae02f896a8c27 0x27161be896f07ad) (w 0xeb41e280290496 0xb1c13c49c78e8a 0x258c29f804b0a62 0xe142d649638196))) (q (q (w 0x1354163843f08c2 0x258c05485af12ae 0x21144b8896f07ae 0x271c4b1c5c507fa) (w 0x1fc35e88750c26 0xeb41e280290496 0x21c2309c1170e8a 0x107428b85c70b82)) (q (w 0xd0c1a0802912de 0xf121a0c3ad078a 0x191228bc3ad05ee 0x61413c870b0096) (w 0xa94092825f05b2 0xdf42e285291386 0x189405f87df01d6 0x19d439386a70c26))))))) (q (q (q (q (q (q (w 0x2ec03f86bd0a2e 0x1d141d683c50052 0xf1401489c48a2f 0x128a309c745075a) (w 0x12c29685d90c8a 0x270c09282d904f2 0xff4422852912e2 0x121c45c46458b8a)) (q (w 0x4400b895290e3 0x1194243869c9173 0x1a6c1be838308a6 0x94c0b984450b8a) (w 0x145429484cd0992 0x19dc4e082af093a 0xf1417a807f0cba 0x254e1d686bd0a2e))) (q (q (w 0x2564129844508b1 0x25dc11989bf055e 0xeb41e283c70182 0x1f7c07586449387) (w 0xa43058613017e 0x1af41d683c7078a 0x258c1d689c48c27 0x254c4e18613022e)) (q (w 0xf1c1e2802900fe 0x1af428b8875075a 0x27044df83408c27 0xf1c03f861306ce) (w 0xeb435e8517078a 0x11640ef82da8683 0x64c21c445984a6 0xab4283857909aa)))) (q (q (q (w 0xa541388459054e 0xe0c1eb883d087a 0x14b41d685c506fa 0x173c11989b50a66) (w 0x1186230819a852b 0xf4413a8277058e 0x9c425a846a8a0f 0x15f2309c23308b2)) (q (w 0x184c322c2a7055a 0x20f421e8439117a 0xff426a850707ae 0x14cc2b88295068e) (w 0x25fc4bb82330bce 0xd04352868d0182 0xf1c1e2802900fe 0xa561d686bd0a2e))) (q (q (w 0x19d431b88330e15 0xd0614a87450176 0x14521a3c3ad12d2 0xdf44d743fd8e7e) (w 0xd9c294800b0b8a 0x1a3a283c9bf055e 0xd1c08b85070682 0xeb43a283c510d2)) (q (w 0x1c9c14a826b0d7a 0x3bc18c83d6852b 0x5bc0b582648683 0x141e21b844a868f) (w 0x21c228bc0ef1035 0x1ebc2b8c4f3030a 0xdf4400461385ea 0x102c2e248338b8a))))) (q (q (q (q (w 0x1ffc1be829507e6 0x102c1f988328fff 0x25ac2e24833852a 0x20ce41980e10256) (w 0x21a614a83f30b89 0x21c6188894b0d81 0x76a399c1030e65 0x177a45ec2250456)) (q (w 0x25341e4495381d6 0x171420e83650b9e 0x79c4bd441d87e6 0xac2898527088a) (w 0xd4c12a8259099a 0x258e06380e901ca 0x234a4b4c3c3133d 0xf5c4b483c911a2))) (q (q (w 0x23462e2837d06f2 0xcfc19b80450839 0x118426a441d933e 0x13cc0c287be88c3) (w 0xb5416981da8f7f 0x1c2c140863d12d3 0x1c5423583e90322 0xe0c1eb80e1123e)) (q (w 0x18f6120865906fa 0x24f24a4c4371291 0xfcc1d6868f0c7a 0x1a9c14a840b0cea) (w 0x24f64a587148c7b 0xeb4434896306ad 0xabc14a840b0dbe 0xabc468863d0d7a)))) (q (q (q (w 0xfcc1d6863d0d7a 0xd5e14a840b0dbe 0x102c1f980d91065 0x1b7c1ab87ff0c4a) (w 0xf0c20e463d852a 0xabc2e286ab06f2 0xd5c35e863d0d1e 0xa541f983ad0816)) (q (w 0x237a14ac7270dbe 0xf4c02483578192 0xf4c309882a883b 0x7ca2e2c3ad078a) (w 0x3742f74613826e 0x4dc00e463d81aa 0x4ac0f9806f00d6 0x238c3dd47ff8c5a))) (q (q (w 0x8dc375482b85ea 0x14a41d682550792 0x21a6124891e9067 0x1bac468c8cb0789) (w 0x32429683ad0626 0xabc29488330182 0x20ce02481170c22 0x1c5246fc017136d)) (q (w 0x122434a4963862e 0x2724b5c91f09da 0x247c4b1497b810a 0x19d4070868f0482) (w 0xeb41e9886f0d4e 0x1b224b1c2950e5e 0xf241888317127a 0x1a9c1e98963018e)))))) (q (q (q (q (q (w 0xa541d6862510de 0x90448f493d8cea 0x4dc21581f292c7 0x11dc3858799080e) (w 0x4ac037806b0bc6 0xeb439780e1025e 0x19d449e8659052a 0x15c438a49af8176)) (q (w 0xf4c17a83170d92 0x19d414a83ad0792 0x20cc39349af935e 0x1cbc1d683d3127a) (w 0x26bc34782950d7a 0x24f6101819a852b 0xcea4abc9570b5e 0x3b437549af85fe))) (q (q (w 0x26de0d288ae936b 0x17524e0c86b0da1 0x1d9408487d10e56 0x14dc359803f12c6) (w 0x2fc0628241063e 0x1aa430786910da2 0x270e14a865f075a 0x9e434488ff0d61)) (q (w 0x256c025823109a2 0x1f7c05f80c50a6e 0x189c368860f01d6 0x197c1d680bb1386) (w 0xa5427e825b0832 0x175408788268d13 0x5fc09c813703b6 0x97c329872b028a)))) (q (q (q (w 0x8f418f48ff8c6a 0x214c25089730d66 0x1f4428981fb0eca 0x1ac418388ff054a) (w 0xb9427e83ad0c6e 0x203a11ec241080e 0x1f440ed876582fe 0xa1c14082d505a6)) (q (w 0x3742ea81a3021e 0x1a44120823d01aa 0x1b4431a860f12a6 0x1a241e483c705ca) (w 0x13f412d865f075a 0x246211ec679052a 0x8f435d42d38346 0x146c1678460847b))) (q (q (w 0x10e2230c27504ee 0xa4c42984d508ba 0x13f428f88410d6e 0xdfc17281b68527) (w 0x26d41d683d30a3e 0xb941bf85a50526 0x10241e483d30a3e 0x1cb43a2872f0816)) (q (w 0x6de14a83ad09fa 0x9a40ce87d10ca5 0x1cbc16080e10502 0x1a4405d86bb0e5a) (w 0x6dc35d468990de 0x197c14a860f0d12 0x20da0dbc679047a 0x1acc06c86370f5e))))) (q (q (q (q (w 0x45c34880ff12c6 0x12ac0488470847b 0x51429084890272 0x10d421b893b0d66) (w 0x113422584070942 0x5fc35887af0f32 0x97c329890b02e6 0x24627e81170c22)) (q (w 0x184a344c06b103d 0x1904359461381ee 0x184c2ea806f10c6 0x1dfc3e884070d12) (w 0x10541d68091054a 0x96c31a8419082e 0x36414a823d09fa 0x2460db865f0d76))) (q (q (w 0x8f61e284070ffd 0x228a048c0910cf1 0x1d3c2d283170416 0x96c20483d31312) (w 0xeb427e872d0b8a 0xa5404881170c22 0x24635d865f036e 0x19e20dbc4090f11)) (q (w 0x7c29b40918122 0x3dc32e85cd12ae 0x15cc33080fd01fe 0xbf4047870e8b8b) (w 0x13cc0d5866900e6 0x18a412087a5050e 0x194c27e825b082e 0x4ac40c805f0cd6)))) (q (q (q (w 0x206c1eb83190b8a 0xa5433086d1075a 0x268c13c407392c2 0x1cc32e82c9129e) (w 0xeb41eb881b0632 0xa5433086d10ae6 0x256c076852c80e7 0x98c3d282310cba)) (q (w 0xbf417f866909e6 0xf44095805f0676 0xeb4329807301c2 0x96c2d489610c52) (w 0xa5420b841909fa 0x13dc41340738cc2 0x1adc3be865c8d6f 0xc64335819b0b8a))) (q (q (w 0x7ec2b983d71036 0x1974160882c8b8b 0x5a410f890305b6 0xcec19e82fd0736) (w 0x3841e8812b00be 0x1dfc3e781fb0b8a 0x162c2d98073054a 0xeb427e86d104b6)) (q (w 0x105c20a86290cc2 0x19cc4b082950832 0x2262039c96101b2 0x12c10fc19b0ae6) (w 0x253c13c8463040e 0xcea025c3ad07ae 0x171617f83c90042 0x16fa35bc2ff1329)))))))) (q (q (q (q (q (q (q (w 0xf1419b870f86c2 0x1ce03980908efb 0x1cb4160882911b1 0x87a3e8c65d0ce6) (w 0x26ec1bf8463040e 0xf4c02482c90a4a 0x87e14a872f075a 0x1cbc1e980e10fa2)) (q (w 0xa5404883ad00e6 0x25a426b88c680e7 0x1cac0c482650f9e 0x14da3e8c2410306) (w 0xc1440fc0bf018a 0xb9c368860d0632 0xc1614a83ad07ae 0x20b630387d10bdd))) (q (q (w 0x187c4164837903e 0x20dc1e486eb0662 0x1b4420b80730632 0xa541d683d705ce) (w 0xcc6182810f0212 0x112c22380271199 0x187e30c861b086e 0x186c380881f11e5)) (q (w 0x18dc4b1881b0632 0x1b440398331060a 0xa541d683d705ce 0xcc64b18712860b) (w 0x47c0f281df05c1 0xd8443f833f02f6 0x149c1e2834d0ac2 0xc643758709103e)))) (q (q (q (w 0x105c1d680bf018a 0x188c31b82e70832 0x177c0488073052a 0xf5c18286a50c46) (w 0x1adc1e44305875a 0xeb4368881f105b 0x1fc14a8419082e 0x183435280e901ca)) (q (w 0x15a430f4837860a 0x184430c86d105fa 0x24144e04853852a 0xa54429811b018a) (w 0xc1407089630c6e 0x2522429c073106e 0x218e30c861b0c66 0x51412f81390eb1))) (q (q (w 0x1d6649c882f0f9e 0x15cc43189c1060e 0xf2420382e50da2 0x10541d688530e8a) (w 0x258c31b83d1052a 0x1cc41b830501c2 0xb74148857a90a7 0x15b428e851909aa)) (q (w 0x1c4c24b83e9086e 0xf441d681190e12 0xb9435b429181ca 0xa4428cc3c9092f) (w 0x214c31180e501d2 0x38441b863712c6 0x1cc04883ad060a 0xa4614a8419082e))))) (q (q (q (q (w 0xa5416484190095 0x143c4c989028097 0x186430f844d08b6 0x144c0f18902860b) (w 0x5a2226c4fd0562 0x1f3c133457b895e 0x13544b9823103f6 0x6142bd84390a02)) (q (w 0xf14182843d09e6 0x1cc1d68029004e 0x15a43ab80eb0c0e 0xb242d786d10a6e) (w 0x16942f2804b01de 0x106420b84fd04b6 0x244148844d0c4e 0x105c1d6882d052a))) (q (q (w 0xb242d786270832 0x24402580ef052a 0xd8419b43058522 0xeb435b877c889b) (w 0x16bc3138419082e 0xa5407783d10592 0xa44048804b060a 0xa1c3e787648523)) (q (w 0x68c087882f12d2 0x183431e824105a6 0x3a435b43058c0e 0x105418285df01ca) (w 0xf241728419082e 0xc1614a83ad0176 0x12c2d780ef0d6d 0xf2417283050592)))) (q (q (q (w 0x2441d682910176 0xa5420c841700e6 0x1ea417e84a28523 0x16942ed83c312e2) (w 0x1f3a182c4fd04b6 0x17ac037872b0c82 0x18c434e86890c26 0x1f442f6457b882a)) (q (w 0x1f0c23c45db8c92 0x176c27b81a50506 0x29405484d5086a 0x184c2f645db8482) (w 0x3fc4b145e58c92 0x176c065801f0bca 0xc4440d857b053e 0x45c27e841507ae))) (q (q (w 0x3c400080ca8af7 0xf14203857b014e 0x105c03983ad060a 0x1b442a885470832) (w 0x24414881170c22 0x3fc3ac457b852a 0x184a2edc2fd1056 0x101c2ed45e58032)) (q (w 0xeb42bd87450792 0x15ee1488073082a 0x17c09580ff0d49 0x18442df8361067e) (w 0x10419d45db822e 0x176a020c31907ae 0xa5420c84170786 0x1c22309c57b0522)))))) (q (q (q (q (q (w 0x15ec03982fd11c6 0xeb430983c505ea 0x187e31b883c8c27 0x121c09587e70d39) (w 0x20742f5845500de 0x1a24279818508ee 0xbd41d6861f0f76 0xeb42bd86130792)) (q (w 0xa4406c80730522 0x17144b783c8890f 0xb242d783ad0d6e 0xf440778091052a) (w 0x1844243804b8096 0x105c20c8291022e 0x1e3a077c2950122 0x3c4165854b1196))) (q (q (w 0xb9c44084fd0e5a 0x1cbc1d683d30092 0x82c2594291852a 0xd0c10b8721090f) (w 0x15441e285db0b72 0x152407882ff0a9a 0xf4c18b804905ce 0x262439780a70522)) (q (w 0x3bc08b8295075a 0x102444f40f18122 0x152e17383ad09fa 0x1bc2f586370ba1) (w 0x1524052812b0d12 0x124173811701c2 0x3c41e482ff05fa 0x3bc39783ad07a6)))) (q (q (q (w 0x21aa052c0d900e6 0xa44204834d018a 0xf4c17384fd04b6 0xeb41e480a7078a) (w 0x1a92078c2950e5e 0x186a148c0e10662 0xa42198c60d12c6 0xf4c397831701e2)) (q (w 0xa4614a83ad1312 0x161c2a6c5ad0b2d 0xbfc17e86eb10d6 0xc5c198829101ca) (w 0xb9c070888100e6 0x1cbc1d683d30092 0x29414a809101de 0x1d3c1bf80f080e7))) (q (q (w 0x29614a83ad07a6 0x244077821f00e5 0x196c07f87fe80e7 0x1b4434640e58cee) (w 0x104072860b103e 0x2ec03984150cf6 0xa541e284070792 0xc1434640e5875a)) (q (w 0x106420b867b0122 0x3be0728073052a 0x7439989ab12d1 0x18b43ff80d701a2) (w 0x3bc3a2840701fe 0x105433b865b0f6e 0x3be07282f500e6 0xd34438886b07ad))))) (q (q (q (q (w 0xeb417f82f70f6e 0x394077860b0cf6 0x196c33b84170832 0x148a072c073052a) (w 0xa0422582c10992 0x26440d28683004e 0x196c33d86c110e2 0x12407080730cee)) (q (w 0x1cbc1d683c907a6 0x3be08b829501ca 0x1354255843508f1 0x6943628503042e) (w 0xcfc360836109ee 0x12341e983110cf6 0x46c40f85870b86 0x29c077860b018a))) (q (q (w 0x19ec1e483c5014a 0x220403986770cb6 0x1cbc1d683d30092 0x29614a809101ca) (w 0xf4c05288710f6d 0x196c1d6867701ca 0x106402540a580e6 0x19ec052821f082e)) (q (w 0x12e14a809100e6 0xd8419f805f127d 0x1041e480bb0016 0xa5420b804b075a) (w 0x102c3114073822e 0x1041e480c70016 0xa5420b804b075a 0x2c20586a48123)))) (q (q (q (w 0x12c1d680410792 0x2440398117082e 0x2e1d683c5052a 0xb6a020c1e704a5) (w 0x5f2039c5211326 0xabc12c851303ce 0x25a43da81da8123 0x18d440389ab014b)) (q (w 0xeb427e8091105e 0xf0c17a804b052a 0x39617e82ff01fe 0x16fa077c9ab03b5) (w 0xd941a6856901ca 0xb9414a8419082e 0xb6a072c4150016 0x10fc0ca40f190ce))) (q (q (w 0x135412d87a9032b 0x1d1412682b30556 0xa541d684fd0efe 0x54a148c2e50096) (w 0x17844d5813712d2 0xa7c07f82f5107a 0x2ec499806f0caa 0xa4420a80ff0e8a)) (q (w 0x105c20c800b01ca 0xd942df40e5852a 0xa541728419082e 0x1bac11b854a8523) (w 0x1a42182c2fd05ca 0x13f417f82fd0122 0xa5417286d10ad2 0x2c1e180e50096))))))) (q (q (q (q (q (q (w 0xaac0ca84d48663 0x1d143d48955049a 0x96c19881958efe 0x105c02583ad09fa) (w 0xa5400582e50832 0x183a072c0e50d4a 0xc1404883d71382 0x96c20b82ff05fa)) (q (w 0x1b442b483ad09fa 0x26f2048c3c305ca 0x144c12c81e70056 0x3940484331855e) (w 0x65414a804b0016 0x2c1728419082e 0x12c14a84fd04b6 0xa440054091875a))) (q (q (w 0xdc431142918122 0x3941d6804b0522 0xcc432f40918122 0x1b442b481950786) (w 0x12c1d684fd04b6 0x2c1728419082e 0x2443398091052a 0x32429688ca8017)) (q (w 0x2461e483c50182 0x164c149833105a1 0x232c2c585a50aca 0x13f412d83c30812) (w 0x1d3c1bf80910416 0xeb431583d30092 0x304064897881cb 0x1dfc1e389551082)))) (q (q (q (w 0x1d3c024820b01ca 0x1cb4315872f07a6 0x12c14a83ad09fa 0x69435940e58016) (w 0x3240248548832b 0xf241e980c70182 0x12c1d6862b0e5e 0xe1440842918016)) (q (w 0x234c2a482ad046e 0x1d3420782cb0a06 0x1241b282e5075a 0xc5c17e82ff1102) (w 0x65428188848527 0x85a0cac2e5081e 0x103c165886b1132 0xd94172874d0526))) (q (q (w 0xa544c4831705fe 0x2c39783ad07a6 0xc5c0ca42938096 0x6561d683d301c2) (w 0xcc62ba859305a1 0xa5439782930329 0x1a9414880e50016 0x107439740e581ca)) (q (w 0xeb41e383710016 0xf22072c04b01ca 0x12c419829306ae 0xf4c0248961012e) (w 0x2c072872f075a 0x2442048304832b 0xeb44c484fd04b6 0x3940ca865e8123))))) (q (q (q (q (w 0x6541ab83c6832b 0xf4c02480970096 0x2c072872f075a 0x25e0f2817c8017) (w 0x13542d689871319 0x146c16685750c96 0x9d42b685730406 0xf4418b846104ee)) (q (w 0x9ac03f8233075a 0x11341a640e58832 0x171407685370d6e 0xeb44bb80e507ae) (w 0x12c005826b00fe 0x39614a8419082e 0x1c8410b82cf0965 0x179c135807f0b7e))) (q (q (w 0x1e744d18524832b 0x2640f081d8842f 0xb3c16680810af2 0xdac19f8067042e) (w 0x15b40ae819506c2 0x14ac29e855b0a76 0x3244bf852d0a4e 0x262410f82330792)) (q (w 0x1d2c14a8091062e 0x1cbc07683ad12ee 0x2c135807f0096 0x1adc29b854c80cf) (w 0x19c040c2ff05fa 0x8cc14a8989062e 0x9ac03f83ad12ee 0x12c39780ed0e96)))) (q (q (q (w 0x394005886f0016 0x105c20c86b680cf 0x1fc4bb83c5052a 0x19c1e380c104d6) (w 0x246025800b075a 0xf1c04887950e95 0x25dc1198067078a 0xa54135807f075a)) (q (w 0x26da005c00b0096 0x1e6c290870d0582 0x12e2498491092a 0x6440d284670e19) (w 0x1c0a033c4930922 0x1c344a58091857e 0x124c248848f0f36 0x1c0a04cc00b0cda))) (q (q (w 0x1e6c38682fd0ae2 0x2c33684930922 0x2ec47c40e585ea 0x3b644883c90e06) (w 0x224407684f30e05 0x125426a823101ca 0x1a1c1d6866d0926 0x1fe414b40e58016)) (q (w 0x1244025879b0132 0x8cc34f80670462 0x124c1d6849509aa 0x2e005866d01ca) (w 0x1b62025c0ff025d 0x11d2033c10f0212 0x202c23a409984fe 0x3b60f482b481cb)))))) (q (q (q (w 0x71a0aec435119d 0x7c29941959336 0x85e032860083b3 0x87e07b80fd0db1) (w 0x198a13fc4b908e1 0xe9433142918822 0x259c1314293873e 0xa5612280d5026e)) (q (w 0xcda14bc4270cc5 0x1a404d42b586c6 0x1bc03585e08137 0xd5e0b38450860b) (w 0xd8606c87cf04bd 0x1154228803b02cd 0x138427282650077 0x26e114809a82cf))) (q (w 0x6a07bc0f70039 0x1cf21b5c4110826 0x104c148437182b2 0xe3c45e81948523) (w 0x247c4b582470e76 0x195834a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,991299),(5,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,810728206269186100),(22,936845489248256133),(23,32040223829836485148057604),(28,8781695141208258961583),(29,9003056068993060470933),(32,490925348289396781),(37,118759537975444),(46,7305658333200229924999),(51,100615448461432),(57,906210496653136089734894305340),(63,1491011),(64,172881056735797143739716478868297747677190),(72,8412201745202163761237),(75,1315106070867517444),(76,74357498236005668575559814),(77,95119098388615),(82,8191178623127905386646),(86,155037179535383),(89,91813382119446),(114,609136625549358419929361334407),(118,32947139582506186584784942),(119,8449491593552198967458),(120,4686022469615054454831),(121,1744450652739608897723787269685252),(123,6641517000300547833908),(138,968374537145360519),(174,1076485112491466790),(176,8523395679932774629529),(177,1040449722765156487),(178,490949539357368390),(179,9113790578280315134116),(180,170158797759884624772029103481517764886572),(187,454899300049461268),(189,1315079681447600132),(190,1315106069726666756),(196,12148121733),(199,73752887527039391577047177),(202,70126220897281482859757718),(204,32038674285319895036256262),(205,1324114368627269638),(214,819750800968704134),(215,554003234286264358),(216,1035923583082487942),(217,69827377856572),(219,20771439044079435217917081348699865134),(220,92919001432197),(222,2109625644049131934423140899274756),(232,1806001728584532012),(234,144296838723723622877905568947629688242180),(235,468430991934283783),(236,1824030971037630470),(237,102266259734690),(245,105015844151461),(247,1098977826827509908),(248,95118830026900),(249,8191345249715840270484),(255,3837386668333064380454),(258,30239925592079),(260,441397847687389234),(267,79172890468361),(271,84122774044792),(273,69827377520690),(286,36889728135230052999505550502311526452),(287,4612176961917619044372),(301,563017029469773901),(302,1108012515215138985),(303,103366241058964),(308,1107989974220185750),(310,314474553411778489919564587063),(317,311994441502525245713119985710),(319,9076843046387410395302),(320,104465886920854),(324,382835107532316694),(328,14832746616),(329,119860794368120),(330,103366240944275),(331,122610177900664),(335,824251650810216583),(337,4990047236500344315675665480597638),(346,490949539155984452),(347,37480611406061045989883948),(348,37480611392548597437677612),(351,486445941139456085),(361,104465886945415),(363,391851654649405465),(369,80273342496835),(374,887298196832829572),(375,896305396087570564),(376,950348591616016516),(377,124804368744580),(385,68726255427661),(386,761192459464155260),(388,11953940565911115702276),(389,122060287901901),(390,13691822212),(391,15302434948),(399,1012666085185398941849200246788),(400,12027736550504854511622),(405,468430992672546863),(406,126457663250566),(408,32038895686787773938122796),(409,468429892288667684),(416,47834259185671),(419,134152566628500),(422,15053020595190753755202),(424,923326993851793540),(425,382843355748802585),(426,932334193106534532),(427,73753035317191153592598660),(428,986377388634980484),(429,52232909922372),(432,815247201072857241),(437,14832746643),(440,35735805804561),(448,38387453479846891496267846),(450,1842030525603495980),(451,1643872141999194156),(452,990910679707410631),(453,999914030134444182),(454,126457663250575),(476,14757823148216879308818),(493,441403896880578610),(494,572025878461669447),(495,84114183200777),(497,999917878962077846),(498,8560104494653659881605),(500,495453140528439366),(508,32039965692530637859733531),(510,563000534983155748),(512,572025877991931983),(514,1126021967331868826),(534,32039854998555396720312336),(536,454910295635566617),(540,222108194734179),(548,468429893160902701),(550,468425493705179204),(553,1062977070777794724),(555,9003042556542897651821),(556,2028404388097684947838993942331398),(566,1652879341253935148),(569,1071984270166769830),(571,1031423831812808851),(579,1648378493358686271),(587,32039855016569794759639046),(588,1819482839713095684),(589,68725584339012),(593,1639370194458083372),(594,37480722203628425615786028),(602,1648386740299874350),(606,131407076188334),(609,571992890495352854),(610,144296838723706290810587421937615168020501),(640,563003834994483255),(643,468430992873914404),(644,74357940935341591244529847),(651,463918595878346759),(652,262470492295757778017409187846),(659,1751936540138848260),(660,68725584339004),(661,1769950938648330244),(662,1787965337157812228),(663,414377898519330836),(664,1751958533056086060),(665,1823994134176776196),(666,3318039),(667,1842008532686258180),(668,81919790981188),(672,3252501),(674,3318037),(675,3350805),(679,262470492037476332793191841836),(681,3186971),(682,3219739),(683,3350811),(686,3318049),(687,3350817),(689,3219749),(690,3252517),(692,3350821),(693,3186983),(695,3252519),(696,1040457421158785193),(697,3350823),(698,1769972931565568044),(699,14646976032994075500562),(700,1783483730447679532),(702,1819512527466643500),(703,1108020211259728038),(706,3350833),(708,14352044320389790793794),(709,14499618272979467206722),(710,14794766178158820032578),(711,8389484636),(712,563017030409134125),(714,3350847),(717,3318085),(720,3252551),(721,15053002578593220976646),(722,14942340130748496445506),(723,14647120165776485146642),(724,14610298737421724516418),(725,218259904036963),(726,224307217989731),(727,47832917008403),(730,3318097),(733,3318109),(734,262474119626695511910847709250),(735,37480611536681379444654146),(736,3318111),(741,80273342496875),(742,92368775725188),(744,1026900988382969956),(745,80273342496852),(746,80273342496832),(751,391859898503315476),(752,80273342496892),(753,80273342496894),(754,999920073824174227),(756,963850593599782998),(757,819735405523927094),(758,1035908187637710950),(759,684627416702812184),(760,1040435979809554582),(764,571992890495377430),(767,68726255476821),(776,548888),(787,5839020087),(789,5704802357),(791,544992186539229222),(793,544992186538844167),(795,1031424932129874068),(796,3837377668281373466660),(802,14905446628856040955950),(806,2150098844208105591415719610859524),(807,4095641094161963606038),(809,135802303979668),(811,544994935452770340),(817,119860593524856),(823,68726725025851),(830,8560329705973257527462),(836,92919001415815),(841,4685864843627626668057),(842,8560329705973257527465),(848,572024230267854903),(853,32989040254996),(868,125352781979717),(870,9002835366219214913669),(871,119860593524820),(873,125352782274665),(874,1026920778719633462),(876,80273342496888),(878,125352446599252),(880,63777589254200074196631684),(892,74357498236005667501957255),(898,2150192936718957399751202279915528),(903,37480611536681379645997122),(908,7181320242),(910,123315119627687931564097602),(916,56631157776466),(917,103366241099909),(918,69827377741886),(920,563009333223923780),(922,69825901322327),(923,382838957366747161),(924,3837386676579804168214),(925,1071984270166614182),(927,67623992074276),(928,112163542253718),(929,34088551882774),(931,103366240919692),(932,12950091770787864870978),(935,69827377872990),(936,135254360342681),(937,468429891147554852),(938,47834460618772),(939,69827377872958),(941,68726725238869),(942,572025878461554743),(943,571993285661066193087746924678),(944,163422896224259102404061036553),(945,30240126828564),(947,134153036538003),(948,1098981675453816980),(949,945856537129287827),(950,8781695141206178586793),(951,855784546259771542),(952,571992890495336480),(953,118761685827734),(954,116010759012502),(955,46733808001044),(956,122060488753294),(957,118209782243481),(959,69827377725500),(960,571992890495352870),(961,118757524570245),(962,74357940935341591244529842),(963,13540387581146570522690),(964,274854729019115366590001463342),(965,69826370871355),(966,262468981064678267941168398340),(968,563017030878896181),(969,32989040255012),(971,103912238432364),(972,55531511914578),(973,495453140528414807),(974,34088551882790),(975,999899184512549006),(976,130300517498972),(977,68725181653069),(978,74357940741665912989597844),(979,1026919679208005684),(980,69827377856604),(981,571992890495377446),(982,4612100396326712680473),(983,125350030385216),(984,117661570228358),(985,4612068860133533720601),(987,1026919676791791668),(988,1071984268623085677),(989,1026920776303419446),(990,563017029805252677),(991,1031427681043259561),(992,1918569481602930360324),(994,382836208453320729),(995,118207633948726),(996,67623992074260),(997,6641584539998488272921),(998,4612172464368527114300),(999,103915996954786),(1001,68725651431484),(1002,563000536661000252),(1003,247715573369307155),(1004,382835108740366361),(1005,108307600261140),(1006,69825297104947),(1007,391858252256043033),(1008,1107986125795016767),(1009,127004800712758),(1010,9003056068993060806820),(1012,30240126844950),(1013,47833453846550),(1014,238708374114467845),(1015,936845491127328910),(1016,563000534983155732),(1017,936843839980814476),(1018,88255422209552704338296836),(1019,81919790981202),(1021,122055858217102),(1022,70126147029229946415054908),(1024,47834460635158),(1025,4058752127208035762198),(1026,936845491261546632),(1028,468430992873758767),(1029,1107994922022486151),(1030,314470321470415540720478142508),(1031,135802303979684),(1033,118757524684933),(1034,454892702778163205),(1035,56631157776406),(1036,103366240837765),(1037,56630687973398),(1038,124806717800596),(1039,15089819494548301324294),(1040,9076622340863510519943),(1041,999903582626168977),(1042,1031423832416747653),(1043,1107986125795221654),(1044,1040435979809628310),(1048,96766755176584),(1050,56631627538470),(1052,56630687997974),(1053,9076870068535266418886),(1055,125352648056937),(1057,1098981675319574661),(1058,68726725271643),(1059,382843355748802580),(1060,14647012062339038109700),(1061,815233455163998292),(1062,14429888659),(1063,119860794368133),(1064,34088551653395),(1066,8191327264457945718919),(1067,45633893752854),(1068,25389877416323669033009156),(1069,609131789255712075314554159166),(1070,936845489248206981),(1071,69822679752751),(1072,876604),(1074,68725651243067),(1075,69827176046639),(1076,1040432130579153043),(1077,15089828501747556081668),(1078,69823657410009289765077124),(1079,423386199433338905),(1081,563000535318634528),(1082,68725651284027),(1083,468430992672219143),(1084,463918596079673369),(1085,468430992672809039),(1086,486445941273698372),(1088,69825297129531),(1089,56630687506451),(1091,572025876515348512),(1092,37782953708079925550268453),(1093,108312969494662),(1094,37782769240639187515318308),(1095,9076766462650871070886),(1097,69826370846779),(1098,33539064520742),(1099,269902968788186869195566759980),(1101,9076843046387410460847),(1102,981902380337037398),(1104,468429891281420293),(1106,116004651442244),(1107,495453140528439383),(1108,108308875231240),(1109,9076798001593969074199),(1110,609136625549340423124380074134),(1111,1040435979809603750),(1112,114360954527884),(1113,31435871794158843363450912),(1114,563007134804754509),(1115,71939646596776409689276550),(1116,119860593524860),(1117,468430991464718404),(1118,102266461036706),(1119,144296838723706290810476723457673614475268),(1120,468430992672694351),(1121,1765480330611507246),(1122,292766964148019217),(1124,68723436593188),(1125,119688268305299409180672066),(1128,980486293956976729561779175490),(1130,126457663250599),(1131,8191282194922742087814),(1133,468429892288561160),(1134,74357129233564152391721113),(1135,119860593524904),(1136,126455112474729),(1138,9003056068993060610221),(1139,92369245610118),(1140,9003074085041173471396),(1141,99517077823622),(1142,981897982156111924),(1143,468429893161099300),(1144,56631627522084),(1145,55531042127892),(1146,125906229543045),(1147,52232909922324),(1149,68726724976693),(1150,1324087980348203017),(1152,423386199231766547),(1153,571992890830938160),(1154,6979870728),(1155,549493036112338997),(1156,67074706038837),(1157,1031427680908943508),(1158,5839020054),(1159,1031423832416788613),(1160,112711754195080),(1161,75323526398020),(1162,17593863929873),(1163,84122639843448),(1165,1062977070777794597),(1166,8560113501852780404871),(1168,9076798002144061571207),(1169,968358042658701438),(1170,999917878962151559),(1171,9076798003793396162710),(1172,9076838537839242788999),(1173,73753035317191154062360708),(1174,1108001519562055830),(1175,1107986124788383891),(1176,1648386740299874343),(1177,84122706968597),(1178,14647012043646870560774),(1179,463918594536169497),(1182,1324114369768120326),(1184,544996034964373574),(1185,999908531435126919),(1186,117661570228375),(1187,1099004218327802025),(1188,88859885128368867582066694),(1189,1040457421293019305),(1190,15089819494550180372486),(1191,572017629976780822),(1192,108307734503444),(1193,391859900516605972),(1194,563017029805056045),(1195,10847144930335655092230),(1196,563000534513369133),(1198,100617059377302),(1199,563017029335531597),(1201,1040432131384615062),(1202,121504558719036),(1204,105015642783906),(1206,972895729159970963),(1209,2576128491667288936085707345477676),(1210,544991085618315332),(1211,391858251249393671),(1212,262463237744553761983627837444),(1213,936844939492425864),(1214,1315079681447600149),(1215,123615875171906914477318165),(1216,999917878961954963),(1217,32039965719555534293139522),(1218,549710667369995814319500083332),(1220,69824827506767),(1221,1044961020786090148),(1223,14647106646730057334788),(1225,1648378493358686257),(1227,32040297616812779986280454),(1228,1071983720276615337),(1230,9076870068535266394247),(1231,57180980633668),(1232,99516071198856),(1234,382835107062530056),(1235,1071984270166507591),(1236,33551602663459632861003820),(1237,125907236135081),(1238,423386199232012307),(1239,468421095188398085),(1240,14905541226988472623148),(1241,999908530898452615),(1244,88859885128367218314625047),(1245,572008833883758630),(1247,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716051,get4 s2716051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c21e8c4190eb9 0x1f243c840f18596 0x18409143d7855e 0x10762558472881f) (w 0x10fe296801f0ba1 0x1152225c2af0d55 0xbba230c4d709c2 0x10242a7448d9016)) (q (w 0x110c1e444b38816 0xe1e1c384a28887 0x25e225cc2af06a5 0xc4420e451b832e) (w 0xf1c17b85be883b 0xab40be453b8792 0x24ca12bc25504ae 0x9fc0ed453d81fe))) (q (q (w 0x25a414584ed048e 0xbd4423454989ee 0x153605882868a97 0x1c1a2a8c0bb0fb5) (w 0x25c39b455b88a6 0x241c34340978f8a 0x89e11388048af7 0x20322c3c1910839)) (q (w 0x164e291851f058a 0x23a22cbc96902ad 0x7dc0a045b9890a 0x170e4b485f083ef) (w 0x26c22e2c5330c89 0x90448745db8b4a 0x184e27b889a8be3 0x22b2174c2e90f19)))) (q (q (q (w 0xd1c3d2461f89ea 0x58621281608c63 0x9b20b3c4d702cd 0x64c0ff426d89fa) (w 0x18d6002895683ff 0x65231ec2cd1125 0xb9404041958912 0x190623f88a68103)) (q (w 0x17920b0c3ed02c1 0x56448a45e581a2 0xa5e21082968c97 0x252c0ca838f1289) (w 0x208c05246b79332 0x124c04846c192d2 0x120c3344091891e 0x1b4616c87c88d8b))) (q (q (w 0x19721b6c36d0619 0x11f438a46eb8592 0x120438047218e16 0x1cce24086848e5f) (w 0xb24119897708b1 0x1cf6240869c88b3 0x191a397c4830e5d 0x3f407b46478906)) (q (w 0x9640bc864c81ef 0x3a41ea417782ee 0x5bc0b682868c9b 0x1d2e118828a8e8b) (w 0x170e27b87450b85 0x4ec0a5884f0139 0x55a3a6c1430297 0x76a3acc427010e))))) (q (q (q (q (w 0x13dc15142118422 0xbbc34a42a3834a 0x1dc0a5469585e6 0x205418087528297) (w 0x8d412a417982f2 0x12ac4d382d68ea7 0x3ac05980eb129e 0xe7e1cf86ce8167)) (q (w 0x1d96482811b1219 0xc223bec3110729 0xecc1ea45998b32 0x14fc06643d5882e) (w 0x26b2066c6110a4e 0x3e4434453f876a 0x1e3e041809c8f1b 0xa0a0adc55f02b5))) (q (q (w 0x22ba2afc4e309de 0x121c28f47958356 0x1244320870c890f 0x162c10388c28f4b) (w 0x19063d28641106a 0x1c523d2c4830d61 0x21ac2ce47b58902 0x1f0e42b881a8b3b)) (q (w 0x24023e4c0631141 0x220c0de43b5876a 0x147440141bd862e 0x1f4607582d7102e) (w 0x3323edc2c90165 0x14c42c047e7814e 0x1bac33a45818442 0x141416685228dd7)))) (q (q (q (w 0x1a1c3c886b48ff3 0x12de25b883a8fff 0x106c16885950b9d 0xd2c0e681cf0692) (w 0x73624a848f0f22 0x73434381130fc1 0x13e424887570e9e 0x1c6c38f869f0dee)) (q (w 0x73e19683ea839b 0x2502168c1130509 0x1e421a4c4930922 0x232c066434b893a) (w 0x10ca066c6110a5a 0xa2a1c5c4270716 0xd9c2514595820e 0xe4c026808c86cf))) (q (q (w 0x1360948153029e 0x11c4237805b0359 0xbf423f887c80b7 0x54e26b857e8253) (w 0xf4a1c9c77b0c85 0x15e220ec74f083a 0x216a2bfc87310ea 0x139e26f84e709f6)) (q (w 0x494021804508d1 0xbc41f044fb8c66 0xd2c22943e185de 0x96412a8173099a) (w 0xb2432c434b855e 0x6416085950bd6 0x13d400a800f02de 0x1d5c32c416f82da)))))) (q (q (q (q (q (w 0x5c427a84710956 0x192432a816f02da 0x5b400a809882df 0x1184323409982e2) (w 0x18fc1a7800b061a 0xb243ab84ab116e 0x26427b86590bd6 0x5ac32a816f0c86)) (q (w 0x19242ea817102da 0x5b600c8015001e 0x18a20b7c3650899 0x5b60b686490912) (w 0x106a226c3691305 0x19262ff85958e92 0x174a3a4c2c9129d 0x3c00c84810016))) (q (q (w 0x1944303816d002a 0x1f8646088ba8ef7 0x5400780190ba5 0xd1e1a3862c9007) (w 0x1d42402c0d90c59 0x20141a384d709b6 0x5400780190bd2 0x3ca402c6070ef6)) (q (w 0x3ce11980c10192 0x1952403c37d0a9d 0x3c2f586ab055e 0x3ca405c019002a) (w 0x18ec16487ab032e 0x200c2ea816d1016 0x1dec40283930bd6 0x5400786070ca2)))) (q (q (q (w 0x5400785e30032 0xb242f1416d8032 0x181e17e85d08727 0xf8c46b839102a1) (w 0x5c40b587e487c7 0x1334286825482e3 0xecc20b864c8c77 0x31c05e840d0a66)) (q (w 0x1b02206c5bb0186 0x4043b945bb8226 0x101c28a464d87da 0x2fc06285328ee7) (w 0x1f9620f89208ef7 0x200e06980db0bd1 0x2016035806f0bd1 0x202e21b832b1165))) (q (q (w 0x6f2199c3330789 0x12da0dec06300c2 0x78c17044b78646 0x39c09241e983d2) (w 0x10ec33e481180c2 0xddc1bc83d28cfb 0xc261af83089047 0x2612415c41f124d)) (q (w 0x13bc3a8482d884a 0x44408583e0905f 0xe8c47643e190da 0xc6c19d4833873a) (w 0xe9e1d388ec906f 0xfaa25bc4f5096d 0x14b241dc11309f2 0x237241ec06300c2))))) (q (q (q (q (w 0x18b40b0484189f2 0x215e04388ec90a7 0x148a25bc485096d 0x1141904487890e) (w 0x217242dc337067e 0x434143485d80da 0x131a431c4f90492 0x108c47648698916)) (q (w 0x78416f441f883e 0x202427d897883c3 0xdcc1864809886e 0x7b41084037806e) (w 0x8c3b141ed8536 0x1902108c7ed0186 0x864145437388b6 0x86627b81a90072))) (q (q (w 0xa2e120829b04c5 0x2d414580b71051 0x2c441440b589e6 0x13c414e82a10ed2) (w 0x90421d84f7016a 0xec13340b189e6 0x76c0c5845103ea 0x13cc120843b0352)) (q (w 0x153205ac0b10032 0x2d627b80b50482 0x62c22881f504cd 0x42410c40b789e6) (w 0x2c405a80b703b6 0x2c6120843b0032 0x13cc0c6803b1049 0x13dc0d580e4816b)))) (q (q (q (w 0x173205bc2410876 0x2d405880b70d2a 0x2392058c2410876 0xca437c40b589e6) (w 0x5c449540b789ee 0x10ec058800f02d6 0x1a02058c48509e6 0x39633f868b0016)) (q (w 0x153c1a6815b03d1 0xfcc3c4415b8c22 0x148c29082010706 0x1e441b4886105b6) (w 0x5ae157877f09fa 0x3b20c5c24703d5 0x6843e740ed851e 0xec0b3890b08e2))) (q (q (w 0x122421d84f3030a 0x1cc1b487868353 0xfcc27e877f0a26 0x1cb41c184fd0a2a) (w 0x24c41f440738eae 0x46416e41ab8c5e 0x9d449e827683d7 0x1dec1d888f28433)) (q (w 0x18c2b085670a4e 0x20ac427428b80c2 0x264c42f846c851f 0x1ea417d82b48537) (w 0x20342be816f0a66 0x78c289429d895e 0x9ca0f1c2b105b6 0xf3c11c850108be))))))) (q (q (q (q (q (q (w 0x16bc3e18417053a 0x9ac03f84910e5a 0xa72150c1d7062e 0x147429f87290766) (w 0xc5c0eb82a1059a 0x75e135807f0922 0x5bc3d4836302c9 0xa761dd87e482cb)) (q (w 0x236a150c4f9111d 0x13d41f042b58906 0x3b624780ec85f7 0xcca1b1c4911351) (w 0x163c2bf433385fa 0x3ce30880f2879f 0x20221f0c47d09f5 0x1204389446d88fa))) (q (q (w 0x1744081896289f7 0x6943c687a707ca 0x40e241847b1296 0x17c40c2891d0bd9) (w 0x40c342872f08ee 0xd82081c47b0902 0x12040b3869d04ba 0x40c33b86d5030a)) (q (w 0x15ec34f410388f6 0x1a320b3c4950926 0xd2a12ec623018e 0xf96005847b12a2) (w 0x26fc1fe849d1235 0xff615782f50786 0xb04070874b09a9 0xeb427e87571002)))) (q (q (q (w 0x14fe24787fe8927 0x131c238820f00b5 0x153629688d080b7 0x61431b855108a5) (w 0xa9424e81b28aa3 0x23122a8c7bf0aa2 0xe741ca457b8562 0x15fe05d8148872b)) (q (w 0x1ec400b80550ef1 0x1c642de84d480ab 0x15c40c283568b1f 0x124a1abc43b09e6) (w 0x266427b83110956 0x25343aa44939296 0x124c0b3834d092e 0x107412d8401082e))) (q (q (w 0x1334005847b075a 0x16f6315823709a2 0xf342de86b70d49 0xd5c0d3803f002a) (w 0x16f6005847b001a 0x17c61e686b70d4d 0x1692320c3cd0d6d 0x10e44c4841d082e)) (q (w 0x13f412d869589aa 0x190403f86a50d3e 0x11ec1d685f10b7a 0x10f400a845b0016) (w 0x59c34a45bd834e 0x11ec1d684fd04b6 0x17c603f845b0016 0x25fc31a80810ea9))))) (q (q (q (q (w 0x9ac03f82330ae6 0x972040c3ad1312 0xbdc3aa80bb0d12 0x16b44838503069a) (w 0xfc1d689890102 0x1c6c135807f087a 0x69c21e845b0be2 0x2c23d800d06ae)) (q (w 0x9762de826b0466 0x17c639383e50d79 0x15b410c80e11265 0x304312852b00d6) (w 0x9742f880c70192 0x16f4135823300fe 0x15212ec03f08b6 0x131c23984a7064e))) (q (q (w 0x4e42558833117a 0x19e40f986a10276 0x207c203860b01fa 0x125c3aa83c50176) (w 0x10e424986770476 0x105c2d2858f069a 0x96c20e8989082a 0x1a3c346867b09fa)) (q (w 0x69c1ab825d0d0e 0x2c23d83ad079a 0xfc006801508b6 0x7ec4d94055887a) (w 0x78c255836308e6 0x9ac22d82c90d42 0x105c2c7823909fa 0x1074200825b082a)))) (q (q (q (w 0x2c23d83ad09fa 0x197c135807f08b6 0x3f602a843d0ce6 0xd3440f812b0c11) (w 0x9b20f9c66d0176 0xfc0f98409082e 0xeb420084fd04b6 0x14402b86730c4e)) (q (w 0x125a02bc05501fa 0x163c11d80fd8cda 0x15c3aa83c70812 0x10f401f845b0c4e) (w 0x19cc20084fd04b6 0x196a02bc3ad00aa 0x3f20f9c65d0162 0xb94204858f046e))) (q (q (w 0xfc22d8755078e 0x100427e825b087a 0x9760f983ad0ce6 0x105c12688610699) (w 0x179c2d6848709aa 0x7cc12e862b129a 0x13f412d840100ae 0x10f401f845b075a)) (q (w 0x15433a80550ce6 0xb040b587a680ab 0x43c3ca86b112c6 0x15e36386c508b6) (w 0x31405d86890c31 0x8ec24b852d0eaa 0x163c11880570daa 0x120c38186c70b52)))))) (q (q (q (q (q (w 0x13f412d803f08b6 0xeb420e84170802 0x1b140d3883f08f6 0x15602a800b0da6) (w 0xf1402bc4070bc9 0x105c0dc84970ba2 0x20041e980e1014e 0x2c2418703075a)) (q (w 0x16bc2f2843e814f 0xf1416484071196 0x29c188832f0206 0x100432386c50d62) (w 0x1c0c1d6883f0da6 0x29e00584830d8e 0x17743d489550945 0x324060894d019a))) (q (q (w 0x69436a410389fa 0x1b1423d841d0eba 0x97420a80a684bb 0x96c02a81030d62) (w 0x20fc369840109fa 0x18643638703075a 0x125a053c00b0906 0x1024400858f015e)) (q (w 0xeb43aa83c7065e 0x2be005848304b6 0x179c1a68417090d 0x2bc40f80a684bb) (w 0x120c38186c704ba 0x13f412d83ad0802 0x116c00586d3107e 0x1b540708194814f)))) (q (q (q (w 0x29c18c83411002 0x2c1e686c50c8e 0x1dcc2f240a7875a 0x17ac1ab8677049a) (w 0x93605d812b00de 0x101c0dc85e50bd5 0xa8c306824d078e 0x154005847b079a)) (q (w 0x105440080e10876 0x10041e984170b1e 0x10f422d84fd04b6 0x1e42126c3ad014e) (w 0x2940ee865f0946 0x19742c486130bae 0x934314866d03e6 0x13f4200841704b6))) (q (q (w 0x29c21d843d08f6 0x105440080e10016 0x1a9a126c3ad07a6 0xd0412686750546) (w 0x11ec1d683cd0632 0x29c21d80550016 0xc64400424d800e 0x1a7a126c24d01d2)) (q (w 0x2ba136c66d0546 0x100427e875505ca 0x207c12e40af875a 0x31c0f982a300fe) (w 0x11ec1e6826d015e 0x1004005843b08b6 0xb9627e825b075a 0x48c40f86b50699))))) (q (q (q (q (w 0x1f6c4378335082e 0xb9431387df01d6 0xeb427e840104b6 0x29c02a800b08f6) (w 0x2fc2a642e5849a 0x254c189832f018a 0x19d415186a70fbe 0xf34172871f0dbe)) (q (w 0x154005847b075a 0x2fe12680a70876 0x114401984bf0391 0x15c40c283570352) (w 0xce20d4c43b09e6 0xc4c411821907be 0x14b429588cb0ada 0xff406480c1078a))) (q (q (w 0x6a4347823307ca 0x196422d847b075a 0x1af400586750e3e 0x189433a82a30d4e) (w 0x93421d805508f6 0xf3405380bf0c22 0x3dc11e42e58016 0x1d7400f8029082a)) (q (w 0x151c33c86350196 0x97405d81030ae6 0x11ec0d48167015e 0x2c308843d08b6) (w 0x13f412d83ad0802 0xd5a07bc26b02da 0x16bc3058537003e 0x1874164825d02d6)))) (q (q (q (w 0x2c23d80f70c1e 0xeb4200861108b6 0x173207bc4fd04b6 0x3f400f83c500ae) (w 0x16bc20a84170196 0xb243ae81030a8e 0x19b432f80af04ba 0x10f422d80f70c12)) (q (w 0x96c1d684010c22 0x6a433b405789fa 0x2bc08181f30546 0xf340b6805704da) (w 0x10ec21e845b08f6 0xeb4200800b0c22 0x15417284fd04b6 0x15e05380bf049a))) (q (q (w 0x3ba05fc71d04b9 0x15fc0a280370272 0x11640cd82a503f6 0x2ec21e86bb0f56) (w 0x14ac2b683c5080e 0xbdc3aa80c10192 0x1a941a08081017e 0x15421d83cd0546)) (q (w 0x1c9c1d689890e36 0x19cc0d4868d08b6 0x2c23d80a70caa 0x17b202ac0570db6) (w 0x7c30d84770d12 0x14dc05d881f0e66 0xd0431a80af0102 0x2fc2b9872f11c2)))))))) (q (q (q (q (q (q (q (w 0x1c3427e825b0d96 0x1ed427d83ad0802 0x15e005848100aa 0x1bc02681370bd9) (w 0x257414f804b011e 0xb140ad853d01fe 0x2ec29482c10596 0xf94157816b0f22)) (q (w 0x13f412d861b0d66 0x1ccc365870d0802 0x238402b873d0aa2 0x13ec1d6847b0e5e) (w 0x15400584810f6a 0x177c07480ae809b 0x1544399804d018e 0x120438680570e7a))) (q (q (w 0x1cbc470847b075a 0x2c02a87b509f6 0x6cc0f38792809b 0xfcc28a40558566) (w 0x39c40f405789fe 0x1f5a040c127024a 0x18c0308537103e 0x4340e740818102)) (q (w 0x1aba009c4f90026 0x29e35c86ad009a 0x20b2057c3110c99 0xfb4409813100a6) (w 0x165205fc1010c9a 0xdf41ee40e991ee 0xdec1bc874e81df 0x91c4a381da81ef)))) (q (q (q (w 0x82c23540fd89da 0xc2419d41038406 0x20f441b410d867a 0xec43f085a905d2) (w 0x8244284145875e 0x14c429382390156 0x9c0f387f50ac2 0x56e21b850710fa)) (q (w 0x1c8a0b3c13b0809 0x25b4182419b809a 0x1bbc0cd86fd0266 0x1bbc0cd86fd07da) (w 0xebc1d884968353 0x6a606c81a8839f 0x73e1e581cf078d 0x21f20d4c1a90ce5))) (q (q (w 0xda417441f388fa 0x82617e83cb11e6 0x8f6204840b0859 0x6ca123c81f0b45) (w 0x23b2126c4a10892 0x48a12ec29d10aa 0x9d2067c86b019e 0x1dec2be426d8fd6)) (q (w 0xa8e2598510853b 0x1d6a172c83d0249 0xba62ee834d0946 0x13f43d480ed0a29) (w 0xc1603d87f281db 0x1a2c184c04d0cfd 0xe5c3dc84468627 0x44c2a4822b12ea))))) (q (q (q (q (w 0x69423884350c5a 0x1a2c3d3831109ee 0x10f4244876d0f6e 0x109430f43198cfe) (w 0x19fc34582b50622 0x23cc3bd89b0864f 0xcbe26484cf0a42 0xcbc3d387b70fe9)) (q (w 0xc9c03180610516 0x12ac089854903ba 0x1a1c316843d0632 0x12240d2867f0cf6) (w 0x3f218cc68b0cf2 0x1d5c16082a109ba 0x266413f84ab0d1a 0x122418c86830876))) (q (q (w 0x1a0427b862d034a 0x3f632d868f0626 0xc4e07e88530c15 0xc4c32d862d0329) (w 0x3f607e860b01fe 0x18c14584cf0fe9 0x7e20cac12711e6 0x115c3414313806e)) (q (w 0x1e643d480310066 0x97400e80d7025a 0x13ac1d584db0616 0xfb421984070ea2) (w 0x20ac4c088330d1a 0x1a3c27c80ff07da 0x1ccc072842501ca 0x1cca06bc0fd0d16)))) (q (q (q (w 0x24b212ec68b01fa 0x974072811309f2 0xc661a787408617 0xfac18c89430659) (w 0x44c27c80fd0616 0xc2e12e80e5084a 0xbd43db89ab0cb5 0x21a218cc0650676)) (q (w 0xa2c3fa43278952 0x1edc21b87c9056a 0x1a2c33d83270d06 0x17d41d4822d0cb6) (w 0xfac18884bd0632 0x1a32116c0e50d0a 0x3140bd85651196 0x23cc3cc85070fc2))) (q (q (w 0x251c34187b7086e 0x196c0ee867b0d0e 0x8b426d83ab09d6 0x109418582d512d2) (w 0x182c07e86850c5a 0x39408984f901ae 0x80423540d784ba 0x39608182df03fa)) (q (w 0x11a206bc0d70cfd 0xeac26782771156 0xe841d340fd89a6 0x28403e8856845b) (w 0x8b411780710146 0x74037812c80e3 0x1c41f18137027e 0x104447688550202)))))) (q (q (q (q (q (w 0x59a00ec413083e 0x20cc1dd810109ce 0x19dc16484250866 0x7600e868f01ae) (w 0x74038c3090d01 0x1c200ec6790d16 0x196a038c68b07da 0xa7200ec071003a)) (q (w 0x56432588871022 0x1c616484fd03c6 0x106c1a185ff05d1 0xaa4481413f8b9e) (w 0x4fc2c283850442 0x78c25784ad00e2 0x1a3427e87570e5a 0xb24342867b0d0e))) (q (q (w 0x74305867f079a 0x1a3c06b86790cee 0x1d5c32782d680e3 0x19dc34080eb0d1a) (w 0x4641e4413f81ae 0xb24038813e845b 0x19e433b86850d1e 0x1c600e860b01ae)) (q (w 0x134c07388f70a31 0x1dc43c082790232 0x21441b1829b040e 0x6da09fc3830592) (w 0x4fc0e588750816 0x1d5c0f1872d0706 0xb2434684fd0cfe 0x19e433b867b0d0e)))) (q (q (q (w 0x116c00e860b01ae 0xcfa00ec68f00e2 0x39c207407180c6 0x14ec40f85ce81af) (w 0xe3209fc87b0836 0x120c37941b78722 0x9761b287bc8397 0xa6e21d84850169)) (q (w 0x141411c82cd0531 0x136c271863085af 0x2600486d68613 0x1bf4185c19b0ddd) (w 0x59e21081668633 0x12bc0c981ff0419 0x21220ffc2cf040a 0xaac43242058422))) (q (q (w 0x9dc101851a841b 0x54a101c2330e86 0x31c2974277833a 0xcb602686f0864f) (w 0x134367432f8dfe 0x13c1404335913a 0x134373404f80a2 0x79c12c43398dea)) (q (w 0xd3e15981b30683 0x7da0d4c1a90c45 0x7c60f8845103ea 0x10ca0fbc2b10709) (w 0xa3e2128113051e 0x3ca1abc0dd1095 0x8cc13a8273008e 0xd9617e866481e7))))) (q (q (q (q (w 0x15e21bdc7cf0039 0x265c3d5421d843a 0xe5e2c48598871b 0x10615980410a25) (w 0x17521d3c2f50695 0x72085c10b0222 0x30c09143d39086 0x65c14e406380c6)) (q (w 0x110c3ec429d8326 0xf7606384d1099e 0xb6050802d00e9 0x7203ac0d90039) (w 0x1dfc33a40d9848a 0xf7e441883c848b 0xf8e18b84810fa1 0xb843c881df0e7d))) (q (q (w 0xe7a1f2c2ad03d2 0xaf400e439f874a 0x5fe0bf801c857b 0x72130c2610039) (w 0x62400e426584ca 0x9a6134801c8313 0x72131c2630039 0x97c00e426784ce)) (q (w 0xff63a3801c84bf 0x37a200c72b0039 0x37400e40df8496 0x35606a801c81bb) (w 0x72069c0d30039 0x13cc00e40db81b6 0x60e0c1801c880b 0x72120c2410039)))) (q (q (q (w 0xaec00e42438486 0x6160c2801c8577 0x1f2a0c6c18d0039 0x206400e440f8496) (w 0x7be0f7801c882f 0x7220ec8270039 0x207400e441f904a 0x10e6426801c886b)) (q (w 0x720c7c18f0039 0x23d400e443f91d6 0x112631b801c8887 0x7222bc6530039) (w 0x203c00e445992da 0x11de414801c88e7 0x7214ac2950039 0xd8400e44878f7e))) (q (q (w 0x124e3b3801c86c3 0x72250c9a10039 0x92c29f40b18162 0x2d605a801c8497) (w 0x7225ec6cd0039 0x200c00e41a98352 0xc26184801c897f 0x721abc3570039)) (q (w 0x1ddc40a401d8536 0x134c3ec429b860e 0x9401183078792 0x1cb41c18594804b) (w 0xcf226ec4fd0a42 0x17a2273c0f701de 0x99a279c10f0212 0x115227fc2430576))))))) (q (q (q (q (q (q (w 0xaa40fb4519886a 0x146e16486ac83ef 0x14ae29987c90945 0x14c42be88450bae) (w 0x65c11c8165101a 0x12bc13c827508c6 0x120439688510eae 0x15f42ee852a8a5f)) (q (w 0x15c42282a903ee 0xe6a295c1650b2a 0xc0419f815b0c96 0x106c1a188450946) (w 0x175c2e48533107a 0x7442be85790b62 0x118c3c082390a62 0x120429780e70a56))) (q (q (w 0x1d5c25784ad07c6 0x1cb442884fd03c6 0x6cc02b844c82b7 0x65c0ec43018efe) (w 0xc44192862f0ba6 0x56c30a41d98d7e 0xf8400f885882b7 0x18542e981590c96)) (q (w 0x21c32680890bf6 0x12ac21281d9072a 0xaa42be82af0872 0x128c21b84d50476) (w 0x17740f18343108a 0x7dc2e7841b07f6 0x1ba425786bf0602 0x1cb43ab84ad079a)))) (q (q (q (w 0x56a044c4fd0592 0x104c1d1843307da 0x106c1f880890d9e 0xc0415781f70b9e) (w 0x1d5c39684ad095e 0x10941e686bf0dd2 0x146c05940898592 0x19941f186e70912)) (q (w 0x21742e940b38dc6 0x17ec1d4822f02c6 0xd8c42f82df02b2 0x10e427e81e30dce) (w 0xc04154816b0166 0xb2439687570706 0x22433286e90d7e 0x171c20d40898166))) (q (q (w 0x135429183fb0b4e 0x58e16586ba82b7 0x76642081070611 0x8ee26b84e504c9) (w 0xc061f3842b07d5 0xcca016c3a90059 0x128a192c2fd111a 0xabc28a879106d2)) (q (w 0x81c105879c8667 0x4ce03a81328417 0x17ca1cac4cd0a25 0x18a40ee857b0d82) (w 0xf8e02686648747 0x14821f3c0450a6d 0xa9c3a9420b8416 0xa041c588d487e3))))) (q (q (q (q (w 0xb0437581070c9a 0x13433383ed0e5a 0x182433986710cca 0xf8c338438b88b6) (w 0xc021fdc66707c7 0xd744af87410756 0x1984336838505d2 0xe8c33984fd0cca)) (q (w 0xb2c1608673084a 0x1bac08984f9058a 0x19cc396874f095a 0x197c1c583fb087a) (w 0x31c32543018cea 0x31c1d3835286bb 0x10943334385855e 0x1baa1c5c665009a))) (q (q (w 0x19941c2872d0162 0x121433986750cbe 0xe8e180866b0c12 0xbec0ab828f0119) (w 0x1bac3098107016e 0x18a4396838b0582 0x12dc27a84850876 0x134333865f07da)) (q (w 0xc0433586710cca 0x23633a86730746 0x1d5a05bc1df0f25 0x76a147c6750dd6) (w 0x13d421d80390a12 0xbee27481668073 0xbec278840302a9 0xe40d68213042a)))) (q (q (q (w 0x12a425388df0776 0x267404684150c52 0x10ec238846f0646 0x31c183403989ea) (w 0x2c44c083ed0c12 0xf4445836d00b6 0x113c22882f502e6 0x199404684150072)) (q (w 0xe627a843b133a 0xc9a01ec3ed1081 0x197a02dc0c7047e 0xf40aac609070a) (w 0x19cc26d808d082a 0xf63328039080a 0x8543f480e102ad 0xf432e81ad0426))) (q (q (w 0x11c40c88039080a 0x10ec0468415133a 0xa3c32f403989ea 0x10ca01ec0390956) (w 0x10540aa83ed0982 0x19cc01c8665011a 0xe4058803c8073 0x31c07940398ce6)) (q (w 0xe62428038807b 0x197a079c7570ce5 0x19ac25780f30596 0x78416e40f38072) (w 0xcfc18d893482ab 0xf143d181650762 0x1ea41b384a30796 0x23f419e41ad8902)))))) (q (q (q (q (q (w 0xdf41bc86a108d6 0x102c1f984b3101a 0x15e42ee856d035a 0xaa415881f70aea) (w 0xa820f0c4fd0902 0x1bac23582410322 0xd3c0f182c10a3a 0xe0c3c5421389fa)) (q (w 0x84a10ac897070e 0x16541be899f0786 0x15c3bf840b042a 0x19cc32f81e10366) (w 0x19b4338848101e6 0x23421e86650cc2 0xe601c866b079a 0x23643381fd035d))) (q (q (w 0x199a01cc0390ce9 0x19c43328039009a 0x19ac0fd81e08073 0x40419183910f3e) (w 0x76432e875d0c9a 0x1984336877f055e 0xe4203843d0cca 0x239c33883ed0846)) (q (w 0x19cc21183ed10aa 0xe4209841111be 0x3ce1f186670cea 0x63412f82a50489) (w 0xfc0e7418d8b9a 0x199433680bb087e 0x786257875683b3 0x6320fec42f0071)))) (q (q (q (w 0x101c304840f0872 0x7f449286650072 0x134333842303b2 0x104446f83750ce2) (w 0x101c339840f0826 0x199407986090072 0x1e7402387428073 0xe601c865e808f)) (q (w 0xa6a079c53904cd 0xc0c339418d8192 0x76601c86690cca 0x7f601c86c50ce1) (w 0x84e062877b0931 0x8fe1b8864b0c66 0xf2408e83af0e09 0x141c3198213032a))) (q (q (w 0x5120cac4370fc2 0x84e1e481230046 0x514339856511a1 0x65410980c502f6) (w 0x764330866d047e 0x141c0f384370fc2 0xd940f9866503fa 0x65601c86690ce2)) (q (w 0x31c0c681450791 0x1994330866d032a 0x19a421b81d906ca 0x12920a2c1fd0072) (w 0x211c1e482af075e 0xefc3e984a4831b 0xfdc2524195875e 0x6541e2888909aa))))) (q (q (q (q (w 0x79c0c68251049e 0x8c05782b4831b 0x126c1a685690fea 0x514304818d0ce6) (w 0x19c40f985070fc2 0x1994330866d086e 0x7f401c866906ca 0xc8415a40af83b2)) (q (w 0x167c3fa80010046 0xebc1a6858b0ad2 0xad20a2c4cf11de 0x4ca0cac33f06ee) (w 0x5ec145860907da 0x5140ca805f0046 0x133c477844703ce 0xf3433286610cda))) (q (q (w 0x76401c866906ca 0x8e0fe80af0ce2 0x151406580a91111 0x111c3fa85670516) (w 0x9c1b283c50cc2 0xe433488f30ce6 0x97a054c66503fa 0x2a422087cd054a)) (q (w 0x2ec0b9867306ca 0xe4334802311e6 0x1642054c66503fa 0x15a43fa817b0992) (w 0x126c0548195069a 0x198433680270ce6 0x8c47981d906ca 0x7f433880390cd2)))) (q (q (q (w 0xdc406540a98cca 0x168419080050092 0x32e465823d0a82 0x256049809505c1) (w 0xad406580010641 0x16cc42d839b012a 0x126c465858b0b42 0x32e0778674812b)) (q (w 0x32c4ba80f70ce9 0x2a43398325012a 0x19b401188f3078a 0xd941e686650cc2) (w 0x19c40ec80390cd2 0x1352011c1fd015e 0x1104285824f077e 0x1f3431c88470faa))) (q (q (w 0x19a41b28665055e 0x19cc01181fd0072 0xe628783ca8047 0x8e1fd80230cbd) (w 0x82a04ac18304bd 0xf4c36c40a9859e 0x257426b837b0926 0xb4c120865104d2)) (q (w 0x12f413b837a815f 0x2bc03380dd0802 0x1a436c40af8ca2 0x1852065c02300da) (w 0x112401141458016 0x12b420c838082f7 0x13430a41d981ee 0x6060c0802283fb))))))))) (q (q (q (q (q (q (q (q (w 0x1922105c48b0045 0x1d5c3d48383093e 0x1cb430e8611009a 0x13426e42138582) (w 0x1844109840b0812 0x2c2109c2c10c3a 0x8fe308845b02d6 0x6b2122c66f0545)) (q (w 0x143c0fb85790bba 0x102c44b41ad8552 0x9140d6877f00ae 0x148c29084ad095e) (w 0x13f430e861103c6 0x84c30c823f0c36 0x15e30a860f0582 0x18920d6c4870045))) (q (q (w 0x694011405780ae 0xcdc01083e6834b 0x1143e04213867e 0x8619f83370042) (w 0x149a11fc2c902d5 0x862122c0e301ce 0x9143f489a50086 0x10e04b85610ad6)) (q (w 0x25e34b804d0d31 0x16aa021c2330085 0x16a422080cd0a2e 0x1e4c3c8877f0a52) (w 0xabc27e825b120e 0xf4406080c9075a 0x8a064c2af0d56 0x60c01140cd8912)))) (q (q (q (w 0x7260e480228307 0x8a04ac0950045 0x1ac011417f82fe 0x69e0d3802280d7) (w 0x98a0c2c1850045 0x99210cc4d909da 0x8a069c0d301b2 0x68401140d9837e)) (q (w 0x25606d80948343 0xd8a06dc1c50045 0x1f7435081bf8706 0x9c3f341c5899a) (w 0x180402685fa848b 0xa7c2e9424f8bfa 0x8c40281b9009a 0x1dac02583ed0942))) (q (q (w 0x12e07f80750612 0x25a414384d703dd 0x6e6120804f00a2 0xc44b4823b04d1) (w 0x12c0dc86d90312 0x3fc25083090ed6 0x12e03a811702da 0x45612081150045)) (q (w 0xe7c03b803112f5 0x1340ac85d30bf6 0x424087804b03fa 0xd43a6824e8373) (w 0x185c2f481590062 0x12c08781090372 0x6e63b78022806b 0x25a40dc89650069))))) (q (q (q (q (w 0xd1c18c82a506f6 0x90422b823b03de 0x138c26f816709ae 0xd5a01ac4f9065e) (w 0x7be08784f3009a 0x9461ab804d0bd1 0x1e3a12dc1fd0c2d 0x53c00b813d074a)) (q (w 0x59c13e80510eb2 0x4f604184e309be 0xa044b4809b0045 0x540ac824f027a) (w 0x3540f7825104b6 0x12c27c803501ba 0x43c410878e806b 0xaf403d83fd0ba6))) (q (q (w 0x50204dc2410312 0x4f603b84170296 0x50609e88b106f5 0x4241ab85d300ee) (w 0x26c4b48269021e 0x504134409b8c7e 0x3740c4807712d2 0x1443c741418c86)) (q (w 0xdec03d82950bd2 0x9a4143841d12d2 0x134321814109e6 0x93c1d482410136) (w 0x12c12d8159006a 0x20ec37080228137 0x9a44b48189091a 0x44c21284390e8a)))) (q (q (q (w 0xd612080350136 0x43c0ce820f0059 0x63c04e402d810a 0x2bc06e841f00ee) (w 0x137c0b380670526 0xb414181530abe 0xb612082d5010a 0xdec03380dd0279)) (q (w 0xd4025802d0ca2 0xd40258620805b 0x12c0ac86008097 0xb601a802d0097) (w 0x12a042c1a30045 0x1f43c7404b806a 0x25a4360804f052e 0xea43288083060a))) (q (q (w 0x22c403e86628137 0x137c27181b102ce 0x11dc1408759015e 0x27604d83a904d2) (w 0xdec0c482950db1 0x26c04e82d512d2 0xd4016804b0ca2 0xd60428286805b)) (q (w 0x9a2025c2d30045 0xd0c20d409b8226 0x127c12e81f2813b 0x43e47b841a815f) (w 0x4f617681710619 0x211c1b782a50291 0xdc18680c701be 0x45c09e84050ba6)))))) (q (q (q (q (q (w 0x82c176816d05ea 0x70c01140df861e 0x1f5415280f2827b 0x52610481288283) (w 0x1afa0a5c11702d9 0x10a4492414f8336 0x5c624a824a82db 0xe1a009c3bd0025)) (q (w 0x101428c418f891e 0x6c617382468347 0x225a0e1c4910f11 0x80404641ef891e) (w 0x6ae23e81aa811b 0x652078c4fd01e1 0xc740ec41958906 0x75e24081d683b3))) (q (q (w 0xf82012c0c50049 0x8a401141f3886e 0x83e11580228413 0x8a114c22f0045) (w 0x1bc0114225844a 0x1b6036802280df 0x8a034c0690045 0x67401141bb8376)) (q (w 0x67e0cf8022833b 0x8a0c3c1870045 0x70401141b5836a 0x8e0e380228383) (w 0x71e202818508a9 0x71a115c1a508e9 0x193419a41c78416 0x8ae27b822a845f)))) (q (q (q (w 0xd441ac8355045d 0x52e36c814b05de 0x37c063834b0ba9 0x17840a585ef0416) (w 0x91e24185d0845f 0xbf409480390861 0xe41a94129818e 0xe6063805b088a)) (q (w 0x178412383dd057e 0x8bc2e8814b0bde 0xbba02dc5d30db2 0x1d14178422f8e8a) (w 0x93e1c985d48497 0x25f42e8824711dd 0x174c3bd8567038e 0x9cc09382b109a2))) (q (q (w 0xbcc06f82e305ba 0x39c36c85e100b6 0x52c2f7824f024a 0xad42e842478baa) (w 0x11c418884850ba6 0x1b6417984f508f2 0xcec303815a84a3 0x1204231845f038e)) (q (w 0x148c1c182510bda 0x49425580e304de 0xbcc06f84fd0eae 0x178402d814b0bde) (w 0x64412786d9079a 0xfaa0adc5e3048e 0x17ac27c84250496 0x494070822f02b6))))) (q (q (q (q (w 0x17bc0ad85eb09f2 0x219c2c0415b8296 0xb7c160809a845f 0x13f44438591045e) (w 0x71c2e885e10b96 0x16c27c80df05e6 0x17bc0ad80650bc6 0x8ba04dc5d50296)) (q (w 0x13f43b888870b22 0x175404d85eb0bc6 0x174403285e10b96 0x52c2f7815b038e) (w 0x26e06f82f300b6 0x464074840b039d 0x81c0e2415b81ce 0x71613a82790472))) (q (q (w 0x78c1c1815b0a5e 0x13f4164875d0eae 0x175401685eb0bc6 0x52c2f785cb05c6) (w 0xf342f086d900b6 0xf3a04dc5d30136 0x56e0f9880b0a5a 0x26c2f4804d0db1)) (q (w 0x91e24186d8845f 0x13dc115809905dd 0x266066809b05e6 0x2642f587db0ba9) (w 0x26c2f480cd0bc6 0xdca04cc14b0bde 0xf6428e83b310f6 0xc5c075826d0fbe)))) (q (q (q (w 0x179a115c4370f36 0xdcc0d583b3063e 0x33a0d5c883062e 0x1cd42c6834d0a86) (w 0x6f419e88c10356 0x220c45a87c90456 0x16c2e582e3062e 0x2642f68437045e)) (q (w 0x17840a585ef048e 0x26636c809b0bd2 0xb2435085910389 0x2642e840cf89fa) (w 0x37c179805b038e 0x1dc11488308133 0x20fc33e84fa80ef 0x83c0c0813c81bf))) (q (q (w 0x14c0d5c5490297 0x20fc27d80df00b2 0x6aa029c655010a 0x26a02cc1130caa) (w 0xc6018809b90c6 0x7e204dc06f0135 0xbd401b8353054a 0x83c25484530dde)) (q (w 0xc404d86230a92 0xe3c3d880590226 0x13dc058843b08e2 0x195441f84fb01be) (w 0x16618a8148806f 0x28a012c025135d 0x1e603c820900da 0xde0d28053006d))))))) (q (q (q (q (q (q (w 0xfa2029c20b098d 0x8940ed409b895a 0x24bc04c40b1841e 0x37e037806b0376) (w 0x2620a4c4250dc5 0x9c0be41ab80d6 0xaac11a88c904aa 0x48a013c5630aea)) (q (w 0x8a022c0450092 0x12614082870316 0x10b2064c0c90335 0x334011418b86be) (w 0xa43b141bb834a 0xaac3a940298056 0x12602480da8057 0x201a0dec2cb03c1))) (q (q (w 0x14841f4874f0656 0x71627e8437101a 0x1440ed817f0391 0x68413f4051833e) (w 0x1440e041e1819a 0x5c008809880a3 0x1bc02d40118036 0x6e124801780d6)) (q (w 0x1a6202dc4d104ad 0x84a0fcc6970016 0x1762060c0c10786 0xf6a0bec17d0aca) (w 0x1bc04c421387ea 0x13fc11280510392 0x34c105807506c2 0x9e2069c185080a)))) (q (q (q (w 0xcca115c119053a 0x21c008417d82fa 0x1fc1028120848f 0x63c1eb412184d6) (w 0x13b407942058056 0x1014229845105ea 0x8ba125c49d01e7 0x3e00c800f002a)) (q (w 0x563ea82f50ff9 0xba00cc2a50495 0x1aac3b1802b0566 0x3e007863e805f) (w 0x115424e82f50e61 0x76a117c40508a2 0x10140f0803b09fe 0x3c21d801d030a))) (q (q (w 0x90c130424b819a 0x1ec10480a2849f 0x8940d080228147 0x44402e4023819a) (w 0x17619481a700d2 0x63a0d3c2430f09 0x82628a85130816 0x4f2121c0650ec1)) (q (w 0x1fa2128c1850416 0x91c050425b9092 0xe8400840a19222 0x28611489110142) (w 0x125424886a10399 0x147c3688524848f 0xc14214859684c3 0x3c08983a1010e))))) (q (q (q (q (w 0xfac24b88a484c7 0xb9213bc3110636 0xc4c229427d9092 0x9fe10784a90302) (w 0x5f209ec1870279 0xd74300417d85fe 0xa2e0348098830f 0x16ec00980a300f2)) (q (w 0x1372009c00f04c6 0xea400942638592 0x1ecc3514013884a 0x1c8c0c38013051f) (w 0x156a009c6210dda 0x7d425c82f505fa 0xc404c8137028e 0x694051807900f6))) (q (q (w 0x3341d484250b76 0x101c0c3801300ba 0x3c31086ed0e46 0x1c8c3768621051e) (w 0x19341c480be8027 0x4c03cc00f07da 0x13d44944013880e 0x5440db83ea80f7)) (q (w 0xeec0b3813b09be 0x1c617f8070817f 0x1bb2009c0130d71 0xbdc0f74147818e) (w 0xf1c1e58511075e 0x76e00781da830f 0x5820f7c00f06f5 0x3c4b44161801e)))) (q (q (q (w 0xa3e007836083eb 0x1522052c00f0149 0x3c3604293801e 0xa7600785ba8537) (w 0x34a0f6c00f03d9 0x3c05840d3801e 0x3e00780508163 0x1bb2028c4250539)) (q (w 0x1ae400987230f5a 0x34400b40138c42 0x245a068c131025e 0x404148812d02da) (w 0x4b600983ed00f2 0x4b40db87fb002d 0x4c08084250c9a 0x19341918290825b))) (q (q (w 0x4e096801300f2 0x6e201ec2c90079 0xa24376407985aa 0x4c37d86a301d6) (w 0x51c093412d8c42 0x19c052416d8c42 0xea40dbc0a3044e 0x5b402f821700ee)) (q (w 0x4b620a8621025a 0x10ca0a3c1470c41 0x32c043836b07de 0x21e14d80a30fde) (w 0x1a8c0a3812301c2 0x105400986fb0d26 0x56430082290752 0x51e35c8621025a)))))) (q (q (q (q (q (w 0x17c3518077036d 0xea439281470d26 0x1bec09681590c02 0x105435c86210026) (w 0x1dfc2268512825b 0x32c03b414789fa 0x5f2065c10900ce 0x211c218825903ce)) (q (w 0x1d3a084c2af07ae 0x2ec084417d8386 0x27c0a681430dda 0x109c14b829100fa) (w 0xea411480cb010e 0x1a8c0b681590c02 0x188400984fd0eba 0x1c9409686b90e46))) (q (q (w 0x32c210829a80fb 0x1d7435180a10146 0x17c09686b90e46 0x188403e82170752) (w 0x694149407d8e4a 0x27e0da812a810f 0x694143801b0091 0x4f200dc4f7019a)) (q (w 0x1bc10f40498416 0x1bb406487248197 0x45c37d87170dae 0x1a8c35c801300fa) (w 0x60447887068193 0x7d410780d902e6 0x4ac48b80850502 0x32400d87110dda)))) (q (q (q (w 0x1f406480ff00fa 0x7c441a870681b3 0x37c142819103ea 0x138c26d84eb0eea) (w 0x1ac09b89170172 0x3e400d87110492 0x1f406480d9002e 0x114a009c0130df6)) (q (w 0x13f4084407d8a96 0x1b414540b9818e 0x19405086028193 0x31c08440d980be) (w 0x15e44cb825a81bf 0x95207cc26b00fe 0x18419e412b83d6 0xacc07c40618636))) (q (q (w 0x1afa07cc6ab01ae 0x31c378412d8c56 0x16a44c7833a826f 0x1674086413d872e) (w 0x5361ca82548287 0x111a08dc11b0285 0x1d5a01cc3dd0072 0xd3c406854f0206)) (q (w 0x12040ec873502ca 0x40e009802b062e 0x134c10689590389 0xf7c18f8983027a) (w 0x40c2d4834d0186 0x12040ec873502ca 0x4f60098883062e 0x180c0c882290381))))) (q (q (q (q (w 0x1bbc35d835d0f02 0x334119876302e6 0x5b606386ee8287 0x1c9c35287130286) (w 0x1c2417a898a8287 0xc418882b50676 0x174051861f00be 0x3342128113053a)) (q (w 0xd7430183a9034a 0x1c4c00986ef0d76 0x4a018c6fd0286 0xdc35240a389f6) (w 0xa341c682b6806f 0x9fc26581db0152 0xa40ba82a50792 0x10c39b87c501ae))) (q (q (w 0x4c096848308f6 0x10ec0f08037018e 0x1bf4377883f09ea 0xc423d80130146) (w 0xc618587270e36 0x1fe424f83f309b9 0xde47d820d059a 0x4c241817901f1)) (q (w 0x9407b83208147 0x31c02180d700e2 0x154013859f0d5a 0xc411f84fd0152) (w 0x1c606386ac804b 0x2a401280370146 0x96018823f09fa 0xeac09c807b11ad)))) (q (q (q (w 0x57c1e481db011e 0xa40f0827f0216 0x10ec152801f0422 0x31c39b8043096e) (w 0x156421286ad0d62 0x13d40128483004e 0x33427e80a900aa 0xc4009823f0d66)) (q (w 0xc411f86af02e2 0x1a4406f8696803f 0x1fc00f803109fa 0x17c4548452803f) (w 0x960a581810952 0x9435887af0071 0x12a4152807c804b 0x943d2827f0302))) (q (q (w 0x1f1c043861f0622 0x33413587e30026 0x1acc21286ad018e 0x9600f80310d5e) (w 0x1d7c04c806d1221 0x13bc12483290e82 0x187c0ab81d3041e 0x69408982930542)) (q (w 0xb043738149019a 0x9e05c812d02d6 0x120c0bb80450675 0x63c11b8445107a) (w 0xd3c12a82590af2 0x13f43c8836901e2 0xde00982af0efe 0x9405c80270dc5)))))))) (q (q (q (q (q (q (q (w 0x29a00fc031003e 0x9e00f8025879a 0x134c1ea8989028d 0x26c41f280410232) (w 0x5ac1628037081a 0xabc3bf836902e2 0x2e400484fd0f22 0x26018801f004e)) (q (w 0x1b24423401f8d7a 0xabc37880c7070a 0xc400f8715019a 0x267404c40098012) (w 0x9e11984c4803f 0x22d426a83b70389 0x18c101802f086e 0x15427e8909004e))) (q (q (w 0x4c119848103fe 0x1d3c22e8212805f 0x16940c788450f52 0xcec19f83150732) (w 0x4740af8029102a 0xbc2ae81211092 0x7fc015857d0af2 0x242402a82330902)) (q (w 0xfe2017c01309fa 0x18f416b8369095a 0x9c15588fb041a 0x7fc02a802f018e) (w 0x9e00984810466 0x1cb42e084ad021d 0xbe198857d0eae 0xcac15284d104a9)))) (q (q (q (w 0x12bc052875704fe 0x1ac4105802f03f6 0x1f1c21286ad0252 0x9c34886af0902) (w 0xd3c01586b50d52 0x1aec00480710026 0x27413040278d7a 0xcec18a84630736)) (q (w 0x48441e8029067e 0x15e445f85b50b82 0x21440f282a70c8a 0x1d8c35587ab00fe) (w 0x9ac11981ff0592 0x4c32582470902 0x18cc02d88768053 0x20f409180f50002))) (q (q (w 0x62b280130902 0x95c4a480590ddd 0x40018005046e 0x15e429a85650ade) (w 0x9c00484810afa 0x14ec37740018026 0x1324265850310f6 0x12bc0b185250a42)) (q (w 0x9c00482470902 0xa412380010026 0x6004802707e2 0x192c30180510d49) (w 0x40ee86fd004e 0x4b400480270052 0xc6c0f9810c8003 0x15e42cd8533107a))))) (q (q (q (q (w 0x11c2e2812a8007 0x8cc0ff82c90986 0x432002c0bd0186 0x11b42cd85330636) (w 0x58c16289b10486 0xa624082dd05c2 0x141414c83ff0269 0x15542ba82351102)) (q (w 0xbe16d82210b06 0x43417c809b0735 0x14cc18d80610676 0x15f2018c59b0b6a) (w 0xb7a001c4810006 0x1204001808d02c6 0x201cc2a70026 0x15bc4a4400182da))) (q (q (w 0x15e40c782e7000e 0x112c015834f006e 0x6cc1b481bd0902 0xde00982af0efe) (w 0xe0de88870005 0x47c01780311361 0x6f4240800302b2 0x2f406182af0172)) (q (w 0x17ea001c013006e 0x15ec371869700a2 0x1204002800303ba 0x91c00080370172) (w 0xe00480270026 0x47c11a83e50331 0x2414111890908d2 0xc173800705d6)))) (q (q (q (w 0x40de84fd006e 0x4c0048481048e 0xe3938001804e 0x1fc431d81090de1) (w 0x9c0008003055e 0x1aea000c001026e 0xd24240800b027a 0x1bba001c013062e)) (q (w 0xd24240800b0206 0xa2002c013062e 0x206a013c0130072 0x94c32b84d30236) (w 0xab40f482e103be 0x4f40618883004e 0xc5c1a484810016 0x10640c540278026))) (q (q (w 0x47c40b833b067a 0x1401381590232 0xd2424087350006 0x532001c013062e) (w 0x4a002c2b30682 0xe0018027865a 0x6642f3834f0969 0x26e401582070ae6)) (q (w 0x24343b2879b08d2 0x1c1758627029e 0xc5c1a48003068a 0x4c00484810002) (w 0x188a001c60f0003 0x43128611047e 0x95411882a0800f 0x188c00982af00ae)))))) (q (q (q (q (q (w 0x186c003860d034a 0x430b80030002 0xefc05583b8800f 0x94c25588890e9e) (w 0x63c15082310e76 0x18341b481d1034a 0x3c43bf82c1058a 0xabc0b5823f0f22)) (q (w 0x1874308862309fa 0x1894003861b019a 0x1e00180010c2e 0x2615680b71205) (w 0x18340668113010d 0x186c00381dd0012 0xc00086170c4a 0x1c00081fc800f))) (q (q (w 0x431140078026 0x11c01e82448053 0xb242fc844b0f26 0x21ec0c6402b855e) (w 0x85421b82fd11de 0xda430a85290b26 0x13f4157877f0f22 0x18440018029037a)) (q (w 0x189400384810c3a 0xb42014c0010026 0x13f402080570462 0x2430684f90c46) (w 0x185c31280290006 0x12040a280130002 0x60008013000e 0x2c0ec8735028d)))) (q (q (q (w 0xe15780130902 0x8fa002c0050409 0x1e00081170c22 0x262004c1610001) (w 0x3ec08280170f06 0x3fc00d402981a2 0xbe37a80010037 0xbc34c823f0dfd)) (q (w 0x1abc00081170c22 0x26004802f8dfa 0x41c160882f0509 0x5ac389403189f2) (w 0x408b86110062 0x1a7401587128063 0x1c5400081170062 0x2601780090d66))) (q (q (w 0xae07780f712e9 0x25a014c0290001 0x2400083cd0036 0x1c18c401b8026) (w 0x6c0538009079a 0x240138009079a 0x4c00483cd0672 0xa004c45b000f)) (q (w 0x1ba400081170c22 0x4c003804d014e 0x1372001c319004e 0x1454003c40b0812) (w 0x408b84fd0c22 0x1bfc37b82c9055e 0xc35780030dc6 0x42f280168037))))) (q (q (q (q (w 0x1bfc27e8515080e 0x1200bc003055e 0x3fc077809b1266 0x408b86110b2a) (w 0x5c15780f10dee 0x1454204840b082a 0x13f437182af0902 0x1bd400d86990dfe)) (q (w 0x1600980090006 0xc6c11e80930675 0xd344a683c30182 0x164c25683e5069e) (w 0x102424080050e9e 0x45c30885150816 0xabc37a86f70002 0x2437f84fd0dc6))) (q (q (w 0xc35780030026 0xa4001c0030dfa 0x6001800107da 0x1a41284003834e) (w 0x160008225033e 0x153a004c00101a5 0x76439a8165110e 0x13a009c31701ca)) (q (w 0x2140e080db03da 0x1dfc00c87a8802f 0x1e8407940198002 0x9e152801b8002) (w 0x8ba014c81f039d 0xaec127402f8002 0xcc0d140318002 0x3c0e4809901ba)))) (q (q (q (w 0x101421c80310162 0x1852007c001030a 0xaf2018c00101a6 0x413240378002) (w 0xf600081888073 0x99a020c00104d1 0x412f40438002 0x11e0008404808b)) (q (w 0x7ba027c0010481 0x421a40518002 0x15e000843880ab 0xae202cc0010aed) (w 0x4221405b8002 0x18e000845680c3 0x11ca038c00108b1 0x414a407b8002))) (q (q (w 0x216000828e80fb 0x2d2043c0010941 0x4076408d8002 0x24e00081a8811f) (w 0x7204dc001097d 0x406a401d8002 0x1d600080748147 0x13fa052c00101b9)) (q (w 0x411d40a98002 0x2d600081848157 0x502010c0010041 0x410c40b78002) (w 0x2f600081828173 0x5fa016c0010059 0x40d640c18002 0x31e000817a8187))))))) (q (q (w 0x4ca04ac0010129 0x40e340d18002 0x356000811481a7 0x94206bc0010495) (w 0x102c0b440018002 0x12bc25681e30032 0x13f430e843d0eae 0x2d403f82c90c4a)) (w 0x24c004820b0c4a 0x36e004860f0062 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125905893900424),(1,9076897086833690337467),(2,125905826619527),(3,314474552821478172662562308158),(4,1876121),(5,66527433515093),(7,15571132631),(8,14631420108),(9,21104029996760720141382657765512937504),(10,70126146885093315647807548),(11,1044939029681045639),(12,70126146885094417374085205),(13,574473396168303815854790508629),(14,15504023725),(15,74357719601440902301761668),(16,3837283092686782504978),(17,15503581320),(18,712768),(19,574473395282684458279983816765),(20,1012666992064244610956880191494),(21,4686036011202879545412),(22,12281454625),(23,70126147164337935236169813),(24,15368618008),(26,1107986125593690247),(27,1548461),(28,134152365310100),(29,9003056068993060470933),(30,1417349),(32,135252682399894),(33,1098981675118133396),(34,12617810068),(35,2007269),(36,1031421082832273541),(37,12752183431),(38,8120885333),(39,1499315),(40,1548462),(41,1071986469055889584),(42,15235055764),(43,1761427),(44,1787960941527588882),(45,4575269945379467411500),(46,127008022601863),(48,15369388165),(49,16577429652),(51,100615448461432),(52,9731907719),(53,10268778631),(54,9731907717),(55,10268778629),(56,118761685459091),(57,314474552821518694062750154812),(58,1253525),(59,9731899525),(60,12282355862),(61,16577429668),(62,12617695379),(63,1491011),(64,15089819494550314680345),(66,11678285977),(67,10268885128),(68,38388007003764642447548441),(70,127558718603437),(71,4686035995257477783598),(72,125351507066965),(73,1015832),(74,12617719941),(75,117659958976566),(76,9798992004),(77,963854442897129558),(78,1576312102153994317),(79,752191857749049492),(80,14630920328),(81,1220755),(82,1220741),(83,1753152),(84,134152969289876),(85,16577233044),(86,155037179535383),(87,4612235524109293625421),(88,1523889),(89,7895778487226455220249),(90,1876133),(91,73751042776041684797661252),(92,15235252372),(94,1351813),(95,1035949974784499862),(96,1417381),(97,15369470135),(99,15369429140),(100,9799082121),(101,84122774085752),(102,1908967),(103,38388006918205595376345110),(104,14496768136),(105,15369781444),(106,14429905031),(107,16510673125),(108,119855089131529),(109,1031424377138634776),(116,262472003489939295253937274900),(126,609133602643964089856338354214),(159,11327819770384600176572567408579204932958645592070),(169,134702926586022),(170,35738289020960),(173,1393961288855806964047076799914599220410204164),(174,1076485112491466790),(176,15503909017),(179,16779010258),(183,57180846399558),(190,2576175535504660282335779562733614),(195,2535603288052584509904627431735316),(199,4021840609816753848364),(202,4464566976134622248968),(205,8322211925),(206,12282355879),(208,15503581351),(210,15503646887),(213,84122438541444),(215,554003234286264358),(216,252565763055637102942576877574),(217,69827377856572),(221,127005875372168),(222,572025879065534511),(223,4095636603756207259692),(226,172884213733463819398723349341585698930732),(229,1026938370905677910),(230,7181353014),(231,3911124121526621863942),(234,144296838723723622877905568947629688242180),(235,314474553374961569013124489260),(237,12483674284),(240,135255434215599),(241,563017027993190445),(250,12819292332),(251,15089999660526313381934),(252,963870383936438326),(254,83571004596248),(260,309521885748574968614087933996),(261,1908965),(266,172881555277462343628405728030493577166892),(267,79172890468361),(270,119687567144357779625836561),(271,84122774044792),(276,1450129),(277,144296839109091882436402400360247366721557),(278,3136315825085678297111),(289,19949084011750378711433225),(291,69826169716801),(294,4686036001857030864941),(302,68727664648261),(305,2576175536713438509982320368820279),(310,391851654649405462),(315,2743293865887137450399032222002529951497642002),(317,311994441502525245713119985710),(318,119988322814685248619692036),(320,104465886920854),(346,544991085953859592),(363,571990141984759834),(372,8275532635339926829490472726577196),(385,68726255427661),(389,1015895),(390,13691822212),(396,1753212),(406,8456708183),(407,14362329209),(412,126458199482470),(422,15053020595190753755202),(429,52232909922372),(433,4095636594410358423596),(440,35735805804561),(474,51682885181459),(560,1112516666678870180),(587,32039855016569794759639046),(593,1639370194458083372),(601,2535563671855448907461402672087084),(603,127008962699471),(609,571992890495352854),(622,314474552821464661863076216894),(627,572025879132758024),(637,126452159684713),(640,563003834994483255),(660,68725584339004),(665,1823994134176776196),(679,262470492037476332793191841836),(681,3186971),(683,3350811),(700,1783483730447679532),(701,562985690569318417),(702,1819512527466643500),(707,1044962114592628775),(712,563017030409134125),(714,32040039506532928642973762),(732,1099008066954502308),(735,37480611536681379444654146),(736,3318111),(737,127005875339414),(749,2576128490155799620174094575067180),(754,122060555886739),(767,68726255476821),(776,548888),(798,69826370822199),(805,35735805788177),(807,4095641094161963606038),(823,68726725025851),(848,572024230267854903),(868,125352781979717),(878,125352446599252),(903,37480611536681379645997122),(912,1035953267077488745),(918,69827377741886),(919,126459139006569),(924,3837386676579804168214),(932,572017630178107414),(939,69827377872958),(942,572025878461554743),(952,571992890495336480),(958,8781650092566124806215),(960,571992890495352870),(971,103912238432364),(975,999899184512549006),(977,68725181653069),(986,126452293902441),(989,1026920776303419446),(1008,468430992672677956),(1019,81919790981202),(1032,30238717452295),(1033,118757524684933),(1052,56630687997974),(1054,1787965337627672585),(1064,34088551653395),(1071,69822679752751),(1082,68725651284027),(1084,463918596079673369),(1085,468430992672809039),(1091,572025876515348512),(1098,33539064520742),(1114,563007134804754509),(1116,119860593524860),(1161,75323526398020),(1169,968358042658701438),(1179,463918594536169497),(1199,563017029335531597),(1209,2576128491667288936085707345477676),(1239,468421095188398085),(1245,572008833883758630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x7dc0d985290429 0xac40df40dd85d2 0x1cc39687570552 0x35e27a80d681bf) (w 0x35c30b40e58e22 0x2430d8621009a 0x1df2018c0db0062 0x76c1ce84bb0116)) (q (w 0x2a406c80110676 0xec0b382f5094e 0x138c230808d08a2 0x2d402384df09c2) (w 0xfcc29140118416 0x5bc2df408b8a06 0x4fa046c4ad08c6 0x148429284c90996))) (q (q (w 0x236123808b011a 0x140c26a826f06e1 0xbdc24b83c10736 0x402f833b067a) (w 0x2ec2db80a90162 0x118c22f81cf0052 0xc403f8047095a 0xa60cb8191016a)) (q (w 0x140c43d827708c9 0x148429280e10992 0x65c04680290e92 0x4403f82c910a2) (w 0x13ec1e68247084a 0xa601886ef08b6 0xcfc1e2835b0e1d 0xfac27580d305ea)))) (q (q (q (w 0x11a443d80d90622 0x3f407084d1017e 0xa413c89bb0f02 0x1fc27d84250022) (w 0xc412382c908b6 0x1c8c39383cd0dde 0x129c00188b88023 0x13d40f085b903b6)) (q (w 0x1c4c21d801d096e 0xe05a80470022 0x1d5c24880070031 0x1e164807f0112) (w 0xec24e87970085 0x11c27084e508a2 0x2b42a985d68023 0x102413140298946))) (q (q (w 0x1bb438b807f0816 0x2d41058003000e 0x272046c031079a 0x14442be818f0b82) (w 0x23400c409d83c6 0x82c00180070dda 0x23601883cd016a 0x1814000c0c90001)) (q (w 0xb6c0c881590436 0x1334286827305ba 0x14cc41e89ae8177 0x12cc2be8579062a) (w 0x9d40148298817f 0xa611c82a90cde 0x3260c98197017d 0x12c416f84970459))))) (q (q (q (q (w 0x134405f84670402 0x9e413980fd01ce 0x78c00880290192 0x10f420584090176) (w 0x1c7c378820b016a 0xa6428845b0f6a 0x2dc26682ff03a9 0xa9415884ed0036)) (q (w 0xa400a802f10ea 0x82c05a804710a2 0x200dc71f0de2 0x9c41b886050452) (w 0xdfc13d40018322 0xa626481af08d2 0x1ce440880e3017d 0x12cc104831505b2))) (q (q (w 0x14a05bc2c3058e 0xea4114845102ba 0x15ec2898605093a 0x102401480b70562) (w 0x2d4023843d0816 0xa616386f10416 0x13b402180fd0fed 0x5401782a509c2)) (q (w 0x1ed400d80010052 0x82c05a804700ae 0x1c7c21286f108b6 0xc403f808d0e4a) (w 0x2a40ed40018006 0x13d400ac1e10076 0x1c38a843b003a 0x82c001800101ca)))) (q (q (q (w 0xf340188047016a 0xe05280988003 0x13405a820b000d 0xc419783190166) (w 0x68402440078002 0xc3405881db0066 0x34c01d84a70152 0x1c4421d801d0b72)) (q (w 0x82c37686fb10f2 0x40038047016a 0x9c29440018062 0x124426e40078812) (w 0x82c007401b8eae 0x272000c001014e 0x5f2007c40b10ea 0x9e20584090b2a))) (q (q (w 0x2600080090c19 0x1e8c0c383b10041 0x374205895f04ba 0x1d5c39681e3095a) (w 0x139c2a7402189fa 0x1e7a014c0650af6 0x1600281110106 0x264017c06d00ed)) (q (w 0xb1401485f7000a 0x6f426e842500ae 0xf3434f807f0902 0x6420584fd000e) (w 0x82c05a86a30012 0x1600086970d4a 0x1a7421d801d0029 0x1a9427e8011000a)))))) (q (q (q (q (q (w 0x402380b50416 0x78c06e872c800b 0x14348400789fa 0x25c35140058002) (w 0x43538001000a 0x155c05684c28003 0xd3411c82a905ae 0x28c04c40058a9e)) (q (w 0x4063804f00c2 0x30c05a820b002e 0x4ec05040018002 0x444041806902a2) (w 0x4605e80388013 0x562ff830309b9 0x225431e84630361 0x16c15a8127032a))) (q (q (w 0x554408885f0486 0xb24428877105ba 0x7d200bc2fd048e 0x15c1428099007a) (w 0x35427c804f0226 0xe05180028033 0x1c2200ec0190d35 0x193c06740298002)) (q (w 0x3ac164874904da 0x12bc01086e48063 0x1b1c22d872f0eae 0x1c1c01482c90e06) (w 0x1c02010c0010d62 0x1bcc30c802102c2 0x3c00340218002 0x1d7435081bd0706)))) (q (q (q (w 0x13f438186c70592 0x1ac400086e50052 0x257c07440078002 0x1e0413c811909a6) (w 0xb2442f820705be 0x13f4350875d0706 0x9c43a8362801f 0x1c0c3638007001e)) (q (w 0x1d741c182c903c6 0xa427e80210d42 0x1ac400086e50002 0x7437940078002) (w 0x1b92003c001000e 0x1c1c0008007009a 0x204c0d540078002 0xfb408080710262))) (q (q (w 0x1bdc00a8006803b 0x52010c2c90dc6 0x27c05540298dee 0x12c02082810136) (w 0x1c07f80290582 0x7401080970dc6 0x52010c0930c22 0x185430e86110592)) (q (w 0xa60498021000e 0x185c01480190c19 0x1d409740218042 0x1bec00e86208053) (w 0x7435740218042 0x84307401d8042 0x2404c401d803a 0x5643018009805e))))) (q (q (q (q (w 0x1fc377801700ae 0x109400e800704d6 0x1404115815a802f 0xebc0458437018a) (w 0xc0c00280df01d2 0x12443968383001e 0x78c135807f0eae 0x74003885109fa)) (q (w 0x7404480058592 0x3e00380170906 0x5e00780190d49 0x176a010c0190d2d) (w 0x1eec00a85ff0056 0x13f42c881cd00fe 0x8400c80010606 0x3e0078017000e))) (q (q (w 0xb340e240178d76 0x2bc135807f0036 0x6e21b824d09fa 0x23a010c00f0d59) (w 0xb3c015801b004e 0x1fc00a82fd0bfe 0x4003809104d6 0x120c00780170042)) (q (w 0x643484015800e 0x1bf4007c015001e 0x72c00286e2802b 0x400786af002a) (w 0x17c10d81ba800b 0x384016812505be 0x69414182c1050e 0x1b8a00bc04f09ee)))) (q (q (q (w 0x1bd405781c50bfe 0x221c37b86c3002e 0x13f43578591005a 0x1c00e80150396) (w 0x400780050d32 0x22007c723000b 0x872004c057084a 0x221c3b8857b04fa)) (q (w 0x49c42880c502b2 0x180410b82c902b2 0x1ae400c80090d46 0x1c5c007801d0dda) (w 0x1bea007c0050dae 0x7a002c00f000a 0x25403180b900fa 0x33c06682a501c2))) (q (q (w 0x75c255833900e6 0x24c27e81e30eae 0x1c30883cd0592 0x1402686e900ea) (w 0x21406085c2801f 0x3fc00980790672 0xb404984fd0b22 0xf34374800f03f2)) (q (w 0x14003804d0c22 0x14012800503fa 0x402686dc801f 0xa2007c005001e) (w 0x21a009c0d10196 0xc5c41c80e11226 0x56002800705fa 0x87c043807d0355))))))) (q (q (q (q (w 0x179404c401b812a 0x8c037806b0856 0x7400a8710803b 0xa940288515080e) (w 0x66c27e80130036 0x3c00286ed0c42 0x1454203801c802b 0x4c00d82a500a2)) (q (w 0x13f400a847f0e22 0x3c31086ed0336 0x12007c005000e 0x12009c0070062) (w 0x16426a40158616 0x25cc2bc83b3076a 0x11f405781bd038a 0x5c4438339086e))) (q (q (w 0x1ba435f8097005a 0x5427e80130b22 0x1c002804d079a 0x3c002804d0d5a) (w 0xb2449b8004800f 0x9e42c387568027 0x4c38880cd04da 0x1c39180eb0592)) (q (w 0x19a002c005001e 0x18c0228041017a 0x42007c04b0006 0x1e40ce806702a6) (w 0x12c007800300a2 0xd4001400f809e 0xf403d804500ce 0x3c0fa80c1006e)))) (q (q (q (w 0x1c00286a3009e 0x1c2a002c0070d72 0x1892003c0050002 0x14393400f800a) (w 0xa403789228023 0x3c37f83ed01a2 0x564302400f800a 0x1f841a680090102)) (q (w 0x1bc437f82fd0bfe 0x11f4353871f116a 0x44003843700fe 0x143928005001e) (w 0x2400586f08013 0x1c94002800708fa 0x6437f4007800a 0x116c37887210016))) (q (q (w 0x1e0008005000e 0xe00180510089 0x1e00280070e49 0x192c0ca81b10569) (w 0xfc02e860500ca 0x1c5436480570132 0x1bc438586ff000e 0x782000c001000a)) (q (w 0x2f4052800300aa 0x13d40078001001a 0x1400387150dfe 0x143928005065a) (w 0x50d7a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h112 h120 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u112 Z3298 112) 120) 128)
  have u126 := (R u128 (R u120 (R u112 Z3304 112) 120) 128)
  have u124 := (R u128 (R u120 (R u112 Z3307 112) 120) 128)
  have u96 := (R u128 (R u120 (R u112 Z3310 112) 120) 128)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716051 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),(R Z2299 u173 173),(R Z3915 u124 124)⟩,⟨(R (R Z326 u5 5) u15 15),(R Z1388 u92 92),(R u36 Z2655 36),Z4040⟩,⟨(R u79 Z545 79),(R u36 Z1728 36),(R u57 Z3112 57),Z4141⟩,⟨Z922,(R u37 Z1971 37),Z3545,Z922⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1205 u20 20) u56 56),(R u112 (R u79 Z2412 79) 112),(R Z3937 u124 124)⟩,⟨(R Z404 u80 80),(R u85 Z1488 85),Z2771,Z4060⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1791,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4161 u127 127)⟩,⟨Z969,(R u120 Z2047 120),Z3645,Z969⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),Z2548,Z3997⟩,⟨Z469,Z1553,(R u128 (R u120 Z2893 120) 128),(R Z4082 u106 106)⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1873 37),Z3415,(R (R u78 Z718 78) u80 80)⟩,⟨(R Z1037 u92 92),Z2126,Z3747,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1336 u92 92),Z2610,(R Z4020 u20 20)⟩,⟨Z512,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2936 121),(R Z4102 u127 127)⟩,⟨Z830,(R u37 Z1907 37),Z3488,Z830⟩,⟨(R u21 Z1078 21),Z2217,Z3822,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1143 21),Z2335,(R Z3922 u20 20)⟩,⟨(R u79 Z344 79),(R Z1392 u92 92),(R u120 Z2680 120),Z4045⟩,⟨(R u79 Z550 79),Z1737,(R u121 Z3150 121),(R Z4146 u126 126)⟩,⟨Z926,(R u101 Z1985 101),Z3557,Z926⟩⟩,⟨⟨(R u1 Z44 1),Z1220,(R u79 Z2426 79),(R Z3982 u20 20)⟩,⟨(R u1 Z414 1),Z1504,(R u120 Z2792 120),(R Z4065 u96 96)⟩,⟨Z600,Z1811,Z3318,Z600⟩,⟨Z980,(R u120 (R u112 Z2057 112) 120),Z3665,Z980⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),(R (R Z2563 u58 58) u178 178),Z4004⟩,⟨Z479,Z1560,(R u57 Z2923 57),Z4088⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1880 37),Z3424,(R (R u78 Z723 78) u80 80)⟩,⟨(R Z1041 u92 92),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3754,(R Z1041 u92 92)⟩⟩,⟨⟨Z173,(R Z1340 u92 92),(R (R Z2618 u59 59) u179 179),(R Z4026 u20 20)⟩,⟨Z521,(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),(R Z4118 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),Z3496,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1085 21),Z2221,Z3854,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),(R u112 (R u78 Z2359 78) 112),Z3926⟩,⟨Z370,(R u21 Z1452 21),(R u37 (R u21 Z2716 21) 37),(R Z4050 u96 96)⟩,⟨(R u79 Z556 79),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4151 u124 124)⟩,⟨Z936,(R u101 Z1997 101),Z3602,Z936⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R u128 (R u112 Z2478 112) 128),Z3986⟩,⟨(R u65 Z434 65),Z1515,Z2825,(R Z4071 u96 96)⟩,⟨(R (R Z616 u80 80) u92 92),(R u36 Z1822 36),Z3323,(R (R Z616 u80 80) u92 92)⟩,⟨Z985,(R u57 Z2074 57),Z3689,Z985⟩⟩,⟨⟨(R u65 Z117 65),Z1305,Z2589,(R Z4012 u124 124)⟩,⟨(R u78 Z486 78),(R Z1574 u15 15),(R u57 Z2927 57),Z4092⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1890 101),Z3430,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,Z3769,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z184,Z1358,Z2642,(R (R Z4031 u20 20) u124 124)⟩,⟨(R Z533 u15 15),(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),(R (R Z4123 u106 106) u127 127)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3505,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1108 85),Z2276,Z3872,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),Z2399,Z3932⟩,⟨(R Z377 u136 136),(R Z1470 u157 157),(R u101 (R u85 Z2742 85) 101),Z4055⟩,⟨Z566,(R u36 Z1774 36),Z3225,(R Z4157 u124 124)⟩,⟨(R Z957 u20 20),(R u36 Z2024 36),Z3632,(R Z957 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1248 57),Z2511,Z3990⟩,⟨Z455,(R Z1525 u14 14),(R u120 Z2839 120),(R (R Z4076 u96 96) u124 124)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3328,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1022,Z2086,Z3701,Z1022⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2593,(R Z4016 u127 127)⟩,⟨(R u78 Z497 78),Z1609,(R u121 Z2932 121),(R Z4098 u124 124)⟩,⟨Z794,(R u101 Z1898 101),Z3470,Z794⟩,⟨(R u85 Z1073 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3813,(R u85 Z1073 85)⟩⟩,⟨⟨Z285,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2646,(R Z4035 u96 96)⟩,⟨Z541,(R u36 Z1724 36),(R u121 Z3041 121),Z4128⟩,⟨Z903,(R u37 Z1960 37),Z3521,Z903⟩,⟨Z1128,(R u37 Z2285 37),Z3904,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),(R u101 Z2322 101),(R Z3916 u126 126)⟩,⟨(R u79 Z331 79),(R Z1389 u92 92),(R u36 Z2661 36),Z4042⟩,⟨Z546,Z1729,(R u57 Z3117 57),Z4142⟩,⟨Z923,(R u37 Z1972 37),Z3546,Z923⟩⟩,⟨⟨(R u1 Z38 1),Z1214,(R u112 Z2413 112),(R Z3938 u126 126)⟩,⟨(R Z405 u80 80),Z1496,(R Z2776 u56 56),(R Z4062 u124 124)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1808,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z4165 u124 124) u126 126)⟩,⟨Z970,(R u120 (R u112 Z2051 112) 120),Z3651,Z970⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2551,Z3998⟩,⟨Z473,Z1554,(R u128 (R u120 Z2899 120) 128),Z4083⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1875 37),Z3417,(R (R u78 Z719 78) u80 80)⟩,⟨Z1038,Z2135,Z3749,Z1038⟩⟩,⟨⟨(R u36 Z156 36),(R Z1337 u92 92),Z2613,(R Z4021 u20 20)⟩,⟨Z515,Z1659,(R u121 Z2937 121),(R Z4114 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),Z3489,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1080 21),Z2218,Z3823,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1144 21),Z2346,Z3923⟩,⟨(R u79 Z346 79),Z1393,(R u120 Z2686 120),(R Z4047 u124 124)⟩,⟨(R u79 Z551 79),Z1757,Z3166,(R Z4147 u127 127)⟩,⟨Z927,(R u101 Z1988 101),Z3560,Z927⟩⟩,⟨⟨(R u1 Z45 1),(R u120 Z1221 120),(R u128 (R u112 Z2467 112) 128),Z3983⟩,⟨(R u1 Z415 1),Z1507,Z2806,(R Z4066 u96 96)⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1813 u100 100),Z3319,(R (R Z612 u80 80) u92 92)⟩,⟨Z982,Z2064,Z3666,Z982⟩⟩,⟨⟨(R u1 Z104 1),Z1288,(R (R Z2565 u58 58) u178 178),Z4006⟩,⟨(R Z480 u14 14),Z1562,(R u57 Z2924 57),Z4089⟩,⟨(R u79 Z761 79),(R u37 Z1885 37),Z3425,(R u79 Z761 79)⟩,⟨(R u21 Z1050 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3755,(R u21 Z1050 21)⟩⟩,⟨⟨Z175,Z1341,(R (R Z2619 u59 59) u179 179),(R Z4027 u20 20)⟩,⟨Z522,(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),(R Z4119 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1914 37),Z3498,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),Z2222,Z3866,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R u112 (R u78 Z2370 78) 112),Z3927⟩,⟨Z371,(R u21 Z1458 21),(R u37 (R u21 Z2719 21) 37),Z4051⟩,⟨(R u79 Z557 79),(R u36 Z1770 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4152 u126 126)⟩,⟨Z954,(R u101 Z1999 101),Z3608,Z954⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R u112 (R Z2483 u80 80) 112),(R Z3987 u96 96)⟩,⟨(R u65 Z437 65),Z1518,(R Z2829 u56 56),(R Z4072 u96 96)⟩,⟨(R (R Z617 u80 80) u92 92),(R u36 Z1825 36),Z3325,(R (R Z617 u80 80) u92 92)⟩,⟨Z1016,(R u57 Z2076 57),Z3690,Z1016⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2590,(R Z4013 u126 126)⟩,⟨Z488,(R u79 Z1591 79),(R u57 Z2928 57),Z4093⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1892 101),Z3441,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1060 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3773,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2643,(R (R Z4032 u20 20) u126 126)⟩,⟨(R Z534 u15 15),(R u101 (R u65 Z1704 65) 101),(R u121 Z2981 121),Z4125⟩,⟨Z883,(R u101 Z1938 101),Z3506,Z883⟩,⟨(R u85 Z1110 85),(R u37 Z2278 37),(R Z3900 u20 20),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R (R Z2404 u15 15) u48 48),Z3933⟩,⟨(R Z400 u80 80),(R u85 Z1475 85),(R u101 (R u85 Z2745 85) 101),Z4057⟩,⟨Z567,(R u36 Z1775 36),Z3227,(R Z4158 u126 126)⟩,⟨(R Z959 u20 20),(R (R Z2035 u48 48) u56 56),Z3639,(R Z959 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1251 57),(R u121 Z2516 121),Z3991⟩,⟨Z459,(R u78 Z1532 78),(R u120 Z2842 120),(R (R Z4077 u96 96) u126 126)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3351,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1025,(R u121 Z2102 121),Z3703,Z1025⟩⟩,⟨⟨(R u65 Z130 65),Z1322,Z2594,(R Z4017 u20 20)⟩,⟨Z499,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2933 121),(R Z4099 u126 126)⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u101 (R Z1904 u69 69) 101),Z3471,(R (R (R Z799 u14 14) u15 15) u48 48)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2201,Z3816,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1384,Z2647,Z4036⟩,⟨Z542,(R u36 Z1725 36),Z3105,(R Z4130 u124 124)⟩,⟨(R Z904 u20 20),(R u37 Z1961 37),Z3522,(R Z904 u20 20)⟩,⟨Z1129,(R u37 Z2287 37),(R Z3907 u106 106),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1141 21),Z2325,(R Z3917 u127 127)⟩,⟨(R u79 Z334 79),(R Z1390 u92 92),(R u120 Z2674 120),Z4043⟩,⟨Z547,Z1730,(R u57 Z3118 57),Z4143⟩,⟨Z924,(R u37 Z1974 37),Z3551,Z924⟩⟩,⟨⟨(R u1 Z39 1),(R u120 Z1215 120),(R u112 (R u79 Z2415 79) 112),(R Z3939 u127 127)⟩,⟨Z406,Z1500,(R Z2777 u56 56),(R Z4063 u126 126)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1809,(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z4166 u124 124) u127 127)⟩,⟨Z971,(R u112 Z2052 112),Z3661,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2560,Z4001⟩,⟨Z474,Z1557,(R u128 (R u120 Z2903 120) 128),Z4084⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1878 37),Z3418,(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1039 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3752,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1338 u92 92),(R (R Z2615 u59 59) u179 179),(R (R Z4023 u20 20) u106 106)⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),(R u121 Z2938 121),(R Z4116 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),Z3491,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1081 21),Z2219,Z3824,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1154 u151 151),(R (R Z2351 u14 14) u48 48),Z3924⟩,⟨(R Z349 u69 69),Z1447,Z2700,(R Z4048 u126 126)⟩,⟨Z554,(R (R Z1760 u100 100) u106 106),Z3168,Z4148⟩,⟨Z929,(R u101 Z1995 101),Z3561,Z929⟩⟩,⟨⟨(R u65 Z62 65),(R u120 Z1224 120),(R u128 (R u112 Z2469 112) 128),Z3984⟩,⟨(R u1 Z417 1),Z1511,Z2823,(R (R Z4068 u96 96) u106 106)⟩,⟨(R Z613 u80 80),(R Z1814 u100 100),Z3321,(R Z613 u80 80)⟩,⟨Z983,(R u57 Z2067 57),Z3668,Z983⟩⟩,⟨⟨(R u65 Z115 65),Z1294,(R (R Z2567 u58 58) u178 178),Z4007⟩,⟨(R Z481 u14 14),Z1566,(R u57 Z2925 57),Z4090⟩,⟨(R u79 Z765 79),(R u37 (R Z1888 u5 5) 37),Z3427,(R u79 Z765 79)⟩,⟨(R u21 Z1052 21),Z2170,Z3756,(R u21 Z1052 21)⟩⟩,⟨⟨Z179,Z1353,Z2630,(R Z4028 u20 20)⟩,⟨Z528,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),(R (R Z4121 u106 106) u124 124)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z3500,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),(R u112 Z2256 112),Z3868,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),Z2382,(R Z3929 u106 106)⟩,⟨Z372,(R u21 Z1462 21),(R u37 (R u21 Z2720 21) 37),Z4052⟩,⟨Z558,(R u36 Z1771 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4153 u127 127)⟩,⟨Z955,Z2009,Z3612,Z955⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2488,(R Z3988 u96 96)⟩,⟨(R u65 Z441 65),(R Z1521 u14 14),(R Z2830 u56 56),(R Z4073 u96 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1828 36),Z3326,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z1018,(R u57 Z2080 57),Z3694,Z1018⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2591,(R Z4014 u126 126)⟩,⟨(R u78 Z491 78),(R u79 Z1596 79),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4094⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1894 101),Z3443,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1064 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3774,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z191 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2644,(R (R Z4033 u20 20) u127 127)⟩,⟨(R Z538 u15 15),Z1712,(R u121 Z3039 121),Z4126⟩,⟨Z900,Z1958,Z3517,Z900⟩,⟨(R u85 Z1111 85),(R u37 Z2281 37),Z3901,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1190,(R (R Z2406 u15 15) u48 48),Z3934⟩,⟨(R Z401 u80 80),(R u85 Z1482 85),Z2753,Z4058⟩,⟨Z570,Z1782,Z3231,(R Z4159 u126 126)⟩,⟨Z967,(R u120 (R u112 Z2045 112) 120),Z3641,Z967⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1254 57),Z2541,(R Z3995 u106 106)⟩,⟨Z462,(R u78 Z1543 78),(R Z2858 u127 127),(R (R Z4078 u96 96) u127 127)⟩,⟨(R u78 Z702 78),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3385,(R u78 Z702 78)⟩,⟨Z1027,(R u121 Z2106 121),Z3742,Z1027⟩⟩,⟨⟨Z139,Z1331,Z2606,(R Z4018 u20 20)⟩,⟨(R u78 Z502 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2934 121),(R Z4100 u126 126)⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),Z1905,Z3473,(R (R (R Z800 u14 14) u15 15) u48 48)⟩,⟨Z1076,Z2207,Z3817,Z1076⟩⟩,⟨⟨(R u78 Z288 78),Z1385,Z2649,Z4037⟩,⟨(R u79 Z543 79),(R u36 Z1726 36),(R u57 Z3106 57),(R Z4131 u126 126)⟩,⟨(R Z906 u20 20),(R u37 Z1969 37),Z3524,(R Z906 u20 20)⟩,⟨(R u21 Z1130 21),(R u37 Z2290 37),Z3908,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u21 Z1142 21),Z2329,Z3921⟩,⟨(R u79 Z335 79),(R Z1391 u92 92),Z2677,Z4044⟩,⟨Z548,Z1732,Z3129,(R Z4145 u124 124)⟩,⟨Z925,(R Z1983 u167 167),Z3555,Z925⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1218 120),(R u112 (R u79 Z2417 79) 112),(R Z3981 u20 20)⟩,⟨(R u1 Z408 1),Z1501,(R u120 Z2791 120),(R Z4064 u127 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1810,Z3317,(R (R Z4167 u126 126) u127 127)⟩,⟨Z972,(R u120 Z2053 120),Z3663,Z972⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),(R (R Z2562 u58 58) u178 178),Z4002⟩,⟨Z475,Z1558,(R u120 Z2908 120),Z4087⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1879 37),Z3420,(R (R u78 Z721 78) u80 80)⟩,⟨(R Z1040 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3753,(R Z1040 u92 92)⟩⟩,⟨⟨(R Z162 u20 20),Z1339,(R (R Z2616 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨Z520,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),(R Z4117 u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),Z3495,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1083 21),Z2220,Z3825,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),(R (R Z2353 u14 14) u48 48),(R Z3925 u96 96)⟩,⟨Z353,(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),(R Z4049 u127 127)⟩,⟨(R u79 Z555 79),(R (R Z1762 u100 100) u106 106),Z3178,Z4149⟩,⟨Z932,(R u101 Z1996 101),Z3598,Z932⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1227 120),(R u128 (R u112 Z2473 112) 128),Z3985⟩,⟨(R u1 Z420 1),Z1513,Z2824,(R Z4069 u96 96)⟩,⟨(R (R Z614 u80 80) u92 92),(R u36 Z1821 36),Z3322,(R (R Z614 u80 80) u92 92)⟩,⟨Z984,(R u57 Z2070 57),Z3670,Z984⟩⟩,⟨⟨(R u65 Z116 65),Z1296,Z2588,Z4008⟩,⟨(R Z484 u14 14),Z1571,(R u57 Z2926 57),Z4091⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1889 101),Z3428,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1057 21),Z2183,Z3757,(R u21 Z1057 21)⟩⟩,⟨⟨Z181,Z1355,Z2641,(R Z4029 u20 20)⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),(R (R Z4122 u106 106) u126 126)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),Z3501,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1107 85),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3871,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),Z2394,Z3930⟩,⟨Z373,(R u21 Z1464 21),(R u101 (R u85 Z2736 85) 101),(R Z4054 u106 106)⟩,⟨Z565,(R u36 Z1773 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4156 u124 124)⟩,⟨Z956,Z2011,Z3613,Z956⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),(R u57 Z2490 57),Z3989⟩,⟨(R u65 Z447 65),(R Z1524 u14 14),(R u120 Z2838 120),(R Z4074 u96 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3327,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1021,(R u57 Z2083 57),Z3696,Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2592,(R Z4015 u127 127)⟩,⟨(R u78 Z496 78),(R (R Z1601 u96 96) u127 127),(R u121 Z2930 121),(R Z4097 u124 124)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1896 101),Z3449,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1068 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3810,(R u85 Z1068 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2645,Z4034⟩,⟨(R u79 Z539 79),(R u36 Z1723 36),(R u121 Z3040 121),Z4127⟩,⟨Z901,(R u37 Z1959 37),Z3519,Z901⟩,⟨(R u85 Z1112 85),(R u37 Z2284 37),Z3902,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,Z1196,(R u112 Z2409 112),Z3935⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),Z2770,Z4059⟩,⟨Z576,Z1785,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4160 u127 127)⟩,⟨Z968,(R u112 Z2046 112),Z3644,Z968⟩⟩,⟨⟨Z88,Z1256,Z2547,(R Z3996 u106 106)⟩,⟨Z463,(R (R Z1548 u96 96) u126 126),(R u120 Z2889 120),(R Z4081 u106 106)⟩,⟨(R u78 Z704 78),(R (R (R u36 Z1844 36) u44 44) u164 164),Z3412,(R u78 Z704 78)⟩,⟨(R Z1036 u92 92),Z2124,Z3746,(R Z1036 u92 92)⟩⟩,⟨⟨Z141,(R Z1335 u92 92),Z2607,(R (R Z4019 u20 20) u96 96)⟩,⟨(R Z509 u106 106),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2935 121),(R Z4101 u127 127)⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u37 Z1906 37),Z3475,(R (R (R Z801 u14 14) u15 15) u48 48)⟩,⟨(R u21 Z1077 21),Z2214,Z3820,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1387,(R u36 Z2650 36),(R Z4039 u106 106)⟩,⟨(R u79 Z544 79),(R u36 Z1727 36),(R u57 Z3111 57),(R Z4132 u127 127)⟩,⟨Z920,(R u37 Z1970 37),Z3525,Z920⟩,⟨(R u21 Z1131 21),(R u37 Z2291 37),Z3913,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
