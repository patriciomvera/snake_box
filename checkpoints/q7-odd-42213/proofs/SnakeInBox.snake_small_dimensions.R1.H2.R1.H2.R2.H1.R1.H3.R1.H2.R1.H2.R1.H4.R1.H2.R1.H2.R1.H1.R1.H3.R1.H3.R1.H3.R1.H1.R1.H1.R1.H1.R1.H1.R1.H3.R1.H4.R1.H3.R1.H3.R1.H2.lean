import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 7315628109) (lf 1941739)) (node (node (lf 86321394720901) (lf 12214689846) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 14698586323) (lf 1007667)) (node (node (lf 117110136283283) (lf 17046683755) (lf 117110136283283) (lf 117110136283283)) (lf 136351657132200) (lf 53332555816989) (lf 69827176546398)) (node (lf 86322065875085) (lf 1859779) (lf 15504023779) (lf 3326251))) (node (node (node (lf 873787397950718084) (lf 12215148598) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637815465) (lf 7449747535) (lf 1080994218401956012)) (node (node (lf 113811198713999) (lf 1925187) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849681) (lf 9003002018649834406084) (lf 2056371)) (node (lf 1252047976952643590) (lf 4094124061) (lf 123709890977949) (lf 141303956250849)) (node (lf 104464343318678) (lf 1026937276964839618) (lf 61029942616103) (lf 3195211))) (node (node (node (lf 1105927) (lf 1376323) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 7583965263) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 136353669906516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 972895731106496662) (lf 17114783927)) (node (lf 1237141) (lf 4228341815) (lf 69825364451415) (lf 3211529)) (node (lf 10805813393) (lf 127008023044231) (lf 9076870068535266394278) (lf 3228003))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 123709085556881) (lf 508967238012370992)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858214) (lf 1794139) (lf 17114816731)) (node (lf 14698127515) (lf 4228358193) (lf 141302345474265) (lf 3211553)) (node (lf 10773132750418740527108) (lf 12175328519692063703106) (lf 132506789404901) (lf 98965710602256)))) (node (node (node (node (lf 548871) (lf 123155772080156) (lf 548871) (lf 548871)) (lf 127005875314855) (lf 15906513101) (lf 1941613)) (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 14698569875) (lf 67076786634802)) (node (node (lf 12147925125) (lf 139654620758136) (lf 12147925125) (lf 12147925125)) (lf 4228341811) (lf 53332555767885) (lf 141304358985967)) (node (lf 6936696433977169445004) (lf 5167947781) (lf 59930162274341) (lf 3309873))) (node (node (node (lf 4630585349) (lf 14228414548) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 7449862223) (lf 62129856897103)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030800529) (lf 9003002017000365523092) (lf 9224480056518695862450)) (node (lf 1237127) (lf 4094009373) (lf 123709890863261) (lf 141303889133792)) (node (lf 1318945) (lf 5839118407) (lf 495453140528414790) (lf 3342667))) (node (node (node (lf 2617434119) (lf 15033761888) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 6510223437) (lf 140203773255855)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 1108003719927611542) (lf 2039929)) (node (lf 1319061) (lf 8523341871) (lf 12913288357932669026382) (lf 3326221)) (node (lf 303139) (lf 7047012421) (lf 9076870067985174806694) (lf 3309933))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 1008921229322190992) (lf 141303419363561)) (node (node (lf 46732801122323) (lf 131956697071716) (lf 46732801122323) (lf 46732801122323)) (lf 12819292327) (lf 8255168603) (lf 8255283293)) (node (lf 14698111123) (lf 4161241136) (lf 141302345474209) (lf 3227941)) (node (lf 125905692598437) (lf 1925325) (lf 132506789404841) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 15771861020) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 13758931085) (lf 7584194605)) (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 62125695688721) (lf 51132995624981) (lf 2007251)) (node (lf 117108525670533) (lf 12819325083) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 486445941139210276) (lf 3350935))) (node (node (node (lf 9463472261) (lf 15436374118) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 16040730831) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 17047249022) (lf 44533509398537) (lf 44533509398537)) (lf 3959857203) (lf 52232641470487) (lf 16443547861)) (node (lf 14429642887) (lf 4094074909) (lf 1008927827197264028) (lf 3227907)) (node (lf 6509830161) (lf 6912794631) (lf 495452590436827174) (lf 3277139))) (node (node (node (lf 10134560903) (lf 1925288) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 7584096337) (lf 1974385)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 32988906012692) (lf 136904298930391) (lf 9445854497302812360920)) (node (lf 972865490509791368) (lf 12819325111) (lf 53332690051105) (lf 3326229)) (node (lf 1351843) (lf 57179973926920) (lf 7047274597) (lf 3309935))) (node (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 46732801122309) (lf 15772467302) (lf 46732801122309) (lf 46732801122309)) (lf 12282405033) (lf 16846135515) (lf 8188166236)) (node (lf 18143888236565) (lf 1597507) (lf 1013430876934635680) (lf 3227943)) (node (lf 125906229502117) (lf 1794243) (lf 1117020816129425576) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 1376291) (lf 1335431) (lf 1335431)) (lf 11342766245) (lf 8707854109071898083468) (lf 132507057823949)) (node (node (lf 9731956871) (lf 15302418532) (lf 9731956871) (lf 9731956871)) (lf 7583703057) (lf 46734747664404) (lf 2023635)) (node (lf 1237015) (lf 4094124085) (lf 6241820701) (lf 1148555360443678910)) (node (lf 12819062927) (lf 125908377247941) (lf 9003056068993060733092) (lf 3211591))) (node (node (node (lf 11074183301) (lf 16644333688) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 16040714383) (lf 140203907735783)) (node (node (lf 114910844559503) (lf 126458065109076) (lf 114910844559503) (lf 114910844559503)) (lf 12282405043) (lf 47834259308566) (lf 16712130791)) (node (lf 118209782145171) (lf 103916332548268) (lf 69825498701915) (lf 3318163)) (node (lf 15100813469) (lf 98531217821735768159698950) (lf 128108608413863) (lf 3277151))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 132506252353743) (lf 62129722695729)) (node (node (lf 10403111059) (lf 15033262176) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 15101272277) (lf 1007675)) (node (lf 1270064576834273307) (lf 140200551833775) (lf 53332622934048) (lf 3293463)) (node (lf 1351717) (lf 745549) (lf 66528037642341) (lf 3219847))) (node (node (node (lf 1155085) (lf 117659958689846) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 12147925139) (lf 16107044971) (lf 12147925139) (lf 12147925139)) (lf 2039991) (lf 1126020867820241050) (lf 7248511036)) (node (lf 51131384602653) (lf 811075) (lf 9445746396616225063072) (lf 3195179)) (node (lf 8412526040113556504708) (lf 6241787981) (lf 893035) (lf 10940022812))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (lf 10846928735012479320070) (lf 3984911095072614285324) (lf 1958123)) (node (node (lf 95117487743109) (lf 15772074038) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 14295916691) (lf 811091)) (node (node (lf 10537312389) (lf 17047576702) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 6241869909) (lf 69827176546366)) (node (lf 121506572230805) (lf 1613893) (lf 1876069) (lf 3178801))) (node (node (node (lf 1089541) (lf 548899) (lf 1089541) (lf 1089541)) (lf 15637749897) (lf 6375989319) (lf 1067481769849749676)) (node (node (lf 11745222791) (lf 1597547) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 8117540287063797563540) (lf 1859795)) (node (lf 1237139) (lf 4094074925) (lf 121510733455517) (lf 141304291852528)) (node (lf 104464343318670) (lf 954875284410613892) (lf 61029808365607) (lf 3244363))) (node (node (node (lf 1543577607) (lf 1597608) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 5436465169) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 139652204838996) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 1108004270019068054) (lf 16577781975)) (node (lf 1319063) (lf 8523341883) (lf 69825364418639) (lf 3260681)) (node (lf 15100813469) (lf 963883583311200390) (lf 8781695141208057757862) (lf 3309923))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 132505178579089) (lf 508966138500743216)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 34088551858198) (lf 6376104027) (lf 17114816699)) (node (lf 102814874558611) (lf 4228358177) (lf 123709890961569) (lf 3244321)) (node (lf 10773348923200854310916) (lf 1695949) (lf 136904835916005) (lf 100065222246416)))) (node (node (node (node (lf 548883) (lf 125354795368476) (lf 548883) (lf 548883)) (lf 127004935774343) (lf 14027432077) (lf 7584194661)) (node (node (lf 112711552868493) (lf 14227767363) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 8043744303020015894674) (lf 2023669)) (node (lf 14295408773) (lf 4501284810151336230938) (lf 6510321749) (lf 141304358887615)) (node (lf 8117288054694580748428) (lf 6778691653) (lf 486445941139456068) (lf 3211583))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 7449731087) (lf 62129856897071)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 1080961229026328744) (lf 9003002018649834291348) (lf 16712114405)) (node (lf 1499287) (lf 499757) (lf 121510330736797) (lf 3162371)) (node (lf 2214830097) (lf 6912860231) (lf 495453140528414758) (lf 3178833))) (node (node (node (lf 4764917767) (lf 15302197348) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 7583965261) (lf 8855513644349823500462)) (node (node (lf 1812111379) (lf 14362173526) (lf 1812111379) (lf 1812111379)) (lf 29140480991253) (lf 123709622509781) (lf 17249018101)) (node (lf 1220745) (lf 69823216705591) (lf 12913288357382577635406) (lf 3178773)) (node (lf 319523) (lf 57179973926980) (lf 1908841) (lf 3342701))) (node (node (node (lf 92918464454791) (lf 15772057652) (lf 92918464454791) (lf 92918464454791)) (lf 7449485359) (lf 1080978823360118928) (lf 132507192074449)) (node (node (lf 29139004465157) (lf 136354743648356) (lf 29139004465157) (lf 29139004465157)) (lf 16577388711) (lf 6376087579) (lf 8255283261)) (node (lf 14698373275) (lf 4161241120) (lf 141302345441489) (lf 3309861)) (node (lf 125906229469349) (lf 1695939) (lf 136905372803301) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 15906611405) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 15033172035) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288702993) (lf 51132995510293) (lf 2007219)) (node (lf 117110136348821) (lf 12550824091) (lf 6510321693) (lf 1153061709118619838)) (node (lf 12819112087) (lf 46734412128261) (lf 9003074085041039229124) (lf 3178821))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 14027448463) (lf 69826438291503)) (node (node (lf 2951695242168969052172) (lf 117661971955796) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 3557187603) (lf 52232641372183) (lf 16443547829)) (node (lf 14429905047) (lf 4094009373) (lf 995415378645057692) (lf 3252619)) (node (lf 1297089471455658000) (lf 56630687948871) (lf 135805726957799) (lf 3178845))) (node (node (node (lf 11208302727) (lf 16107503728) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 6510223377) (lf 62129856946257)) (node (node (lf 3025491222364862709779) (lf 139652339056726) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140413874196) (lf 15101272279) (lf 2056315)) (node (lf 1269787) (lf 140200551866551) (lf 53332689952801) (lf 3211543)) (node (lf 1368227) (lf 57179973910536) (lf 66528037642343) (lf 3342703))) (node (node (node (lf 11342520453) (lf 12214362166) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 10182836931262867980292) (lf 131956831289446) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499317) (lf 14832853147) (lf 8188166204)) (node (lf 51129505521691) (lf 565315) (lf 1153045214430691488) (lf 3309863)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 1117024664621465768) (lf 131951059927056)))) (node (node (node (node (lf 1597575) (lf 1376419) (lf 1597575) (lf 1597575)) (lf 11879653543) (lf 1695823) (lf 132507057823917)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 11216124826914795126800) (lf 50583239688212) (lf 2023603)) (node (lf 47832446984211) (lf 4094124061) (lf 6241755165) (lf 141304358969585)) (node (lf 12819030159) (lf 117111747289221) (lf 9003074083391570215076) (lf 3227975))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 1071971074416623758) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 14227955796) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 51682885550102) (lf 16712130775)) (node (lf 12282159239) (lf 103916332548252) (lf 53332690001999) (lf 3326211)) (node (lf 1319057) (lf 127008023109831) (lf 127008828350631) (lf 3293535))) (node (node (node (lf 11208417415) (lf 12080144436) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 123709085573265) (lf 62129722499121)) (node (node (lf 12013723795) (lf 15772418144) (lf 12013723795) (lf 12013723795)) (lf 34638307680295) (lf 16711885013) (lf 8523833435)) (node (lf 1270064576834265106) (lf 17114325175) (lf 53332622835744) (lf 3195163)) (node (lf 29140078338053) (lf 647235) (lf 7584161893) (lf 85771570872336))) (node (node (node (lf 9887652997286160605188) (lf 123157516910646) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12819243183) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 14295408787) (lf 16108052592) (lf 14295408787) (lf 14295408787)) (lf 1482921) (lf 1810525) (lf 2089087)) (node (lf 51131384569877) (lf 1614019) (lf 1859683) (lf 3244331)) (node (lf 1368103) (lf 7315529805) (lf 909419) (lf 11275567132))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 548869) (lf 548869)) (lf 10847144907794593103878) (lf 14027432133) (lf 1925347)) (node (node (lf 112709673787525) (lf 131953610063926) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 14698602707) (lf 811059)) (node (node (lf 12147990677) (lf 136355548954736) (lf 12147990677) (lf 12147990677)) (lf 4228358203) (lf 51133398294557) (lf 69827176415294)) (node (lf 121506572230797) (lf 5704884293) (lf 59930162520133) (lf 3211569))) (node (node (node (lf 1409359877) (lf 1335363) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 7449731143) (lf 1957999)) (node (node (lf 13892706439) (lf 1925315) (lf 13892706439) (lf 13892706439)) (lf 132503030833321) (lf 9003002018649834406036) (lf 1859763)) (node (lf 12282159251) (lf 4094074909) (lf 123709890928845) (lf 141304291852512)) (node (lf 104464343285902) (lf 1026932878448541828) (lf 56631493189671) (lf 3260747))) (node (node (node (lf 2617319431) (lf 14228455508) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 62128917192783) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 16577781943)) (node (lf 14563860617) (lf 4228309039) (lf 105785658228184424664186958) (lf 3293449)) (node (lf 123705863938193) (lf 1035941177349128326) (lf 9076843046387410583718) (lf 3342691))) (node (node (node (lf 1140924423) (lf 125356405981236) (lf 1140924423) (lf 1140924423)) (lf 1433647) (lf 132506252353681) (lf 141303419363565)) (node (node (lf 29139004465171) (lf 15301697636) (lf 29139004465171) (lf 29139004465171)) (lf 30239925518358) (lf 6241869907) (lf 16846119099)) (node (lf 120407060603027) (lf 4228259873) (lf 141302345474257) (lf 3326241)) (node (lf 99517413531813) (lf 1679555) (lf 128108608659625) (lf 9664225296)))) (node (node (node (node (lf 9518817198302440767492) (lf 126454307012636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 14832738501) (lf 62129722662989)) (node (node (lf 95118293049477) (lf 14228676692) (lf 95118293049477) (lf 95118293049477)) (lf 3288719377) (lf 1744981) (lf 2056437)) (node (lf 14295670933) (lf 12819341499) (lf 53332555767837) (lf 140204578824383)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 486445941139456036) (lf 3277119))) (node (node (node (lf 4630683653) (lf 15033720928) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 4058707078566841466894) (lf 69826572574799)) (node (node (lf 44533509398541) (lf 16644595832) (lf 44533509398541) (lf 44533509398541)) (lf 1466419) (lf 1761367) (lf 16712114389)) (node (lf 1761431) (lf 499741) (lf 1008927827197329612) (lf 3187075)) (node (lf 53328528777233) (lf 6912925767) (lf 468430992672604198) (lf 3211601))) (node (node (node (lf 4765048839) (lf 15436415078) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 3422724115) (lf 15772336214) (lf 3422724115) (lf 3422724115)) (lf 33538661720085) (lf 136903762043093) (lf 17249018089)) (node (lf 1777813) (lf 69823216672815) (lf 1843297) (lf 3227925)) (node (lf 417827) (lf 43985163288584) (lf 62129454243941) (lf 3211631))) (node (node (node (lf 11342520455) (lf 131953475846196) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 1080987069898670224) (lf 141303419363537)) (node (node (lf 46731190509573) (lf 139653278580836) (lf 46731190509573) (lf 46731190509573)) (lf 105015642742935) (lf 4501428942933745877018) (lf 8255152189)) (node (lf 981886983818403986) (lf 4161142816) (lf 141302345375905) (lf 3326245)) (node (lf 125905424130181) (lf 1794255) (lf 132506789388457) (lf 123154966773776)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (lf 8486322024707362447522) (lf 14832738445) (lf 7315693613)) (node (node (lf 918828892453707908) (lf 15033983072) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703085) (lf 50583239802948) (lf 2056439)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 6241820749) (lf 1153061709118554302)) (node (lf 10403111055) (lf 55531042021381) (lf 9003074085041039229092) (lf 3227973))) (node (node (node (lf 11074117765) (lf 1925283) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 16040714439) (lf 110620845065368920025317422)) (node (node (lf 114908697059469) (lf 123159530176596) (lf 114908697059469) (lf 114908697059469)) (lf 3959873587) (lf 51682885648454) (lf 16443416757)) (node (lf 12282159251) (lf 103916399665309) (lf 1008927826794610844) (lf 3260675)) (node (lf 1319069) (lf 56630151012359) (lf 131407277777095) (lf 3211615))) (node (node (node (lf 13355786375) (lf 16644374648) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 7583965201) (lf 62129856946225)) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 32988905898004) (lf 16711885015) (lf 1040507)) (node (lf 1270046982634954770) (lf 17114325179) (lf 53332555735073) (lf 3227927)) (node (lf 1466531) (lf 647245) (lf 7584161895) (lf 3252619))) (node (node (node (lf 11342585993) (lf 13087719478) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 10182981046450943836164) (lf 136354877866086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711606453) (lf 14698569883) (lf 8188035132)) (node (lf 33537319477269) (lf 581699) (lf 1153045214430625952) (lf 3326247)) (node (lf 125906229436549) (lf 1679437) (lf 1117024664621449384) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 12080021539) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 5436465223) (lf 132507057627309)) (node (node (lf 11745239183) (lf 15436636262) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 121510599237829) (lf 2056419)) (node (lf 47832446984199) (lf 499771) (lf 105180088500219139439820828) (lf 141304358969569)) (node (lf 855771900466610318) (lf 125907840311429) (lf 9003074085041038983332) (lf 3342663))) (node (node (node (lf 13221798021) (lf 12080971828) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 1712209) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 15772319828) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 119311441748119) (lf 17114783975)) (node (lf 14429642887) (lf 103915929829532) (lf 69825498701911) (lf 3350935)) (node (lf 1843361) (lf 118211393151111) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 13355901063) (lf 13087703092) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 132505178595473) (lf 508967238281003088)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 16711950553) (lf 8523833403)) (node (lf 10537361555) (lf 17114325167) (lf 53332488618016) (lf 3277083)) (node (lf 55528894341157) (lf 745551) (lf 8121032805) (lf 10939924496))) (node (node (node (lf 9887797121270329483268) (lf 125356540198966) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 2039989) (lf 53332555817045) (lf 69827243532351)) (node (lf 3394471143134332141588) (lf 1630403) (lf 6913040483) (lf 3260715)) (node (lf 56628540203047) (lf 6241755205) (lf 876643) (lf 98966515908636))))) (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 14832771277) (lf 2056427)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 14430134419) (lf 679987)) (node (node (lf 14295474325) (lf 139654083887216) (lf 14295474325) (lf 14295474325)) (lf 4094124083) (lf 6241869853) (lf 69826371108926)) (node (lf 121508719730843) (lf 6778626117) (lf 59930162520101) (lf 3244337))) (node (node (node (lf 2483101701) (lf 1597603) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 5302181903) (lf 69826572574823)) (node (node (lf 13892968591) (lf 16107044931) (lf 13892968591) (lf 13892968591)) (lf 132503030833297) (lf 9002984002601856041108) (lf 1728691)) (node (lf 14429642899) (lf 499765) (lf 123709890928797) (lf 141304291786976)) (node (lf 104463940632718) (lf 1630279) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 4764803079) (lf 14362673238) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 53331750412305) (lf 131407143362735)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 1108004270018969750) (lf 16577650871)) (node (lf 1777815) (lf 8523341879) (lf 12913153249393756520526) (lf 3178765)) (node (lf 15100813457) (lf 5436399685) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 1188959098322862084) (lf 126455917625396) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 3288719399) (lf 1080987069898670284) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 15772450916) (lf 46731190509587) (lf 46731190509587)) (lf 34088551759894) (lf 6376087635) (lf 1144052309766652090)) (node (lf 12550627475) (lf 4094042145) (lf 123709890896033) (lf 3178789)) (node (lf 95119098552453) (lf 1794253) (lf 136905372803303) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 10469859356) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 15906480325) (lf 7584194637)) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (lf 7583703087) (lf 51132995625029) (lf 2007267)) (node (lf 99516339626117) (lf 12685107355) (lf 6510321741) (lf 1153061709118619886)) (node (lf 8117414157133615939724) (lf 6778560517) (lf 468429893160960036) (lf 3309887))) (node (node (node (lf 4630814725) (lf 15302156388) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 14027448519) (lf 69826572574767)) (node (node (lf 44532435656713) (lf 17046683715) (lf 44532435656713) (lf 44532435656713)) (lf 3691421747) (lf 52232641470535) (lf 16712114357)) (node (lf 12282159239) (lf 4094074925) (lf 1008927827197329564) (lf 3195139)) (node (lf 6509830173) (lf 5839052807) (lf 495453140528185382) (lf 3162451))) (node (node (node (lf 9597689991) (lf 1376363) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 53331750395921) (lf 9372022478413690945710)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 32988906012708) (lf 14564384981) (lf 17249018073)) (node (lf 1777801) (lf 11732696719070832541742) (lf 53332690051153) (lf 3293461)) (node (lf 811043) (lf 57179302821896) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 9731907717) (lf 136351522422836) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 1080987069898653840) (lf 141303419117745)) (node (node (lf 46732801187861) (lf 15435915366) (lf 46732801187861) (lf 46732801187861)) (lf 9076653868811560468630) (lf 14832853203) (lf 7315628093)) (node (lf 1286173) (lf 4026925088) (lf 1153045214430691536) (lf 3211559)) (node (lf 99517413499013) (lf 1925327) (lf 1117024664621465828) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 139648446742556) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 1171471) (lf 15301640259) (lf 1171471) (lf 1171471)) (lf 62125695672337) (lf 50583239802900) (lf 2023651)) (node (lf 7822230220957683957892) (lf 1548349) (lf 51132995575837) (lf 1153061708850118846)) (node (lf 12819062935) (lf 97926681115943859833552900) (lf 8707908163813707907236) (lf 3342661))) (node (node (node (lf 13221601413) (lf 16107462768) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 13893165199) (lf 110621361578709332567638062)) (node (node (lf 114908697059465) (lf 125358553464916) (lf 114908697059465) (lf 114908697059465)) (lf 3691405331) (lf 51682885648406) (lf 17114800375)) (node (lf 14429642899) (lf 103915996946589) (lf 53332690034775) (lf 3293443)) (node (lf 10805813393) (lf 56630687883271) (lf 131407277777063) (lf 3244383))) (node (node (node (lf 11208351879) (lf 17047027838) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 101553901350691461298487312) (lf 62129856716849)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 9002857884217955877012) (lf 136904298930389) (lf 1007707)) (node (lf 1270064574820999186) (lf 12819292335) (lf 53332622934096) (lf 3277079)) (node (lf 1859747) (lf 630851) (lf 8121032807) (lf 3187075))) (node (node (node (lf 756683911430455428) (lf 116560447045686) (lf 756683911430455428) (lf 756683911430455428)) (lf 4058562945784431820814) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 10537312403) (lf 139653412798566) (lf 10537312403) (lf 10537312403)) (lf 1499305) (lf 16846119067) (lf 67077457805372)) (node (lf 51129505521685) (lf 680003) (lf 1153045214162190496) (lf 3162411)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 1925227) (lf 139647641436176)))) (node (node (node (node (lf 1597587) (lf 12080930868) (lf 1597587) (lf 1597587)) (lf 11879653541) (lf 6376005711) (lf 130307497500845)) (node (node (lf 13892722831) (lf 876611) (lf 13892722831) (lf 13892722831)) (lf 132503030849705) (lf 119311307415701) (lf 2056403)) (node (lf 1252030384766599174) (lf 4094124085) (lf 123709890978005) (lf 141304358904033)) (node (lf 87971266216078) (lf 125908377182341) (lf 1892455) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 12215189558) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 6510223439) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 131955623329876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 1108004270019068102) (lf 17114783959)) (node (lf 14429905047) (lf 1564735) (lf 69825498701903) (lf 3178761)) (node (lf 15100813457) (lf 127007486173319) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 132506252353741) (lf 508967238281003056)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 1117015867454570708) (lf 8255135803)) (node (lf 12550643867) (lf 1144019321196298414) (lf 123709890961617) (lf 3293467)) (node (lf 55528894275589) (lf 745539) (lf 8121098345) (lf 11275468816))) (node (node (node (lf 9887797121271134789636) (lf 126456051843126) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 14430150867) (lf 1007699)) (node (node (lf 117108525670547) (lf 16644923512) (lf 117108525670547) (lf 117108525670547)) (lf 2039977) (lf 6510321755) (lf 69826438225983)) (node (lf 3394471143134332141580) (lf 1728707) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 56628003266567) (lf 7315497029) (lf 1007723) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12d2485c3ad0969 0x1c12486c3b30a76 0x11cc25b490f8daa 0x95c12c81889223) (w 0x1bc433f84949227 0x245e33f8704922b 0x12fa049c4110125 0x1a3c2ce49198d7e)) (q (w 0x1d9c0f145978b2e 0x1676006872b0e5a 0x170248dc2870151 0x1c0a48ec69b0d4a) (w 0x1a7c387491f8c4e 0x1a0417149218d32 0x249634384b69247 0x129401d80ff0041))) (q (q (w 0x1a4425149278942 0xabc17144a38956 0xb0c160835e8957 0x24ae23984969253) (w 0x4b4496c6bf0985 0x57407e8188925f 0x48c09480209263 0x130434c84c69267)) (q (w 0x9f417482168983 0x131e08684a485d3 0x212249ac7d90f41 0x12d249bc84509b2) (w 0x1ab4368493988e6 0xbec17e88549277 0x24fe1ae823c927b 0x217c438847f1259)))) (q (q (q (w 0x1a0c25a494190c2 0x2516341858e9287 0x1c024a3c6d50e01 0x12624a4c4b50cfe) (w 0x1b54381494b88e6 0x20f417f886e929b 0x1ad4263493d927a 0x7ac473823c898f)) (q (w 0x1c120f2c1d103ca 0x254636a894f868e 0x47a3adc7d90eb5 0xbfc3fd49538ea6) (w 0x4344024955902a 0xabc16949578ffa 0x9cc13782e092b3 0x9ce0da819e84df))) (q (q (w 0x20f24adc33f06d9 0x1d624aec845021a 0x1ef43d347398e72 0x1d6611483e10efe) (w 0x109e213842b1291 0x10ae114873d0f01 0x163a3c0c9170969 0x6d40a849498d0a)) (q (w 0x1d563ea875492bf 0x255c082810710bd 0x148c29583f292af 0x20f417b885892c3) (w 0xbec179883e92c7 0xbdc3ff496592c6 0x93c11e49678ff6 0x20e4456802092d3))))) (q (q (q (q (w 0x213c17b8880915b 0xbdc17f888692d7 0x25be0ae80e092db 0x5424b8c3530479) (w 0xbfc42b49738386 0x25de36d870492eb 0x8a24bcc6870931 0x6f42bb477f8efe)) (q (w 0x212417f88de92f7 0x25fe0b0819e92fb 0x260609881270041 0x4b441588911265) (w 0x144c19886f49267 0x249e4b089269307 0x234a4b0c60b0df1 0x211a4c2c8cf0e36))) (q (q (w 0x182c4c2498785fe 0x261637a86f90daa 0x249c1cd84f10a61 0xb1435484a7094a) (w 0x5060a081271302 0x1c62493c47f0985 0x1bd24c0c92f0d3e 0xd1c1b649898daa)) (q (w 0x26361a382e09317 0x263e08180f70041 0x2ea4c8c3271311 0x1f5c3bb41818302) (w 0x3d4114874b1327 0x8a44c98746932b 0x1b94354407d80fa 0x265e19882ce9327)))) (q (q (q (w 0x14f44ccc4510ab5 0x267619386f49337 0x267e1f089350f99 0xe0c1e549a18c6a) (w 0x269615782e09347 0x1dec4d3c7d50e61 0x96c31049a9801a 0x12a212dc5930b32)) (q (w 0x269c3d149ab89f6 0xb3a4d3c3e1001a 0x19f42c649ad855e 0x26c629e84b4935f) (w 0x26c24d9c38b0929 0xe0c24a49b588e6 0x26e61a389a4936f 0x6940cf831106bd))) (q (q (w 0x1cee39e873a9377 0x165239ec2bd01c1 0x1a0c2c549bd8432 0x1aa24e0c495137f) (w 0x270e24286e5057e 0x1aa24e2c3830b25 0x1b5437849c789ea 0x143407784969393)) (q (w 0x273636986f49397 0x22124e7c37d0785 0xb424e8c87d0c16 0x275615789d3864e) (w 0xfca4ebc4510ab9 0x19e4339842f0c3a 0x954338461d86fa 0xc9c1b542558cf2)))))) (q (q (q (q (q (w 0x19c412a862293b3 0x2776371823c93b7 0xaaa4efc32706dd 0x184437949e18436) (w 0x279632a86f293c7 0x126a4f3c2af05c9 0x10f42ae49e98716 0x1b54285899c93d7)) (q (w 0x1ccc398800c93db 0x1cce35585928e63 0x27be1698687092d 0x6824f8c60b0de1) (w 0xc5c37a49f382be 0x27de1c5886493eb 0x21f24fcc42b0fa5 0xffc37849fb8716))) (q (q (w 0x27fe103823c93fb 0x15724d4c9a90451 0x1a041684a0188a6 0x281616186a89407) (w 0x11441e54a078dc6 0x1dee3bd82289413 0x162a505c50b13ad 0x1e8c1f04a0d8cfa)) (q (w 0xcdc19a823c8f47 0x283e33f86f4866b 0x176c1e54a11892a 0x58427c4a138716) (w 0x187c2ca4a158dc2 0x37606e82c4942f 0xc5250cc0810321 0x1a043824a1b82be)))) (q (q (q (w 0x287e2848494943b 0x1cae396872b0019 0x2772396c50d0ab1 0x26dc39949dd8c0e) (w 0x1bd446386090cfe 0xfca399c9850df2 0x14343ff498582c2 0x18d41a189f89443)) (q (w 0x27e6380870504ea 0x288e07184fb0949 0x12e4512c68705c9 0x28a61cf8598944f) (w 0x1c62515c6870971 0x17c4e74a2d86b6 0x28c60ae818c945f 0xdba519c33f06d5))) (q (q (w 0x30251ac7e30532 0x1a0437a4a37810e 0xcc41684a3985a2 0x28f61cf84a29477) (w 0x28fe423853d10ad 0x1c62520c0ff12dd 0x277411e8a4386aa 0x30c0448466948b)) (q (w 0x24f2523c1c10176 0x14343fd4a498d92 0x293603780bc9497 0x30a527c48b0d51) (w 0x11cc4e54a5180ea 0x5b406f86a894a7 0xcc407782d094ab 0x296603183d094af))))) (q (q (q (q (w 0x271a52ac6e714a9 0x6d44e3ca5509ee 0x9f40d381a501ba 0x84c11a823704fe) (w 0xb1c02f81d305fe 0x296e17f821294ab 0x16ec35c82f914a9 0x14f425d4a558d96)) (q (w 0x21e252ec119074e 0x29760fd8a5d1372 0x29741dd847f0281 0xbe417f8213046a) (w 0xdf435c81d309b6 0xb1c2a685bb00be 0x293a0a0ca550d96 0xb144e381610dce))) (q (q (w 0x9f409681230346 0x50c109823504fe 0xb1c0e982f905fe 0x17c1be86b90282) (w 0x50652a86cb0b76 0x5041f7812d0785 0x50602f837d14aa 0x50e308832f0de5)) (q (w 0x1ed20a0c14112e9 0x152c49ac3e1126a 0x29360408a4c938f 0x1cce28583270e65) (w 0x944527c30f0671 0x3040c88a558316 0x1c6c13c89e094bb 0x84c1a9871893c3)))) (q (q (q (w 0x8d60e982350dc6 0x1d411a83391461 0x297404389e10186 0x74c4c78a4d0042) (w 0x1d43fd4235858e 0x9e41298a4486a7 0xd4e1a980c3017a 0x296a4c7c6e31485)) (q (w 0x74c02f827d06b6 0x69408c84b893c3 0xe9c1e1843713c2 0x1ccc239805f06fa) (w 0x9fc05449e18352 0x29160ae819e9487 0x16e42dd89e10281 0x17c1be823493c3))) (q (q (w 0x294c1a98437085e 0x10bc21b852d0376 0xf0c1f783e307da 0x16f402f837d03a6) (w 0x504399848d0a9a 0x8d635c85b90b76 0x142c5058a010fe5 0x50438d89e1046a)) (q (w 0xd4e29884a4846b 0xd4a2ddc67f0969 0x289a0a4c1b50292 0x5240d243538232) (w 0x21141a983c307c6 0x9f438c869f0dc2 0x1b3c365821304fe 0x1ae40e981fb05fe))))))) (q (q (q (q (q (q (w 0x16f402f837d074e 0xb6411a81410a9a 0xbe417f883e8293 0x5264c38149046b) (w 0xbfc109827d1301 0x52417c84d503a6 0x16f402f86b90282 0xaa452841419492)) (q (w 0xcec117833c8293 0x17c0e98a5a8677 0xd4e26d893a867b 0x264441e43c3908a) (w 0x81c1e1850b05fa 0x16e40a082f9067a 0x81c38b88570d72 0x50417c833d04fa))) (q (q (w 0x296a0a0c5bd0d72 0x25d438b827d05f2 0x1bca19ec05f03a6 0x16e630583c3864e) (w 0xcf635c85bd0679 0x6940d084371309 0x103c2ca46cf86fa 0x26061c184a28e67)) (q (w 0x129a4c2c42f0ae1 0x1b244be499188fe 0x25d438e814112fb 0x146437a433d867a) (w 0x24aa513c33113c3 0x19ca528c0ef0a32 0x16a2529c6790812 0x297625c8a5b8d06)))) (q (q (q (w 0x1c0252fc09d0185 0x146424b4a618c4e 0x178c2c085c494c7 0x21c0c84a658d72) (w 0x29a6322823c94cf 0x2782535c485097d 0x10d43264a6d8daa 0x18c4319875894df)) (q (w 0x29ce34185ac94e3 0x16a253ac5810b81 0x11642bb4a778cfa 0x29ee290857294f3) (w 0x172253ec60b0de5 0x12e253fc625074e 0xeb425d4a8194e6 0x2a1626589269507))) (q (q (w 0x9f4176805b0425 0x22fc31388b885db 0x2a261d684b8950f 0x6924b4c27b12d1) (w 0x4342534a8b8146 0x2a3e2e485f2951b 0x1724548c69d0e21 0x11541e94a938d7a)) (q (w 0x2a5e36185c8952b 0x2a6635a847f1519 0x170239dc73b0019 0xd40624a9b8d7a) (w 0x2a7e04e81a4953b 0x1c621acc35912e1 0x115433149718c4a 0xeb42be85ac9543))))) (q (q (q (q (w 0xaae12782aa9547 0x14e02980570175 0x16fa552c0ef14c5 0xcc2534aa78b02) (w 0x1c4c32089dc9553 0xcfc3894aab8e2e 0x2ab634086d305c6 0x18e44c7893f1555)) (q (w 0xd543894aaf8d7a 0x1c5a558c9dd047a 0x246a38ac7150d2a 0xdc04947178872) (w 0x246e02b8a428127 0x852176c1d305d9 0x754162421583a6 0x1b9e30386e6858b))) (q (q (w 0x192a327c6030c9d 0xdf41e2464b8c06 0xe861bd83a0878b 0xe8a245c37f0915) (w 0xdec1d243a386f6 0x84e0e98212874b 0x193210bc1d3042d 0x1804310464d8c06)) (q (w 0x188e30086228c43 0x7e20fbc1d103ed 0x74c17441f983a2 0x37618980dc85d3) (w 0x25a2189c4cf1531 0x180c537496983a2 0x185e2fc86169487 0x812101c1cb0405)))) (q (q (q (w 0xddc23e41cb8396 0xe5e1b98396840b 0x7821dcc3750771 0x17ec31b41e18392) (w 0x18d62fd863488fb 0x78a2bfc5fd0afd 0x70452641e38392 0x28a63588a288c6f)) (q (w 0x2a8a526c6b51519 0x8c430e4a6f8ba2 0x1b3e0dc86ce8c3b 0x29c2213c543084d) (w 0x7242ce4a718bf6 0x1cde39b800c8b3b 0x32397c72f0019 0x1ddc114400d8e6a))) (q (q (w 0x1dde3bc82288e6b 0xf82114c77d0451 0x1e841f047798f3e 0x1e7e3d283e08efb) (w 0xf823d0c7a707c1 0x1ec410243e18f52 0x8163d782048f4b 0x15fa3d3c7c10afd)) (q (w 0x1f0c2bf47a98f8a 0x1cd63eb87348aff 0x8123bcc7d70ef1 0x1f6439742058fae) (w 0x1dde3ec87768e5f 0x1d323bec7d90ef9 0x1f543b4474d8faa 0x1dc63ea87708ed3)))))) (q (q (q (q (q (w 0x1e6a3cac7d50f29 0x1f543d3479b8faa 0x1d0e3e787428f4f 0x8a2006c7cf0019) (w 0x1f3c3cf42298f9e 0x1d163de87448f3f 0x1d7a3a7c7bd0e9d 0x1ef43dd475f8f7a)) (q (w 0x1cde3de87368f5f 0x1db23d0c7bd0f41 0x1e443ba476d8f22 0x1d463c887508eeb) (w 0x1d923a4c7910e91 0x229401047658f22 0xfae1f580208f23 0x821bfc37f0041))) (q (q (w 0x228c010437b86f6 0xdc61b880208f63 0x821bec37d0041 0xf9401043818702) (w 0xfc61f8802087cb 0x823ddc8430041 0x223401047bd9132 0x1f0e45880208f83)) (q (w 0x823e2c8a90041 0x21d401047cf9122 0x1f5e44e80208fab 0x823ecc8950041) (w 0x1f9c010484390ba 0x8640180208fcf 0xfca00fc01f07e5 0x541f94803904e)))) (q (q (q (w 0x6e00d83f2802b 0x1e421f9c8351005 0x75406e4791906a 0x1ec641987b081bb) (w 0xe021b8c82506e1 0x73c3d4438183ae 0x15fe0e7857e8f53 0x1eea0e7c1cf0f4d)) (q (w 0x20bc3de47a79036 0x1ef641487c08f77 0x1f123e0c83b0f85 0x20ac3e747c3906e) (w 0x1f3e41087d48f8b 0x1f623eac8310fad 0x207c42147d7905a 0x1f763ee87e68fb3))) (q (q (w 0x166a010c7f90041 0x13ec35186f90c12 0x1f9e35884a3094e 0x26a23fcc949059d) (w 0x22b2401c2b30562 0x23fc00a801b003e 0x4bc092837a904f 0x217636285c49087)) (q (w 0x117c33848758412 0xabc16846718c32 0x22461c184a6911b 0x1e9a44ac32506dd) (w 0x2a8244cc0fb0216 0x219a44ec2990c16 0x189c43348a3875a 0xa641b648a590da))))) (q (q (q (q (w 0x21b42ec88649153 0x21f42ec88849163 0x2a662ee88ec951b 0x1ff2551c5dd10f9) (w 0x15ba559c327065a 0x120c1bd4ab588b2 0x219255bc4a3098e 0x4943d34ab98bba)) (q (w 0x177c5504125825e 0x2a8610485c0825f 0x269a55dc3830951 0xf4a4d3c47708ea) (w 0x25e41684abd88a2 0x25de29c8976957f 0x2b06222844d07c1 0x38250dc2bb1435))) (q (q (w 0x57415e8487026e 0x1041c04ac381fa 0x2b1e15b82e2958b 0x1252564c0e30931) (w 0x14e42ac4acb89fa 0xb8a567c4fd159b 0x14045664ad18d0e 0x15f431385a88a03)) (q (w 0x2b4e04080c4959b 0x1f0256ac68105c1 0x2b5e48180150036 0x2ea56cc6090cb9) (w 0x2b7604c8adb810e 0x1972226c44d0ab9 0x182c2c54adf8852 0x2b861b98379112e)))) (q (q (q (w 0x2b8e2fc85ff0de5 0xe92572c6d514f9 0x1bc2573c411006e 0xad43444ae98bfe) (w 0x2bb636c86f495d7 0x9ac38143218642 0xdcc24a4aef84d2 0x9ac3834af186ee)) (q (w 0x2b545774af384d2 0x1eaa56ac26904ce 0x99c17347ab8ef2 0x17e45744af584d2) (w 0x2bde12186f895d3 0x2bb257cc3911381 0x12c2d64aed863a 0x108c21485a895f7))) (q (q (w 0x2bee0248afa95fb 0x162a57fc6390cf1 0x33c1024b018afa 0x1c02102c49109ca) (w 0x1c12581c5ff0bf6 0x2bea582c3430dba 0x90c3794b078afa 0xd0c1b54b098c2a)) (q (w 0x1ba42c386889617 0x2c3e50686f2961b 0x1642588c03d06f5 0x1d6c0ab4b138dde) (w 0x1d6e22983d282af 0x2c2630a89af1611 0x5400f801b0f75 0x2bde1238af6962b)))))))) (q (q (q (q (q (q (q (w 0x1c4c38c86390e51 0x2c6631c8718962f 0xbba588c1d11621 0xe9c2604b1b827e) (w 0x2c7e3698718963b 0x2c862fc85fd0b15 0x5fa591c6dd0e05 0x1174060415b82b6)) (q (w 0xfec48a4b25813e 0x1f2430b4b2787ee 0x2cae1268b298f42 0x2c2a596c7d30c69) (w 0xd241b64b0b863a 0x18f410685c0965f 0x5400d87c49663 0xd3a599c8cd003e))) (q (q (w 0xd041b5478d8f1a 0x1a7438c4b35863a 0x2ce65828758966f 0xe9259dc4750929) (w 0x2cf625284a7081a 0x117429881b70179 0xe9259fc3ed013e 0x1294253840d002a)) (q (w 0x1c3c34e85c09683 0x179c38d86391687 0x1c3c34e85be968b 0x179c5a286390282) (w 0xcb437a4b458e36 0x14e43d04b478a26 0x14e43d14b498a7e 0x11d45654b4b8a7e)))) (q (q (q (w 0x240c00f8ad69597 0x2d36217846695af 0x15725a7c50b0ab1 0x144c2ac444f889e) (w 0x2d4e229855a96a3 0x2d56285860b1381 0x45608981150041 0x4525abc32b06dd)) (q (w 0xa0410941018202 0x192a08ac5c50b7e 0x1b5448f4285850a 0x2d6e243837e96b3) (w 0x3025aec63f13b5 0x1c425afc2a1013a 0x2ea5b0c64106ba 0x108c2ad4b638132))) (q (q (w 0x1db40f04b658796 0x2d9621f8b6496cf 0xe1e1c386130b15 0xf2a5b4caf11115) (w 0x2bf25b5c37506e6 0x108c1e54b6d8afa 0x2dc61d583ca96df 0x2dce30983911229)) (q (w 0x8925bac0630449 0x7f41704b77842e 0x8041724b79868a 0x108420e85a896f7) (w 0x2dfe1d383ca96fb 0x3023e6c7cd08f9 0xdba5c0c0c30062 0x8042d64b838526))))) (q (q (q (q (w 0x182437c43b5876a 0x2e1e12581e0970b 0x1bec2df833d0b81 0x10d41e2433d8d6e) (w 0x14ba5c5c5b51713 0x185a297c53507ce 0x1d5c08f45358f8e 0xc404a4b8d801a)) (q (w 0x1cb2018c0c10186 0xa0c054472d835e 0xfb45c7c1a1033e 0x48c09487a69723) (w 0x2e563058b0e9727 0x1bda5cbcb8b0e1d 0xe2c1e746f78c26 0x2e6e09684c29733))) (q (q (w 0x18242cb4b9d89a6 0x2e8630c8596973f 0x130a5d1c3271729 0x121c2614ba58266) (w 0x1bc3d34ba78d76 0x2eae09181291753 0x2eb631483ab0b51 0x3125d7c5d71099)) (q (w 0x29cc4854bb1810e 0x292e525855c94e7 0x1e9a5d9c5df10a5 0x17025dac0f70206) (w 0x16520a0c5bf0282 0xeb44da4bb78b02 0x1ae435b884d10ae 0x27413c80ba9773)))) (q (q (q (w 0xcb44c44bbb8426 0x2efe21e8676977b 0x5025e0c4510cc5 0x2f0e35c85e30b02) (w 0xea4213c4270859 0xe2c2c7442d8c5a 0x2f1e1c58498978b 0x12625e4c2510175)) (q (w 0x17342c649bf937e 0x14dc2ac4bcb8afa 0x2bdc1b74bcd89fe 0x139c24b4bcf8656) (w 0x176457044e789c6 0x16043544ae1912e 0x21025e9c6ab17a3 0x1b543444bd585fe))) (q (q (w 0x128401d84a497af 0x2f6e0b0880097b3 0xf325eec50b15e1 0x35c1b84bdf887a) (w 0x2f8e0d789d697c3 0x1a224f2c9e50e05 0xde41bb8be5855e 0x2ef628c8bbc97cf)) (q (w 0x1c525f4c51915e1 0xa1c0d24beb8c82 0x42c5f04bed8e2a 0x2fbe4d888ae97c3) (w 0x18e444d85cf0b51 0x1b54457870f0c4a 0xdd457088a70d12 0x2fc644b837906ee)))))) (q (q (q (q (q (w 0x12925f9c4d9098d 0x28225fac4c30d16 0x2fde1b983750bbe 0x162a5fcc1af17b5) (w 0x2fee1bc83730bb2 0x2ff621e85df16d5 0x134c5ffc1bf0ae1 0x300e5fe85709803)) (q (w 0x13cc27a8be10949 0x301e0d58bda980b 0x2fea604c4650ae9 0x295c5ed4bfb8c16) (w 0x2fc4605c6b11116 0x21cc157868b09ee 0x229c6058ae097e3 0x1b544578bf10e3e))) (q (q (w 0xde41bb82af0d12 0x2b865ea88ab10e6 0x2f6e4458be917b5 0x2b86570885b0d6a) (w 0x30125f8c2fb1081 0x2fa44454c0589b2 0x5844008c0517d3 0x2b403e4ae195c2)) (q (w 0xdac1b7834500fb 0x15740bf8aed179e 0x5844008513065a 0x208c570889317f2) (w 0x21cc1eb8005113e 0x1f41b740ad82a6 0xcb42ae817f179e 0x227c4118513035e)))) (q (q (q (w 0x2c6203ec3d7000a 0x11f42d8889b0d7a 0xde41ed8375114e 0x10ac3e98bf7115e) (w 0x227c4118bcf07af 0xd041a38345067e 0x229c23184188b63 0x545fb852b0736)) (q (w 0x1be4040809f0c12 0x16c40d883630fca 0xcfc0da81a51142 0x8f404e87e48b63) (w 0x2284412823f0526 0x1544376836f07ae 0x5740d283710b62 0x1f4400815f036a))) (q (q (w 0xb7416f86890da6 0xdd425c84b50232 0xde444f882306ee 0xd1c1a2833f02a6) (w 0x1f65ee888b0682 0xd741ebc0a70349 0x234047823d002a 0x57418b83710322)) (q (w 0x20041b5815f036a 0x14342a888af0232 0x26c449c84b909f6 0x222c4a580e316d2) (w 0xddc450882506ea 0x216a2d8c07d06e6 0x18e43874ae197e2 0x99c4ca4b198d7a))))) (q (q (q (q (w 0x1b640d7855115ee 0x1a241b5836905a2 0xddc1578327134a 0x2c002889f1046) (w 0x12d4570899586f2 0xdd403e85b1091a 0x1f643980ad06ee 0xc6409087550ef5)) (q (w 0x2444f88230956 0x90c56a8ae10016 0x24ba005c36b06da 0x222c2d8c47f099e) (w 0x2c3aac8af17ba 0x2f74445400b911e 0x1bc0a884cf1047 0x1f940ae83710206))) (q (q (w 0x6a40d781b11002 0xd1c3aa489f825a 0x223c449889f0016 0x2e439889300fa) (w 0x1f6252868b1739 0x1d56269847f17c2 0x5442b8806317bd 0xdcc1ba81bd025a)) (q (w 0xdcc1bb8ac909a6 0x12e23aac7551116 0x2f5a44fc37706ea 0x1c7c42d88af055e) (w 0x177c42088a705f6 0x19a57bc37906ee 0x1ee4453874308aa 0x1b5445785490e3e)))) (q (q (q (w 0xbec42d82af0d12 0x141bb83db1082 0x15341ef83790012 0x2bdc1e78b6b000b) (w 0xf6e439837306ea 0x229c22f84590029 0x15d421e83cb0bbe 0xdcc450837507b6)) (q (w 0x6f41bb8375096a 0x2b40058755111e 0x225c2ee83ce87b7 0x12940a886b100c6) (w 0x5744008be909b2 0xf6c1b880d701be 0xdcc1ba889f0232 0x2c0de8755111e))) (q (q (w 0x13ec26c8b6887b7 0x1d0e31f871487bf 0x116400f801506e1 0x1ee645084070eab) (w 0x2b825efc71f12f5 0x2f7c45786d517ce 0x2c1ed83df0f72 0x295a3dcc873015a)) (q (w 0x13ec5784ae1855e 0x7b40fa830097d3 0x129c31086a30b36 0xdc40b6839f045e) (w 0xf3a056c6b1015a 0x177c0de815100c6 0x2fec44b80ad01b2 0x2fa444585250a4e))))))) (q (q (q (q (q (q (w 0xf7c364837306ea 0x1ee4453800b07b6 0x424570885a8017 0x2f841b888011116) (w 0xf6c00580d70306 0x10cc0d2400b90e6 0x35e36184c4815b 0x78a1edc45f0ea9)) (q (w 0x2f5445544c58ed2 0x15da005c00b0eab 0x133426147b988b6 0x1ae43684be18d76) (w 0x2fe61a3836a97d3 0x2fee252840d094d 0xf6a602c327059d 0x1b5453043db9142))) (q (q (w 0x1ae42f386d09817 0x303e2f18be8981b 0x304621e84fb0ae1 0x130a609c5250945) (w 0x6a60ac4bf00ba 0x130260bc45f08b2 0x305260cc13d077a 0x306e35d847f099a)) (q (w 0x1b4260ec347123d 0x307e35d84d10e42 0x3072610c1c30ae5 0xa143894c1d8daa) (w 0x308e35b82858e1e 0x1f9a612c53d12a1 0xb3c16881d901c6 0x30a607182d0984f)))) (q (q (q (w 0x30c1298311127d 0x6ec04c80bd034a 0x10f422980630fca 0x20941ba8b6b079e) (w 0x29d249fc3731142 0x225c35e86390416 0x175c2ee88411136 0x227c08c893f0b96)) (q (w 0xdd45f78bf7114e 0x2b240a8493f86ee 0x6a564c37306ee 0x131c1de8bfb09e6) (w 0x216c260810d0d6a 0x4c445086d517ce 0x22ba1dec4cf08fe 0x2c41183bd0b62))) (q (q (w 0x1b442043bd90e6 0x13d427984a49047 0xef449f888e97df 0xef65ea88ab0016) (w 0x24fe34a869f1829 0xdaa615c3251119 0x1c8c23287e5180e 0x20042b98571065a)) (q (w 0x1bec1a38161037a 0x2ff44534c0789e6 0x6f42b985710e3e 0x22ac60388af09e6) (w 0x2ff426c8bda97fb 0x2dac2ef88a697b7 0x301e44f888e97fb 0x2232616c1190262))))) (q (q (q (q (w 0x434083885b1566 0x54456480e31116 0x208e0de8c2d1046 0xf3c21e80050ae9) (w 0xdd425a83df16d6 0x223c1b981bd06ee 0x224c411800589a6 0x2b26439800b077a)) (q (w 0x177c2ba8c17114d 0x6f456488a115ee 0x22ac5ed882307be 0x224c439800b17aa) (w 0xcc4400400b877a 0x160028872877b 0x62c457825d155d 0x2f9c40086d5031a))) (q (q (w 0x2c450882514ae 0x226c2ef88a707be 0x222c0028af70bae 0x1643982af09b2) (w 0xdcc00280e31295 0x134c44784d91116 0x1417d885a800b 0xf6a002c1bd1082)) (q (w 0x121c07043db8036 0xaf609380f9057a 0xdba1efc4830949 0x22841ed48238356) (w 0x2abe20383db88b2 0x1662564c2610c41 0x18c0a84bdb8b02 0x4b408c8c06982f)))) (q (q (q (w 0xdcc1ba83ce980f 0x117c2948570985b 0x2dac57b8572985f 0x20040e18571087a) (w 0x2da424c84fb01de 0x222c42d837306ee 0x2bde439800517e2 0x300a5b4c34706d1)) (q (w 0x6e40028af70a4e 0x2f9c36984f89807 0x15c41ed84810016 0x216c0dc8c2f0a4e) (w 0x229c439800517e2 0x13e21edcaf71806 0x10c438a4c038dc2 0x10cc05b8b8e985f))) (q (q (w 0x13e0cf8151009e 0x38c0de8571180e 0x14005832505a2 0x216c1ed8801055e) (w 0x2ff205bc87317e2 0x30b2557c43d155e 0x227c2ef8119182e 0x1c7c45385b1111e)) (q (w 0x38c0de8aaf0aee 0xcc436a82d1115e 0x20045f380b70a3e 0xabc0028af707b6) (w 0x165f8885b10e6 0x2de1bc837717ad 0x278a1edc1bd0ae1 0x6e42b848018656)))))) (q (q (q (q (q (w 0x1d52557c52913c7 0xd1c1714005800a 0x198257bc2af0eab 0x30525ebc29908aa) (w 0xdd425a4bfd890a 0x2240624c0786ee 0xdaa619c4631863 0xcfc4ca4c35835e)) (q (w 0x30de2d8888e932b 0x21cc00289951125 0x30e60968150932b 0x125261dc3c5097d) (w 0xef44464c3d8a16 0x2f7444580e3020e 0x224c4398bf110b6 0x227c61b43bd800a))) (q (q (w 0x1f940dd81510232 0x30b41e5806308a6 0x2f74445837306ea 0x224c15780b7115e) (w 0x21cc5f8885b000a 0x26540d040b7877a 0x12d43f281190376 0x2dac4478453113e)) (q (w 0xddc1ba80b7099e 0x216c5ee888b0016 0x2e002889317e2 0x7ec4d2833f0e31) (w 0x22bc35e86390b82 0x225c36986d50b02 0x17745f388a71136 0x2fc442d8bf70bae)))) (q (q (q (w 0x22ac002889310e6 0x1600585cb17aa 0x2102005c4850985 0xcfc1b440b785ee) (w 0xef63608a2c86eb 0x249a3f2c28b06d1 0x9640fb48738d8e 0x5960b280e084b3)) (q (w 0xbba05bc0b70009 0x2d72447c6c106b6 0x227e38f83e308b2 0x1ef2453c92505c9) (w 0x22f400d8015003e 0x26561aa8a1a924f 0xa8411e89dd066a 0x4243de4a1b854e))) (q (q (w 0xf045ad4b5d81f2 0x2d6e36184c10986 0x2dae07b81030f79 0xb941a080c91351) (w 0x12e24d4c2e116f2 0x1af42df4bd588e6 0x170c36189ce97bb 0x138c1f04be78b82)) (q (w 0xd343ac4bf18802 0x135c49d4bf78696 0x30b601e81f69277 0x16a42d682710405) (w 0x30fe2c08874986f 0x1cea5d6c5d51759 0x2842620c0e901e2 0xc440b64c438a16))))) (q (q (q (q (w 0x175c2ef88f28623 0x311e186823c988b 0x1bcc015873b17e1 0x312616786f505a2) (w 0x29aa401c80305a1 0x4a44af4c4b8d7e 0xc46188819e989b 0x260a627c0fb094d)) (q (w 0xcbc37a4c518daa 0x12d41e3855698a7 0xacc0178b8c878f 0x124c16882d5055e) (w 0x4cc26984c0971b 0x315e30f859a98ab 0x1dea61fc5e5187d 0x92c37c44c5898a))) (q (q (w 0xa1c21c864a98b3 0xcbc62c82ce850f 0xb9402684b898b3 0x7346024c5b823a) (w 0x2a220e4c81d0392 0xe9c25d41cd88e6 0x317627d8988903b 0x30a106c20d14e9)) (q (w 0x206253ac465038e 0xffc1e5481985f6 0x318620783a298bf 0x1c64631c69f0991) (w 0x1b5429e870098cb 0x31a6285892a98cf 0x31ae2e1842f17cd 0x1704636c435139d)))) (q (q (q (w 0x72640c81c898df 0xcf240ccc6f10e9 0x142422648758c72 0x31c634f84a8889b) (w 0x1a22639c29d14bd 0x1b141064c758db6 0x21d62f38874841b 0x31de34a869f0985)) (q (w 0x29660a883a714b1 0x15da63cc6250e1d 0x2b9a63dc1c708ca 0x12940c884a30d62) (w 0x31f603183d295cf 0x73a2bfc3790afd 0xde43d441cf86f2 0x1ea620b8ac886f3))) (q (q (w 0x2d72564c47f17c1 0x1c7c55a4b5d821a 0x2c1e2e78b06956b 0x5025a2c6bd1689) (w 0x1ae45e941418d72 0x2f862fc8bf097a7 0x22722e6c5cd1599 0x14545b94acd8bb6)) (q (w 0x227e1f7889e96e7 0x2c2255bc10d156d 0xf8c59f4b098482 0x2d5e14a8b56967f) (w 0x2c5a216c5430859 0xf8c2364b178d7a 0x1a5c2e3446d88de 0x1454593446f8b86))))))))) (q (q (q (q (q (q (q (q (w 0x10b6220842c8b87 0x171e27e850907c1 0xb7439d83790d11 0x243c1d783ad0236) (w 0xb6400284b5096e 0x11cc1c5838d0392 0xb4a16ec473092a 0x1c7c6044b2783be)) (q (w 0xc1418382e097e3 0x30261d685a8860f 0x11c455d4c7f8afa 0x2c5255dc4b50796) (w 0x134c63d4b1591ce 0x3206341849698f7 0x45a641c0450405 0x152208bc017001e))) (q (q (w 0x128a642c77d0f6a 0x12142644c879346 0x6d40b64c898d7e 0xb920d3c1a5034e) (w 0x1252645c11b056e 0x3ca4fec51513fa 0x32360e4872b0e96 0xea449c841f07a1)) (q (w 0x114c0d6855c991f 0x177447441ad8a26 0x114c3f94c918bbe 0x191438c47f388a2) (w 0x26be4d78a7c9927 0x325609481230fad 0x1af42e4860314d1 0x5400f87dc94d3)))) (q (q (q (w 0x155a64bc7f10036 0x4746464c998a16 0x1afc2644c9b8236 0x117c2948574993b) (w 0x99c1388660993f 0x328e19586f49943 0x634141825d188d 0x311e0d082730316)) (q (w 0xb8c17080490241 0x14402a84c0994b 0x329e09b8b5a80ab 0x67a654c01d0022) (w 0x248c3814cab837e 0x15042a18758995b 0x17741e54caf8392 0x118422d80149963))) (q (q (w 0x156c1fc85589967 0x27e60e489f8996b 0x1caa538c1c914e1 0x724006472b8392) (w 0x1cbe0e4872e801b 0x1cea4d3c1c9134d 0x724398473b8392 0x1cde0e487368e63)) (q (w 0x10aa3bfc1c90efd 0x7243bd442b8392 0x1cd60e487348ef7 0x8a23bbc1c90eed) (w 0x72459c42298392 0x1d660e487589673 0x2fda4d4c1c91351 0x7245c64bf78392))))) (q (q (q (q (w 0x200e0e48802971b 0x3102624c1c91891 0x7242624c418392 0x131621f87588393) (w 0x32de26d84cf11a1 0x32e607b81031159 0x32ee39b87730395 0x80a65ec7370efd)) (q (w 0x32457d87370ee6 0x33063b381e2997f 0x160410485e50b81 0x3316395873e9987) (w 0x80e3bd87710405 0x1f5a663c4510cc1 0x236c00f80150036 0x332e39d83e09993))) (q (q (w 0x333621f83a90795 0x130a5a8c1af16a1 0x4e624386c70272 0x1b6436b86130eb1) (w 0x642667c6f50df2 0x27fa668c26104be 0x13d40b649ff83a6 0x1540a840df81be)) (q (w 0x4cc43944f58262 0x1de43d9851c90e7 0xb44015859c8a3b 0x107c32e459d859e) (w 0x16423d9c62d0e02 0xe2c2ee8499059a 0x7fc31985ae99a7 0x1e8c62081cf075e)))) (q (q (q (w 0x12d20ffc75907c2 0x335e2a18cd58752 0xeb41d78c4106f1 0x254e397895299b3) (w 0x171266dc1dd059d 0x3376361820b0782 0x1e8a66fc0c91919 0x18d2670c53b0a6e)) (q (w 0x3bc51c4ce384d6 0x10242b84ce58a32 0xe146654ce78826 0x33ae0fd85c099d3) (w 0x2a82676c6c51985 0x17842e04aa18d8a 0x170402f85be99df 0x33ce302860319e3))) (q (q (w 0x33d636a853d05b9 0x1aec60d847f1875 0x33e6308875899ef 0xf2a67dc31f0efd) (w 0x7642ca4cfd875a 0x1654616859299ff 0x3406071888c985b 0x2142681c11b096d)) (q (w 0x1640d34d058442 0x69a683c01700ba 0x342600b805b00ae 0x342e02e80591375) (w 0xfe4271841f1995 0x12d425c83cb0192 0x11cc1c58499092a 0x273a686c8a10bee)))))) (q (q (q (q (q (w 0x7942ca4cf399e6 0x180411d823711ce 0x180c55041e58c0a 0x28741704aa18c0a) (w 0x343e10d8850943b 0xdb40d48d0b17cd 0x11bc35e8903068e 0x8dc3018d0f0b82)) (q (w 0xb64145860507de 0x240c35e8718846f 0x180c303833f068e 0x214411082369a1f) (w 0x220c1108aa0846f 0x1dda11bc851046e 0x336a688c76f0492 0xc9c4354d138646))) (q (q (w 0x34561458b6905f6 0x345468bc2f71105 0x15242a88cce9a2b 0x12dc34483b309d2) (w 0x804398847b0972 0x1dec2be88a105ca 0x34662fb87770f6a 0x346408e82df1351)) (q (w 0xb441a081dd03be 0x17dc1b4836f059e 0xabc5bc828b1142 0x8de193823711e2) (w 0x165468cc1d91809 0x21ac157823711ce 0x1b04466888305f6 0x1a2c68a89030d7e)))) (q (q (q (w 0x240a11bc6050c02 0x220c68ac3470e32 0xcfc301860705ee 0x180c30387189a37) (w 0xc9c68d83689a3b 0x21aa11bc2370516 0x79211bc23705f6 0x2a220f2c8e70d66)) (q (w 0xcfc68a4d1b8232 0x240a68ac6030c0e 0x345668a83470d7e 0x180c30386bf0e1d) (w 0x348619383689a3f 0x348e18c83230855 0x3122692c9171215 0x1ac42ca4c498a86))) (q (q (w 0xc7419587589a4f 0x29ce1d68a729a53 0x2a061db811d1501 0x1bc211bc23710a1) (w 0x1c52695c6d70a06 0x1302696c603067e 0x341411b4d2f825a 0x341621587d2846f)) (q (w 0x2332698c05f0789 0xb3a699c4d3075a 0x7944284d3583b2 0x34e631587589a6f) (w 0x1bca69dc2ff10a1 0x14f42ab4d3d8daa 0xb826a0c4511a7f 0x1641e24d43855a))))) (q (q (q (q (w 0x351e27f85569a8b 0x2e1e2c78b870b15 0x1c026a4c2b1059d 0x15c26a5c53f0c62) (w 0x2c1c39b4d4d8996 0x35462818b3a9a9f 0x150425a4d538716 0x32f26aac3ad08f2)) (q (w 0x1f1a6abc02b0192 0x1eac22b4d598e6a 0xb0409a8a408f57 0xff42ae41358906) (w 0x1e12520c44907a6 0xd0c5914d5b8e5e 0x357e65082e69abb 0x1bc268ec6bf1a39))) (q (q (w 0x2b026b0c6d709c6 0x358e2ac855b09fe 0x359636c831f0de5 0x1cc2121c2430eb1) (w 0x181c5164d67804a 0x23c2516c6c10c06 0x28b44814d699506 0x35b614a83689ad7)) (q (w 0xe0c4a54d6f8656 0x35ce14787589ae3 0xad46bac7770edd 0xfe432e4d778396) (w 0x2dba6bcc60f0de2 0x4fc5424b6f883e 0x35d66ba81ca9af7 0x1dfa6bdc6c71af5)))) (q (q (q (w 0x6926bec3490686 0x29dc48f4d7f9236 0x36060d5836a94ef 0xbec42847f18fe2) (w 0x361623989fc9b07 0x247a6c3c2f710a1 0x1b14177491f8dba 0x362e01984a29b13)) (q (w 0x1240bb8c410a39 0xdac21484e317c2 0x254444682e30e06 0x220c15783471372) (w 0x1bcc4c484011b0e 0x22842fb86d5064e 0x28f26c6cd8310d6 0x1a46264d8f8222))) (q (q (w 0xdc04987911b23 0x128c0c6819102ba 0x6361188527020e 0x6ca3c8c1fb0b5d) (w 0xda41b588fb0532 0x1c64387833f0e3e 0x364e46d86030c0e 0xe8c27d80370321)) (q (w 0x239c2ce859b18b2 0x1af44788d331a1a 0x1cc43b18d930d16 0x38c07480f103b2) (w 0xabc4468c5b059e 0x2a944088d6b1106 0x8c40de8339064e 0x181430083e90476))))))) (q (q (q (q (q (q (w 0x21ac6c689031142 0x136445e84731b06 0x304433143e991b6 0x30461258c590482) (w 0x16743bd86d914f9 0xb3c45085f71822 0x13ec4d988e69a1b 0x1c7c33985730bda)) (q (w 0x23c45bc8d0d11f6 0x1cc43b18d930d7a 0x11cc67280e918b6 0x8dc45086010c06) (w 0x214444682cf0056 0x220c19381bd055e 0x360c1f48a2d10d6 0x34ce46d8d8d1206))) (q (q (w 0x99c02487311a19 0x22841b489a505c6 0xabc167802b037a 0x2e8a686c327111a) (w 0x72434586991122 0xcfc1a083450e32 0x180c3038c111a1a 0xac0de80e30bee)) (q (w 0xabc193888d059e 0x119469687f08c0f 0x181c47d871f0cee 0x22f40c6881101ca) (w 0xc9c44681bd1a66 0x8c451688830672 0x8dc300823b0c06 0x21ac6c6890311b6)))) (q (q (q (w 0x34320c6c3e91b06 0x361c441888d01d2 0xcfc6c1886b064e 0x22f438f88fb1a3a) (w 0x23342698d1f0b62 0x236c6c68903031a 0x23fc2ee8d36831b 0x6341f4c5cb1a76)) (q (w 0x34ec2eb88fe8c0f 0x46c62447f1831a 0x26e4171890f0092 0x17dc1a386d5064e) (w 0x2692448c2af1142 0x220c303886b1a1e 0x17040fd88511542 0x18146c689030d7a))) (q (q (w 0x172c30187f111e2 0x19f42d5418d831a 0x21444488d168c0f 0x1fc66c1886b1206) (w 0x29a246dccf30b7d 0x8c40fd82df103a 0x8c6302823b106a 0x113a11dcd8310d5)) (q (w 0xd043ac444f8a1e 0x20d608e8730903b 0x1dea516cc8b114e 0x8c46b44c118682) (w 0x361c44187f105be 0xa541258bc08463 0xd141188a2d0ef6 0xac45085f70682))))) (q (q (q (q (w 0xabc0c682d1059e 0x8c611d8d871106 0x2b0430683910805 0x243436f87a30b8e) (w 0x3d42be84730d12 0x1d2c3bf81cb00f6 0x1cdc398876f0e8e 0x1674397872b0e76)) (q (w 0xa3c0d7811d0236 0x269417182950532 0x17dc118836906d6 0xb44167802b1142) (w 0x361c44182af031a 0x1af446d407b8476 0x18141f786030bd2 0x9040d8829a8463))) (q (q (w 0x1cbc1b4836b0f0a 0x804541811b05be 0x8c44788b7914e6 0xb3c015807b11f6) (w 0x1fc425688a105a2 0x8ec6c38883055e 0x8ec193818d10a2 0xdbc2a9866280f7)) (q (w 0x2a02201c2950496 0x1ca438a46df8402 0x180c3c2c33f0e8f 0x63469d87f10a9a) (w 0x183457c80f48fe3 0x1cac2ce8ce10e96 0x154408e811b0e62 0x1fc41b582e3035e)))) (q (q (q (w 0x22842fb88fb0806 0xb44167802b00f6 0x361c44182af031a 0x333c0f144038476) (w 0x1d643bd850f0ed2 0x17de0c688a10bee 0x90462c855106dd 0xabc1a083450bee)) (q (w 0x356c14d45f7831a 0x9040d8811d0236 0xdac4d282e304ce 0x100c32885f706d2) (w 0x228416882cf0056 0x8ec6c38883055e 0x63403d85370a76 0x16aa03dc23b064e))) (q (q (w 0x1d5a11dc26d04ea 0xac201cca5001a 0x269416780490192 0x21ac157888d0956) (w 0x233468a88a105f6 0xe2c4a2407b80f6 0x295c34389ca8bef 0x220c193807a8fe3)) (q (w 0x21446c1886b1b0e 0x4144ea886a80f7 0x2f7447848a181c6 0xfbc30189cf0bae) (w 0x240c03d85cb0c0a 0x233417d886b1122 0x34ec47f8d871106 0x137c62648db90a2)))))) (q (q (q (q (q (w 0x153445088db00da 0x361c4418851091a 0x23ea450c18d1a76 0x10f40f286750bb2) (w 0x14343f8855d10d6 0x8dc3008603035e 0x34ec47f807b0b96 0x1cc20c6c851031a)) (q (w 0x33745f341e581e2 0x26940fd85d711e2 0x228468a8d8310d6 0x361c441818d1022) (w 0x18141f7860310a2 0x34ec47f807b0b96 0x8c44488902831b 0x177c1f488fb10d6))) (q (q (w 0x23c44288aa11106 0x233403d85cb0bae 0x26f2118cd3b11fe 0x2f9c2ee88e70d62) (w 0x23c4428823119ba 0x172c0c688bd0bae 0x181469d88ff00f6 0x1ee30183ef0c02)) (q (w 0x636214841f0cc1 0x1cea118c04b19bd 0x10944a34237823a 0xfbe36b86f487d3) (w 0x185437946018a06 0x181636c86f28c07 0x1c0a408c65d11f1 0xa643314851868e)))) (q (q (q (w 0x1b546c283e090d7 0xb52441c5410a86 0x180a448c32303ba 0xc7430246038656) (w 0xe341d48cca9143 0x233610885c4917b 0x3b428285171995 0x17fc2fe86888a0b)) (q (w 0x1074212865c8a2f 0x239e1c283e091b7 0x31d2478c6db07c1 0xe2c1c288bd19b2) (w 0x18247dc0e908e6 0xc1438248ff8132 0x16045ee49038dba 0x15fa486c5e10c72))) (q (q (w 0x140c3d149458f42 0xc7c6a449bd8a2a 0x28b653a87e09397 0x1be2473c8e70929) (w 0x1a043784a8187fe 0x12d401682309543 0x2dc2398911092a 0x2be602183d08463)) (q (w 0x2f061c283af1179 0x34a12cc03504b1 0x46c25c4c498236 0x160431c8cee999f) (w 0x47c25c4cd98d7a 0x341f087570846 0x3c405b84731882 0x39c282411f81d2))))) (q (q (q (q (w 0x1d5e2f085928a0b 0x21b2563c11b158d 0x2194438886719b2 0x33ce01283d299df) (w 0x5ee0bd817706d5 0x1d5a686c6d30e1d 0x1ec11e47578b02 0xcd603d8334847b)) (q (w 0x1b3a12dc07b04b5 0x1ec4ed46cf80f6 0x25a603d896893b7 0x2ac21acc07b06b1) (w 0x1ec00a4ab180f6 0x6e03d801a802b 0x2d0200fc07b003d 0x1ec50d4b4180f6))) (q (q (w 0x32ce03d8cb29437 0x27fa623c07b188d 0x3244a9407b80f6 0x33644184953816e) (w 0x74c417883b106e 0x2bae36c8aea93ff 0x1d4454480c901e5 0x343e01680b707c2)) (q (w 0x321268ac0150fb1 0xd143bf4d178846 0x347e31c8bdc9a3b 0x1f525fbcbf71909) (w 0x34b600a801f0036 0x2b7a699c2af18b5 0x35846428adf883e 0x34cc6204d378c16)))) (q (q (q (w 0x345600d8d149a77 0x2e7c32f4d49803e 0x356e1458221043e 0x35a60f4861b0b29) (w 0x186c2cb4d6b8bda 0x12e26c1c5ed03d2 0x15226c3c41f15f2 0x1e9a6c6c3d507b2)) (q (w 0x2ac26c9c015003e 0xd745f54b6196c2 0x36561ae823c97d7 0x4a405283110349) (w 0x34ee2398d3a8623 0xdb4398811d15e9 0x1dfa6cbc345158e 0x165a6cccaed179e))) (q (q (w 0x1bd430486811a6a 0x365e6cb8d989b37 0x2bec61b4d9d907e 0xd1468781ca9b3f) (w 0x3cc0038ac71916 0x14ec670874d0ee2 0x343e0d7802d0a6e 0x78a6d0c081007d)) (q (w 0x31643b48da38b12 0xffc3408ce1059e 0x20f419386f90dea 0xdbc134836a9b4b) (w 0x21641938d999b32 0x12540168af11b2e 0x343a6d3c92b08e6 0xc9c37c4da99a76)))))))) (q (q (q (q (q (q (q (w 0x248a6d6c8591b57 0x36be6c286f906c6 0x33843d08d0f1b39 0x343e01685370a76) (w 0x6bc1b18c9b1245 0xffc6c2855d0df2 0xbcc4b28d0f07ee 0xb457882c705f6)) (q (w 0x185a491c473092a 0x1a0462c82cf0b12 0x25946d683270dea 0x1f246d38da905ee) (w 0x14ec67083e10f42 0x248c6d282f70a6e 0x1254578892b005a 0xffc6d74d0f88e6))) (q (q (w 0xb3a6cec473092a 0x1bd40f18daf8d02 0x2214193860b0c22 0x36a66d488591b5a) (w 0x36a2491c9231255 0x343c3b48da70ca2 0x14ec67083e10f42 0x12540168af10a6e)) (q (w 0xe14491892b08e6 0x3692687c473092a 0xb4687892305ee 0x11cc495849515e2) (w 0x6ac0338c8e9247 0x1cac39b873f1b32 0x32464d811d065a 0xb9a39fc4230972)))) (q (q (q (w 0x1d2c0268735068a 0xde2687c0f3191a 0xd142c285a50856 0x3345638c8b0d12) (w 0xcb464d84b91a1e 0x13a46b086011946 0x1ebc6cb4d0f990a 0x326c2a48d9d0f6e)) (q (w 0xf5401686f9065a 0x11cc24a83ff07b2 0x1254016873e87ab 0x1cfe687892b08e6) (w 0xb1c002892312ca 0x24ac2398495005a 0x11cc24a838515da 0x2f6e2f28bda8f6f))) (q (q (w 0x165c2d485e510fd 0x321443e84230852 0x19f416781d90b12 0x182437a86010d02) (w 0x20fc42c8dad064e 0x12541c180051246 0x1672687c4730f6e 0xc9c62c82cf0b12)) (q (w 0x3a469982af1b56 0x1cfc2398495092e 0xb400289231a1e 0x2bb42398497092a) (w 0x36b46d583d48e7f 0x14491873f07fe 0x11cc3db8495092e 0x1674120836887ab))))) (q (q (q (q (w 0x16940e5473f859e 0xc64191877e8b4b 0x343e19687fa8f6f 0x1bd26cbc2f307a9) (w 0x108c6c34d999b5e 0xffc300811f190a 0xb6441e8dab064e 0x11cc24a8d9715e2)) (q (w 0xbdc49183d51256 0xebc25c43d587aa 0x15f42c74923823a 0x361e14381a495e3) (w 0x8f435e83550e2a 0xd745f64d979562 0x1af41ae8c9297db 0x367608e8a889927))) (q (q (w 0x634647829900cd 0x365e5f68d969b4b 0x369e0da81bd1011 0x1f6a6d4c2d912c9) (w 0x1fea3edc1b50376 0xbec3fd4dad836a 0x36ce28583d49b63 0x36d611e835d1515)) (q (w 0xf5427185151909 0x21226dbcdb3000a 0x124c1e54db985f6 0x6c00a87a69b77) (w 0x3694429871f193e 0x252c1c6872f0e82 0x311c0ae81611b76 0x107c20d84fb1036)))) (q (q (q (w 0x2f5408d811d0232 0x4146dc82fb0846 0xf546db8db11b4e 0x14644b280051b66) (w 0xc741b54db187aa 0x1acc0f58bda9b67 0x36c61798db09b6f 0x11cc68bcd170971)) (q (w 0xf5428a850b09c6 0x11cc08c8d169b77 0x142c28a885b09c6 0x2fb411e4d1787aa) (w 0x3694436871f1b06 0xa44fb872f0e82 0x323c5b7815f0706 0x248c08d8c85188e))) (q (q (w 0x138c27d84731b76 0x145440f883d10b6 0x218c28c87fd0386 0x36c468b83d50a16) (w 0x2640c08caa991f 0x21946ad82990fc2 0x321469b8429031a 0x1c7c436886310b6)) (q (w 0x12643ec85730706 0x3dc081814d0296 0x70c68b8c8f01c6 0x146428a88630ffa) (w 0x138c27d84730a16 0x6066d8883d07aa 0x20f2647c09d0175 0x6044b14cab85ee)))))) (q (q (q (q (q (w 0x224c64241819b62 0xf5428584e30a2a 0xa7c152823c9a2f 0x34cc5c68b6e9a6f) (w 0x12e428583271126 0x21ea6adc4730846 0x345c6ad8da585ee 0x6041ea850b1092)) (q (w 0x356e6d288489a2f 0x1efc6d2cc410931 0x138c642854907fa 0x1efe2498b6e8a93) (w 0x1efc24c8af91719 0x3214211841f0972 0x153427184730f7f 0xf5428a8d17016e))) (q (q (w 0x15220c0c181064e 0x2dbc1e983cb008e 0x2e36074859c8a93 0x8f22d2c5a50d11) (w 0x30da1a8c35706a2 0xbcc4384c378afa 0x1efa68bc1811112 0x138c2398d17064e)) (q (w 0xf542858515115e 0xbec42b47bf8302 0x15226d8c1811a2f 0x3214446841f0926) (w 0x1efc6d88871064e 0x138c239850b0a2a 0x6060c088af07aa 0x21c21eac2f71111)))) (q (q (q (w 0xf1c24a454985f6 0xbcc41e43c788e6 0x6c01042f3907e 0xf1a3dfc015003e) (w 0x311a1e3c1810a16 0x22f424c48af82ba 0x36ee38f8b189b63 0x1bd41ff86d71179)) (q (w 0x324118832d0df2 0x12c05b8497092a 0x8c64888473096a 0x256a45ec0e31b61) (w 0x30c0d3895b8516 0x2a540d987df0132 0x15d40a7871f10a6 0x1e9c1e9843d0ae2))) (q (q (w 0x1cc43b28023004a 0x2f044de83e11296 0x57c0ae81610752 0x206c3fd8105188e) (w 0x259408d8da705f6 0x12c08c80b71b72 0x13ec4888473096a 0x8c428185150a32)) (q (w 0x36e60ae87d89b63 0x1c7c3f08a9510d9 0x10f403085750132 0x1f641e9806d0416) (w 0x252c3988023004a 0x5741d48bc1137a 0xe9c05b8c471146 0x207c41e850309f6))))) (q (q (q (q (w 0x22f428c87fd0386 0x36c443189650236 0x12c11885150a06 0x11cc4888119096a) (w 0x1861e38181016e 0xb4424c82b31781 0x1252118c60108e6 0x11cc1d48bc1137a)) (q (w 0x8c407480f10e62 0x12c05b83270c02 0x324c34e8a688463 0x364a1e3c23d00f6) (w 0x8c425a48bd8036 0x11cc03089110463 0x143440b40618302 0x2f060308d1694d3))) (q (q (w 0x345e1a2828f06d9 0x60448884730461 0x1860308bc110e2 0x2b1c0c0c26d0395) (w 0xd342d242319916 0x169617182e50dfa 0x1416282873b11cd 0x1412457c123115d)) (q (w 0x220a282c0ed01ce 0x9c402681cb0eea 0x12e465682e70b4e 0xd1c42088e788e6) (w 0x941e74bc180c2 0x1cec656c38d0932 0x18442084731106 0x33a61c68ce89107)))) (q (q (q (w 0x2f04259811d1105 0x1844b28347158e 0x12642258cf29107 0x1cbc3e983930c6a) (w 0x72c3b787750efa 0x1b6c21285a704e2 0x253c08d8707143a 0x11cc25a804b068e)) (q (w 0x25941c9c0611222 0xdba2d3c8411106 0xdcc67448838482 0xd1c05b88e69783) (w 0xcd416b48e780c2 0x364e1fc83ca99e7 0x22ba6d8c62f0e05 0xbec2d348af803a))) (q (q (w 0x12e402183ce8b4f 0x141464d4dbd875e 0x11cc6748cad0932 0x4740308347158e) (w 0x31d2282c8e70966 0x169c4b148e786f2 0x30fc5218cc292c7 0x150c2824c758d8a)) (q (w 0x216c4b183930a82 0x47a1c9c0610b4e 0x11cc6de84990a2a 0x125403085410726) (w 0x92c167411f88e6 0x1c0c32a83688a0b 0xc9c37981431afa 0x338c1b445a78daa))))))) (q (q (q (q (q (q (w 0x11642ba49638e06 0xd444f9823c9987 0x36fe57783689b7b 0x185a0ffc58503fd) (w 0x1bcc16a85890496 0xe4c24983270b4e 0x1b546c287a10f92 0xdcc03085410a86)) (q (w 0x7fc3444585823e 0x272462982c9063e 0x36142c289891256 0x15041c984730daa) (w 0x18408f83730a86 0x92c0178da2823f 0x7fe19386f305aa 0x26f218fc62f0cbd))) (q (q (w 0x125407480f10e62 0x1da40ff44998932 0x126436a8493137a 0x12d40258947084a) (w 0x32f20ffc473016e 0x314c48180e901e2 0x9d40ff8989092e 0x244425a89470096)) (q (w 0x11cc36a890f016e 0x47c0ffc39300c2 0x92612481e2823f 0x1a241bc8cd319b5) (w 0x1bf41a5877717c2 0xb8c3b7877504da 0x12cc1d685a505ca 0xb6400282af08e6)))) (q (q (q (w 0x364c1f044998a86 0x32b408d873b19d2 0x11cc69984990972 0xe4c08f82d9000a) (w 0x126603085430a82 0xe2c674873b11cd 0x12640ff4585871a 0x15042a18ce883ff)) (q (w 0x14699849500c2 0x7fc24b80e905b2 0x12661c9811f08e6 0x125c24c88fb1271) (w 0x34cc15781ff092a 0x18416c800508e6 0x21a2030c11f0726 0x47e030884f05f6))) (q (q (w 0x17fc34482af12d5 0x18408f85fd08e6 0x47e63785c480c3 0xfa0ffca430b81) (w 0x68a1c9c5970f52 0x4a44564499850e 0x18f42e045a58246 0x18f629088268b4f)) (q (w 0x1bf622d8461104d 0x239e11e89dd1329 0x2e4247dc1b11401 0xfec1e5490382d2) (w 0x26561c18a109257 0x692500c06b15b9 0x48c3e74a4384f6 0x2e4650689f095bb))))) (q (q (q (q (w 0x239a637c50b19e9 0x103c31048e7866a 0x31842ca440f8b2a 0x28061518a0098c3) (w 0x68a656c50b092d 0x7f42d54cd382ba 0x336e3078cf883fb 0x7a674c1230fb1)) (q (w 0x26ca67ac5210a52 0x192438c4cf989f6 0x1adc38e86d09b47 0x370623984948da3) (w 0x345231ec5290c79 0x169a68ac52119ea 0xf826e1c23d00f6 0x369628185151b4a))) (q (q (w 0x4746d2854312a1 0x36fa6d2c38b08e6 0x283453e4dbf8692 0xc9c506c60b0716) (w 0x371e50183c29b8b 0xa3c18f4dc9864e 0x372e1938ae4863f 0x17326e6c62508dd)) (q (w 0xe0c5cf45cd875a 0x373e54488f4973f 0x1c626e8c643139d 0x22b26e9c1a5050e) (w 0x46c39f4dd582ba 0xc9c1a38af7023a 0xbc55f4dd7855e 0x376e08e873e9bb3)))) (q (q (q (w 0x377634586970b31 0x1f0256ec12915b9 0x310a6efc1290246 0x23ec3fa4de18716) (w 0x36966d286f49bc7 0x242a6f0c3271bc1 0x1142d64de588e6 0x7ec1724de7879e)) (q (w 0x145428187589bd3 0x35666ac86169bd7 0x1b541938da51bad 0xd544f94da595ee) (w 0x37be22c88269bdb 0x82463a835705dd 0x31d622f857886af 0x33826f8c1610315))) (q (q (w 0x80465e47718ee2 0x37361d38dcc997b 0x29825a9c1b116a5 0x22a26f9c5410db6) (w 0xc8c0f148a98362 0x8f26fac2d105a6 0xd5a6fbc2a3053a 0x10f41e543578d8a)) (q (w 0x34761a08d1c9bf3 0x72a6fdc4dd0aed 0x3c1d14d119a22 0x37fe21785749bfb) (w 0x26ea700c059139d 0x20fa323c6470872 0x31b408a4e0385f2 0x28e051823c98db)))))) (q (q (q (q (q (w 0x381647585db1209 0x2352703c05b0b89 0x1702704c8dd0bb2 0x175c0304e0b8c8a) (w 0x7fe0ff85c49c1b 0x382a5f2cbe510d1 0x1ee35e823d00f6 0x297a705c5dd00c1)) (q (w 0x7ec6e64a5f8542 0xd561aa8d949c1f 0x2eda6cac12b02a1 0x9840c44bb78bc2) (w 0x384e3d08d7c9c23 0x1d6270ac00f18d9 0xa3c3db4e178562 0x386e322820c9c33))) (q (q (w 0xef269cc6291a71 0x361e1ad812b1b0e 0x286270ec1b106dd 0xd8c2ac4a198206) (w 0x2dae0838b6a9c3f 0x2b72439c4cf10e5 0x1aac6074add8256 0x31ee38f8c7a981f)) (q (w 0x269a598c6c51661 0x2dc646437786ee 0x32362668cf6934f 0x312266fc0b719bd) (w 0x5c4814c49856e 0xc4600b83109207 0x336a323c6430c8d 0x17ec69c4cdb8bf2)))) (q (q (q (w 0xb7636a82dc99ef 0x8c2623c1b5188d 0xd2c5914231800e 0x27e658189f89647) (w 0x31fa2c2c3730b09 0x11ec6244d398ba2 0x28060db8a009893 0xc42672c33119c9)) (q (w 0x3dc457431187da 0x388621785be915f 0xbba368c6d110ad 0x36f2711c6950d42) (w 0x6821a8c351153e 0xd746d14a9f82c2 0x389613e8cd89b47 0x1ffa713c06f02a1))) (q (q (w 0x26ea714c85901de 0x17744254a439486 0x287470787069c57 0xe8a4d8c53d1362) (w 0xd1c41f4a1d880a 0x34dc30e807a9c1f 0x38b60b584f88c3b 0x219a717c5d711c5)) (q (w 0x175c43f4e318bae 0x38be2ee8e2e9c67 0x75c41d86391535 0x17744174a9b83a6) (w 0x21b42e988669c6b 0x38e62ef88849c6f 0x33a271dc5df10d9 0x46457b4ce98252))))) (q (q (q (q (w 0xb540ef88029c7b 0x116c2b848919122 0x390615682ee9c7f 0x35f41b58e1906d9) (w 0x20408881909c33 0x391604f81a49c87 0x391e12582410cc5 0x8f23c6c2290f19)) (q (w 0x1b1440c427b84f6 0xa546be48198412 0x16040f68a289c93 0x39363db88909c97) (w 0xc6e18d83290efd 0xca61b58e4906dd 0x150423c86db09d9 0x2c9c1c7894889db))) (q (q (w 0x10141d2494983be 0xca411387b69c93 0x1ac47f42279c32 0xd6415f82ee8653) (w 0x386615882d0857f 0xb52518c0ff1461 0x2232441c3231106 0x245c4d84e4f8646)) (q (w 0x13425d49178a7a 0x19724d8c11d05ca 0x7c1bd4e518bbe 0xe7c1cc83f30036) (w 0x15ac4c083d29ca7 0xcc05e4981887a 0x11e425b4e55806e 0x39663a580f49caf)))) (q (q (q (w 0xb3a72dc0b70e56 0x340a72ece5b0056 0x11ec25b4d0388f6 0x1d624a9ce5b12a6) (w 0x32cc2b84e5f8a22 0x36560198d949cc3 0x2f2731c2990fbd 0x388433a4e658132)) (q (w 0x2cb62158b2c9c43 0x1aa2733c4810941 0x1a1c4854e698902 0x37a66f485c49cd7) (w 0xdfa05fc0bf0fbd 0x17544264e6d87e6 0x14442ae4e6f90a6 0x27c01845118892))) (q (q (w 0x39c656e82ee8063 0x1c52150c2a10479 0x340c72d4e738c92 0x39de08684a89ceb) (w 0xdbc1b582951a39 0x39ee19f8ac69cf3 0x8de6038d03046d 0x18d2581cb031201)) (q (w 0x12ea31ac70104ea 0x242c1d686831b3e 0x5e40bb888c8e03 0x2526075894882f3) (w 0xc6a603ce5d1119 0xc6e3d08e791a2e 0x23ba41ac11b1069 0x35d272ec5fb1a72)))))))))) (q (q (q (q (q (q (w 0x12ac17283450682 0x17e42fd88109cfb 0x1df413887cc9023 0x397469c8a6f0f9b) (w 0xf2c01483969cbb 0x1e546704e7f87a2 0x1145124e819cfe 0x11ec6674a259246)) (q (w 0xeb436f8e5b199f 0x1d04667872e9d07 0x12cc6f44ccf80ce 0xa46674de9874e) (w 0xeb436f83cb07a2 0xabc6034ccf816e 0x2b6656c8592980f 0x241a70bce1705a1))) (q (q (w 0x10142c94e858bbe 0x177c40944098812 0x3a262eb88f69d0f 0x15ca745c4591179) (w 0x1a1411d4e8d837a 0x3a462408a149d1f 0x2a22177c13b05dd 0x195c6674ad195a2)) (q (w 0x1cdc41a8b7a8caf 0x3a4e1a08d1d0ef6 0x3a5652e82df0b5d 0x28bc2e04e97875a) (w 0x6a42b84a2f8b7e 0xbbe10882ee9d33 0x640eb88191041 0x2d8e0348b629043)))) (q (q (q (w 0x1e0a74dc0c91cb5 0x215a3c1c29b0e6a 0xc641674e0f9c1e 0x32ec3b781df0eee) (w 0xb8c08e8d130396 0x3a7615789a5158e 0xa042de84350c95 0x1c5434f8e230992)) (q (w 0x2d52140c6c10e26 0x14b22dec5db0716 0x101c2af8b5589e6 0x3a7e06281910312) (w 0x204647c84511021 0x12fa750c50b0de9 0x21a2751c47f0996 0xe2c5904ea58786))) (q (q (w 0x18ee31d8aa69643 0x1bca553c691097d 0x18241e14ea799b6 0x26f42838e5a9d53) (w 0x3aae05b87310f46 0x212c167858119fd 0x1b541e18a7d0c12 0x215c4298c1d109a)) (q (w 0xbfc424871d0e42 0xabc19386cd0d96 0x2b42b846cb9492 0xbfc365883e815b) (w 0xac0e446cb85f2 0xffe1ff861699ff 0x250e5be841f1285 0x17042df805f0425))))) (q (q (q (q (w 0xe2c2e88b009d5b 0x3ac660a83c49d5f 0x1aa2759c2f7108d 0x2c0275ac1d503ae) (w 0x1a8c25f4eb78716 0x10bc00d83c49d73 0x3af623088bc9d77 0x119a553c68b154d)) (q (w 0x1c6438984310cda 0x3b06370852c9d7f 0x33f2748c5231d21 0xeec5ee4cfd8baa) (w 0x373425a4ec38c86 0xc746574dcd928e 0x34741b44ec58656 0x243402f8cd89d8f))) (q (q (w 0x394c29284a080bf 0x254e73a89529d93 0xdb273ac4ff07c1 0x1a9c25f4af595ea) (w 0xdfc25f4ecb8d36 0x5cc28e4ecd86fa 0x30942a085430616 0x5ce030890f195e)) (q (w 0x19ea767c2ff0f4d 0x178c2cc4ed18e4a 0x1b6436b8cda9da7 0x3b5e1c387589dab) (w 0x7643408ea90b2d 0x3aa619382d505a2 0xfca76cc7211819 0x74c54b4edb8a42)))) (q (q (q (w 0x747674a9783ae 0x20e641c80190026 0x64009801d0f4d 0x142c1b2855c9dbb) (w 0xd962ef8451198e 0xfcc557c461155d 0x134c5ce800b01be 0x6ec0d08365105a)) (q (w 0x177c4148bd70fba 0x2a6c49988370b62 0x2c6c3e783470f82 0x4c0ea801d067e) (w 0xeec25682390032 0x1b0c2e086250b8a 0x3b6a06fc1d303ae 0x36dc41743658a52))) (q (q (w 0x207c4d983831036 0xcb46728a0f1422 0x7427d83650042 0x20ba1b2c0190026) (w 0x287450986210b2e 0xd942b8843d08c2 0x74411684d3038e 0x1f742e283bb074e)) (q (w 0x189441b882917ae 0x74c0eb86c30b82 0x3b6e00c8013003a 0x19741e58b9f105d) (w 0x20b40e884510b7a 0x20dc2e283a71db6 0x20a406f894d1536 0x75c36185c10c4a)))))) (q (q (w 0x2a6c41b85df03a6 0x1b0c2e08625129a 0x2e7e06f81d303ae 0x17742ef894d13fd) (w 0x394c1d24edb8c4a 0x293435a8bfb0a3e 0xabc40f8b5d098e 0x21cc08c87cf05c6)) (w 0x64009801d150a 0x131e267847f091a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,1108005919353659542),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,515045625780947561594479673489),(39,7969934780135912947860),(41,6494006103054195196039),(42,118761685328007),(47,1148550411634647175),(48,66527433515093),(61,631419546256495266526410383522),(62,68010194893611054587854996),(73,108313439240333),(81,837764099563708551),(86,68010194893606654997430422),(91,67),(95,62870636630557474967060496),(107,8523368657784919343254),(110,100067639189659),(111,8560329699923594256447),(128,959366236432547868),(138,609136625549358428175966994566),(139,954862087519248519),(143,74357498236005668575559814),(146,100616589467780),(151,544997684566949905),(154,117110270566547),(156,118761685704851),(160,9187550532977523703905),(161,67077793030189),(164,8892267485169968095374),(171,1769964133459124242),(173,5719867316400044381368080398434316),(178,66196437058138960729112723),(185,6378283311529443253856805568699093784026630129035180272615457),(188,418865005472260125),(189,51131451678741),(192,1324114369768120326),(198,508963938873499696),(211,8043636202331213807758),(214,6509797393),(228,32040223829836485148057604),(229,1324114368627269638),(230,56630687997974),(231,218259904036963),(240,1315079681447600132),(241,1315106069726666756),(242,119989023840511190087385094),(251,810742502202318980),(252,1026919682631049348),(254,4058752127208773836847),(255,628947897750361596845895303334),(257,32038674285319895036256262),(258,1751951388109856789),(262,8781695141208258961583),(265,819750800968704134),(266,1035927981531660455),(267,1035927981531652230),(275,14905541230839514701856),(276,1806001728584532012),(280,1324114371378864147),(282,2039862),(283,15089860038491833032708),(285,468430992672546863),(286,102266259734690),(289,2150158270771006118243477641109550),(292,1315106070867517444),(298,9445818464106941382829),(300,98967322140813),(301,73753330478608783041462468),(311,30239925592079),(313,86321998774414),(317,860289795288826018),(320,77380661375795979873607830),(322,77380661420849021933371598),(323,131957436235919),(336,8892168410377017901201),(341,1080961229026295973),(350,118209647952019),(351,631423775873356776761120276630),(354,837769598330101906),(366,4685896383670572982327),(372,126456656355462),(374,105014636109975),(375,9076838520244908998791),(377,11274731572),(387,33539064520742),(392,113810192171143),(393,118211795779765),(397,2292174755704676234238832385720349),(399,572019282331631663),(400,6174498845),(404,7305671852795540676743),(410,851279847053607069),(413,12685050012),(414,9408961004756541432034),(424,55314702657001751930126481),(425,1153058410315186389),(426,140200551743650),(427,628946084029577244384978870422),(428,1148522920622260386),(434,8523409193479831838805),(440,80273342496835),(442,12818284592),(443,32039670540121858879045636),(444,224307217989731),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(451,57181383442509),(457,594281345004011761899538546821),(459,11953940565911115702276),(464,125358554316997),(465,116561924366468),(466,125358017388676),(474,3837386691974577709063),(476,12027736550504854511622),(478,140204511707319),(481,8188166197),(482,126457663250566),(483,77077544288009656045215906),(490,139649319157814),(491,932349588215693462),(493,123709823844560),(495,9003002018649833898131),(496,15053020595190753755202),(498,923326993851793540),(500,69825297244231),(501,932334193106534532),(503,6174761020),(504,986377388634980484),(505,119860593524899),(511,13429734148748914237484),(513,212945636320753039272520499204),(516,9003056068993060839629),(519,604187283280763150675190579364),(531,38387453479846891496267846),(533,1842030525603495980),(534,69826572378191),(550,508960089911697440),(551,53331481591825),(566,131956429430928),(567,1071984270166769830),(574,13503584177088541343790),(581,981902380739747986),(588,8855513642148115513498),(593,990910679573102740),(597,34088551882774),(608,118761685827734),(610,2150175605558518084890695901233196),(611,74357239909523895241433150),(627,52232909922324),(630,572007736318550042),(634,972895727750643847),(640,572010485097168925),(642,490925348289396781),(648,53331481591837),(651,7181320242),(654,2150173130585465956269840052797468),(663,123160135106716),(666,14315177864286972772396),(676,139649319157812),(703,222108194734179),(706,21103644621068987272914609235778748422),(715,1062977070777794724),(718,247607957346947703477347958790),(722,136349576364152),(723,74357830281905344559308966),(728,17114521813),(732,67077793423413),(733,67626274054214),(734,62129185759317),(737,5704917069),(739,123314344747336099095494722),(742,572019281996062807),(763,468429892288667684),(768,6107603004),(769,8188108845),(770,7248248891),(771,554003234286264358),(779,13429734148748914294828),(782,2854842513474000280329566383196065650500247714),(784,131957301805228),(785,130307430383788),(794,906210496653181138927253831743),(795,936835043887792261),(797,74357830281905344760897734),(798,9150598491985956544632),(803,8818584112558756855958),(805,1080995317645164718),(806,1144046262788145326),(807,1144045712428351662),(811,279808000407376934012453265424),(824,77380144857964065217847501),(869,17249017952),(871,8301953676907440742550),(872,75264635327077459491618942),(879,468430991934283783),(883,139654822838458),(891,549494686051049532),(894,9150598490336890331256),(896,10847153946333620658230),(906,140754603065534),(907,131401304367238),(917,1751936540138848260),(918,53332622876701),(919,1769950938648330244),(920,1787965337157812228),(921,73753035317191154129739940),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,1842008532686258180),(926,7748447747163028619411),(927,247607957420766206619247853574),(929,1153061708514320574),(930,3318025),(931,9408956502256828285118),(932,3350797),(934,3252501),(935,3318037),(936,3350805),(938,69822679760918),(939,9003096605238333579460),(940,262470492037476332793191841836),(941,468427692124020744),(943,3318043),(946,3350817),(948,3252517),(950,3350821),(952,89162190343223924555874370),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,572008835561603134),(961,33853833920188962826453008),(962,9408956502256828284991),(966,38085074311363111413989420),(968,752161617890566214),(970,3252549),(973,3252551),(975,14794766178158820032578),(976,14942340130748496445506),(977,14610298737421724516418),(978,14757800630218742456338),(979,92368775725188),(980,16108069005),(981,2271892347914856037619194541916176),(983,3318111),(984,80273342496875),(985,4686022496006420889679),(987,1819512527668027438),(988,9445746394416597434513),(989,1026900988382969956),(990,954843394345042004),(991,981897982155915292),(992,1143994578694602878),(993,1080944183911415920),(994,963850593599782998),(998,2555860942180513008015369606545447),(999,819735405523927094),(1002,1035908187637710950),(1003,1008886589873487968),(1004,810728206269186100),(1005,10804756496),(1006,657604719426961424),(1010,11878776892),(1011,69218973125751846554730556),(1016,53332018634781),(1017,131951059804241),(1020,3837377668281373466660),(1024,8188207149),(1025,2150098844208105591415719610859524),(1032,131948576833633),(1036,70126220951341721758015622),(1038,2150158270771006118244576951386156),(1040,8560329699374241439798),(1041,32988570296337),(1043,1117012568181407864),(1050,14647106643980540108804),(1052,1335416),(1057,887309742778802308),(1064,69827176546359),(1070,8560329705973257527462),(1077,508966138500743185),(1081,14430150839),(1082,1148554810352263394),(1089,29140078297108),(1094,32989040254996),(1095,1148518522240155798),(1096,262473816140686350512724017158),(1098,29140279623709),(1100,117109263868038),(1102,62129387118609),(1103,9408924972660719100111),(1104,884795),(1105,1035926876180766772),(1106,8855473082259450224692),(1107,423386197419933718),(1108,62128917037073),(1110,1116972980930379896),(1111,120957017759891),(1112,8855464075059792781364),(1118,119860593524904),(1126,74357498236005667501957255),(1133,508966138500735047),(1139,9408654724793481052317),(1144,123315119627687931564097602),(1149,6510313489),(1151,7305658333200229924999),(1153,986376289391894672),(1157,56631157776466),(1158,1148550411634647238),(1159,8523595838),(1160,51682885672982),(1161,6383316631413488566420),(1162,59379802611780),(1163,70126220505421030774784055),(1164,1148536666665402566),(1165,113260906021007),(1166,1071984270166614182),(1167,572019281995743291),(1168,140754603065555),(1169,47834259185671),(1170,51682885394454),(1171,981901280825409620),(1172,1144019320726470803),(1173,490949539155984452),(1174,1148536666665402518),(1175,140202229817554),(1176,6936791011218812985484),(1177,10134519894),(1178,12950091770787864870978),(1179,119308286689364),(1180,51682885673030),(1181,9445854497302006997205),(1182,983092),(1183,138003206561927),(1184,65288635762665729982890036),(1185,3837386685927398170694),(1186,262474119626695511910847709250),(1187,8523726942),(1188,468429890140741637),(1189,47834460618772),(1190,8523726910),(1191,69827176415287),(1192,8523595831),(1193,28412966872730374338822148),(1194,10469965852),(1195,81919253839900),(1196,30240126828564),(1197,12819243040),(1198,92368976642100),(1199,972863841242349704),(1200,62129185718332),(1201,906210496653181138926179958844),(1202,442420),(1203,10469425180),(1204,105015844151461),(1205,876598),(1206,11342381110),(1207,7748434238013413949587),(1208,1148555360443285615),(1209,8302007697010540576904),(1210,17047691390),(1211,69825498669118),(1212,46733808001044),(1213,140752589619408),(1214,16711942240),(1215,986376289861681294),(1216,636369190387565558250957766664),(1217,67076719288349),(1218,8302025743848468701344),(1219,16711860310),(1220,8523579452),(1221,69822679744544),(1222,69822679760934),(1223,140204243271867),(1224,9002984003701568995476),(1225,74357940935341590908985522),(1226,108308070047804),(1227,29140413874205),(1228,62128917299232),(1229,572019281593294880),(1230,8188035125),(1231,13540387581146570522690),(1232,2271904730338006202848682145497134),(1233,108308875313222),(1234,34088551882790),(1235,1918587496001439842308),(1236,17614360195764021198591594200123359236),(1237,9002970490152766570589),(1238,32989040255012),(1239,4169450606599497809956),(1240,423386197420032007),(1241,55531511914578),(1242,572010484829167686),(1243,108308070047826),(1244,69822679785510),(1245,9371765740244883914894),(1246,14610298739071461736514),(1247,3984965149813551693844),(1248,3984965149814021595204),(1249,74357940935341591244529847),(1250,9003074085041039228997),(1251,311992929939422362203222278210),(1252,8523710556),(1253,3959857188),(1254,16845078588),(1255,117661570228358),(1256,1080989267109191734),(1257,3557179412),(1258,3691421716),(1259,62128917282848),(1260,4161183776),(1261,77380144857964065150599372),(1262,1148555905367113890),(1263,3557163040),(1264,67075914039325),(1265,1013430876934635677),(1266,4686022496003333521457),(1267,30240126844950),(1268,55531511914516),(1269,114905475416096),(1270,69825498619957),(1271,414377898519330836),(1272,67077793423452),(1273,855786744276295830),(1274,12684574812),(1275,1026919676791791668),(1276,38387896282777701094899756),(1277,1026920776303419446),(1278,67075914219597),(1279,734156016010969188),(1280,779215654804922503),(1281,67623992074260),(1282,75566940623001156505264275),(1283,77078097897519442973646995),(1284,508963939007643716),(1285,62128917225504),(1286,508963939276202044),(1287,6174695484),(1288,50583239688252),(1289,508962288934977606),(1290,1148538865957093533),(1291,73753035317191154129543332),(1292,8117414157133615865989),(1293,77077913146324988097437841),(1294,116562259910788),(1295,436895898602676292),(1296,6715317457704702353462),(1297,9002984002601855197205),(1298,391843405627465735),(1299,67075913981981),(1300,8560320698775009263749),(1301,47833453846550),(1302,596755107654527193536763691024),(1303,74357719601440902302318798),(1304,8117526762517664342163),(1305,12818284576),(1306,6715263423303052083232),(1307,62870636653085369849487502),(1308,50581561843732),(1309,29140413816852),(1310,8449599696438547349637),(1311,1144031964371361887),(1312,468427692728123400),(1313,9371765741894151356558),(1314,720662262109593742),(1315,594278926303732229409510375560),(1316,2039860),(1317,6198808623640297996320),(1318,972894631594852533),(1319,103915929829531),(1320,47834460495901),(1321,9445818464106941358256),(1322,544750745672169203825070211212),(1323,46732801359901),(1324,65289336783989725520003152),(1325,495453140528291910),(1326,4058752127208035762198),(1327,8892267488468502978696),(1328,572024230469492830),(1329,46734747344916),(1330,1121523316177813670),(1331,66497856833787026402869393),(1332,9371648620262064889941),(1333,1108005919353659590),(1334,69824693108765),(1335,56631627538470),(1336,314470321470415540720478142508),(1337,468430992404308006),(1338,8892344050210917433480),(1339,38387564232378275183771710),(1340,9445818456959042052256),(1341,9445746396066468855965),(1342,67077793423420),(1343,9076838540034976899143),(1344,50582702825532),(1345,56631157776406),(1346,1108009217821417622),(1347,8855473099851636269140),(1348,56630687973398),(1349,855780147206471815),(1350,8855464076159304409142),(1351,5030646720749273548753976197185702),(1352,9445881518900173889726),(1353,77380661366797577248817318),(1354,508963937061052424),(1355,1071983719337214115),(1356,1144039658134380649),(1357,1085495069048594558),(1358,62870636617056572025143429),(1359,986392782737481878),(1360,7248511027),(1361,1026920778719633462),(1362,46734747541533),(1363,134704671678662),(1364,73752444949314401467441285),(1365,77380661402831871288901794),(1366,9445881518892454961174),(1367,1013428677172764817),(1368,9445881518895878471842),(1369,12080873533),(1370,9408924968811891458255),(1371,66498890031610684440100996),(1372,1026919679208005684),(1373,4949452701289053749914950640992326),(1374,508963939007627272),(1375,382843355748802580),(1376,123314603042287727034376258),(1377,118209647976595),(1378,124804368728071),(1379,47832917008403),(1380,136903627808918),(1381,53332421550148),(1382,7584129041),(1383,572010485097603104),(1384,463918594536169494),(1385,62870636594536924620849285),(1386,69822679752751),(1387,1144034165945630846),(1388,4949482416688577983917176231100496),(1389,53199119357155448965939336),(1390,10134519862),(1391,508966138500866127),(1392,46732935602205),(1393,876604),(1394,69826572492860),(1395,544758907139085345617897300116),(1396,876636),(1397,53881573171255),(1398,753723),(1399,69827176046639),(1400,468430992873914404),(1401,69825296998447),(1402,279253416621113366),(1403,69822679785494),(1404,468418346409451527),(1405,468430992672219143),(1406,468430992672809039),(1407,77380661380308928101482672),(1408,486445941273698372),(1409,17046528094),(1410,8523595835),(1411,544992186538844167),(1412,57181383041069),(1413,8523309088),(1414,4021845122763840700453),(1415,486445941139210300),(1416,108312969494662),(1417,3837377682025805750308),(1418,1026940575633997924),(1419,9408965513853659775166),(1420,1153061709118578919),(1421,9076766462650871070886),(1422,118761685434439),(1423,1148553160883159163),(1424,58830852235349),(1425,69826370822199),(1426,8892262985418631422092),(1427,454892702778163205),(1428,2271899778577775274351287710793772),(1429,2271899778577775274351287710793789),(1430,277332120402588641210264829996),(1431,69822209974304),(1432,8892375605650314944687),(1433,981902380337037398),(1434,3959873568),(1435,1148553160883462334),(1436,2576128491365168170659189658861612),(1437,50583642480708),(1438,73752887684684622807072900),(1439,72846045768535756489457800),(1440,604183655986736918782690312340),(1441,77380661402830224840515750),(1442,1148554810352263265),(1443,8188076061),(1444,122408425186410819356295234),(1445,119688342092277903713206338),(1446,1080987069898653895),(1447,53332622876704),(1448,6510329885),(1449,6510329873),(1450,1008927826794610843),(1451,7583670304),(1452,69826572509246),(1453,8523368657781697724548),(1455,8892267488468502978700),(1456,77380661420849022000005282),(1457,792721505079361671),(1458,468427692862636064),(1459,1842000837849948164),(1460,69823015346224),(1461,86321663098964),(1462,468430992874135631),(1463,57180980633668),(1464,468430991464718404),(1465,6778691661),(1466,8560081976655523119113),(1467,4706088535477877643381044008779910),(1468,56628540227631),(1469,463901001544548359),(1470,468430992672694351),(1471,109408386940996),(1472,7674638256168252850309),(1473,32988368994321),(1474,15905554492),(1475,88255422209552704338296836),(1476,131407076188294),(1477,131407277514886),(1478,2028451430121335428689955502858246),(1479,7600779218981177393286),(1480,4169450606599498072132),(1481,11275526276),(1482,508963939276062780),(1483,77380661420849021463355526),(1484,468429892288561160),(1485,135254427492562),(1486,135255031472338),(1487,8560329699926882934905),(1488,8892375604549394137252),(1489,508963939276062773),(1490,1108004270019068087),(1491,1121515068900688019),(1492,756685011478978694),(1493,92369111359625),(1494,62129319985231),(1495,126455112474729),(1496,62870636653085369849487496),(1497,131952670613609),(1498,92369514045574),(1499,9003096605238333579428),(1500,9187591030180804223061),(1501,450660955346235410771977764998),(1502,8523522077),(1503,9445818464107209556049),(1504,32039855016569794759639046),(1505,1121527164602982497),(1506,468429893161099300),(1507,55531042127892),(1508,57128128270896396512624776),(1509,508966138433806372),(1510,53332421566496),(1511,6174384160),(1512,75566940623003906559590578),(1513,9224493560170953719986),(1514,47834460635158),(1515,62129789796369),(1516,9003002018649834406021),(1517,9003051565391419875492),(1518,9408911461862038323398),(1519,1148550411231887568),(1520,15053034108739421585474),(1521,62128917282845),(1522,6641377364520427208759),(1523,71939646596776409689276550),(1524,9445854496202495418584),(1525,140754603090095),(1526,1153061704084750486),(1527,9002997515050206584980),(1528,9408924968811890999441),(1529,1013430876733325493),(1530,66498890040635479102242964),(1531,17614218290707897049534109230584750124),(1532,69823015346208),(1533,9002984002601856114836),(1534,1108005919353659527),(1535,1013430876934635665),(1536,1013430876867526801),(1537,1148538865957093530),(1538,3557179428),(1539,25389656068923176257732614),(1540,495453140528414807),(1541,69826572509278),(1542,9445854496203099398360),(1543,1153058409308528856),(1544,14610298722576773791788),(1545,8302007727800557535380),(1546,1108004270019068039),(1547,972865490509791241),(1548,118761685901447),(1549,136903627808903),(1550,69826572509239),(1551,9187577559523157352663),(1552,1153045214430691485),(1553,77380661420850671200813262),(1554,69825498636343),(1555,69218973125751839574630450),(1556,81917643235378),(1557,30240126771220),(1558,604186074354943536044875022504),(1559,1153061706366836926),(1560,62871706577752443885592712),(1561,72845344589573134576918664),(1562,53330475188253),(1563,88859885128368867582066694),(1564,972895727750643848),(1565,74357424381469331744735366),(1566,53332018872388),(1567,1040457421293019305),(1568,15089819494550180372486),(1569,53332018757692),(1570,131956831363177),(1571,8117297061893835505812),(1572,391843405895991315),(1573,1148538315999994054),(1574,972863841108033671),(1575,9002984002601856041107),(1576,69825498357789),(1577,67076383744045),(1578,123709488152759),(1579,73752924623204367514050724),(1580,50581092057133),(1581,391858251249369095),(1582,14832099388),(1583,490949539357368390),(1584,604184865318429938479120285828),(1585,1130538760830238870),(1586,77078097870491797090189462),(1587,69826371133527),(1588,53332153114644),(1589,71939646596776409890603142),(1590,4990064567963310287404147288637574),(1591,572010484829167671),(1592,9261364524271848161428),(1593,7674633757517434462344),(1594,77380144799410672119685280),(1595,138003206561942),(1596,1153061709118619759),(1597,1148550411231879313),(1598,75323526479940),(1599,495453140528439383),(1600,54432000286740),(1601,1324087980348203017),(1602,311992929976338370547801489474),(1603,66498890031592538605486150),(1604,1148538315932745878),(1605,47832447107091),(1606,1121522765482598606),(1607,6494042131851214160008),(1608,131956697145449),(1609,140204511649967),(1610,123155436830816),(1611,981897982155816976),(1612,53332622876752),(1613,215421516141055859897210675204),(1614,1148536116573946006),(1615,9445818456958303469725),(1616,508963937866604583),(1617,8188035117),(1618,10256777048639016419346),(1619,8523368657781697699972),(1620,127008090284179),(1621,12282396724),(1622,53332018872340),(1623,2576128491667288936085707345477676),(1624,544991085618315332),(1625,1013429776952729733),(1626,53332622811168),(1627,119311306784854),(1628,1116979029250982008),(1629,30830043577577798159613956),(1630,17614360195764928077432756408097587204),(1631,17282053276049279438216880597648973828),(1632,1747451633954234372),(1633,9445818456959310487712),(1634,1193490186344906756),(1635,508967238012510256),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,468427693399597124),(1639,3837386685927330865168),(1640,8744747577974843482260),(1641,855771900667912334),(1642,51682885648463),(1643,69824827506767),(1644,1148550411634647206),(1645,34156176199688194714189870),(1646,8560329705974398263431),(1647,1918587497101152796676),(1648,119687567288493311217205314),(1649,13503521126143398363185),(1650,5704687645),(1651,1067476821242126496),(1652,98966181019700),(1653,9076870068535266394151),(1654,1071983720276615337),(1655,54407786769205916978675764),(1656,9076870068535266394247),(1657,604169449632427742867517317268),(1658,1013431426018943123),(1659,279808000370424893023302664236),(1660,121502813560914),(1661,14905446626656480772140),(1662,508963388580823108),(1663,32040223829836485148057621),(1664,81917643251765),(1665,51682885427219),(1666,1652879341253935148),(1667,981894132925939847),(1668,981889184855023751),(1669,9371842305837535330439),(1670,1153061708850118779),(1671,11275567165),(1672,262474118187664802384907116550),(1673,55528894382125),(1674,68010231742057156204273716),(1675,62126098341920),(1676,11073396786),(1677,83020040822866),(1678,1819512527802261548),(1679,9408924972660920434886),(1680,4161183792),(1681,1842030525804879918),(1682,572013783833829438),(1683,8707908163813708046500),(1684,32039854985043497655443502),(1685,7248502869),(1686,1035947774888738918),(1687,14497276102),(1688,126457663250599),(1689,391858251249393671),(1690,90713736257586),(1691,1085469776657326242),(1692,60480052568151),(1693,123615875171906914477318165),(1694,8523710524),(1695,572010485164728400),(1696,572019281593335895),(1697,98410451886118),(1698,126457663250575),(1699,53332622925904),(1700,981897982156111924),(1701,572024229798355023),(1702,8302025743299115614368),(1703,1002768005627685544232784904196),(1704,6107603012),(1705,6778740821),(1706,69825901322327),(1707,2150098843603384418180325745795078),(1708,277331515939669825596911108140),(1709,15033172022),(1710,8523726907),(1711,34155991687202664513658902),(1712,7248535643),(1713,123314603042287727302688800),(1714,7248240693),(1715,14647012043646870560774),(1716,73753367372096930460311721),(1717,9003096601389706879145),(1718,62126568210477),(1719,7583809581),(1720,108307734503444),(1721,2292174755704676234238832587186220),(1722,32040297616812779986280454),(1723,262474117966272348303336464390),(1724,549501284328996941),(1725,123709488275639),(1726,1819524075560099884),(1727,7600914334117495226512),(1728,34088887230481),(1729,1085493417432424617),(1730,67076048461901),(1731,9408965509455545819296),(1732,8523251546600273920150),(1733,8117540287059636330629),(1734,1576329145255452749),(1735,8449599696438547423365),(1736,972863841108107399),(1737,468425493705179204),(1738,7969880749585170858117),(1739,77380661375772338494374038),(1740,50581561843748),(1741,70126147029199707630436405),(1742,463918595878346759),(1743,88859885128367218314625047),(1744,59243416400319521383055493),(1745,1148555360443424943),(1746,38387305874368003976912949),(1747,10805313564),(1748,1499188),(1749,7248511029),(1750,11275608092),(1751,67623992074276),(1752,572024230469156911),(1753,4161232928),(1754,77075883963936236928942215),(1755,1040457421158785193),(1756,6641535016898080571444),(1757,1148555360108077281),(1758,55314776489015142755049622),(1759,69827176136751),(1760,50583374045252),(1761,4990069519723467428909853051265186),(1762,508963939276202037),(1763,59377654865940),(1764,7248191508),(1765,69826572492853),(1766,70126220681077909386616914),(1767,9150620954450769625110),(1768,9408915964910768808070),(1769,631424986976148929154229993622),(1770,9150292210922579591288),(1771,4685923402518148603957),(1772,3136216737647807332357),(1773,16617114680373791856355710668323872786),(1774,1112516666678870180),(1775,139648111247486),(1776,55531847458869),(1777,1116971880478941276),(1778,56631157776469),(1779,3837386691973973835783),(1780,4990047236500343779694526687797298),(1781,262471398990104467996261335084),(1782,1148520720055378070),(1783,74962293160180313788874872),(1784,8117553768722064375948),(1785,572019281995980887),(1786,10773348928149528936452),(1787,837766848812695697),(1788,114905944997956),(1789,1153058408905703584),(1790,116561924366471),(1791,9445746396615621009568),(1792,117661570228367),(1793,16711483446),(1794,1117024664285020265),(1795,74357498236005667501695111),(1796,8855464099249048592480),(1797,66527232188501),(1798,66527366406229),(1799,139650191917119),(1800,71635791567149200395419796),(1801,314468809833471633322033012780),(1802,4990064567963310287404147288637573),(1803,17614096554156082120646062487361650708),(1804,32989308690452),(1805,9408884439714383716527),(1806,53330340872209),(1807,436900847075975229),(1808,4990069521537040652818874308878512),(1809,1130507972356915350),(1810,9408924972111030116527),(1811,7969714098256210960517),(1812,6715425576530815139861),(1813,125355600846953),(1814,1126020867820241083),(1815,126459139006569),(1816,1035926878462746676),(1817,1035927977974374454),(1818,125355265302633),(1819,8855473082259047522356),(1820,1080963974248079414),(1821,1080962874736451636),(1822,83021651173429),(1823,8302025743848468381841),(1824,9076653868810755031091),(1825,66498779238544706290983045),(1826,932349587208978577),(1827,508963937866588197),(1828,125358352932996),(1829,8560329707623531487365),(1830,1000287592003346619396503273478),(1831,30240126902292),(1832,544997684701659216),(1833,1031444175731146949),(1834,7674732831760427630725),(1835,51683154124822),(1836,14315051718961883398148),(1837,3099179116718851145732),(1838,38217860739756093822885803305158148162),(1839,17614238568165740544017971682778382365),(1840,68010194902618800041107589),(1841,92368641335345),(1842,7674566190327542120583),(1843,9003002020299303198916),(1844,75566940623001157109457074),(1845,56631157776435),(1846,65894242622850078675615876),(1847,131956831748201),(1848,74355948493304303358869558),(1849,1153061706232479919),(1850,123314344747336098625716290),(1851,9003002017000365523125),(1852,14905478176593353826336),(1853,105009199374355),(1854,262474117966281357701614321670),(1855,97926828761958442332684358),(1856,144297005566904261862805316873531551170626),(1857,257522661221325975312876609540),(1858,1144046255204147305),(1859,1080949680596918300),(1860,1144040757646008425),(1861,8892344073304957092008),(1862,140752589652184),(1863,468430990323638319),(1864,140202431127709),(1865,144296839149656701945826493130459018575876),(1866,33249297426088228964261943),(1867,4058752127208035704887),(1868,1013430876934635553),(1869,3099179117818564100100),(1870,2150187988283678258524364139307054),(1871,36059609722020470617676920475280834696),(1872,67076719550524),(1873,1108009217821417670),(1874,98964234666091),(1875,302091525060802150676136673326),(1876,1044961020785106964),(1877,262471398731841019023376564228),(1878,609138438975003871658447847592),(1879,59380540940373),(1880,74357424381469331744735431),(1881,14362796118),(1882,1126035163149123747),(1883,486445941273698389),(1884,1108010317400170694),(1885,1035947775090065607),(1886,8302016732800855900305),(1887,77078245480478132326203582),(1888,9408970004258476425420),(1889,9408884439714182652111),(1890,314468810017979606455774847022),(1891,14905446626106859192364),(1892,4949474987839121394242693149343949),(1893,118761685827763),(1894,74356907868102526896226436),(1895,136898996650116),(1896,628948502250182907256033116336),(1897,75264635322576059558822052),(1898,4538408008819061309486),(1899,17614380564842425028692158333682303020),(1900,9187577559523090243800),(1901,8818277820499927810110),(1902,1376419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c5aecb751035 0x7442288cc707a2 0x131c4164b7583a6 0x253454d883716ea) (w 0x189406f8b9f1db6 0x17142e083a70776 0x20c40eb81d30d86 0x74c00c811e81bf)) (q (w 0x149c2b8411f83ae 0x10dc0d1816d09b2 0x2f9c635846f07da 0x245c312882d037a) (w 0x8e40eb81d3129a 0x38d20b6c01d0032 0xf8c03083a31bba 0x18940b68be71052))) (q (q (w 0x1f3c1af8347129a 0x47c35e86c51076 0x74c0e880df1056 0x20c411c823303ae) (w 0x37e00e80190026 0x7408fc5e50f4d 0x26220b6c0190026 0x13ec29384c79566)) (q (w 0x5b41d284a1149a 0xf8c009868b0d32 0xcb4010482989b2 0x15c427d85271312) (w 0x136441485c9085e 0x243c29e882d037a 0x1843de81d703a6 0x64009801d0b96)))) (q (q (q (w 0x255c35a82d69053 0xc5c193832d103e 0x4c3de81d103aa 0x27fa48bc019003a) (w 0x99c3ac8cdb070e 0x91c1de87cf05c2 0x1b5c38c833f06d2 0x1be434086d30cfa)) (q (w 0x20cc4128aed0dea 0x6400e87c10d7a 0x12d254dc8310026 0x364a5bac47909c6) (w 0x2c246b94b9f87fa 0x17942f487bb106e 0x64009801d1036 0x2c2641988250b96))) (q (q (w 0x2f9e305865b1cfd 0x1f0c635c5e90f4d 0xda4584860517ce 0x1e8c3ca8061122e) (w 0xe9c5ba8825173e 0x20c43e086bd0b92 0x642e581d303ae 0x35ce4198013003a)) (q (w 0xd043e7812b111d 0x6400981d5003a 0x15446424d9383a6 0x740d381190976) (w 0xfb441988250472 0x364c584836f0836 0x2dd45cf8d73067e 0x17241d384371536))))) (q (q (q (q (w 0x75c0e987c10d7a 0x7400c89171062 0x106c2e580610026 0x1f3c56e8d889537) (w 0x2a6c414833f068e 0x37c41881d303aa 0x20a600c8013003a 0x100458482b502e5)) (q (w 0x15041b58ad5048e 0xd1c5b486f30a86 0x1f3c36a8989129e 0x172435e86c51076) (w 0x18448b8829139e 0x20940eb81d31056 0x6400988311066 0x5ce06f85cb003a))) (q (q (w 0x130a414c4010a39 0x133c23f84ad1266 0x6400e80130f7a 0x1ebc5b2854a9537) (w 0x34741c58d530ab2 0x1bd465189ff06c6 0x20b4394850b0ca2 0x1c5434f86d3173a)) (q (w 0x1f3c1a387c10e32 0x74c0ea833f1636 0x2a6c25686c91066 0x172c0b988310d86) (w 0x7400c801301be 0x207c0a682d68a97 0x24b437a8317064e 0x754346869f0da6)))) (q (q (q (w 0x31ac39449ff83a2 0x153428589ff0e1e 0x1b0c54d87c10d92 0x6400981731062) (w 0x20ba4ffc0df003a 0x10f450e8a130b36 0x339c41b83650ae2 0x1a4449083f30e3e)) (q (w 0x134c5ce81bd0016 0x75c0e889ff105a 0x24cc3e0848d074e 0x2a5c1dd8a9b095a) (w 0x4c0b988310d86 0x15da1b2c01d0032 0x17842cd8723143a 0x27fe0eb81d10026))) (q (q (w 0x354c49ac9350a8d 0x27f467389ff0f76 0x2c348847107e6 0x20b42698b9d037a) (w 0x20cc4128019003a 0x24cc24683bb0d86 0x1e9a4ffc4ad0026 0xc9c509c81f05f6)) (q (w 0x10a44ff850b1312 0x1bec36a894d121e 0x2a5c54d86c906ca 0x37c0b988310d86) (w 0x152c00e80190026 0xd96230857082e7 0x12b400989330981 0x2c6c3e7454b89a6)))))) (q (q (q (q (q (w 0x744a6833f068e 0x74c00c801303aa 0x182c2f2882e93ff 0x114454bc65d1036) (w 0x18e42a58837105a 0x4c00e89ff0f82 0x16cc31285cb0032 0x27fe17b87a68a97)) (q (w 0x5cc00c8b8b0a95 0x2a5a2a5c83101be 0x1b5c5844a978b96 0x182c53e865f0c0a) (w 0x112c220816d0f76 0x7431c8837152e 0x18942e580190026 0xd1c73887ce82db))) (q (q (w 0x5b441d894d067e 0x152c4158061122e 0x172c0b986250b66 0x740e981d501be) (w 0x37e41880190026 0x5b625184fb0df1 0x5ce0eb81d11a4d 0x14741b481ab0535)) (q (w 0x14f437f8db30f12 0x18c459c8a710f42 0x34e42e686150c66 0x100430481730f76) (w 0x1b544c486f316ea 0x245c1d68833104a 0x642eb80610f7a 0xf420eac013003a)))) (q (q (q (w 0xa2c33a843d16ba 0x2a0a2a5c1d303a2 0xd3c57e85b385be 0x1ddc3e9878b08fa) (w 0x152c1b48d930856 0x182430586150f86 0x18448b83ad1066 0x18942be81d50f82)) (q (w 0x175c69c8a6f04e2 0x152e009801d0032 0x1e8c3b988351b3d 0x2a2425a84290f42) (w 0x1bcc1c7867f0dae 0x34e41c3854b1602 0xeb441988250afa 0x152e2eb8061122e))) (q (q (w 0x194460487cd0b59 0x19f436b8b9f16fa 0x1bcc37c83cb0c42 0x166430483830732) (w 0x152c41786b102e6 0x75c0e8822d03aa 0x1ef41d68833104a 0x642eb8061122e)) (q (w 0x32120b9c013003a 0x1e4c23e8e7f08a2 0x10a43d087790fa2 0x30242d684b504e2) (w 0x19fc36a86d7173e 0x209437986f90cfa 0x175c03083ad1066 0x1f0c2f687a683ab))))) (q (q (q (q (w 0x13641ed454b8ca6 0x12d427d854f105a 0x16a433e86830dea 0x166c1c183cb087a) (w 0x74448b81d50c12 0x1ef441786b103ae 0x7400c85d700c2 0xf2c2a583ad0026)) (q (w 0x754304859b0706 0x75c0e8882f0d62 0x1843de8917075a 0x20e406f81730bae) (w 0x75600c8013003a 0x35f426c8e991b65 0x1e8472e882d14e2 0x13ec5ba854f0c2a))) (q (q (w 0x20cc41286f50de6 0x1843de89170b3e 0x10f42be83871a72 0x7400c85d71286) (w 0x39720ebc3ad0026 0xf6e2cf86d50dae 0x2dd430a8b391cb9 0xf6c37a86f303ae)) (q (w 0x167c41988251286 0xe1c0308917075a 0x34e453782710afa 0x18143bf41d78bae) (w 0x3942c481dd0e6e 0xf2c0148e83135a 0x17c417d87d91122 0x19440eb83d1008a)))) (q (q (q (w 0x167c36485830bde 0x245c41983ad02e6 0x29bc138882500c2 0x37c2eb81d51a72) (w 0x20e400c8013003a 0x12e423d872e87b7 0xf6c6418cbf0ede 0x11417d87d91122)) (q (w 0x75c1e883cb0052 0x17c42f782710ca2 0x160c2be8d3914de 0x18448b817303aa) (w 0x20cc41283ad0bae 0x1b2400c8013003a 0x5ce41c80df0b3e 0x5b61c1858902d9))) (q (q (w 0x1e9400683b50f3d 0x209458684e5019e 0x2dc2006c57d1066 0x1b5c3ac81d596fa) (w 0x2c040068aed0dea 0x774071816d03be 0x245c1c389ad111a 0x15f42678833104a)) (q (w 0x1f3c15785cf16f2 0x4c3e287bd10e6 0x3606f801d0032 0x1f0436986bf1d69) (w 0x129427d89890dea 0x11fc48b888d01c6 0x7400987bd099e 0x6bc5fc41d78032))))))) (q (q (q (q (q (q (w 0x21cc0eb87ce876b 0x6400e80130f7a 0x1ef4006882f0d62 0x64009801d0f8a) (w 0x64009801d1426 0x640098a12801b 0x744ff41d7803a 0x100a1edc0190026)) (q (w 0x100e15780e901e2 0x2094170820113aa 0x1f3c157800d01be 0x5cc0eb83db067e) (w 0x64009801d1072 0x4c4ea87ce89cb 0xb922a5c01d0032 0x1cc40f18201160e))) (q (q (w 0x20cc412877b0ed2 0x374c1e28c628b13 0x1afc1b781a91266 0x6400e80130f8a) (w 0x269410084028b5b 0x9042c483410b9b 0x3c419389ad104a 0xabc5bc854b01d2)) (q (w 0xf6c3e7800d01be 0x4c41c817303ae 0x1f022f7c01d0032 0x167c2f78b690b5a) (w 0x1f3c272832707c6 0x37c0b981d707b6 0x64009801d1072 0x17c63c3829a8b5b)))) (q (q (q (w 0x17b415480750449 0x344c0d3882f0152 0xda41a085891266 0xc9c4d685ad0bde) (w 0x2de42a580e901e2 0xf8c1f38edd09ca 0x8e411981d303a2 0x1f3c157800d01be)) (q (w 0x4c41c817307b6 0x7460eb801d0032 0x1afc21b843918c9 0xfcc1e28c8883a7) (w 0x74c0d342338032 0xd1c3e0823307da 0x64009801d067e 0x74c0d242338472))) (q (q (w 0x20942e6888c83a7 0x7444998233001a 0x1f140eb83db0f9e 0x20e406f859f02e6) (w 0x3600c8013003a 0x32009c0e903c9 0x125a006c1d7064e 0x67a00ec0e908ee)) (q (w 0x37e2608b8f086e 0xf120b9c3310041 0x283c24b41d1885e 0xe14307891483af) (w 0x8ce29384a283cb 0x31211cc4070ae5 0xf6e1d18411080a 0x2e521f9c51f0ae5))))) (q (q (q (q (w 0x4fc44744e58706 0x162624986f88a97 0x1b541a389e516d1 0x17366ff89ce8b5b) (w 0xd422f7c47f1739 0x134425f4789827e 0x134c697478b8d76 0x13223e6c37d0f4b)) (q (w 0x2096006837f06fa 0x1afc3ea8b590f81 0x12b449988250d86 0x1f3c1a387c0904b) (w 0x1322415c6c70d7e 0x20ac256882f9266 0x341bf837d104a 0xdfc1be882e904b))) (q (q (w 0x14540f2482b895a 0x112c220893483cb 0x20c626584a0905f 0x622419c6b50941) (w 0x14ec3ac4837810e 0x9ac41cc50f09fe 0x1974331855d0ab6 0xcbc0ee8dae9077)) (q (w 0x40425449158286 0x40635a84fb0a26 0x2f1c2c882cd161d 0x8242fa45918716) (w 0x128a48bc5c90b7e 0x33243df84d916d6 0x279627d84ff0a0e 0x293429381730fb1)))) (q (q (q (w 0x155a4ffc4d90942 0x27fc66484510a6e 0x27c437a8b150d62 0xdfc1bd86d713ca) (w 0x2ccc2ef80610f7a 0xfc41f283eb104a 0x279676788ad001a 0x39fc1d6811f0fa9)) (q (w 0x3384358825b0f2a 0x1bc42ab8b150c1e 0x1ec41c0865113e2 0x1843de837b06e2) (w 0xfac4128b330bbe 0x22b400683f107ca 0x1f3a08fc4511d9e 0x245c25d838f106a))) (q (q (w 0x1f542a883a9199a 0x33dc41d877b0eb2 0x198c6b2862504d6 0x1ac43dd860b0cba) (w 0x50c5b584a90d16 0x40428987d90f7e 0x114408f84fb0a1e 0xdc43d883810ca2)) (q (w 0x1ef41bf837d06f6 0x209459985df00c2 0x341f883e507d6 0x47e4f28ecf115a) (w 0x1eec010833114f9 0x128425186b1020e 0x332426c8a4d0fb2 0x1843de837f023e)))))) (q (q (q (q (q (w 0x2ccc76788ad0bbe 0xfc41f283eb104a 0x1bd23dfc00d06f6 0x1efc27d852702e6) (w 0x332426c8a4d0fb2 0x1ef41bf837b023e 0x209459985df00c2 0x341f883e507d6)) (q (w 0x166a08fcecf115a 0x182c58a86b11a6a 0xdec1c086f90c12 0x1a042ef80610f7a) (w 0x2ccc76788ad023e 0xfc41f283eb104a 0x8ca0b9c327001a 0xd9c331423389b2))) (q (q (w 0x7c447346eb8dd6 0x3b5458a82650b36 0x1bac37c86090c16 0x11442ae85570a76) (w 0x12a426c8cc90a62 0x1f6435a8a4d021a 0xdec1b8838102e6 0x177c03087bd06fe)) (q (w 0x22b408f86d50f82 0xfac4128b331d9e 0x5ce00683f107ca 0x3352375c6b51ced) (w 0x9ac41d87590aa2 0x163432e866303ba 0x33243dd84510a1e 0x128c25484d90d62)))) (q (q (q (w 0x19f44f283710f62 0x47c37486d90cfe 0x5cc27d86eb0fb2 0x22b42ef80610f7a) (w 0xfac4128b331d9e 0xdec1bf83f107ca 0x1bac3ec8c29001a 0x1a040b984fb0dda)) (q (w 0x177c03087bd023e 0x20945998ecf115a 0xdec1f583e506fe 0xc4208fc00d07e2) (w 0x18745ee4173837a 0x17a434e86e10dc6 0xc4638f8b190c72 0x39a230ec67f0971))) (q (q (w 0x37742e246e98dc2 0x26ca376c5e10b02 0x78a3dfc6f10cfe 0xac416782d101e2) (w 0x32417148258632 0x13642938c209077 0x1c7461049178e3e 0x9a41a0883893cb)) (q (w 0xdbc1b5855d0ab6 0x8c43b88d029073 0x17de2fb84948ee3 0x15724ffc6d3168d) (w 0x29362248a138a1e 0x2ea31dc3bb0c75 0x347254bc0c50866 0xc9c4d64a9b8526))))) (q (q (q (q (w 0x2c263408a7c960f 0x4525aec6a101c1 0x148c00a41159c0e 0xeec25f4b718a56) (w 0x149463a4b7d8d86 0x934123836e9717 0x21762c0885c971f 0xcce19986110df1)) (q (w 0x22ba2a4cb070a91 0x152444448af836a 0x152642b81d905ee 0x293e0c58a4f0321) (w 0x208a1fbc3f7072d 0x210c0a84c63865a 0x3b4a421c0690602 0x1292632c6ab0b02))) (q (q (w 0xe7c6d04c6b8a46 0x8ce083823298eb 0x7da65fc32d17f1 0x1c7c57f4cd59226) (w 0x142c2e1855c95ff 0xf8c1f6853099cf 0x34d629e85589a4f 0x13ec28989570949)) (q (w 0xe646094d53891a 0x35ce28f8d489827 0x3626230845b1a91 0x5426c9c6a71739) (w 0x1ab47334d9f8206 0x4c409387d89b67 0x381e22e8d489bff 0x2d7e044846316bd)))) (q (q (q (w 0x2d6c09e81371d99 0x116422f8d48827b 0x327c68a85729c6b 0x1a3c43a4d1594f2) (w 0x2e2c6b94875981a 0x3036265857314f2 0x5026b9c12d0991 0x68a0a0c6b71522)) (q (w 0x118c6a44a9182c2 0x39a64f888649ccf 0x208e3fe8ab31045 0x3522738c2c301c1) (w 0x129273bc6b11d92 0x39dc28f800b01aa 0x20f466e8e4b0fb2 0x1b0c2c08b7d0d62))) (q (q (w 0x11fc2658e311572 0x3542614e778b96 0x2d6c06d86a881ab 0x11fc06a84a509e2) (w 0x3562c086c30d62 0x1d5a06dc6c30c75 0x3a0e729863b8c32 0x1f6406a80db1a92)) (q (w 0x20f44368cdd1c96 0x207c71885df0b02 0x3a6655c86b10b96 0x394c0b48b5d09f1) (w 0x127e23f849f093a 0x144c25480ff0ff9 0x182436a86f109f6 0x11fc24f86b10b26)))))))) (q (q (q (q (q (q (q (w 0x392c3ec813701b6 0x21b441e85cb19ba 0x2ae471885810bbe 0x281c03d449f9d32) (w 0x281c24f8870940f 0x337472587d91ad2 0x1604358883d10da 0x38c455c85df0d86)) (q (w 0x127e2e5847f103e 0x127e24f8e7710c5 0x305206ac01101a9 0x20f2503c6c308fe) (w 0xe7c253803917b6 0x207c06a8a070fb2 0x20f201cc6b108fe 0x128420985930bca))) (q (q (w 0x11fc01c8d491ca6 0x11fc5be85810d62 0x2ff41e24039899e 0x1322503cc4b01ab) (w 0x217a5aec13f0d8e 0x134c26c886100c2 0x101435883a496fb 0x228a1d2c4a3094a)) (q (w 0x88c10e83d108de 0x3524218842f00ee 0x5c008843d1b12 0xe94203851f00c6) (w 0x440de8ce902a2 0x18442f80fb0906 0x20f2008ca4910de 0x6c43f0407780ea)))) (q (q (q (w 0x133c25f421d88ba 0x1b1c5d2422388fe 0xb40258cde974b 0x8f2025c4b51222) (w 0x360c07b80e10586 0x244640f83a30fb2 0x244408189f51d3d 0x264361883d0016)) (q (w 0x2ae403b80b50172 0x1b5423484671c62 0x13cc0d0819f0506 0x6d469f8861025a) (w 0x13bc43184fb087a 0x14bc203852d07da 0x20418b8e9e8173 0x24b448886f50206))) (q (q (w 0xb9c17081190d02 0x20f433781fb040e 0x2c6466c805f067e 0x2ae403b8ebf0382) (w 0x1afc23484671c62 0x36a442c84f309f6 0x14b41f684f109de 0x2e4438852f080e)) (q (w 0x243402f89ce8cdf 0x119c7188ab91223 0x2f6e0d8855c93eb 0x2e4438866f13e9) (w 0x2e6203852d07da 0x1484337c4c710e1 0x20f44368e350622 0x38c427d881f0bbe))))) (q (q (q (q (w 0x1f8205cc0b919bb 0x10f46a4845d17b6 0x3374431840709f6 0x21c26b4c5df10da) (w 0x35a41f689f51a7e 0x218c20384fb087a 0x2e424f886119ba 0x27d63618b9c8173)) (q (w 0x13bc42f806110c2 0x2e42038d490a3e 0xa4414b8ed699bb 0x198c33e86d70db2) (w 0xfaa14bc60b13e2 0x18442f80111c96 0x16fc10586c310c2 0x21942c085e508de))) (q (q (w 0x207c434885b052e 0x10bc218841b087a 0x337441e845b0fc2 0x21b405c84fb0abe) (w 0x37dc56d83c6852f 0x614674819e878f 0x2eea56dc1c10102 0x172463a849d1086)) (q (w 0x1a741ad89690b36 0x1c3c61788650d1a 0x198c39486090c16 0xf1c56d80bb0516) (w 0x350443886bd131e 0x1b2427d843d103e 0x1dc219843110c6 0x349c083846d0382)))) (q (q (q (w 0x2d3423383ed0a5a 0x21b405c8407052e 0x21843618222878f 0x2d341f6852d078e) (w 0xa5e203829708ce 0x13c42908b190cdd 0xa5c27d85651c6a 0x11b6096800a878f)) (q (w 0x62407b810307e1 0x13240cf83c1016a 0x207c4c48317025a 0x13bc0e084f30d86) (w 0x14b41f6846909f6 0x3de1e3852f080e 0x27dc6778d831775 0x2d41e583830716))) (q (q (w 0x67c11e83a70782 0x263c1de8c931912 0x19442cf881f025a 0x70403b84f30d86) (w 0x11a421e80b910be 0x21c431c852f07da 0xf1c29684f101ee 0x11b203bc297080e)) (q (w 0x88a07bc6c3099e 0x88e03b86c3085e 0x1dc11180f71a91 0x6bc3fe4077880e) (w 0x8746a440f78a46 0x18442f855d01ee 0x13ec21e807710c2 0x218c14b80b9080e)))))) (q (q (q (q (q (w 0x126438c4077878e 0x17404c819e81ef 0xe1424d421d83a2 0x874260422381c6) (w 0x1dc29784cf025a 0x1d6214bc1a90a9a 0x18cc65181890446 0x253436a853f061a)) (q (w 0x2d419f887106be 0x6845ae8c890506 0x2bb4096821d04e6 0x13bc14b852310be) (w 0x11746a484e109e6 0x155c203886910b6 0x1dc433855d0352 0x130205ac4fb087a))) (q (q (w 0x10bc296812d099e 0x153405a846907da 0x45c02740b5880e 0x13e3d2812d03a2) (w 0x13a08bc11709e9 0x34546068e3509e6 0x218c2b285670abe 0x742027c077016a)) (q (w 0x312c33740b5822e 0x13ec28f8521016a 0x246205ac56700ee 0x22945eb41179242) (w 0x10c43f0811710e2 0x2d46a48d891d76 0x21b405c84070aca 0x216205ac077009e)))) (q (q (q (w 0x1b1c5ac821d868e 0x11fc48c84bf10e2 0x119c5a683ed0a5a 0x13c4368407016a) (w 0x14b205ac07710ce 0x157c23383ed099e 0x13e203804f016a 0x14c40d484f11b0d)) (q (w 0x194427d854d0aba 0x88e6178d48816b 0x218421e8bdb199d 0x1dc43380b9009e) (w 0x208a141c85909f6 0x36243f082978532 0xa0c43185270a3e 0x13c430806110be))) (q (q (w 0x10c468642838172 0x147c5598d490dea 0x101c27d85650a4e 0x13c430806110be) (w 0xd7e14186c10172 0x2d4291835b0445 0xa0c1af88630e52 0x1b24203843d0ca2)) (q (w 0x2184030885f00ee 0x381a05ac0b9009e 0x6bc3f087fd1d22 0x13ec21e855d0362) (w 0x2184030885f080e 0x2d443680b9009e 0xa0e28f8e348447 0x21b4141822310c5))))) (q (q (q (q (w 0x2184030885f016a 0x32ba05ac0b9009e 0x298430786610522 0x21b445283210fc2) (w 0x147c14187fd1b12 0x93469f88630a4e 0x21c436a89891392 0x2184030885f016a)) (q (w 0x2e403b8867009e 0x13ec21e886910b6 0x10bc08b404f927a 0x135423640778862) (w 0x1e5473f40b58d76 0x45e1f68c8c8173 0xe9c4518c4b10c1 0x218445183ca8447))) (q (q (w 0xe0c2cf843d022e 0x175402784d71b66 0xf9c1f68466822f 0x2d9a08bc1170ca2) (w 0x198c01783e1052a 0x2f2c5808387175a 0x216c432857d0c16 0x174c270843d10d2)) (q (w 0x21c411183ca8507 0xcb46d488590b5a 0x10f426c84a512ae 0xe0c3588481009e) (w 0x21bc2e9828310be 0x88e42f859f022e 0x1ac41118b7d0941 0x174c240804f0506)))) (q (q (q (w 0x119c42f811710de 0x45e32883e707da 0x2aca111c62714ed 0x2acc0e283171c86) (w 0x42c2518383161e 0x2a1460a80d907e2 0x182c233846b0996 0x127c01c886509f2)) (q (w 0xf9c1f6804f103e 0x1b8435e86510902 0x366748885e8073 0xf440148cc500cd) (w 0xca41d382838796 0x21641808c490416 0x6940a8835b01c6 0x71c03481290132))) (q (q (w 0x54c364885b09b2 0x13e421e80410156 0x119c02786e10902 0xf9c32883ed08d6) (w 0x2192148c03910c2 0x42c35884a309ca 0x136400883f117b2 0x119c06c8ab30522)) (q (w 0x21841f383ed103e 0x45c43386510072 0x46027885f0902 0xe603087a510c1) (w 0x4f40a880730601 0x207c6d481bd025a 0x283c53180e30d92 0x26244388b7d0d7e))))))) (q (q (q (q (q (q (w 0x184430832d0a32 0x1b5c67b85a881b3 0xccc57686f50cfa 0xe41d380d910ce) (w 0x283c24a838510b6 0x218a01cc519065a 0xe628c803917c6 0x1be42ae865b06dd)) (q (w 0x3660d78513065a 0x80a148cafb16f5 0x27c6a44329809a 0x23e047841886bf) (w 0x36a1e3c385143d 0x18d438240db8bc2 0x12660348e6488db 0xf2c1e980470771))) (q (q (w 0x13960db8788893b 0x14fc278c43f0aad 0x18d60388ad28acf 0x196e2bb804f0ae5) (w 0x2aa206bc3c101ad 0x42c6c5466f8216 0x37fc039883c8f13 0xe0c62787d88f2b)) (q (w 0xe9c34583cf0cde 0x11fc69780550986 0x1e5424f8063099e 0x154564886e80ab) (w 0x1bec4a040558f2a 0x4b4267848d095a 0x6ac1458a2c893f 0xcb4431836b06d2)))) (q (q (q (w 0x255c626466f968e 0x19be02c866f0ffa 0x2fbc0ae81bd0a61 0x3840a88bfb094a) (w 0x1e5634d868b01f6 0x54427d81b5098d 0x1e543ec810b17b2 0x1a2c24686d50cde)) (q (w 0x21c442c8055068e 0x11fc26184c1093e 0x25ca263c12d099e 0x255c4af466f820e) (w 0x21cc26347958ffa 0x208e0de865a898f 0x1c8c3ca80d910c6 0x4b402a84cf091a))) (q (q (w 0x131c436849f0d92 0x14946a44055927a 0x8ee11d8702893f 0x37c2263c1e7007d) (w 0x2bcc1b647958a46 0x131c11e48439afa 0x101404c809d0fb2 0x57c6fb80c50176)) (q (w 0x22440f81b70316 0x228e04c80c0898f 0x15c24a0c6e10509 0x147c24f495f838a) (w 0x102c20a8570893f 0x182c2ed865c882b 0xdc20883a292d3 0xe2c30589be8823))))) (q (q (q (q (w 0x250e20e894292e7 0x9ee186825104f5 0x2c6a4dfc59f1cb9 0x130435383a70f22) (w 0x10623c8c13f0986 0x264a4fbc39b010a 0xcb440244898912 0x47e08f87c29327)) (q (w 0x1f0e36283c11199 0x1acc0fa839d0b35 0xbbe36282ee919b 0x287e35981f118ad) (w 0x1ba632186e90035 0x47a0ebc32d03ad 0x23fa516c0fd021e 0x394c2c94a6380d2))) (q (q (w 0xafe15f823c94ef 0x22cc4308a57100d 0x204c52888ce9553 0x2ecc42a4ad3917e) (w 0x211c030884495b7 0x2d1e5be886e95e7 0x2d3656d8af310a9 0x217c437806110c1)) (q (w 0x69e1ad81a696bb 0x2d3253bc6b114ed 0x29dc17b83c105f2 0x47c00d861f0b02) (w 0x343628e1b057e 0xafe08f805d0422 0x1b141ac8e230e31 0x47c108805d001a)))) (q (q (q (w 0x69a108c2bf0b6a 0x844117805d00b2 0xe2c4e041a7823e 0x10a427189a08423) (w 0x1c14381826b0caa 0xf0c2008ae306d2 0xafe19389890daa 0x270607d810b07d5)) (q (w 0x2d3628f85251179 0x1be413483fb0eb1 0x2f3c576836f06d6 0xb9c6bb82e296cf) (w 0xf4c5cf84b3008e 0x267a1fcc3f907fa 0x262437989630802 0x1b5437a84e30daa))) (q (q (w 0x258e4a6890f0852 0x2f424cfc1c517e1 0x1afc5424b7b8d62 0x156c27f84c4950b) (w 0xb92262ccb50ab2 0x1f620c0c2e30302 0x2c6594b7d890e 0x336c1fc89c8975b)) (q (w 0x20042d6831d1d8a 0x10a42a083470c5e 0x34121fcc6d5129e 0x26025ddcce315aa) (w 0x41c32d857100c6 0xb9c08c8b470cde 0x149c0dc8b2d04e2 0x258c18e832b1566)))))) (q (q (q (q (q (w 0x2d7442d886907f2 0x253c21483470d92 0x216461288630daa 0xe2449543f990c2) (w 0x1dfc5cf87371392 0x1bca1c4c63314e2 0x24ae1958369048e 0xad457585a305c1)) (q (w 0x2b442a083890962 0x142fd890f158e 0x12c636f83ad05b2 0x340c48584790711) (w 0x1b7c258834b0dfe 0xb6400285fb075a 0x185c1c783ca8713 0x17ec3d0842d0842))) (q (q (w 0x27241fd8c5e885b 0x2be439844b1973e 0x11ec3ac842d0842 0x251c25d84b508f2) (w 0x10ac3bd8caf0f96 0x9d44a3442d8efe 0x209a2d1c90f08f3 0x68a4c0c51f0a4a)) (q (w 0x1c6c43a4af982be 0x28660e08a1890eb 0x2c6a5a3c1bf1c89 0x13643374b1b8d8e) (w 0x2e662ee8b988cdf 0x4f25e5c11118e9 0x17ec596413d8d86 0x2f460068d96965b)))) (q (q (q (w 0x17da1a8c1b706a1 0xd1457a45f78716 0xee01d8d9495eb 0x100a5ecc65917cd) (w 0x2ba45b34403816e 0x17f45f2888095d3 0x35c475445fd8bfe 0x36aa5b3c0610b96)) (q (w 0xc9c1c184931b36 0x293c12b819097b7 0x3344527425984b2 0x24c5274be38f52) (w 0x46472086888127 0x1b544a68bd5067e 0x17e47524be588e6 0x541be890c97cf))) (q (q (w 0x2fbe56b801f0036 0x19d42e082791d59 0x1c7c3708b1897e3 0x1b041ac8aaa981b) (w 0x277413c85c086b3 0x2c52624c6bd0d3a 0x116422f8bef0bba 0x172c31c8c0d04aa)) (q (w 0x8b6116871f0df6 0x85c17482eb0e25 0x5401986e1044a 0x116422f83a3001e) (w 0x186c6c181e90cf6 0x8b45d78e2f054a 0x8b638f85cb0456 0x8b438f800d06b1))))) (q (q (q (q (w 0x2772174c48d00c2 0x2c6438a8e2b1c4a 0x1c7c00686390622 0xd662eb8d2c85d7) (w 0x1c7c00683550e29 0x2c56030848d045a 0xd525f7c5d71019 0x12341168c4b801a)) (q (w 0x3bc5f74c4f80c2 0x5ac601852112b2 0x2ebc0ec81eb1c62 0x8f41748e331c5e) (w 0x2c5431f83590c82 0x313c555869905d6 0x184006848d045a 0x3c5bb43598e3e))) (q (q (w 0x16541d180330cce 0x1a2c34b83591bba 0x342e58c4f1556 0x38bc5d782e90e3e) (w 0x184246822d05d6 0x15d2019cb150c82 0x1c7c22f8359837a 0x3bc4ac46678066)) (q (w 0x165c0ec81eb1c62 0x199c294840d17de 0x38bc71980330c32 0x8b417482eb175e) (w 0xce03085cb091a 0x165c07781d913dd 0x13ec29484131d0e 0x31146db8e3b0b96)))) (q (q (q (w 0x8b63648adb1922 0x206400b800f034d 0xf9c1f18581187e 0x12342ef8ad2834f) (w 0xbae68c859685d3 0x2d9c07181c317c5 0xabc174822d05d6 0x38ec2e581a71c72)) (q (w 0x2b6c6488c451b6e 0x12b403080330d92 0xabc6998b8c845b 0x1ec11f83371c76) (w 0x62c0c88317061e 0x125428c8e870372 0x172c239894b01c6 0x160c3648adb001a))) (q (q (w 0x146228c910b02 0x103403080331c72 0x123411683830822 0x2b6c6488c45034e) (w 0x1842e580330d92 0x26dc6db41a7895a 0x1b2456d8ce51c76 0x8b628c8c451922)) (q (w 0x273c00d805912fd 0x43c3598cf280b3 0xb8408f8e3b055a 0x67c0fd815d134a) (w 0x190c21b83bf0b82 0xd541ae81e900b2 0x4640dc86cf067e 0x1af42c083a717aa))))))))) (q (q (q (q (q (q (q (q (w 0x8b474382f71c72 0x324462281a708e6 0x12b42e5800d15b6 0x43e03080330d92) (w 0x574174c015023d 0x28b467942eb82c2 0x38ec15686b3061f 0x68419f89a505c2)) (q (w 0x37b403d81e905d6 0x1b2456d800d0b96 0x1ee6228c910b02 0x38ec35981eb061d) (w 0x1b2456d82ad055e 0x46403d430f9922 0x190c18782e50372 0x2f740fd820b040e))) (q (q (w 0xbdc71c810f0b8a 0x1af40d3822d1d0e 0x2b6c6488c450b02 0x11cc364800d0066) (w 0x13b2019c0610b96 0x1d7c3d089bd02aa 0x1a241a5857f039e 0x322c187851705c2)) (q (w 0x3423981fb040e 0x3a1c36a859f0b06 0x12b440c8e39000a 0x16042e586c915b6) (w 0x1ee0308c451922 0x43e28b89450d11 0x1acc6db81eb081d 0xabc1878e3b0456)))) (q (q (q (w 0x1ec6e68541021e 0x12b440c80051c72 0x160c56d800d0b96 0x31142cf8c910b02) (w 0x3614364822d1d0e 0x11cc0308cd70daa 0x36dc0f58c6080f7 0xd5a0aac5810d66)) (q (w 0xab41578e390276 0x55471d80b7021e 0x3c1058dcd0a82 0x1b546c28cd700f6) (w 0x311474285830b3e 0x1b242468adb1922 0x1ee03085cb08e6 0x1b141d3862517c9))) (q (q (w 0x252a09dcc3f19da 0x17f41f08bc11882 0x361466b85410276 0x1842e584731b9a) (w 0x2dc15986850d02 0x3c0aa820b0082 0x69e24680610b96 0x335c6e685410f41)) (q (w 0x36140e7c6890afe 0xbdc00288810daa 0x172c23983d5034e 0x82c2c1859f00c2) (w 0x36142fe81ce834f 0x1842e584730daa 0x252a0e7c0050b3e 0x1dd469d82310b0a))))) (q (q (q (q (w 0x335c16c8005055e 0x160c0e7422d88e6 0x172c00781550416 0xb64157848d00c2) (w 0x34da0e7c033034e 0x76419f822513e6 0x4641938b070e7e 0x1cbc036876f0302)) (q (w 0x2d9c07880e90372 0x140e78a51102e 0x172c0d382d9055e 0x167c019807b00c2) (w 0x82c2c180410032 0x18641df8058834f 0x38d469b867508de 0x21440b0815f0c4a))) (q (q (w 0x1ff40dc8129188e 0x125407180ed09f6 0xadc39d8bc11296 0xf842bf813b10b2) (w 0x335c2a087a1021e 0x216c36a8d851b9a 0x5540d3886910e2 0x11cc24684ad0416)) (q (w 0xcc03d80610b96 0x10400780190b3e 0x6a468540198b06 0x2eec237826506da) (w 0x24ac31285fb165a 0xb642cf834710a2 0x150408782b50daa 0x1b546e68cd71b0a)))) (q (q (q (w 0x167c03085cb08e6 0x1ec32882d9000a 0x26ea02cc5830066 0xad45dd836d0352) (w 0x2144495898d0bf6 0x16c02b820f068e 0x1ec328805903f6 0x335c36a859f0066)) (q (w 0x2f0202cc2d908e6 0x43c159813b909e 0x252c24b83730a06 0x36142c180410b3e) (w 0xbcc2398cd70daa 0xb2457183e082ab 0xde423686890a82 0x55405b8c410fa6))) (q (q (w 0x361466b805905e6 0x1ec32884730daa 0x160c020859f0066 0xcc00c88570032) (w 0xcfc15f8ab88033 0x38ac2cf82ef05e2 0xbec55c4059912e 0x164551822d02ab)) (q (w 0x225c1f0810f055a 0x1042cf85dd11ca 0x150466b86d51b0a 0x82c2e584731b9a) (w 0x1840198a991c56 0x13ec45740198032 0x38aa0d3c49500b3 0x185a0aac06102aa)))))) (q (q (q (q (q (w 0x3aac3e589c918a6 0x1b5407880e91882 0x1cac1268534839f 0x3b407389c90dea) (w 0x552073c6d50a32 0x361403d8651039e 0xcc54c8cd70daa 0x177444b88e508e6)) (q (w 0x3445e040ed80c2 0xf242818bd5021e 0x3614239894b092e 0x11b2068c0610bba) (w 0x5563e983e10a82 0x239444b80ed01a1 0x1b542398cd70bba 0xcc2cf80611532))) (q (q (w 0x248c17b8aa281db 0x11cc0308e2b01da 0x57c69b867481db 0x68421e80ab0e2e) (w 0xcfc1e681b3034a 0x38a43048617171e 0xafc5138b6717b6 0x172c4b282fb0786)) (q (w 0x2f5408c80610b06 0x1f1c32881550eca 0x1b546c288810ef2 0x11cc66b84b50a82) (w 0x153440c8821037a 0x1ec03085cb095a 0x167c2c080190066 0x185c1e1420f81da)))) (q (q (q (w 0x1f1c3fd8dbd047e 0x6f43bc8a271662 0x206c42782f3107e 0x335c2a08d85041e) (w 0x1ec32885cb0daa 0x3b42c085830066 0x12d45ea811900c2 0x2064444420f88e6)) (q (w 0x2f54021820f10ae 0x11cc25683af1246 0x6401980610b96 0x2600480ed0b02) (w 0x83e42788191101 0x1b544a5837301a1 0x1cfa068c47319ae 0x1bb2156c2af064e))) (q (q (w 0x293c20881a51236 0x46405589cf1b4e 0xdbc20d81810366 0x1d8c4de876f067e) (w 0xab411f824109f6 0x167424a87310e5e 0x38c07880e903b2 0x2c1c1938bdb102e)) (q (w 0x21c467282af16ce 0x215c40c888905f6 0x172c239854d1202 0x16042c180190b3e) (w 0x1ec07680b70012 0x184256848d0066 0xb40d387d8855b 0x1ff411880f30046))))) (q (q (q (q (w 0x39c0e787750ea2 0xbec2fe80d102aa 0x36142398cd7016e 0x167c32882d90daa) (w 0x1643d341a78b06 0x3cc09d8023092a 0x1d4456385410ff6 0xd1c4a880e7039e)) (q (w 0x69c42780d102aa 0x2dc2c1859f0ca2 0x1b546c2847319ae 0x3440e7896480b3) (w 0x172c2568059041e 0x16042c1859f0ca2 0x11cc66b8061016e 0x6415686d51b0a))) (q (q (w 0xcc03d80ed0012 0x6647881548013 0x248c11682fb1c61 0x361444d8019175e) (w 0x11cc66b88ef0daa 0x1842eb80091d12 0x66019807b0ca2 0x2ebc00c82f71c65)) (q (w 0x1bd2004c00900c2 0xfa00cc6d709c6 0x1014527819104ae 0x135c4f24033880e) (w 0x148461040598a4e 0x3461d387a480f7 0x1c8a073c6bf1829 0x3b62b9857108b2)))) (q (q (q (w 0x2fc209dc0ff07bd 0x1b0c0fa81eb143a 0x17843ab8bb70b02 0x17ac60f41558d66) (w 0x73e11c8576834f 0x83e49f83c50f15 0x1a541f1893f1875 0x108c1f4422d8d3e)) (q (w 0x5d40bb89888463 0x108420f8946855b 0x9b413a85ae856f 0xf441fb83ce8593) (w 0xbc60da8a9e85df 0x83a179c0770aed 0x3ac4553420f8d3e 0x58429084f8861f))) (q (q (w 0xdce5bc8e9286af 0x3de370816101ed 0x5021bcc0870479 0x1c4a0a0c71b0c72) (w 0x10c51243bf8dc2 0x120428f8bf28793 0x11d423b8bc087ab 0x24b21efc49b092e)) (q (w 0x49e2698127090e 0xdda1f4c5cf1601 0xe2c24d8bc70802 0x140c28a87aa86ef) (w 0xf845608a12881f 0x10866b1853b0a6e 0x98613084170c45 0x255a20bc53d0b45))))))) (q (q (q (q (q (q (w 0x125e2ab8abb0a26 0x13b62cf8e311279 0x352228bc71f0cb5 0x29aa28fcbfd1832) (w 0x302229acd49078a 0x19f436b860f19ee 0x1c622bfc6f50df2 0xa3c35e864306ea)) (q (w 0x15fc3698ed510ce 0xccc19086f50df2 0x13ec24f841b10b6 0xdd614c8c628667) (w 0xb8a210c42b0841 0xe6c251457f9456 0xa8615382a08b0b 0x69a153c66b0add))) (q (q (w 0x1a4418741a78d56 0x116c5fe8534861f 0x2e5a29acd8908c2 0x290c52345a38d9a) (w 0xf8c1f6852c8c47 0x14ec21f855a8ccf 0x19d65c78d3c8cd7 0x315234ac6b1176d)) (q (w 0x40c71346998776 0x1bb6574855c8d9f 0x16ba3afc513065a 0xb241b6826704d6) (w 0x155c1fd86f08ec7 0x7b42f943fb8a1e 0x1cd23b2c5930b36 0x1a4c4b7478b868a)))) (q (q (q (w 0x21945b98a708fa7 0x19cc2f485ed10ce 0x23ec39287e10552 0x1bec41e885b15da) (w 0x2724304885f10c6 0x272412686251492 0x19ce02a86d50dea 0x16042f28ceb060d)) (q (w 0x39a43178cdb0d86 0x1894339886d114a 0x1b5437a89c9129a 0x25dc2b3883d10b6) (w 0xc1e655885910c6 0x8761838cab0439 0x872183c45d1ccd 0x218c02a885f0a16))) (q (q (w 0x16ce2d98a72843b 0x21846558c2510b1 0x155a10ec863043a 0x218c43684450a76) (w 0x131c0ae818a8ce7 0x1f846a480750112 0x217c4ab81b11d22 0x111427d850b0ab6)) (q (w 0x21c441e886d0ce6 0x1ff40da841b043a 0x1116431853b16a2 0xaa403a83071861) (w 0x35242ad81b10fc2 0x218c42f8e91087e 0x106c10e8871107a 0x10742ab44c7836a))))) (q (q (q (q (w 0x111426389390a16 0x218c29d8b510ffa 0x11ec5448770888b 0x2b42263c8350e76) (w 0x21641d684ed1d2a 0x180c68e44ed9956 0x17c173868110ca 0x13b443381cb0302)) (q (w 0x21c44348af508fa 0x1f443b98445043a 0xb9e65588590ca2 0x38c21c7c38f1961) (w 0xe3c4328e7f00be 0x8c3ec82e70966 0x1e8c1f087a1098e 0x216c28787790f26))) (q (q (w 0x153c22284ff10d2 0x21bc285821d10e2 0x218c65588591492 0xf442ee839685cf) (w 0x41d783c9079a 0x21642a788af05ce 0x1ff428584fb1956 0x143c3bc87930a26)) (q (w 0x218c27f886910b6 0xb9e2228a4910de 0x314061808906bd 0xd7e0da82a900ea) (w 0x218c21e84530fc2 0x3a44173855b107a 0x142c42f821d10e2 0xb9e43185130ffa)))) (q (q (q (w 0x1e8468b8d291cf1 0xb9c43684ff0a1e 0x21a442d8cab10b2 0x602173c44510c6) (w 0x21643d08773124a 0x143c17385511956 0x1114434886309fe 0x36e40c5418190b6)) (q (w 0x1f845e880871402 0x20f408c81b10e52 0x1ff427d821d10e2 0x218c285851312ae) (w 0x60417381a91492 0xebc1d6873b0046 0x216c27f850f07c2 0x21646818869088a))) (q (q (w 0x218c17385511956 0xf4401482368303 0x177c0c084bb0796 0x143c1f08cab10b2) (w 0x21a4524886f09fe 0x15542a8844510b6 0x606436886305ce 0x3a4411bc30706bd)) (q (w 0x6040d887e1060f 0x144c42f87fd05ce 0x21c441e88630a16 0xc1c41e4181843a) (w 0x1d7a173c21d10e2 0x1ff40d78b510a6e 0x216c47d87e105ce 0xb9e0c0844510c6)))))) (q (q (q (q (q (w 0x1af46c1898f1b85 0x38c41c185810c72 0x11cc24a85cb1572 0x207c173885f16ba) (w 0x12b410e8871107a 0xb9e0c08a4910de 0x336a183c1af0ebd 0x1bd437883631abe)) (q (w 0xa0a1afcaed155a 0xd7c08e811b0966 0x157443385370d7a 0x114447d8ccf0aae) (w 0x216442d87291c76 0x21bc10e88711956 0x60422288631492 0xde20c0c2e710da))) (q (q (w 0x155c21e80c518e6 0x4b46f68df70a16 0x1d410e8871103e 0x2d4c3f081c1107a) (w 0x15442f872d0ffa 0xa0e431818110c2 0x217a173c50b0ab9 0x60443080551416)) (q (w 0x13221afc86d10c6 0x1afc21b809b16fa 0x21846ff821d10e2 0x13844e343798302) (w 0x31404483791a92 0x70415481490c6a 0x107c22987e100ea 0x142c673855d087a)))) (q (q (q (w 0x216c43487fd06be 0xa0c10e883d10c6 0x604430805510be 0x157420f875e86bf) (w 0xa0c42d832d0032 0x15442f835f0a1a 0xa0e431818110c2 0x119c3ec81030065)) (q (w 0x2ec0278433115e 0x2f440438a01018a 0x37dc03a8a490e52 0x604430812d1bda) (w 0x21c40d481af0ffa 0x218c0d887e1043a 0xd7e41e881f0506 0x28541aa804f1761))) (q (q (w 0x8dc096848505e2 0x1f843fe80750552 0x6a41af81b1035e 0x21c40c088610506) (w 0x207c431883d043a 0x60426c85168303 0x2184269865a843b 0x21bc10e885f0012)) (q (w 0x6f40c0871f1492 0x6f40c0421d8302 0x32ac5fc88588507 0xd7e559821d10e2) (w 0x60426c849f0ae1 0x278442f4379813e 0x1f84232814906f2 0x1b54559835f0356))))) (q (q (q (q (w 0x1ff410e88710302 0x1f6403981508293 0x8dc06f815d0306 0x14846a48c19025a) (w 0x60e0a481810a52 0x4b410ecc7706ad 0x6042b88e35090a 0x2b9a0c1c1490306)) (q (w 0x24c240879504ba 0x8cc2b884651c6a 0x2442f89570a4e 0x21bc0c0818310c2) (w 0xa0c0a4816f1492 0x217c00488608293 0x292443784d909a6 0x52441e41838302))) (q (q (w 0x22c400841498306 0x120425286b10023 0x217c027814910da 0x292443788610012) (w 0x33a433742378302 0x21941ba839f0ffa 0xf4c09780630c16 0x36243f08e3b0532)) (q (w 0x217c2518383046e 0x21b40c088610012 0x10f4524886f0292 0x5cc0c04237809e) (w 0x1af45bd801084bb 0x120427c886701ba 0x9746a486e1022e 0x13c0a4886d1956)))) (q (q (q (w 0x42c07d87d9020e 0x2184004885f046e 0x460c08a4910de 0x4423083750fc1) (w 0x2184004823712ae 0x21bc0a4886d0302 0x149c4af40119492 0x6fc1998570809f)) (q (w 0x21b402787fd1566 0x604430800910be 0x29244378e3b0022 0x149c4f1404f8292) (w 0x2442f83750ffa 0x524436818110c2 0x1f840088a4910de 0x52471d4011809e))) (q (q (w 0x42027ca4910de 0x2184004885f09b2 0x21c40c08a4910de 0x6040c188228023) (w 0xc040398d9e81bb 0x1ff408bc12d027a 0x15ac02a885f0072 0x207c71d80dd0ada)) (q (w 0x21b400881811956 0x8de524886f0292 0x4435f85350301 0x7a42cd425d90e2) (w 0x374c2028355107a 0x1a7c34886a31a92 0x2e74432842f0016 0x182430587a5025a)))))))) (q (q (q (q (q (w 0x9743f082990cc6 0x207c0c180dd0ada 0x21c400886bf0302 0x21b411b8e37087a) (w 0x376524886f0292 0xe211bc3ed1281 0x292443787fd1c76 0x15442f814910da)) (q (w 0x16541d040398022 0x2a9c310803f0d46 0xa8c10f82211232 0x18dc06284370602) (w 0x1f6403781030102 0x14a4290851f1a92 0x49c0e385710072 0x32ac524818300aa))) (q (q (w 0x4435f81810292 0x15c210fc0dd10e2 0x4406e81b909a6 0x52443682970302) (w 0x296206ec21f0fc2 0x1f6408187a5025a 0x70c71d851f08aa 0x60c09380390a52)) (q (w 0x21c400886bf0302 0x2924437814910da 0x4606e821f0fc2 0x253201cc7a50301) (w 0x21641a38149114a 0xfe206ec0111956 0x167c027894d0072 0x32ac42c834701ba)))) (q (q (q (w 0xe6524886f0022 0x21bc0088cab07f1 0x30e2027c59f1492 0x18c0c180dd837a) (w 0x139c32980e307a2 0x216c43489351a56 0x21b431681810a9a 0x12c4256890f0292)) (q (w 0xe9c008805510be 0x21641a3804f0072 0x21bc71d80111956 0x2532027c1491492) (w 0x446558859068e 0x19f4428404f809e 0x219c4528e370b52 0x4401c83a7009e))) (q (q (w 0x21bc65588590292 0x10dc6a240119492 0x13e2ee88c68073 0xefa02ac4371c01) (w 0xd2c18541498d7a 0xc020c0c6dd056a 0x30420c1c15100ea 0x1d3c07a8ac7068a)) (q (w 0xac0f1876b0ed2 0x8864d88952843f 0x9763ac828f1651 0x1982141c213151d) (w 0x161214bc3cb14fe 0x4c406b42b58a4a 0x9de56a827681af 0x12ac172826d1979))))) (q (q (w 0x1afc005426d855e 0x201c00488048617 0x2ccc00489268667 0x232400488b88697) (w 0xde66b2875886bf 0xb520b2c2c102c9 0xcbc69e82c18496 0x142c2898804871f)) (w 0x72f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,123703179010133),(5,1108005919353659542),(6,163),(8,1474612),(9,14647097636781151133702),(10,119860593524869),(12,6376087612),(13,119860593524871),(14,50583239565331),(15,119860593524883),(16,702641815212294172),(24,515045625780947561594479673489),(25,4239531216986871672426098831982725),(28,15436669071),(29,972885833689596037),(37,232759024658543935502294417429),(39,1026938370905677910),(41,6494006103054195196039),(42,14362927247),(44,1148554809278374045),(47,1148550411634647175),(48,66527433515093),(59,9445881502405955821775),(61,1153045214363582621),(62,68010194893611054587854996),(71,71334740861516989099909253),(73,544753163523785915085282771088),(81,837764099563708551),(86,68010194893606654997430422),(90,16711901399),(91,67),(92,119989724969925424771072070),(95,62870636630557474967060496),(104,15101255751),(106,74357424394980680718205127),(107,1040450275608510599),(108,7584096285),(109,1085494519158989007),(110,1013428677843779720),(111,65289927079802283383455878),(115,1148536666665402503),(118,76775940144020389466071200),(123,631423777828923343596953010333),(128,64383048409795003325096029),(135,2474706541639984282934696663859250),(138,609136625549358428175966994583),(139,5030609575293691289721691356528797),(143,131951194325124),(146,100616589467780),(147,140202833797267),(151,544997684566949905),(154,117110270566547),(156,118761685704851),(157,9003002018649833971859),(158,1040450275608117380),(160,77078208564476386293039201),(161,67077793030189),(164,1153061707843330238),(170,4888650045273899197649841059971253),(171,1769964133459124242),(173,5719867316400044381368080398434316),(178,66196437080656958865965203),(182,65289853238753650522161189),(185,123708950937735),(188,418865005472260125),(189,51131451678741),(192,571990141984759834),(193,614083548195233385059600990353),(198,508963938873499696),(211,1121528813736173783),(214,6509797393),(228,32040223829836485148057604),(229,1324114368627269638),(230,56630687997974),(231,1153045214162165920),(232,126457864577158),(233,9408807865323961450646),(234,468430992672677956),(235,50583239368724),(240,1315079681447600132),(241,1315106069726666756),(242,7583998029),(251,810742502202318980),(252,1026919682631049348),(254,4058752127208773836847),(255,628947897750361596845895303334),(257,32038674285319895036256262),(258,1751951388109856789),(262,8781695141208258961583),(263,75869282695318311920132302),(264,486445941139406933),(265,819750800968704134),(266,1035927981531660455),(267,1035927981531652230),(270,68010158000122906966990998),(271,2150183032292170018338127460139029),(272,232759024621528839717965176836),(273,4685981958661636407358),(275,14905541230839514701856),(276,1806001728584532012),(278,1130529964804464845),(280,8523472967),(281,123709353918621),(282,2039862),(283,9445881518900308132059),(284,9445746394416732020896),(285,38387896273771601955930159),(286,102266259734690),(289,2150158270771006118243477641109550),(292,1315106070867517444),(298,9445818464106941382829),(300,66497561663366597893660820),(301,73753330478608783041462468),(302,18112881625602677411431079099358388268),(304,15906668685),(310,17614360195764928077464281604348329988),(311,30239925592079),(313,86321998774414),(315,38387453335714109019439118),(317,105016045478050),(320,77380661375795979873607830),(321,337600986614808976682127958083869577904262),(322,77380661420849021933371598),(323,131957436235919),(328,3837386691972967055367),(331,4990044759106894406200985020563504),(336,1085469776657268881),(339,77380144862468214332555480),(341,1080961229026295973),(342,69821203193877),(346,8302007727800557142149),(347,8523489359),(350,118209647952019),(351,572013232198762549),(352,490925348289355796),(354,837769598330101906),(356,468430990793498671),(366,4685896383670572982327),(371,53332018855968),(372,8855419053362740609158),(373,8855365009064546492550),(374,105014636109975),(375,97926828761958441661038596),(376,120409275211926),(377,77380661308242536896782496),(387,436898647113220125),(389,1148538315999994006),(391,9076901592632139636942),(392,9408924972110761500834),(393,118211795779765),(397,2292174755704676234238832385720349),(399,572019282331631663),(400,6174498845),(404,32039153918684608174850087),(409,8301998720048258031644),(410,851279847053607069),(413,12685050012),(414,9408961004756541432034),(421,68010121097625910757654649),(424,6752283039184582787217),(425,1153058410315186389),(426,140200551743650),(427,1126023616599310493),(428,140752589652176),(431,8486515701484524347494),(434,8302025743848334164113),(440,80273342496835),(441,17614360247760827874246398087079804932),(442,7583539217),(443,269902968825057839341090422788),(444,2190762707686417882119095995187244),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(451,57181383442509),(452,38387490418379831751663660),(455,69822545502228),(457,594281345004011761899538546821),(459,116558702321757),(465,116561924366468),(466,66498890031626630512935044),(474,572010483016982557),(476,12027736550504854511622),(478,140204511707319),(479,1153061708849963198),(481,8188166197),(482,126457663250566),(483,53332018872397),(490,123709756711093),(491,932349588215693462),(493,64080337249461892902092932),(495,3911124121526621863942),(496,15053020595190753755202),(498,923326993851793540),(500,544994935452770372),(501,932334193106534532),(503,6174761020),(504,986377388634980484),(505,9445746396066469290144),(507,11953940565911451246596),(509,67076719624269),(511,13429734148748914237484),(513,25995041347460474903633926),(516,9003056068993060839629),(519,2271892347914966736099684710367248),(520,14228693133),(522,1013428677172789389),(523,69825498636335),(528,2292174757820628414917365289287712),(531,38387453479846891496267846),(533,1842030525603495980),(534,172881555277472244730351835987772319318060),(550,508960089911697440),(551,53331481591825),(566,110621398517234025747955790),(567,1071984270166769830),(572,69825297113135),(580,74357940935341589365407891),(581,981902380739747986),(587,332152148205130791952655136345474346827828),(588,936836693155217543),(590,98531291680774055686422596),(593,990910679573102740),(597,34088551882774),(600,69825968316486),(608,118761685827734),(610,262472608247911428357827690528),(611,67964833663589081705067494736411017220),(626,7932924204995788906641),(627,52232909922324),(632,53332622934095),(634,972895727750643847),(640,572010485097168925),(642,490925348289396781),(648,53331481591837),(654,2150173130585465956269840052797468),(663,123160135106716),(676,17047003262),(677,1148536114761842854),(691,69825498677327),(703,391851654649405462),(706,8117540287063461625989),(708,486435493631197205),(712,3984965149813551808565),(715,1062977070777794724),(718,247607957346947703477347958790),(721,77078245494001027446792326),(722,136349576364152),(723,74357830281905344559308966),(726,69826572156983),(728,17114521813),(729,3837386689776091390007),(732,67077793423413),(733,67626274054214),(734,62129185759317),(737,5704917069),(739,123314344747336099095494722),(742,77379554481079015601078406),(759,135255031472341),(760,14610325736477352624144),(763,468429892758446116),(766,100067638599762),(768,6107603004),(769,8188108845),(770,7248248891),(771,554003234286264358),(779,13429734148748914294828),(782,67625804152854),(784,131957301805228),(785,345766766175316863881163924716756747272328),(795,936835043887792261),(797,9003096602489420095684),(798,9150598491985956544632),(803,8818584112558756855958),(805,1080995317645164718),(806,1144046262788145326),(807,1144045712428351662),(811,279808000407376934012453265424),(819,123160135106767),(821,53332153065504),(823,1013427024684040328),(824,77380144857964065217847501),(826,69823015264288),(842,8892393620049025999012),(844,1040455223410811063),(869,17249017952),(871,7969714102104635875461),(872,75264635327077459491618942),(879,468430991934283783),(883,139654822838458),(884,42374132442593672772134381995492262023),(885,990909030104334517),(886,29319845731931171890626592),(891,549494686051049532),(894,9150598490336890331256),(896,10847153946333620658230),(906,140754603065534),(907,131401304367238),(917,1751936540138848260),(918,53332622876701),(919,1769950938648330244),(920,1787965337157812228),(921,73753035317191154129739940),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,1842008532686258180),(926,7748447747163028619411),(927,247607957420766206619247853574),(929,1153061708514320574),(930,3318025),(931,9408956502256828285118),(932,3350797),(934,3252501),(935,3318037),(936,3350805),(938,69822679760918),(939,9003096605238333579460),(940,262470492037476332793191841836),(941,468427692124020744),(943,3579073717151499288605),(945,468430990793367584),(946,5030641768989042606747434027090053),(948,3252517),(950,3350821),(954,3350823),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,572008835561603134),(961,33853833920188962826453008),(962,9408956502256828284991),(964,990910679572619397),(965,14352044305545041469484),(966,38085074311363111413989420),(968,609131789255622021462807609447),(970,8080633258976881049740),(973,3252551),(975,14794766178158820032578),(976,14942340130748496445506),(977,14610298737421724516418),(978,15101255878),(979,92368775725188),(980,16108069005),(981,2271892347914856037619194541916176),(983,3318111),(984,80273342496875),(985,4686022496006420889679),(987,1819512527668027438),(988,9445746394416597434513),(989,1026900988382969956),(990,954843394345042004),(991,59380406648917),(992,1143994578694602878),(993,8560329705974398378119),(994,963850593599782998),(998,8302003196159423725700),(999,819735405523927094),(1001,9039850438361158418579),(1002,1035908187637710950),(1003,1008886589873487968),(1005,10804756496),(1006,657604719426961424),(1010,11878776892),(1011,69218973125751846554730556),(1016,53332018634781),(1017,131951059804241),(1020,3837377668281373466660),(1024,8188207149),(1025,2150098844208105591415719610859524),(1032,131948576833633),(1038,2150158270771006118244576951386156),(1042,10773348945742319231020),(1043,1117012568181407864),(1044,2211045119104011747347490360803356),(1045,9076766447255224893572),(1047,279806488954918483400961171522),(1048,73752777022235678772707524),(1049,8117540287063797563573),(1050,14647106643980540108804),(1051,56825896815999337094086801),(1052,2150175604651786781652281591169056),(1053,279253416822349843),(1057,122106193731505509573689376),(1064,69827176546359),(1070,8560329707622524969126),(1077,508966138500743185),(1081,14430150839),(1082,1148554810352263384),(1089,29140078297108),(1094,32989040254996),(1095,1148518522240155798),(1096,262473816140686350512724017158),(1098,29140279623709),(1100,117109263868038),(1102,62129387118609),(1103,9408924972660719100111),(1104,884795),(1105,7674638256168252833927),(1107,423386197419933718),(1108,62128917037073),(1110,1116972980930379896),(1111,14765236371),(1118,119860593524904),(1126,8707894651364148945029),(1133,508966138500735047),(1139,9408654724793481052317),(1149,6510313489),(1151,7305658333200229924999),(1153,986376289391894672),(1157,56631157776466),(1158,1148550411634647238),(1159,8523595838),(1160,9408924972111030304974),(1161,6383316631413488566420),(1162,62129185398829),(1163,1148550411231862941),(1165,113260906021007),(1166,1071984270166614182),(1167,572019281995743291),(1168,140754603065555),(1169,47834259185671),(1172,1144019320726470803),(1173,8187789357),(1174,1148536666665402518),(1175,140202229817554),(1176,6936791011218812985484),(1177,10134519894),(1178,262472306053458114634320543810),(1179,119308286689364),(1180,51682885673030),(1181,9445854497302006997205),(1182,983092),(1183,138003206561927),(1185,468430991934496847),(1187,8523726942),(1188,468429890140741637),(1190,8523726910),(1191,69827176415287),(1192,8523595831),(1193,28412966872730374338822148),(1194,10469965852),(1196,30240126828564),(1197,12819243040),(1198,92368976642100),(1199,8302025743848535466129),(1200,62129185718332),(1201,38387527320874627260465212),(1202,442420),(1203,10469425180),(1204,62129789771856),(1205,876598),(1206,11342381110),(1208,1148555360443285615),(1209,508963939276202004),(1210,17047691390),(1211,69825498669118),(1212,46733808001044),(1213,140752589619408),(1214,16711942240),(1216,9150598491986426708088),(1217,67076719288349),(1218,8302025743848468701344),(1219,16711860310),(1220,8523579452),(1221,69822679744544),(1222,69822679760934),(1223,140204243271867),(1224,9002984003701568995476),(1225,116558702215229),(1226,108308070047804),(1227,29140413874205),(1228,62128917299232),(1229,572019281593294880),(1230,8188035125),(1231,9408924968811890974865),(1232,2271904730338006202848682145497134),(1233,108308875313222),(1234,34088551882790),(1235,1918587496001439842308),(1236,17614360195764021198591594200123359236),(1237,9002970490152766570589),(1238,32989040255012),(1239,4169450606599497809956),(1241,55531511914578),(1242,572010484829167686),(1243,108308070047826),(1244,69822679785510),(1245,9371765740244883914894),(1246,14610298739071461736514),(1247,2555860939762476901350322098241602),(1248,959380530956247174),(1249,74357940935341591244529847),(1250,9003074085041039228997),(1251,311992929939422362203222278210),(1252,8523710556),(1253,3959857188),(1254,16845078588),(1256,1080989267109191734),(1257,3557179412),(1258,3691421716),(1259,62128917282848),(1260,4161183776),(1261,77380144857964065150599372),(1262,1148555905367113890),(1263,3557163040),(1265,1013430876934635677),(1267,30240126844950),(1268,55531511914516),(1269,114905475416096),(1270,69825498619957),(1272,67077793423452),(1274,127008694264018),(1275,71334740884036637108084869),(1276,38387896282777701094899756),(1277,1026920776303419446),(1278,67075914219597),(1279,16845119517),(1281,67623992074260),(1282,75566940623001156505264275),(1283,77078097834465200302645454),(1284,508963939007643716),(1285,62128917225504),(1286,508963939276202044),(1287,6174695484),(1288,50583239688252),(1289,53331683287072),(1291,73753035317191154129543332),(1292,990895282651799685),(1293,77077913146324988097437841),(1294,116562259910788),(1295,8449626711987857039533),(1296,6715317457704702353462),(1297,9002984002601855197205),(1299,67075913981981),(1300,8560320698775009263749),(1303,74357719601440902302318798),(1304,8117526762517664342163),(1305,12818284576),(1306,6715263423303052083232),(1307,62870636653085369849487502),(1308,50581561843732),(1309,29140413816852),(1310,8449599696438547349637),(1311,1144031964371361887),(1312,468427692728123400),(1313,9371765741894151356558),(1314,720662262109593742),(1316,2039860),(1317,6198808623640297996320),(1318,6510190624),(1319,66497561681378247422673036),(1320,47834460495901),(1321,9445818464106941358256),(1322,544750745672169203825070211212),(1323,46732801359901),(1325,495453140528291910),(1326,4058752127208035762198),(1327,8892267488468502978696),(1328,572024230469492830),(1329,891803995751981191),(1330,1121523316177813670),(1331,66497856833787026402869393),(1332,9371648620262064889941),(1333,1108005919353659590),(1334,69824693108765),(1335,56631627538470),(1336,314470321470415540720478142508),(1338,8892344050210917433480),(1339,71335183677961896652873934),(1340,9445818456959042052256),(1341,9445746396066468855965),(1342,67077793423420),(1344,50582702825532),(1345,56631157776406),(1346,1148541614467752086),(1347,8855473099851636269140),(1348,56630687973398),(1349,855780147206471815),(1350,8855464076159304409142),(1352,986392782737481870),(1353,77380661366797577248817318),(1354,508963937061052424),(1355,7637744768020833730696),(1356,1144039658134380649),(1357,14905446627756126642193),(1358,62870636617056572025143429),(1359,986392782737481878),(1360,7248511027),(1361,1026920778719633462),(1362,46734747541533),(1363,134704671678662),(1364,7896161325635206823986),(1365,77380661402831871288901794),(1367,1013428677172764817),(1368,9445881518895878471842),(1370,9408924968811891458255),(1371,66498890031610684440100996),(1374,508963939007627272),(1375,382843355748802580),(1377,118209647976595),(1378,124804368728071),(1379,47832917008403),(1380,136903627808918),(1381,53332421550148),(1382,7584129041),(1383,572010485097603104),(1384,463918594536169494),(1387,1144034165945630846),(1388,4949482416688577983917176231100496),(1389,136355549347945),(1390,10134519862),(1391,508966138500866127),(1392,46732935602205),(1394,69826572492860),(1397,53881573171255),(1398,753723),(1399,69827176046639),(1400,468430992873914404),(1401,963886879765110888),(1403,69822679785494),(1404,855786744276295822),(1405,468430992672219143),(1406,468430992672809039),(1407,77077913376038260135559344),(1409,17046528094),(1410,8523595835),(1411,3691421732),(1412,62129185456179),(1413,8523309088),(1414,4021845122763840700453),(1415,486445941139210300),(1416,108312969494662),(1417,3837377682025805750308),(1419,9408965513853659775166),(1420,1153061709118578919),(1421,968378385771675814),(1422,118761685434439),(1423,1148553160883159163),(1424,58830852235349),(1425,69826370822199),(1426,8892262985418631422092),(1427,454892702778163205),(1428,2271899778577775274351287710793772),(1429,2271899778577775274351287710793789),(1431,69822209974304),(1432,8892375605650314944687),(1433,981902380337037398),(1434,3959873568),(1435,1148553160883462334),(1436,2576128491365168170659189658861612),(1437,50583642480708),(1438,73752887684684622807072900),(1439,72846045768535756489457800),(1440,604183655986736918782690312340),(1441,77380661402830224840515750),(1442,1148554810352263265),(1443,1013423728363749521),(1444,122408425186410819356295234),(1445,119688342092277903713206338),(1446,1013431426489106600),(1447,53332622876704),(1448,6510329885),(1449,6510329873),(1450,1008927826794610843),(1451,7583670304),(1452,69826572509246),(1453,8523368657781697724548),(1455,8892253977669620965521),(1456,77380661420849022000005282),(1457,792721505079361671),(1458,468427692862636064),(1460,69823015346224),(1461,86321663098964),(1462,468430992874135631),(1463,57180980633668),(1464,995412629462950021),(1465,6778691661),(1466,51133398310982),(1468,56628540227631),(1471,109408386940996),(1472,7674638256168252850309),(1473,32988368994321),(1474,15905554492),(1475,88255422209552704338296836),(1476,131407076188294),(1477,77380144799408472895103136),(1479,7315234848),(1480,4169450606599498072132),(1481,11275526276),(1482,508963939276062780),(1484,544991085953859592),(1485,135254427492562),(1486,135255031472338),(1487,57180846399558),(1488,8892375604549394137252),(1489,508963939276062773),(1490,118761685926071),(1491,1121515068900688019),(1492,756685011478978694),(1493,92369111359625),(1494,609134509375722246812889915525),(1495,126455112474729),(1496,62870636653085369849487496),(1497,131952670613609),(1498,92369514045574),(1500,9187591030180804223061),(1502,8523522077),(1503,9445818464107209556049),(1505,1121527164602982497),(1506,468429893161099300),(1507,55531042127892),(1508,57128128270896396512624776),(1509,69218862224589580804358277),(1510,53332421566496),(1511,6174384160),(1512,9445881515597209272470),(1513,9224493560170953719986),(1514,47834460635158),(1515,62129789796369),(1516,97927160843884165482463281),(1517,8560320621249774919701),(1519,1148550411231887568),(1520,15053034108739421585474),(1521,72544293924459573616550036),(1523,12080595051),(1524,9445854496202495418584),(1525,140754603090095),(1526,1153061704084750486),(1528,40878649520431437027892218338399928488),(1530,66498890040635479102242964),(1531,17614218290707897049534109230584750124),(1532,69823015346208),(1533,9002984002601856114836),(1535,1013430876934635665),(1536,1013430876867526801),(1538,3557179428),(1539,25389656068923176257732614),(1540,495453140528414807),(1541,69826572509278),(1542,1148550411634614491),(1543,1153058409308528856),(1545,8449622214436684669076),(1546,1108004270019068039),(1547,972865490509791241),(1548,118761685901447),(1549,136903627808903),(1550,69826572509239),(1552,1153045214430691485),(1553,77380661420850671200813262),(1554,69825498636343),(1555,69218973125751839574630450),(1556,81917643235378),(1557,30240126771220),(1558,604186074354943536044875022504),(1559,1153061706366836926),(1561,72845344589573134576918664),(1562,53330475188253),(1563,88859885128368867582066694),(1564,972895727750643848),(1565,74357424381469331744735366),(1566,53332018872388),(1568,15089819494550180372486),(1569,53332018757692),(1570,131956831363177),(1571,8117297061893835505812),(1572,631425288912419899384035377314),(1573,17114325164),(1574,972863841108033671),(1576,69825498357789),(1577,67076383744045),(1580,50581092057133),(1581,391858251249369095),(1582,14832099388),(1585,3221463057),(1586,1121523316177797284),(1587,69826371133527),(1588,53332153114644),(1589,73752555643291296035217556),(1590,4990064567963310287404147288637574),(1591,572010484829167671),(1592,9261364524271848161428),(1596,1153061709118619759),(1597,1148550411231879313),(1598,75323526479940),(1599,495453140528439383),(1600,54432000286740),(1601,1324087980348203017),(1602,311992929976338370547801489474),(1603,66498890031592538605486150),(1604,1148538315932745878),(1605,47832447107091),(1607,6494042131851214160008),(1608,131956697145449),(1609,140204511649967),(1610,123155436830816),(1611,981897982155816976),(1612,53332622876752),(1613,215421516141055859897210675204),(1614,1148536116573946006),(1615,9445818456958303469725),(1616,508963937866604583),(1617,8188035117),(1618,10256777048639016419346),(1619,8523368657781697699972),(1620,127008090284179),(1622,53332018872340),(1623,2576128491667288936085707345477676),(1624,544991085618315332),(1625,1013429776952729733),(1627,119311306784854),(1628,1116979029250982008),(1629,30830043577577798159613956),(1631,69822679613469),(1632,1747451633954234372),(1633,9445818456959310487712),(1635,508967238012510256),(1636,1008926177124515936),(1637,262470492037476332790507159556),(1638,468427693399597124),(1639,3837386685927330865168),(1640,8744747577974843482260),(1641,855771900667912334),(1642,445709195115306919975552450692),(1643,69824827506767),(1644,1148550411634647206),(1645,34156176199688194714189870),(1647,1918587497101152796676),(1648,119687567288493311217205314),(1650,5704687645),(1651,53332018831392),(1656,9076870068535266394247),(1658,1013431426018943123),(1660,121502813560914),(1661,14905446626656480772140),(1662,508963388580823108),(1663,32040223829836485148057621),(1664,81917643251765),(1665,51682885427219),(1667,981894132925939847),(1668,981889184855023751),(1671,11275567165),(1672,262474118187664802384907116550),(1673,55528894382125),(1677,83020040822866),(1678,1819512527802261548),(1679,9408924972660920434886),(1680,4161183792),(1681,1842030525804879918),(1682,572013783833829438),(1685,7248502869),(1687,14497276102),(1688,126457663250599),(1689,391858251249393671),(1690,572010485164728352),(1692,60480052568151),(1694,8523710524),(1695,572010485164728400),(1697,98410451886118),(1699,53332622925904),(1701,572024229798355023),(1702,8302025743299115614368),(1703,1002768005627685544232784904196),(1704,6107603012),(1705,73752444949314398044528692),(1706,69825901322327),(1707,2150098843603384418180325745795078),(1708,277331515939669825596911108140),(1709,15033172022),(1710,8523726907),(1712,7248535643),(1714,7248240693),(1715,14647012043646870560774),(1717,9003096601389706879145),(1718,62126568210477),(1719,7583809581),(1721,135254360342726),(1722,32040297616812779986280454),(1724,549501284328996941),(1725,123709488275639),(1726,1819524075560099884),(1727,7600914334117495226512),(1728,34088887230481),(1734,1576329145255452749),(1735,8449599696438547423365),(1736,972863841108107399),(1737,135255031472307),(1740,50581561843748),(1742,463918595878346759),(1744,59243416400319521383055493),(1745,1148555360443424943),(1746,38387305874368003976912949),(1747,10805313564),(1748,1499188),(1749,7248511029),(1750,11275608092),(1751,67623992074276),(1752,572024230469156911),(1754,77075883963936236928942215),(1757,1148555360108077281),(1759,69827176136751),(1760,50583374045252),(1762,508963939276202037),(1763,59377654865940),(1764,7248191508),(1765,69826572492853),(1767,9150620954450769625110),(1768,9408915964910768808070),(1769,631424986976148929154229993622),(1770,9150292210922579591288),(1771,4685923402518148603957),(1772,3136216737647807332357),(1773,16617114680373791856355710668323872786),(1775,139648111247486),(1776,55531847458869),(1777,1116971880478941276),(1778,56631157776469),(1779,3837386691973973835783),(1780,4990047236500343779694526687797298),(1781,262471398990104467996261335084),(1782,1148520720055378070),(1783,74962293160180313788874872),(1785,572019281995980887),(1786,10773348928149528936452),(1788,114905944997956),(1789,1153058408905703584),(1790,116561924366471),(1793,16711483446),(1794,1117024664285020265),(1796,8855464099249048592480),(1797,66527232188501),(1798,66527366406229),(1799,139650191917119),(1800,71635791567149200395419796),(1801,314468809833471633322033012780),(1802,4990064567963310287404147288637573),(1803,17614096554156082120646062487361650708),(1804,32989308690452),(1806,53330340872209),(1807,436900847075975229),(1808,4990069521537040652818874308878512),(1809,1130507972356915350),(1811,7969714098256210960517),(1813,125355600846953),(1814,1126020867820241083),(1815,126459139006569),(1817,1035927977974374454),(1820,1080963974248079414),(1822,83021651173429),(1823,8302025743848468381841),(1825,66498779238544706290983045),(1826,932349587208978577),(1827,508963937866588197),(1828,125358352932996),(1830,1000287592003346619396503273478),(1831,30240126902292),(1832,544997684701659216),(1833,1031444175731146949),(1834,7674732831760427630725),(1835,51683154124822),(1836,14315051718961883398148),(1837,3099179116718851145732),(1839,17614238568165740544017971682778382365),(1840,68010194902618800041107589),(1841,92368641335345),(1842,7674566190327542120583),(1845,56631157776435),(1846,65894242622850078675615876),(1847,131956831748201),(1848,7748474768760792842387),(1849,1153061706232479919),(1850,123314344747336098625716290),(1853,105009199374355),(1854,262474117966281357701614321670),(1856,144297005566904261862805316873531551170626),(1857,604187585475324561788092661965),(1860,1144040757646008425),(1861,8892344073304957092008),(1862,140752589652184),(1863,468430990323638319),(1864,140202431127709),(1867,4058752127208035704887),(1869,3099179117818564100100),(1870,2150187988283678258524364139307054),(1871,36059609722020470617676920475280834696),(1872,67076719550524),(1873,1108009217821417670),(1875,302091525060802150676136673326),(1876,1044961020785106964),(1877,262471398731841019023376564228),(1878,609138438975003871658447847592),(1879,59380540940373),(1881,14362796118),(1883,486445941273698389),(1884,1108010317400170694),(1885,1035947775090065607),(1886,8302016732800855900305),(1888,9408970004258476425420),(1889,9408884439714182652111),(1891,14905446626106859192364),(1893,118761685827763),(1896,628948502250182907256033116336),(1900,9187577559523090243800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31942ca83990c41 0x7dc2f185810d56 0x165412f8e108743 0x1740d243c99226) (w 0xf36244801e80bb 0x38721fcc6211859 0xe7400a4433864e 0x11160dc8a4e873b)) (q (w 0x89a23ec60b0f7d 0x11842bc42279692 0x127e195842a8913 0x4fc259cbad0ae1) (w 0xbd617a801089db 0x26ba286c4fb1b55 0x262442b45178c16 0x10b61d4842c8a3f))) (q (q (w 0x6e40d1452593f2 0x15b65aa81888a6b 0xdfa2bcc0190ebd 0x18d60a886cf00d2) (w 0x194e527809f1791 0x2e4232dc5371cad 0x2dc42c246738c16 0x3a7410f4585802a)) (q (w 0x4741d784ba8dbb 0x182c307825c8977 0x97614a86f915da 0x1cda3afc2671d39) (w 0x344c68e811d0056 0xb9464582cf05a2 0xabc16c8005134a 0xde60a183788ee3)))) (q (q (q (w 0x100a3b9c01319c1 0x26e416984038092 0x1e4e157834715ee 0xabc171840305c1) (w 0x25cc24885908807 0x16462ed860b0ce6 0x25d23dfc131023d 0x37ea3ecc235068e)) (q (w 0x1c5211cc4dd0472 0x8e445e47e18c86 0x1c740a487e1037a 0x342453247fd867e) (w 0x1b3c38b48199a0e 0x4b409e81a5001e 0x1f643fe8848903f 0x3bc44647d985fe))) (q (q (w 0x13ec610895481df 0x25d442289890a32 0x179c39088751276 0x1ae4364832710a6) (w 0x1ff617f897d09ba 0x214a3dfc7bf16b5 0x1ff400886af1db2 0x1abe17f897d09ba)) (q (w 0x2b9442586cb181d 0xbf4008832709ba 0x1b2e17f897d0d5e 0xb4414780491aad) (w 0x35bc4d282e3059e 0xabc16c800506d2 0x71c2b947fd864e 0x16e436c87fc9043))))) (q (q (q (q (w 0x44607884f1096 0x8d426e871d05fa 0x1f6435786cb12ea 0xb122dcc97d05fe) (w 0x329c3df46af845e 0x1efe28588448d97 0x31aa3ecc2ff10a5 0x5b428b47fd8902)) (q (w 0x1262411c60b161e 0x54c0bf44998376 0xe8435786e882ff 0xbf41a986650e4e) (w 0x1ae463285950746 0x153417f823505b2 0x2f0c2f185810d56 0x421a9c0170b72))) (q (q (w 0x76411a81f1160e 0x7de17e81f68743 0xd4e17f83530742 0x20620fbc2ff03ed) (w 0x122c5e986e70e1a 0x187c0f882c514ee 0x8d416c81f7045e 0x16e45e185e30b02)) (q (w 0x5e1f383e3002e 0xd4c00b873318c9 0x8d416c86b918da 0x178c2c086ab05fe) (w 0x2f0c70a85b91786 0xb6435c85810bc6 0x212c2dc82ff046a 0x5044ba401785fe)))) (q (q (q (w 0x16e411a833f068e 0x16f42dc41418bce 0xc9c61441f7802e 0x8bc2ed8822845f) (w 0xbfc0fb884509b6 0xc9c11a82af002e 0xbfc42982fd0022 0x7de5a285b8802f)) (q (w 0x7dc4ba87bf1311 0xc9c2dc82ff09b6 0x8d4612897510ea 0x5c52489870b72) (w 0x7de00686ca802f 0x1fea117c01709aa 0x6bc0d482ff0d9e 0x1f7c00b84d50b72))) (q (q (w 0x5c17f812d045e 0xdba162c5b90362 0xd4e19381bb1cc6 0x544071817d0ff5) (w 0x1c5c1cb815300de 0xd4c0d2881f0342 0x34366833d0e16 0xc9c09685b905fe)) (q (w 0x24bc35185b1001e 0x2fa20a9c01709aa 0x4435c81530b46 0x24bc348869f001e) (w 0x5c09684d50982 0x54c5fc897482a7 0x443ec8327045e 0x54e162823505fa)))))) (q (q (q (q (q (w 0x135409686cf16b5 0x5c00687df0ff6 0xdac0d881a9186a 0xbf400883270b72) (w 0x5e17f81530282 0x21120a0c6a31679 0xd740d141538716 0xcd441b417d813a)) (q (w 0x3f40ae817d11ce 0x62404388e681fb 0x54736422f82fa 0x2f41298094846b) (w 0x6c17440958186 0xb16687898884a7 0x14a467a852104a5 0x94e00f825285d3))) (q (q (w 0x257a19ec1c50911 0x454260435388c2 0x62c040846a822b 0x452175c00f05d6) (w 0x6c11a41159d72 0x12263168cda8743 0x7ec6ba826503fd 0xb0c1e641ff8b3e)) (q (w 0xf3628786f68587 0x122e19785050de5 0x32fc4c4817705a1 0xb42282c32d055e) (w 0x3aa22c4cb0f0b12 0x14ca2d1cabf0706 0xf8c2b785770386 0x149c09d45b987da)))) (q (q (q (w 0x182c58485888bc7 0x121c09b84c28bcf 0x18b62398c3c826f 0x1e2a332c6d11091) (w 0x1d9c69086af8682 0xb3c168802b03c6 0x29aa35cc2af064e 0xe2c35c46cd8d76)) (q (w 0xd546e08299047e 0x116c61788530fbe 0x8e427d88bd08b2 0x206c4278c2112f6) (w 0x1ae626e807b0386 0x214c11c8e8b1bf5 0x1ec35c8857183a 0x70c00b884d09ba))) (q (q (w 0x3074701407b9c06 0x215c368c8530d73 0x213403d871d0e42 0x1ee364893d002e) (w 0x11cc17e8aa50021 0x1b9e03d87fb05fb 0x29ec45e85290679 0x38b219ec4d10f72)) (q (w 0x29e445e46e9890a 0x1c2e57786608def 0x215a386cb491815 0x184c3d147278b62) (w 0x3ac62d87310b3a 0x1be433f86d701ca 0xcc462c86f5111a 0x10742dd4733855e))))) (q (q (q (q (w 0x16ee19887330dea 0x129a080c1010021 0x31c23c5c68d0d3e 0x2d342b947b98d1a) (w 0x27223dfc57708b2 0x142c2588ea11656 0x1f6629f85390daa 0x20667218a310f4d)) (q (w 0x212a33ac6751af9 0x5c42a481f8ce6 0x36bc1e14837909a 0x2e4c60b483d864e) (w 0x10f41c1839f07a6 0x21140de85710946 0x2e3c65748598012 0x150c28e81ab1616))) (q (q (w 0x10b459c485b8802 0xbc43fd81ab171e 0x2c1419f8e0f0256 0x2624200885b121e) (w 0x4419383c31b7e 0x215c27083d50daa 0x119438f88bd0fbe 0x21042b8857308be)) (q (w 0x2d342468937109e 0x1c02216c849037a 0x1c063be89a10ede 0x217e0a881250601) (w 0x1fec430cd0f14d9 0x133c23f807c90c7 0x24bc162885680fb 0x11fc03e84fb0a4e)))) (q (q (q (w 0x4203ec899099e 0x44e68783270226 0xa9a162c1c50679 0xd6c3a18715169a) (w 0xcf60de87be854f 0xf12432cb251179 0x28e46d680e309ea 0x130449e832719ca)) (q (w 0xf8c00b86c9025a 0x219e26a88450a16 0x11fc5fd8c1b1131 0x133643384cd0d5a) (w 0x219e19385131471 0x4ec434cc4d0f4d 0x1fec083852b0b0a 0x1ab41f383e310ce))) (q (q (w 0x1614434486d89b6 0x2fec24183e707c6 0x21a626d86ad01c6 0x21be3988ce10ab1) (w 0x21bc1db80430971 0x21a43fd851301ca 0x38c0128bfb08e2 0x213c420806310da)) (q (w 0x1ab400b884d07ea 0x367441f43b789b6 0x1564670873105f2 0x5c426884f1082) (w 0x3ae28980e501d6 0xeb442585d1079d 0x14ac25183830732 0x11c407587fb10d3))))))) (q (q (q (q (q (q (w 0x21341fa80e317f6 0xedc26d86ad002e 0x1fec083886881d7 0x21341db80eb10ce) (w 0x3ae42384db002e 0x2fec09d8b930c69 0x1f7c083852b0b0a 0x6a40d781b10ff6)) (q (w 0x1ab452484db01d6 0x13341f383e31036 0x4c670890a81d7 0x210417c883f1b3a) (w 0xfd400b884d109e 0x142c1938a3908e6 0x3ac42284cd108e 0x4ee0fa803e81d7))) (q (q (w 0x3ae36480eb1279 0x11cc5a78d9d0ee5 0x21041938a391c06 0x142c00b884d109e) (w 0xf9e0828010876f 0x31a2266c3271471 0x219c3fd458581c6 0x1614422895d020e)) (q (w 0x305444c458581c6 0x22f231ac84508fe 0x218c42b830b1832 0x41407c87a70262) (w 0x142c26680110212 0x211c35d84d50c6a 0x3e607180eb0b0a 0x1f7a082c1bb1c4d)))) (q (q (q (w 0x30643d3810511f6 0x2d409688bd174e 0x135407580f90a16 0xefc45e40b5908a) (w 0xfb450344d58e86 0x18d60968ac88b0b 0x254441f40b5816a 0x218e69a88568ee7)) (q (w 0x1cf60ae8b930e79 0xdbc13488831c2d 0x13fc2ac486786d6 0x97612e885290d3) (w 0x142c42284fb190d 0x136c00b884d075a 0x5c4298e6f08a2 0x2762436c50b108a))) (q (q (w 0x18fc38a886f867e 0x3a4445e886d0e36 0x144c3fd850b108a 0xd445c0812490db) (w 0x1f7c0db809f08ba 0x8fc1b7828b0526 0x210420d87a11afa 0x143c27f881b109e)) (q (w 0x266c42985130ff6 0x49600b884d1a4a 0x22f4438c4db0ff9 0x28fc6928e0f024a) (w 0x144c3fd886d10ae 0x213428588450d5a 0x3ac5248847002e 0x1d62092c0f9016a))))) (q (q (q (q (w 0xc9c524486d9142 0x2ea092c12510eb 0xdc329489794aa 0x1e9c40c88bd0f12) (w 0x22bc6c884a30ffa 0x29243ef82c709b6 0x1ab409281a90362 0x142c28988450ff6)) (q (w 0x49607c80eb09f6 0x1e9c3c48037112d 0x22bc2518819058e 0x136c6c881a91492) (w 0x6c43ef81af0ff6 0x2eac05d465381f2 0x21c0c3825104e6 0x1b4c4f8884a830f))) (q (q (w 0xaac42987191796 0x65c05d8b3f0862 0x1e9c082806f0c6e 0x21c0c3818902ba) (w 0x1fec6c8854d0456 0x1adc04f8653035e 0x494193898910ae 0x1f7c0d480f909b6)) (q (w 0x27346d141878362 0x61c1aa8af9047a 0xc9c4c488570d6e 0x1fec04f81251036) (w 0x6c43ef81a9035e 0x12620c3c6c9127a 0x85404388ff085e 0x31bc42b835d06aa)))) (q (q (q (w 0x1a40d282f9107e 0x5c40d87a71726 0x27c0d787fb0352 0x212a10ac1b10fbe) (w 0x37042de83830276 0x11741288853149e 0x20450c86370176 0x199c457821500de)) (q (w 0x153404f8187108a 0x49407c80b5108e 0x1f7c0d787fb0352 0x9ec05d413b8362) (w 0x1c6c07b41878346 0x309442b86b7077e 0xbe411e883f061a 0x3de3fd80171036))) (q (q (w 0x95c01f83830c59 0x6240c3809d01ee 0x1f7c40d806f0102 0x3de42387fb02c2) (w 0x379437c861319c1 0x97c1d1859b1096 0xd5400980870312 0x24a46ce8327099a)) (q (w 0x4466a86930d4a 0x59439e80e1107e 0x26404e84ef0f4e 0x2e4c178819f188e) (w 0x2104422847301ee 0x5c426881b109e 0x5840d887df0352 0x211c0d787fb117a)))))) (q (q (q (q (q (w 0x3de356887081c3 0x1fec09d88bd01c2 0x2d407c80eb035e 0xcdc11740e1824a) (w 0xedc38d801116c2 0x339c22887df10a6 0x36b440d855d11f6 0x26d442b8bb902de)) (q (w 0x1b8400b884d075a 0x21341d689b510ae 0x3dc4228161002e 0x157207bc8bd108e) (w 0x1c6c3a1413b8892 0xcfc68e8b5710a6 0x4ec29b87a113b2 0x213c4208559147e))) (q (q (w 0xbe441f841b108e 0x3ac07b86c9127a 0x38409280f9016a 0x1c6c4ff870e81ef) (w 0x156451f86b70c7e 0x1c4c19f8c3481f3 0x218c35b86e10e36 0x214c42380f9117a)) (q (w 0x3dc68789d70ff6 0x3ac05a812501c2 0x27dc04c87a681c3 0xce4128825f146e) (w 0x62c0c8815d02be 0x9ec0ce40eb8112 0x144150815f031e 0x1e9c04c8e650182)))) (q (q (q (w 0x206c075811101fe 0x1ac474140518112 0x136408582b48183 0x3e6317870a81ef) (w 0xdbc1e182411b5d 0x4207fc323171e 0x434008411183de 0x49616b8010821b)) (q (w 0x4209dc9310021 0x1ad400841098212 0x61e359801082cb 0x420c4c2fb0021) (w 0xaec008418f8572 0x68e0f58010833b 0x420f5c1f10021 0xb1c18041ef83ea))) (q (q (w 0x7d616381f883e3 0x420fcc2c70675 0xc4c0084215866a 0xaae561801084f7) (w 0x4215acab70021 0x286c00842b9857a 0xaf647380108577 0x4216bc2c7149d)) (q (w 0x1bac00842fb9066 0x96616382588603 0x42186c2c717cd 0x287c0084313919a) (w 0x24e1638092866b 0x2aa219bc2c70bf9 0xb1c0194339858e 0xcee1638be28067))))) (q (q (q (q (w 0x421d1c3d50021 0xb1c08b415582aa 0x60e1638182822f 0x11121dbc2c707f1) (w 0x3f400843bf858e 0x46117801081fb 0x3aa117c2c710bd 0xb1c02840eb858e)) (q (w 0xe544bc8b2680a3 0xe5623180c4858f 0x81610280cf1cb1 0xf5646080171171) (w 0x265a1fcc4d30b09 0x164c2cb818703b2 0x136e2148934888b 0x13be36a8703121e))) (q (q (w 0x17f60788dd905a9 0xde231fc1031b41 0x194e36a8d2b0f66 0x1a4e291852b04a5) (w 0x90a352cd2317c1 0x197c6b0830515de 0x251c4a68d3d0f66 0x1cca121c6d51af2)) (q (w 0x16ec2ab46ad8a26 0x1bd42ff86ad0a76 0xcc416c80050a26 0x1b8c0ce86a88b77) (w 0x1d641c88672833b 0xe463058d2b1bd6 0x19ce10a8a670579 0x127a356c1b919a5)))) (q (q (q (w 0x5f410a449f863a 0x14844cf40118022 0x1ad60858a3c8d67 0x2c6a375c1b9193d) (w 0x45a385c6c71b26 0x151208bc4d3002e 0x20522a2c77d0f6a 0x2c4c2fb470f8666)) (q (w 0x1abc660471b8716 0x3c420189ad0e7b 0xc9c5ed8c428f13 0x269240cc50b099a) (w 0x722419c27104ea 0x316437c86d90c16 0x30ac403485f8dea 0x252431c0e3020e))) (q (q (w 0x15e2438c3e308b6 0x343c3fd85590a76 0xe822bcc8471092 0x2cda1d0c4830902) (w 0x2e142cb46978d2e 0xecc52d84b4912f 0x15e225ac53b0c52 0x21243fd81af1082)) (q (w 0x15e62a6816f0a26 0x1b0449d84d7054d 0x289c42242a78e3e 0x1c4c36982f5054e) (w 0x15e442486c10e3e 0x2d341ac42a786b6 0xa9c42a8009108a 0x1c7c3a184d508be)))))))) (q (q (q (q (q (q (q (w 0x212442386c106b6 0x41472442a78af2 0x22642b888590946 0x2d1c04c8b4d15b6) (w 0x215442983750fbe 0x6942a6848d126e 0x211c1ad812b037a 0x4166bd82a71af6)) (q (w 0x15c401d8e531c91 0x24dc0958233015a 0x1fec2938e910372 0x12341ad854d020a) (w 0x21343128c7e8077 0x272a082cb170e32 0xd3c2578309161a 0xdac2ad8cb1051a))) (q (q (w 0x1f7c0d884530166 0x1d2445e807f1c8a 0x1e841f0839b0f1e 0x21044278383199a) (w 0x1fec74886fb064e 0x1e9c4d5802309fe 0x1bd437983cd00ae 0x1a7c3698e230c06)) (q (w 0x69404b81050d1a 0x1b046d4832705b2 0x38ac4258107026a 0x36b4095835b0ff6) (w 0xec42488470af2 0x19ca01dc8550b62 0x19d41b5405797da 0x1b142c08a2e80ff)))) (q (q (q (w 0x10b42e58baf1c56 0x13ec09581bd015a 0x26247078625067e 0x12b437d8947121e) (w 0x25e24689371092 0x25c42b871f0679 0xcb45a88849126e 0x43204bc7fb091a)) (q (w 0x35ec03e84f503e2 0x1f626586c9037a 0x2ce3ef843d17fd 0x42c034809b0129) (w 0x206c4e081c7020e 0x2fda04ac45b07c6 0x1b5c25b86150c26 0x283c37c83691096))) (q (q (w 0x20fc68787e70dea 0x1534420884f0256 0x46403e88470836 0x25425184fb0516) (w 0x2f40618e55006a 0x25422d815110e2 0x2f7c12e4035838e 0xda437a88570dae)) (q (w 0x13ec19f8d0f1312 0x1bc5c98e3f168e 0x106c420884f006a 0xd604f81c708b6) (w 0x71c01a85271c7d 0x25638f8742806b 0x262428d85071c25 0xa4c19f809510ae))))) (q (q (q (q (w 0x6ac631836b10a6 0x21044278d0f06ea 0x1f7c082c7fb0836 0x6e4076412b806a) (w 0x16c15a40ed8df6 0x19bc11786bd052e 0x18c4268d8f0b02 0x182c54a8cfd1096)) (q (w 0xe0c2b8843d0cc6 0x398c08382330386 0x3b442b8ab510a6 0xd43ef812b0a4e) (w 0x1f442386c91036 0x16e55a8ada806b 0x1b2402d80ed10ad 0x1e8202dc527006a))) (q (q (w 0x1bd403f851b0a0e 0x1b54420884f0352 0x2ad442b8d0f0ae2 0x16c3fd841b08b2) (w 0x215a076c0351766 0x1bd44c486d31b76 0x13ec5d98baf1a1e 0xd601a805b01da)) (q (w 0x41c2168c131c55 0xd403e88470a9a 0x1ff202dc035117a 0x12041ab868d020e) (w 0x216c3ef405b80b6 0x15c469e8dbf08ca 0x25c2a086f5037a 0x213c36a805b1a1e)))) (q (q (q (w 0x211c2a6848d1082 0x16e01a8b4d00fa 0x38c08980ff1005 0xa403284a305f6) (w 0xf2c1e887630706 0x30344268baf075a 0x119445e83a10fbe 0x2104427843d08be)) (q (w 0x1efc0d48035169a 0x211c02d88570e3e 0xd45a6856f00fa 0xa602d88570e3e) (w 0xf4c1d480271995 0xe8425083830796 0x1f7c42584610d62 0x146c283860b0566))) (q (q (w 0x371c16a82d106ea 0x4343fd80411472 0x38c08981071132 0x10f45a68841109e) (w 0x2e8c358884a80b7 0x94c1d083a3094a 0x16c2518383080a 0x2ecc01a8853169a)) (q (w 0x16e03e88470052 0x16c01a8b4d13c5 0xd45a68bfe80cb 0x1fec1ba87df00b6) (w 0xa6014885300ca 0xa201ac6d50a49 0x11c39d402989b2 0x21c295886480b7)))))) (q (q (q (q (q (w 0xaf474882bb0ce6 0x2d4c42440659036 0x2d7c45e407d8052 0x7ec45381191c8a) (w 0xd74320809d0512 0x3a4440d82bb00ca 0x1e9c13c8052812f 0x1cc432280231526)) (q (w 0xe9c1d487a3109a 0x114424b8d47199e 0x62c5d9815d0976 0x213c1fa852b0112) (w 0x340c0b2848d1082 0x1f7c04b872910a6 0x15e43fd8dad00fa 0xd74364810d095a))) (q (q (w 0x21244b28c2510ae 0x39cc12940538052 0x1ca4748835d00a6 0x36b403e87df012e) (w 0x215c25685790ff6 0x21240868965184a 0x1e9a029c0290d92 0x27c21e86370932)) (q (w 0x4ec27d86930aae 0xaf410a8673010e 0x1f43ef809700a6 0x309442b810d1036) (w 0x12b42bc8dad0ff6 0x14e014884912ca 0x23fc09281fb1a85 0x2ec217833f049e)))) (q (q (q (w 0x2e4c03484991c8a 0x207a03ec09f0f4e 0x18fc5e583831766 0x13ec03e806f0222) (w 0x59407e8673010e 0xaf44298dad021a 0x8544b28c2510ae 0x12b42bc87fb1036)) (q (w 0x108203ec0291092 0x22a40d883450682 0x19cc03e8692812f 0xaf411f80970fbe) (w 0x434420881b109e 0x36b43fd8c2510ae 0x21244b284ad0af2 0x2b4203ec8530052))) (q (q (w 0x19144268baf1d2e 0x2fb438a81190c4a 0x1b24394807d06ba 0x15e46d68c2510ae) (w 0xa44248965095a 0xc04238892280fb 0xfd4011839b098e 0x1e9c5c98a8a8047)) (q (w 0x33841f088af0046 0x210442783f50a56 0x2c92011c5370a76 0x2e0a04bc2bb0102) (w 0x2cd41f0842b093e 0x25c3ef81b1089e 0x22f405381a51726 0x213c132835d0046))))) (q (q (q (q (w 0x14ec74888411036 0xa3424f40238a6e 0xf8468e836b06da 0x1f7c0d8844f0f42) (w 0x8c15e8065047e 0x14c29d853700fa 0x15e442b87fb1b5a 0x213c0868965184a)) (q (w 0x212425688411036 0x20d432d40238052 0xac223877b0f42 0x223441c83411a3a) (w 0x277c134844f160e 0x14e19381b106d6 0x19ac01d85831651 0x1e34576860509fe))) (q (q (w 0xdac1348053107e 0x6c422780ff13be 0x21243648841109e 0x8c37d83270052) (w 0x14ac23180508077 0xd541508a3680a3 0x18dc5c98e451bda 0x14445e809f08ba)) (q (w 0x206c328803b0fbe 0xee74881b50046 0x2f4419f87e5146d 0x6d431b8b931c8a) (w 0x1b745834051813e 0x20fc667888d051e 0xd6c5d98d6f06d2 0x14421e8c2f067e)))) (q (q (q (w 0x1fec420884f04a6 0x1463ef8853064e 0xce044806f0065 0x3ac0198b630f4d) (w 0x62c16b825102ba 0x14429580890322 0x41c011848d0fbe 0xec3948e91036a)) (q (w 0x14601486c90ff6 0x214c02882990865 0x8c01488490076 0x16cc380403b8ff6) (w 0x243c42789a10bae 0x262427f848907f6 0x8c36a83c3064e 0x21246338417160a))) (q (q (w 0xd2028c8410052 0x1a1c34a848b1c56 0x1446a58cd7109a 0x182412c848910a6) (w 0x2c141e184fb09fe 0x105c1fd83271312 0x215c51f8c670daa 0x210442781b50076)) (q (w 0x8c0148849095a 0x12b42bc87fb020e 0x211a011c0291092 0xd642b80230b62) (w 0x25da01dc53910d1 0x2ca439a8b4908f2 0x185c2b387c70f92 0x81458640518dde))))))) (q (q (q (q (q (q (w 0x163a029c2cf03be 0x14c34282cb1c56 0x212c2518383091a 0x11fc27d84a50d62) (w 0x211c26787fb020e 0x2e9441f40538046 0x11fc69e8053111a 0xa4424803518a2)) (q (w 0xc9c0118847099e 0xf3c1c1899080a7 0x5441d3868b00c6 0x1b54029899c80cb) (w 0xaac5884035806a 0x262418b812509ea 0x14e34d86bf10ae 0x1f6011812d108d))) (q (q (w 0x1f42618dad00a5 0x21246a9827b02de 0x11fc08684cf0052 0xd40b28023108e) (w 0x343c4c4872680a7 0x5942678d5300a6 0x11fc0148849006a 0x2d42011c023108e)) (q (w 0x1b5c2ae8307083e 0x2e6a014c5130dea 0x18d442a403588fe 0xd2475340538046) (w 0x35743818df30a86 0x14c423884114c2 0x5c42686270daa 0x3a32029c02310aa)))) (q (q (q (w 0x8c42a872109ae 0x14c4298c5d00fb 0x14e011885510ea 0x6fc04bc3750fbd) (w 0x1c7403e857310a6 0x215c02c87fb09ae 0x1f6011885500a6 0x15dc429845b012d)) (q (w 0x1f45a681bd0f7e 0x215c38e80590ff6 0x8c42a84d700a6 0x16638e885680a7) (w 0x14c03ec0e11091 0x1cfa011c02310aa 0xbe43b94053958e 0xb3c125865e812f))) (q (q (w 0x3862053c323052a 0x2b469840eb8632 0x4cc0de87a50e16 0x134c487833f1c1e) (w 0x8c4228009108e 0x1c12076c8550df6 0x2124750850b1c3e 0x8c42286d501da)) (q (w 0x3f634f8b9c81db 0x25e2cf809701d9 0x2d60d380b51091 0xfec182824d00a1) (w 0x243c750850b1392 0x2ea406240ed8daa 0x36d43d341118932 0xa840888081010e))))) (q (q (q (q (w 0x206c09688af1bda 0x44c5d78af28227 0x10f40d481b10fbe 0x167c28585570ab2) (w 0x25c39687fb10ae 0x3262095c023108a 0x4ac429813588a2 0x2152095c023108a)) (q (w 0x22f2095c12b01c2 0x15bc03b8285045a 0x1afc0d384d1046e 0xa14269822c80ef) (w 0x15ba09dc3e30d7e 0x167c09d845f09a6 0xfe455a88bc8277 0x5962cf86bf09a6))) (q (q (w 0x1f7a0c5c4d31841 0x62c08284d31042 0x4ec0b28237117a 0x22f2082c6bf0b3e) (w 0x134c0e385851c7e 0x134c0e383650d7e 0x4ee3fd83750fbe 0x1a8c07381d1097d)) (q (w 0x70c2b885f30812 0xfba0b2c6bf09a6 0x4ea102c7591bd6 0x1c7438f885302ca) (w 0x215c0958849020a 0x34ba0b2c59f012e 0x70c2b883f91d76 0x214c09d816509a6)))) (q (q (q (w 0x1afc2cf81050e3e 0x4ac424809710ae 0x2a9c75d857082cb 0x1afc26981c307f2) (w 0x8b41f1830e845b 0x211467287fb09a6 0x61c35f859f0046 0x215c095884902ca)) (q (w 0x1b9c42a4097812e 0x4ae01188450012 0x211404b8de5108d 0x19c445e40978046) (w 0x178431c8c0d0e3e 0x2114004884701b6 0x59600b88550046 0x4f40d284ed0151))) (q (q (w 0x2cc409987c3037a 0x206c487833f1c1e 0x1b0c37d85e10b02 0x2442384d301b6) (w 0x5c42a8023108a 0x2122054c097109a 0x210442780a901da 0x194401188450b06)) (q (w 0x142c0d885588153 0x44a076c023108a 0x24e42ab8847087a 0x15640d481af0ff6) (w 0x1f7c01188450a16 0x5941d3884901da 0x21340548857121a 0x4b418540a9812e)))))) (q (q (q (q (q (w 0x215c36585711966 0x2bcc269881b12a2 0x4d442481c715b6 0x5c42a80a910a6) (w 0x8c4228097109a 0x1fec1a988bc81db 0x36a40998ce50016 0x38fc3618023108a)) (q (w 0x20fa005c1c709a6 0x4d4424800b01da 0x2b6c579884510a6 0x213400b88550152) (w 0x8d2076c023012e 0xf041dd84850626 0x1e945ce813d022e 0xb644a88857024e))) (q (q (w 0x134c36185811036 0x8c00b885515e6 0x35fc38541138386 0x1a640998d21067e) (w 0x70c089883f1b52 0x115433187fb0c12 0x3b43ef8e6306ea 0x4d44248adb15e6)) (q (w 0x5c42a80a910a6 0x8c4228097109a 0x2a612089ac812f 0x2064316804b1959) (w 0x11cc00488490af2 0x211400b8855108e 0x383c4a6404b8046 0x271462140ed90ae)))) (q (q (q (w 0x157432e83670c12 0x214c56d8451198e 0x20640c380ed0c72 0x211428580170b02) (w 0x36a2089c6250046 0x211408981359032 0x4d442241138046 0x2c7c42b41358046)) (q (w 0x2822116c9c90de2 0x5541c1885315b6 0x61c11686090b26 0x4d4756827d1032) (w 0x44c2df85c1074e 0x142c00b86c30b02 0x394209ac023108a 0x34ac26d415588a2))) (q (q (w 0x210442784b10486 0x2b6c30484ad012e 0x5c011884510a6 0x215c07e8c92845b) (w 0x84c42486c3045a 0x90c317865281fb 0x2b7c2a2422d8962 0x36a469581e5045a)) (q (w 0x213c4298adb01fa 0x5c25680971082 0x33c409a8023108a 0x16042df83a70b82) (w 0x8f207ec6090d86 0x1b0c2c0820d1386 0x8b63508356841b 0x8b435484f70a69))))) (q (q (q (q (w 0x834109827d04fe 0x272424285190ff6 0x186c30c8857117a 0x206c30480fd02ca) (w 0x4d44248023108a 0x17042df83bb19e2 0x2fa07ec6c30b02 0xf2c1e7845500c6)) (q (w 0x9e413f885315b6 0x33c400b821317e2 0x2fe2df83a70b82 0x287405f84d30271) (w 0xe0c208803d1622 0x8c07e85930b2a 0x160467881351092 0x134c5d2403d8d86))) (q (q (w 0x1a4409a8849017f 0x26e442b40fd807a 0x20fc109827d0e32 0xf4346818701fa) (w 0x160467885c103f6 0x27d4424403d8d86 0x165207ec691026a 0x1b2c081833b04b2)) (q (w 0x215c31c84d30386 0x4d442485811036 0x33943fd80fd007a 0xeda09cc023108a) (w 0x1024336864d0456 0x70c2b885730862 0x1fec09c86fb09a6 0x8c422858119ca)))) (q (q (q (w 0x3f401e81351092 0x189437d80ec8273 0x59609c8da9007a 0x8362b883831bf1) (w 0xe9c0f781c70b32 0x2f5c08a86cb0fbe 0x18e44298adb09a6 0x4e46d4816510ae)) (q (w 0x212401e862501fa 0x1b0c2c0881b026a 0x29ac730403d802e 0x206c26981c70d96) (w 0x3f601e85e10d86 0x4c6034813111fd 0x8f40ce84870f4e 0x119c2028313066a))) (q (q (w 0x4d630488571036 0x121c25e8a630f4d 0x166c0f5823d033a 0x2124228865d0c12) (w 0x18945eb87df01fa 0x16dc42b864510a6 0x160436185cb0b6a 0xf42f0881b0d96)) (q (w 0xe0c63e83da8273 0x331c14584510272 0x2f5c3ef80fd1092 0x172c2f088530b6a) (w 0x4e63128023007a 0x1bc2cd84110189 0x1824145813903de 0x114432e8cc7026a))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c3ef80fd1092 0x190c42980230c4a 0x16d42db88570c8a 0x1b0c01e85cb0bc2) (w 0x70452541358b02 0x212422881350352 0x16d45eb87df01fa 0x172c2f088530c4a)) (q (w 0x3f60118845007a 0x114401182e71089 0x4d601e85e110a6 0x1fec1ae83e70ce5) (w 0x15343a38135035e 0x17840dd88571036 0x30e209ac017007a 0x134c365810900de))) (q (q (w 0x206c0dd81351092 0x22a2084c03d0bc2 0x4d600b854d0f0a 0x15c41dd831308d5) (w 0x134c3d281bd0d96 0x198c30481351092 0x4243ef8e6308aa 0x214c2c0881b01fa)) (q (w 0x215c01e85cb0bc2 0x61a07ec01703e2 0x3f600b80fd03e2 0xd6c140400b8016) (w 0x1784099800b0e52 0x5c01e885701fa 0x2fc34f83bc8017 0x2f5c31281351092)))) (q (q (q (w 0x215c07e800b0fbe 0xf42e585e110a6 0x2f5c37f82be8017 0x1b2a05fc8410fbe) (w 0x4cc26981c70966 0x25c40d80bf0d86 0x178442985cb0b3e 0x2fe6d4800b007a)) (q (w 0x211405f89ed1091 0x2fe6d4800b0046 0x1dfc5a4818b1091 0x1c8c6d8831d1a1e) (w 0x79436a85ad1002 0x25c420884f1c1e 0x211401e85e110a6 0x5c00586fb0046))) (q (q (w 0x552005c0bf107e 0x189c420885519b6 0x14e429f80e1109a 0x19741238776807b) (w 0x151c22587b50cc2 0x12b4420884f126a 0x1f7a05fc6270baa 0x3f621e84551802)) (q (w 0x197412383610409 0x13a438180fd0cc2 0x210442780bf07b2 0xf442486270baa) (w 0x2114005884d012e 0x4c06940bf8046 0x111416f818702b2 0x80c39885930eba))))) (q (q (q (q (w 0x1c0c30482290ef6 0x15ec32e8247008a 0xe34342867d0d06 0x6342d783d10706) (w 0x108c5b78afd0882 0x213c2f980bf07ba 0x25c01188451082 0x213431385d50ca2)) (q (w 0x35436640bf8016 0x383a069c6bb09a2 0x1bec111833f0f22 0x21342ea84230c4e) (w 0x3af206ac6bb09a2 0x6fc27085711c7e 0x1ed442484ad0a8e 0x19743ef82470eee))) (q (q (w 0x13444278bd70cc2 0x3545eb80b31092 0xf442480bf09a2 0x213431385d5012e) (w 0x247c426403d8016 0xa3c66340b38686 0x181a05fc6270baa 0x213206ac0f91942)) (q (w 0x189c06a40bf817e 0x212442685d501fa 0x2c059803d017e 0x18cc1a4894c807b) (w 0x2fe005884d0167 0x3561c284490795 0x9439b8cfb134d 0x339c1e9847702ea)))) (q (q (q (w 0x2ca41c2844913fa 0x27241d8824d07be 0x14fc2858ea10fb2 0x3f636a85d70a72) (w 0x11dc1e983b11acd 0x126c24a85c30962 0x175c4e483ff0c2e 0x16bc64183d08213)) (q (w 0x29c4211841f10a2 0x42428a84e31bd6 0x1ddc3bd87cb0ede 0x175c18e832b093e) (w 0x7ec58d41098daa 0x1bfc70785af031e 0x1bec1c7892b067e 0x10a46ae41358daa))) (q (q (w 0x4d209ccb291ab2 0x24d42118b6f0926 0x644c485150272 0x2fc07e81091a7a) (w 0x214c05a88550bae 0x2114420884f007a 0x12b404b85830046 0x181a01ec00b109a)) (q (w 0x271a05acaef04ce 0x3f627e80bf8a12 0x92c1e386511651 0x283c6cc80190be6) (w 0x213c19388191b56 0x38428585831082 0x19ca09ac023108a 0x343c0db8d5904ca)))))) (q (q (q (q (q (w 0x646958ca301c6 0x213c4e384e909ce 0x2bb442b88411036 0x4e601188450a16) (w 0x11dc1d88025134d 0x35418383d30936 0xf641c283c70892 0xf9c02b40d58a16)) (q (w 0x6a40d787fb025a 0x194422887290aba 0x1f7c09a80d50272 0x142c42a85d711f6) (w 0x160c420881b01c2 0x2c42684ad012e 0x21142a6803d10ae 0x337c17140578046))) (q (q (w 0x1bd4193836312ca 0x19f4640838d008a 0x16a45b783d10d0a 0x175c2ae81af0b5e) (w 0x10fc070850b10aa 0x211402b84290846 0x2c42680970046 0x41438f85f280af)) (q (w 0xc9c30481870b26 0x15c42486f50de2 0x2134364803d10ae 0x17cc56c41358016) (w 0x215c082871f10a6 0x107c02b8849007a 0x10a42d4857b0d92 0x25c5b783830846)))) (q (q (q (w 0x4e6005884d0bae 0x124c09c89d3030d 0x19f42bd8383026a 0x175c2d48b6f0d0a) (w 0x8c422800b109a 0x4e604b84230852 0x215c005871d00ed 0x1de02b8849007a)) (q (w 0x215c02b81051091 0x416005884d007a 0x3344d381271589 0x165c2bd81ef0d12) (w 0xe0c1c68609026a 0x139c59d8d2b17b6 0x151423a84e309d2 0x17cc09d81e502de))) (q (q (w 0x4e4082871f10a6 0x15c424807710aa 0x12b4005803d10ae 0x8c4228841109e) (w 0x167c5d7400b812e 0x2f5201ec02315e6 0x182464d8aa11bd2 0x1af46d48593107e)) (q (w 0x61c01e884d0b02 0x31a440c8383005a 0x28fc28585790c5a 0x2bcc00485cb1092) (w 0x2c42380971082 0x211a01ec023108a 0x215407088490256 0x2112005c00b007a))))) (q (q (q (q (w 0xf63fd8023177a 0x21140d382fd108d 0xbcc42340578046 0x8e411b812b117a) (w 0xf442b86b70e3a 0x5c3fd84dd00ae 0x5c1f680d2807b 0x1de00b820e80af)) (q (w 0xf8c03b8c230a3d 0x13ec011832d0a66 0x15a402b80170ff6 0x1b9c42340778ac6) (w 0x1de011884500ee 0x1dc2f588610cc9 0x2114355803d0ac6 0x1fec2a6800b0046))) (q (q (w 0x21140eb87fa807b 0x1de00584fb0046 0x18242cd81ef06fd 0x1be41c186a309ea) (w 0x49c508892f037a 0x134c687898910ae 0x33940c3807701c6 0x1fec00584fb1036)) (q (w 0xf442a8009108e 0x42201ec023108a 0x26ec42682650c4e 0x1e9409683bb086e) (w 0x36a441f80ed12a2 0x21044278989064e 0x13ec2c18023108a 0x213203bc6fb0016)))) (q (q (q (w 0x215400b81a70da2 0x14a429088bd00ee 0x1de01e81c30016 0x2114004807b10a9) (w 0x7bc2cb407b8046 0x81459d83270706 0x18ac304861119b6 0x1f7c7318bd7025e)) (q (w 0x13ec5768841109e 0x8c42281e50016 0x8540f78124812f 0x2840f88aa71d96) (w 0x1b3c31b81330072 0x206c42685f3012e 0x49c3d38bb50836 0x214c42a85651832))) (q (q (w 0xbcc38e871f15b6 0x2c2948521117a 0x1dc42b81c309a6 0x25e01e807b108e) (w 0x1724141827f0875 0xeec76186430d32 0x1c7c2b280970b02 0x215c35f82f30e3a)) (q (w 0x211c26980771832 0x148445e81c300f6 0xf6005803d0a52 0x35f43bf86331299) (w 0x269402484aa80ef 0xabc62c8788812f 0x632050c327099a 0x10fc30b8557051e))))))) (q (q (q (q (q (q (w 0x1db439a87790f96 0x36ac2e581e30ece 0x1b6440c8d99078e 0x160c750867f0dae) (w 0x34e26680f1064e 0x34c076c68118b1 0x213c069c3271d42 0x13ec01188451082)) (q (w 0x41601e88490016 0x7ac030893317a1 0x166c2e5872903de 0xe0c30485930eae) (w 0x262462186f910ae 0x23ec3ef81c1030e 0x13ec42280e110aa 0xf4005852f1092))) (q (q (w 0x42608285810046 0x2f4403480990c45 0x166c0f781eb0f4e 0x198c155812d0c12) (w 0x1144579855d06ce 0x199c4298adb0e52 0x23ec3ef81c1030e 0x212427d80e110aa)) (q (w 0x8c01e800b0a5e 0x4240828da90b02 0x13cc15c87a680d3 0x14b40f78a2f19e2) (w 0x178431d85990226 0x2c333884900d2 0x4140c3803d0046 0x10342b641138b02)))) (q (q (q (w 0x12a092c52f0822 0x178436186bd147e 0xc5c09280690226 0x1f7c0e083e70212) (w 0x212427d810511f6 0x8c01e800b0a5e 0x24ac06a8b288097 0x159c4a7853916b2)) (q (w 0x383c41f86d51392 0x213c35f86c710ae 0x2c27d85831082 0x38442a8af3108a) (w 0x1a6011803d1092 0x35403b870d00a1 0x26244e485671946 0x442028caed0daa))) (q (q (w 0x22f420382ab0576 0x70440d84f3030a 0x8c070885515e6 0xf9c40d801110a6) (w 0x13ec47d87df0382 0x104c20685928023 0x17cc142869d1d82 0x215c00886510e52)) (q (w 0x21345d7806900a2 0x160c420884f0096 0x2c333852f09f6 0x8c4228105030e) (w 0xf442480e110aa 0xc7c3d983908017 0x182c36a88011142 0x8c4228841109e))))) (q (q (q (q (w 0x46005884b0bb6 0x2dbc01ecb5300cd 0x4c39787a30e82 0xd9c330404b81d2) (w 0xddc55f842516ca 0x12c2ed84510796 0x11c30685db1596 0x12e2ed84510796)) (q (w 0x212a028c0f1058d 0x1642033c00b0c16 0x212c011884502a6 0x2dfc08a40698016) (w 0x134c2b88da9087a 0x194436485f50386 0x213400888570d7e 0x19c10884fb1d6e))) (q (q (w 0x176c011884502a6 0x46034800b1096 0x211400885bd1091 0x46005884b0046) (w 0x1f7c16286b900b1 0x5c426884b159a 0x1f400888550016 0x13c2008c01110aa)) (q (w 0x7843b3877916de 0x126c2fb832b0056 0x142c6f08c4316e6 0x38442a8e2b1596) (w 0x212c0a98841109e 0x16601188450016 0x212c0118b731089 0x174441b40678016)))) (q (q (q (w 0x1a6005884b1c56 0x1c840dc86eb0ded 0x134402b801110a6 0x2afa02bc0591092) (w 0x12445074077864e 0x1f4586849480fb 0xb3406ac2cb00fb 0x3445cc407780ee)) (q (w 0xf843b68b87004e 0x2bc40ea80771aa2 0x15f402b885507d2 0x54c4228841109e) (w 0x2124005884b0046 0x15e033806900b2 0x401383b91731 0x1df43b68799170e))) (q (q (w 0x1a0c5e2847507c2 0xf4c20e8b9881a3 0x1141728964820b 0x7843b3872b0086) (w 0x92c0688105004e 0x1a0c23b8bc50b16 0x2114420884f0d0e 0x212c0118153095a)) (q (w 0x5c42a80670016 0x3460348057109a 0x1d3c07980cd1619 0x5bc2c58b870ed6) (w 0x2f1c0158153092a 0x2114034800b1096 0x20ec07940cd8046 0x1cd43a78965068a)))))) (q (q (q (q (q (w 0x22840f087670ed6 0x1a1433e85870c06 0xac0b7884f019a 0x2c42580d1178e) (w 0x3ca066c023108a 0x1d343cd83b9000e 0x2c41b740f3937a 0x41dc40af815e)) (q (w 0x115c0578b9901e6 0x1df43cd87ad093a 0x3272057cd51137a 0x248438a85c905da) (w 0x8c442b871f0c72 0x215a058c6c3074e 0x110c15b87df133e 0x1c6c05780b11962))) (q (q (w 0x13ec066858f0af6 0x213c0688bc7092a 0x12b40b788451082 0x2c425802302a6) (w 0x164424801110a6 0x213400b885500ce 0x2afa008c06900ae 0xc9c58787f901aa)) (q (w 0x212c0118153108a 0x4600880690016 0x15e008807b108d 0x38442a8e2b15e5) (w 0x2c00880571092 0x146450840118046 0x54c00887fb1a1e 0x8c422800b1096)))) (q (q (q (w 0x4659088e48017 0xabc00380c91cf9 0xb7c23d8a888047 0x15e16c800506e6) (w 0x1e1c0d586570535 0xda456388351cb6 0x34e402b857f06d6 0x145bc86df075a)) (q (w 0x25b4005405985b2 0x1a617b800a80cf 0xb64033407b910e 0x2be19f878080cf) (w 0x32ba058c8af1159 0x302c6bc8d5d0692 0x1b54400862716b2 0x1e8c3d580b8819b))) (q (q (w 0x18c42a184268173 0x7a400540d1856e 0x1ac46b5800a81ab 0x17b400540e18b02) (w 0x41651186f481e7 0x2bb451c8cff1b31 0x8240054109864e 0x44e188800a8223)) (q (w 0xf4c1e5802500b5 0x4561a382be80b7 0x422095c50b10ed 0xabc62c89a5068a) (w 0x167c28583d48213 0x4d651088768267 0x4e62e08dd10b89 0x21e2092c1250321))))) (q (q (q (q (w 0x4ee43d88770012 0x54e00a839d1741 0x2a0acc1c3022d 0x1154435407580ea) (w 0x5d62f4800a82cb 0x39120c2ceb310f1 0x2bbc597418b8376 0x1e841f0807f093e)) (q (w 0x1b540d8844f0076 0x1b6036800a8077 0x2a03fc20b0015 0x26cc461418d8346) (w 0x63e4c48a0f11da 0x230c45f8a87198d 0x676103800a8323 0x68e67389c70ab1))) (q (q (w 0x297c15d8bb10579 0x23b4637887c834f 0xbfc00541bf91aa 0x2424744806083af) (w 0x416082888c83c3 0x26920f4c3271a01 0x256c52941eb8ebe 0x2646ea41ef8e22)) (q (w 0x8161a48db083e3 0x25c103c02b1d35 0x177c47a42098956 0xe7c3f3420b8baa) (w 0x84e202803e841f 0x1db46208e4d1049 0x236c2e387a10eb2 0x142455e83cb008e)))) (q (q (q (w 0xa5432e826b09fa 0xf7a10ac4510cc6 0xdea114c403012e 0x894005422d801a) (w 0x8be079811e844b 0x3aba118c01910d1 0x1afc6b9423586ee 0x8e637286e8846f)) (q (w 0x1b3a121c5ff0619 0x1c7c661424b8382 0x3061f180c0849b 0xfe2037c06f0c7d) (w 0x17e46ac424f8d7e 0x96600b8b1684a3 0x2ca2108c5dd0421 0x176c506425d8bf2))) (q (q (w 0x2d613580b484cb 0x4e200bc0170e8d 0x142c20741398d7a 0x9a636a8dbe84cf) (w 0x2f62068c3b301a1 0x175c1c4426b8c1e 0x9f6151800a84f3 0x2a141c2a50015)) (q (w 0x179400541e783ce 0xa26154800a850b 0x2a149c29f0015 0x86c0054297853a) (w 0x1ce039800a8437 0x2a038c0710015 0x7b4005406b80d6 0x86610c800a83db)))))))) (q (q (q (q (q (w 0x1662005c1890015 0x20640c3c187031a 0x20f20c4c381045a 0x16640c6c60903b2) (w 0x6243de86b114ee 0x8bc0c383eb07e2 0x1f5a0c3c381045a 0x61e1be81870f4a)) (q (w 0x33220c4c1110b89 0xf941c587cd0eb6 0x1eec2ee83eb07e2 0x2a9c5a0422f830e) (w 0x33240d6802116d6 0xdf411787bd0f9a 0xfac1f883e506fe 0xe2c3ad422f830e))) (q (q (w 0x133c26987bd1992 0xfac1f883e5045e 0x18c0c387bb0bba 0x8ee319823a845f) (w 0xa6e07986b10b31 0x1f7411780590f89 0x26a40fd822500ea 0xa4468989ad03be)) (q (w 0x1eec2be85cf111a 0x1ec41b8848d0536 0x47c0068381045a 0x1f3c00582af064e) (w 0x8be0eb88ad00d2 0x1eec1c580770b11 0x1843e28187135a 0x1ef42eb82af064e)))) (q (q (q (w 0x75c3e788ad045e 0x8be00680690016 0x1d4667843d034d 0x36a43e7816f0fb6) (w 0x1dea0d3c8fb192e 0x32428987310642 0x22340ef81dd040e 0x5b40ea429d935a)) (q (w 0x1f1436b84cf0eb2 0xdc4544868915d6 0x175c2be83870f62 0x283c2898e5a853f) (w 0xa7414f42a1819e 0x38c0ee87b106e2 0x22344d681df0542 0x175c2be82af0522))) (q (q (w 0x20cc0fe41df891a 0x1a43e7832703be 0x7f62be87d70bae 0x9ec29881a70f89) (w 0x47c0fe81010602 0xfc41f2837f045a 0x4063eb85d707d6 0x3cc14d818d0b25)) (q (w 0xe04116811f0d62 0x40468f87d4831b 0x69e1be8381023e 0x12a43e284fb1a7d) (w 0x7f6116868b0d86 0x1894633882b0f89 0xdfc1c081fd0b7e 0x7d411741fd86fa))))) (q (q (q (w 0x47c327822b0526 0x276a0fac7d507d6 0x41c0fe81f50e4a 0x69c3e081ad0042) (w 0x6343dd86c9023e 0xfac2a683e508d2 0x1f3a0fac7dd08a6 0xc9c0ef822b80d2)) (q (w 0x4043e086d50476 0x17742a687d50afa 0x3b42080c18d0f76 0x7f421e80c504c2) (w 0x314401081070382 0x7d43e0828900ea 0x47c0808175034e 0x15340c687bb0d92))) (q (q (w 0x1e2c58c87d48203 0x344c071871f00b2 0xabc615877115ae 0x8b408f87b10a0a) (w 0x8ac19885dd091a 0x17744a487cd0f8a 0x1f5c26c82330042 0xfc41f5822d0202)) (q (w 0x6343dd800d07ca 0x1e941a540218016 0xb344f441018fae 0xe2c28585f71886) (w 0x61e0c387bb0bba 0x340c38e0b0f89 0x63601087bd0016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,123703179010133),(5,52),(6,163),(8,125351507066965),(9,14647097636781151133702),(10,119860593524869),(11,9408920472359827931326),(12,6376087612),(13,119860593524871),(14,50583239565331),(15,119860593524883),(16,959346993972412537),(17,32040297603305829394718739),(20,436885451765448733),(24,515045625780947561594479673489),(25,517520899773209454755183632437),(26,135254427492565),(28,15436669071),(29,4685950429614276362257),(30,9740317771760148725764),(37,153825742729892266158813727112644022837252),(39,1026938370905677910),(40,55531041890309),(41,2028456381881566388715296712441862),(42,14362927247),(43,2150190459931630967371980058451972),(44,9683608126280673865153830964113233587356234326020),(45,123616502338688522714783762),(46,896320790189949063),(47,1148550411634647175),(48,66527433515093),(50,5010290027186555892559742743249000),(51,1499256),(52,183),(53,9731907719),(54,1122439),(55,882795697455374469),(56,9731907717),(57,1122437),(58,1187977),(59,4021845118364854689829),(61,16643981366),(62,269901457077410939608659959829),(63,15503515783),(71,71334740861516989099909253),(73,544753163228583965060530044981),(74,1148550411231813822),(75,34088551882759),(80,32040223982980865462820917),(81,837764099563708551),(83,4169459613795531243565),(84,270246217769164845),(86,68010194893606654997430422),(87,860257354125074502),(88,9150575938798615560312),(89,8523669551),(90,572014334193311791),(91,67),(92,1248986028123281797710471682032414700171968528),(95,20937491109219495116379289342525947970),(96,8892371100950639321293),(102,38387564214363876674428994),(104,69825901289551),(105,69214914319580893771481141),(106,15369347237),(107,1040450275608510599),(108,7584096285),(109,1085494519158989007),(110,1013428677843779720),(111,65289927079802283383455878),(112,1085494519158972589),(115,1148536666665402503),(117,3959857172),(118,67626139557933),(119,382838957366747165),(121,16175145189),(123,123709353992325),(124,4686022496006152257583),(126,2555846082668395399946444628148290),(127,3557138464),(128,36225763266067890398703890966978175072),(130,604180029024783562522459824181),(132,3911160154170388291622),(134,14295408692),(135,2474706541639984282934696663859250),(136,15503646887),(137,1148550411634614434),(138,572013232198705205),(139,571996308160118705792941793333),(143,131951194325124),(146,554661217937153868244043595916),(147,140202833797267),(149,954863183070994486),(151,544997684566949905),(152,968382782677065863),(153,1040448070208987229),(154,7822239228153448603702),(155,135254427492499),(156,77077581330138584218648710),(157,7896161326732369723446),(158,1040450275608117380),(160,73752887734225868176916612),(161,67077793030189),(164,1153061707843330238),(169,72846340952475784269037701),(170,544997684701659233),(171,1769964133459124242),(172,69823768085951990453215285),(173,5719867316400044381368080398434316),(178,62129655578641),(182,65289853238753650522161189),(185,123708950937735),(186,16175145191),(188,418865005472260125),(189,51131451678741),(190,1148514122985586833),(191,5718905027003175641100),(192,571990141984759834),(193,614083548195143307569361199157),(194,14362001462),(195,4361119201488574342245123155992629),(196,9076843046387410583735),(197,113812205387921),(198,5387052824449145151585),(199,1144039663905505340),(200,628946083992607151607748657200),(206,15503581351),(209,20937491109218588311316098979652452384),(214,6509797393),(223,76775202269732942950096981),(228,32040223829836485148057604),(229,1324114368627269638),(230,56630687997974),(231,1153045214162165920),(232,126457864577158),(233,9408807865323961450646),(234,468430992672677956),(235,249),(240,9372063008604333727829),(241,1315106069726666756),(242,7583998029),(243,11611185285),(244,9999671349),(245,2150187988283678258524364139307057),(246,15369281669),(247,5192928283521803781967651052036128),(248,74959193791883820064079992),(251,1080990918659203204),(252,12684853301),(255,345767763420896643920314199892274473918470),(257,32038674285319895036256262),(258,69827176570927),(259,3099219652964123844614),(260,25389729855899471700000789),(261,136354877808745),(262,68010194893601155425566790),(263,69218973125734253294821436),(264,544994935318478933),(265,63173937978606307440132229),(266,18777536203173855064069891465562046517),(267,1035927981531652230),(268,1368229),(269,1450151),(270,68010158000122906966990998),(271,2150183032292170018338127460139029),(272,232759024621528839717965176836),(273,4685981958661636407358),(274,1044931881714614408),(275,2576145826152753955805151369797664),(276,262471096795574584281116631093),(280,53332421345312),(281,123709353918621),(282,262474421894980846719814647812),(283,140202162667718),(284,120960977658043),(286,102266259734690),(289,876597),(292,1315106070867517444),(293,972863841242325125),(294,9408924968811891384480),(295,1148544363917959383),(296,33853944789819433645621292),(297,131956026753228),(298,9445818464106941382829),(300,1148555359436931262),(301,73753330478608783041462468),(302,277331515718263861816842534956),(306,62129185660988),(307,277330608765622217464292589584),(308,8523317295),(309,11953999126450703745073),(310,17614360195764928077464281604348329988),(311,30239925592079),(313,86321998774414),(315,38387453335714109019439118),(316,38387859384786503334289452),(318,11879686289),(320,77380661375795979873607830),(321,16174686381),(322,15638257893),(323,131957436235919),(324,16174686353),(328,3837386691972967055367),(329,16174686383),(331,11879702673),(342,69821203193877),(351,572013232198762549),(352,490925348289355796),(353,74357940935334443680751763),(356,468430990793498671),(363,66497266479428222669914165),(366,4685896383670572982327),(371,53332018855968),(372,1080987620459790493),(373,4868323061667661521313334088073349),(375,97926828761958441661038596),(376,120409275211926),(389,1148538315999994006),(397,2292174755704676234238832385720349),(404,32039153918684608174850087),(409,8301998720048258031644),(411,100062739447861),(412,7896161312436369399858),(413,72544293924448578298871861),(421,68010121097625910757654649),(424,6752283039184582787217),(426,140200551743650),(427,1126023616599310493),(431,8486515701484524347494),(442,7583539217),(444,20273019115432268041168146584536784942),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(451,57181383442509),(455,69822545502228),(457,594281345004011761899538546821),(458,72845344589573133771571336),(459,116558702321757),(462,1031444175261311109),(464,117112150016204),(466,66498890031626630512935044),(474,572010483016982557),(479,68010194695420780783697973),(481,8188166197),(482,126457663250566),(484,4949482416688577880360226479358100),(491,932349588215693462),(496,15053020595190753755202),(498,923326993851793540),(501,932334193106534532),(504,986377388634980484),(505,9445746396066469290144),(507,11953940565911451246596),(509,67076719624269),(513,3173222820734921252885),(520,14228693133),(522,1013428677172789389),(523,69825498636335),(533,1842030525603495980),(550,508960089911697440),(566,110621398517234025747955790),(567,1071984270166769830),(574,62129185718357),(581,67073766473773),(590,98531291680774055686422596),(593,990910679573102740),(597,34088551882774),(600,69825968316486),(602,4169432591650964299855),(608,118761685827734),(610,262472608247911428357827690528),(614,6174449684),(626,7932924204995788906641),(631,314468810054886610900305330238),(634,972895727750643847),(640,572010485097168925),(642,69822679785501),(646,14831943733),(648,53331481591837),(651,508963939275997220),(654,2150173130585465956269840052797468),(658,95043827664779391332100698072559374079113342229004332),(676,17047003262),(677,1148536114761842854),(708,32644834507272614939369522),(715,1062977070777794724),(718,247607957346947703477347958790),(721,8560320621249170939924),(722,136349576364152),(723,74357830281905344559308966),(728,17114521813),(732,9445746394416933372111),(733,436896996302168093),(734,62129185759317),(742,77379554481079015601078406),(753,9003024536647970824339),(755,4169432590550647144501),(759,135255031472341),(760,14610325736477352624144),(766,46733271146501),(768,6107603004),(769,8188108845),(782,67625804152854),(784,131957301805228),(795,936835043887792261),(798,9150598491985956544632),(803,8818584112558756855958),(805,1080995317645164718),(821,53332153065504),(823,1013427024684040328),(824,77380144857964065217847501),(843,140203706310846),(850,2211045118801780238390740793073710),(854,1013414380300296334),(855,1751958533391704108),(857,9408924968811823866001),(858,1031445275444158597),(879,468430991934283783),(885,1153054010859167901),(886,29319845731931171890626592),(894,9150598490336890331256),(903,9150598488138068492316),(906,140754603065534),(907,131401304367238),(919,1769950938648330244),(920,1787965337157812228),(921,262471096832436540633604595741),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,1842008532686258180),(926,32040223852359431087235076),(927,247607957420766206619247853574),(930,3318025),(935,3318037),(936,3350805),(938,69822679760918),(939,9003096605238333579460),(940,262470492037476332793191841836),(945,468430990793367584),(946,5030641768989042606747434027090053),(948,3252517),(952,32040260853936719080628262),(954,3350823),(957,1783483730447679532),(959,1819512527466643500),(961,33853833920188962826453008),(966,38085074311363111413989420),(969,4685860351023115575332),(970,8080633258976881049740),(973,3252551),(975,14794766178158820032578),(976,14942340130748496445506),(977,14610298737421724516418),(978,15101255878),(980,16108069005),(983,3318111),(987,1819512527668027438),(988,1130524467044843668),(989,1026900988382969956),(990,954843394345042004),(992,1143994578694602878),(994,963850593599782998),(999,819735405523927094),(1001,9039850438361158418579),(1002,1035908187637710950),(1005,10804756496),(1008,1153061707843231934),(1011,69218973125751846554730556),(1016,53332018634781),(1017,131951059804241),(1032,131948576833633),(1036,1044961014141591605),(1038,2150158270771006118244576951386156),(1041,65289853238760249941073980),(1043,1117012568181407864),(1044,2211045119104011747347490360803356),(1047,279806488954918483400961171522),(1048,73752777022235678772707524),(1049,61026586763311),(1050,14647106643980540108804),(1054,7248191524),(1057,122106193731505509573689376),(1064,69827176546359),(1070,8560329707622524969126),(1071,2292174756308474957667905302732804),(1073,7896165812187706089525),(1075,2150158270771006118242927549612052),(1078,267427088340627182875866153004),(1079,12818227232),(1081,14430150839),(1089,29140078297108),(1094,32989040254996),(1095,1148518522240155798),(1096,262473816140686350512724017158),(1098,29140279623709),(1099,8560320682279045922876),(1102,62129387118609),(1103,9408924972660719100111),(1104,884795),(1105,7674638256168252833927),(1108,62128917037073),(1110,1116972980930379896),(1111,14765236371),(1149,6510313489),(1153,986376289391894672),(1157,56631157776466),(1158,1148550411634647238),(1159,8523595838),(1160,9408924972111030304974),(1162,62129185398829),(1163,1148550411231862941),(1165,113260906021007),(1166,1071984270166614182),(1173,8187789357),(1174,1148536666665402518),(1183,138003206561927),(1185,468430991934496847),(1190,8523726910),(1193,28412966872730374338822148),(1196,30240126828564),(1200,62129185718332),(1201,38387527320874627260465212),(1203,10469425180),(1204,62129789771856),(1205,876598),(1208,1148555360443285615),(1216,9150598491986426708088),(1217,67076719288349),(1218,8302025743848468701344),(1220,8523579452),(1221,69822679744544),(1222,69822679760934),(1223,140204243271867),(1225,116558702215229),(1226,108308070047804),(1228,62128917299232),(1233,108308875313222),(1234,34088551882790),(1236,17614360195764021198591594200123359236),(1238,32989040255012),(1241,55531511914578),(1243,108308070047826),(1244,69822679785510),(1246,14610298739071461736514),(1247,2555860939762476901350322098241602),(1252,8523710556),(1253,3959857188),(1256,1080989267109191734),(1258,3691421716),(1259,62128917282848),(1260,4161183776),(1262,1148555905367113890),(1263,3557163040),(1267,30240126844950),(1269,114905475416096),(1270,69825498619957),(1277,1026920776303419446),(1281,67623992074260),(1282,75566940623001156505264275),(1285,62128917225504),(1287,6174695484),(1288,50583239688252),(1289,53331683287072),(1291,73753035317191154129543332),(1300,8560320698775009263749),(1303,74357719601440902302318798),(1305,12818284576),(1306,6715263423303052083232),(1308,50581561843732),(1309,29140413816852),(1312,468427692728123400),(1313,9371765741894151356558),(1314,720662262109593742),(1318,6510190624),(1320,47834460495901),(1323,46732801359901),(1326,4058752127208035762198),(1332,9371648620262064889941),(1335,56631627538470),(1336,314470321470415540720478142508),(1338,8892344050210917433480),(1339,71335183677961896652873934),(1340,9445818456959042052256),(1342,67077793423420),(1344,50582702825532),(1345,56631157776406),(1346,1148541614467752086),(1347,8855473099851636269140),(1348,56630687973398),(1350,8855464076159304409142),(1352,986392782737481870),(1354,508963937061052424),(1355,7637744768020833730696),(1356,1144039658134380649),(1357,14905446627756126642193),(1358,62870636617056572025143429),(1359,986392782737481878),(1361,1026920778719633462),(1365,77380661402831871288901794),(1367,1013428677172764817),(1368,9445881518895878471842),(1374,508963939007627272),(1379,47832917008403),(1383,572010485097603104),(1390,10134519862),(1392,46732935602205),(1399,69827176046639),(1403,69822679785494),(1404,855786744276295822),(1405,468430992672219143),(1406,468430992672809039),(1407,77077913376038260135559344),(1409,17046528094),(1410,8523595835),(1411,3691421732),(1413,8523309088),(1415,486445941139210300),(1420,1153061709118578919),(1422,118761685434439),(1425,69826370822199),(1433,981902380337037398),(1436,2576128491365168170659189658861612),(1438,73752887684684622807072900),(1441,77380661402830224840515750),(1444,122408425186410819356295234),(1445,119688342092277903713206338),(1447,53332622876704),(1449,6510329873),(1457,792721505079361671),(1460,69823015346224),(1462,468430992874135631),(1466,51133398310982),(1468,56628540227631),(1472,7674638256168252850309),(1474,15905554492),(1476,131407076188294),(1477,77380144799408472895103136),(1479,7315234848),(1482,508963939276062780),(1486,135255031472338),(1487,57180846399558),(1490,118761685926071),(1503,9445818464107209556049),(1507,55531042127892),(1510,53332421566496),(1511,6174384160),(1512,9445881515597209272470),(1515,62129789796369),(1517,8560320621249774919701),(1519,1148550411231887568),(1525,140754603090095),(1526,1153061704084750486),(1530,66498890040635479102242964),(1531,17614218290707897049534109230584750124),(1538,3557179428),(1539,25389656068923176257732614),(1540,495453140528414807),(1542,1148550411634614491),(1545,8449622214436684669076),(1548,118761685901447),(1552,1153045214430691485),(1554,69825498636343),(1555,69218973125751839574630450),(1556,81917643235378),(1559,1153061706366836926),(1561,72845344589573134576918664),(1563,88859885128368867582066694),(1564,972895727750643848),(1565,74357424381469331744735366),(1568,15089819494550180372486),(1569,53332018757692),(1570,131956831363177),(1571,8117297061893835505812),(1572,631425288912419899384035377314),(1573,17114325164),(1576,69825498357789),(1577,67076383744045),(1580,50581092057133),(1581,391858251249369095),(1587,69826371133527),(1596,1153061709118619759),(1597,1148550411231879313),(1602,311992929976338370547801489474),(1604,1148538315932745878),(1605,47832447107091),(1607,6494042131851214160008),(1608,131956697145449),(1609,140204511649967),(1610,123155436830816),(1615,9445818456958303469725),(1616,508963937866604583),(1617,8188035117),(1618,10256777048639016419346),(1620,127008090284179),(1623,2576128491667288936085707345477676),(1627,119311306784854),(1628,1116979029250982008),(1629,30830043577577798159613956),(1631,69822679613469),(1636,1008926177124515936),(1639,3837386685927330865168),(1640,8744747577974843482260),(1644,1148550411634647206),(1650,5704687645),(1651,53332018831392),(1656,9076870068535266394247),(1660,121502813560914),(1665,51682885427219),(1672,262474118187664802384907116550),(1673,55528894382125),(1677,83020040822866),(1678,1819512527802261548),(1680,4161183792),(1681,1842030525804879918),(1689,391858251249393671),(1692,60480052568151),(1694,8523710524),(1701,572024229798355023),(1702,8302025743299115614368),(1703,1002768005627685544232784904196),(1706,69825901322327),(1709,15033172022),(1710,8523726907),(1714,7248240693),(1718,62126568210477),(1721,135254360342726),(1722,32040297616812779986280454),(1726,1819524075560099884),(1727,7600914334117495226512),(1728,34088887230481),(1734,1576329145255452749),(1740,50581561843748),(1742,463918595878346759),(1746,38387305874368003976912949),(1747,10805313564),(1748,1499188),(1749,7248511029),(1762,508963939276202037),(1763,59377654865940),(1764,7248191508),(1765,69826572492853),(1767,9150620954450769625110),(1769,631424986976148929154229993622),(1771,4685923402518148603957),(1773,16617114680373791856355710668323872786),(1775,139648111247486),(1776,55531847458869),(1777,1116971880478941276),(1779,3837386691973973835783),(1781,262471398990104467996261335084),(1782,1148520720055378070),(1783,74962293160180313788874872),(1786,10773348928149528936452),(1790,116561924366471),(1794,1117024664285020265),(1796,8855464099249048592480),(1798,66527366406229),(1808,4990069521537040652818874308878512),(1815,126459139006569),(1817,1035927977974374454),(1820,1080963974248079414),(1822,83021651173429),(1823,8302025743848468381841),(1827,508963937866588197),(1831,30240126902292),(1837,3099179116718851145732),(1839,17614238568165740544017971682778382365),(1845,56631157776435),(1848,7748474768760792842387),(1850,123314344747336098625716290),(1853,105009199374355),(1856,144297005566904261862805316873531551170626),(1860,1144040757646008425),(1862,140752589652184),(1863,468430990323638319),(1864,140202431127709),(1871,36059609722020470617676920475280834696),(1873,1108009217821417670),(1877,262471398731841019023376564228),(1879,59380540940373),(1883,486445941273698389),(1889,9408884439714182652111),(1891,14905446626106859192364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb743e786c50311 0x1f5448687c10a7a 0x172c0c687bb0bae 0x142c0c387c500c2) (w 0x2c01087bd0702 0x40408f800d06fa 0xdf41f283f107d6 0x22b2010c021001a)) (q (w 0x1e0a010c02103ae 0x64376410195de 0x8920c3c55d083e 0x35fa0c4c28301aa) (w 0x4fc447835b03a6 0x9f403880c4831b 0xa241ca41a78106 0xd74322801683bf))) (q (q (w 0x153c07c8758802f 0x7d636a850f0a7e 0x7f614182930479 0x4843b3800303c5) (w 0xc6419187390e6a 0x80416882d30f6e 0xabc170840305c6 0x1a7c01c8d728007)) (q (w 0x4b435f8dd3034a 0x11fc4184121836a 0x160414285948403 0xc8c6b6422b8d62) (w 0x23747048b94845b 0x48c010422f91aa 0x58c73841238252 0xe7c0f987e682c7)))) (q (q (q (w 0x38c501810c83e7 0x208a086c82314fa 0x28a211dc88d01c6 0x986142858103da) (w 0x88a13dca3b1011 0x28c0104223963a 0x6840d2815d02be 0x38c083827a8147)) (q (w 0x91c4ef8da884f7 0x2efa123c89304ba 0x11418183d103fa 0x180c61b862514e2) (w 0xeb436a8a6f1a72 0x2e40d582468527 0xcb469e86090526 0xb6437d8725105a))) (q (q (w 0x3446aa83e10eea 0x33446e83ad0962 0x237c03088d91126 0xa4c12e40b983ae) (w 0x14744e48ca30c12 0x12c41f087750172 0x20b416c83ad1aaa 0x1c9406880610daa)) (q (w 0x224c06688dd0df6 0x2e60eb88df11b2 0xd1c428892b04f1 0x237c36a80b910f6) (w 0x75c46f85d703ae 0x21ec44981148173 0x2e600580b900d2 0x2b1c5bc81eb0e7d))))) (q (q (q (q (w 0xd14157809706d2 0x2c1938d5b019b 0x25620f5c8d91126 0x12da016c02f005a) (w 0x2352123c4b90846 0x175c2ee88d719b2 0x2e447081d711be 0x4e43478b3c84f3)) (q (w 0xa4e010848319b2 0xf3c3cb816d07ed 0x1b7c1d6873b07a2 0x84063829311ae) (w 0x18c0368073029e 0x2e44708893044a 0x22d4157827b064e 0xac0ec827900c2))) (q (q (w 0x21ec0058b0713aa 0x75c46f84ad00d2 0x1dc46898058818f 0x3cc0ba88d511ae) (w 0x2c1c4ea802b018e 0x23640058327055e 0x9e4030806910f6 0x15a063c1d711be)) (q (w 0x29bc46b405785b6 0x53e079817511aa 0x165c20d86191991 0x2ac0498a9f137a) (w 0x5dc0d98809040e 0x3fc27d87610352 0x4243978835047e 0x46408e88d50b3a)))) (q (q (q (w 0x1dc4071802b067e 0x2c1c4ea89a513ce 0x2c10c8327055e 0x31c0fd8c8b029e) (w 0x2364449806910f6 0x36341238bf68157 0x224c681847b0032 0x236468e87af0172)) (q (w 0x1cdc2398d328033 0xb7c3a7801901ea 0x224c0ee87711a3a 0x2c1c015832711b2) (w 0x336470688d68033 0xb441b4801911aa 0x277c0d58327055e 0x1a443d87ed0516))) (q (q (w 0x86c00581d711be 0x2e447080ab0512 0x19fc68d81a0818f 0x235c063821f0916) (w 0x57c00c88d519b2 0xd5440482d106d2 0x6a40d582af160e 0x1a419389df10f6)) (q (w 0xa243f6821b0016 0x2ac145828303fa 0x2e447088d9105a 0x2c1c3c68d208033) (w 0x2ae41e86111396 0x235c088828510b9 0x1841358c09074e 0x237432a81d711be)))))) (q (q (q (q (q (w 0x1e5c05586590032 0x21ec34286110856 0x2c1c602883d1396 0x23740f580b911b2) (w 0x25c02940ab8032 0xac0f187670d5e 0x9046ad82af13aa 0x2ac19388d91126)) (q (w 0x32545e8405391aa 0xb5c09787ed0102 0x202439e823f0c22 0xac42f84fb02ee) (w 0x236415789d501c6 0x1ca40f580b911c2 0x348446a80ab064e 0x277c0d4801911ba))) (q (q (w 0x356c0eb88df00a6 0x1646ba40538016 0x2c4488771122a 0x1a0433f802f18b6) (w 0x224c53e8517045e 0x1842c181eb11b2 0x14c30585d91142 0x75c46f801911ba)) (q (w 0x64193800a8033 0x7742c640199ab6 0x6742d3402f8c2a 0x7c010405382ea) (w 0x19da00ac0150036 0xa0c33d401b83fa 0x16e200fc0f30c36 0x39c61d405988b2)))) (q (q (q (w 0x178433840ab8d7e 0x2bfc12a8c488173 0x35450b40c78c72 0x1b8c1298645047a) (w 0x1c4c0a487150d1a 0x2aa073c581001a 0x132c7518715086a 0x29e400a40ab88fe)) (q (w 0x132c084c1cf07e6 0x1b40398020825f 0x16f4069887c8293 0x1a443b88850256) (w 0x53e6ad896b016e 0x142c6f080d3118d 0x64462415f80c2 0x53e0a7800a82ef))) (q (q (w 0x6ce43b806110f1 0x4fe1ad813f0501 0xe2c02881d50469 0xabc5bc80030afa) (w 0x124c02d41d58806 0xcfc201405b81d2 0x378428580a083c7 0x20440f5c4ad0143)) (q (w 0xcfc090421b988a 0x144c1cb8209045f 0x27545bc802b10be 0x22e445f8b07064e) (w 0x311440882af0436 0x25c0ea421b829e 0x23642568121067e 0x311452b880911ae))))) (q (q (q (q (w 0x53c10d88b5055e 0xb64002815e8437 0xdba0afcc451022 0x2d4c0b288fb0d4a) (w 0x114466781b10532 0x22fc45984b516f2 0x14408815f1172 0x5dc62282af05b2)) (q (w 0x53e005814f0436 0x1a7c49f8b89097d 0x57e35f87130e2a 0x4ac0698de110f9) (w 0x61e0c3855881a7 0x2dc10dc3270a16 0x2dc03480d2846b 0x38ca069c00b12d6))) (q (q (w 0x2a7c00a424780d2 0x90c05041d383a6 0x34e005806101a6 0x172c71788190015) (w 0x38c09240d381a6 0x1044621849b062e 0x21da092c50b0706 0x2db43ac425580d2)) (q (w 0x8c41a0873d098a 0xc9c4ec80ff149a 0x2c1c01582af16f2 0x74a118c5d713aa) (w 0xa2403a833f1866 0x6bc3f488050412 0x4b411881a90362 0x1a443b8b0713aa)))) (q (q (q (w 0x8c645c888b1176 0x222c1cb8993030d 0x53c118800a830f 0x974436423181a6) (w 0x19ac3b18bcd137e 0x175c1d680ff149a 0xac2a9895284bb 0x2c1c4ea86df199e)) (q (w 0x6c40d7806910ee 0x175c44588bb04ba 0x1bec11888b30016 0x34c45c814f0ca2) (w 0x1cf46a7826c81a7 0x3fc1b583411a3a 0x892118cb07064e 0x8fc0fe823d04fe))) (q (q (w 0x1cf46f681a50292 0x100c09688af067e 0x3cc5ed8a1109f6 0x231441688d90b06) (w 0x7646728809064e 0x3aba12ec9d5160e 0x97446a838b00ee 0x275407482310352)) (q (w 0x17f4034887b160e 0x18446c8893064e 0x22d446b800b0bae 0x1ba03bc14f01a6) (w 0x8427d81ed132a 0x2abc1298c191c7e 0x3482069c1c309a6 0x22143f18299045e))))))) (q (q (q (q (q (q (w 0x93c19380d300d2 0x179c43e40d3824e 0x259c03480d3110a 0x34e6228ce5064e) (w 0x2dc11881a91871 0x53e4ea80e901c6 0x53c40681c31871 0x52406989d501c6)) (q (w 0x17f4672812709a6 0xa4475540d3864e 0x50c053867d0c52 0x217c07480030e7a) (w 0xabc58389d516f2 0x179c0f280690366 0x90c06988cf06be 0x2462283270bfa))) (q (q (w 0x94a001c00b00ee 0x228c06180890136 0x118422d82528137 0x18a440e409b8136) (w 0x2f5c1b4861104ea 0x372053c29902ca 0x1a443b888d01c6 0xc9c09384d30292)) (q (w 0x1dc001800b01a7 0x32146818eaa81bb 0x2e7c0538ccf1286 0x334015885f16ea) (w 0xabc36f888d135a 0x153437d806910ee 0x22cc1d6888b1176 0xc9c62288bf1172)))) (q (q (q (w 0xc06e80770016 0x70c0e780148007 0x1c7c269824f00b2 0xc03b87ff014f) (w 0x78c0af40dd99ca 0x2234004871f09a6 0xc9c001806901ba 0x4a438b40dd80ee)) (q (w 0xd2c1788a910d66 0x70c38f8c9f0e2a 0x100c19f8095812a 0xccc0048327111a) (w 0x1a409d412799ca 0x153406e81270253 0x37600580770006 0x2012093c09f0029))) (q (q (w 0xcfc05389931b02 0x134c63d815f0fd2 0x37403b80030e3e 0x25473d8e5a814f) (w 0x333a04ac8b302de 0x5e40d587331286 0x25438780e50462 0xc9c583888d0056)) (q (w 0x1b7c44588bb0d92 0x95400585d71166 0xc06e88b9014e 0x944ac400380ee) (w 0x960168abd004e 0x9e6f0881910f9 0x1de07582511b91 0x25640281af030d))))) (q (q (q (q (w 0x29e07f855118b1 0x1e3206ec6131b55 0x50e07582d11d1e 0xabc10f80a70441) (w 0x29e4ea8b070056 0x53e5088383112d 0x12e02582150421 0x21f44fd8051157a)) (q (w 0x14440888510f6 0x57e351823680a3 0x172c142801103d5 0x23546e288dc82cb) (w 0x59614285cb02ca 0x11441c5804b07a5 0x5940284025804a 0x21ea025c5cb050a))) (q (q (w 0x12c40c4051804e 0x4405041658006 0x14425681651922 0x27520b2c0030096) (w 0x3b0c39480e703c6 0x12b435e86c90b02 0x3b0c1dd815e830f 0x61c6e288d482bf)) (q (w 0x1440b288dd0bbe 0x6ca025c0030096 0xa1440c40519c72 0x9446341658006) (w 0x32440088061119e 0x5dc028800502ca 0x1662008c0690096 0x24b41858691073a)))) (q (q (q (w 0x134c0fb81ed025a 0x12e04b859c804b 0xa1476180250021 0x21f2012c0030b02) (w 0x371440541659b8a 0x32440b28ae102b2 0x59603e8b0e82b3 0xe2c4ea8b07064e)) (q (w 0x56444288e9055e 0xc00680251922 0x1cf402540258022 0x104416b823f0097) (w 0x70c27d833b0b2e 0x17f4614814f01d2 0x2c1c19389d503b2 0x140018583050a))) (q (q (w 0xccc15780091196 0x94008805115c2 0x146e288c6800b 0x2401288cf0bbe) (w 0x21ea002c0690022 0x54c1f240119032 0x369c17881d3115e 0x269427d8119067e)) (q (w 0x764404814f13ce 0xc9c0088b071032 0x17c0ba800d19ca 0x336408881fb01b6) (w 0x2842008c003000a 0x9643d89fb0256 0x23541c585dd02c9 0x2c1c4ea82430142)))))) (q (q (q (q (q (w 0x92028c327055e 0xc9c028802580d2 0x152a008c4ad0022 0x2062095c111123a) (w 0xc012815382ea 0x316439e4025864e 0x316c2ee83370e7e 0x3a4078806108e6)) (q (w 0x14416c82af160e 0x54c01280b7099a 0xc19381770a16 0x52008c011000a) (w 0x1a740638ec308be 0x96606871f1632 0x18e435e81111685 0x1732028c71f02ea))) (q (q (w 0x17c486814f09f6 0x1f42c441118e3e 0x444463838b0bba 0x2c1c4ea81d90386) (w 0x940048339064e 0x14443c82af001a 0x5d400880250012 0x2c0068003000a)) (q (w 0x21c13e80c4800b 0x1a746494011836e 0x4c2012c6bd00a6 0x1d2a028c3c100fe) (w 0xac07a82090d5e 0x8fc088c02300fb 0x167c00680171562 0x5bc45d80030d7a)))) (q (q (q (w 0x21dc58389d5012a 0x22d43648729027e 0x7740884131800a 0x2c1c446814f814e) (w 0xc9c0b7806910ee 0x167c09888b3012a 0x1445a88bb0006 0x5d431c812a8263)) (q (w 0x30ca095c0030262 0x7f42e0891b00ea 0x263c34b81d3034a 0x82419f81b502be) (w 0x2754583800d025a 0x5d431c809502de 0x22d409588770d7a 0x2560018131000a))) (q (q (w 0x16ec583814f13a9 0x22ec001859f0257 0x21dc04a88b3116a 0x34a04ac00500d2) (w 0x35d2069c095000a 0x1dc46b2867f1a66 0xc9c305891514fa 0x8fc20883be8263)) (q (w 0x5bc19d821f0b2e 0x22dc07181d91176 0x5e407f873c829f 0x1b240a7870f02f6) (w 0x2754015885f09f6 0x22ec19380cd117e 0xabc602888b1166 0x6f409888b7050a))))) (q (q (q (q (w 0x22ec2cf8327019a 0x34c45988bf1116 0x1a443b80950006 0x4c439e4005800a) (w 0x39a069c2af180a 0x44c00240e7850a 0x2c0068003012a 0x256394813e800b)) (q (w 0x1c7c60680b90029 0x82458340b98c72 0x4fe2d880048263 0x47a098c13113a9) (w 0xa2035c06b00e2 0x1741e24029865a 0x6bc014405d8072 0x1c626781f68053))) (q (q (w 0x2c1c014811113a9 0x1a5c02989dc8223 0x47e006863904b2 0x1afc54281930155) (w 0x44a055c71f025e 0x2ae0558113801a 0x82097c7510f2d 0x704619410b8216)) (q (w 0x54e2268226829f 0xd0c4c481f51331 0x230c45d88bf052a 0xc9c10d836f06d6) (w 0x205a0acc4e1027e 0x397a0afc8c30fe2 0x201405a82951aba 0x54c0c888b9150e)))) (q (q (q (w 0x2664408815f0a7e 0x230a0a9c4510aba 0x2dc0ac416594d2 0x12b405f88c282b3) (w 0x2fe09f84e30836 0x204405f8509044d 0x61e4cc84510aba 0x2a1c0aa8401044d)) (q (w 0x157440880bf030e 0x2fe22880b71332 0x12b44cc80fd0ab9 0x230c09f890108a2) (w 0x72c4d240fd827e 0x1e7431786ff0eea 0x100424e804702aa 0x11441fe8b9f1482))) (q (q (w 0x3e43058378808f 0x11c402386d5021e 0x21dc09682af0992 0x138c40880fd0a16) (w 0xeec03489990aba 0x12b405f859f0d86 0x2fe228841b016e 0xdac1b680b51a45)) (q (w 0x16c05ac8831afa 0x339c1f087a10aba 0x23cc47c841b159e 0x30a07cc13f120e) (w 0x4404f83511486 0x3e421e87f300ea 0x3409f81b5025a 0x2f1c1c6824881f3)))))))) (q (q (q (q (q (q (q (w 0x16c24e8959111a 0x18dc1bf40fd8aba 0x10f43f98051013e 0x1324238848701fa) (w 0x1dac1f084ad025a 0x339c3d1879b0f42 0x106c09f8907159e 0xeec361859f11f2)) (q (w 0x3e40068069110a 0x2fe05b80bf117e 0x4fc483816513ad 0x11c18d880481f3) (w 0x12b403481350a16 0x15744cc84e30836 0x138c0a9859f08a2 0x4fc22889990aba))) (q (q (w 0x204a023c811016e 0x11c087c8bf0fe2 0x56400a80bf01f2 0x4fc50588c2808f) (w 0x26644088226817f 0x2dc02383f5017e 0x241c47c80b4817f 0x1a44424153827e)) (q (w 0x127424780fd02ab 0x12b42ae805b02a6 0x2b3c29f83e11692 0x2dc5a5879b0ed2) (w 0xfd409f890711f2 0x13944c5888481fb 0x22406280110516 0x3f421e87f300ea)))) (q (q (q (w 0x3409f8907036a 0x11c05f88bf169e 0x2dc1138998817f 0xfd407c8811021e) (w 0x52023c0bf008e 0x30c0d1809f09c2 0x1d40e08289029e 0x114c21f854f0fee)) (q (w 0x240425682e7087a 0x10fc13340bf827e 0x2fc2ad855908a6 0x194409f89011186) (w 0x40205fc0b7008e 0xdb41468df50d02 0xc643db838d0716 0x220c433849d1afa))) (q (q (w 0x2b3c1f0805b016a 0x25aa02dc55d19ce 0x2d62ff85fb10a2 0x2ce207cc3470451) (w 0xf3a07ec7a11086 0xec46f34045808a 0xb3c340868508da 0xdbc62084930482)) (q (w 0x156407e83231106 0x10fc3d087d107c2 0x2c0c6738acf0ab6 0x2c2c01d810081fb) (w 0x40636a89df01fe 0x30e0a781270185 0x2dc080c6510201 0x402087c53f1176))))) (q (q (q (q (w 0x43c2ad843f1176 0x11c05b80bf046a 0x30e0db80c2817f 0x57a080c0750512) (w 0x194402d410f827e 0x14e429f87a10ed6 0x339c05b8b4b0f36 0x3e43f8896680b7)) (q (w 0x16c2a7853f095a 0x11c05f810f095a 0x3f405f810f016a 0x194409f80b7021e) (w 0x4d2023c0bf008e 0x201419283b500d2 0x4fc461855d00b7 0x394122815a81f3))) (q (q (w 0x219c2a783431afa 0xc9444a80f906d6 0x2d2429f879f0eba 0x1404288888b1176) (w 0x3e6402813f1186 0x4fc461805b0ab1 0x11e05f804701f2 0x12b403480a11111)) (q (w 0x5202dc13f1202 0xa2461980c308ba 0x20cc688888c817f 0x124383840303aa) (w 0x1d543c989b9068e 0x16a024cb05055e 0x5740a4405b93da 0xd3441987068187)))) (q (q (q (w 0x30e06181a081f3 0x1d4c24d802d0e5d 0x2dc04b8ca50806 0x4c200ec01d055e) (w 0x4fc461816f068e 0xb602d806910ee 0x11c01681af12cd 0x1242a8801c80b7)) (q (w 0x6bc0af880f068e 0xb4023813f095a 0x6bc402401d80b6 0x76023802d003a) (w 0x742e58069004d 0x12b448080a0804f 0x9e4f68027027e 0xb6461888b0229))) (q (q (w 0x175c0348877027e 0x28a00ec01d004e 0x34040808706aa 0x11e0db80be804f) (w 0x1fd2024c0f311d5 0x16e21e84530202 0x32dc083812d17e9 0x205427d847f095a)) (q (w 0x28628588c10a26 0x28207ec96911d5 0x17426040a183ae 0x38f4111405d815a) (w 0x118400a4101868e 0x404443410f88b6 0x26c0408020824f 0x26e03581c5152e)))))) (q (q (q (q (q (w 0x26c06280890029 0x1ae03581c50dfa 0x93438f86eb0029 0x121410e40898372) (w 0x1a9c0c687228137 0x7a427a4135974a 0x4d408b888703a2 0x26c37e801508be)) (q (w 0x4b42b98571130a 0x340e184d30f4a 0x75c46f84fb0137 0x11943fa41358142) (w 0x32fc0d481ab0ae2 0x134c27d8873110e 0x146446080a111be 0x53e0eb8135102a))) (q (q (w 0x15cc44381a9197d 0x23040a7872310e6 0x205427d86fb0a32 0x75c46f84d3026a) (w 0x16c446040a18142 0x205405089090a32 0x2f2050c1d7026a 0x323a05ec03903a2)) (q (w 0x142c4614135852e 0x9bc6508276829f 0x148c00a4153869a 0x2b8446041598a56) (w 0x57e006823c82b7 0x2ac20b2c00d13b9 0x345554187801a 0x646006837c831b)))) (q (q (q (w 0x4f20c9c00d188d 0x3408b413d801a 0x28e00680a2822f 0x31a0d1c00d03f9) (w 0x3400d40c7801a 0x6e0558908801b 0x2ae0d780a10ab9 0x2aa093c069024d)) (q (w 0x205448288df08a2 0x6ce2d889088157 0x2ac26981011209 0x24242d8815a8203) (w 0x82c47a88150202 0x17ba080c07b120a 0x3bc46041b78d86 0x1a44438325036e))) (q (q (w 0x2ae40a80ab0202 0x20540d78cbf0365 0x2622077c81502b6 0x2054050801b064a) (w 0x237c40a815b0156 0x209a00dc07b01de 0x31401c84071912 0xe413940ab8176)) (q (w 0x4b4243815d0992 0x23044f68908818b 0x175409380ef899e 0x23d4482890911be) (w 0x32e40cc81928203 0x2a5c5b180ab0176 0x22a43fa802704fa 0xcfc62580c50292))))) (q (q (q (q (w 0x6c0da8121025a 0x237c08086bf120a 0x1b40ae80de8157 0x19c0a881830292) (w 0x6c08381b5025a 0x4064f688c081bf 0x242407780df81be 0x32245b180bc8243)) (q (w 0x37b40d180bf004e 0x4b406281491bc6 0x1afc00d80a1036a 0x38c26640bd8242) (w 0x4b409b814902a2 0x1afc00d80a1036a 0x237c05e80aa817f 0x54460c8cb88157))) (q (q (w 0x134c04d812d0c7a 0x52205ec01b0386 0x1e9405e8039148a 0x2ac00d81c3025a) (w 0x160414285c48073 0xf0403f85bd11d6 0xd1c454407f8d86 0x1d403487f5110e)) (q (w 0x237c26781008157 0x1443fa40bd9212 0x221c65c83471152 0x6d4055806702a2) (w 0xe400d8909017a 0x6a028c8df120a 0x101c0584067836a 0x4454b84670066)))) (q (q (q (w 0x4665c827d004e 0x22a44b0873d059d 0x42019c2af064e 0x3c401987f500ea) (w 0x61c443823f099a 0x23f40508017012a 0x19c02886c30036 0x133c460807f0e52)) (q (w 0x5e01c88df120a 0x4f4081807302a1 0xe400d8017036a 0x4942cb4017825a) (w 0x3a7c475825f04ae 0x1fd40138de100ea 0x57c26680e311f6 0x3bc6f680250346))) (q (q (w 0x5d400d80a1036a 0x230401c801711be 0x20644754017899e 0x37c48440259bc2) (w 0x4b446f8017017e 0x1e941dd863c802f 0x5c01c801b0136 0x6e1a38402802f)) (q (w 0x5a013c73d1809 0x187c20c401783ae 0x182411540338122 0xa6403587f48073) (w 0x1bca028c9050516 0x19e36a89891052 0x7c202ac0550349 0x1ae0d281a10496))))))) (q (q (q (q (q (q (w 0x5c4688c251211 0x3ec085407380f6 0xe9c057805480f7 0xfc1cd846680ab) (w 0x69c04181e7152e 0x2140ef407f84fa 0x79c5c28262810b 0x5ac0af40838106)) (q (w 0x6940d08827013a 0xc2048c1bb0316 0x27ac5c0403188ba 0x2a741124095832a) (w 0x63438c86690cda 0x57c10b83150d36 0x1b8412c809502fa 0x312c0488031104e))) (q (q (w 0x153400780850106 0x144c03a81bb02de 0x1e40bf400f8512 0xc604c8b63033e) (w 0x57c413808b03bd 0x68404e816702d2 0x1d40dd818b034a 0x169401880211466)) (q (w 0x3644828289001e 0x1fd40dd81f90a26 0x6bc0b78073035a 0x2972007c069064a) (w 0xa1c1d681a50232 0x24140da88f50416 0x5c468800f102a 0xe6407e40318c4a)))) (q (q (q (w 0x41c0ac88270952 0x1a7c2ae81331d22 0xc412c86430d1a 0x205403987150c4a) (w 0x1ca44828451001e 0x57a018c86f0a9a 0x169403f8081026a 0x1d40da8af9034a)) (q (w 0xe6c0104079820e 0x209c12c88af0f72 0x26404f828702b2 0x1c54748810700f2) (w 0x49403740798e52 0x1ac47585a503da 0x1e446084df0b7a 0x3c40a8905036a))) (q (q (w 0x1ae00b854d00e6 0x2d8c05d819b0021 0x1ac625808704fa 0xc40d887f500ea) (w 0x20540da80730a9a 0x2a6c1b74011801e 0x14dc3d0832713b2 0x1d402340318a76)) (q (w 0x1fd4018855a808f 0x3a4402d8a13008e 0x205403988fd1156 0x5c4688011001e) (w 0x946f080488063 0xc4012c8c10022 0x3a440124031910e 0x3c40a8073008e))))) (q (q (q (q (w 0xc40d887f50022 0x43c2bb400f80d2 0xfcc65f81ab0fea 0x237c26c8815037a) (w 0x36944608723001e 0x5c46888fd1156 0x542008c8871212 0x16940de888703d2)) (q (w 0x3c46f84d90d6a 0x52c24183a4804b 0x15c435a80250292 0x3c46f84d9037a) (w 0x1ea43518764804b 0xe7c0f6803f094e 0x1ac40a885a504c2 0x1d41ba87f48063))) (q (q (w 0x26040b9807b0062 0x13640de8905004a 0x20544688a511182 0x9600788df002e) (w 0x1a2c0cb897112d1 0x13e40f484a50306 0x10f408786e10902 0x143426c81bd0ae2)) (q (w 0x23ac30583750fea 0x234452888c1120a 0x444438017102a 0x46012800f11be) (w 0x13640e187230ae5 0x3c46f80110a4e 0x23ac702889c804b 0x52437e80310fea)))) (q (q (q (w 0x241474888af0ae2 0x237c29384d90386 0x440128107001e 0x192c35e80e6804b) (w 0x348419f8715185e 0x2fb40c9816100a2 0x36944848575115e 0x5c46888fd1156)) (q (w 0x70c01288c1110e 0xc600788df0022 0x30bc175840b0425 0x16940f684ab067e) (w 0x15d40a680310232 0x242445781490386 0x3c46f88ab1b4a 0x221c00b88d111fa))) (q (q (w 0xc600880251182 0xc4024c26511d5 0x944608327120a 0xabc6ed84aa8063) (w 0x8fc763405b864e 0x36740af80510e6e 0x10e447a8af90d5a 0xcfc38a87e10c92)) (q (w 0x11f407480f100b6 0x13ec17485211472 0x440e189050062 0x22ac6d2890908e6) (w 0xc9c47e800f11be 0x2304443801711a2 0x1446904031804a 0x4640a6819302c2)))))) (q (q (q (q (q (w 0xc42b088af0956 0x44443800f11be 0xfc6f589b680a3 0x57c0f6808d047e) (w 0x106c05283d70042 0xfe1a08345067e 0xce04780330145 0x1043bd801313a9)) (q (w 0xe7416b88ad047e 0xfc41380330822 0x11cc6f682f1034a 0xd041a288af0292) (w 0x14419f81e90676 0x22ac6d289090ad6 0x221c46088d111fa 0x237c01885610386))) (q (q (w 0x5c0128011001e 0x1c6434685948027 0x1af43218581050a 0x369448481cd11ea) (w 0x5c46888fd1156 0xce01288c1110e 0xe74384869106ad 0xa141c98a2f0b2a)) (q (w 0x373c0f686bd0b02 0x4642d281ed0066 0xcfc0f4833b0026 0x52423981c300a2) (w 0x24240188561115e 0x3c46f88ab1b4a 0x221c00b88d111fa 0x4e00880251182)))) (q (q (q (w 0xc619380491209 0xcc17584150425 0x169425581ed067e 0x7a419d81510232) (w 0x70c45785710292 0x4c00788df0022 0x221c01288c10062 0x1060618150807f)) (q (w 0xcc310823f004d 0x10408c85a503da 0x3a4078805b067e 0xba42948a3901c6) (w 0x160c009803f09f6 0x9446083270062 0xabc46888fd1156 0x440e18017110e))) (q (q (w 0x37ba008c00f11be 0x1c7c5ef8b8b07e6 0x15c2009c1bd09b2 0x1d453a809f1302) (w 0x6ac3fa84650512 0x6f40098909197e 0x237c26c8011110e 0x37bc2b84013801e)) (q (w 0x136407b80370f2a 0x41c11985270386 0x178c24187d2804b 0x942d2866f0292) (w 0x41c00788df09b2 0x4e0088013102a 0x186c10b8dfd0b2d 0x96079818901aa))))) (q (q (q (q (w 0x33e404481610325 0x9447589d501c6 0x369c2398ded02be 0x1c7c3758beb0226) (w 0x23f44558da51212 0x205400788df0022 0x4c460888714a2 0x960a3801711a2)) (q (w 0x23ac30485cb1d6d 0x1c5c00f800d0cf2 0x67c2af81a302be 0x5140ae88af1bda) (w 0x940a4806d00ea 0x2fac52888151b4e 0x242408988f50e3e 0x221c47e88ab1b4a))) (q (q (w 0x3c46f80131182 0x3600b88d10022 0x3461080590c79 0x294448488150e3e) (w 0x22ac00988c11b4a 0x3c46f88d111fa 0x1a40088887002e 0x3e1d084a4801b)) (q (w 0x301a008c54f1d01 0x26fa009c11b023a 0x3200bc5370a76 0xc9c2d1400d83ae) (w 0x9601c8d3c803f 0x9e157883302a5 0x9c07c86db105d 0xca42d54027840a)))) (q (q (q (w 0x348414786550b52 0xb4430886850286 0x21fc115887c8063 0xb54304860b03b2) (w 0x2532019c3271b92 0xe3c53887590592 0x175c0688d550962 0xde00680eb075a)) (q (w 0x5c406584eb02ad 0x2c143b7888d06d6 0x35d40e583190302 0xd1c1168097004e) (w 0x2322013c2af131a 0x222201cc8f7027e 0x5201fc879027e 0x5640af82390182))) (q (q (w 0x36c2c080e100a6 0x185469e40498d86 0x4fc4704051865e 0x4fc4804059918a) (w 0xb046e3405b9196 0x2a45b4406b865e 0x1774292406d8646 0x1be36a8251195e)) (q (w 0x26b404b801b040d 0xd1c57b850513aa 0x1544585401b864e 0x352c27f8b390eb2) (w 0x10a448540738daa 0x19f433f8eab1812 0x316424581db173e 0x1b7c72789ad0236))))))))) (q (q (q (q (q (q (q (w 0x342eb83ad055e 0x6ac2f84075865e 0x27641b48c070e62 0xac4d48057158e) (w 0x1b7c5bc89d5160e 0x175c03080b7055e 0x19a03cc327001a 0x1e840398d7d02f6)) (q (w 0x35544c480b3006e 0x1841d680d10962 0x1ce193800d0bae 0x2a245078b9f0021) (w 0x175c03083ad1506 0x44735407f801a 0xeb451c82d10023 0x20600685d700c2))) (q (q (w 0x81c2ce80111b31 0x342eb8061075a 0x2dc03f80810192 0x143c54083ca8107) (w 0xab403340858892 0x1840688d55006e 0xde193800d0bae 0xabc03a861d0915)) (q (w 0x10040374067875a 0x34f44c482690686 0x4fc463406f92c6 0x4fc483407591da) (w 0x4fc4034087919e 0x144614089902e 0x2362878e748117 0xc2047c0ed18a5)))) (q (q (q (w 0x90c1938dc901d6 0x1da018c00d0ba6 0x38c6e4406b80d6 0x1de193860b1046) (w 0x234a048c5df0019 0x2dc08a4095822a 0x4fc54c8aa30133 0x340278069001a)) (q (w 0xb3c0ec8024809f 0x2c62012c2af064e 0x1c7c04dc459018e 0x9404ec8d31222) (w 0x1404a40258b96 0x5dc4678879004a 0x1a402780b7001a 0x8460982c2804b))) (q (q (w 0x11fc0af80d700f6 0x134c358826101c2 0x1b0c2c0805301b6 0x2560e1811680f7) (w 0x27e43b8ce50ffe 0x6f4654814902a1 0x222050c4d3025a 0x230c04acce5012a)) (q (w 0x4fc03d809f0132 0x984038407b801a 0x21c08a888480e3 0x1ee05b800d00f6) (w 0x1ec02c811510f5 0x34012804f016e 0x1894591402580d2 0x25c0fd81ff0b82))))) (q (q (q (q (w 0x13e1a3806d1372 0xe4036c09910fd 0x177c034800d004a 0x1a3c0a04025801a) (w 0x136400a8a2f01ee 0x303435e8639113e 0x38c08a88d3000a 0xc9c0348879111a)) (q (w 0x23240ba80b7001a 0x21da03dc177119e 0x45c4b3847f19ca 0x2dc08a8b9d037a) (w 0x28204bc0690d86 0xfc4ea809f81c6 0x3403480970147 0x6c43f407b80f6))) (q (q (w 0x296006803900d2 0x26402c407b80f6 0x1ec006806910f6 0x2a66e588c680f7) (w 0x231c055c4d900ed 0x3405488d3000a 0x2a603d802502ee 0x21da057c06913a1)) (q (w 0x11c423f80e3178e 0x21f43618b9d0142 0x28605480a500d2 0x2d4058c0b7004d) (w 0x28603d80a1004a 0x3401c80690145 0x21ea050c0a90142 0x1ec05b8069004e)))) (q (q (q (w 0x34050805911b2 0x45404e4027804a 0x233c142806910f2 0x1ee01380b71192) (w 0x29403480a3012e 0x61203dc00d00f6 0x2c204bc0b7022a 0x1a443c80251196)) (q (w 0x8c025402580f6 0xac1158621047e 0x38c60989ad03b2 0x160c05b8327111a) (w 0x21e4025c2af09b2 0x94469800500d2 0x9c00688cb1192 0x7a012c07b0ca2))) (q (q (w 0x1a443b8285013e 0x4fc05a804f00e2 0x16043618285001a 0x9c03d8651004a) (w 0x1a404a401f814a 0xe403888c3001a 0x1944012813f003e 0x7e013800d00f6)) (q (w 0x1a443d801b00b1 0x1ba00fc00d003e 0xc9c034887d00a2 0x3400f8243016e) (w 0x2bc69e40258132 0x9404c8651064e 0x31c0d481ee804b 0x227c00a845f1716)))))) (q (q (q (q (q (w 0x303438f86bd0c72 0x13640ba80691112 0x560aa800d0116 0x9e00681131531) (w 0x5b465d83af0089 0x26b407180230056 0xc9c4ea80cd0ee2 0x2dc08988ed1a26)) (q (w 0x9c12182af09b2 0x24012808b002a 0x9e006801f0032 0x112027c00d1922) (w 0xac0b68cbb009a 0x1dc468989ad0046 0x11644680e3019a 0x23e44748327009e))) (q (q (w 0x2dc00a82af004e 0x24012808b09b2 0x56006801f0032 0x3443e8a8d00ed) (w 0x34c39f40278ca2 0xf2c72383af0046 0x128c2b88383087a 0x38c015885f09f6)) (q (w 0x8ec4ea80cd135a 0xabc26c80b7064e 0x34004808b0486 0x24400f8019037a) (w 0x136400a8069004e 0x6400480250116 0x3a00ac00d003e 0x1ac056839901c6)))) (q (q (q (w 0x10040de8add0eae 0xcfc1a483c30c12 0xc9c4c482bf09f6 0x1ac42c180b70daa) (w 0x2dc6eb865109b2 0x98400f85830032 0x13ec746400f802a 0x1c8c26c83271312)) (q (w 0x3c37d800d0d92 0x2e2007c01f0032 0x522011c71f0136 0x377c25281510906) (w 0x1be407184fb037a 0xc9c11586091b92 0x1ac414280230a92 0x28d2011c4d904c2))) (q (q (w 0x1f8a012c1a9038e 0x5440c18063152a 0x9456e800d0d92 0x38c609825b0706) (w 0x38e444283270066 0x9843588581050a 0x8c034800d09b2 0x7c00a8019001e)) (q (w 0x8c121804a804b 0x6400a800f004a 0x4a4006400f803e 0x54002802c802b) (w 0x640068009001e 0x21fa007c01f095a 0x8e007801580d2 0x38bc01182af0089))))) (q (q (q (q (w 0x136447780b711c6 0x3c193801906be 0x8e006801f095a 0x1b640d58bcf0391) (w 0x1294082880d09f6 0x5243f784830bc6 0x6f409181510306 0x309c01580e3073e)) (q (w 0xabc58380cd13aa 0x160c358806910fe 0x2dc36483270046 0x3c1af84d911de) (w 0x7c00c84ad001a 0x1b0c2678034801f 0xf240af4019830a 0x120c0ae819d02c6))) (q (q (w 0x98435880210272 0x29da00fc2850b02 0x1894323865d0c12 0x2b74748801f19e2) (w 0x221471c8451036a 0x1af4142858104c2 0xa43ff81071112 0x342cf800f016e)) (q (w 0x7e00c84ad00d2 0x57c0b284831409 0x17c02980e10322 0x222435e801f121a) (w 0x160413086b100d2 0x11bc10c8594803f 0x34f431280550c12 0xc9c6288c670fb6)))) (q (q (q (w 0x7c29e8add16a6 0x1ac41308581050a 0x642cf800f095a 0x19743698c78803f) (w 0x2744394845114fa 0x21f42a686c9110a 0x3882010c00d064e 0x1a5c08f8a2f19a2)) (q (w 0xdac27d828b067e 0x1f8c0d888fb13be 0x8431c8175008e 0x2a8c2a681b51d22) (w 0x41c19386bd003e 0x2dc25680290ffe 0x342cf800f0032 0x1ba010c0691112))) (q (q (w 0x21f419380511b96 0x2dc00f802100d2 0x3400c859f0486 0x384625811e8033) (w 0x4ac007401f8d7a 0x12342cf82430043 0x7c46940238032 0xe6411f86210092)) (q (w 0x4c42cc822b0e7a 0x27540ec802b0112 0x153405b8b070052 0x3c011805b091a) (w 0x160c00680190b3e 0x7e14285810d62 0x344c00780b70221 0x8c02d801f00ea))))))) (q (q (q (q (q (q (w 0x64157848d0b3e 0x81c168401f801a 0x2dc15f4023859e 0x6400f83470b3e) (w 0x7e2ec823a8033 0xb44167802b0441 0x3a440234025855e 0x20644d981be804f)) (q (w 0x3094461814f08e6 0x3416c80050a9a 0xb404b88d2805b 0x642cf800f000a) (w 0x53c0c7402d801a 0xb408a8327050a 0x167c0078005016e 0x3c00e800d0032))) (q (q (w 0xb600680190b3e 0x1842e588191531 0x3400288c311a6 0xce4f68876800b) (w 0x3c00c802d00d2 0x3c00c80050b3e 0x3c00c801d0b3e 0x372002c00d0b3e)) (q (w 0x14dc21587a1011a 0x941a08d1d0a76 0x29c68983270262 0x16ec15780b716f2) (w 0x6624682430042 0x217c02b817b043d 0x1b7c03c89a9003e 0x123405b85d700ce)))) (q (q (q (w 0xac19382af16f2 0x3c0068b0713aa 0x640bb824309b2 0x2bf401e83d08033) (w 0x1b5c3ac83ab087e 0x33c2be83870d12 0x1f439e8745000e 0xac1578b790efe)) (q (w 0x4c41a089d5160e 0x342eb80b70052 0x391c0138086800f 0x3fc0d885550fd6) (w 0x2c1c044800718b2 0xabc24680b70052 0xe42eb88cb11a6 0x1e00680050032))) (q (q (w 0x19bc03a81f30245 0x43c0a480ab0126 0x3a442b888af010e 0x341198527122e) (w 0x234c0de832709b2 0x29e40e78b32803f 0xdd448180870e3e 0x60c0a887eb0292)) (q (w 0x6f400682d90d92 0x5e41b7402191a6 0xd041368c590482 0x39401081190956) (w 0x26b4015801f100e 0x1364431832713aa 0xabc05b8007118a 0x6401c85d71196))))) (q (q (q (q (w 0x83a003c00d000a 0x1400a401983da 0x187453e8016802b 0x5e1d680b71506) (w 0x2bec01182b10405 0x29bc1c38271002e 0x12342be802f1a72 0x5e05b8029064e)) (q (w 0x10c177812f01e9 0x23a000c0c90002 0x404180230022 0xeb403f80850102) (w 0x123400b8001816e 0x91c05b8029064e 0x5400680050486 0x6f40844011800e))) (q (q (w 0x221400bc71f09b2 0xc9c08680691112 0x149c106401f89b2 0x8626c82330386) (w 0x38c0c1801915b9 0x22141ba80310fc6 0xc9c00686c9002e 0x1ffc0de888909b2)) (q (w 0x7c1d6887d0042 0x440bb85d700d2 0x46003800d002a 0x1e00880070309) (w 0x34430a8d550eb1 0xf0c5828e330002 0xfec6128327002a 0x14f44c18243082e)))) (q (q (q (w 0x342468005016e 0x1472000c0070daa 0x10042a1854102f2 0x2624487836b0bf2) (w 0xd1c19380b71a7a 0xdc5c74011891a 0x444408d3d00e6 0x2dc000800f064e)) (q (w 0x13ba000c069000e 0x243c20084e30aa2 0x2dc1b58d3d1312 0x6141a383271196) (w 0x230a000c001000e 0x3094019400783c2 0x14141938012801f 0x5dc09d800915ee))) (q (q (w 0x1b240018007001e 0x1a400680050002 0x145428184ee800f 0x27b436a80b70dea) (w 0x234c4658347064e 0x22cc00680050006 0x1c0c280070002 0x4b40da80408003)) (q (w 0xa40448209067e 0x38c4d6848d016e 0xfc2678327111a 0xe0068001095a) (w 0x4b40de80651739 0x38c00180590f4a 0x11fc2678327111a 0x3400084ad007e)))))) (q (q (q (w 0x41c0c187e28007 0x1ffc01d812d036a 0x6c03680291a96 0x2dc26786c90daa) (w 0x12b40018005016a 0x802003c00d0002 0xe9c345843d1346 0x1e940de8b9d1a9a)) (q (w 0x21ec4c484fb08fe 0x4256801b064e 0x2001c003000e 0x1e001800d003a) (w 0x13bc096833f00b9 0x339426984fb1b4e 0x21ec4c486010802 0x6c19383c310ee))) (q (q (w 0x42568005016e 0x90c00380030daa 0x4b419f80408013 0x22407181c30806) (w 0x16457089d509a6 0x1c00488c3007e 0x409f84ad0006 0x16844a64003801a)) (q (w 0x144dc806d068e 0x340028e330006 0x140018e890006 0x1a40068001027e) (w 0x16 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h62 h64 h76 h79 h92 h100 h111 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3947,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R u37 Z1913 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,Z4059,Z284,Z284⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z495,Z4160,Z495,Z495⟩,(R (R u92 Z1442 92) u96 96),Z2333,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z702,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3986,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1033 92),(R u37 Z1961 37),(R Z2803 u126 126)⟩,⟨⟨Z336,Z4092,Z336,Z336⟩,Z1218,Z2164,(R u121 Z2941 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R u62 Z1510 62),Z2359,Z3307⟩,⟨(R (R u79 Z773 79) u111 111),(R Z1759 u100 100),Z2601,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4020 u20 20),Z88,Z88⟩,(R u21 Z1077 21),(R u36 Z2017 36),Z2841⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u121 Z1277 121),(R Z2218 u111 111),(R u121 Z3038 121)⟩,⟨(R u92 (R u76 Z594 76) 92),(R u32 Z1554 32),Z2394,Z3352⟩,⟨(R u76 Z814 76),Z1811,Z2642,Z3769⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u85 Z1112 85),Z2052,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,(R u121 Z3143 121)⟩,⟨(R u79 Z648 79),(R u32 Z1608 32),Z2473,Z3470⟩,⟨(R Z904 u20 20),(R u37 (R Z1888 u5 5) 37),Z2674,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3952,(R u1 Z11 1),(R u1 Z11 1)⟩,Z971,(R u101 Z1934 101),Z2753⟩,⟨⟨Z288,Z4064,Z288,Z288⟩,Z1180,(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u76 Z499 76),Z4166,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1458 21),Z2340,Z3239⟩,⟨Z718,(R u36 Z1725 36),Z2560,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2812⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1227,Z2168,(R u121 Z2945 121)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u32 Z1514 32),Z2370,(R (R Z3316 u96 96) u126 126)⟩,⟨Z777,(R u36 Z1770 36),(R (R Z2615 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4025 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u36 Z2022 36),Z2852⟩,⟨⟨(R u1 Z408 1),Z4126,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1294,(R Z2222 u111 111),Z3052⟩,⟨(R u92 (R u76 Z603 76) 92),(R u32 Z1562 32),(R Z2406 u15 15),Z3380⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1821 36),Z2646,Z3816⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4044,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1131 21),(R Z2059 u100 100),Z2890⟩,⟨⟨Z469,Z4144,Z469,Z469⟩,(R u92 Z1372 92),(R u37 Z2290 37),(R u62 Z3166 62)⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2477,Z3491⟩,⟨Z922,(R u101 Z1892 101),Z2680,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3956,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1938 101),(R u62 Z2768 62)⟩,⟨⟨Z293,Z4084,Z293,Z293⟩,Z1192,Z2124,(R u121 Z2933 121)⟩,⟨Z503,(R u85 Z1487 85),Z2344,Z3259⟩,⟨Z723,Z1729,(R (R Z2567 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1987 101),Z2823⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,(R u57 Z1242 57),Z2183,(R u121 Z2980 121)⟩,⟨(R u76 Z547 76),(R u62 Z1519 62),(R Z2379 u126 126),Z3321⟩,⟨(R u32 Z797 32),(R u36 Z1775 36),(R (R Z2620 u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4029 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u36 Z2028 36),Z2859⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2255,Z3099⟩,⟨(R u76 Z613 76),(R u79 Z1591 79),Z2439,Z3420⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2650 36),Z3824⟩⟩,⟨⟨⟨Z179,Z4049,Z179,Z179⟩,(R u21 Z1142 21),Z2064,Z2906⟩,⟨⟨Z479,Z4149,Z479,Z479⟩,(R u92 Z1422 92),(R u101 Z2310 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z672,Z1659,(R Z2483 u111 111),Z3501⟩,⟨Z927,(R u101 Z1898 101),(R Z2697 u100 100),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3981 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1017 92),Z1957,Z2791⟩,⟨⟨(R u79 Z331 79),Z4088,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1202 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z512,(R u32 Z1501 32),(R u62 Z2348 62),(R Z3263 u111 111)⟩,⟨(R u79 Z764 79),Z1755,Z2591,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),(R u101 Z2000 101),Z2837⟩,⟨⟨Z389,Z4117,Z389,Z389⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨Z554,(R (R Z1548 u96 96) u126 126),Z2385,Z3326⟩,⟨(R u79 Z807 79),Z1791,Z2630,Z3754⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),Z2045,Z2872⟩,⟨⟨(R u65 Z443 65),Z4135,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u76 Z2262 76),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R Z642 u5 5) u15 15),Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3428⟩,⟨Z883,(R u37 Z1875 37),Z2658,Z3868⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,(R u85 Z1156 85),(R u57 Z2076 57),Z2910⟩,⟨⟨(R u76 Z488 76),Z4154,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 (R u76 Z1430 76) 92),(R Z2325 u111 111),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),Z2487,Z3519⟩,⟨Z934,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3948,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u20 20),(R Z1931 u166 166),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z285,Z4060,Z285,Z285⟩,(R u85 Z1169 85),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z496 76),Z4161,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1447,(R u62 Z2335 62),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z704,Z1712,Z2541,Z3545⟩⟩,⟨⟨⟨Z35,Z3989,Z35,Z35⟩,(R u92 Z1035 92),(R u37 Z1969 37),(R Z2804 u126 126)⟩,⟨⟨(R u79 Z343 79),Z4093,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,Z2165,(R u121 Z2942 121)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 Z1511 32),Z2362,(R (R Z3312 u96 96) u126 126)⟩,⟨(R (R u79 Z774 79) u111 111),(R Z1760 u100 100),Z2607,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4021 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u36 Z2018 36),Z2849⟩,⟨⟨Z404,Z4123,Z404,Z404⟩,(R u121 Z1280 121),(R Z2219 u111 111),(R u121 Z3039 121)⟩,⟨(R u92 (R u76 Z597 76) 92),(R u32 Z1557 32),Z2399,Z3355⟩,⟨(R u76 Z816 76),(R Z1813 u100 100),Z2643,Z3773⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,Z1128,Z2053,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨Z650,(R u32 Z1609 32),Z2474,Z3471⟩,⟨(R Z906 u20 20),(R u101 Z1889 101),Z2675,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3953,(R u1 Z16 1),(R u1 Z16 1)⟩,Z972,(R u101 Z1935 101),(R u62 Z2764 62)⟩,⟨⟨Z289,Z4081,Z289,Z289⟩,Z1182,Z2112,(R u121 Z2930 121)⟩,⟨(R u76 Z500 76),(R Z1470 u157 157),(R u62 Z2341 62),Z3246⟩,⟨Z719,(R u36 Z1726 36),(R (R Z2562 u58 58) u178 178),Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u37 Z1974 37),Z2813⟩,⟨⟨Z353,Z4097,Z353,Z353⟩,(R Z1230 u96 96),Z2169,(R u121 Z2974 121)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u62 (R u32 Z1515 32) 62),Z2373,Z3317⟩,⟨(R u32 Z791 32),(R u36 Z1771 36),(R (R Z2616 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4026 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),(R u36 Z2023 36),Z2855⟩,⟨⟨(R u1 Z411 1),Z4127,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1296,Z2250,(R u92 Z3091 92)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1566,(R Z2408 u15 15),Z3412⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2647,Z3817⟩⟩,⟨⟨⟨Z173,Z4045,Z173,Z173⟩,(R u21 Z1133 21),(R Z2060 u100 100),Z2891⟩,⟨⟨Z476,Z4145,Z476,Z476⟩,(R u92 Z1376 92),(R u37 Z2291 37),(R u62 Z3167 62)⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2478,Z3495⟩,⟨Z924,(R u101 Z1894 101),Z2684,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1939 101),(R u62 Z2770 62)⟩,⟨⟨(R Z296 u69 69),Z4085,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1196 32),Z2135,(R u121 Z2934 121)⟩,⟨Z504,(R u85 Z1490 85),(R u62 Z2345 62),(R Z3260 u111 111)⟩,⟨(R u79 Z756 79),Z1730,Z2588,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z2824⟩,⟨⟨(R Z377 u136 136),Z4114,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u57 Z1245 57),Z2188,(R u121 Z2981 121)⟩,⟨(R u76 Z548 76),(R u62 Z1520 62),(R Z2380 u126 126),Z3322⟩,⟨(R (R Z799 u12 12) u15 15),Z1782,Z2625,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4030 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u36 Z2029 36),Z2862⟩,⟨⟨(R Z429 u137 137),Z4132,(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2256 76),Z3105⟩,⟨Z618,Z1592,Z2444,Z3424⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2652,Z3825⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4051,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1143 21),(R u57 Z2067 57),Z2907⟩,⟨⟨(R Z480 u12 12),Z4150,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2311 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),(R Z2484 u111 111),Z3505⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),(R Z2698 u100 100),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3982 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1020 92),Z1958,Z2792⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,(R Z1205 u20 20),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z528,(R u32 Z1503 32),(R u62 Z2349 62),Z3295⟩,⟨(R u79 Z767 79),Z1756,Z2592,Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R Z2009 u111 111),Z2838⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨(R u79 Z555 79),(R (R Z1549 u96 96) u126 126),Z2387,Z3327⟩,⟨(R u79 (R u76 Z808 76) 79),Z1808,Z2636,Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),Z2046,Z2875⟩,⟨⟨(R u65 Z446 65),Z4136,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1352,(R u76 Z2265 76),(R u57 Z3117 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩,⟨Z900,(R u37 Z1878 37),(R u36 Z2659 36),Z3896⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4056,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u85 Z1157 85),(R u57 Z2080 57),Z2911⟩,⟨⟨(R u76 Z489 76),Z4155,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1434 76) 92),Z2329,Z3211⟩,⟨Z690,(R u101 (R u65 Z1692 65) 101),Z2488,Z3521⟩,⟨Z936,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37),(R Z3943 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3950,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z959 u20 20),(R u101 Z1932 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z286,Z4061,Z286,Z286⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z497 76),Z4162,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u21 Z1449 21),Z2336,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z706,(R u36 Z1723 36),Z2547,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1970 37),Z2806⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1221,Z2166,(R u121 Z2943 121)⟩,⟨(R u76 Z541 76),(R u32 Z1512 32),Z2366,(R (R Z3313 u96 96) u126 126)⟩,⟨(R (R u79 Z775 79) u111 111),(R Z1761 u100 100),Z2610,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4023 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),Z2019,Z2850⟩,⟨⟨Z405,Z4124,Z405,Z405⟩,Z1282,Z2220,(R u121 Z3040 121)⟩,⟨(R u76 Z600 76),(R u32 Z1558 32),Z2403,Z3357⟩,⟨Z818,(R Z1814 u100 100),Z2644,Z3774⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4042,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1129,Z2057,Z2887⟩,⟨⟨Z465,Z4142,Z465,Z465⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),(R u121 Z3150 121)⟩,⟨Z651,(R u32 Z1614 32),Z2475,Z3475⟩,⟨Z920,(R u101 Z1890 101),Z2677,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u101 Z1936 101),Z2765⟩,⟨⟨Z290,Z4082,Z290,Z290⟩,(R u32 Z1190 32),Z2117,(R u121 Z2931 121)⟩,⟨(R u76 Z501 76),(R u85 Z1475 85),Z2342,Z3252⟩,⟨Z720,(R u36 Z1727 36),(R (R Z2563 u58 58) u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R Z1983 u167 167),Z2814⟩,⟨⟨Z369,Z4098,Z369,Z369⟩,Z1235,Z2170,(R u121 Z2975 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u62 (R u32 Z1516 32) 62),(R Z2376 u126 126),Z3318⟩,⟨Z792,(R u36 Z1773 36),(R (R Z2618 u59 59) u179 179),Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),Z2025,Z2856⟩,⟨⟨(R u1 Z414 1),Z4128,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1305,Z2252,(R u92 Z3096 92)⟩,⟨(R u92 (R u76 Z607 76) 92),Z1571,Z2435,Z3415⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2648,Z3820⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4046,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R Z2062 u100 100),Z2893⟩,⟨⟨Z477,Z4147,Z477,Z477⟩,Z1384,(R Z2299 u173 173),(R u62 Z3168 62)⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2481,Z3496⟩,⟨Z925,(R u101 Z1895 101),Z2686,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,(R u101 Z1940 101),(R u62 Z2771 62)⟩,⟨⟨(R Z298 u69 69),Z4086,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1197 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z505,Z1496,(R u62 Z2346 62),(R Z3261 u111 111)⟩,⟨(R u79 Z761 79),Z1732,Z2589,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),Z2829⟩,⟨⟨Z383,Z4115,Z383,Z383⟩,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2982 121)⟩,⟨(R u79 Z550 79),Z1532,(R Z2381 u126 126),Z3323⟩,⟨(R u79 (R u76 Z804 76) 79),Z1784,Z2626,Z3752⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4031 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u36 Z2030 36),Z2863⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2259 76),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R (R Z639 u5 5) u15 15),(R u79 Z1595 79),Z2450,Z3425⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1873 37),(R u36 Z2653 36),Z3854⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4052,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),(R u57 Z2070 57),Z2908⟩,⟨⟨(R Z481 u12 12),Z4151,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 Z1424 92),(R u101 Z2320 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),(R Z2485 u111 111),Z3506⟩,⟨Z929,Z1905,(R Z2699 u100 100),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3983,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1023 92),(R u37 Z1959 37),Z2795⟩,⟨⟨(R u79 Z334 79),Z4090,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,Z2154,(R u121 Z2939 121)⟩,⟨Z532,(R u62 (R u32 Z1504 32) 62),Z2351,Z3296⟩,⟨(R u79 Z771 79),Z1757,Z2593,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4017 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2011,Z2839⟩,⟨⟨Z401,Z4119,Z401,Z401⟩,(R u121 Z1271 121),Z2200,(R u121 Z3036 121)⟩,⟨(R u79 Z556 79),(R (R Z1552 u96 96) u126 126),Z2388,Z3328⟩,⟨(R u79 (R u76 Z810 76) 79),Z1809,Z2639,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4037,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),Z2047,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,(R u76 Z2268 76),(R u57 Z3118 57)⟩,⟨(R u79 Z645 79),(R u79 Z1599 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩,⟨Z901,(R u37 Z1879 37),(R u36 Z2661 36),Z3899⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),Z2086,(R u57 Z2923 57)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R u92 (R u76 Z1436 76) 92),Z2330,Z3227⟩,⟨(R Z694 u142 142),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3522⟩,⟨Z954,(R u37 Z1910 37),(R u37 (R u21 Z2719 21) 37),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u101 Z1933 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z498 76),Z4164,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1452 21),(R u62 Z2339 62),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z707,(R u36 Z1724 36),Z2548,Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u37 Z1971 37),Z2811⟩,⟨⟨(R u79 Z346 79),Z4095,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1224,Z2167,(R u121 Z2944 121)⟩,⟨(R u76 Z542 76),(R u62 (R u32 Z1513 32) 62),Z2368,(R (R Z3314 u96 96) u126 126)⟩,⟨(R (R u79 Z776 79) u111 111),Z1765,Z2613,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4024 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),Z2020,Z2851⟩,⟨⟨Z406,Z4125,Z406,Z406⟩,Z1288,(R Z2221 u111 111),(R u121 Z3041 121)⟩,⟨(R u92 (R u76 Z601 76) 92),(R u32 Z1560 32),(R Z2404 u15 15),Z3372⟩,⟨(R u76 Z821 76),(R u36 Z1819 36),Z2645,Z3810⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4043,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u21 Z1130 21),(R Z2058 u100 100),Z2889⟩,⟨⟨Z466,Z4143,Z466,Z466⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R Z3155 u126 126)⟩,⟨(R u79 Z656 79),(R u32 Z1620 32),Z2476,Z3488⟩,⟨Z921,(R u101 Z1891 101),Z2678,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,(R u101 Z1937 101),(R u62 Z2767 62)⟩,⟨⟨Z291,Z4083,Z291,Z291⟩,(R u32 Z1191 32),Z2122,(R u121 Z2932 121)⟩,⟨Z502,(R u85 Z1481 85),(R u62 Z2343 62),(R Z3258 u111 111)⟩,⟨Z721,(R u36 Z1728 36),(R (R Z2565 u58 58) u178 178),Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1985 101),Z2815⟩,⟨⟨Z371,Z4101,Z371,Z371⟩,(R u57 Z1239 57),Z2181,(R u121 Z2976 121)⟩,⟨(R u76 Z546 76),(R u62 Z1518 62),(R Z2378 u126 126),Z3319⟩,⟨(R u32 Z793 32),(R u36 Z1774 36),(R (R Z2619 u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4028 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),Z2026,Z2858⟩,⟨⟨(R u1 Z415 1),Z4129,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u76 Z2253 76),(R u92 Z3097 92)⟩,⟨(R u92 (R u76 Z611 76) 92),(R Z1579 u15 15),Z2437,Z3418⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2649,Z3823⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4047,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R Z2063 u100 100),Z2905⟩,⟨⟨Z478,Z4148,Z478,Z478⟩,Z1393,(R u101 Z2307 101),(R u62 Z3178 62)⟩,⟨Z671,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2482 u111 111),Z3500⟩,⟨Z926,(R u101 Z1896 101),(R Z2694 u100 100),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1941 101),Z2776⟩,⟨⟨Z300,Z4087,Z300,Z300⟩,Z1198,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z510,Z1500,Z2347,(R Z3262 u111 111)⟩,⟨(R u79 Z762 79),Z1737,Z2590,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),Z2830⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3026 121)⟩,⟨(R u79 Z551 79),Z1543,Z2383,Z3325⟩,⟨(R u79 Z805 79),Z1785,Z2627,Z3753⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4033 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),Z2035,Z2869⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1339,Z2261,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1596 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1874 37),(R u36 Z2655 36),Z3866⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4054,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1154 u151 151),(R u57 Z2074 57),Z2909⟩,⟨⟨(R u76 Z486 76),Z4153,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1428 76) 92),(R u101 Z2322 101),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),(R Z2486 u111 111),Z3517⟩,⟨Z930,(R u37 Z1906 37),Z2700,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3984,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1026 92),(R u37 Z1960 37),Z2798⟩,⟨⟨(R u79 Z335 79),Z4091,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1215,Z2158,(R u121 Z2940 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u62 Z1507 62),Z2356,Z3298⟩,⟨(R (R u79 Z772 79) u111 111),Z1758,Z2594,Z3661⟩⟩,⟨⟨⟨Z87,(R Z4018 u20 20),Z87,Z87⟩,Z1076,(R u36 Z2016 36),Z2840⟩,⟨⟨Z402,Z4120,Z402,Z402⟩,(R u121 Z1274 121),(R Z2217 u111 111),(R u121 Z3037 121)⟩,⟨(R u79 Z557 79),Z1553,Z2390,Z3351⟩,⟨(R u79 Z812 79),Z1810,Z2641,Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),Z2051,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z450 65),Z4138,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,(R Z2270 u100 100),(R u57 Z3124 57)⟩,⟨(R u79 Z647 79),(R Z1601 u96 96),Z2472,Z3447⟩,⟨Z903,(R u37 Z1882 37),(R u36 Z2664 36),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4058,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z492,Z4157,Z492,Z492⟩,(R u92 (R u76 Z1440 76) 92),(R u62 Z2332 62),Z3231⟩,⟨(R Z695 u142 142),(R u101 (R u65 Z1703 65) 101),Z2511,Z3524⟩,⟨Z955,(R u37 Z1911 37),(R u37 (R u21 Z2720 21) 37),Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
