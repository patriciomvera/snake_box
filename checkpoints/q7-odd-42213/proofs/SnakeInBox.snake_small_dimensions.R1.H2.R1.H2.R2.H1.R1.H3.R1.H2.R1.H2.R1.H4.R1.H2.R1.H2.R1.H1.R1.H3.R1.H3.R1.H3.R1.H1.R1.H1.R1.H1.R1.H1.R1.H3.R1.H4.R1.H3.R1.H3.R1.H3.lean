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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 12685025453) (lf 62128917192721) (lf 62129856946225)) (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 12148056213) (lf 1810651) (lf 9445854497302812360920)) (node (node (lf 14429905047) (lf 139653412798566) (lf 14429905047) (lf 14429905047)) (lf 11732696719070832541742) (lf 53332488618016) (lf 3318163)) (node (lf 1351717) (lf 647245) (lf 1080992019110461608) (lf 3318163))) (node (node (node (lf 1335443) (lf 1925283) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850316) (lf 1925315) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1499317) (lf 68725718556749) (lf 2072701)) (node (lf 1270046982634954770) (lf 4026925088) (lf 486445941139210276) (lf 3293463)) (node (lf 30239724199943) (lf 1679437) (lf 68727060930637) (lf 3162491))) (node (node (node (lf 13221798021) (lf 15302197348) (lf 13221798021) (lf 13221798021)) (lf 7583703085) (lf 134705007206597) (lf 2023603)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 1548349) (lf 123709890863261) (lf 9445872510601273245884)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 495453140528185382) (lf 3195179)) (node (lf 11342766245) (lf 15906480269) (lf 139104127590605) (lf 123154966773776))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 9076770979996205891734) (lf 16443547829)) (node (node (lf 117108525670533) (lf 131956428636256) (lf 117108525670533) (lf 117108525670533)) (lf 139100906021045) (lf 17114603727) (lf 141304224751857)) (node (lf 15100813469) (lf 56630687948871) (lf 7584161895) (lf 3211591)) (node (lf 1433773) (lf 1958095) (lf 110621361578709332567638062) (lf 123155772080156)))) (node (node (node (node (lf 286727) (lf 14228414548) (lf 286727) (lf 286727)) (lf 15906218149) (lf 132506252353741) (lf 508967238281003088)) (node (node (lf 918828891648401540) (lf 14228676692) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638307680295) (lf 1810525) (lf 8389615675)) (node (node (lf 14429642887) (lf 16644923512) (lf 14429642887) (lf 14429642887)) (lf 12819292335) (lf 6913040483) (lf 3293449)) (node (lf 10773132750418740527108) (lf 745551) (lf 893035) (lf 3342697))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 14295916691) (lf 811091)) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (lf 2039989) (lf 105181121531399715726917660) (lf 68727664902236)) (node (lf 102814874558611) (lf 680003) (lf 9003074085041039229092) (lf 3211553)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 68726792429613) (lf 3309947))) (node (node (node (lf 2617319431) (lf 16107503728) (lf 2617319431) (lf 2617319431)) (lf 132503030849705) (lf 9002984002601856041108) (lf 1859795)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 68723570860085) (lf 139103053717661) (lf 8523825214)) (node (lf 1269903) (lf 125908377247941) (lf 131407143297191) (lf 3326251)) (node (lf 15637749927) (lf 7449747535) (lf 9298240007368015970476) (lf 136349106503696))) (node (node (node (lf 1188959098322862084) (lf 138550545711156) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12550856883) (lf 136904298930391) (lf 16712130775)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 139100905971869) (lf 1794263) (lf 1157564759124410608)) (node (lf 15100813469) (lf 127008023109831) (lf 8121032805) (lf 3162443)) (node (lf 1532079) (lf 6510223439) (lf 132507192058031) (lf 15771861020)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033720928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 1080987069898670284) (lf 141303419363565)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (lf 34088551858198) (lf 68725718605909) (lf 114248139091603012690067514)) (node (node (lf 1319061) (lf 17047576702) (lf 1319061) (lf 1319061)) (lf 1144019321196298414) (lf 59930162520101) (lf 3227925)) (node (lf 125905692598437) (lf 1679555) (lf 1941739) (lf 3342701))) (node (node (node (lf 4630683653) (lf 17046986878) (lf 4630683653) (lf 4630683653)) (lf 12819226767) (lf 8043744303020015894674) (lf 2023669)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 4228358203) (lf 123709890977949) (lf 141304224653533)) (node (lf 51129505521685) (lf 1728707) (lf 9003074085041038983332) (lf 3227941)) (node (lf 127004935774343) (lf 14027432133) (lf 110016824881924623630434348) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 100067638165556) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 5839142982) (lf 16980582645)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 8389107765) (lf 9298167940976811278492) (lf 17114816751)) (node (lf 1318945) (lf 1026932878448541828) (lf 9076843046387410583718) (lf 3326257)) (node (lf 15637749897) (lf 495439944778039310) (lf 62129856897103) (lf 10940022812))) (node (node (node (lf 9731907717) (lf 116560447045686) (lf 9731907717) (lf 9731907717)) (lf 1482805) (lf 15101272277) (lf 17114783927)) (node (node (lf 1237139) (lf 136354743648356) (lf 1237139) (lf 1237139)) (lf 1564735) (lf 2089175) (lf 1157563659344281824)) (node (lf 303139) (lf 1035941177349128326) (lf 136904835916005) (lf 3293515)) (node (lf 1417261) (lf 53331750412305) (lf 140203773452495) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 12819292327) (lf 53332555767837) (lf 17114816731)) (node (node (lf 1777825) (lf 138555109113976) (lf 1777825) (lf 1777825)) (lf 4094042145) (lf 59930162274341) (lf 3162391)) (node (lf 125906229436549) (lf 1794255) (lf 1941613) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1597608) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 50583239802948) (lf 2007219)) (node (node (lf 29139004465171) (lf 126458065109076) (lf 29139004465171) (lf 29139004465171)) (lf 12685107355) (lf 123709890928845) (lf 9445872513900345131196)) (node (lf 6936696433977169445004) (lf 6778626117) (lf 61029808136231) (lf 3227943)) (node (lf 127005875298439) (lf 14832738501) (lf 132507057823917) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 119311441748167) (lf 16980549861)) (node (node (lf 14295474325) (lf 125359358771296) (lf 14295474325) (lf 14295474325)) (lf 68723570810925) (lf 1843419) (lf 141304359002337)) (node (lf 6509830161) (lf 5302181895) (lf 62129454243941) (lf 3326271)) (node (lf 876589) (lf 14027448463) (lf 69826438291535) (lf 10469531676))) (node (node (node (lf 9887652997286160605188) (lf 126456051843126) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 32988906012692) (lf 1794139) (lf 2039929)) (node (node (lf 1499287) (lf 15772467302) (lf 1499287) (lf 1499287)) (lf 8523341879) (lf 53332555735073) (lf 3227907)) (node (lf 1351843) (lf 57179973926980) (lf 136905372803301) (lf 3178845)) (node (lf 4094009381) (lf 53331750395921) (lf 9372026984762365821102) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 15906250925) (lf 132506252353743) (lf 62129856716849)) (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 103915996881045) (lf 14832853147) (lf 2056315)) (node (node (lf 12282159251) (lf 16107044971) (lf 12282159251) (lf 12282159251)) (lf 12819325111) (lf 17248821465) (lf 3326211)) (node (lf 29140078338053) (lf 630851) (lf 1117020816129425576) (lf 3228003))) (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 4058562945784431820814) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499305) (lf 68725718556701) (lf 68727732019293)) (node (lf 10537361555) (lf 1597507) (lf 130307766132933) (lf 3326231)) (node (lf 56628540203047) (lf 5436448837) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 15436415078) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7583703057) (lf 9003002018649834406084) (lf 2056419)) (node (node (lf 10182836931262867980292) (lf 138552693194836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4094124085) (lf 139103322218653) (lf 2089087)) (node (lf 8117414157133615890572) (lf 46734412128261) (lf 135805726957799) (lf 3244331)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12282405043) (lf 123709622509781) (lf 16443416757)) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (lf 139100906021021) (lf 1843407) (lf 141304224751841)) (node (lf 1319057) (lf 56630151012359) (lf 8121032807) (lf 3227975)) (node (lf 1417379) (lf 1695887) (lf 110621361574202983892762670) (lf 125354795368476)))) (node (node (node (node (lf 548871) (lf 14362001443) (lf 548871) (lf 548871)) (lf 15906349229) (lf 123709085556881) (lf 508967238281003056)) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 34638307680279) (lf 53332555817045) (lf 8523833435)) (node (node (lf 14429905047) (lf 16912449643) (lf 14429905047) (lf 14429905047)) (lf 140200551833775) (lf 106993846205060452603936802) (lf 3178765)) (node (lf 10773348923200854310916) (lf 745539) (lf 909419) (lf 3178861))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 14698602707) (lf 811059)) (node (node (lf 5570207763) (lf 16912449603) (lf 5570207763) (lf 5570207763)) (lf 2039977) (lf 105181121517887267174711324) (lf 68727664902204)) (node (lf 120409073885339) (lf 811075) (lf 8707908163813707907236) (lf 3244321)) (node (lf 96218610196615) (lf 7315497029) (lf 110016824881924623630630988) (lf 3342715))) (node (node (node (lf 4764803079) (lf 16644374648) (lf 4764803079) (lf 4764803079)) (lf 132503030849681) (lf 9003002017000365523092) (lf 1859763)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 68723570860061) (lf 139103053652125) (lf 8523726910)) (node (lf 1564827) (lf 117111747289221) (lf 9076870068535266394310) (lf 3178801)) (node (lf 11879653541) (lf 7449731143) (lf 9298226494919463764140) (lf 138548129792016))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 12282388627) (lf 15101272279) (lf 16712130743)) (node (node (lf 47832446984199) (lf 15301697636) (lf 47832446984199) (lf 47832446984199)) (lf 139100905906333) (lf 2089179) (lf 1157564759124410592)) (node (lf 123705863938193) (lf 127007486173319) (lf 8121098345) (lf 3195211)) (node (lf 1925295) (lf 7583965263) (lf 140203907735759) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 1008921229322190992) (lf 141303419363537)) (node (node (lf 11745222791) (lf 15301640259) (lf 11745222791) (lf 11745222791)) (lf 30239925518358) (lf 68725718605853) (lf 17114833147)) (node (node (lf 1220745) (lf 136355548954736) (lf 1220745) (lf 1220745)) (lf 4228358193) (lf 55531981545509) (lf 3277077)) (node (lf 125906229469349) (lf 1794253) (lf 1958123) (lf 3211631))) (node (node (node (lf 4630814725) (lf 12080971828) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 1744981) (lf 2056437)) (node (node (lf 12013756563) (lf 117661971955796) (lf 12013756563) (lf 12013756563)) (lf 4094124083) (lf 139103053766869) (lf 141304224653501)) (node (lf 51131384569877) (lf 1859779) (lf 1892455) (lf 3309861)) (node (lf 100617059360903) (lf 14832771277) (lf 110016824868412175078228012) (lf 11275468816))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 132503030800529) (lf 5839142934) (lf 16712114405)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 4094009373) (lf 9298167940976408625308) (lf 9445881521099734106302)) (node (lf 2214830097) (lf 1630279) (lf 9076870068535266164902) (lf 3277117)) (node (lf 8560081976655523119240) (lf 14027448519) (lf 62129856897071) (lf 11275567132))) (node (node (node (lf 92918464454789) (lf 117659958689846) (lf 92918464454789) (lf 92918464454789)) (lf 29140480991253) (lf 16711885013) (lf 16577781975)) (node (node (lf 12282159251) (lf 138553766936676) (lf 12282159251) (lf 12282159251)) (lf 4228341815) (lf 2089167) (lf 3162371)) (node (lf 319523) (lf 5436399685) (lf 128108608659625) (lf 3342667)) (node (lf 3288703013) (lf 6510223437) (lf 140203773452463) (lf 1376291)))) (node (node (node (node (lf 1204359) (lf 876579) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 114910844559501) (lf 876611) (lf 114910844559501) (lf 114910844559501)) (lf 12282290327) (lf 68725987057741) (lf 17114816699)) (node (node (lf 1777801) (lf 139654620758136) (lf 1777801) (lf 1777801)) (lf 4161241136) (lf 486445941139456068) (lf 3211543)) (node (lf 6641602578041397330052) (lf 1925327) (lf 68727060930661) (lf 3309935))) (node (node (node (lf 13221601413) (lf 14228455508) (lf 13221601413) (lf 13221601413)) (lf 3288719377) (lf 50583239802900) (lf 2056439)) (node (node (lf 46732801122323) (lf 14227955796) (lf 46732801122323) (lf 46732801122323)) (lf 16845873339) (lf 139103322218709) (lf 9445872513900345000124)) (node (lf 8117288054694580748428) (lf 6778691653) (lf 495453140528414790) (lf 3309863)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 139104396091597) (lf 13087408144))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 14564384967) (lf 16980549845)) (node (node (lf 14295408773) (lf 126458870415456) (lf 14295408773) (lf 14295408773)) (lf 68723570810909) (lf 15101255887) (lf 141304358969585)) (node (lf 1297089471455658000) (lf 6912925767) (lf 66527500755045) (lf 3350935)) (node (lf 876591) (lf 1695943) (lf 69826438291503) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 12214689846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 29140413874196) (lf 6241869907) (lf 16712130777)) (node (node (lf 1761431) (lf 131956831289446) (lf 1761431) (lf 1761431)) (lf 8523341871) (lf 6510313552) (lf 3252619)) (node (lf 1368227) (lf 57179302821896) (lf 132506789388457) (lf 3195229)) (node (lf 7315234853) (lf 7584096337) (lf 9372022478413690945710) (lf 12214255651))))) (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 12684992677) (lf 123709085573265) (lf 62129722695729)) (node (node (lf 95118293049477) (lf 139650191573046) (lf 95118293049477) (lf 95118293049477)) (lf 9002857884217955877012) (lf 2056411) (lf 8523849851)) (node (node (lf 14429642899) (lf 16108052592) (lf 14429642899) (lf 14429642899)) (lf 140200551866551) (lf 9445746396616225063072) (lf 3350935)) (node (lf 55528894341157) (lf 745549) (lf 1117024664621449384) (lf 3309923))) (node (node (node (lf 873787397950718084) (lf 16107462768) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 14430150867) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039991) (lf 68725718491165) (lf 68727731888189)) (node (lf 12550643867) (lf 565315) (lf 130307497435301) (lf 3293467)) (node (lf 56628540137479) (lf 6241787981) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 1105927) (lf 1376363) (lf 1105927) (lf 1105927)) (lf 11216124826914795126800) (lf 8117540287063797563540) (lf 2056403)) (node (node (lf 10182981046450943836164) (lf 139652204838996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4094124061) (lf 139103053717709) (lf 8523825262)) (node (lf 1319067) (lf 55531042021381) (lf 128108608413863) (lf 3260715)) (node (lf 128104984289447) (lf 1695823) (lf 130307497500845) (lf 15771762704))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 12550840499) (lf 136903762043093) (lf 17114800375)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (lf 103915996946589) (lf 2089185) (lf 141304224686305)) (node (lf 1843361) (lf 56630687883271) (lf 66528037642341) (lf 3293511)) (node (lf 1532077) (lf 16040714383) (lf 140203907735783) (lf 126454307012636)))) (node (node (node (node (lf 286739) (lf 14362632278) (lf 286739) (lf 286739)) (lf 15906218125) (lf 132505178579089) (lf 508967238012370992)) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (lf 34638307581975) (lf 68725987057755) (lf 8523833403)) (node (node (lf 10805764245) (lf 16913358972) (lf 10805764245) (lf 10805764245)) (lf 17114325175) (lf 15504023779) (lf 3293453)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 876643) (lf 3244397))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 14430134419) (lf 679987)) (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 136351657132200) (lf 123709890978005) (lf 68727664771132)) (node (lf 1286173) (lf 1614019) (lf 9003056068993060733092) (lf 3178789)) (node (lf 127005338443943) (lf 7315628109) (lf 110016824881924623630630956) (lf 85771570872336))) (node (node (node (lf 2617434119) (lf 16912810108) (lf 2617434119) (lf 2617434119)) (lf 97318390276241) (lf 9003002018649834291348) (lf 1728691)) (node (node (lf 14295408787) (lf 14362173526) (lf 14295408787) (lf 14295408787)) (lf 4094074925) (lf 9298167940976811344076) (lf 69827176546366)) (node (lf 1237135) (lf 125908377182341) (lf 9076870068535266394278) (lf 3211569)) (node (lf 11342749833) (lf 5302181903) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 92918464454791) (lf 12214362166) (lf 92918464454791) (lf 92918464454791)) (lf 12550824083) (lf 16711885015) (lf 17114783975)) (node (node (lf 1252030384766599174) (lf 15772450916) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 851282596235411612) (lf 17114521807) (lf 1157564759124345056)) (node (lf 15100813457) (lf 127008023044231) (lf 13282196226605860044900) (lf 3244363)) (node (lf 1925307) (lf 5436465169) (lf 140203907735727) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 1080978823360118928) (lf 141303419347177)) (node (node (lf 13892706439) (lf 15302418532) (lf 13892706439) (lf 13892706439)) (lf 34088551759894) (lf 53332555767885) (lf 16980599003)) (node (node (lf 14563844233) (lf 138554572243056) (lf 14563844233) (lf 14563844233)) (lf 4228358177) (lf 59930430971941) (lf 3293461)) (node (lf 125905424130181) (lf 1925325) (lf 1925347) (lf 3244399))) (node (node (node (lf 9463472261) (lf 12215189558) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 51132995624981) (lf 2007267)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8254890043) (lf 121510733455517) (lf 139104127525053)) (node (lf 3394345040695296950284) (lf 1613893) (lf 61029942616103) (lf 3326245)) (node (lf 127005875364007) (lf 15906513101) (lf 139104396091621) (lf 98965710602256))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 797232803100295312) (lf 47834259308566) (lf 16712114389)) (node (node (lf 10537312389) (lf 138552827412566) (lf 10537312389) (lf 10537312389)) (lf 8389107757) (lf 15101288663) (lf 141304359002361)) (node (lf 53328528777233) (lf 5839118407) (lf 9076870067985174806694) (lf 3211583)) (node (lf 385069) (lf 1712335) (lf 69826572574799) (lf 98966515908636))) (node (node (node (lf 11342520453) (lf 123157516910646) (lf 11342520453) (lf 11342520453)) (lf 33538661720085) (lf 16711950553) (lf 16577781943)) (node (node (lf 14429642899) (lf 139653278580836) (lf 14429642899) (lf 14429642899)) (lf 8523341883) (lf 1144037465285902542) (lf 3187075)) (node (lf 417827) (lf 7047012421) (lf 136905372803303) (lf 3162451)) (node (lf 4094042157) (lf 7583965261) (lf 131407143362735) (lf 1376419)))) (node (node (node (node (lf 1335431) (lf 1925155) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9076653868811560468630) (lf 53332555702301) (lf 16846119099)) (node (node (lf 972865490509791368) (lf 139654889193596) (lf 972865490509791368) (lf 972865490509791368)) (lf 4161241120) (lf 486445941139456036) (lf 3227927)) (node (lf 8412526040113556504708) (lf 1794243) (lf 62129722662989) (lf 3342703))) (node (node (node (lf 11074183301) (lf 14362673238) (lf 11074183301) (lf 11074183301)) (lf 7583703087) (lf 46734747664404) (lf 2023651)) (node (node (lf 29139004465157) (lf 15772319828) (lf 29139004465157) (lf 29139004465157)) (lf 12550824091) (lf 123709890928797) (lf 9445872513899808129212)) (node (lf 8117414157133615939732) (lf 5704818693) (lf 495453140528414758) (lf 3326247)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 139104396091565) (lf 116557896908816))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 3557187603) (lf 14430134471) (lf 16980549813)) (node (node (lf 14295670933) (lf 15033262176) (lf 14295670933) (lf 14295670933)) (lf 95509714816837451367415836) (lf 17114603735) (lf 141304358969569)) (node (lf 1319069) (lf 5839052807) (lf 7047274597) (lf 3178821)) (node (lf 483363) (lf 16040714439) (lf 69826438094895) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 15772074038) (lf 86321394720901) (lf 86321394720901)) (lf 32988905898004) (lf 8255152219) (lf 17249018101)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 69823216705591) (lf 6510313504) (lf 3260675)) (node (lf 1466531) (lf 57179973926920) (lf 136905372803241) (lf 3277149)) (node (lf 7315365933) (lf 6510223377) (lf 1974385) (lf 12215148598))))) (node (node (node (node (node (lf 155655) (lf 14227767331) (lf 155655) (lf 155655)) (lf 11611185293) (lf 132505178595473) (lf 62129722499121)) (node (node (lf 112710479093893) (lf 14227767363) (lf 112710479093893) (lf 112710479093893)) (lf 1499191) (lf 1794203) (lf 8389615707)) (node (node (lf 12282159239) (lf 16643981419) (lf 12282159239) (lf 12282159239)) (lf 17114325179) (lf 1859683) (lf 3211529)) (node (lf 55528894275589) (lf 647235) (lf 1925227) (lf 3342691))) (node (node (node (lf 1089541) (lf 16643981347) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 14698586323) (lf 1007667)) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (lf 1482921) (lf 105180088500219139439820828) (lf 68726792364093)) (node (lf 14698127515) (lf 581699) (lf 9003074085041039229124) (lf 3178785)) (node (lf 10846928735012479320070) (lf 7315529805) (lf 68726792429645) (lf 3277179))) (node (node (node (lf 1543577607) (lf 1925288) (lf 1543577607) (lf 1543577607)) (lf 97318524493969) (lf 9003002018649834406036) (lf 2056371)) (node (node (lf 10182981059645083369476) (lf 123159664394326) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 8389107771) (lf 121510330736797) (lf 69827176546366)) (node (lf 10403111055) (lf 97926681115943859833552900) (lf 127008828350631) (lf 3309867)) (node (lf 11342766217) (lf 5436465223) (lf 8855504637150434525356) (lf 131951059927056))) (node (node (node (lf 1140924423) (lf 136351522422836) (lf 1140924423) (lf 1140924423)) (lf 12148170899) (lf 14564384981) (lf 16712130791)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 139100905971885) (lf 17114554583) (lf 141303956250849)) (node (lf 10805813393) (lf 98531217821735768159698950) (lf 7584161893) (lf 3342663)) (node (lf 1925293) (lf 1712209) (lf 132507192058063) (lf 10469859356)))) (node (node (node (node (lf 548883) (lf 15033172003) (lf 548883) (lf 548883)) (lf 8707709976289488437388) (lf 132506252353681) (lf 508966138500743216)) (node (node (lf 11745239183) (lf 15033172035) (lf 11745239183) (lf 11745239183)) (lf 34088551858214) (lf 53332555816989) (lf 8255135803)) (node (node (lf 1777815) (lf 17046683755) (lf 1777815) (lf 1777815)) (lf 17114325167) (lf 1876069) (lf 3178773)) (node (lf 95119098552453) (lf 1695949) (lf 1007723) (lf 3309933))) (node (node (node (lf 2483200005) (lf 17046683683) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 14698569875) (lf 67076786634802)) (node (node (lf 5570224147) (lf 17046683715) (lf 5570224147) (lf 5570224147)) (lf 1531963) (lf 139103322218715) (lf 68726725247036)) (node (lf 33537319477269) (lf 1630403) (lf 9003074083391570215076) (lf 3195173)) (node (lf 127005875314855) (lf 3984911095072614285324) (lf 110016382146554406048989228) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 17047027838) (lf 4764917767) (lf 4764917767)) (lf 132503030833321) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 99516339626131) (lf 15772336214) (lf 99516339626131) (lf 99516339626131)) (lf 4094074909) (lf 9298167940976811344028) (lf 17249067259)) (node (lf 855771900466610318) (lf 954875284410613892) (lf 8781695141208057757862) (lf 3244337)) (node (lf 15637815465) (lf 7449731087) (lf 69826572574823) (lf 10469269532))) (node (node (node (lf 11342520455) (lf 13087719478) (lf 11342520455) (lf 11342520455)) (lf 6863008549520194945170) (lf 136904298930389) (lf 17114783959)) (node (node (lf 1252047976952643590) (lf 131956697071716) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1135011022429913260) (lf 1761487) (lf 1157564758855909600)) (node (lf 1335331) (lf 963883583311200390) (lf 132506789404901) (lf 3260747)) (node (lf 1053944579064430754) (lf 62128917192783) (lf 132507191861423) (lf 138548935098396)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 13892968591) (lf 15435874371) (lf 13892968591) (lf 13892968591)) (lf 12282388647) (lf 68725987057749) (lf 16980598971)) (node (node (lf 1777813) (lf 139654083887216) (lf 1777813) (lf 1777813)) (lf 4228259873) (lf 57731139018789) (lf 3326229)) (node (lf 125906229502117) (lf 1695939) (lf 2056427) (lf 3260783))) (node (node (node (lf 13221568645) (lf 1376323) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 51132995510293) (lf 2007251)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 12819341499) (lf 139103053766813) (lf 9445872513900345131228)) (node (lf 103914654638229) (lf 5704884293) (lf 57731273252903) (lf 3211559)) (node (lf 127005338427527) (lf 14027432077) (lf 132507057823949) (lf 100065222246416))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 5839044630) (lf 16712114357)) (node (node (lf 12147990677) (lf 139652339056726) (lf 12147990677) (lf 12147990677)) (lf 8389107741) (lf 17114603739) (lf 141304359002353)) (node (lf 6509830173) (lf 6912860231) (lf 1908841) (lf 3277119)) (node (lf 483373) (lf 16040730831) (lf 69826572574767) (lf 100066027552796))) (node (node (node (lf 11342585993) (lf 125356540198966) (lf 11342585993) (lf 11342585993)) (lf 32988906012708) (lf 1117015867454570708) (lf 16577650871)) (node (node (lf 1237127) (lf 15435915366) (lf 1237127) (lf 1237127)) (lf 4228309039) (lf 1843297) (lf 3195139)) (node (lf 811043) (lf 7047094343) (lf 132506789404841) (lf 3277139)) (node (lf 7315267629) (lf 62128917192781) (lf 8855513644349823500462) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 1335403) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282405033) (lf 68725987057693) (lf 9372081034554964132026)) (node (lf 1269787) (lf 4161142816) (lf 468429893160960036) (lf 3277079)) (node (lf 1368103) (lf 1053962173398220994) (lf 62129722662957) (lf 3252619))) (node (node (node (lf 13221666949) (lf 15033761888) (lf 13221666949) (lf 13221666949)) (lf 3288702993) (lf 50583239688212) (lf 2023635)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 9224227824150620029082) (lf 139103322218701) (lf 9335178535360133824700)) (node (lf 8117414157133615939724) (lf 6778560517) (lf 468430992672604198) (lf 3162411)) (node (lf 97318121824421) (lf 15906611405) (lf 132507057627309) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 14430036119) (lf 16443547861)) (node (node (lf 99516339626117) (lf 15772418144) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 1843415) (lf 141304358904033)) (node (lf 10805813393) (lf 6912794631) (lf 66528037642343) (lf 3342661)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 110620845065368920025317422) (lf 117658213859356))) (node (node (node (lf 112709673787525) (lf 131953610063926) (lf 112709673787525) (lf 112709673787525)) (lf 12685058213) (lf 549489738181656602) (lf 17249018089)) (node (node (lf 14429642887) (lf 138553901154406) (lf 14429642887) (lf 14429642887)) (lf 69823216672815) (lf 6510215200) (lf 3293443)) (node (lf 1859747) (lf 57179973910536) (lf 1117024664621465828) (lf 3293533)) (node (lf 11879686309) (lf 7583965201) (lf 62129856946257) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1142348c58f0d21 0xd84228491f86b6 0x248e34286c89243 0x4e2492c41908a5) (w 0x10e2493c205040e 0x1b22494c6a90c4a 0xef4044492b8c4a 0x1b0431986bc925b)) (q (w 0x14ac31a85308d7b 0x1bd4396818a8a57 0x1532298c0110de6 0x1b1a360c6410c96) (w 0xfc1a8492f8b9e 0x1adc22184470b6a 0x24c6213865b0d2a 0x24ce36486270521))) (q (q (w 0x111249ac62d08a5 0x111a222c44d0c6e 0x113632d86b70c8a 0x1ada49bc2590521) (w 0x24ee32d89398d26 0x4e249ec4190875 0x9249fc123019e 0x24e24a0c0f101ee)) (q (w 0x217249cc6510daa 0x250e43288690b6a 0x22fc46185b5116d 0x251e31d86b6928b) (w 0x111a4a4c5090a75 0x16d449d494b81ba 0x2124427884d1082 0x1e943b5494d9076)))) (q (q (q (w 0x20ec238883e929f 0x254e34986ba92a3 0x1a024aac41908a1 0x195434049578ca2) (w 0xa9c154884a92b3 0x25760b2811c92b7 0x21aa4afc6d50d01 0x258e42c896189e2)) (q (w 0x11424b2c55f0c19 0x18a428f49678c52 0x25ae2da852692d3 0x1b124b6c6850d89) (w 0x25c6228896f8c4a 0x1b1a4b9c4190879 0xaac43349758d0a 0x1ae24bbc95b1066))) (q (q (w 0x198c4a549798d26 0x64c47681ee9297 0x1b220c6c179031a 0x25f6342897b85f2) (w 0x23624bfc6d912a5 0x1c6c07649818ab6 0x26160ae814e9307 0x261e3f682ab0fa5)) (q (w 0x26263ea80dd0fb9 0x9ea4c5c71b01dd 0x86c147498d84b2 0xbc418f421b843e) (w 0x12242cc86be843f 0x96c3628300931f 0x37441949918c4e 0x16d435e49939076))))) (q (q (q (q (w 0x1c063808720932b 0x1c86328865b1181 0x23124cbc65b10ad 0x265a4ccc86b01ba) (w 0x1e043b849978cba 0x266e0ef838d0e8e 0xf361e683cf12e1 0xf3e0ef87050e91)) (q (w 0x111a3a4c63708c1 0x24ac2284971884a 0x267e315851e933b 0x2686174865d0d75) (w 0x1c724d1c15d0239 0x36442b471d8f3e 0x1b2a4c4c98901ae 0x196c22349a58b9e))) (q (q (w 0xa8c42849a78992 0xa8441a49a99066 0x26a64d482a71357 0x1f4c4d6c2a30fad) (w 0x1c8e3828722935f 0x22a641488a90049 0x26c642282a310f5 0x26ce15182ab1101)) (q (w 0x26d626585bb0d79 0x9ac4dbc1230169 0xc140f749b981a2 0x26ee3268460860b) (w 0x213a4dec1690239 0x1a2c36449bf8556 0x270e316843c9383 0x14123a3c74703bd)))) (q (q (q (w 0x12ec4bf49c58986 0xaac47149c78cb6 0xee41cf49c9907e 0x18e435b49cb8902) (w 0x273e2e686ca939b 0x25024e8c92b08a5 0x250607d880d111a 0x274e24f82db0d59)) (q (w 0x275606d80cd0049 0x275422489cb088d 0x1214367869e9397 0x272a242c1eb03d2) (w 0x1a1435646cf884a 0x275617c828e9397 0x13d24ebc2d11395 0x53c1ed8487890e))) (q (q (w 0x1a7634e864e93b3 0x13fa4edc62d04f1 0xb4435649dd87f6 0xe344a7879293bf) (w 0x25ea4f0c5df129f 0xa3a4f1c9d50c4e 0x1e7c37c49e584b2 0x27a6008874313cf)) (q (w 0x149c29682090b91 0xb8417381ee93d7 0x444f3876c85c3 0xd344f549e7871a) (w 0x27be12c827693db 0x10e24f8c6230a39 0xcd421c49f38676 0x27de2e0852893eb)))))) (q (q (q (q (q (w 0xa3a4fcc2f913c9 0xbac0f749fb8c56 0x27fe0a189fd85c6 0x14a2381c7050e05) (w 0x18a428d47058382 0x9a43274a018872 0x281619a85269407 0x1a143544a078872)) (q (w 0x282e1fd84fa9413 0x10ea506c6950c9d 0xdba507c499017e 0x284e1ed8a11865e) (w 0x285643b859b10fd 0x285e12c82d104f1 0xe7a50cc3fb0a01 0x187c30c83d30b7e))) (q (q (w 0x80c30b4a1b865e 0x18cc34042038c3e 0xc72319c6d308b6 0x80c2e54a1d85a2) (w 0xf6c1b74a1f8c2e 0x8940e181ba9443 0x289634d81ee9447 0x1aaa513c2d10641)) (q (w 0x8e41904a298b46 0x28b612c82929457 0x10fa517c40109fd 0xf9c2804a318676) (w 0x1a1424b89de9467 0x1bec37c8010946b 0x1bee32985268df3 0x66a51bc59b0d51)))) (q (q (q (w 0xcec42e4a398082 0x28f61e7879c9477 0x1aa251fc33b10ed 0x2dc21f4a418756) (w 0x29160d681ee9487 0x14024f4c9e903bd 0xcd42964a4787fa 0x189c13c4a498302)) (q (w 0x2936136864e9497 0xfec1bc469b8d36 0x1d0e3a181de949f 0xe32528c6230a35) (w 0xb7c0f7476d8eda 0x189435642df85ca 0xde2529c43905cb 0x280a52ac33b0ace))) (q (q (w 0x70c0f781bb0d2e 0x5ec30f8203044a 0x29661fd8a5494af 0x210252dc499087d) (w 0x286252cc84914b2 0x2cc1374a5d8932 0x297e0a4809c8167 0xafa530c07d0285)) (q (w 0x170c29442bf824a 0x299619a843c94c7 0x10e2533c6270d91 0x1bcc0084a69892a) (w 0x126427e46f38dea 0x29ae07384568deb 0x1b4a512c5971449 0x5ec5114a6d8d26))))) (q (q (q (q (w 0x29be24c87d69447 0x8842ef82f51479 0x111a51ec6c50d92 0x14b2538c0b70912) (w 0x18b422a4a73869a 0x29de0308a1094eb 0xc8253cc1230279 0x28253dc7b70486)) (q (w 0x189c3564a7d8102 0xd342224a7f84f2 0x2a0e06889b69503 0x10424dcc4291371) (w 0x59c04e80a30106 0x2a1e33c8976950b 0x27a52ec15714b9 0x28e42934a8980e2))) (q (q (w 0x14b251cc5c113ee 0x9bc00a819b069e 0x28e41cf86950c9e 0x2741db8410802b) (w 0x10ac1cf43b78146 0x20ea00aca39002a 0x7ac367801514b2 0x1b840dd81e103d2)) (q (w 0x11b41b486810556 0xcbc1a9866702f6 0x9c42a3854500c2 0x28a00ac2a5150e) (w 0x13242234a3980ee 0xcbc00a8a2094b3 0x49c09e401580c2 0x2a36155884c9517)))) (q (q (q (w 0x10645074015802a 0x543288a8c951f 0x2a4605f8278802b 0x25ec3eb4a9385b6) (w 0x95c0598a93130a 0x8ac22e84850c9e 0xaac0dd81e9045a 0x9c4350806102f6)) (q (w 0x1841978a210d0a 0x19f42a38667054a 0x25ec438445d802a 0xdbc0bd846d0d9e) (w 0xdbe1ed8061065e 0x7ac242c2ab0375 0x1840bd82a506de 0x117400a86850cfa))) (q (q (w 0xcbc22f8a2086df 0x1aaa1b7c36f00c2 0x26fa22ec5a305b2 0x1f4544436f86de) (w 0xae615c82ee88bf 0x20d22a3c62508a1 0x2a4e15286cf8556 0xdbc27880611425)) (q (w 0x58c051436f950e 0x28e61298a389427 0x121254ac1630f99 0x256254bc06102f6) (w 0x18cc5104a9988e6 0x2a6441d4633865e 0xaa44eb88329443 0x2a5c0d68a21092e))))))) (q (q (q (q (q (q (w 0x199c2a2836f054a 0x6b4319884f002a 0xdbc1528a970456 0x15242a280610cce) (w 0x8ac1528484802b 0x1840bd89bf0c66 0x121616886aa86df 0x15241b746338b36)) (q (w 0x14a21b7c6670a8a 0x109422445458776 0x272633c89c893af 0xdbc4df86dd002a) (w 0x288625186ac86df 0x24f254bc62b0a39 0x186254dc0bf0946 0x1b3254ec61f076a))) (q (q (w 0x14ea366c53b0c46 0x28a54fc4550c52 0x173c3624aa1811e 0x2a96251843a9547) (w 0x199c2b8850d0aa1 0x2aa60408142954f 0x110a555c5f303dd 0x1a145104aad8692)) (q (w 0x2abe1ee85f89443 0x2ac62ec85db1335 0x1532559c6290a7d 0x188c29d4ab58a1a) (w 0x2ae651d843c956f 0x154255dc59b0d55 0x2acc22a4abd86a6 0x2b061ad8456957f)))) (q (q (q (w 0x1ae2561c1250279 0x173c45c4ac58b6a 0xd6c22a4ac7917e 0x2b2e02b85509593) (w 0x1b4a566c0dd0891 0x19b42aa8acf8c86 0x2b4e336855095a3 0xdfa56ac33506fd)) (q (w 0x19cc2aa4ad787fe 0x198c2128acc95b3 0x2b761da850495b7 0x1532381c7030021) (w 0x19cc2a84adf8cda 0x28a570c50d0ade 0xc2c1824ae3811a 0xffc2e7860c860b))) (q (q (w 0x2b962e7860a8617 0x14fa573c3ff0c1d 0x2bae1ad8ae98a12 0x16602a80590139) (w 0x2a92576c4bb088d 0x14342a54aa5817e 0x2bc601b844895df 0x2bce35b86430a5d)) (q (w 0x9ba496c03b1259 0x165c34f426f82fa 0x17ee2c985fa8d3f 0xdc22fbc5930bed) (w 0xcc42184371865e 0xd3e196834e8863 0x6ea1a8c32d06a1 0x5ec0de41bb82f6))))) (q (q (q (q (w 0x17e62c985f8837b 0x17222e3c5910b8d 0x16442e545c98b22 0x66e0bc819a8b97) (w 0x2ca0cec1790339 0x119c56d40b3857a 0x2abe2c98aae857b 0x16ca2d5c5890b55)) (q (w 0x16242d845b38b12 0x16be2c485ae8b63 0x69a2d6c5890b59 0x5cc0d441a782e6) (w 0x108e19484228353 0xd9a1a3c325068d 0x5c40c44367864e 0x17862c585e08313))) (q (q (w 0x177a2f1c58b0bc5 0x163428545df8b16 0x62e0b8818a8a17 0x298a4fbc65913ed) (w 0x59c22f4a638cb2 0x29ce32f8a7288bf 0x2baa566c6631599 0x19645794adb8aba)) (q (w 0x286e0f38a1a95d7 0x27b2498c39d1261 0x162c55849ed8cbe 0xc2e2b0830a9563) (w 0x14c24c8c2591321 0x1bfc008453182e2 0x1bde37b80108dff 0x77a008c6fd0021)))) (q (q (q (w 0x1d040ef46fd8e7e 0x77e3a281de8e7f 0xe323a0c7690719 0x1dbc1c647458ed6) (w 0x1dae3b8838c8ed3 0x108a1c6c7730719 0x1dd4211476f8eee 0x1dc63c1850a8847)) (q (w 0x142a3b9c7870a15 0x1e9c348450b8f0a 0x1dde3d586908eeb 0x1a423c1c7a90d21) (w 0x1e8c38c46918f42 0x1bf63d186fc8e33 0x108a3a0c7a30e81 0x1e8c34844238f46))) (q (q (w 0x1cbe3d2872e8d23 0x1bda3bdc7a50ef5 0x1e9439f46f78f4a 0x1d163d287448e7f) (w 0x1cc2388c79f0e21 0x1e7c39c47318f3e 0x1d8e3cf87628e73 0x1e5a3b8c79f0ee1)) (q (w 0x1e6400847858f32 0x77e3cc81de8023 0x1c223b4c7990ed1 0x1e0438647098f02) (w 0x1c563c087148e1b 0x1d92392c7810e49 0x1e043bf47658f02 0x1bfe3c086fe8eff)))))) (q (q (q (q (q (w 0x1d623b5c7810ed5 0x1d6c39a47598eb6 0x1cf63ad873c8e6b 0x1d4238bc75b0e2d) (w 0x228401247518eb6 0xe5e1cb80248eb7 0x92198c3310049 0x2004012432d865a)) (q (w 0x1e1e44f80248f03 0x92191c3230049 0xccc012432f865e 0xe461c880248667) (w 0x921cec39d0049 0x225401247979072 0x1e7e44480248f33 0x923d0c8ad0049))) (q (q (w 0x229401247a39162 0x1e9e44680248f4b 0x923d4c86f0049 0x224401247ab9132) (w 0x20e642a80249003 0x923ddc7bb0049 0x8c1cf40258fb6 0x1f6e402839e8047)) (q (w 0xe7a00cc019073d 0x20843ed401f803e 0x1d6e410875a873f 0x1e02059c17d0165) (w 0x207c3c3478182de 0xc8e40183228f0f 0x1dca199c17f0665 0x5dc285477382ee)))) (q (q (q (w 0x1dc60bb87708a17 0x1e623cbc7f50f2d 0x20243cf4799902a 0x1e8641687a08f3f) (w 0x1e923d1c8310f45 0x20343d347a5904a 0x1ea63fe87a88f4f 0x20023d5c8190f55)) (q (w 0x1fe441c47db9022 0x1ec63d887ba9003 0x24c2012c7d10049 0x166429747bb8726) (w 0x112424486490d5e 0x9da402c65f088a 0xb443f74839933e 0x96c4f44855859e))) (q (q (w 0x8c454486f84ba 0x22264848019003e 0x6bc446c6750aa1 0x1a5c12782ec9123) (w 0x16d435e86b70c42 0x185a44ac57b0cb2 0x7a44cc5b70812 0x1aea44fc4d709c2)) (q (w 0x22962e388a18416 0x1114456c3bb0c8a 0x12ec226865b088e 0x24c612c82789163) (w 0x1e5a579c2cf0641 0x2b9a57ac0cd01b6 0x217a57bc2430b36 0x179430c4af986b6))))) (q (q (q (q (w 0xd7437c4afb8aee 0x2bf622984570842 0x2bfe43285cf10bd 0xc7a580c33b11e9) (w 0x159443f4b038486 0x15a447a4b0590ee 0x2c262b48876960f 0x2452585c569116d)) (q (w 0x23ea586c8f30aca 0x1f52587c55b0aca 0x1ada588c2d105ae 0x110c1dd88a5914a) (w 0x12ec32d893b0d26 0x2c562b4885c9627 0x1e5a58bc56911e5 0x2b9a079c0fd01e6))) (q (q (w 0x6bc2a64ae78ad6 0x2c6e19a844a9633 0x8c611382310139 0x279e20e841b13cd) (w 0x9e258ec3fb06fd 0x17e42aa4b1f9386 0xfbc1fb838c9643 0x2c962ce86089647)) (q (w 0x183a593c64508c1 0xafa4c7c501131e 0x1a0c35d426584ca 0x10b408280b4857f) (w 0x33c09182671653 0x1dac3c785b29657 0x2cbe1308290965b 0x13f2598c48b0871)))) (q (q (q (w 0x139c4444b338916 0x2cde3168290966b 0x1d4a59cc6970d75 0x13f216ec2dd03be) (w 0x39c4994753891e 0x173c29d4b3b88c2 0x189c1474b3d8a12 0x1a3424a899a967f)) (q (w 0x1b2c36484fb0baa 0x7c3d14b419382 0x2725a1c9110032 0x2aea5a2c08d0102) (w 0xec1a84b478d0a 0x1aa25a5c3bd1693 0x97c3174b4d8b1e 0x2d3e34486ac84bf))) (q (q (w 0x85c36342cb8596 0xc9421c4b51842a 0x85c3654b538652 0x1e2c2d84b55842a) (w 0x2d425abc5890e82 0x2cfe10a8213167e 0x16c25acc6fd0e95 0x16245a64b5b83ee)) (q (w 0x2d760fa86ae969b 0x2d7e2d383411401 0x14fa5a7c2c7169d 0xd044f34b61809e) (w 0x2d8e5a9843b087e 0x147a5b0c04d16c1 0x13c448e4b658062 0x2da62f2861e96cf)))))))) (q (q (q (q (q (q (q (w 0x1db25b5c5090a35 0xeb42904b6d87d2 0x2ac2114b6f8752 0x1aea211c43508f6) (w 0x1e425b8c2850c8e 0x2d6e2c48b5b079e 0x2dce2c7858b0d89 0x2dd617a868d0d91)) (q (w 0x2dc25bbc3ad0a35 0x14245b04b718cba 0x2dee2cc86b696f3 0x2df627f83c90d89) (w 0x2dfe2d481f50d55 0x18ba5c0c2f50639 0x1aaa5c1c6a30a22 0xff41bf4b8594a2))) (q (q (w 0x16a44f88b7e970f 0x2e260da829c96ff 0x64011801f0f31 0x2d760fb8b5c9717) (w 0xa725c6c0b70279 0xe9c5004b8f8216 0x163428d4b918746 0x1a343634b938b12)) (q (w 0x24420380a0972b 0x1eb426487ca972f 0x254e36b89529733 0x1e3c2d74b9b8cba) (w 0x1e742ef4b9d8ed6 0xd9c3b1876c973f 0x2e061638b808ec7 0x1e9a5d0c2fb063d)))) (q (q (q (w 0x233c0118019003e 0x2e963ab83009747 0x1afa5d3cb751335 0x1a544444ba98d2e) (w 0x11241dc83509757 0x1a5c35c4bad888e 0x112419a837a975f 0x2ece00c83509763)) (q (w 0x2d0a598c41b1661 0x23125a1c9110046 0x11942234bb589e2 0x13c44574bb7884a) (w 0xf4e1e984109773 0x13f21fcc3f90a01 0xff427f4bbb893e 0x2efe24b8882977b))) (q (q (w 0x2f0624b859b1401 0x39607180e50049 0x2414011801f0f49 0x34e06980e49787) (w 0x6ea072c2f91265 0x6ee2a8854b045e 0x1b4a499c685125d 0x92c51281ef060e)) (q (w 0x17ac50f4bc584a2 0x2f260418142978f 0x2f2e2dd84c51275 0x2f36125808f0141) (w 0x2f3e2f6830f0da5 0x187a5e8c08d0139 0x1cd40c44bc5978a 0x2f561f484fe97a7))))) (q (q (q (q (w 0x2f5e19c85a70a35 0x6a25eccb53110d 0xeec1a84bdb8e72 0xc9c192837897bb) (w 0x2f861ab837897bf 0x24a62d383411251 0x74a5accb590489 0x68c1474be380ca)) (q (w 0x6941494be585ee 0xf241e3853a97cf 0x2fae1a9837897d3 0x14fa5f6c7930bc1) (w 0x1aba1b1c363034a 0x7ec0c44bef8b32 0xdbe1b7854c97e3 0x2fce33286c30a96))) (q (q (w 0x133e2698393099d 0x134e008871f01d9 0x22a5fac0eb0351 0x22e05080a3006a) (w 0x112237ac1570de9 0x19c45364bf78caa 0x3c407b879697f3 0x2ff637286b697f7)) (q (w 0x11125ffc4310c9d 0x16d435b4c018976 0x301609187969807 0xdea603c59b1709) (w 0x15c1b84c098676 0x15602a8aca9817 0x146a565c2d1180d 0x15944244c0d8b32)))) (q (q (q (w 0x15240de4c0f9082 0x1e5a2a4c061045e 0x10043074c1180d6 0x11841ed83709827) (w 0x17441ab853a982b 0x30662b18842982f 0x247a60dc0810149 0x15ac4244ab39566)) (q (w 0x32406a8796983b 0x152c00a854c983f 0x30862868528802b 0x1bea611c35b12a9) (w 0x272a612c5710a1a 0x10942304c2785ae 0x30ae1fd860e9853 0x199c2b8850d0029))) (q (q (w 0x30be2ea86c4985b 0xf42618c1fb16ad 0x17541aa83cd879a 0x30ce19d851e87a3) (w 0x10f261ac4290f2d 0x156428e4c378676 0x123427e4c398a12 0xb545ae83209877)) (q (w 0x5cc0ba828e96bb 0x194c286864e987b 0x31061558836987f 0x111a621c2f9115d) (w 0x1954622c443007e 0x312624b8b52988f 0x18ba50cc1571431 0xcac1948c4b84b2)))))) (q (q (q (q (q (w 0x309e2518c26989b 0x252a627c15709f9 0x15ac5274c5188e2 0x1dd2629c325064e) (w 0xbe417981f303be 0xc7413b832105ee 0x226c3ff82cf02ae 0xc721c5c2590716)) (q (w 0x1adc16086d71886 0x15a428d47758d7e 0x16642da88931887 0x20da62ac32b064a) (w 0x23c4ff4c57854e 0x27fe44e880300fa 0x114262ccc531145 0x214a62dc329064e))) (q (q (w 0x1c743a14c5d98ae 0x1ffc49b82c301de 0x1c76007800b1136 0xc7c0fa8b3f18ba) (w 0xad412f4c5f863a 0x2ee2630c32b0652 0x27262fc88b18be 0x50c4ff89fd0496)) (q (w 0x2f6462984891146 0x119c4438c491156 0x35403e8071023a 0x1f643dc81230646) (w 0x200c0a8815702b2 0x2ee24ffc0fb113a 0x223c4ff8c5f05f2 0x27fe4368c5b1116)))) (q (q (q (w 0x137c62fcc5b1115 0x9e24ffc9ff18c7 0x319e05f8c65859e 0x1941bd4c6984b2) (w 0x31b6339846098d7 0x1afa637c5250895 0x18ba638c65b0992 0x31ce19583290d06)) (q (w 0x2bb263ac7310315 0x7d416e4c778cb6 0xc7c18e8b3f18c2 0x50c01a811c98f3) (w 0x3104453403581aa 0x1a4c5e749ff93fe 0x31f61ed846098f7 0x1a0263fc4c5176d))) (q (q (w 0x194463f4c818cce 0x320e17c831c98ff 0x321622383b90891 0x9da643c5e90c35) (w 0x1a145514c8985a2 0x199c2ba86809917 0x323e2b88c80991b 0x24ba648c4b90889)) (q (w 0x1b9c3404c9385f2 0x14a264ac66908d2 0x1742304c978b6a 0x324e3428c9280bb) (w 0x284a64cc27f0a51 0x1ee44518253011a 0x1bc1f383fd07f6 0x60405b88048f73))))) (q (q (q (q (w 0x9e2509c27704f2 0x1c7416e4c9b816e 0x2cfc63081f50932 0x1ffc18f831d16a6) (w 0x296216ec2f91136 0x1ea38ec65b01b2 0x1224280813507fa 0xb3c42980c71296)) (q (w 0x77c3a387130e1a 0xc7459f8c6103ea 0x1444d87ff063e 0xbe408f8383001e) (w 0x1f644438467084a 0x221c21284670e3a 0x16350888b05ba 0x1ee21284670e39))) (q (q (w 0x1e1410e85350bbd 0x189c38f828f17be 0x39436486cb01de 0x1ec4438b5309f2) (w 0x17f400281570fb2 0xe1c17c86eb0dde 0x222c27b800f0016 0x316c44584f1115e)) (q (w 0x1f62005c86d1882 0x22ac002807b02ae 0x165dc844f12fa 0x2f7a007c06f0559) (w 0x224c2b488370f72 0x96463986b70cb2 0x315435e82e910a6 0x12643ec8c531146)))) (q (q (q (w 0x31244558b530912 0x229c4ff8005110e 0x317c005886d1882 0x2e1f384fa800b) (w 0x1aea063c6591805 0x1ffc63c411f8c8a 0x1af209ac2f91136 0xb3c49841f595ba)) (q (w 0x223a1c1c0b705bb 0xcc2002c00518c6 0x10b405a43878852 0x32e07a80cb04ce) (w 0xc82133c429088d 0x16d45d7442d82a6 0x1c4e10685c88e1b 0x2b123c2c50d0a59))) (q (q (w 0xbe418d47b98cb2 0x2b160b2850493ff 0x110c5a9c6450d6d 0x2ebe32d83b1076a) (w 0xa42514c2d51451 0x2f7e12c8bb985f2 0x300e12183ff0c19 0x1034624c0830149)) (q (w 0x18841eb861898ab 0x317e36b8c7a87af 0x1ffc5ac4c618cde 0x17bc30c489b9136) (w 0x318c627888e96b3 0x313e26487d90912 0x222a63cc1570639 0xca4193845109e2))))))) (q (q (q (q (q (q (w 0x31ee6268685115e 0x317462788ab10da 0x313c21c8886989f 0x313e19283290912) (w 0x214a64ec4970871 0x22ac4368c5718f6 0xcac1928c4298af 0x310e2cc8c41114e)) (q (w 0x2a443ec8c6113f9 0x24ec35e88870582 0x313c44e88030dae 0x96462d888b18ae) (w 0x5745c64c6190da 0x31341c587d9087a 0x223c00283250652 0x315c3508c4f18c6))) (q (q (w 0x31cc35f438b90da 0x96462b8c4f0cb6 0xe2c4434b8d90da 0x226a1c5cc43171a) (w 0x9dc0ac889b83e6 0x27f4108831d0636 0x2a4462687d90d1a 0x318c447889d1006)) (q (w 0xbe42fe825918ae 0x21b46218c61115e 0x111a548c38b0582 0x196c23384251936) (w 0xe2c1608a91110e 0x316c4458c57189e 0x223c62c886d04b2 0xe2e62088a718c6)))) (q (q (q (w 0x317209ac135115d 0x12645ec438b8716 0x2a46631888f0866 0x25c606e846712e1) (w 0x4d21c5c38b1125 0xba409e8b9b02a2 0x2a4421e87d9016e 0xca41388971110e)) (q (w 0x1a846278005064a 0xe2c32c8c5b1116 0x1643688a318ae 0x56418d82131135) (w 0x9dc3ba82f913f2 0x22bc35f868d0582 0x9646308c4d18e6 0x318c447800510a6))) (q (q (w 0x16d432c8c4f10da 0x314c62b838b1146 0x318c4478c41114e 0x4d61518836800b) (w 0x1afc1c5c5990c1d 0x1f6632c896a8eeb 0xa72436c6e51329 0x1b5c35b488b8cee)) (q (w 0x226e32c86930b6a 0x228e28d848916f5 0x110a4b5c2730c5d 0x24ea548c4bb0cb6) (w 0x1afa5bdc4bb0db2 0x81c0cd4b8d8912 0x4d609a800497b3 0x3106338830d0539))))) (q (q (q (q (w 0x1b7c1c78403178d 0x310e49a8292978f 0x7c00c80230f3d 0xc1c1324c4d917a) (w 0x7bc51282df04cb 0x1e7a627c2510496 0x4ea629c0c901aa 0x2a44f44c578106)) (q (w 0xa3c5f2829305e6 0x17a4124861893d3 0x115262cc6bd13fa 0x19b42a54c5d8832) (w 0x153c3398a1098c3 0x19d45014c638a9a 0x179433685529407 0xbf417f899a98e7))) (q (q (w 0x2566237895898f7 0x81464fc0410335 0x1adc32185290df6 0x328637085b5132a) (w 0x14ec29f821d034d 0x329628688909947 0x2ea260bc561182d 0x1c0a5d4c1ef13fa)) (q (w 0x294a653c0bb0182 0x15ac47d4ca9892e 0xc145fc4cab8ac6 0x82c15b81ee97f3) (w 0x2f0a656c6bb0d6e 0x9e25e1c9050032 0x3dc4d1486f90de 0x32c634289d2995f)))) (q (q (q (w 0x13ea659c2d90d59 0x134a65ac45106e6 0x9f412c825d0066 0x3292269c43704f2) (w 0x31d43a14ca58ae6 0x9dc0fd86ae98eb 0x7a41774cb785b2 0x14422a4cb983c2)) (q (w 0x322265dc0eb0526 0x1e0a65ec17102ea 0x32f43fb4cbf8ed6 0x330615587f2997b) (w 0x14fa661c35308ad 0x33160bb817306b6 0x1182663c4731599 0x173c29e4cc98202))) (q (q (w 0x5dc0b88c329997 0x333e2e68bf8999b 0x10e255ac1b51569 0x5b40514b8d971a) (w 0x25bc2294cd1881e 0x334e15387f292df 0x1e0600f80230f01 0x65c5314cd58032)) (q (w 0x33662b987f299af 0x336e2f2866d14d9 0x33760ba817313a9 0x166466fc2c10d7d) (w 0x140430783210912 0x1006121840102b2 0x13ea670c3ab06f1 0x1da43b74ce38912)))))) (q (q (q (q (q (w 0x337666e87fa99cb 0x3352673c3bb069d 0x33a640e84e909de 0x332e0bb81731995) (w 0x3392675c4971279 0x253c2f04ce588f6 0x253e1ee8a108bc3 0x334c65e4ced8a9a)) (q (w 0x33be6768890997b 0xe32678c2a30fe5 0x17945f94cf38eb2 0x33de24489f499eb) (w 0x9da666c5691999 0x5d40b487cf059e 0x33e666987f702e2 0x31c67dcccd1025))) (q (q (w 0x2fc3e74cfd8dca 0x1fdc24484c30876 0x2fc13d4cff99a6 0x334c3fb817502e2) (w 0x1754076896e9a03 0x1de438c86910e82 0x263423e83a90952 0x34004843b087a)) (q (w 0x206c3ff81dd02e2 0x33fc67e882309ee 0x5dc0ba862f0d06 0x20ac20c8cd30fee) (w 0x171a004cd01197a 0x1964348c3c1041a 0xb0435d86bd0286 0x1fdc0b8817504ee)))) (q (q (q (w 0x33c43fd496f99a6 0x1b6441789f919e3 0x1f3c00480b712de 0x33e467f8cfd1a02) (w 0x1a0c65e882b02e6 0x1fdc0bb81750c5e 0x32fa004c41919a6 0x13fc23e849507de)) (q (w 0x206c3ff81dd09fa 0x204c2ad8cc483bb 0x1b5c66d87b9102e 0xc5441781dd1046) (w 0x1fec61e89f905e2 0x9dc16087f30546 0x32f4415817102e6 0x5dc0ba862f0d06))) (q (q (w 0x1fdc4138009101e 0x9ea004c41919a6 0x334c3fb817102ea 0x26660800883bb) (w 0xb3c35d84c90f9d 0x1914225496f8582 0x334c4b787f6997f 0x20bc34982770cb6)) (q (w 0x32f4415817113f2 0x334c3fb8009100e 0x2a824b7c17502e6 0x33e603b8cc5848e) (w 0x10044c787af07ce 0x83409281ef0ad6 0x5746388143027a 0xb3c18a87cf0992))))) (q (q (q (q (w 0x9dc3f982c10626 0x203c41181dd016e 0x20bc34986d90dae 0x5cc61e896f13f2) (w 0x5c440e816f02ea 0x20ac00488070cb6 0x1fdc6608827197a 0x47c576400999a6)) (q (w 0x47e32d84710976 0x1f3a3d7c3d50a09 0xb0408f80d9059e 0x33c208fccd30fee) (w 0x1a2c31740098012 0x2bb61d284aa92df 0x151a665c55f1995 0x33fe5be8cfd878e))) (q (q (w 0x33d2680c3e709fd 0x29643e74cf58aea 0x32f44154a59816e 0x33761518cdc9a07) (w 0xd43c04d058fe6 0x2074261816909aa 0x33ea3c0c0091016 0x201c66088270cb2)) (q (w 0x207466a4cfb8cb6 0x3304666882699ab 0x330466588269a0f 0x40414987fa9997) (w 0x202c0ba817301ce 0x7d43c04d098012 0x1f3c261816909b6 0x202c08f8807017e)))) (q (q (q (w 0x9dc160827b0012 0x5d466987f702e2 0xea421b8ce4823f 0x13ec1bc862f0baa) (w 0x118441783530d8a 0x18ec32286830d26 0x1ffc0bb800d02ea 0x15ac004880b1036)) (q (w 0x361fd8cc1104e 0xfec0068ce30d75 0x9dc160811f101e 0x5c40ba8d0904f6) (w 0x208c006ccd30fee 0x30f4678411f99f6 0x24278880a82ef 0x1ae416082768f03))) (q (q (w 0x334c3fb817102ea 0x80412a47ff8b76 0x103411286bd04ab 0x152452b8a9d0766) (w 0x118414e82a300c2 0x1ffc32186450c8e 0x1fec67486770b76 0x20743c0882f05f2)) (q (w 0x47c67d80091016 0x47e684817705e2 0x16642e18ccf0c11 0x196440e816f12f2) (w 0x1526020834e82ef 0x1af429485270996 0x1a5c50147818cb2 0x152c55a845903de))))))))) (q (q (q (q (q (q (q (q (w 0x16642e186090b9a 0x332c40b850d0f02 0x5bc33b8177105e 0x33344098659103a) (w 0xb04235880f07f6 0x9ec05f87cf04ee 0x5d466088270ad6 0x47c233880702e2)) (q (w 0x334c3fb80091016 0x5de321878082df 0xc4c30785990d72 0x1f3c0b787fb187a) (w 0x9ec13b80bf0582 0x204c32c817102ea 0xfec2338807199a 0x202c2b5846b101e))) (q (q (w 0x3304413811f0012 0x5be4118cd30fee 0x9dc16081770f71 0x16d40ee80bf0f9e) (w 0x201c666881302de 0x5c40ba811f08ce 0x330441380091016 0x188208fccd30fee)) (q (w 0x320b7c5bb0812 0x3364409400d99f6 0x342338807199a 0x330441380091016) (w 0x3352006c11f1046 0x25e41df84e709da 0x5d413b82c10d76 0x202c66987f702e2)))) (q (q (q (w 0x332c41786930012 0x5de411800d102e 0x33040bb86590afd 0x7d2006c00d023e) (w 0x26d4674411f897e 0x334c3fb82cf0f9e 0xb0400680091016 0x1fdc0b8882b04ee)) (q (w 0x3665e817519a6 0x50c222865f1695 0xc544c74177888e 0xa8c3fd89e50626) (w 0x196437786930fe6 0x9dc68382c11026 0x5cc411856b07f6 0x3304413817102ea))) (q (q (w 0x203c0068cd30fee 0x1b5c682882e82e7 0x201c006846b02e6 0x340c004880b08ce) (w 0x7d632d8a5883bb 0x116600686d91a05 0x32f441586d702e5 0x3374417800d08b2)) (q (w 0x9ec16781f4801b 0x7740b8817504ee 0x201c2128cd30fee 0x340c004880b001a) (w 0xcac28540098fe6 0x5c61958770801b 0x1c4a0b9c32b0ee5 0x19545db41758782))))) (q (q (q (q (w 0x7d636b8cda83bb 0x2ba2195c66312e1 0x156c5bc44598ab6 0x5633380148a17) (w 0x1c32389c3b3175d 0x199c61f470d8cb2 0x1dce25987ba8ee3 0x2bda2acc5591679)) (q (w 0x128449447818ace 0x1f3e1cd8bc68f77 0x2cb23f9c6d91625 0x194c65047f78b12) (w 0x1ffe0f98b7e8ff7 0x154a403c57718b1 0x2d7a2a7c54f0c7a 0xe945c845538942))) (q (q (w 0x1fee2bc87fa9017 0x4fa1e8c3eb07a1 0xe32407c3b9077a 0x31ba409c48b092a) (w 0x1aec35e8b710c8a 0x205e07182e90992 0x1914225804117b9 0xba44d08b710d7a)) (q (w 0x206e32d84c901c6 0x279c345896b0879 0x7ec015804916ae 0x11641bc837b074e) (w 0x142428d851f0ab2 0x50a22cc0090ab6 0x207635e86918d22 0x1c0c411c1730c5d)))) (q (q (q (w 0xd741ad80e90516 0x1422884531246 0xcec19e8009050e 0xa2e20c84390832) (w 0x1af2413c18704f5 0xee42a4482b8776 0x10f46538812905f 0x1b12494c00913e6)) (q (w 0xacc147496b8bae 0x27ec29e42b38562 0x14ea4b8c217042a 0x27ee284898f86b6) (w 0x11441bc84171635 0x295e4768b8a9407 0xb9e2de82e70d79 0x1e8a52cc049034d))) (q (q (w 0x146a55ac0ff01ea 0x2ba631483390b3a 0x2bde07482610525 0x29062508a410871) (w 0x30a589c21d0bc5 0x30e00486f30e1e 0x127c1fe81550a01 0x2cb624f89ca9637)) (q (w 0x2cf62b5856911dd 0x1f1a5a5c5f30a9d 0x2aea5afc3fb07fa 0x164c55549f193e2) (w 0x16c2555c66d0aaa 0x18a428f851b03f6 0x6401187b096e3 0x13ea5bfc7c5003e)))))) (q (q (q (q (q (w 0x130c35f4b8b892e 0x84c10e860c9723 0x2ede3128c2e975f 0x182430681f70fed) (w 0x2f1e16a86ac8fef 0xa44147804d01dd 0xeac2cf899a987b 0xeae004851f0a3a)) (q (w 0xde261fc68b0d89 0x101400c4c598ad2 0x170c35b4c6f8816 0x19242254ca1914a) (w 0xe9427e4cbd8c6a 0x1b844ab4cc189fe 0x2451e49578cd2 0x2ac60048ab0947b))) (q (q (w 0x1bca5a0c0091681 0x2400846f38012 0x1bde00486f68023 0x1c0a4f3c00913cd) (w 0x2437c47038012 0x1bfe00486fe8df3 0xf3a3a3c0090e8d 0x243a143cf8012)) (q (w 0x1bf600486fc8e87 0x77a39fc0090e7d 0x2457e41df8012 0x2d8e0048b6295fb) (w 0x266a5d3c009174d 0x245ad499b8012 0x27a600489e896b7 0x134a63dc00918f5)))) (q (q (q (w 0x2443744d38012 0x329e0048ca690df 0x234a004c00918e9 0x22a263ac47308ce) (w 0x6a2665c0c901aa 0x220a666c6ff0e76 0x1da43be4ccf8546 0x1d1a66acaed19a7)) (q (w 0x1cec0d34cd98dfe 0x336e0548b610dfe 0x1f2a66ec72d0315 0x7fc30d4ce587fa) (w 0x1bfc39942098412 0x1d0c39c81a699d3 0x33ee1fd860c99e3 0x340e33286671201))) (q (q (w 0x8c00c801f0fb5 0x1c0c1c64d0591be 0xfa41aa83789a0f 0x342e0ab8bba9a13) (w 0x5060a081450285 0x27320a2c3b91055 0x82c0a1482b8c8e 0x5ec52249cd841a)) (q (w 0x129a686c54f148b 0x14c2253c7410ef2 0x14c613b8279005e 0x260a687c35508a1) (w 0x7a417649838dee 0x61413b4d1183c2 0x6c41b685509a27 0x2a40614d158ce6))))) (q (q (q (q (w 0x346610b85de9a2f 0x346e25180bf14fd 0x155268ec3371a0d 0x15242944d1f835e) (w 0x16542c883950a4e 0x348e0cf854c9a43 0x2faa692c0571421 0x19d458c4beb866a)) (q (w 0x349e2b7854c9633 0x34a62a680610a95 0x6a2695c5950b26 0x28442aa4d2d843a) (w 0xa2e342828a9a5f 0x153a698c5a31335 0xd4c5354d3386a6 0x31c43f44a6b853a))) (q (q (w 0x6042944d35921a 0x14a464f85269a6f 0x34e605b8930993f 0x211a69dc0e908a5) (w 0x34ac5084d3d839e 0x165c32d86b69a57 0x6342944d3f8b22 0x16440f681eb11da)) (q (w 0x164c58c418d8b2a 0x299c14741eb8b2a 0x35060e1854c9633 0x350e43e81cf03d5) (w 0x19b448882f91339 0x34f40f5854d10fa 0x164c030836d119e 0x35161a988470b2a)))) (q (q (q (w 0x351e39b81f90e7d 0x188c34581a90756 0x25ec02685d50bae 0x3944ff8b750d96) (w 0x22742c382f91632 0x23b42ab85330472 0x211c2bb89050ae6 0x352627889108757)) (q (w 0x16542c98d410756 0x28446a18673108e 0x3506423839b1a8a 0x16542c986751a3d) (w 0x2aac1d589109a3f 0x20842c981e70a9e 0x347c43e859503da 0x278c48843ab908e))) (q (q (w 0xeac0cf81c518c2 0x16542c98d1f10fa 0x344a0e2cd41108e 0x278e67883ab859a) (w 0x173c4978623131d 0x347e151887c9a27 0xb0416782d11a69 0x114a69ac5910b2e)) (q (w 0x69437c8d418842 0x161c3a1889d0526 0x3ac14689e89a87 0xbcc0c281871a86) (w 0x161c18d827704f2 0x9645f28239113a 0x1afa6a1c1c511f2 0x196420c852719ee))))))) (q (q (q (q (q (q (w 0xb4469a890d117a 0x16542c885970582 0x24b403e834e99ef 0x2dc24487e90286) (w 0xbbc4b98a531a36 0x196419a88bd121a 0x72c294852b0cbe 0x79c67b832102a2)) (q (w 0x16542c8839503da 0x1ba26a2c2710472 0x26c282825309ba 0x237c0a1846b125a) (w 0x32a424480b70fd2 0xbbc5298b1f1a36 0x196419a88bd121a 0x72c294852b0cbe))) (q (q (w 0x7b40f3832102a2 0x9c411c85950b22 0x243432c8d208137 0x233c04d82d11a6a) (w 0x1d0204dc6791a8a 0x12a44828779182e 0x22742c384f70dca 0x174c67d4c17921a)) (q (w 0x22742c3899b16ae 0x34860e288f90472 0x34841ab8be918b1 0x14242ad8c1711be) (w 0x1af41d681c511f2 0x10f421f841b0912 0x164428f851b04ea 0x71447c85090ab6)))) (q (q (q (w 0xb0c16682cf0582 0x34d445e82d1121a 0x23b469a88bd0676 0xbe46a441c58136) (w 0xc6c151887d182f 0x209a690c239038a 0x350c68f4d458182 0x23b469088cf038a)) (q (w 0xa9c431409b8136 0x19840c6409b8136 0xbc0c4418d91da 0x348620f8450838b) (w 0xf3a6a1c2d10635 0x247a6a4c2c3059a 0xaac4844d4b9256 0x1224005409b8136))) (q (q (w 0x353632f85288017 0x353e16382d51335 0x2aca4c5c6f71315 0x3ac55f4ab386b6) (w 0x26c4234abf86ca 0x1a1c24886a88137 0x1184605811c9aa3 0x26e69e809a9817)) (q (w 0x1e7202ec06100b9 0x1841b84d3d879e 0x35560c082769aa7 0x266a6abc18d108d) (w 0xaac4234d598ba6 0x357634286aa9ab7 0x9f26afc33b12e5 0x18a44c74d618302))))) (q (q (q (q (w 0x1dc3e24d63923e 0x167c2ce899a9acb 0x165c26186b69acf 0x123427d4d698b22) (w 0x147c5f8851a9ad7 0x35b612d827697e3 0x1bfa6b7c5d90d89 0xd6c6904d718a16)) (q (w 0xbc0548cd89ae7 0x35de37e878a9aeb 0x10a413581031505 0xce45bb85008207) (w 0xbd45ca426b87e6 0x19741748b908673 0x1fa443185910b2e 0x1a2416486aa9507))) (q (q (w 0xb341698a829af3 0x34fe25d8d3e9507 0xc6a6bdcac111f1 0x35fe16a8d7d8482) (w 0x24226c0c33512e5 0x14026c1cd5b0ad6 0x8f44cd4d85892a 0x164432c852e9b0f)) (q (w 0x1cfc39b4d898b2a 0x36362eb8d8b8352 0x363e17d82f50e8d 0x29026c8c2a7108d) (w 0xa8c4234a418832 0x2b6c29c84589b27 0x1424687833b131e 0x15dc476841911f2)))) (q (q (q (w 0x34fc423857b117a 0x161c2c986e50c32 0x218c04d889d0b22 0x24346ad89091b22) (w 0x1d0c1ff8bae88b3 0xc7c54182c302b6 0x27e417c858713fe 0x96423888bd18ce)) (q (w 0x365646f8d9110c6 0x6a43a1868d125d 0x1cdc6ca823d0482 0x1bcc37b86f90e4e) (w 0x27e417c889d0b0e 0x25ca393cd9110c6 0x22f439380c1067a 0xa4407480eb08e2))) (q (q (w 0x3644431825905f2 0x32453c472791be 0xb0416787e90986 0x90c6b2811c925f) (w 0x39c49889ff016e 0x359612c82f90522 0x1de4317868b0951 0x25cc37985130752)) (q (w 0x2dc413898d127a 0x19640378caf11da 0x130c01a8b910eb6 0x24bc45e87e90832) (w 0x35941608d35059e 0x22742c885970e4e 0x11644828165121a 0xa4407480eb01ce)))))) (q (q (q (q (q (w 0x3644431825905f2 0x364c43e884711be 0x11666c686ca806b 0x2cec47683530ab2) (w 0x2e4431886370cb2 0x2a0c16782c30fd2 0x161c2cb8d650582 0xa44026846b0b22)) (q (w 0x218c4fc825905f2 0x21f442381651b22 0xb0469c45979b26 0x1af431886371816) (w 0x5a42618d690aee 0x22f463387e9108e 0x241437286191a7e 0xbe414880e70b2e))) (q (q (w 0x11ac6c9887d04b2 0x164c4868035119e 0x218c04d85910736 0xa7201ac8df1b22) (w 0x25f443e45978cea 0x2a0201ac0351b26 0x139446f463781c2 0x24be01d81428e4f)) (q (w 0xd4393c7271221 0x24242b48d56806b 0x2422540c5571ab6 0x2a0e01a8d5b0ac6) (w 0xd259dc1f304ed 0x248c4864d399b06 0x34e448286190dca 0x26c2c8859305f2)))) (q (q (q (w 0x23e40f5887d11be 0xd42ab88471506 0xff43e240358e4e 0x188c29e472789fe) (w 0x9da46fc5cf1546 0x1cfc37b82cd0306 0x87429c81a90e6e 0x3ac49586cb08a2)) (q (w 0x3944fc82f901d2 0x2dd444e858704b2 0x24444238d1f1507 0x152a68fcd9110c6) (w 0x330c5554d2b9a56 0x20840f3819f051a 0x218a661c59503da 0x126c1fc4d399b22))) (q (q (w 0x34fe07586f887f3 0x1d0a621caf71886 0x330c6bd4d5785e6 0x364c43e8d1f051a) (w 0x9040fd8c2a9987 0x330c62187431857 0x22742c382f305ee 0xd413c8277005e)) (q (w 0x34e46c9887d04b2 0x16741a083ae9887 0x1a3c3b688131646 0x142420c862f1242) (w 0x1d1c0d48079018a 0x1be439b870b0e1e 0x1bdc37987030dfe 0x55c07580e90a62))))) (q (q (q (q (w 0xa441208243047a 0x310c18d831d13ca 0x9dc017889d0b0e 0x21f412c803504f2) (w 0x34aa03ccd391b26 0xe6c2c985770cda 0x56412243af8b2a 0xc6c18e874d03e6)) (q (w 0x2b04074828d0dee 0x23e45f28ab3034a 0xbc03c8905075e 0x113c44e827904ee) (w 0x364c43e82591a3e 0x1e601a88471a72 0x204c37f80c10875 0x2f9449083cf0e8e))) (q (q (w 0x96401a889d0b0e 0x724630468f8832 0x3a434788f91556 0x25544928cbb06a6) (w 0xb3416188bd0832 0x164c0f380791a6a 0x347c2ca81ed1042 0x34e46c9887d04b2)) (q (w 0x69455f4079908e 0x864110853c8393 0x30f4008871e83cf 0x134054802f03db) (w 0x24c449b89e504ee 0x2274153886304b2 0x211c03c88cf182e 0x292347cd9310fa)))) (q (q (q (w 0x1d6c03e81430016 0x1d0c5d785b08017 0x146c37c83e90f1a 0x1254314841d13ce) (w 0xcec5188827087a 0x26340c08d8911da 0x21f460b825913ca 0x1d6c022834f0546)) (q (w 0xe5405b80d50192 0x1e4467889d0b0e 0xb4448682c3059a 0x34d445e82cf0fd2) (w 0x59c3934395806a 0x10fa385c03502a2 0x1bdc24480c1067a 0x3bc091871b027a))) (q (q (w 0x18a393c0a7113a 0x5643e2808d08b6 0x84c4cd445b806a 0x330418f848b07d2) (w 0x22742c384fd09fe 0x116c0054587806a 0x1c9c3e28077023a 0x67c026858702b2)) (q (w 0x21f460b89e5126e 0x26c1ca870b0546 0xb341608079119e 0x22f416787e90586) (w 0x34e401a868f1a6a 0x305c49b400b908e 0x2c073810110fa 0x2e03c88cf1a72)))))))) (q (q (q (q (q (q (q (w 0x283a03cc33b12d1 0x147a1cacc670c5a 0x27cc518862904ea 0x161e0cf89e488b7) (w 0x9e428b8cf711d9 0x10f44318259131a 0x2c2ab80b701ae 0x318447c468f8832)) (q (w 0xe6c2c98a110ac6 0x244400585570b2a 0x233c15388631506 0x356c4848d9310fa) (w 0x11dc657470b908e 0x13dc347870b00de 0x21f446788470866 0x1a3e01a8d5b1b26))) (q (q (w 0x63430d85651209 0xe54280886307ce 0x16442c981570932 0x242400585570136) (w 0xd642380351ab6 0x318a04dc0c10df1 0x67c2b188f91a2a 0x305c6c8886313ca)) (q (w 0x21f401a87e90d1e 0xe6c2c988471b26 0x242400585570b2a 0x2a0c48840359ab6) (w 0x2a044828863075e 0x211c0f5887d0ad6 0x2c2ab856311f2 0x6366ad8909119e)))) (q (q (q (w 0x15a4476865f0e09 0x211c0c68d1518c6 0xd445e856311f2 0x356c484800b0aae) (w 0x164c1cd85910b2a 0xc7c097831a8017 0x6360758702806b 0x7ae1a08b770871)) (q (w 0x25b21cdc47d0c5d 0x164622883af8796 0x164e3b4877d0951 0x1ab21c4c3890951) (w 0x1b122cac4910d0e 0x1aaa347c6bf0d06 0x182448147058d12 0x1c9e3c1862e8e17))) (q (q (w 0x9f23a6c2cf04f9 0x153a3adc2cd030a 0x1a4c063477d939e 0x1f1616387048f07) (w 0x1fa619e83551a0d 0x18ba410c50d15a5 0x16343174847856a 0xf2c30448638b1e)) (q (w 0x1a2c1c6487d878e 0x1b2c36483cb113b 0x1a2c1e58592917b 0x1b2a467c6c90d96) (w 0x23403148ed8bae 0x1a3415886c891f3 0x17942868c60920b 0x139447a49098ade))))) (q (q (q (q (w 0x1de41aa8740921b 0x323bcc3a90952 0xd541ad89118ed6 0x25a43b5872692d3) (w 0x19c414e472786aa 0x1284248876c9503 0x2afe1648d6c9507 0x1dda1c4c3810711)) (q (w 0x9e215ac47d056a 0x1fa412e8727108e 0x329c21e841912d2 0x106424584951026) (w 0x226c432472786aa 0x211e435885d10d2 0x25a636c86d711c1 0x26541608d6115d5))) (q (q (w 0x11c1be4ad38b6a 0xcdc1ae87e89647 0xe601c8bd88fd3 0x11525bbccdf04f1) (w 0x19642964bd981d2 0x14342f28d26982f 0x1b944324c438cda 0x190c2934c6390b6)) (q (w 0x337e2b785269987 0xdfa597c0e9165d 0x170c0cd4cf78052 0x4cc098831c9a3f) (w 0x337e2868cde8267 0x217c4a188650cb2 0x2c0f74d2790ba 0x27b600589ec83df)))) (q (q (q (w 0xb7a4fec00b13f9 0x2c4f542df8016 0x287e0058a1e93d7 0xb82182c00b0609) (w 0x2c00c42e18016 0x7e005801e8033 0x227a011c00b0045 0x2c5d9489f8016)) (q (w 0x2f160058bc49767 0x2fe2656c00b1959 0x2c4034bf98016 0x313e0058c4e900f) (w 0x31ba5d4c00b1751 0x2c6864c6f8016 0x2e0058a449a1b 0x291609a80a91305))) (q (q (w 0x20c44128c431031 0x97a695c17b102a 0x64400425f8d12 0x34e617b87469a6b) (w 0x171a6adc5e518c1 0x2e6c35f83c1139a 0x8c3d44b9b8286 0x8c3d04d618032)) (q (w 0x1a4c32e8b9a9acb 0x7c3d54b9b85d2 0x2e6a6b4c0190046 0x32ea6b6c0d702ba) (w 0x360e6538d7b84b2 0x34d6011801f1a69 0x36260c885b90a51 0x19c1be4d8d8af6)))))) (q (q (q (q (q (w 0x364665b853080cf 0x15ec0c885b90a55 0x6401187968b73 0x365618781ee9b27) (w 0x14aa6c1c4191b05 0x1ab42cc86271aaa 0x328e5b08ca29b2f 0x1aba6ccc5190315)) (q (w 0x189c13b4d9b85a2 0x1e162b987849b3b 0x359600c801f1ac9 0x32dc13b85190a61) (w 0x35ec12c8d9b05a2 0x106421c843b0176 0x14c40f9831a9b3f 0xb343a34da184ee))) (q (q (w 0xb5c3e94da38586 0x369e6ce86ac9b4b 0x14aa6d4cccf1099 0x11526d5c57b0b6a) (w 0x147a6d6c0eb06ba 0x20c2e34daf8a12 0x171e0a186bf0102 0x36c601080170f51)) (q (w 0x48c0f780850f51 0x36c40a1813d024a 0x5740b287e09b63 0x36d614389a89b67) (w 0x1eb26dbc6d71091 0x20fa6dcc15d02c6 0xa458e4dbb8546 0x36fe0ae87d29b7b)))) (q (q (q (w 0x1e126e0c2a7107d 0x2726e1c6610326 0x51c4fe8dc5848e 0x51e03e813b0286) (w 0x4726e3c08f0139 0xa8c4194dc988ee 0x92412781ee9b97 0x373e15188749b9b)) (q (w 0x36c63fe89fd1b61 0x2046e8c12503dd 0x374e4fe8143027a 0x7ba6eacdcf107d) (w 0x2402181c3090606 0xa9c4274ca5994a 0x376615188849baf 0x260a6edc2a710d5))) (q (q (w 0x3045224ddd809e 0x378619d87269bbf 0x32d620c8cb50871 0x1c0c28982b50c5d) (w 0xd546f089289bc7 0x1c9e24b84190e4e 0x9ec13c88271bc5 0xa844194de1887a)) (q (w 0xa9c4344de3906a 0x13cc00f4de5909a 0x10043d9807d0f2e 0x17044248123024e) (w 0x1afc36b813d0286 0x268417480d71ada 0x1f4c4198dbf0cba 0x1fa421e4d6d8d26))))) (q (q (q (q (w 0x1664403885e9bcf 0xbc28f85210a12 0x122409a84370186 0x1b5c3c18ab90ff2) (w 0x11440278865108e 0x35b415380e90832 0x125c24c89a91bca 0x1e0e4928cb50912)) (q (w 0x6ae0d5809300c5 0x30a55cc9cd0d7d 0x13c09a84371b7a 0x26a4074841908a2) (w 0x379c4928cb50932 0x106422881350f06 0x32d44d480e90916 0x7c0124783924a))) (q (q (w 0x1f526dec0190046 0x35b43c18de7854e 0x126424b84891bca 0x5645174783996a) (w 0x11440278dde945f 0x1e0a6f2c4191adb 0x11440278cb50e4e 0x1e0e20c8135124a)) (q (w 0x370210fc239043d 0x48c4004dc189ca 0x37ae272885a9bd3 0x37b627584f31a09) (w 0x11426e0c7831b81 0x37046f54def95f2 0x9743f44dc18f06 0x165420c8279087a)))) (q (q (q (w 0x367c1aa8a829bd7 0x2a406086f91bbe 0x13c44782d11bd6 0x37c63c18dd49b3f) (w 0x153c47085cd1805 0x71c46d87c118e6 0x4741ad81d100ee 0x113c21980b708ee)) (q (w 0x36cc1a9883f0cf2 0x208a6f9c25918ce 0xcc1ad847d0e06 0x10f44c68de10fd2) (w 0x9640748df30876 0x11440278d9f1be2 0x1064447892501ce 0x10e23c1cdc10f06))) (q (q (w 0x10641aa87e91506 0x37ac05d80c10df2 0x13c09a82d10b2a 0x2c4c17b89e48b2b) (w 0xbcc4f245e38bc6 0x1e0a3f4c1a90e8e 0xb3c269478389ca 0x364e00f8d929627)) (q (w 0x2c026b0c01f1ac1 0x32961a9835b194a 0x32d26cfc7831bad 0x114402788af0e4e) (w 0x367c43589250832 0x182448b47278f06 0x143429385990b6a 0xdcc58086590ae6))))))) (q (q (q (q (q (q (w 0x8f418f4cb5866a 0xeac3f48dc185ee 0xe3423e862f001a 0x56c034837f07ea) (w 0x7ba6ebc2591806 0x844561c9fd1586 0x16d447a83ab0fd2 0x213c37288070b7a)) (q (w 0x130c48082591062 0x1fa46eb89168fd3 0x165448e8cb50872 0x24042f1872711ce) (w 0x213c0ae835b06aa 0x1bfc05f87f1016e 0x1ca43838ca70f3a 0x13c06086f70e6e))) (q (q (w 0x22bc492841908a2 0x1e0c6cf886b0176 0x367c43589251bca 0x305c48e45e38f06) (w 0x14344c685950302 0x2c0448088850ae6 0x10f419a835b194a 0x21ac49284510bc6)) (q (w 0x10643c1884f1b3e 0x2cbc10c81a88b2b 0x166429045e395ee 0x250c2bd86188e4f) (w 0x34723c1c86510ba 0xfd467b47e9867a 0x1e741a185df087a 0x1cdc39e87450dee)))) (q (q (q (w 0xf2c29c821d0352 0x3a43658b190d16 0x114402782f912f6 0xd0e2ca89250832) (w 0x305e41b8b019352 0x1fa2652c1f30641 0xb7c1424cb5864a 0xe961d2837899ef)) (q (w 0x25ba60bc2a7182d 0x214c580496f82e6 0x6c46d84b01982e 0x7ec13b4c17835a) (w 0x367e2dc81ee9a3b 0x36626d8cb510635 0x1aac13e81fb0066 0x175c3054d9985a2))) (q (q (w 0xc0c4fe8ab89baf 0x18d4325829d0612 0x1be45414ab98c86 0x10f421c80bb0182) (w 0x2a0c3988d989bc3 0xf2c6f08685086e 0x4d4228804f12da 0x30466c4d998832)) (q (w 0x10ec65989050176 0x13c1108d991396 0x4d4492845112da 0x165420c86851246) (w 0x3046ee4d999602 0x249421e84510176 0x37765808419026a 0xb3412e83cf1045))))) (q (q (q (q (w 0xbec34584d31306 0xc9420c88cf0ef2 0xcf45ba804f0752 0x2c4a3bcc35b0676) (w 0x19646614823864a 0x233e063857b0b6a 0x183a411c04f1045 0x208c3bc4b1383f6)) (q (w 0x249420c84510b2a 0x62c13d45959602 0x260c39a82cd04ba 0x2c042ca881309a6) (w 0x24940278437064a 0x1144687833b067a 0x134e6cc8ddd0832 0x106421d8d6d1249))) (q (q (w 0x1b2a269cb0109a6 0xd0a2cac9e51a5a 0xd0e2698287000a 0xcec3f4870312dd) (w 0xa9c43044d3867a 0x26c23bcc343108a 0x10642c7862f04b2 0xd0e1a187790b1a)) (q (w 0x15323bccced0aa1 0xc458e4823955e 0x644531496f8052 0x3c407b88a894c7) (w 0x2c062f4854c955f 0x1016202840b1111 0x9960f78a2504c9 0x2222523c159148d)))) (q (q (q (w 0x13ac4444ced89c6 0x2d160368b449a5b 0x2ada6b6c6e5018d 0x15ec2944ab78b9e) (w 0x170c0f74d998b6a 0x378607887a89bbb 0xa2a6f2ca51146d 0xb7c1324deb892e)) (q (w 0x37c6673852884cb 0x229435b83b51589 0x1b1c2e6854c9be7 0x14a401f8ce69beb) (w 0x8440f7403f8a5a 0x2d161268b4499cf 0x14f26fbc4970875 0x174e2e98df98346))) (q (q (w 0x10e2698c5a11a61 0x2ebc66648a39146 0x37f61a189769bf7 0x1a02497c92f069d) (w 0xd3a6ffc6650dba 0x13cc6964e01832a 0x7bc0058b009a5b 0x37342f687829c07)) (q (w 0x1a843fc82e313fa 0x12fc69a47838bfa 0x9cc28f4e05895e 0x36c2703c62f087a) (w 0x294455d4db185f6 0x3826168859b0676 0xb44705ca4b0909 0x375e11e8dd69c1b)))))) (q (q (q (q (q (w 0x2d1a707c0eb1999 0x17342a74e1185a2 0x38561ad85589c27 0x249270bc5f11421) (w 0x29942964e1981ce 0x38760198b1e9c37 0x1e8a6f0c0f71bc1 0x32a270fc0f701e2)) (q (w 0x204a710c2d10676 0x36b421e8ca71a12 0x14fa711c4190676 0x3642712c37b0092) (w 0x2ec12c849706ca 0x3ac6c843659bfa 0x10641b284549b23 0x37f424b82d114fe))) (q (q (w 0x29fc05d82591b22 0xd966fe849705a2 0x364625084911335 0x2202713cd770b5d) (w 0xd0c48c82a312fa 0x38ae272891a9c53 0x38a61a188e31c52 0x3492716ca351235)) (q (w 0x71c2a8854d07ba 0x19b42b9850d023a 0x29fc47e80b702ba 0x1fb4151888106ca) (w 0x38b44f98a8f11e2 0x113c21984771c32 0x37f416888a70832 0x38a424b84f70686)))) (q (q (q (w 0xa721b2c3431232 0x10242824e298612 0xd9615583649c5b 0x384a66cc1a519b1) (w 0x5645de4e2f86a6 0x1fa43458aa2977b 0x2b2407580e9087a 0x298a3f4c4191242)) (q (w 0x5645814e318c86 0x96407382909c67 0xd0c4d982f91bfa 0x2dc281811c9c6b) (w 0x246c71a81651abe 0xd0c47183650db2 0x349470988fc8a07 0x90c271830b0d96))) (q (q (w 0x74403b81c70f92 0x1b94489844f0a06 0x238c36c891b05f2 0xc2e1a189b306ca) (w 0x10f421d83370b25 0x1cdc17c85948a07 0x3a407580c10dee 0x106448f8dfd124a)) (q (w 0x14b4359892e8b2b 0x60401f852913ee 0x14342b98595131a 0x10cc261891f11fa) (w 0x5944538dfd0832 0x238c4d986d91236 0xd0c18588f10cb2 0x319c3f6403f86ca))))) (q (q (q (q (w 0x26cc12c803f0617 0x1f2201fc3431bfa 0x27ca497c077177a 0xd0c45384191c46) (w 0x386408e4d259bfa 0x24bc08e4e13925e 0x57405b8e12925f 0x37f450787ed1c27)) (q (w 0x62a711c3430832 0x38d613c827b059a 0x25cc19e86f30e5a 0x388c49280eb01d2) (w 0xfc27b84771a4a 0x96422788a70866 0xfe6fe83431366 0xcf6126824703dd))) (q (q (w 0x246c15185951101 0x238c2728343114e 0x304a692cd5f0686 0x11dc4974c138486) (w 0x34e2497c4f70866 0xc3c5364d3985e6 0x24ba711c66d0be6 0xd0c22780b701ce)) (q (w 0x37f405f87ed02ba 0xd0c4d9492f8686 0x24944978d5e9c6f 0x10245d5492f9a4a) (w 0x37325d5c4e31ada 0x2eac6b686210d2e 0x2eae414857b0b6a 0xd0c71b88a70b29)))) (q (q (q (w 0x15cc0c08e1a8b2b 0x1fa447e898d0a1a 0x196445384191a4b 0x37f41b2834311e2) (w 0x244c2ca8d249c37 0x238c45384191756 0x24bc4788e370cb2 0xd0c1b2803f1bfa)) (q (w 0xc2e261830a8b2b 0x96418585951c55 0x238c1b28dfd1c6e 0x1a0c4bd430b8686) (w 0x3722692c0c70b2b 0x37262278433016e 0x283c3f6815d09ee 0x1f2403b80e70832))) (q (q (w 0x249469289131c66 0xd9401f892f11e2 0x38dc17c8dfd0616 0x34944898e1b0686) (w 0x24bc478803f06ca 0x2d62692ce370686 0x386e17189fd1b9a 0x386c3868dcd07ad)) (q (w 0x37221ebc57b0b6a 0x13dc49280e702ba 0x244c71987c900ee 0xfc49788f107ae) (w 0x12dc44482f91052 0x1fb41b28d250996 0x38dc6fe8419141e 0x122421d83430616)))))))))) (q (q (q (q (q (w 0x34b21ebc4191a4a 0x1a4c32c86b70b82 0x1c342658d2c8e1b 0x283c3f683d71236) (w 0xfc1b28dfd0832 0xc2c1a1892f11e2 0x9a458081ee807f 0x19d4181829d0c96)) (q (w 0xd9655886cc8617 0x1ff46f080d5028d 0xcd43c2414780ee 0xfd42c943d78302) (w 0x381c34188a28b27 0x1064386c33b0a12 0x13ac2798d609147 0x34964fe86ba925f))) (q (q (w 0x2ce059812317fd 0x2ffe0bc8d991049 0x28426a3cd470351 0x2764553405b80b6) (w 0x17e41178233046a 0x11441ae8928845f 0x2a9e19d841907a2 0x1b4a6e4c2a51069)) (q (w 0x8ba6fec69307c2 0x253c0dd422f87c2 0x381e11a89d8929f 0x19642938d1f0a59) (w 0x23c42b389129a3f 0x325e32c8c969c37 0x236271bc5b50339 0x153271cc8e10aca)))) (q (q (q (w 0x190c5034e3b8be6 0x16d44ca87b90912 0x158c1a14e3d8cb2 0x208e41185509c7f) (w 0x1b040f78e070aa1 0x2182134c269052e 0x157c47442979896 0x12245694e0791de)) (q (w 0x25cc1eb898c95a7 0x7bc0058e3a87af 0x15a41a14e3b8cda 0x390e2de81ee9c83) (w 0x39162de82010c31 0x2fe2550c24b1541 0x17b64fe82eb0bda 0x1ee464f82050a51))) (q (q (w 0x16d432c863b0c7a 0x27f25fcc5790dc2 0x19643498979179e 0x4c0cd4e478b6a) (w 0x327c0ff85289c93 0x393607c829c9c97 0x3652727c19f1c5d 0x11d46404d95860e)) (q (w 0x5142a44c818aea 0x1ee432186fb0a52 0x15e42da86e10ca2 0x221472387d6828b) (w 0x157445146fb8ffa 0x1aec34a8d929147 0x27cc4948489078a 0x19444da892501d6))))) (q (q (q (w 0xcec41b88450dc2 0x20d420c8a0f0fa6 0x33344ea4929854a 0x2ec427892501d6) (w 0x10f41088c5f0182 0x14cc333892913fa 0x96419d88370fea 0x20d420c8a0f0fa6)) (q (w 0x15743864929854a 0x228e32888a28e1b 0x1b8445189291085 0x320438688429147) (w 0x194420c88a3107e 0x185a386c8330dc2 0x27f46c985ef07aa 0x283c3e984cb096e))) (q (w 0x5143408475107e 0x16d42bc87fb17f2 0x20cc3fa870d1082 0x106421986510dc2) (w 0x28b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,1040433780048076967),(6,222108194734179),(7,1116992775226728583),(8,1805979735667294212),(10,9187550532977523703905),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(26,34088081924117),(28,98967322140813),(31,9150346227178059522133),(42,9076843046387410083975),(44,6494006103054195196039),(45,117661570228367),(46,9076770979996205637767),(51,468418346409402375),(60,468429892288667684),(61,139102651064477),(69,515044718053547161499015979150),(77,119989023840511190087385094),(89,340323245631276407709584305150281901121691),(97,19949194611137382822494212),(99,9445872513900143747292),(101,118209647952019),(105,959366236432547868),(114,8523276310),(121,100616589467780),(129,117110270566547),(143,77380587521266241387331744),(153,51131451678741),(154,67),(160,990895282651824268),(162,76473745654640480174661717),(163,5131994378353518697204413644283958),(183,77380587593332632860598448),(184,218259904036963),(185,224307217989731),(186,138554573168781),(187,544758907139085345617897300116),(196,1315079681447600132),(197,1315106069726666756),(198,123615875086332472095555588),(205,810742502202318980),(206,1026919682631049348),(211,1324087980348203014),(212,1324114368627269638),(213,7305698876042572267655),(221,609136625549358428175966994566),(222,1035923583082487942),(226,1315079681447600149),(228,468430991934283783),(238,1121517267924459668),(239,1806001728584532012),(243,468430992672546863),(245,3837377684775725842509),(246,212945636320753039272520499204),(247,102266259734690),(250,1148557009375518910),(257,9445818464106941382829),(260,8892402627796626940069),(269,30239925592079),(271,12819243040),(279,42208039780445848928763152602385088662),(280,7047444454062500708488),(298,851277648030400656),(303,563003834994483255),(306,9408654724793481052317),(307,9003002018649833898131),(308,190087838106484126830742088908632591352654873532563606),(309,3837377684776531107872),(311,837769598330101906),(325,4686035995259021467703),(331,6641377364520427208759),(345,33539064520742),(346,15053110685878018875453),(348,1135011022027194523),(350,118211795779765),(351,9445872510600199241851),(357,68725651234845),(366,30240126771220),(367,851279847053607069),(368,1139514621721690274),(370,68725651431484),(371,9445872508950931742893),(385,105015642783906),(386,1148522920622260386),(389,596757225156310956348273868950),(401,80273342496835),(405,120960709206197),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,8523726907),(414,837766848812695697),(417,66527433515093),(419,11953940565911115702276),(423,116561924366468),(424,125358017388676),(433,3837386691974577709063),(434,21103604058727170984022080847547416620),(435,12027736550504854511622),(439,616568497283720817802066059390),(440,126457663250566),(449,81917307691037),(451,959382729979379844),(452,12839492374438441771036),(453,1067415241073754160),(454,15053020595190753755202),(456,923326993851793540),(458,53332018634781),(459,932334193106534532),(461,441403896880578610),(462,986377388634980484),(463,119860593524899),(466,468425493705179204),(469,55528894382125),(471,69827377619015),(475,594278926303732231058777817224),(486,4685968438515362029638),(487,1842030525603495980),(488,69826572378191),(489,1080987069898653895),(491,4949479940806395993424467306389524),(508,563003284902903825),(512,76473782561602588541460497),(514,9150598490336890331256),(529,1751951388109856789),(534,32988570296337),(536,981902380739747986),(546,990910679573102740),(550,77380587570808037050065044),(556,2576145826152938274617203680927750),(557,31435797966661147397955637),(558,563017031214342189),(559,936835043887792261),(578,68727664902197),(579,1144037465017401499),(595,2150173130585465956269840052797468),(615,1135030266232471708),(617,172881056735797143739716478868297747677190),(641,20605184107795874617124120365495451668),(645,544992186538844167),(661,1062977070777794724),(664,247607957346947703477347958790),(674,73753035317191154129739940),(675,8255103046),(676,116561924366501),(679,1071984270166769830),(681,563007134804648013),(684,572019281996062790),(707,91813382119477),(712,572025877991931983),(713,20605326109423714648438051064443846684),(714,16845365303),(715,8523251546600273920150),(725,13429788193594314358860),(726,13429788193594314358828),(727,13429734148748914294828),(728,13429788193594314162220),(729,13429788191944442740780),(732,1085493417432424617),(739,344407298648360227072717044857660658319505),(740,1135039063399170220),(741,1135037413527748780),(745,4169432591651031146543),(751,13503521126143398363182),(752,2555860942180513008015369606545454),(753,10847144930335655092230),(758,633902378470253106081599602845),(763,1080995317645164718),(764,1144046262788145326),(765,1144045712428351662),(793,563017031214735413),(795,8449599696438547423365),(839,76473561164703736517353582),(840,594282856124500891624589729940),(845,77078097897519442973646995),(846,74357940935341590908985522),(847,1144052860663316666),(862,1153060608667254972),(864,1071984270166614182),(870,4685968447862754295870),(871,16711598134),(889,1751936540138848260),(890,6510256157),(891,1769950938648330244),(892,1787965337157812228),(893,5192923330552536299317196216516636),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,68726724984891),(900,3318025),(901,8854932610720404930640),(904,3252501),(905,9445872495206566863053),(906,3318037),(907,3350805),(908,3186967),(910,1139529467276443805),(912,139104663568468),(913,3350807),(914,3318043),(915,1067410293070004260),(919,3219749),(920,3252517),(922,3350821),(924,3252519),(926,3350823),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,9076901584935490994326),(934,29139474292756),(936,3350833),(937,53332421115933),(940,3350847),(941,55528894341140),(945,2150187984959095415146879673450502),(946,3318087),(948,14794766178158820032578),(949,14942340130748496445506),(950,14610298737421724516418),(951,14757800630218742456338),(952,9224493560170953719986),(953,9445872508950864920789),(954,5132068673496107718019775329861680),(955,15053110685878018850874),(956,74357498236005668575559814),(957,3219805),(958,8560329690577946796094),(959,3318109),(960,68727060865041),(961,42540468506036743741594133699188523060),(962,9003051565391419875492),(963,80273342496875),(971,92368775725188),(972,1026900988382969956),(975,954843394345042004),(976,1134987379439861884),(977,1143994578694602878),(978,1080944183911415920),(979,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(983,9445746396616225054880),(984,657604719426961424),(988,9445872513900143747260),(989,68726255427661),(994,8389492795),(999,77078319244940828349309135),(1004,9335137996365948010692),(1005,1008886589873487968),(1012,2576145826152975280710186667794452),(1017,631425893449098665299034153170),(1019,20605326119329653072614739004164243522),(1021,76473745654667421699965096),(1023,563007134804353069),(1024,810728206269186100),(1026,567041827846159126976353247292),(1027,5192923329041194566386265514852509),(1029,468429892288651341),(1031,7564052382712339865754),(1033,123314344747336099095494722),(1035,77380587606841781669765277),(1037,9445872501803636400285),(1038,5192923328738667914020240177209492),(1040,9408884439714383839398),(1041,628947897750361596845895303334),(1043,454892702778163205),(1045,1153060608667254963),(1047,121510263562405),(1052,3837377668281373466660),(1059,66497561474192870334038068),(1066,138548934582325),(1073,7181320242),(1078,9335137994716412084412),(1079,2150098844208105591415719610859524),(1086,508966138500735047),(1092,1117012568181407864),(1093,7932955736241568268438),(1094,8560329705973257527462),(1096,8560329705973257527465),(1098,5192923329040936262423041348542620),(1100,77380144857964065217847501),(1101,1148557009375502556),(1102,123315119627687931564097602),(1103,140202833707143),(1104,77380587633871627382128813),(1106,633901773896676373164203933900),(1108,1116972980930379896),(1110,5192923329948036532075826305982661),(1112,633901773527669425848832401556),(1118,123315119551110244754538558),(1127,77380587593330983257538729),(1135,572019282063188006),(1142,69826572173359),(1148,7305658333200229924999),(1154,8523325499),(1156,1148550411634647238),(1158,125359426093156),(1160,262474119626695511910847709250),(1167,6912925778),(1168,56630687973455),(1169,8523849790),(1170,5839167510),(1171,6383316631413488566420),(1173,8523505726),(1174,108313439240333),(1175,140201424240694),(1176,32989040254996),(1177,572025879736934462),(1178,5838888982),(1179,34088551882774),(1180,1148557009912430812),(1181,9445881522748330311893),(1182,50583374045204),(1183,6936791011218812985484),(1184,10134519894),(1185,8744567407048492089396),(1186,8744711522236567945300),(1187,9445872512251077689564),(1188,495453140528439366),(1189,990910679573217461),(1190,633891797232867035849656402004),(1191,4990064567963310287404147288637574),(1192,119308286689364),(1193,9408979022454189686972),(1194,5839167558),(1195,9335174030110970544343),(1196,9445854497302006997205),(1197,1482872),(1198,1013428673481703560),(1199,77078356174465470442569944),(1200,118209580613684),(1201,98964502921268),(1202,4464621033075656753200),(1203,6644490310),(1204,1157565308946219104),(1205,69827176570927),(1206,8523849838),(1207,508963939007242245),(1208,3837386668333064380454),(1209,47834460618772),(1210,69827377872958),(1211,983092),(1212,9445881522748867313852),(1213,8523825207),(1214,8523849783),(1215,9408979022453115945148),(1216,8412724170455587283040),(1217,2435213424755130548228),(1218,855770251199168654),(1219,10469965852),(1220,81919253839900),(1221,3173137230899041058820),(1222,30240126828564),(1223,495453140528414807),(1224,11732624661476459044910),(1225,92368976642100),(1226,9445872508951536042172),(1227,139104663273524),(1228,1143996227424780340),(1229,262470492037476332793191841836),(1230,69824827408446),(1231,468429891147554852),(1232,9445872513898734067869),(1233,972863841242349704),(1234,69826572509246),(1235,9335025395928627650708),(1236,442420),(1237,12148080694),(1238,92919201972252),(1239,10469425180),(1240,876598),(1241,11342381110),(1242,9445872508949925167261),(1243,7748434238013413949587),(1244,959367336481177747),(1245,9076770979995400429718),(1246,8302007697010540576904),(1247,17047691390),(1248,8523571262),(1249,46733808001044),(1250,77380587521266241588428957),(1251,1148557008301629628),(1252,16711942240),(1253,69827377725500),(1254,8744747577974843482260),(1255,16040058942),(1256,69824827342870),(1257,563017030140600349),(1258,69822679760934),(1259,9002984003701568995476),(1260,628941247698974383220416757902),(1261,45633759518740),(1262,7584096288),(1263,68727664771125),(1264,2271904730338006202848682145497134),(1265,2150185499406429583244293052882950),(1266,34088551882790),(1267,262468981064678267941168398340),(1268,17614360195764021198591594200123359236),(1269,623995533130310267332200071364),(1270,623994323909329235074650570885),(1271,32989040255012),(1272,37783101313563761207377956),(1273,55531511914578),(1274,108308070047826),(1275,9335097462319832735908),(1276,69822679785510),(1277,495453140528439383),(1278,1139514621251829917),(1279,69823015346224),(1280,3984965149814021595204),(1281,604181237950323944080945053766),(1282,9003074085041039228997),(1283,604186074354943536038968729682),(1284,69827377856604),(1285,7584096348),(1286,76473634987712128990462130),(1287,436895898602479645),(1288,117661570228358),(1289,567041827846159105529970335794),(1290,8855464076159572877366),(1291,68723168157716),(1292,62128917282845),(1293,633898146676441616215547707565),(1294,68723637919776),(1295,633901471333153050184327495884),(1296,572025877857533981),(1297,100067437764742),(1298,1148555905367113890),(1299,68723033899040),(1300,68727664943149),(1301,11878760480),(1302,30240126844950),(1303,7584096273),(1304,55531511914516),(1305,114905475416096),(1306,572025878663045173),(1307,563017031214735452),(1308,8892267485169968095374),(1309,1026919676791791668),(1310,38387896282779900655026220),(1311,1026920776303419446),(1312,563017029469773901),(1313,81919790981188),(1314,243207025671061508),(1315,6510313489),(1316,9003056068993059692581),(1317,67623992074260),(1318,75566940623001156505264275),(1319,508963939007643716),(1320,554002134774620228),(1321,563000536661000252),(1322,508962288934977606),(1323,1026940575633997924),(1324,1324087980348203017),(1325,436895897662758932),(1326,62128917225501),(1327,6493974575108024533128),(1328,66497856775238581375606917),(1329,9335097462319832473769),(1330,108307600261140),(1331,8523333683),(1332,436895898602676292),(1333,74356280566225577107046487),(1334,9445881522749001547966),(1335,6715317457704702353462),(1336,9002984002601855197205),(1337,8560320698775009263749),(1338,47833453846550),(1339,117661570228391),(1340,8117414157133615890579),(1341,6715263423303052083232),(1342,62870636653085369849487502),(1343,563000534983155732),(1344,9408695262138332397718),(1345,119688268305299409180672066),(1346,594278926303732229409510375560),(1347,2039860),(1348,7674566190327676371077),(1349,8117553784115428565140),(1350,16913473660),(1351,436896998315434013),(1352,9335065929974743187652),(1353,2039862),(1354,139648782286864),(1355,486445941139071012),(1356,1153058410315186389),(1357,562997787881807901),(1358,9445818464106941358256),(1359,4058752127208035762198),(1360,8892267488468502978696),(1361,69827176570983),(1362,562996688168853533),(1363,2576145826152901538770988890079285),(1364,66497856833787026402869393),(1365,631419243840446821342454792354),(1366,73752924596188818204934349),(1367,136349576364152),(1368,314470321470415540720478142508),(1369,57181517570086),(1370,1144032512986611838),(1371,4686026999605779816518),(1372,344406633689511840148722944417902122680468),(1373,563017031214735420),(1374,9076843046387410321479),(1375,68723436593188),(1376,6912925718),(1377,626464157218722869561577939092),(1378,1153045214430691536),(1379,8855473099851636269140),(1380,56630687973398),(1381,4612194982366663966773),(1382,972894631594852533),(1383,9445881518900173889726),(1384,77380661366797577248817318),(1385,633901773564567401644704571412),(1386,108308875313160),(1387,508963937061052424),(1388,8781690634858913120422),(1389,56631627538470),(1390,77379997225458082443272352),(1391,9408911461862038323366),(1392,8892371100950437871782),(1393,7674638256168252801159),(1394,4685981960860727042096),(1395,544997684566949905),(1396,508963939276185677),(1397,77380587570812985120686244),(1398,105181121517887267174752284),(1399,9076870068535266418886),(1400,73752444949314401467441285),(1401,29140279623709),(1402,117109263868038),(1403,47832447107091),(1404,1035926876180766772),(1405,77380661380311127124476073),(1406,1787976885251260420),(1407,8855473082259450224692),(1408,74357830281905344559308966),(1409,62126567981073),(1410,8855464076159304409142),(1411,1144039658134380649),(1412,1026920778719633462),(1413,1026937271394050132),(1414,9298240002412830990441),(1415,1080990362527146085),(1416,98966516506685),(1417,4169432579003291901989),(1418,1026919679208005684),(1419,1135032458745421929),(1420,69823149563942),(1421,68725986533393),(1422,508963939007627272),(1423,382843355748802580),(1424,5152341178370925285344435263357094),(1425,468418346409451527),(1426,4169459613798752714829),(1427,9261373529272213880982),(1428,968371786755506323),(1429,118209647976595),(1430,572025878662840349),(1431,47832917008403),(1432,53332421550148),(1433,53332421550112),(1434,9408956488510785290360),(1435,45633893752854),(1436,9445872510600199241915),(1437,270245118056210477),(1438,131956697145449),(1439,69822679752751),(1440,21103786607843360037038932946305007660),(1441,1144034165945630846),(1442,6383334645811997974663),(1443,572025879736918076),(1444,125358017388685),(1445,9408884439712303276198),(1446,8389484636),(1447,8389361723),(1448,69827176046639),(1449,9445872510601273245907),(1450,8523227183),(1451,307042983687519092713074475052),(1452,77380144848956864486310063),(1453,307042983687456031321362907180),(1454,68725651120160),(1455,131951059804241),(1456,468430992672219143),(1457,262473817100029646078455365636),(1458,3837377684772437008389),(1459,138552894537852),(1460,77380661380308928101482672),(1461,486445941273698372),(1462,119687567288490562035482690),(1463,468429892825489444),(1464,901257829432703996034072281156),(1465,1040491),(1466,1040443),(1467,626473226745202411854532853780),(1468,468430992873545735),(1469,1148557009039925461),(1470,572024229395554336),(1471,981897982155816976),(1472,69827377455136),(1473,37782953708079925550268453),(1474,4612172464368527114300),(1475,468427692124020744),(1476,74357461157846294518423702),(1477,68725986992208),(1478,626473226745202394264494555204),(1479,9076766462650871070886),(1480,76473782561670216627486877),(1481,58830852235332),(1482,69826370846779),(1483,8892262985418631422092),(1484,8154420226473410658320),(1485,631425893006340754539971584148),(1486,2271899778577775274351287710793772),(1487,15053047628335000698926),(1488,69822209974304),(1489,981902380337037398),(1490,14757962747159199006766),(1491,314468809833471633322032873516),(1492,626471413061253001856599474333),(1493,5192923331156999209148156613042296),(1494,73752887684684622807072900),(1495,508963937866604583),(1496,604180029024783576819063898120),(1497,1026940575633998021),(1498,118211728097364),(1499,69826572345423),(1500,69822679760918),(1501,68725986557981),(1502,794641),(1503,9297978721614351212598),(1504,37783101295547713162223684),(1505,1080983771162443888),(1506,5192928282312693481398185753854097),(1507,68727664771117),(1508,66498484090639526938181777),(1509,9445881522748665798861),(1510,8892267488468502978700),(1511,9445881521099734130863),(1512,6493974569610130817159),(1513,1842000837849948164),(1514,6510207008),(1515,563007134804754509),(1516,391858252256043027),(1517,1787985130246430726),(1518,130307430326404),(1519,69822679785494),(1520,468430991464718404),(1521,8560081976655523119113),(1522,56628540227631),(1523,463901001544548359),(1524,468430992672694351),(1525,109414628261968),(1526,14462814868921438027822),(1527,130300517253180),(1528,88255422209552704338296836),(1529,9408961004756541432034),(1530,88859811269309688327757847),(1531,9187451443338951557268),(1533,11275526276),(1534,76473782561672966145056988),(1535,76473561133181836385869936),(1536,9335065929974743072916),(1537,62129789796369),(1538,756691059463995524),(1539,4612194982366663966780),(1540,468429892288561160),(1541,4990042280206309504228330138943636),(1542,1067410293070250052),(1543,1080989266169765993),(1544,756685011478978692),(1545,508966138500882449),(1546,74357424381469331744276614),(1547,42041521148065037662562302702543601718),(1548,126455112474729),(1549,62870636653085369849487496),(1550,131952670613609),(1551,92369514045574),(1552,9003074085041173471396),(1553,6912925781),(1554,1121526065091354820),(1555,69827377668125),(1556,9076770979996407218326),(1557,508963939007438885),(1558,1121527164602982497),(1559,69827176570959),(1560,307042983687519092713074475045),(1561,468429893161099300),(1562,959382730382033028),(1563,55531042127892),(1564,508966138433806372),(1565,68725987041312),(1566,10256777048639016419346),(1567,8523726939),(1568,1148518522240155798),(1569,1148550411634647206),(1570,9003002018649834406021),(1571,9187469459386929922181),(1572,62871706577752443885592712),(1573,549493036112338997),(1574,981901280825409620),(1575,77077913146324988097437841),(1576,1013430876733325493),(1577,954849442665644116),(1578,72845344589573134576918664),(1579,66498483964537087903039633),(1580,544991085618315332),(1581,712771),(1582,47834460635158),(1583,1148557009711145135),(1584,9408911461862038323398),(1585,9482765963555997745204),(1586,29140413816852),(1587,46732801359901),(1588,46732935602205),(1589,75323526398020),(1590,8523368657784919343254),(1591,1013429776952729733),(1592,9335178530960543547549),(1593,9408924972660920205478),(1594,119311306784854),(1595,9335065929974743187604),(1596,53330475188253),(1597,2576128490155799620174094440783916),(1598,9076770979996205965462),(1599,9335174015816044224660),(1601,69823015346208),(1602,9002984002601856114836),(1603,72846488539946319787458735),(1604,68723033915428),(1605,69827377897575),(1606,9445854496203099398360),(1607,9445854496202428293336),(1608,8302007727800557535380),(1609,572025879736934455),(1610,9187577559523157352663),(1611,9335137996365948010660),(1612,73753182904656193364926645),(1613,81917643235378),(1614,563003285440184388),(1615,604186074354943536044875022504),(1616,633901773896676373163666931885),(1617,88859885128367218314625047),(1618,32988369035296),(1619,15089819494550180372486),(1620,563003285440069692),(1621,131956831363177),(1622,633901773896676362166604251298),(1623,972863841108033671),(1624,572025878662783005),(1625,563017029805056045),(1626,32039855016569794759639046),(1627,563000534513369133),(1628,138551150149807),(1629,391858251249369095),(1630,1022438075987951764),(1631,9261364524271848161428),(1632,6510190624),(1633,9261364533069216522436),(1634,7674633757517434462344),(1635,1121513419298078901),(1636,9076770979996205891767),(1637,1116979029250982008),(1638,30830043577577798159613956),(1639,138549807513654),(1640,8892344050210917433480),(1641,12876304794493026664514),(1642,20605184100368234344513846969725632540),(1643,9335097462319832539309),(1644,17614360195764928077432756408097587204),(1645,17282053276049279438216880597648973828),(1646,1747451633954234372),(1647,9003096605238333579460),(1648,490949539357368390),(1649,14831853648),(1650,1134986279256858705),(1651,102266125434927),(1652,1319590975911280644),(1653,563003285574426644),(1654,1117016417277411448),(1655,4990047236500344315675665480597638),(1656,32038674285319895036256262),(1657,11769500150070453567554),(1658,1148554810352263394),(1659,604169449632427742867517317268),(1660,936844941103202449),(1661,508967238012510256),(1662,67625804243023),(1663,4685909891720273322016),(1664,14026547232),(1665,136905774579814),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,468427693399597124),(1669,8389402653),(1670,71939646596761015184359593),(1671,5839142991),(1672,103915929854108),(1673,4685981958661636546622),(1674,8560329705974398263431),(1675,19949194611138482535448580),(1676,13503521126143398363185),(1677,562996686692458525),(1678,490925348289396781),(1679,626467786025566774630070681732),(1680,6107619398),(1681,9076870068535266394151),(1682,633901773896676362165463302301),(1683,626456903884949910397247062068),(1684,9076870068535266394247),(1685,734156016010969188),(1686,140204377211000),(1687,609138438938087858917432672390),(1688,2535581007852476998544656895000622),(1689,1071984270166507591),(1690,981897982156111924),(1691,9003074085041039228965),(1692,1819512527802261548),(1693,47834259185683),(1694,1652879341253935148),(1695,119989097627488584571437060),(1696,5838651411),(1697,68723637919792),(1698,454910295165779973),(1699,262474118187664802384907116550),(1700,1842030525804879918),(1701,69825901289534),(1702,8707908163813708046500),(1703,309517049676330112222436499502),(1704,68726725238869),(1705,126457663250599),(1706,90713736257586),(1707,14610298722576773791788),(1708,18777597050402363529304283675741339692),(1709,9408924972660920434886),(1710,69827377856572),(1711,55531176370196),(1712,981897982156128310),(1713,60480119693399),(1714,1135026966690889852),(1715,2292182188181463838263381710028846),(1716,1035947774888738918),(1717,68725987041360),(1718,9335178533710396661980),(1719,69827176489039),(1720,1002768005627685544232784904196),(1721,6912958551),(1722,2150098843603384418180325745795078),(1723,1643872141999194156),(1724,68726724976693),(1725,391858251249393671),(1726,62126568210477),(1727,68727060545581),(1728,108307734503444),(1729,123615875171906914477318165),(1730,436895898468458528),(1731,2292174755704676234238832587186220),(1732,73753367372096930460311721),(1733,32040297616812779986280454),(1734,9003096601389706879145),(1735,1819524075560099884),(1736,2535563671855448907461402672087084),(1737,119860593524904),(1738,140200551743650),(1739,574473396463276071850569334837),(1740,76473561187226685007012004),(1741,68726725247029),(1742,67623992074276),(1743,72846230123374959975014562),(1744,247607957420766206619247853574),(1745,1819512527668027438),(1746,92369446740029),(1747,563000534983155748),(1748,16912449590),(1749,9335137994714465509540),(1750,47834259185671),(1751,468430992873914404),(1752,69827176136751),(1753,10805313564),(1754,1499188),(1755,1157565308946677872),(1756,10804756496),(1757,15033884768),(1758,981897982155915292),(1759,11275608092),(1760,62126098341920),(1761,1040457421158785193),(1762,52896740328292604724740232),(1763,6494042131851214160008),(1764,16711483446),(1765,12282396724),(1766,1085469776657326242),(1767,123156644495414),(1768,783720904035377307),(1769,626464157218677832465591206033),(1770,15033172022),(1771,572019282331631663),(1772,139649319157814),(1773,139649319157812),(1774,9335119980315284979874),(1775,3136189716049103593478),(1776,100065692647478),(1777,11274731572),(1778,37783101313563761207640132),(1779,92919201955868),(1780,6641535016898080571444),(1781,4686035998007800537143),(1782,140202766598240),(1783,1035926876180856884),(1784,604184865318429938479120285828),(1785,5192923331761572848961158962184408),(1786,609136625549358410580089585726),(1787,563003285440184340),(1788,4058752127208773836847),(1789,2292169807571370293487072987627524),(1790,9445881522749001294014),(1791,9408961008055076266200),(1792,8449563661043385049253),(1793,4990069519723467428909853051265186),(1794,9335065932723052249140),(1795,8855473108647326589028),(1796,4612194982366664106037),(1797,563009331076177940),(1798,68726724927508),(1799,2069021201088611412086966391554052),(1800,572025879736918069),(1801,5030572422885494246260189608714261),(1802,572019281996062807),(1803,9408915964910768808070),(1804,10134151253),(1805,1117024664285020265),(1806,3136216737647807332357),(1807,139648111247486),(1808,563005485268770869),(1809,1153061709319823535),(1810,3837386691973973835783),(1811,277331515939669825596911108140),(1812,9076622340865188479126),(1813,136354542370936),(1814,77380144799410672119685280),(1815,1044962118283944007),(1816,9335183032362221281449),(1817,62128917037073),(1818,10773348928149528936452),(1819,76473450488720902581428356),(1820,8855464099249048592480),(1821,631419546256495266526410383522),(1822,633901773564580930591904145490),(1823,66527366406229),(1824,66527232188501),(1825,9335137999111840972962),(1826,77380587593335931865112749),(1827,633902378470275652670125785245),(1828,810742502202318983),(1829,604186074354943536044875063464),(1830,1107989974220161190),(1831,1044962114592628775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3082386c0f90239 0x51442548a38ade 0x24a61068138828b 0x1faa5c4c3031711) (w 0x29b2507c8e1141e 0x2b7445245f78bee 0x13646c94add8d6e 0xc0c325826897f3)) (q (w 0x308637f8da284d3 0x1ada640c6971bb9 0x364a6eec5c10996 0x189c5be4e5189d6) (w 0x8be1178c2c96fb 0x27f2729c013129d 0x13ac6b44e559c46 0x122472a86ba9caf))) (q (q (w 0x194434987f509f6 0x39561fd8a8f0fa6 0x210a72cc25b1335 0x106472a8e5b923e) (w 0x229272ac849109e 0x5a42824e5d876a 0x320435e4e5f88ea 0x17da640c9fd0d76)) (q (w 0xadc17645f79bfa 0x398e272883e9cc3 0x1ada72ac84f1caa 0x6d47144e5d9cba) (w 0x39961a78d1e9c53 0x323c0878119045d 0x20fc6af810f9082 0x210208cc6c3089e)))) (q (q (q (w 0x46423a8c8f1abe 0x372208cce550ca2 0x211408c88430fd2 0x46672a8849106e) (w 0x113c41f8aa7021d 0x212441b88450d86 0x20d42ca8df2821f 0x11d415284c3191e)) (q (w 0x2fc3e98651021e 0x106472a81191cb6 0x36fc70c822e821f 0x368a08cc83f089e) (w 0x464421422f847a 0x1bd4553891f1082 0x20dc424884f107e 0x43c37186d5108a))) (q (q (w 0x43e0a288330832 0xf0a08cc5d11ab1 0x56419041458106 0x9a61348b888fd3) (w 0x13f2530c0d514c1 0x43c4254aa7862a 0x356633a8e289713 0x25c04982351a5d)) (q (w 0x314e06c8c52812f 0x378215ac6a50569 0x194c6474d2f81f2 0x2ba62b38ae8991f) (w 0x5ba40bc661102d 0x19646cc416f8dca 0x2ffe0bf8bfe9b33 0x279a6eec6591bb9))))) (q (q (q (q (w 0x7dc5ad43298652 0x30e09a80c293cf 0x260a572c55f15c9 0x4d468b4983826a) (w 0x345e3508d2696b7 0x37b22f6c6d70bd9 0x19646404d2789ca 0x34c62c48d309903)) (q (w 0x391a6b3c5891acd 0x162c08c4de18dae 0x25e11680968233 0x178a116c1a312e1) (w 0xbf45ca45e3800e 0x1e0e36b878292e3 0x305a193c3271179 0x57c0a348bd835e))) (q (q (w 0x28f65b98a3c828f 0x134a55cc63d1571 0x205c40d44d3864a 0x206e32c8bfe902f) (w 0x2d124fdc55d13f5 0xb6c68d4b4582be 0x1e0e1748782972b 0x51a193cb73064d)) (q (w 0x5fc55c414781f2 0x2ffe67481889573 0x390a087c2a9021d 0x27f435d86bd0d2e) (w 0x33a6155810e982f 0x299620c8a650f09 0x1ada059c1270165 0x191c14e4d1b8772)))) (q (q (q (w 0x13646764e198c76 0x38a61518b8899db 0x1224721c6430d7d 0x244c49e85b51b32) (w 0x60453288fd0ac2 0xfc13c827b0582 0x23c432c8259120e 0x203c293493d99d2)) (q (w 0x24f2407c6590b82 0x22045c488671abe 0x1afa49ecce91c52 0x299624483351986) (w 0x33a449e82a71095 0x2e260f48ba8927b 0x472087c10f1095 0x17c45f94cc380e2))) (q (q (w 0x34d26afc50d0ae2 0x1b846464e2989e6 0x1944332895e9c8f 0x90411e83ce92bf) (w 0x238c709810e9cab 0x1fb4219844f08ee 0x25dc674893d017e 0x23f42dd88069c27)) (q (w 0x2eac478855d19da 0x16ee26188290dca 0x36b45d5cccd13f1 0x14345318ac30422) (w 0x159c2b088f111fa 0x2dc20c85bb1226 0xfc2ab8829114e 0x5a406080bb120e)))))) (q (q (q (q (q (w 0x384c05f87ed0986 0x33a449e810f1366 0x241c2dd803e9cb7 0x43c70980bf0fda) (w 0x38ea2ddcce9127a 0x32042868ca103d2 0x23c447e86591bba 0x16ec48985670ac2)) (q (w 0x396c48d86930db2 0x43c01f85571052 0x2fc3f684c3120e 0x219c7098ce9127a) (w 0x10ea01fc95b19d2 0x155c20c897314ca 0x2102087c03f0686 0xfc1a185bb8ad2))) (q (q (w 0x153431a86b8927b 0xc1414c85bd1c8a 0x1a4c36b81f50bca 0xc5452542998cea) (w 0x2c6472786ca92b7 0xf2c51e4a6588a2 0x1a0c20c84510d1e 0x213c21c84890d7e)) (q (w 0xa6464f81f1040a 0x17f43fa84190542 0x149c19a88a30a66 0x24f42da86590a1a) (w 0xa6601f83430aae 0x2e362da86591719 0x288c30d83b1069d 0x7bc2f48b01036e)))) (q (q (q (w 0x9fc5c6863b0d2e 0x10414c82ad19ae 0x14344518527066a 0x155c33c84190866) (w 0x196401f83430fea 0xd0c60c893d0b6a 0x292413e4299807e 0x155c05f82cf12e6)) (q (w 0x1ac4503493d8686 0x3072358c6590912 0xa6601f83430532 0x20d2503c2f914c9) (w 0x81464f4a2385f2 0xd0a524c50d1146 0x286c71d4b8d960e 0xc1c63084eb1b9a))) (q (q (w 0x286e36b81f50bca 0x19b450d817b0a99 0xd0c2ab8b8d0bca 0x2bea650c299007e) (w 0xc1c6e681ef0b7a 0x2e3436b81f518be 0x5fc31e8299007e 0xd4c62e45bd9942)) (q (w 0x6bc185889101ce 0xfa185c3430aae 0x158c47448919c82 0x16f4448c891171b) (w 0x236a2dec03f0686 0xbc436549819302 0x153c32585cd053a 0x114c1a980e70aa2))))) (q (q (q (q (w 0x6bc325c67508a2 0x317e1a185570832 0x21da650ca0710a1 0x155c20c8e41140e) (w 0x16f414c8c5f0686 0xa8c14c45bd807e 0xd0c2de889098bf 0xad462545bd807e)) (q (w 0x360c21c827702e6 0x25cc185888504b2 0xad62998419115e 0x1144229804f1305) (w 0x25cc05d80c1140e 0x298c2878419056a 0x149c19a88a30302 0x206c50d86590b6a))) (q (q (w 0x155c14c850d0bfa 0x328215ac03f0686 0x286c15a886b0616 0x298c2fe881b0832) (w 0x155c2de82990a1a 0x2bea15ac03f0686 0x228c36b8c43037e 0x204a0dfc5b50cb2)) (q (w 0x240444289211b06 0x10e4244889b121e 0xad42de841912e6 0x304610430b800a) (w 0x35ec5f282770176 0x24044428259131a 0x22460028419121e 0x25e416089ef0df5)))) (q (q (q (w 0x60431e88910dae 0xc2c19a8dab0a4e 0xa641a18557151e 0xad42de85b50cb2) (w 0x35546cc430b807e 0x378463387e08df7 0x96416086fb0c7a 0x239c43a86d712f2)) (q (w 0x16d432c8c5f0616 0xa642fe85bd1036 0x8e451986208617 0x1f540ab86fb8642) (w 0x25e43c184890582 0x21ac423885b0dae 0xd0c2ab86a10616 0x16d432c850f007e))) (q (q (w 0xc2e14c85fd0b7a 0x13c6ef83750879 0xd0c20c845108a6 0x6046d54783807e) (w 0x10f4160833504fa 0x196414c8419021e 0x874666410f8b6a 0xbe44fc86cb0a6e)) (q (w 0x11443c180e5009e 0xfc09a83430832 0x16f408780bb0182 0x158c42f430b8616) (w 0xfc1a182b50f07 0x17b43f2430b8616 0x13846b445ed9202 0x240444d84af097e))))))) (q (q (q (q (q (q (w 0x16f415a830b0ac6 0x3682423c03f0686 0x224617c82591af6 0x2244457c56310f1) (w 0x2ec71e82c10546 0x10644238135021e 0xa6401f83430aae 0x1b9415a85bd0a1e)) (q (w 0xd0c15a87830616 0x15a446c410f807e 0xc2e1538298856b 0x2ce40f7410f821e) (w 0x2e322dec65d05c2 0x179456f48478ad2 0x24860bd817f1062 0x7c01180190665))) (q (q (w 0x286e5878e0692f3 0x28ce32186350d75 0x43c01f8b3d0685 0x2b7e2b5887e951f) (w 0x1e140c0810f131a 0x19644b983350532 0x2bee547803f0686 0x2bec587c56b10c9)) (q (w 0xfc1a1810f18be 0xd0c0878ade95f7 0x37f45e14b39807e 0x4f440786b1096e) (w 0x574059830705c6 0x245c507866d1c76 0x298c32c8433104a 0xb0c29840b38a1a)))) (q (q (q (w 0x15ac05941d783ae 0x360c0b98c4b0d06 0x10642278b39140e 0x143c14c83430aae) (w 0x43c62f8005151e 0x2bec05b8533007e 0xd0c0878b0e8167 0xd0c65580b3007e)) (q (w 0x2b7a059c10f007e 0x43c14c834307ae 0xfc547865918be 0x38ec5d58916860f) (w 0x5a456181e90422 0x21fc3f58d7b0986 0x2cc0878419104a 0xa645318533000a))) (q (q (w 0x317c49e83430aae 0xfc547850d0cb2 0xc1c06080bb016e 0x2c3c01f83430ad6) (w 0x32ac01f810f0686 0xfe01f810f0686 0xfa059c4d71785 0x23b43a3403f8616)) (q (w 0x61c437410f9b1e 0x256214cc75b04fa 0x13146c943078dc6 0x10a44d3430b8966) (w 0xf422243d781a2 0x24ea358c34d14e6 0x203e32d86931142 0x239a437ccff09fd))))) (q (q (q (q (w 0xc7a450c6e50dae 0x8be6c7831d045e 0x24f603e80e10285 0x283e04883d50145) (w 0x196c2e083490a5d 0x7ec0f9860e951f 0x77e0ef8ba495f7 0x33ba113c22703dd)) (q (w 0x339a59cc1af0cea 0x50c6d18125010a 0x9c07086ff027a 0x12cc2628dbc810b) (w 0x2e961208d8e971b 0x2eae286819514e5 0x17342a786c114d5 0x189449586c505e2))) (q (q (w 0x1f72325c6750c96 0x32b2360c4bb0986 0xa62535c64302fe 0xc5414c4c219b46) (w 0xb4c3a34c5f85f6 0x2e9419042c5858a 0x1a2c23f42d3863a 0xcfc4cf447f883e)) (q (w 0x1db25d2c187104e 0x114c57e841f15d2 0xb4c0ea8da29943 0x1b447c41d5845e) (w 0xb0418c8774845f 0x1dd612d827885a7 0x9f253cc0d114f1 0x1b22652c2cd194a)))) (q (q (q (w 0x15dc50342bf857e 0x1b0c17c86ef1256 0x339e166893099af 0x299222ccb7508b1) (w 0x14422b4a659256 0x27e2674c0eb0526 0x34925facbdf17ea 0xdea677c65b0992)) (q (w 0x17d42aa4d2586a6 0x190c3418df49ad3 0x7c5084d998c76 0x377e2b586089b57) (w 0x15442a683dd1b55 0x1a54225800b0692 0x196c31d86450d2e 0x11321eec5730a1a))) (q (q (w 0x196c4d38445115a 0x8c19648ad8992 0xd341a4839f003e 0x8c198844a9b57) (w 0xe7c00f80191766 0x37d60da8c169bc3 0x37d2703c1af0c95 0x15dc7034df582f6)) (q (w 0x32fe1a88cbe9c27 0x50c03e81230f3d 0x323c4584e3d827a 0x1152722c6e308de) (w 0x391c7224abd957a 0x32fa722c65108de 0x50c49e85c70106 0x33ba49ec4c90cb6)))))) (q (q (q (q (q (w 0x8da65fc6931c46 0x6b4123808f061e 0x8de0af8dd30be6 0x33be3f08811197d) (w 0x13cc727c4c51a69 0x7d45e78cad09d6 0x19b434987f90dae 0x393e2598e4e979f)) (q (w 0x396e01d8037013d 0x8f46664e6786a2 0x27fc4fc8e6981d6 0x2d4c2254e6b97be) (w 0x19a5a9c3b1076a 0x1cac1ae815b07fe 0x31438787110de6 0x107c2294067826a))) (q (q (w 0x1d0c39c8bf48e23 0x2d4e32d8b528e57 0x31401a8b3f0351 0x1bcc37b870f0e6e) (w 0xd64fc82f9026a 0x1bcc5fac70f0189 0xbc13b4e6d826a 0xfbc3b54e6f9cda)) (q (w 0x75466084ff0ea6 0x108469d41d582ae 0x39c60af8dd29a77 0x330427f875316d9) (w 0x39b45228d4096db 0x38be71784509a83 0x275449586cb033e 0x132411b4e7385f2)))) (q (q (q (w 0x39de0ab89dc9ceb 0x1cfa73cc2a30fa5 0x1c6c422884f12d6 0xd744c180ed0306) (w 0x9f4143893508a2 0x97412d862d0c4e 0xa8c16780b704f2 0x36473c82a31092)) (q (w 0x37841f18a888307 0xd2c01d834d18de 0x11c42238427088a 0x15541f08daa92d7) (w 0x47402a80570b0a 0x111433a80fd0372 0xdc386405588e2 0x192402a8c3481fb))) (q (q (w 0x39e40b480fd0546 0x111432d8447084e 0x2af207ec4bb08e2 0x19d408e80e70536) (w 0x1c3612187b28537 0x5440b68af31092 0xdc2c2829a9513 0x2a2402a8797069a)) (q (w 0xa8c2138417088a 0x3f423886490852 0x196c25d8471088e 0x32041848e1880ab) (w 0x13d207ec81d0d76 0x26142aa812707c2 0x27f4181809713b2 0x19d455c80fd05d6))))) (q (q (q (q (w 0x60c02a8dba81fb 0x15541f2806280ab 0x1546da418386d6 0x1ea416e802480ab) (w 0xc0e046809e8537 0x1b24533868316ed 0x21dc167829887cb 0xf9417c82fb0fae)) (q (w 0x2dcc00f8dab0776 0x196c09a84e309b2 0x2c82544c0450976 0x60c22883530356) (w 0x110c31f84170c92 0x11c425d865b1512 0xb7443f41ab8362 0xb744424a898fd6))) (q (q (w 0x44c14d81ab0fe2 0x2dc06680db01b2 0x7443bc41ab855a 0xcc40bd8165023a) (w 0x2af6324863f089e 0x2c86238807512b9 0x2c8455e806f12b9 0x6ac2388c770852)) (q (w 0x26720d5c055055a 0x2c861178abd86a6 0x2c843da81531605 0xab40d8886510d6) (w 0xbe406680db1002 0xfc4c4886b10a2 0x2002581c0550356 0x59408e8037001e)))) (q (q (q (w 0x2c0c63b8c010852 0x3e23880550356 0x36c06c80f70535 0x114a01bc0b7019a) (w 0xdc63b841701ce 0xde007805508e2 0xffc18f82d30635 0x19143da856b0486)) (q (w 0x200406d8c4512d6 0xbe40b280f101ee 0x214423884bb0cb6 0xdc435886710ca) (w 0x1f82007c055001e 0x2dc06c8931059e 0x24c405e8e6a806f 0x6ae5ef80e9059e))) (q (q (w 0x24c413b802f1cd5 0xffe5ef80e904b2 0x19146cc85230895 0xb0435d86bd103a) (w 0x1f846d984c907fe 0x1bbc0cf80370356 0x4d429989f905f2 0x21d447388e10cb6)) (q (w 0x3e02a800f10b6 0x2a4202ac2cf1b65 0x8c1cf8331065a 0x1dcc204801f0032) (w 0x11c425d85050f5e 0x148e0b281ab8dca 0xf3c5cf496b801e 0x31c41038e369607)))))))) (q (q (q (q (q (q (q (w 0x37340378d9903a6 0x4943ed883f0aee 0x4f453c8143010a 0xb0416787e10992) (w 0xdc40888dd026a 0x2f7c07582f9165e 0x36ec43a89f9033e 0x9dc0178034840f)) (q (w 0x81a01ac2591262 0x2cbc075803500aa 0x14cc01f82f917be 0x25ac4738dbb10ea) (w 0x148c42d4055801e 0x2a42007c00f00aa 0x1c4c322805586a2 0x4442b885051be6))) (q (q (w 0xc1c25d86e301b6 0x11cc72386671c8a 0x3c4e481118cb6 0x3c151883a801f) (w 0x22ec22c4207807e 0x3ac01a82cd13f2 0x231417c8b2f17be 0xc1e01f88bf0a66)) (q (w 0x138c4da84d91899 0x1f741838b218dca 0x3ac01a82c1059e 0x21c417c8bdf165e) (w 0x22d442b8533040e 0x81e01f800f118a 0x3132183c6591145 0xb3c08f86c10f5e)))) (q (q (q (w 0x132440e46c18582 0x3e4134481d81b2 0xa8c3fa858513fa 0x9a6175844f0cea) (w 0x2a1431d86431ad1 0x23c5a98e5d07a6 0x1dc7388cc5048e 0x20d43db87fd0016)) (q (w 0x207417182eb04d2 0x7544d780d90992 0x4d429983ff145e 0x2dcc27b86ef0cb6) (w 0x9641d5872a84d3 0x27f4151821110fe 0x2dd45b98533103a 0xb8e4778849104a))) (q (q (w 0xbe45bbc2a310fd 0xb8c3f58157063a 0x13dc37782691092 0x3e40da80fc84d3) (w 0x113c15187f51902 0x132406c865b09ee 0xf4c2fa854e81fb 0x39c46628b530822)) (q (w 0x1ff42b988bd00ee 0x132407e88350f6e 0x28bc0ea89af01b2 0x13dc09a853307fe) (w 0xbe453240fd96e6 0x381c0eac87f036b 0x9a407e88490ae6 0x110a07ec4f70dde))))) (q (q (q (q (w 0x9a632d84b3084e 0xb8e2da856f1491 0x23c5078487029d 0x283e213864e890f) (w 0x1f5a5a9c62d123d 0xc3c6564b9f859e 0x2f742214c358d26 0x19ec32d86b7188e)) (q (w 0x36aa33dc63b0c7e 0x233e06388cf0d2a 0x24ec45283bb0889 0x349a452c6930cb6) (w 0x341249dc8e71796 0x233c5eec4b3098a 0x37345ac81ee98df 0x16d4321869714c6))) (q (q (w 0x1ce43ca4b598af6 0x196c62280548f2b 0x2d2409d40558976 0x2d644674b498896) (w 0x11c406e88a4995b 0xcc45484d698976 0x6dc1b585549523 0x18fc2254d998bea)) (q (w 0x1fec3218c989b77 0x15e42da80c7132a 0x1c4c32280548ff7 0x326625d865b1cba) (w 0x210a6e6c39f0661 0x17da6f9c8490ac2 0x203c09b8e611a22 0x4de25d865b12fe)))) (q (q (q (w 0x29b22fbc2e70b79 0x146c61a83351b76 0x1ad632d85990d6a 0x3942536c4f30615) (w 0x36ee5e58d1189e6 0x381e5e584f31cad 0x2b0448f828d1255 0x156c4278e379566)) (q (w 0xf2c10e8b029c8b 0x2dd449586cb08a2 0x213c5b982f913f2 0x391612c8e450756) (w 0x176c5bc862d13c5 0x2b6c4fd8ac1123e 0x278e5ba8b730ab6 0x177c4c84e51909e))) (q (q (w 0x266c3ab87930756 0x2d541f487690e8a 0x13fc6608753063a 0x2dcc0ab82cf15e6) (w 0x27642aa475796ea 0x305c04b85e90612 0x13246fa80d91572 0x3e43ab87d31b7e)) (q (w 0x1fd442188350cea 0x316c2fe865b089e 0x17f47228e51109e 0x25e420883f1b76) (w 0x22e0f0824b0115 0x2db448f821d17b5 0x3ac49586cb1632 0x1f4c07282f902ae)))))) (q (q (q (q (q (w 0x1402184c845109e 0x259a24ec3f3093a 0x7cc290851d06e6 0x266c162832113ce) (w 0x1dac17385bd0422 0x13fc27e83e90912 0x2dd40ab8753093a 0x1fd4422884f0fa6)) (q (w 0x15a42fe86a1106e 0x36ec04b8833102e 0x1fc204bc841107e 0x1f4a173cb8d09e6) (w 0x38622dec4fd02ae 0xbc441a80e7033e 0x1b244bd8ac11566 0x3064341894d1086))) (q (q (w 0x2536697829c8eaf 0x1a8413882e30ead 0x143c2fe865b007e 0x112a3abc995018e) (w 0xa0e32d8aeb0506 0xc8411c8d010c39 0x1f4c6d581570bde 0x20cc40b85f70506)) (q (w 0x1a5432285b50fea 0x1d5c4ca82c1018e 0x132424485bc8507 0x13cc5c642838506) (w 0x13240ab82e68eaf 0x25e141809685cf 0x20fa141c24b03dd 0xd6c5014097812e)))) (q (q (q (w 0x36465f884307f6 0x1fd4424884f0fa6 0x20743f84ab98cb6 0x2bae69d8e6c903b) (w 0x247a56ac3fb15a9 0x305e5518bdb8c4a 0x27746ddc0971091 0x1f4c2648ab89beb)) (q (w 0x3f460b88429573 0x20cc60e8ab90d86 0x205e33c87d3102e 0x36ec6fa815102ae) (w 0x1f4a55cc0970582 0x1aec24484c91432 0x2ae432d884f0d26 0x132415f4a199b76))) (q (q (w 0x55c40b87d3062a 0xafe32d89dd02a2 0x286240bcd991b25 0x25c55c8dbb057e) (w 0xafe06e844a812f 0x212204bc097107d 0x25c36b8a199cee 0x90469c4ab989ee)) (q (w 0x213a6ddc321063a 0x2a5c1d54ab99572 0x8544f38d8f030a 0x279e1678af3063a) (w 0x2a5e36188370611 0x2a5c4d4856913cd 0x13fc2fe8cff0ed6 0x1d4c3778b751982))))) (q (q (q (q (w 0x19e43508ab90d86 0x211441b84f7012e 0x2a5e0ab812d1082 0xeaa55cc48909f9) (w 0xdcc51e8185133e 0x25ec6f189e3133f 0x335420f868b08a2 0x330427e84ff19fe)) (q (w 0x211441b803f0d42 0x25c36b884f0bfa 0x1c460849e389ee 0xbc407c89b9090e) (w 0x213c4ff831b106a 0x7c20380a29373 0x49c3cb808300d6 0x4f4530814314f2))) (q (q (w 0x13c7364c1181b2 0x9dc22880a9030e 0x299c4e8892b07ca 0xba44dc8833062e) (w 0x92c60882c10d66 0x5643d98e71011e 0x1fd432d803f02a2 0x25c36b884f0992)) (q (w 0x1f4c06c844f09ee 0xf942b489e287cb 0x2b521f2ca971082 0x8945428cbd00ca) (w 0x17cc5a584f318c2 0x13dc1a9835b1086 0x280c04780d91092 0x171c4fe858507f6)))) (q (q (q (w 0x13243fa80d902ce 0x10043d98a970fa6 0x25c33c86ef0d26 0x303c424865b09ee) (w 0x334c25543e587ca 0x13243488c708803 0x316c69d818c8957 0x63449a8ce8831b)) (q (w 0x171e69d8c5b0e06 0x17462e883611291 0x1ac22584290f45 0x20c03e80a31cce) (w 0x374c1258bcd011e 0x20c43e684c901b2 0x3782359c65b0fe2 0x1f34359840d080e))) (q (q (w 0x196c27f815102b2 0x24d63f880d90992 0x2d224a4cb73121d 0x5441c98427024e) (w 0x132432d84ff126a 0x22a093c7f101b2 0x92c6434935811e 0x1a3c2e6861a93a3)) (q (w 0x15bc28682e31c96 0x8842ef49e38b6a 0x18944958a678d8a 0x2b563b5879b152f) (w 0x27741f2889b1091 0x18a465184569693 0x278a607c91f06b6 0x20d460788430542))))))) (q (q (q (q (q (q (w 0x4d432d8309109e 0x1bbc4a4876b0e76 0x123c1f383e91692 0x25c33c84fd09fe) (w 0x4b409a83e509ee 0x25a184cab9093a 0x278a55cc4f71b6e 0x213c421897b1356)) (q (w 0x39c42b789d09357 0x20c43e6890101b2 0x26aa4e8c5b50fe2 0x335420f847d123e) (w 0x196c01f86a107d2 0x1bbc184813507ca 0x330427b80970cf2 0xf9c27e84891292))) (q (q (w 0xc264ee8ab909fe 0xb8c18b8d4b1085 0x304416082e91372 0x113c36b824b109e) (w 0x5441f284f7012e 0x364738808f0cb6 0x55c3e987f50992 0xb8e18481590f66)) (q (w 0x2a142258071070d 0x13ac0db82251b56 0x210c2868aab09e6 0xfec501835306b6) (w 0x23c17186ef1092 0x36473881e103d2 0x1fd43e987b30992 0x13dc04b86790cb6)))) (q (q (q (w 0xc240ac815707ca 0x10342038b42836f 0x512171c9d10f9a 0x13ac6d58bc30b82) (w 0x51626483e709e6 0x16d4451827f1491 0x22c10481ee84ff 0x36ac04884070bce)) (q (w 0x9fc35f86970d2a 0x149c1a488a302c6 0x1ecc32d85b50a1a 0x13f427f848907fa) (w 0x6dc3fa85571832 0x22e3e9815707ca 0x330466a83771a41 0x1a8443784fd09fe))) (q (q (w 0x213c4228135007e 0x327c1748c108413 0x39c40f0808f0496 0x36fc10481590f66) (w 0x13dc04b86d70fea 0x36460c850d025a 0x196c2da808b0992 0x30741f281b70aae)) (q (w 0x162c2f0408b836e 0x68c314841f131e 0x23a204bcab3123e 0x2bca0dbc8771c26) (w 0x1d3c0ec81db048a 0x34ec2e386f9071a 0x13fc1fe83e91982 0x13f4247825919d2))))) (q (q (q (q (w 0x76e05e82dc83b3 0x30d40fa41d983b2 0x8263f887d10fca 0xb04125ce6f1261) (w 0x36e435986930d76 0xfc12c8ce903b2 0x34ec2fe81350cb6 0xff427e848907ce)) (q (w 0x24842fb427f89fe 0x381c2bb8e23179e 0x58c66242dd8cb6 0x20c43e685f700ee) (w 0x25c13f82dd10d6 0x4d404583e907fa 0x13fc1f38cc10bfa 0x376a13fc4fd0912))) (q (q (w 0x1f340b186b303b2 0xf9c09a808b07fa 0x9fc36b85fd09fe 0xbc0ab8e6c84ff) (w 0x1aec160893104ee 0x1a4c12c865b007e 0x1eb40488a388613 0xf9c1fe8157171a)) (q (w 0xc2424484c909f6 0x9fc0a88d3b0116 0x1aca184c25919d2 0x55c0ac812707ce) (w 0x1b5c184412782a2 0x25a184c27f024e 0xd6c50183f307d2 0x55c173898905ba)))) (q (q (q (w 0x22c32d803f024e 0xc2413f85fd026a 0xb7436b812685bb 0x33e46e9427f84fe) (w 0x1a2c4bd42dd81b2 0x4d401f86a10802 0x1b2c10e872a85cf 0xd44fc82f9059a)) (q (w 0x280a01acb7316ea 0xc261f386131a66 0x177a1c3c41f15a9 0x247c68781a90f2a) (w 0x1b2c49580eb043a 0x17f417c80e51632 0x1dec576427f84fe 0x247c607841f0e6e))) (q (q (w 0xc0443d8cf287cb 0x1aec17682af0546 0x4d432d8693101e 0x2bcc18e82151bb2) (w 0x22c0968753059e 0x13fc1f48cc104e2 0x17b2157c4fd0912 0xbc40fa88791032)) (q (w 0x1a4c35d82c1063a 0xabc6dc83e50d66 0x9fc32d803f0d42 0x122427f83fd07ce) (w 0x1b5c6ec42af89fa 0xabe13f808b055e 0x1b5c5e582a3125d 0x9fc04582af024e)))))) (q (q (q (q (q (w 0x6da093c27f1352 0x1dac39c89e7181e 0x2dcc2fe875316da 0xabe660886f16ea) (w 0x1a2c0db899f08a1 0xabc66a83e5083e 0x21bc27f84fd1982 0x1db2157cb730bfa)) (q (w 0x189420f87391ade 0xbb65b9891f181e 0x6143158b651489 0x28f402783ab0eb6) (w 0x107c345845308a2 0x1b245ab8a508bbf 0x3b40548c5f0eb6 0x114c228804f06e6))) (q (q (w 0x1c7c27d8793152e 0x177c3b484010e8a 0x3b60ab8b73026a 0xcfc21080471305) (w 0x3424687845706fa 0x6dc07683e906aa 0x4d415785fd05da 0x6143118a3c81db)) (q (w 0xd6c0db8b6f0a36 0x13ec1d683a906f2 0x17f4076838107e6 0xfc35081271352) (w 0x2192076c27f0116 0x3647384127854e 0x331409381d90fd6 0x20943e3807702c6)))) (q (q (q (w 0x4d404589dd07fa 0x122427f83e701da 0x370416241b789fa 0x2dda0ecc76b1b76) (w 0x3b4045827f93ba 0xd5465041b7836e 0x91c1ea8a84855f 0x1dc7388cc5011e)) (q (w 0x56426480d90f8e 0x54427b88250fd6 0xdce4b78e6c858b 0xb4c34986ef1039) (w 0xfc49880350582 0x54427b86790cb6 0xe0627d84891a76 0x1bbc43585951cb9))) (q (q (w 0x1dc7388237198a 0x1fe43ea87b515f2 0xd741b98381054e 0x19e401f8a0306b6) (w 0x122469d815109ee 0x55c16283fb09f6 0x56404580ed0cb6 0x2f946104453836e)) (q (w 0x1145d283810dfe 0xa6c3f187e704b2 0x36c06680d91312 0xb141fd8453016e) (w 0xfc1438d3b02ae 0x6dc07681350116 0xb0407e88848703 0x1edc43c893d046e))))) (q (q (q (q (w 0x19e415189af0ffa 0x280c1ad89a90116 0x13ec24481510cb6 0x26ba229c15907f6) (w 0x55c162845301b2 0x6dc076808b0702 0x331404885fa81db 0x186c0b180771472)) (q (w 0x1ed4435825319ae 0x25241c685c703b6 0x16d4153889b112a 0x4d427b86790af6) (w 0x76c09341b7825a 0x6dc481838d0b8e 0xfa41fe8489091e 0x13f466089dd07ce))) (q (q (w 0x3b409a808b09fe 0x25c17141b782ae 0x252466a82e708f2 0x4d401f86a11136) (w 0x3b44ee8cc1036e 0x122427f83fd07d2 0xb743e3409789fa 0x206c6dc80970fd6)) (q (w 0x27741f383fd0912 0x3b404584ff09fa 0x38dc01a4097836e 0xb1612c8ce91a76) (w 0xd6c3098d0d1201 0x101c50188cf06a6 0x7840f48cc507ce 0x1f3406c80771ce2)))) (q (q (q (w 0x15ec32d889b0fe2 0x187a16ec5fd1036 0x101c2f582530dae 0x13245c68b990fe2) (w 0xb762bd86a105ba 0xb14532892b1bdd 0xa9c0ac82dd05f2 0x3b4045803f0af6)) (q (w 0xb8e04b8151036e 0x8dc501835b11f5 0x1f1c26480d9028a 0x196c40d87eb122e) (w 0x166437786bc85cf 0xc64169860f0d26 0x13ec49884890582 0x33a417383fb06e6))) (q (q (w 0x196c01f8259058a 0xb8c69d84f70cf2 0x56404580ed036e 0x6d443542c5812e) (w 0x2be411b857305cf 0x379c15387f90f6a 0xfec27d84891406 0x5641628989024e)) (q (w 0xfc0db809705c6 0x25e076808b0cb6 0x346412289911675 0xb3c579831d042a) (w 0x1d443c98c0f1352 0xe343a287590e7a 0x1224247889b1292 0x13f466083e907fa))))))))) (q (q (q (q (q (q (q (q (w 0x55c2fe813509fe 0x9fa0dbc09701da 0x25c04581b702ae 0xb34515861a836f) (w 0x376461f8a3d0b9a 0x226c4a4840108fa 0xfa41f284891352 0x13fc27e8cc107ce)) (q (w 0x15ec09a803f0d42 0x280a162c5fd0b6a 0xb8e1ad82ed07e6 0x201c0d683091989) (w 0x1edc43c80771ce2 0xa8c06c84c90cb6 0x26b426480d905c6 0x16d42bd81350cb6))) (q (q (w 0x56416e85fd1036 0x3b404582c502a2 0x121a162c1b7012e 0x51c2a782470466) (w 0x22f473a80771ce2 0x1ff443c87b70ae6 0xd6c15182dd81b2 0x26bc06c8a0306a6)) (q (w 0x2ddc1fd84fb0912 0xb1413f815102b2 0x196c2278097036e 0x25e076808b09ee) (w 0x3b643f829f10c9 0x23da0dbc0e91a7d 0x362a13fc58b13f6 0x24dc14982f705e6)))) (q (q (q (w 0x16242c5870a853f 0x1d1410e8bec858b 0x9fc4fd8adb05c7 0x122416086fa84ff) (w 0x226c36b82ed8f72 0xd1a184c5b50d26 0xdce1be8379005a 0x58c3eb80d91ba5)) (q (w 0x21da1c0c7fd0f6e 0x10845ec43e58546 0xd6c0e48e6d08a7 0x1c1c22986f688f3) (w 0xde41be802d00d2 0x114e09a835b0392 0x1e8a125c2590495 0x396413c448f811a))) (q (q (w 0x9a6134801e8b2b 0x245a2efc563012d 0xbb444d45eb8ad6 0x211a176c6930b6a) (w 0xc2604b85570612 0xc7c11c8d010c3d 0xc242f281f505e2 0xc2604b85570dae)) (q (w 0xe322f6ccab012d 0x2a2420f80bd0b8e 0xfa40a284510fd6 0x25c48187c706ee) (w 0x25c2b583fd000a 0x2cf456f84ff1982 0xec42934145812e 0x132456145c7876a))))) (q (q (q (q (w 0xc240a28b0e8bef 0x39cc5834145812e 0x2c2404b855704b2 0xc260a28097108e) (w 0xbe427f83771339 0x31c2309c8791202 0xb3c3f884c907ba 0x39cc13b80b70582)) (q (w 0x298c2278259131a 0x22c04b85570a1a 0xddc1c384508d67 0x221443784ff1982) (w 0x228c0c086b310f6 0x196c18485b50c26 0x177c0a28005012e 0x6d442f43098bfa))) (q (q (w 0x155c184885110d6 0xc262ef8145012e 0x155c2b581d5122d 0xc242f68145012e) (w 0x75631e8dfc828b 0x5160a282a70115 0x24046748d3b0069 0x217c26482591136)) (q (w 0x55c2b1803f0fca 0xa9c04b8145108e 0xd604b808b115e 0x1b5c65f87570411) (w 0x9647398921160e 0x25c2ab865b162a 0xb9a104c53302ae 0x16d445181810d66)))) (q (q (q (w 0x22c32d8209037e 0x2af20dfc0970aae 0x376424382dd05e2 0x94c11b83811612) (w 0x132406c814700ee 0x6fc3fe87d70f6e 0x25c04584f7089e 0x5140ac815702a2)) (q (w 0x1f8a01ac0350a66 0xa9c01a41bf8ad2 0x15ac3f540358116 0x209473a87c68413) (w 0x15ac09342378ad6 0x1bbc35d82c101fa 0x3641ee82370bd6 0x143453182090992))) (q (q (w 0x13dc33c865b167a 0x5640ab81510aae 0x25c01a81451956 0x240201ac44f0116) (w 0xa8c04540978ac6 0x148c41f4035806a 0xd441f408b806a 0x3854272884e81fb)) (q (w 0x3f404588491082 0x37423888b0828b 0xb7626b8d92846f 0xb9e5bd85c109c2) (w 0xb9c184cc17109d 0x22c07e81451092 0x4dc282408b9086 0x22946b48e5d0c7e)))))) (q (q (q (q (q (w 0x196c34986d90fe6 0x18ac0f341378976 0x41e083829c828b 0x352a173ce1510fd) (w 0xd46e7837785f2 0xe1e59b8ac88703 0x24ea1eec2a710b5 0x22822efc0350702)) (q (w 0x177c6e7803506ee 0x1ad435d45df806a 0x17b6349865b0d6e 0x90c301c60308a5) (w 0x17b42798bdc8c27 0xf7401a8811006e 0x22c28489fb0b9a 0x17b601a898111b2))) (q (q (w 0x173c31ec2f90d95 0x23842f688e70d67 0x17b601a808b0bbe 0x22c2f680351b9d) (w 0x107c574838c8bdb 0xa341798ac9079e 0x54425587e08d6b 0xc6c18f82c1059e)) (q (w 0x27ec56d86130d6a 0x174c2e888dd026a 0xeac01b850911c2 0x177c01a88d904b2) (w 0x1ad61468ac08ba3 0x1bbc34985d107b9 0x373c33c80350bbe 0x22c01a89810bda)))) (q (q (q (w 0x1bfc0db8be68ba3 0x177e1798d390e86 0xc6a2f6c6b515b5 0x1fc44fd82cf0c26) (w 0xb042554613922e 0x3644d3824b0c8a 0x2cbc6a58613025a 0x5940e4803f0bda)) (q (w 0x376a309c52308e2 0x4dc30985ed1a96 0x1744238808b0a46 0x23bc35988f48bdb) (w 0x11c42f68523026e 0x148c2e845ed8ba2 0x11c409b8dd88c27 0x184c2f685d10116))) (q (q (w 0xf9415182e6826f 0x22c2f68613026e 0x4dc2918a1a826f 0x13cc63741378ba2) (w 0x35b2173c8a111ce 0x17f440d84bb195a 0xb9e45082e707cb 0xd6c1fa834706f5)) (q (w 0x36ec307815300d2 0x9040fd87070eba 0x177c37b86f30dfe 0x76c49882770172) (w 0x237409a850f059e 0x17460e4825905ee 0x9dc2f6c02f08f1 0x1f02309c2591262))))) (q (q (q (q (w 0x2b9c56183e719f2 0x31c42cc85c30c1e 0x132430982c10626 0xfc2e887e11b66) (w 0x373c01a80371022 0x3312189c693006a 0x2b0c03b822f07a6 0x17042e180890fb6)) (q (w 0x31c40428a790286 0xb3c3f08db30992 0x67c6d080e70582 0xdc59781c9070e) (w 0x2374287825913ca 0xc4c6e780351022 0x4d447088e70d26 0x22c09b803505ce))) (q (q (w 0x135c6d58c00810b 0x2dc117c47109c2 0x196c4bf82c11262 0x105c48f43138976) (w 0xb3c49880b718ee 0x32ba1c3c4710fe2 0xf5c31b87a300de 0xc4c238838701b2)) (q (w 0xe7c54843138976 0x33406d801f1b56 0x11c411784e109ae 0x3764117cb7b0b82) (w 0x21404581370626 0x22c01a82e71956 0xe040454085826e 0x1b941f242e7810a)))) (q (q (q (w 0xa8c60b887e8627 0xb9c189808506ee 0x2b92042c08b026e 0x1cdc12087450b4a) (w 0x150402681a719e2 0x30fc1ad83d1153e 0x69e17d82f50b9e 0xd4045808507b9)) (q (w 0xbe4689812685cf 0x263c2c681a6824f 0x49c0768d130b9e 0x21409a822f1bb6) (w 0x4dc17383130ac6 0x138405940858116 0x3b612d81d68167 0x9041668d1d15c9))) (q (q (w 0x236c2728900824f 0x236a09bc085006a 0x69e04280350a46 0xbe4166804d08b1) (w 0x75e1ff89f917be 0x22c0eb82a310f1 0x23ec09b88f7112e 0x217a09bc085034e)) (q (w 0x2140458137054e 0x152c53b854c810b 0x1d0c0db8afc8117 0xa4209bc2f305ee) (w 0x4dc4f2831b1cd2 0x223c299893b11c2 0x9641d5808511ba 0x69e01a88d910b6))))))) (q (q (q (q (q (q (w 0xeac0ed81370635 0x2bf209bc2cf04b2 0xbcc37f874301d6 0x9641d5831d1b76) (w 0x2794707829083af 0x4dc11e81d7062e 0x21429981a712d2 0x239c46c88dd111e)) (q (w 0x24c405c81db04b2 0x373c01a885b059e 0x19a09bc03501fa 0x24c413b81871a76) (w 0x12ac12182c10642 0x39d445089690f82 0xfc12c8db319de 0x216c46c80fd1022))) (q (q (w 0x1f8406c88e70d26 0x19e0428035026e 0x373a09bc2af08ad 0x19e01a80fd00ce) (w 0x21403386c3040d 0xa9c07e4067806a 0xd446c856900ce 0x19e4272896a80cf)) (q (w 0x19c0d3c085006a 0x76e291806683af 0x76c11b86d9109d 0x214503806703ae) (w 0x75c25d8c51082e 0x19e40ed858500ce 0x19e0eb82a1106a 0x12aa083c1b9020d)))) (q (q (q (w 0xa9c0eb41b98c8a 0x1ac5e8406780ce 0x76e0548e6c83af 0x8de35f85250509) (w 0xabe2868a8f1bd9 0xb3c3f08db30bed 0x964157818104ee 0x20440338085006e)) (q (w 0x38ec6e781e9006a 0xd4408885b001e 0x19c286857314c6 0x3e07e82a7010a) (w 0x1fd41968d9905c1 0x109c1a68dab046e 0x18fc322864d0852 0x11c406e8c511802))) (q (q (w 0x19c25d850d0cb6 0xd600781a7010a 0xd415381a7001d 0x20fa01ac84b001f) (w 0x1c7424480378b7a 0x11cc54c863f0cf6 0x2122033c00f1096 0x1b8442180858612)) (q (w 0x3c033884b0daa 0x2f2c2798d9280cf 0x1b8423987730dc2 0x3f603385830b02) (w 0x3f44218377109d 0x19c2c182a5106a 0x91437e874a80cf 0x12ec64c8ac481fb))))) (q (q (q (q (w 0x1b8c42541a788e2 0x19c291800f034e 0x15d43338a9880cf 0x69e01a86e100ce) (w 0x8de23980d91159 0x2124157ce770fa5 0x20fc01a81a7046e 0xb9e511884e846f)) (q (w 0x19fc00a85f509e9 0x109c6df84ab13fa 0x36438e86450c92 0x113c3fa8a190fa6) (w 0x20fc23986d500ce 0xd601a8237034e 0x212c01a811100cd 0xbf43644035801e))) (q (q (w 0xb0c13b40678d1a 0x333439b81870e7e 0xa4407583ab0352 0x44612c89e5165e) (w 0x69e2b3833b1781 0xb1211bc4830999 0x1ab2162c90307f6 0x12144304381892e)) (q (w 0xf4e19d8b92870f 0x10ea1ebc5e715dd 0x166424243dd93b6 0x2a0c2498e6c87cb) (w 0xffe09a86f90eda 0x210413b850d1a6d 0x1a142428abb0b32 0x213c4248c931086)))) (q (q (q (w 0x213441f86dd0dce 0x215433f867d0556 0xaac41a8a8704b2 0xbc0044459854a) (w 0x14964b38be889eb 0x169619d855d16d5 0xc422dec2a31079 0x5fc32743118466)) (q (w 0x18414e45d182fa 0x215c01f88588bcf 0x17de007883a8beb 0x184e007803f0f3d) (w 0x20f231bc33b16d5 0x332231fc83b007e 0xfc626464f8cee 0x18c44a3467b9746))) (q (q (w 0x18ee31d8b268cfb 0x18ec33e87490d6d 0x1bee2ea86ca8cff 0x1bba385ce2f12d9) (w 0x1c7e35e86bf0d26 0x199c28685710a95 0x24240308c428e57 0x1ce625c844280c3)) (q (w 0x1a0c36447499b56 0x1d5e5758d408ea3 0x18823acc2ab0f2d 0xfc43846218dd6) (w 0x1e442d9475b90e6 0xfdc59245b3879e 0x1d762b8852c87ef 0x60431383e50a55)))))) (q (q (q (q (q (w 0xf96168827d04f2 0x1dce01f800f1169 0x17d642c800f0be9 0x2b623bdc6e71919) (w 0x1d623cac17f02f6 0x20a400e80170042 0xc1e2da83068f5b 0x7400b80210f2d)) (q (w 0x109432d85d08f8f 0xa8c31e87a88fc7 0x15342e688310f8e 0x20b430987a70ce6) (w 0x5fc00e8021002e 0x11ac4e247c782f6 0xf9c40887d10db2 0x33ec12c8c6702a2))) (q (q (w 0x8e4400831f0c1a 0x1dc3d481d3054e 0x1e9c0bd81790546 0x15ac60187b10c26) (w 0x1e5c00e80170042 0x201e00e8021002e 0x295412083370b65 0xfec67d860906f2)) (q (w 0x1ea440882f705e6 0x201c1788b8f09ba 0x20943f1856b1012 0x17343e385e50d26) (w 0x19cc2a8854d06a6 0x5f441686130f4e 0x5c40f817f02f6 0x1e8a3e3c021003a)))) (q (q (q (w 0x1ea417c880789e2 0x84407c2f1171e 0x19cc00e801702fa 0x25d4695481b82f6) (w 0x20762e685690ad6 0x1fd2414cdab06a1 0xdf411c886f97c6 0x5ec0bc83fb19f6)) (q (w 0x225426e8810912b 0x25d43d18921104a 0xd4c2e6881b103a 0x5ec33985510a9a) (w 0x8400e801702fe 0x1de240dc8190f8e 0x1de60bf817b003a 0x19d4418897d0f51))) (q (q (w 0x206c3bc881d8cda 0x7400b88190f8e 0x15cc3cb47798042 0x1f1e00e80170042) (w 0x8430989231059 0xa1240dc01d002e 0xb5c3fc89890cc6 0x5e40be82c105a2)) (q (w 0x7401080170f3e 0xe961d483a4912b 0x1e6441287ff1b0d 0x843fa85730aee) (w 0x200c2ab801d002e 0x181c1b947ff903e 0x15dc3cb43738b36 0x3e462048a18f4a))))) (q (q (q (q (w 0x5f401082f30f52 0x22960bd801d002e 0x1e8c33683db0aa9 0x7440c817f02f6) (w 0x165a1edc0170042 0xbc417c87a91a5e 0x5ec0be83db1036 0x7400b80211032)) (q (w 0x284440e855487b7 0x2034309882d07b6 0x5c40c817f02f6 0x129a1edc021003a) (w 0x1d443f144a7875a 0x5c3cf8923105a 0x5c403801d0042 0x5f4407801d0042))) (q (q (w 0x7400b802102f6 0xde41fd88a08b2f 0x843e387990676 0x1f8e2ab801d002e) (w 0xd4c3f184df1021 0x1fe415387968fc7 0x1e543f18596901f 0x1de41ed88190ce6)) (q (w 0xbe45c787a887b7 0x15cc40a459785e2 0x1e5630487f50b36 0x165a3f1c2a30f2d) (w 0x7400b817d0042 0x173441886cb02f6 0xf6c3bc88190a86 0x155c3ca459789e2)))) (q (q (q (w 0x1c1434387fe8f2b 0x1e642cd8abb0c16 0x1e541fa83eb0f8e 0x5c01085e5104a) (w 0xfd62e68557003a 0xbc417c894d0f51 0x22541fa883112ea 0x20343098343105a)) (q (w 0xf6c2e685430b2e 0x5ec0be87790aae 0x206400e80170042 0x111424486ae82fb) (w 0x5fc0bc8d4c87b7 0x176c2ec8ba687eb 0xfd43cc89fb0b52 0x1aac69083ad0b32))) (q (q (w 0x207c40186851396 0xd0c3cf889506b6 0x74309882d0ac6 0xdf22a1c0170042) (w 0x8e430d83e710de 0xc020bdc17b02f2 0x229439f87550d6a 0x16a43d2817b0636)) (q (w 0xd6c40f85990b36 0x150c3d18343112a 0x27ec56d821d0b9a 0x74309882d0ac6) (w 0x1aaa0bdc0170042 0xd6c0bd83018a8e 0x20b42b18343112a 0x5c010801d0c26)))))))) (q (q (q (q (q (q (w 0x263c171853e82f7 0x1a1c1d28be90bfa 0x1abc1bc85c90c46 0x166419a83490d56) (w 0x205432f83f50a5a 0x5e40f1854302f6 0xd6c40f880302fe 0x158c1a188950f3e)) (q (w 0x8400e8613105a 0xd6c180417b802e 0x8400e8613105a 0x15ec3cb41e3802e) (w 0x14ea171c5ff0f4a 0xb8c1ad856312ce 0x1664297833506f2 0x5e440a865f03c6))) (q (q (w 0x1e7c44a835b02fe 0x184c41685630686 0x843d6817d02f6 0x9fa0bfc01d002e) (w 0x78e29986850d0e 0x34842d48ba704fd 0x200c29281e30d56 0x22541ad8533103e)) (q (w 0x8742848bd70686 0x20b42b189fb15b6 0x5c010801d0c26 0x1bfc382874683c7) (w 0x27bc05c8519030a 0xa641bc802d08f2 0x1242c182a71002 0x15fc2fe81e306fa)))) (q (q (q (w 0x5ec29986790a1e 0xd0c44a881f06b6 0x27ec56d821d1006 0x20b40be856302fe) (w 0x7400b80210c26 0x108437b42e38f5a 0x296466d873708aa 0xa9c400829905c6)) (q (w 0xdf41bc802d0092 0x15fc10e85fd03c6 0x14244fd8adb0b06 0x22540bd817f0a1e) (w 0x20b41ad85630686 0x8440f88030c26 0x14cc33c801d002e 0x30520bdc7ad02fa))) (q (q (w 0x119c21286770202 0xcd428c83da82ff 0x441b1876883c7 0x2e0c23d80ab0ede) (w 0x46284881f1006 0x266c171cbe917c1 0x445a786ad0d0e 0x2dc0f1818716d6)) (q (w 0x2f5c4f78931030a 0x119c40f8803112a 0x9642ad8be50a12 0x1e9c3cf817f0f52) (w 0x8400e80170a66 0xa6c05b8bac8023 0x44416807b0cb6 0x5fc2878467084a))))) (q (q (q (q (w 0x8400b87a70f3e 0x460be801d0a66 0x1e8c341866f0ba1 0x111c24489cb0d5a) (w 0x109444a8931016e 0x8400b879f08ce 0x55c6414301803a 0x13c4408883106c7)) (q (w 0xa6c16780b718ee 0xc04416807b004a 0x119c212817f0f52 0x7401080170f3e) (w 0x14cc00888150cbe 0x843d3879f02fa 0x84407801d002e 0x203a008c01d002e))) (q (q (w 0x5fe010801d002e 0xa6e27384ed073d 0xc0634986d70f71 0x7400b80210fc5) (w 0x1afc2e0869087b7 0x7b21fac4cb12a6 0x115612c80bb0182 0xbe419389c106c9)) (q (w 0x200c4da86d71062 0x1acc40343658742 0x1f441e78365104a 0xb3c16182cd105a) (w 0x207c49882c105a2 0x1ea412c856317ca 0xd96010801d002e 0x1bfc0d289f9100d)))) (q (q (q (w 0x7400b80211b46 0xa4a23cc81f1006 0x1be40c581a50a16 0x207c40187430e62) (w 0x5c27887a68a17 0x115228cc01d0042 0xbcc29fc9e5034a 0x27bc40181f30a16)) (q (w 0xd9405d80c108f2 0x1e9c0be825917ca 0x5fc1ed87a90022 0x7400b87ad02f6) (w 0x14643d1450b8042 0x30423c850b13fe 0x9645f283650176 0x5fc1ed87a90022))) (q (q (w 0x1eb40be817b0f4e 0xd9600e80170042 0x1e8a23cc74f0489 0x5c01082f90536) (w 0x14fc498429b803a 0xd9414d80111006 0x1e9c0bf83db0f52 0x843d6817d02f6)) (q (w 0xe7a285c01d002e 0x146626d839f89d2 0x26a29fc41d1879 0xd941cf409b8176) (w 0x5c010817b0f4e 0x2d8c71a439f803a 0x69461e84550006 0x1cc46d1870113ca)))))) (q (q (q (w 0xf3c40188130e86 0x2f941cf83c5103e 0x20440be87a904b2 0xb0c16683db0a32) (w 0x1e9c1b2817f0a16 0x843d6817b0022 0xd9414d801d002e 0x5ec3d383db0f52)) (q (w 0x4600e80170042 0x5e05d841d0875 0x111200ec2db0049 0x10dc3574021897a) (w 0x20046d1831a82f7 0x2d044d0876b0482 0x175c3418489092a 0x1bec36586c909f6))) (q (w 0xfec49187a11382 0x11b43d186ef0f3e 0x1e1c23084f108ce 0x3414198832f0646) (w 0x441ce8391072e 0x17d8bfa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,1040433780048076967),(6,222108194734179),(7,139102516093015),(8,163),(10,9187550532977523703905),(11,50583239565331),(12,119860593524869),(14,47153494017794987226800181),(15,119860593524871),(16,8302007727799953236116),(17,119860593524883),(18,702641815212294172),(26,1139536064345866327),(27,123156577878108),(28,98967322140813),(31,16979255381),(42,76472970819351584565772492),(44,6494006103054195196039),(45,117661570228367),(46,9076770979996205637767),(48,1148550411634647175),(51,8523309111),(60,468429892288667684),(61,139102651064477),(66,1144046258022572119),(69,74357719601440902302318798),(75,1144040757646008425),(77,14647097636781151133702),(89,1148549861475975280),(97,1918587496001439842308),(99,9445872513900143747292),(101,118209647952019),(105,959366236432547868),(114,8523276310),(118,3689646084756466712582),(121,100616589467780),(126,33853833920188962826453008),(129,117110270566547),(131,9076838520244908998791),(135,14905541230839514742828),(136,2150187988283678258524364139307054),(140,279808000370424893023302664236),(143,77380587521266241387331744),(147,38387859393793700307288109),(153,51131451678741),(154,67),(155,34156065568768296159985668),(160,990895282651824268),(162,468430990323638319),(163,76472675419212386325897270),(183,9335137996365679403184),(184,218259904036963),(185,224307217989731),(186,138554573168781),(187,544758907139085345617897300116),(189,4612172453921019101205),(190,40878304662499053831781245024239231038),(193,609136323133350497794323972231),(196,1315079681447600132),(197,1315106069726666756),(198,1842020080041517060),(205,810742502202318980),(206,1026919682631049348),(211,563012082607071317),(212,1324114368627269638),(213,1139543211977121952),(218,1044962115666501687),(219,14647106643980540108804),(220,5132043909859360581162755589120148),(221,609136625549358428175966994566),(222,1035923583082487942),(223,1026906485068472348),(226,1315079681447600149),(228,468430991934283783),(234,9445881522747726225598),(235,792721505079361671),(236,2292174755704676234238832385720349),(237,3099179117818564100100),(238,1121517267924459668),(239,38085074311363111413989420),(241,534854477731978009061391564837),(243,468430992672546863),(245,3837377684775725842509),(246,212945636320753039272520499204),(247,102266259734690),(250,1148557009375518910),(257,9445818464106941382829),(259,9372085527155850346583),(260,1080949680596918300),(269,30239925592079),(271,12819243040),(275,860289795288826018),(278,468430989786751023),(279,1148557008570163413),(280,7047444454062500708488),(283,9298167940976408625307),(293,25389656068923176257732614),(298,851277648030400656),(303,563003834994483255),(306,9408654724793481052317),(307,9003002018649833898131),(308,76472528043445121845854343),(309,3837377684776531107872),(311,837769598330101906),(319,38217860739756093822885803305158148162),(321,8892168410377017901201),(325,4686035995259021467703),(331,6641377364520427208759),(332,262473816140686350512724017158),(335,262474117966281357701614321670),(343,92369446641761),(345,33539064520742),(346,1026943868463816800),(348,1135011022027194523),(350,118211795779765),(351,9003002017000365523125),(354,131948576833633),(357,68725651234845),(361,5132068673496107380244853863981089),(366,1148541613863698600),(367,851279847053607069),(368,1139514621721690274),(369,468430992672677956),(370,68725651431484),(371,139650191917119),(374,633902378470253129724186075168),(384,1148557009375502524),(385,7674566190327542120583),(386,1148522920622260386),(387,1139543212379906212),(388,1144006671912984663),(389,1139532216055480488),(392,1144045709810942134),(393,9335137994716412027049),(401,80273342496835),(403,1837538472056381502),(404,32039670540121858879045636),(405,120960709206197),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,8523726907),(414,837766848812695697),(417,66527433515093),(419,11953940565911115702276),(423,116561924366468),(424,125358017388676),(433,572010483016982557),(435,12027736550504854511622),(439,616568497283720817802066059390),(440,126457663250566),(441,6571810230749138825169522901172273),(443,69825901289527),(448,563017030140862524),(449,81917307691037),(451,810716660591591531),(452,12839492374438441771036),(453,1067415241073754160),(454,15053020595190753755202),(456,923326993851793540),(458,53332018634781),(459,932334193106534532),(461,441403896880578610),(462,986377388634980484),(466,57180846399558),(469,55528894382125),(471,69827377619015),(475,594278926303732231058777817224),(486,4685968438515362029638),(487,1842030525603495980),(488,69826572378191),(489,58830852235349),(491,74357830281905344760897734),(494,414377898989232148),(498,8560320682276428357652),(506,5172640922157921020889230157783188),(507,4169459613798752854093),(508,563003284902903825),(511,2535563671855190644012429787316228),(512,2515281262251981731506388558430236),(514,9150598490336890331256),(529,1751951388109856789),(534,32988570296337),(536,981902380739747986),(546,990910679573102740),(550,77380587570808037050065044),(553,3837386685927330865168),(554,212951378866001689299296362502),(556,1157563659410702432),(557,31435797966661147397955637),(558,563017031214342189),(559,936835043887792261),(572,14610325736477352624144),(575,572007736318550042),(578,68727664902197),(579,42207532655818064223487422742362464392),(583,9371603594714238976126),(590,53331481591837),(595,2211045119104011747347490360803356),(597,5132068672287477158941551637012628),(615,1135030266232471708),(617,21103644621068987272914609235778748422),(634,32040223829836485148057621),(641,20605184107795874617124120365495451668),(657,139104395993301),(658,3837386685927398170694),(661,1062977070777794724),(664,247607957346947703477347958790),(671,84023517686049007905202226),(674,73753035317191154129739940),(676,116561924366501),(679,1071984270166769830),(681,563007134804648013),(684,572019281996062790),(707,91813382119477),(712,572025877991931983),(713,20605326109423714648438051064443846684),(714,17614096554156082120646062487361650708),(722,59380540940373),(725,13429788193594314358860),(726,13429788193594314358828),(727,13429734148748914294828),(728,13429788193594314162220),(729,307042076882518952194490089516),(732,1085493417432424617),(733,125355600846953),(734,14362796118),(739,9003056068993060839629),(740,1135039063399170220),(741,1135037413527748780),(745,4169432591651031146543),(751,144296839149656701945826493130459018575876),(752,2555860942180513008015369606545454),(753,1324114371378864147),(755,74356280566225577106915463),(757,1144046255204147305),(758,257522661221325975313480646677),(762,1139528365549494324),(763,1139503072822354004),(764,1144046262788145326),(765,1144045712428351662),(769,279808000407376934012453265424),(777,9334710100518767632471),(784,5152356036069617329068758263267504),(793,563017031214735413),(795,486445941273698389),(797,1130522268155822230),(798,8523726903),(799,139102583947432),(805,8560329682331609587799),(807,972895731106496695),(829,9335034403677772824780),(830,1153060609405583580),(831,633901773380059439514267467926),(839,76473561164703736517353582),(840,594282856124500891624589729940),(845,77078097897519442973646995),(846,74357940935341590908985522),(847,1144052860663316666),(856,70126147164368727669645445),(857,69826572509239),(858,463918594603278375),(862,1153060608667254972),(864,42540427871885943911077496508270485557),(870,4685968447862754295870),(871,16711598134),(889,1751936540138848260),(890,6510256157),(891,1769950938648330244),(892,1787965337157812228),(893,69826572312638),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,68726724984891),(900,3318025),(901,70126220681077911466991698),(902,92368641335345),(904,6107619350),(905,9445872495206566863053),(906,3318037),(907,3350805),(908,3186967),(910,1139529467276443805),(911,626472622282310627746025013436),(912,139104663568468),(913,3350807),(914,3318043),(915,1067410293070004260),(917,1121527164602982598),(919,3219749),(920,3252517),(922,3350821),(924,73752777004220180550230212),(926,3350823),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,4949474987839121394242693149343949),(934,29139474292756),(936,16845365310),(937,53332421115933),(939,3210111786588733227012),(940,136898996650116),(941,1139528367697477686),(942,75264635322576059558822052),(945,2150187984959095415146879673450502),(946,3318087),(949,14942340130748496445506),(950,14610298737421724516418),(952,9224493560170953719986),(953,1139533859148005463),(954,32989308690452),(955,15053110685878018850874),(957,9187577559523090243800),(958,8560329690577946796094),(959,3318109),(960,68727060865041),(961,1035926878462746676),(962,9003051565391419875492),(963,80273342496875),(971,92368775725188),(972,1026900988382969956),(975,954843394345042004),(976,1134987379439861884),(977,1143994578694602878),(978,1080944183911415920),(979,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(983,9445746396616225054880),(984,657604719426961424),(988,9445872513900143747260),(989,68726255427661),(994,8389492795),(999,77078319244940828349309135),(1004,9335137996365948010692),(1005,1008886589873487968),(1012,53330340872209),(1017,631425893449098665299034153170),(1019,20605326119329653072614739004164243522),(1021,633901773859782885566607753384),(1024,810728206269186100),(1026,567041827846159126976353247292),(1027,968354193227153534),(1029,468429892288651341),(1033,123314344747336099095494722),(1035,609136323133400058282623959175),(1040,9408884439714383839398),(1041,628947897750361596845895303334),(1043,454892702778163205),(1044,8043739796121383903364),(1045,1153060608667254963),(1047,121510263562405),(1052,3837377668281373466660),(1059,126459139006569),(1066,138548934582325),(1073,7181320242),(1078,9335137994716412084412),(1086,508966138500735047),(1092,1117012568181407864),(1093,7932955736241568268438),(1094,8560329705973257527462),(1096,2576113633968781359813118101200914),(1100,77380144857964065217847501),(1101,1148557009375502556),(1102,123315119627687931564097602),(1103,140202833707143),(1105,9003096605238333579428),(1108,1116972980930379896),(1111,1035927977974374454),(1112,633901773527669425848832401556),(1135,572019282063188006),(1142,69826572173359),(1148,7305658333200229924999),(1154,8523325499),(1156,1148550411634647238),(1158,125359426093156),(1160,262474119626695511910847709250),(1167,6912925778),(1169,8523849790),(1170,5839167510),(1171,6383316631413488566420),(1172,71635791567149200395419796),(1173,8523505726),(1174,108313439240333),(1175,140201424240694),(1176,32989040254996),(1177,572025879736934462),(1178,72845455396146612939227281),(1179,34088551882774),(1180,1148557009912430812),(1183,6936791011218812985484),(1184,10134519894),(1185,8744567407048492089396),(1186,8744711522236567945300),(1188,2080875),(1189,990910679573217461),(1191,4990064567963310287404147288637574),(1192,119308286689364),(1193,9408979022454189686972),(1194,5839167558),(1195,9335174030110970544343),(1196,9445854497302006997205),(1197,553977392339886100),(1198,1013428673481703560),(1199,1148557009912398040),(1200,118209580613684),(1201,98964502921268),(1202,4464621033075656753200),(1206,8523849838),(1208,69826370822199),(1209,47834460618772),(1210,69827377872958),(1211,983092),(1212,124809201172684),(1213,8523825207),(1214,8523849783),(1218,855770251199168654),(1219,10469965852),(1220,81919253839900),(1221,3173137230899041058820),(1222,30240126828564),(1223,495453140528414807),(1225,92368976642100),(1226,9445872508951536042172),(1227,139104663273524),(1228,1143996227424780340),(1229,262470492037476332793191841836),(1230,69824827408446),(1233,972863841242349704),(1234,69826572509246),(1235,9335025395928627650708),(1236,442420),(1239,10469425180),(1240,876598),(1241,11342381110),(1243,7748434238013413949587),(1245,9076770979995400429718),(1246,8302007697010540576904),(1247,17047691390),(1248,8523571262),(1249,46733808001044),(1251,1148557008301629628),(1252,16711942240),(1253,69827377725500),(1254,8744747577974843482260),(1255,16040058942),(1257,563017030140600349),(1258,69822679760934),(1259,9002984003701568995476),(1260,628941247698974383220416757902),(1262,7584096288),(1263,68727664771125),(1264,2271904730338006202848682145497134),(1266,34088551882790),(1268,17614360195764021198591594200123359236),(1269,623995533130310267332200071364),(1270,623994323909329235074650570885),(1271,32989040255012),(1272,37783101313563761207377956),(1273,55531511914578),(1274,108308070047826),(1275,9335097462319832735908),(1276,69822679785510),(1277,60480052568151),(1278,1139514621251829917),(1279,69823015346224),(1280,3984965149814021595204),(1281,604181237950323944080945053766),(1282,9003074085041039228997),(1284,69827377856604),(1285,7584096348),(1286,76473634987712128990462130),(1287,75566940623001157109457074),(1288,117661570228358),(1289,567041827846159105529970335794),(1290,8855464076159572877366),(1291,68723168157716),(1294,68723637919776),(1295,633901471333153050184327495884),(1296,572025877857533981),(1298,1148555905367113890),(1299,68723033899040),(1300,68727664943149),(1302,30240126844950),(1303,7584096273),(1304,55531511914516),(1305,1153060608063275196),(1306,572025878663045173),(1307,563017031214735452),(1309,1026919676791791668),(1310,4686022495456262209580),(1311,1026920776303419446),(1312,563017029469773901),(1313,81919790981188),(1315,6510313489),(1317,67623992074260),(1318,75566940623001156505264275),(1319,508963939007643716),(1321,563000536661000252),(1322,508962288934977606),(1323,1026940575633997924),(1325,436895897662758932),(1326,62128917225501),(1327,6493974575108024533128),(1328,8117414157133615865989),(1329,9335097462319832473769),(1330,8560329651539981877303),(1331,110621398517234025747824703),(1332,436895898602676292),(1333,77380587606840682627981486),(1334,1148557008033194152),(1335,6715317457704702353462),(1336,9002984002601855197205),(1337,8560320698775009263749),(1338,47833453846550),(1340,8117526762517664342163),(1341,6715263423303052083232),(1342,62870636653085369849487502),(1343,563000534983155732),(1344,9408695262138332397718),(1345,119688268305299409180672066),(1347,2039860),(1349,8117553784115428565140),(1350,16913473660),(1353,2039862),(1354,139648782286864),(1356,1153058410315186389),(1357,562997787881807901),(1358,9445818464106941358256),(1360,8892267488468502978696),(1361,69827176570983),(1362,562996688168853533),(1363,53332488478781),(1364,66497856833787026402869393),(1366,73752924596188818204934349),(1367,136349576364152),(1368,314470321470415540720478142508),(1369,57181517570086),(1370,1144032512986611838),(1371,4686026999605779816518),(1373,563017031214735420),(1375,68723436593188),(1376,6912925718),(1377,626464157218722869561577939092),(1379,8855473099851636269140),(1380,56630687973398),(1381,4612194982366663966773),(1382,972894631594852533),(1383,9445881518900173889726),(1384,77380661366797577248817318),(1385,633901773564567401644704571412),(1387,508963937061052424),(1389,56631627538470),(1390,42540427933790804778689814218214670496),(1391,1080963974248079414),(1392,8892371100950437871782),(1393,7674638256168252801159),(1394,4686017992406793510960),(1395,544997684566949905),(1400,73752444949314401467441285),(1401,29140279623709),(1402,117109263868038),(1403,47832447107091),(1405,508963937866588197),(1406,1787976885251260420),(1407,8855473082259450224692),(1408,74357830281905344559308966),(1409,277332120402588641210264829996),(1410,8855464076159304409142),(1411,1144039658134380649),(1412,1026920778719633462),(1413,1026937271394050132),(1414,9298240002412830990441),(1415,1080962874736451636),(1416,98966516506685),(1417,4169432579003291901989),(1418,1026919679208005684),(1419,1135032458745421929),(1420,69823149563942),(1421,68725986533393),(1422,508963939007627272),(1423,382843355748802580),(1424,76473450434695300312703060),(1425,468418346409451527),(1428,968371786755506323),(1429,118209647976595),(1430,572025878662840349),(1431,47832917008403),(1432,53332421550148),(1433,53332421550112),(1434,9408956488510785290360),(1436,70126220951341721758015622),(1438,131956697145449),(1439,69822679752751),(1441,1144034165945630846),(1442,779215654804922503),(1443,572025879736918076),(1445,9408884439712303276198),(1446,8389484636),(1447,8389361723),(1448,69827176046639),(1449,6912925747),(1450,8523227183),(1451,307042983687519092713074475052),(1452,633901773933556344464017268898),(1453,1918587497101152796676),(1454,68725651120160),(1455,131951059804241),(1456,468430992672219143),(1459,138552894537852),(1460,77380661380308928101482672),(1461,486445941273698372),(1463,468429892825489444),(1464,901257829432703996034072281156),(1465,1040491),(1466,1040443),(1468,468430992873545735),(1469,1148557009039925461),(1470,572010484292018208),(1471,981897982155816976),(1472,69827377455136),(1473,37782953708079925550268453),(1474,4612172464368527114300),(1475,468427692124020744),(1476,626471413061253009003425054877),(1477,68725986992208),(1479,9076766462650871070886),(1480,76473782561670216627486877),(1481,58830852235332),(1482,68725181423645),(1483,8892262985418631422092),(1485,631425893006340754539971584148),(1486,2271899778577775274351287710793772),(1487,819740898182479925),(1488,69822209974304),(1489,981902380337037398),(1491,314468809833471633322032873516),(1492,626471413061253001856599474333),(1493,8560329707623531487365),(1494,73752887684684622807072900),(1495,508963937866604583),(1496,604180029024783576819063898120),(1497,1026940575633998021),(1498,118211728097364),(1499,69826572345423),(1500,69822679760918),(1501,68725986557981),(1502,794641),(1503,9297978721614351212598),(1506,5192928282312693481398185753854097),(1507,68727664771117),(1508,66498484090639526938181777),(1509,9445881522748665798861),(1510,8892267488468502978700),(1513,1842000837849948164),(1514,6510207008),(1515,563007134804754509),(1517,8255234135),(1519,69822679785494),(1522,56628540227631),(1523,463901001544548359),(1525,109414628261968),(1527,130300517253180),(1528,88255422209552704338296836),(1529,9408961004756541432034),(1530,14315051718961883398148),(1531,9187451443338951557268),(1532,123708884222120),(1533,11275526276),(1534,76473782561672966145056988),(1535,19949194683203772953444356),(1536,9335065929974743072916),(1538,756691059463995524),(1539,4612194982366663966780),(1540,468429892288561160),(1541,4990042280206309504228330138943636),(1542,1067410293070250052),(1543,1324115471964495926),(1545,508966138500882449),(1548,126455112474729),(1549,62870636653085369849487496),(1550,131952670613609),(1551,92369514045574),(1552,1000287592003346619396503273478),(1553,6912925781),(1554,1121526065091354820),(1555,69827377668125),(1556,9076770979996407218326),(1557,508963939007438885),(1558,1121527164602982497),(1559,69827176570959),(1560,307042983687519092713074475045),(1561,468429893161099300),(1563,55531042127892),(1564,508966138433806372),(1565,68725987041312),(1566,10256777048639016419346),(1567,8523726939),(1569,1148550411634647206),(1570,9003002018649834406021),(1571,9187469459386929922181),(1572,62871706577752443885592712),(1573,549493036112338997),(1574,981901280825409620),(1575,77077913146324988097437841),(1576,1013430876733325493),(1577,86321663098964),(1578,72845344589573134576918664),(1579,66498483964537087903039633),(1580,544991085618315332),(1581,712771),(1582,47834460635158),(1585,9482765963555997745204),(1586,29140413816852),(1587,46732801359901),(1588,46732935602205),(1589,75323526398020),(1590,8523368657784919343254),(1592,9335178530960543547549),(1593,9408924972660920205478),(1594,119311306784854),(1595,9335065929974743187604),(1596,53330475188253),(1597,2576128490155799620174094440783916),(1598,9076770979996205965462),(1599,9335174015816044224660),(1600,77380587539282836839481501),(1601,69823015346208),(1602,9002984002601856114836),(1604,68723033915428),(1605,69827377897575),(1606,9445854496203099398360),(1607,1153058409308528856),(1608,8302007727800557535380),(1609,572025879736934455),(1610,9187577559523157352663),(1611,9335137996365948010660),(1612,633901773527669425848832401617),(1613,81917643235378),(1614,563003285440184388),(1618,29140078297108),(1619,15089819494550180372486),(1620,563003285440069692),(1621,131956831363177),(1623,972863841108033671),(1624,572025878662783005),(1625,563017029805056045),(1626,32039855016569794759639046),(1627,563000534513369133),(1628,138551150149807),(1629,391858251249369095),(1632,6510190624),(1633,7969714098256210960517),(1635,1121513419298078901),(1637,1116979029250982008),(1638,30830043577577798159613956),(1639,138549807513654),(1640,8892344050210917433480),(1644,17614360195764928077432756408097587204),(1646,1747451633954234372),(1647,9003096605238333579460),(1648,490949539357368390),(1649,14831853648),(1650,1134986279256858705),(1651,30240126902292),(1652,47832447205383),(1653,563003285574426644),(1654,136354543009912),(1656,32038674285319895036256262),(1658,1148554810352263394),(1659,604169449632427742867517317268),(1661,508967238012510256),(1662,67625804243023),(1665,136905774579814),(1666,1008926177124515936),(1667,262470492037476332790507159556),(1668,468427693399597124),(1669,8389402653),(1671,5839142991),(1672,17114431656),(1673,4685981958661636546622),(1674,8560329705974398263431),(1675,76471790025011701868167220),(1677,77380587633871627314897093),(1678,490925348289396781),(1679,626467786025566774630070681732),(1681,9076870068535266394151),(1682,109408386842632),(1683,17114431584),(1684,9076870068535266394247),(1686,140204377211000),(1687,10134519862),(1688,309519165997544756919495245870),(1690,981897982156111924),(1692,1819512527802261548),(1693,5838921747),(1694,1652879341253935148),(1697,68723637919792),(1698,454910295165779973),(1699,262474118187664802384907116550),(1700,1842030525804879918),(1703,309517049676330112222436499502),(1704,68726725238869),(1705,126457663250599),(1706,90713736257586),(1707,14610298722576773791788),(1708,1040432131183337622),(1709,9408924972660920434886),(1710,69827377856572),(1711,1148554809681158351),(1712,981897982156128310),(1713,60480119693399),(1714,1135026966690889852),(1715,279807395833728110513388732462),(1717,68725987041360),(1718,9335178533710396661980),(1719,69827176489039),(1720,1002768005627685544232784904196),(1721,6912958551),(1722,2150098843603384418180325745795078),(1723,1643872141999194156),(1724,68726724976693),(1725,391858251249393671),(1726,62126568210477),(1727,68727060545581),(1728,108307734503444),(1729,123615875171906914477318165),(1730,436895898468458528),(1732,73753367372096930460311721),(1733,32040297616812779986280454),(1734,9003096601389706879145),(1735,1819524075560099884),(1736,2535563671855448907461402672087084),(1737,119860593524904),(1738,140200551743650),(1739,574473396463276071850569334837),(1741,68726725247029),(1742,67623992074276),(1743,72846230123374959975014562),(1744,247607957420766206619247853574),(1745,1819512527668027438),(1746,92369446740029),(1747,563000534983155748),(1748,16912449590),(1749,1031444175731146949),(1750,47834259185671),(1751,468430992873914404),(1752,69827176136751),(1754,1499188),(1756,10804756496),(1757,14905478176593353826336),(1758,981897982155915292),(1759,11275608092),(1760,62126098341920),(1761,1040457421158785193),(1762,52896740328292604724740232),(1763,6494042131851214160008),(1764,16711483446),(1765,12282396724),(1766,65894242622850078675615876),(1768,783720904035377307),(1770,15033172022),(1771,572019282331631663),(1772,139649319157814),(1773,139649319157812),(1774,9445872513899338244253),(1775,544997684701659216),(1777,11274731572),(1778,37783101313563761207640132),(1780,6641535016898080571444),(1781,4686035998007800537143),(1784,604184865318429938479120285828),(1785,131956831748201),(1787,563003285440184340),(1788,4058752127208773836847),(1789,2292169807571370293487072987627524),(1791,9408961008055076266200),(1792,8449563661043385049253),(1793,4990069519723467428909853051265186),(1794,9335065932723052249140),(1796,4612194982366664106037),(1797,563009331076177940),(1798,68726724927508),(1800,572025879736918069),(1802,572019281996062807),(1803,9408915964910768808070),(1804,1130507972356915350),(1805,1117024664285020265),(1806,3136216737647807332357),(1807,139648111247486),(1808,563005485268770869),(1810,3837386691973973835783),(1811,277331515939669825596911108140),(1812,1148537765438586932),(1813,136354542370936),(1814,77380144799410672119685280),(1816,9335183032362221281449),(1817,62128917037073),(1818,10773348928149528936452),(1820,8855464099249048592480),(1821,631419546256495266526410383522),(1822,4462655056205441681642625868808276),(1823,66527366406229),(1824,66527232188501),(1825,9335151509363719110844),(1827,9335174031760842088664),(1828,810742502202318983),(1830,1107989974220161190),(1831,9335047913926496256052),(1833,4990064567963310287404147288637573),(1834,1842034377115516977),(1837,7674732831760427630725),(1839,9445854485756329459869),(1840,860291444757594268),(1841,17114136672),(1842,5132024103121443089840328007811204),(1846,3099179116718851145732),(1848,76472675441733133644497041),(1851,7584096285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc3d589a50f45 0x36f44a0817d0ce6 0xe7426f8d0502ae 0x113c0088391072e) (w 0x1ea417c87a282fb 0x27f20bfc6770cde 0x1eac41586bd1ab2 0x125c2e785990f42)) (q (w 0x13ec67d860f0912 0x22a437783fb0ad6 0x36f4233846d0f3e 0x118426f8d0502ae) (w 0x1e8c17c87a90216 0xe5c197839d0bfa 0xc5c00883310722 0x5f6278817d02fe))) (q (q (w 0x5f423589dd1a09 0x441ce83970722 0xcbc07d846082fb 0xa6e0be80110662) (w 0xa6c33989a50f55 0x118214dc4f10f46 0xa6c0bf894102fa 0x113c0088331065e)) (q (w 0x5fe2328bf682fb 0x110a14dc625186d 0x6146ce436588c6 0x112a1cfc45d05b2) (w 0x198c244849f01a6 0x152c0d7858481a7 0x314c22243db8aaa 0x124c6828dbd08e2)))) (q (q (q (w 0x2002285c489091a 0x110c56684bd003a 0x282c682451988e2 0x295c32f85190a87) (w 0x1a1c2858a370d5a 0xd0c3cf8331065a 0x2e8c30987a10ad6 0xe741c8839702fa)) (q (w 0x142e3ac88a90022 0x115c19f81b70f51 0x1eac1aa8d0907b6 0x85c08c87431336) (w 0x18243078d790b9a 0x18c432f87990b36 0x36f422e8c530896 0x126c069849f1002))) (q (q (w 0x17f41fd8a0b0912 0xcb419187870666 0xd0c3cf8331065e 0x2e8c30987a10ad6) (w 0xe741c8839702fa 0x142c3ac88a90022 0x9416d8aba8233 0x111432f80d90f32)) (q (w 0x200430987a10886 0x4646828471159a 0x15ac1a1879f0662 0x5f45d187591152) (w 0xcb41ce8391072e 0x7435643db8022 0x20041ed8489097a 0x4646828471159a))))) (q (q (q (q (w 0xd0c3cf8331065a 0x2e8c30987a10ad6 0xe741c8839702fa 0x763ac88a90022) (w 0x295c32f8d550a5d 0xccc35785990b36 0x15ac1a1879f065a 0x184c3d0801d0c4e)) (q (w 0x5f45d187591152 0x441ce8391072e 0x22a430987a105a2 0xe5c0be8ba30eb2) (w 0x466008839d0722 0x150a010c4710041 0x4644008acd08e2 0xd0c3cf8331065a))) (q (q (w 0x2e8c3ac88a90ad6 0xe741c8839702fa 0x198c15f41198022 0x85c687899a857f) (w 0x1474304860f030a 0x34143cc83fb0936 0x111422584710cbe 0x188c28583230f0e)) (q (w 0x7435186890c4a 0xafc40086130f42 0xd0c3cf81190912 0x2e8c3ac88a90ad6) (w 0xe741c8839702fa 0x326c008832d0662 0x122435282bf1002 0x1e7c00e86270232)))) (q (q (q (w 0x184c2b587a10686 0x5f45d187591152 0xcb41cb83910662 0x283a00ec011073a) (w 0x3040c541198d32 0xb0c12d827704f2 0x11c419d88b282fb 0x1bc03a87a687b7)) (q (w 0x142e24b891c88bb 0x140203cc0790871 0xf5a28cc3f30936 0xf6404e43d786d2) (w 0x16dc29343d9814a 0x334247452f8af2 0x123e0b1811d013a 0x150e42782ab1235))) (q (q (w 0x5fa2a3c2d113dd 0x1ce45a1417f884a 0x109426d84d51b56 0x1d343f845838cbe) (w 0x165e05b899901b2 0x160a2e8c181118a 0x2a522c1c8c508ce 0x4740a8850107fa)) (q (w 0x10455a84470912 0x197c21284670892 0x160c47388c50ba2 0x160c0e6884e8b07) (w 0x131c25a8018839b 0x1f3403b848e8b07 0x8140a087f11636 0xef40ce891d03fe)))))) (q (q (q (q (q (w 0xd44331865b0882 0x109426f88e7175a 0x119c0208ab50082 0x5040c085968283) (w 0x50642788c5039a 0x73605b82d104f9 0x6040e6828110d5 0x12d42778b42839b)) (q (w 0x369c16d87f1098e 0x1124244866310d6 0x10940c081cd088a 0x38b20e6c8c50282) (w 0x1d344cc41ff8972 0x110c05b84c90fe2 0x73448e865b0892 0x23140a084250302))) (q (q (w 0xc820a0c8c508ce 0x22320e6c1fd03ee 0x151c6ed42818a1a 0x24740c082a3110a) (w 0x23140a088d7001e 0x50a0a0c84f0a86 0xd1a15cc13b0572 0xb5c21643478746)) (q (w 0xc1c7008cde8747 0xfac2c9442d8cb2 0x10ec19a8ad28883 0x14343ae4449887a) (w 0x12d4223448f8ca6 0x1fc438e891c8a87 0x822c9c2d1059e 0xdbc395402181b2)))) (q (q (q (w 0xcba1b7c50d1a06 0x320a058c03d0162 0x1b7c5b4459785ae 0x127c4c484468ba3) (w 0x32422ffc4330912 0x3d4400460b8692 0x11b434040f581fe 0xd4c4dd829c8c27)) (q (w 0x1a6629e853b033e 0x1a8e041840d1799 0x34d2352cb71186d 0x135426d8e051c5a) (w 0x323431a8cf48e57 0x2b940f98c388e73 0x2b3c00a473f8b3e 0x103469a40158cca))) (q (q (w 0x1d3651b885c8ccb 0x2d23aac1250271 0x1d2469a40b584da 0x2c5426d84d50cbe) (w 0xf5a3a4c42508c6 0x16dc66f43d78ce6 0x36aa3aecdab0eb3 0x3443ea476989d2)) (q (w 0x1aa4244849f0896 0x149c43485990d0a 0x10943b4865f1a2e 0x20041eb85630ad2) (w 0x20cc2ab8d151756 0x1e0c286856b10ca 0x1a6c71d476f962a 0x1a6c3b7886a8d37))))) (q (q (q (q (w 0x34545d588011b12 0x143432f883310ca 0x1e0c58a856b0ce6 0x1a6e2ab84250ff2) (w 0x1a6e34d874910b5 0x20041b680f508c1 0x13bc3b447498ce6 0x21641a188568ed3)) (q (w 0x216a3b7c46b08e2 0x10b4419477989be 0x10b63c18b150b6a 0x2494018804f16b5) (w 0x184508404f88a2 0xbe442847959212 0x140430383208f5b 0x55c24f82d70d5e))) (q (q (w 0x16c42ee8d768c0f 0x175c6b347c796ae 0x147c0fd87c70df6 0x59439547c78a36) (w 0x2a1c43385f50ede 0x2d845f3472b90d2 0x13a42778d348edf 0x1f8e0288cf08fa3)) (q (w 0x29a23ffc0911a69 0x15bc1eb4803866e 0x1a3417d83ce87af 0xde41e586cb0d8a) (w 0x2d5c2d883e90f22 0x1a842fe886110a6 0xbc0258bfe901f 0x107421f837f06f2)))) (q (q (q (w 0x203c0f584951016 0x214c619851b03f6 0x2a1c43385691662 0x203e53386c883d7) (w 0xde23c9c7450f26 0x20461f486c50796 0x18a428488030f26 0x28ec59881eb0c46)) (q (w 0x15a42fe886110a6 0x7ae543886710ba 0x1ed440ac06b0605 0x2d5c3a9815102aa) (w 0x2dac171851f03f6 0xec41de885f0a12 0xd443a488010742 0x31140668989066a))) (q (q (w 0x119c72784470886 0x7ac42b8997084a 0x17d442e856910a6 0x1a8454388670bfa) (w 0x216c631872a82ab 0x219c42e856902aa 0x5562fe86a1150e 0x55443584f10be9)) (q (w 0xd9a0aaca8710ce 0xd9e1bc837f0096 0x3452395c3e909f5 0x266a3a4c50d0ae6) (w 0x1cfc2e983f712e2 0x31b21fbc5cf0a12 0x36c57845d386da 0x3d403a88328e7f))))))) (q (q (q (q (q (q (w 0x20662778e4e81eb 0x272c3e884c71621 0x21a422789630912 0x349423048199032) (w 0x111c2228631066a 0x1a6c40c8113084a 0x20a2089c06508ce 0x7740bf8c850902)) (q (w 0x31f402b8801019a 0x1954334873f08c2 0x119c212811310ce 0x1b0c4b1405781ea) (w 0x1da422140f5889e 0x131455681548227 0x25f4434417f8cb6 0x10943e884ef02fe))) (q (q (w 0x3d4435885108ce 0x1a6e06c89bc82ff 0x196c727811302a9 0x268a089c467084a) (w 0x2cb20aac7d51312 0x15c219815505ae 0x19dc63e811310d2 0x5fc23380fb084a)) (q (w 0x3d63bc80f510d6 0x10cc0aa86070ef1 0x219407d805708ce 0x39dc432405781ea) (w 0x21a403d87d501ea 0x148202bc77900ae 0x79c36340f583f2 0x5fe0c780428227)))) (q (q (q (w 0x79e6c78b55063d 0x23c400817f03dd 0x29404e83b1011a 0x57c09d8125067a) (w 0x1fda0bfc0830ff2 0xfec49986fb07ee 0x2184429886515fe 0x2f2a1fbc9c110be)) (q (w 0x8cc2fc46078dae 0x14342b98a628467 0xec1de834e8e7f 0xf1e1e385248077) (w 0x89e15b8201044d 0x34f213fc53304fd 0x248c40789050442 0xf0a15bc685187e))) (q (q (w 0x1a7203fc34b00fe 0x743d243c3885e 0x10ae2158a0c885f 0x41a292c4c50d7d) (w 0x46400f41078cea 0x37c21741198be2 0x36ac29340cf819e 0x17c660e884a81bf)) (q (w 0x1a7641e83431075 0x234a06fc65f01bd 0x28023b4c8c1007e 0x12e46c947798676) (w 0xb445c247a5895a 0xb5c16881548fa3 0x8541d3899a82ab 0x2d3c190831d0d5e))))) (q (q (q (q (w 0x20bc183480196ba 0xdba40cc5b519be 0x25f4428436f8ae2 0x20762fa88691037) (w 0xf242d7833f06f1 0xcfe2c5876b07a2 0xe9450483a719c1 0xf2459186f8874b)) (q (w 0x107c210899b067e 0x1e444b6845708a2 0xcfe3a383cf0e86 0x248c1e8c22112d9) (w 0x20963288e46903f 0x1ce21b7c53306dd 0x5e405847398db6 0x5e60b38a608163))) (q (q (w 0x14ba414c63514d5 0x11ac1ed452f8ca6 0x20be33b8b8e87b7 0x149234dc4710d35) (w 0x445ac45258cb6 0x1fee32987fa9063 0x16ca437c5691811 0x162c58145b38b12)) (q (w 0x22362b08d128b17 0x1e21fac69307e9 0x316c57e40798676 0x22860af8e3c912b) (w 0xdca452cc7d1815 0x19dc34c43738c0a 0x4de62d81368d33 0x200222ac13508a9)))) (q (q (q (w 0x27fc4394801969a 0x158c47f48ad91ae 0x23fc2ad88f2917b 0x163414b887a919f) (w 0x36041f242978b1e 0x366a1f2c3430aae 0xb4419a84371b2e 0xae410281428b1b)) (q (w 0x273415c40398072 0x24b415c417582ea 0xe1e2c4838691df 0x190c51282250a99) (w 0x5a40a148fb8cda 0x158c3f24905816e 0x24b62b589149243 0x2e5458789f51b85))) (q (q (w 0x32ac59e86790be2 0x6421749338946 0x64c0678cf69277 0x95c12c8b0f0cc2) (w 0x33e59e86790be2 0x1dac541812108fd 0xbf400681710e4a 0x33c431828f0c5e)) (q (w 0x10640cf81ad15ee 0x1a14299850f0022 0x2ce456f80050412 0x155c33c85f1089e) (w 0x24b46558b3d0a1a 0x18ba006c343007e 0x1c2a067c8631222 0x24cc6558557001a)))))) (q (q (q (q (q (w 0x24b42c886851482 0x3620c8343007e 0x19846e181931be1 0x6c438541218a1a) (w 0x32ac49685eb001a 0x106433c803f0be2 0x1c2a006c3430aae 0xd0c0b8c5570832)) (q (w 0xa8c385888288ff 0x155c20c803f1bb2 0x25ca392c1b10686 0x1cf46c185e309a6) (w 0x343c143800504b2 0x103c57144d38832 0x1fbc15c808904a6 0x2fc244816500de))) (q (q (w 0x25cc21c85b9016e 0xe341d08337069e 0x134c0b98c4b0d16 0x3420c84331a1e) (w 0x143c022801309ca 0xfc4858287000a 0x4840d8853308fe 0x10cc1a185570026)) (q (w 0x2472044c4e50e4a 0xffa207c03f07ca 0x163452984a11a1e 0x103c06080bb05a2) (w 0xfc044891d121e 0x13941a185570832 0x1c2c4344089808a 0x6c4090808910d6)))) (q (q (q (w 0x155c20c803f0866 0x22600984e50686 0xfc044897d1099 0x9744228cb48243) (w 0x10ec1928491019e 0x143c022853312e6 0x21342c886851482 0x103e6f18419007e)) (q (w 0x329c23fc79d101d 0x4846f1840f026a 0x17f420c86850b22 0x11429984e5001a) (w 0x213c01f8089109a 0x2c52044c4e50112 0x5c458b4121854e 0x2c1c2dd81b1007e))) (q (q (w 0x226044834309ca 0x4861a181210b75 0x1e445048cb30b5d 0x30405d8ca707fe) (w 0x17f409081718d0a 0x16443428a41001a 0xfc58b84e5160e 0x15a444988eb0832)) (q (w 0x2b465a41218686 0xdd42488c5d019e 0x290420c89730876 0x484056c3430ad2) (w 0x16442b488eb1126 0xfc58b86850832 0x13942998343160e 0x36b41518b08819f))))) (q (q (q (q (w 0x10641a185bb019e 0x4861ae8954819f 0xffe4228b3910f5 0x1a144b983250159) (w 0x2a0a056c4190b22 0x2ec21c86f91a1e 0x21ac1f2858d0182 0x1064487884f054e)) (q (w 0x33c09a81210aae 0x26a2192c34309ca 0x25f41ff80ad02e2 0x14cc2fe8557089e) (w 0xd0c09a850d0a1e 0x1a1452084190b22 0x33c0908089064a 0x11fa056c4e5001a))) (q (q (w 0x4946cf4121913a 0x844482813d0076 0x27e444881a90582 0x122405b81650a1e) (w 0x1cdc05f87ef0872 0x25cc05d80c10dee 0x36b42698121066e 0x14342278b391106)) (q (w 0x1064687890b0112 0x21a42fe8533123a 0x33c416884d054e 0xd0c2ab84e5001a) (w 0xfc05688ab0866 0x134c15387828113 0x225c0908c191b5a 0x164447b86851482)))) (q (q (q (w 0x25c01f88bd0832 0x17f41a185630112 0x22ba006c4e5001a 0xd0c60c800d0546) (w 0x193c3d4400d8112 0x22da044c32f0662 0xfcc6c240ad807e 0x50c1028042819f)) (q (w 0x4861d983b10572 0x32520b8c0d104cd 0x3c45c42058af2 0x4c44e54267807e) (w 0xf244b6412f825e 0xf962fb884c864b 0xffe10c82210a81 0x103e1be834706f5))) (q (q (w 0x8e44ff8b6708ed 0x4741d984c7014a 0x4e4160813b0cf2 0x12046b2447f82c6) (w 0x58c0a4813b08fe 0x1dc42641498122 0x24620a4c4f70292 0x213223fca8d001a)) (q (w 0x14dc4aa44918546 0xbe40da8b1911fe 0xd0c2ab84911106 0x1bca0dac919123a) (w 0xcc71a872d1a76 0x25cc12c8d7b0a2e 0x333c1538869131a 0xd0c20c88ab016e)))))))) (q (q (q (q (q (q (q (w 0xdd44b944919232 0xecc04f43758686 0x20c03b81490572 0x13cc0ac8d650f96) (w 0x7c40f984eb0642 0x1bcc396815d0316 0x161c639409f9156 0xeac58688cf1a72)) (q (w 0x9642ab890b0a1e 0x21a413a809e8293 0x23fc0cf8820813f 0x368c69c8be513ca) (w 0x23cc04f89ef059a 0xdd406086ff0292 0x249469d835301ce 0x155c455890b08a2))) (q (q (w 0x35ec24881b50686 0x246463387ef0832 0x21a412c847f11ca 0x27e4268ccf054e) (w 0x177a0a4ca110375 0x179400a41b597ca 0x2a3404f40158db6 0x109c2568c50813f)) (q (w 0xdd644a87428377 0x10ec20d841d1969 0x156c5b543b3887e 0x30dc1d6832888a3) (w 0x30f223fc33b087e 0x10741c68c7b0e46 0x172a248c62d0836 0x2622106c20d0782)))) (q (q (q (w 0xf0627d8a03093e 0xa421d1c2430745 0xd2c22244a194ea 0x9461288282895b) (w 0x1332102c6530409 0x3572141c38f0732 0x197c4514399839a 0x145e06a8cc289a7)) (q (w 0x127c16b88010a01 0x84c10b85408a6f 0x1aa22a0c3ff063e 0xe9e24d84fb074e) (w 0x14fa2c3c2f70df9 0x18e44db453f8c5a 0x21743dd8ab08b73 0x18642bb857b10be))) (q (q (w 0x291c37587b504a6 0x1b0c4198853169e 0x1664350885710b6 0x7f42e68a871412) (w 0x15c34286ad1412 0x15cc69182b28b97 0x175c69886730a1a 0x172c4328aff0e9a)) (q (w 0x1ab450489750b9a 0x1cac41988530d0a 0x372c428885b1382 0x152c5f585268567) (w 0x173457f86730a1a 0x1b1c31288028b97 0x19642e587f70bbf 0x15c42b88530a1e))))) (q (q (q (q (w 0x21941fd88691382 0x27cc2cf84908bc7 0x214c430885d0b3a 0x215c2278dcb10a2) (w 0x124602b88650e56 0x15cc57f85df07ed 0x214458784910bc6 0x1cac42b88331b96)) (q (w 0x216c543886700ae 0x21a2248c5990566 0x1c6429f459d83d6 0x27fa29fc5ad0f16) (w 0x113c29f81f703fa 0x12442ce850f0bfa 0x215c6e588510566 0x16aa29fc85b00ae))) (q (q (w 0x14fc40187410f16 0x12442fe859d0a1e 0x1cac42b885310c2 0xacc42d80571382) (w 0x2a45b08cb48923 0x6941308cb48a7f 0x141c29f82950522 0x196468b85270ac6)) (q (w 0x21744a183350af6 0x21844f9843b0872 0x215c4198dcb10a2 0x17f44348a8710ce) (w 0xfcc0148328852b 0x217a21dc37906f6 0x67c1a9853915c2 0x158c1d089e08a7f)))) (q (q (q (w 0x219c4298861085a 0x2172216c5fd150e 0x10b43bc843b0a7e 0x8740268cb50766) (w 0x107414782910d8e 0x218414a862d0c4a 0x15c4e0872b10ae 0x21a46e5885110b6)) (q (w 0x10aa14ac4910566 0x67c69a828f04ae 0x152c2a685c106d2 0x14342b986590bc6) (w 0x173457f885d0ce6 0x2c3c1fd8ddf0ef2 0x21a4248829510ca 0x20cc6e588510566))) (q (q (w 0x219c02b872b10ae 0x1eb214ac85b150e 0x380a14ac2951b96 0x19cc286873f1712) (w 0x2c543c189430cb2 0x155c587856b0ad2 0x21a454388670ff2 0x214417c89ce8567)) (q (w 0x101c332442d9b96 0x10ec5de87b48877 0x924216861b09d2 0x1afa216c83310b6) (w 0x10b44fe8ba91c62 0x122441987f90cb2 0x12643ea849710d2 0x216c02b8857052a)))))) (q (q (q (q (q (w 0x215c24b886903d6 0x10b602b885b052a 0x125c43485b503d5 0x10b42bd81ea8923) (w 0x215c24b88690922 0x15c42d8833052a 0xbe437d876283d7 0x29542998b1d0096)) (q (w 0x218442e857f1476 0x122c24a844f10a6 0x125c24c87d50566 0x20cc14a848910ae) (w 0x2a1c02b8dcb10a2 0x216c0f5886507f6 0xbfc0fb85b2885b 0xfdc4b289711bbe))) (q (q (w 0x15cc42f849195fe 0xacc24a842d0a1e 0x215c24b84990faa 0x214441982950912) (w 0x2a1c43380571b96 0x216c0f5886507f6 0x21442998490885b 0xfec54388671b96)) (q (w 0x7dc67d449190ca 0xfec2cc85b30b96 0x21a432c850f10ca 0x372c42882ff05fa) (w 0x17041b48d3483ef 0x377c2e685cb0a96 0x21941fd84e903ee 0x143433988690cb2)))) (q (q (q (w 0x219c287849110be 0x54409e41f7950e 0x13fc09587850162 0x34d44fe83350856) (w 0xda40d6800b06f2 0x17342a5854d06a6 0x1bec2f187f70b82 0x1d24286873f03ee)) (q (w 0x1964248885f0ce6 0x125442987f90a1e 0x1f5415988690916 0x122442b84970932) (w 0xfec02b8833052a 0x10b442d81eb10ca 0x1bec29987628017 0x219c429886107ee))) (q (q (w 0x21946e58851150e 0x295458e804b05f2 0xfec005885d1476 0x1f5415981eb10ca) (w 0x125c24c84950916 0x15c42b82950912 0x20cc6e58851089e 0x1ad4559400b90b6)) (q (w 0x21a46e5881a80af 0x2a1c433800b0bea 0x21941f784fa8017 0x48c09d40b190b6) (w 0x34d403b808302fe 0x26240ac84eb0f6a 0xfbc244849709fe 0x21ac41988650162))))) (q (q (q (q (w 0x1f540ae83c50016 0x113c2fa88691a16 0x2c6543886710b6 0x94c03b843b1891) (w 0x34d427f81590f6a 0x20cc42d84eb07d2 0x5741e2800b10d6 0x21a468587d50162)) (q (w 0x2a1c433844f0bea 0x20c3ff40b190b6 0x94c03b80a50146 0xff43da812b82ba) (w 0x13fc419885b07ce 0x1f54005886b09d6 0x17d4434885b093e 0x5fe5438867089e))) (q (q (w 0x1dac6e08d4f1b75 0x5fc432848d0936 0x21844298dcb10a2 0x113c2fa886910b6) (w 0x5fe0588a8710ce 0x7ae15c80831c51 0x2045a28de90275 0x13ac0ac87b503d6)) (q (w 0x1224005886b1066 0x125c24f89890faa 0x113c2fa886910b6 0x5fc0a88a8710ce) (w 0xe341ae8703004e 0x2c4429848d0936 0x17d44348d3b10c2 0x21445438867089e)))) (q (q (q (w 0x6320f5c85b1b96 0x115c1bc837d005a 0x372c428856b03d6 0x21a4246849b071a) (w 0x2a1c433844f0bea 0x13e4058885310c2 0xb6432885b02fe 0x2c6275843b0255)) (q (w 0x5fc01681590f6a 0x20cc42d849f0faa 0x17d4434800b10d6 0xb65438867089e) (w 0x2c43580b11065 0x2c468587d48163 0x17d44348a470f6a 0x216c5438867089e))) (q (q (w 0x13cc3ca40b1805a 0x5fe0ab85368257 0x21940168a0b10b5 0x2c4b0402d8162) (w 0x4fa005c02d10b2 0x137c005402d9ba2 0x21ac272800a8163 0x372c058881c8017)) (q (w 0x2e54388670016 0x12fc058c4e11745 0x6363498d6d095e 0x2e8a0f5c5691191) (w 0x2c20fbc4af097e 0xf7c02d40b189ae 0x47403b82ac80b7 0x2cbc17b8d56852b))))))) (q (q (q (q (q (q (w 0x1ccc3988715018a 0x1d5a159c02f0316 0x3c05642fd99d2 0xf7e25a8a8a815b) (w 0x2cd21f7c2ab1081 0x2adc55143f789da 0x10b625c84ac8857 0x230a21dc0ff0ba5)) (q (w 0x18fc248c8d5013e 0xdbe2f2836e8a6f 0x176c0d1822d0445 0x88a116c2ff0436) (w 0x176c0d18223967e 0x22fa0d1c2ff0436 0x1d5a29fc00f007e 0x86466c459d805e))) (q (q (w 0x16ae12c89370526 0x16b646b800d1189 0x16ce3ef800d0fb9 0x172e5d1800d1899) (w 0x177e465800d1171 0x35742f1c1fb04f9 0x127c3ee45f585b2 0x99c46545f7892e)) (q (w 0x193e3b988c684cf 0x1722332c0ad1191 0x194c24785290692 0x1aa60cd85710a1a) (w 0x249c294820b1251 0xf0e1e180228d6b 0x27b41a683bf1849 0x1ac62b8850d0d62)))) (q (q (q (w 0xae2385c2d10fd1 0x102c282416182c2 0x1c9626186bc8e33 0x1f7a16ac2d5079d) (w 0x27c2399c7dd007e 0x272c427473f8b36 0x12dc2658c4c8e93 0x28f41aa833e8e9b)) (q (w 0xfc675809e8eaf 0x4e611b81388ec7 0x47428b806b0661 0x1dce2cd8de4846f) (w 0x195421284650885 0x642c184ac8f07 0x3ac1ae8456895b 0x160e109811088af))) (q (q (w 0x34e4075802f0dfd 0x2bdc13b82790756 0xa1c00289e50526 0x13422a478584b2) (w 0x2f7c4fc827b0f23 0xa3a3cec25905f2 0x1e4612c82910f22 0x398c54982f9137d)) (q (w 0x1c3418f47ad8556 0x14123dac15102da 0xc6a3ddc4bb1932 0x47c20582c10e1a) (w 0x130c72f87af1b26 0x18fc63484d5130e 0x1b8c23a86791076 0x209442487b50f76))))) (q (q (q (q (w 0x11d43718a87191e 0x10245fc411f9526 0x261c0b48e5f0f5e 0x20ec4e584a30912) (w 0x1b9c39c8959137e 0x19e416888490aea 0x47c54684750cce 0x1c3615587ad1392)) (q (w 0x2c32b877b1091 0xaac4e484750e1a 0x11640b480388caf 0x14342b88c8f0a52) (w 0x166424488410ca6 0x11d424286ad168e 0xaa400582d10d0a 0xb4449880b7151a))) (q (q (w 0x195c54982a90016 0x1eb44e4811f151a 0x1346ba44598556 0xa4413b8279047a) (w 0x1418d8d7f13ca 0x1a241688259050e 0x323c42288410c66 0x11d436e82a90016)) (q (w 0x195c22c89bf1526 0xaac3d6811f151a 0x10ec196411f9392 0x7743c18c47019a) (w 0x79413741dd884a 0xaa42e28e4888b3 0x309424789eb0292 0x194c28685711abe)))) (q (q (q (w 0x52654982870cce 0x212223ac4971075 0x109c2a146338556 0x2e140f1873e8a87) (w 0x80c6ca46578b36 0x1dee0b188148e1b 0x1aa408cc4590231 0xaa454c86110dda)) (q (w 0x199c2478529069e 0x13dc1558a93050e 0x30b42b8850d0ca6 0x2a22cc01b023e) (w 0x60454981970a8e 0x66e154819a8c23 0x1a8415584590c22 0x66e155819a88b3))) (q (q (w 0x10c43b886d10d3d 0x17140cb826f01be 0x2a4c143819b03ca 0x47c61685710a1a) (w 0x65e1c9838f0036 0x11640cb8545091d 0x2a4c1438667129e 0x143432986a10556)) (q (w 0x394c08f8c2d0ae2 0x199c2868571185a 0x47c1558a93050e 0x199c4a78bf2832f) (w 0x21020cdca93050e 0x26fa0cbc2ab032e 0x2a4c17882f9002a 0x1f4a0f2c575023e)))))) (q (q (q (q (q (w 0x69c08f426f81b2 0xb4464d4431832e 0x11642b3865688b3 0xaac218883b08e6) (w 0xb445498259032e 0xaac42482a90016 0xaa450e800a832f 0x31320f2c19703ca)) (q (w 0x13ac2798bc5081a 0x56400886670f7a 0x179408f86db0aea 0x13ec1f3870c8863) (w 0x542f28431092e 0x79408f80110db6 0x272a00ac4730aea 0x544df81e588ea))) (q (q (w 0xb4408f82ab08e6 0x10c6109831a802b 0x25f44df80150e71 0x560cb8a871526) (w 0x2a4c278897d137d 0x257c5464015802a 0x5423683ef0ae2 0xd2400d8118832f)) (q (w 0x1ac40a4819b0d52 0x199c154895f0922 0x541558a93050e 0x30b42b8850d0ca6) (w 0x6e361836f023e 0x399468f85c11a35 0x4c34986d50552 0x6c239819b0922)))) (q (q (q (w 0xaac329850d0ae2 0xd445b4013802a 0x4c47988c9007e 0x4e00a82ab032e) (w 0x1734009863d137d 0x30b442040139526 0x4e08f82ab0026 0x2eb200dc4730a6d)) (q (w 0x5454641198c92 0x65e19d883a8293 0x66e0a488250c65 0xfec2b3819706fd) (w 0x66c00982ab023e 0x3ec0ae811d00ca 0x20ec52e87d286df 0x47c1b7819b0556))) (q (q (w 0x12cc2778bb28337 0x66c4eb81dd18fe 0x1944009850f0022 0x105c21e419b8292) (w 0x3543cb80ff0ba6 0x65c52d87d30192 0x2dc00982ab1076 0x10ba08fc11f0336)) (q (w 0x109406d80cd0876 0x524412819b023e 0x143c01a883c823f 0x4c155811f0c7e) (w 0x13243ef40138292 0x4c236801a823f 0x3732009c0150556 0x369442640158032))))) (q (q (q (q (w 0x8c00f893a8037 0x5ae0b587188293 0x34c200ac01f0029 0x31943ef419b8baa) (w 0x12dc265814883bb 0xfbe2ee86ca86df 0x67c6c582111045 0x9b41e144598a66)) (q (w 0xb6468e86aa84db 0x272c09882788787 0xb5e16b82590b2e 0x5ee5c2817b04f1) (w 0x1a0223ac4bd02e1 0x3272247c6510dc6 0xbcc2c344b38832 0x4c61188428a6f))) (q (q (w 0x15c66498dc88a8b 0x10641548aa50015 0x5aa154c03f151a 0x136c26a8d930982) (w 0x1394184416b88d2 0x330455845759092 0x171662387968b0f 0x213a2e9cdab0885)) (q (w 0x169c3b645dd89e2 0x2f465d86f90a62 0x1abc31286870172 0xb6c65b86ad1262) (w 0x33f4356461184b2 0x2a308c2db0c22 0x167413b40d381a6 0x141427087a48b3b)))) (q (q (q (w 0x18cc20182dc8c67 0x13a46c942dd83fe 0x18f61d08d928c67 0x363a329c3e90f25) (w 0x4c42543998732 0x367424246679086 0xf0c005469f85a2 0x18b420b833f1296)) (q (w 0xcfe3428d0f075e 0x1d144f08737181d 0x7c41de81608d53 0x162c01080d90542) (w 0x107c249891f0fa6 0x17f442288370d52 0xe840b281ab109a 0x252c032815482c3))) (q (q (w 0xcfc20b837d1aba 0x10cc68783af064a 0x2f1c48f82b682ab 0x1aa40b0841f1396) (w 0x17f4422883702aa 0xbec17c83a10d0a 0x25b407c892305ea 0xb9c0b281ab109a)) (q (w 0x13644278d931246 0x1e94219895109ca 0x20fc0b281ab109a 0x1f4c00d8a2082ab) (w 0x38c00541618d42 0x38e350801b05a2 0x136c6c984bf1c59 0xade0b282dc8543))))))))) (q (q (q (q (q (q (q (q (w 0x222a16ecb971b25 0xbc413c82571aa6 0x20d40858c29063a 0x19a41c780131262) (w 0x321405b884d05a2 0xcfe2328655084a 0x321419f815704dd 0x79432a8465084a)) (q (w 0x2134278884f05a2 0x127c53f41e5950e 0x32bc3cb426f85a2 0x131c2568171067f) (w 0xe3c13787d301b2 0xebe23986550726 0xe4c1c784ad067d 0x195405b8c850852))) (q (q (w 0x2eec3e9433f88e6 0xcfe03283af067e 0xd6c420855d06f5 0x131c22283350692) (w 0x2dc5dd87d3075f 0xcfc23980131086 0x1f4c06c83ae8b17 0x210c19f858b04de)) (q (w 0xcfe41e84730026 0x32140b88bfb046d 0x1ecc06c84c7095a 0x5440ab81590fa6) (w 0x19545438473067e 0xe4c1c7884d0fea 0x151441e433f83ca 0x79619f883b03ca)))) (q (q (q (w 0x29fa19fc0d70015 0x2dc3b1439385a2 0x36413787d2875f 0x21341d7883b1326) (w 0x31f4319426f816e 0x20ec2128af501fe 0x139c2768d92875f 0x2c06b8161109e)) (q (w 0x11b41d784970726 0x2134137883d0cd2 0x364a06bc0b703ca 0x9be274816189de) (w 0x12040b043af83ca 0x162e4be883482c3 0x1d22079c84f01e6 0x364c54382d109e6))) (q (q (w 0x79442684890902 0x85465285948c67 0xb9a2cac31d0642 0x1ac61528a1d09e6) (w 0x13cc72d80f3046d 0x55c0ac87d30f66 0xf8c1ea86b102a2 0x111c21384291b26)) (q (w 0x18cc5438473088a 0x79442687f50caa 0x151441d40d781ae 0x35e1d7883d01ae) (w 0x1e5a079c7c51335 0x82c53e807f011a 0x48c09282ef0402 0x1fd409d81431ce2))))) (q (q (q (q (w 0x89c0a7407f8106 0x14c1288125027e 0x1e5c04683030142 0x2f3403f80e101a2) (w 0x1d72029c0830fea 0x36c21640a18cbe 0x3c45d40d188e2 0x7cc6ce41e59216)) (q (w 0xb340e68321090a 0x37606e800a844f 0x2a142c2850015 0x197400542ef927e) (w 0xf8e331800a8607 0x2a216c6610015 0x98c00542a7854e 0x64e0c9800a84c7))) (q (q (w 0xab20ccc1990015 0x9c40ce42ad84e2 0xba6174800a833b 0x2a16fc2df0015) (w 0xb8400542bd857a 0x18ce595800a85c3 0x32e2065c0cb0015 0xcac005465d84e2)) (q (w 0x1986627800a8657 0x2a132c2650015 0x9c473046639736 0x81e13882068d63) (w 0x2a15cc2710571 0x331c00542bf857e 0xe613880388da3 0x23ba1c3c271070d)))) (q (q (q (w 0x9c414b46db84e2 0x4861388120852f 0x2a0bac27102e9 0x9c414a400b8376) (w 0x1fe138807e8377 0x209a029c27100a5 0x2fd2138c3451386 0x9f214ac4230156)) (q (w 0x5221a2c0c11c3a 0x25e2211c4b5098e 0x13ea25ac54d153a 0x127c356858f0c22) (w 0xb6e16d8287000a 0x10c63c28d390861 0x36444cd83410ee5 0x9921a0c59b1aa2))) (q (q (w 0x174a308c2df1552 0x174e23184250cbe 0x2312163c2c705a9 0x27a16ac2f909ca) (w 0x3241c8409f807e 0xb346c540c981aa 0x235206ac0ed1b42 0x3b616882cf023e)) (q (w 0x235208fc4e511ad 0xb3c16887df0e4a 0x39c4ae46e38582 0x3372149c2590526) (w 0x1e444f786ed8a6e 0xaac469470d8182 0xb442c68ca88e33 0x27922c6c4970726)))))) (q (q (q (q (q (w 0x22392c21d0442 0x32dc35786890b36 0x12f447247398d5a 0x193a25ec2d110aa) (w 0x109c00a47498976 0x17c2f340158852 0x179e5f7852a80bf 0xda182c3050da5)) (q (w 0x13dc096884d093e 0x12b408d80428ebb 0x10e06c834b010e 0x41c0cf8adb1085) (w 0x21e338830d053a 0x21c12b859d04f1 0xe40218797008a 0x3641688d1109e6))) (q (q (w 0x10cc1f288411b6a 0x1d743e984eb0206 0x139441f884b001e 0x21e04f83e48087) (w 0x22a081c3990639 0x30642dd86750a1a 0x173427181550aae 0x1b0c4b6892305ce)) (q (w 0x41e41f8087089e 0x41c42786df056d 0x21c685883f12a2 0x16ea083c7d30866) (w 0x13dc06c81550c16 0x364c27184df107a 0x20f408384d909c6 0xac683410789be)))) (q (q (q (w 0xcd41bc837f06aa 0x102c32f80150886 0x166c12e87b31082 0x9e41d184a50926) (w 0x11453f8e0b04fa 0x36457a80dd0fa6 0x20dc42280b701c6 0x2102022c3e70f4a)) (q (w 0x111c56580e38cbe 0xec40a480150016 0x1e940228445066a 0x41c60e84e31092) (w 0x2e26f883d010e 0x195a022c4e50dd1 0xef442081430582 0x1ba426b81491b56))) (q (q (w 0x36401081690a0a 0x138c3d2800f0cf2 0x21c0838c1d1092 0x55600584df107a) (w 0x19e40b680450a09 0x3c00584e30f4a 0x5543e983a30f66 0x212426f883d010e)) (q (w 0x1a143ab400b820e 0x2e238800a808b 0x184404084c705b9 0x1fd413284eb0cc2) (w 0x2c5de883e820f 0x13cc3518d9282ab 0x162083c4eb020e 0x9c5688797044a))))) (q (q (q (q (w 0x1db442186f90be6 0x35ac229835306aa 0x48c22b83fb0782 0x131c041813b183a) (w 0x10cc41b88450742 0x1bc44248d3b07c6 0x36fc0aa87b3020e 0x19e406e875d0fa6)) (q (w 0x25f4427830f001e 0x2c41f89a9010e 0x21c4be884f1a22 0x1dec3cb40599352) (w 0x13ec04883e708be 0x20417784890846 0x16413282df0c22 0x1fd40aa87b3020e))) (q (q (w 0x21c4be884f01ba 0x3c3ae8dbf0fa6 0x166005883f1352 0x1d0c3b581b70e21) (w 0xbcc69c802f07e2 0xfe42a3893109fe 0x56418e8a27042a 0x143c5ce410785a2)) (q (w 0x12242468bd50086 0x77c07c8b4f0e0a 0xc7410a8107106a 0x5641fc8227144e) (w 0x20fc33c8837108a 0x1b0c168815d0016 0x14a021c08700b2 0x1ecc68884c7081a)))) (q (q (q (w 0x57402c85fd0086 0x20c03881208087 0x14c0eb879680a7 0x1974100812300fe) (w 0x20c0a1813b0572 0x1643d98d11098e 0x3c3e9815d01b2 0x14c121870a80a7)) (q (w 0x20fc04380431092 0x10e3e980590016 0x27842b180570d51 0x66c1d38923108a) (w 0x121416889cb091a 0x207c5ba80590d0a 0x21c005883f12da 0x16ec0224053906e))) (q (q (w 0x210c31684d30786 0x21240298d6f0b22 0x12342cc80390336 0x272c5ba84850912) (w 0x1a1440f83a705a2 0x574021884f12da 0x21c0078837108a 0x36402c800b107e)) (q (w 0x20fc007875d0fa6 0x13c441e40398016 0x11642780390087 0x2e7437e83d11381) (w 0x1a9c2d7872b0f16 0x15e39286c680a7 0xa542238b8301c5 0x1ab413c8489005e))))))) (q (q (q (q (q (q (w 0xb24382825b157e 0x119c34284250866 0x1f4c06c8039107a 0x2c41f80451962) (w 0x61c14a8b8280b3 0x16ec28f407f84ee 0x10cc03f862b04e6 0x197c4208445066a)) (q (w 0x3642128489088e 0xe441e84670fa6 0x88440889e080ff 0x14544b689231562) (w 0x2d1c2d4807f04fa 0x1a1441b88451aba 0xcd4246849b00b2 0x111c32f8841088a))) (q (q (w 0x1f4c06c84250912 0x2c41f80451962 0xb4401c883d08ce 0x116022868513be) (w 0x166337897d109d 0x1fe01c80fb1079 0x20d403f805918f9 0x32142a18d931b6a)) (q (w 0x20f421280dd08ce 0x16602283e30072 0x16400d89cb0bb9 0xf8c23385ff0d42) (w 0x1094005883f008a 0x2f22022c039107a 0x1ec4264059898e 0x1fe01c883d008a)))) (q (q (q (w 0xaf419583b904dd 0x1652043c039107a 0x55c3a98c6516fa 0x321413740e3859e) (w 0x211404380e3016e 0x213432d8425106e 0xe441e8467008a 0x1fc3e98157093a)) (q (w 0x20f42ee800b107e 0xc2c2e2400b8072 0x11842778109020a 0x212c3348465084a) (w 0x156442140398016 0xbc402f40458026 0x1a0c4bd86c9106a 0x2124370882b0d6e))) (q (q (w 0x36ac1dd8841008a 0x213c18583710886 0x13c427484ef04de 0x19a423284250caa) (w 0x212c009803906a6 0x137c41f40398016 0x212c01c83af008b 0x1b7442740398016)) (q (w 0xe4184883c80bf 0x2c42580131086 0x24e42e08d1080ff 0x2c425807f14da) (w 0x1fe01c883d006a 0xc2c1ea83e10c2d 0x1b842bc85b50ff6 0x2c425807f1092))))) (q (q (q (q (w 0x1fe01c883d006a 0x213442782e71245 0x16046ff408780fe 0x4c1528087056e) (w 0x35c41f846f0caa 0x21e005884b00fe 0x15e4340866b0b15 0x20fc237884d0caa)) (q (w 0x2c425807f01ae 0x322c4244087810e 0x21340098843010e 0x213c005884b00fe) (w 0x38e5978da0810f 0x21a07cc2a50b15 0x1fc06b883f09ca 0x212043c00b1096))) (q (q (w 0x20fc04386dd0dce 0xe441e807f01ae 0x2c42580131086 0x33c409382628017) (w 0xb9c17c8051105e 0x67c10c862705e2 0x2dd455186cb0856 0x1b0c422855f11be)) (q (w 0x11b434c40398b9e 0x2a8c31180391096 0x1b2c173810b05e2 0x27c41e86c30b9e) (w 0x1dd201cc00b1076 0x322c01c407f8586 0xe629985fd1be6 0x2132042c6e10ff5)))) (q (q (q (w 0xe4424808501f2 0x21e26f883c810b 0x212c005883b001a 0x125c55386c881f3) (w 0x1a1407c883f0702 0x161a082c00b1076 0xb3418a868f1666 0x31ac55041078582)) (q (w 0x26c5d487b306be 0x7c411f8557086e 0x2ac430d85950eda 0x1fd442285cd0792) (w 0x2124005883b106e 0x22084c23907ce 0x1b14313827703e6 0x13fc66083210212))) (q (q (w 0x2dd44228b3309fa 0x2c41d86f50fa6 0x27f4351826e8213 0x27c41e884d0fea) (w 0x172090c00b1076 0x17673881bd022e 0x23c0d98c051309 0x5e43228e1900ba)) (q (w 0x5643d981210d7e 0x36d408383450212 0xbc417d82e70cee 0x213442486c30fea) (w 0x36fc3e98b7501f6 0x14cc04f883d0dea 0x17641b800b1076 0xc740ac81210f65)))))) (q (q (q (q (q (w 0x1b2434186bf0582 0x1bd43e98dbf00ba 0x2c41d884d1092 0x20f432c85b5008a) (w 0x214082809f109a 0x2124287800b1076 0x7f402940398072 0x125c50483a70562)) (q (w 0x17634289230702 0x14cc2788c190d39 0x2160058039109e 0x13b427385c11b25) (w 0x212c06b863f1272 0xe4427800b010a 0x2c26e863e810b 0x41e26e884e820b))) (q (q (w 0xe6042883f0072 0x20ec00685451095 0x308c41e40858016 0xe6005883b0072) (w 0x3e2084c2fb11d9 0x3e601c88430026 0x1dec5e68c1f1ce1 0xec020834f0b8e)) (q (w 0x337c3d98db90fa6 0x16d41838bbd0dea 0x20fc02e884d0cb2 0x20dc3fa884501f2) (w 0x2c41d850d0a1e 0xe4421856f0bfa 0x20ec4aa80428083 0x213c48483530016)))) (q (q (q (w 0x10601c88430082 0x1a72021c3fb1715 0x10c41f85f109be 0x4c42580411092) (w 0x2c41d80391086 0x45e0f989ee80bb 0x3546c580a919cd 0x4245ba82f9009a)) (q (w 0x35612c80e513aa 0x24c44f78afb0e19 0x20fc4ee83fb05a6 0x3544278693020a) (w 0xd0c2878837108a 0x20ec02088490be2 0x17442686590016 0xe442180131096))) (q (q (w 0x170440b879681ab 0x13a438f81791ce2 0x1f4c174833f0c66 0x13dc5de86f50f66) (w 0x1a74339850d0fea 0x2c41d80410be2 0xe442180131096 0x48602e884d0cb2)) (q (w 0x1cdc1b4863d0e89 0x67c0d484d50aaa 0x13434585cd0baa 0x4244bd86cb1632) (w 0x41442782e701ca 0xa1c06a8121107e 0x19cc2868837108a 0x10442485f10d3a))))) (q (q (q (q (w 0x210c009884b0016 0x35602e884d0072 0x356427886ef1055 0x396009871f13fa) (w 0x1f4c07285c104dd 0x1fd407c883f0dea 0x17442686591076 0x1a7406a88350202)) (q (w 0x4c42580410be2 0xe600580391086 0x1634259804f1bed 0x1064006883f0eba) (w 0x212c41e863f013e 0x106005883b0026 0x13e42782e712e9 0xc642cc8a051951))) (q (q (w 0xfec67d85010c12 0x13c2f288490be2 0x4c286858d085a 0x2c41d884d092e) (w 0x16346da404f8b9a 0x2134005883b009e 0x1ac07f88f8809f 0x1074130862e80bb)) (q (w 0x3963b0836681ab 0x3e619b83f306f1 0x112207fc0bf07b9 0x2fe05f8c670c5a) (w 0x10741af80290185 0x3e40bf837f087e 0xe1419b880307e6 0x21441e4101892e)))) (q (q (q (w 0x48654d809e820b 0x20ec10282a91079 0x20f2093c7d30016 0x137c00988430aea) (w 0x272c0834127824e 0x20f401c84891b4a 0x20ec093884b001a 0x136c6c941438016)) (q (w 0x50c42684bf095e 0x49c425800d107a 0x49e01c800b1076 0x364c04284db1079) (w 0xe409384c10962 0x49e2ed8974810b 0x50e17f81a113c9 0x5564f2804d126d))) (q (q (w 0xe4c12c8cb70e19 0x1cac3a0419b85a2 0x369c401818b0e5a 0x143c1c086250d0e) (w 0x6861c980c105a2 0xe040d08627196d 0x20dc42281a185a2 0xe4244800b1076)) (q (w 0x21220d9c085107e 0x166466f81bd8086 0x10b465486af066a 0xe441f84891076) (w 0x8160d9800b010a 0x21441f81bd1075 0x32c3cb41bd8016 0x6640458d290906)))))))) (q (q (q (q (q (q (w 0x1d64296804f099a 0xa0c41f81bd0ade 0x21400580390d42 0x13e28681b3085a) (w 0x133c01d83b90271 0x15bc33980408197 0xb0406581bd009e 0x1ecc0b3833f040a)) (q (w 0x20fc24481b3148e 0x21401c86a1099e 0x322c02940418016 0x28243958bc70202) (w 0x17745a786851396 0x1044218c190d3a 0x12242878837108a 0x2c41d81b30072))) (q (q (w 0x20fc35080d71096 0x11b44ab4041810a 0x14e6c78c78809f 0x21441f86f50fa5) (w 0x20f2042c00b1076 0x2c41d809f02c2 0x213401c80850996 0x290c14240398082)) (q (w 0x1afc3418aa28083 0x21600988430ca2 0x1f146eb8c2f0681 0x32e2cd86851452) (w 0x1102072c74501c9 0x1de4307810187f6 0x4e62b3859f0482 0x1d0c61b809b1b69)))) (q (q (q (w 0x4245db82e70096 0xce4365837f06f2 0x1b0c0cb85d507d6 0x20ec01c88410ace) (w 0x58642288370016 0x183411e8c3f1acd 0x1c0a0ccc3390c12 0xac23f8bf10176)) (q (w 0x1cbc2838c330a36 0x19cc3b087670a96 0x17342e7884306ce 0xde402583530332) (w 0x20ec41b884506fe 0x21042b3844f0016 0xfec02241998072 0x16140cb81610332))) (q (q (w 0x210400585fd0cf2 0x25ec4d441618072 0x4e4290868b030a 0x211406581610b3e) (w 0x20ec0cb812d106e 0xe442085670016 0xbc20e80c28197 0x27cc03c83790096)) (q (w 0x12241fd8b1d1462 0xc0c5c886bf107e 0x65c096883b05d2 0xe442085670016) (w 0x1a65de80688187 0x4e605d86f70e0e 0xf2c5ea83190c19 0xfec1bc847f163e))))) (q (q (q (q (w 0xde402581390ace 0x9c20b0c56707f6 0x2c740b081998182 0x1a4c06184dd107e) (w 0x21142cc859b109a 0x2c41d8197106e 0x213c01c88410ace 0x12c09c40c38196)) (q (w 0x4e61fd8b1d06f2 0x20dc09c84dd107d 0x30dc01780cb109e 0x30c290851b0c52) (w 0x159c005883b032e 0x41a0d9c0391082 0x59c33141078196 0x69c609884d0f66))) (q (q (w 0x2dc0d98107107e 0x1de43148489186e 0x32c42780c30a36 0x159c00581971076) (w 0x25dc061c0391082 0x5ac2b8805e8197 0x123c42687810f66 0x210c334884108d2)) (q (w 0xe42fe80130b02 0x2c7a02fc0c31096 0x122404282c10f22 0x2c41d80d7089e) (w 0xa9441a82e709f6 0x1424427851b0b32 0xfec2b380131086 0x184a042c0391082)))) (q (q (q (w 0x35c32880850daa 0x1604065805f107e 0x30c42580130cd2 0x210400581970bfa) (w 0x9d45e9405f8072 0x2cc421f838d005e 0x16ec2d385a900f2 0x212c50489cb0e56)) (q (w 0x211442680d7092e 0xe44208197106e 0x1bca042c00b1076 0x3e4396837f0096) (w 0x10745ab81891016 0x27cc0fe80c3805e 0x2cc4500872b00f2 0x1cd40e285208197))) (q (q (w 0x41e24a881316ae 0x1a0c3118c0d0d7d 0x3d60fe80f482d7 0x1d04083878b0d49) (w 0x122424a816b1022 0x3d41608b310d42 0x32c21f41078606 0x2042065c6a1020e)) (q (w 0x148428f8b570c46 0x20445ab851a820f 0x9d421e86250c52 0x32c22d8495020e) (w 0x32e59886a101ea 0x1d84311865306cd 0x2d5c3a286370a36 0x26c3c640f5892a)))))) (q (q (w 0xde428d83590b62 0x3d440883e90c46 0x202c27d4107892a 0x41c500872b16ae) (w 0x211458f8839030a 0x2104598844f106e 0x626005883b0072 0x1cac21f80c313e5)) (w 0x2042061cb311402 0x30c24480f502d6 0x30e1818b310d42 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(4,32040223829836485148057604),(5,1745064),(6,123703179010133),(7,139102516093015),(8,163),(9,2040039),(10,117112150016204),(11,50583239565331),(12,119860593524869),(13,138549740666941),(14,80273342496881),(15,119860593524871),(16,123709353918621),(17,119860593524883),(18,702641815212294172),(22,544750443219330854384838090892),(26,1139536064345866327),(27,123156577878108),(28,1876136),(29,14228693133),(31,16979255381),(32,604171565252566992884712636468),(33,68727060832341),(34,14429782112),(39,1139547611097530583),(41,122106193731507159713546269),(42,76472970819351584565772492),(43,4686022467965317193775),(44,64382863906313925882445969),(45,14362927247),(46,968382782677065863),(47,118208775561329),(48,1148550411634647175),(51,8523309111),(52,1189003628543787012),(60,468429892758446116),(61,139102651064477),(63,3959857172),(66,138549740429409),(67,15100870742),(68,65289927088805083517845558),(69,74357719601440902302318798),(75,1144040757646008425),(77,14647097636781151133702),(79,8322211925),(80,72846304058987637320040653),(86,1139536058171293783),(88,1148541614400569430),(89,1148549861475975280),(90,7748474768760792842387),(95,77380587593330974196670493),(97,1551026177259800680392107020687713938569302892832052576293),(99,9445872513900143747292),(100,923326994590113926),(101,344386859090315160897531027937547673681981),(103,53332018831392),(104,123709353992325),(105,527425932572828993108897931316),(106,549493036313665555),(107,138555176583265),(110,14295408692),(111,71335183677961896652873934),(113,2028456381881566388715296712441862),(114,17614380567315887108058750832987373634),(118,8154424768003639320629),(121,2535568627544799430176282276905004),(124,468427693265363014),(126,33853833920188962826453008),(127,414377898989232157),(128,307043285808307049324398264348),(129,14905541237436584525856),(130,15101247656),(131,6378295564759170636157762486014056430957577450477613190840341),(132,8523751471),(135,14905541230839514742828),(136,2150187988283678258524364139307054),(137,38387896273771601955930159),(139,270246217769164845),(140,73752887734225868176916612),(143,123709420453974),(144,47834460495901),(147,572025879065509935),(149,1148550411634647254),(151,572025874367619093),(153,51131451678741),(154,67),(155,4169441597750035791876),(156,2292169806060397495431568625410052),(160,139649050722388),(161,571987392802971655),(162,468430990323638319),(163,76472675419212386325897270),(164,131956026753228),(170,34088551882759),(176,153825742729892266158813727112644022837252),(183,9335137996365679403184),(184,9003002018649833971859),(185,224307217989731),(186,623994324093756107127457480757),(187,544758907139085345617897300116),(188,990895282651799685),(189,309517654655852341339720425522),(190,10773348945742319231020),(191,4612122917074501124125),(193,609136323133350497794323972231),(196,35726410146007278376354781415107690549),(197,1315106069726666756),(198,77078356138427326299553878),(201,125905424130100),(203,116559507660869),(204,55531041890309),(205,309517050045328049590243876917),(206,1026915284114505781),(208,567014320835713766439028015157),(209,572013781216280623),(211,563012082607071317),(212,1324114368627269638),(213,1139543211977121952),(218,17614360247760827874246398087079804932),(219,14647106643980540108804),(220,5132043909859360581162755589120148),(221,614083548195143307569361199157),(223,1026906485068472348),(228,468430991934283783),(230,7315234848),(234,9445881522747726225598),(235,792721505079361671),(236,2292174755704676234238832385720349),(237,3099179117818564100100),(238,7895909072372115062804),(239,38085074311363111413989420),(241,534854477731978009061391564837),(242,558512881428783188),(243,14905541226987264507936),(245,1026938370905677910),(246,212945636320753039272520499204),(247,102266259734690),(250,1148557009375518910),(251,9335065932723589333078),(255,77380144799408472895103136),(257,9445818464106941382829),(259,9372085527150213128245),(260,1080949680596918300),(262,138554371768461),(269,30239925592079),(271,12819243040),(273,38387453335714109019439118),(275,68723033874464),(278,4685941425712012869679),(279,1148557008570163413),(280,7047444454062500708488),(281,1144046262788145343),(283,4381522934052738601692297142878353),(293,25389656068923176257732614),(296,1085469776657268881),(298,851277648030400656),(303,563003834994483255),(306,9408623198495906701364),(307,1139537163924217958),(308,76472528043445121845854343),(309,3837377684776531107872),(310,74357940935334443680751763),(319,2555860939762476901350322098241602),(320,8560329707622524969126),(325,4686035995259021467703),(329,68010047013370248936464422),(331,100062739447861),(332,262473816140686350512724017158),(333,67626743799828),(335,262474117966281357701614321670),(336,5192923329040788679467652812701856),(339,1384500),(342,136351657033781),(343,92369446641761),(345,2150183032292170018338127460139029),(346,1026943868463816800),(348,623988277066311086771828523061),(350,118211795779636),(351,990909030104334388),(354,131948576833633),(355,1842040974185308206),(357,68725651234845),(361,5132068673496107380244853863981089),(362,1013426470028566583),(363,572025875844210717),(365,4612122915423690072093),(368,1139514621251829812),(369,468430992672677956),(370,68725651431484),(372,139100905775156),(374,633902378470253129724186075168),(382,26297235877348036929822724),(384,1148557009375502524),(385,16980549684),(386,633902378359595186575514108066),(387,1139543212379906212),(392,1144045709810942134),(393,9335137994716412027049),(401,80273342496835),(402,69827377635407),(403,1837538472056381502),(404,32039670540121858879045636),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(414,837766848812695697),(417,66527433515093),(418,46733271146501),(419,11953940565911451246596),(424,125358017388676),(433,572010483016982557),(434,73752777022235678772707524),(435,98531291680774055686422596),(439,1139542661952815261),(441,802222928558244474498673328177),(442,32039744214490568699592708),(443,69825901289527),(449,81917307691037),(451,68727664894005),(452,12839492374438441771036),(453,1067415241073754160),(454,15053020595190753755202),(456,923326993851793540),(457,68725651185684),(458,53332018634781),(459,932334193106534532),(461,441403896880578610),(462,986377388634980484),(463,563012082606710829),(465,68727060275217),(466,572025879132741702),(467,68727664812109),(469,55528894382125),(473,3911124121526621863942),(475,594278926303732231058777817224),(481,563017027187785773),(483,468430991934496847),(486,4685968438515362029638),(487,1842030525603495980),(489,58830852235349),(491,1085494519158989007),(492,7637744768020833730696),(493,1013429219948675141),(495,8080633274370245238932),(503,69824290471983),(506,631425893596569014752557375636),(507,1148554258851397752),(508,563003284902903825),(511,468430990793498671),(512,2515281262251981731506388558430236),(514,9150598490336890331256),(519,97926828761958441661038596),(529,1080985420899664029),(534,16443547700),(535,131951194325124),(536,8194355953692190300877398026346540),(541,1040450275608510599),(546,990910679573102740),(550,77380587570808037050065044),(552,544994935452770372),(553,3837386685927330865168),(554,25995041347460474903633926),(555,5838921735),(556,345767763420896643920314199892274473918470),(558,963863238788849750),(570,9003024536647970824339),(572,14610325736477352624144),(575,269902968825057839341090422788),(578,68727664902197),(579,42207532655818064223487422742362464392),(584,138552828133500),(590,53331481591837),(592,391851654649405462),(595,2211045119104011747347490360803356),(597,5132068672287477158941551637012628),(598,65894427121817113412665477),(602,42540285934638844825996181465808109734),(606,9298154425771694202933),(634,32040223829836485148057621),(641,20605184107795874617124120365495451668),(645,9372080965826292457557),(651,7969714102104635875461),(652,68725986926624),(657,139104395993301),(658,9335178530960543686844),(661,1062977070777794724),(663,9187564042126802657476),(664,247607957346947703477347958790),(667,1751958533391704108),(671,1139542655241158743),(672,468430990793367584),(675,68723168157732),(676,116561924366501),(679,1071984270166769830),(681,563007134804648013),(705,17614340000019892293831591029203410983),(710,8560320643241886785589),(713,76774759498350972927189045),(715,572025875844038685),(722,59380540940373),(725,17614360195764928077464281604348329988),(726,9371959417022582866041),(728,13429788193594314162220),(729,8301998720048258031644),(732,9039850438361158418579),(733,125355600846953),(734,14362796118),(740,1135039063399170220),(741,68010121097625910757654649),(744,77077913376038260135559344),(745,69219305198682468769243342),(750,14429782142),(751,8486515701484524347494),(752,2555860942180513008015369606545454),(753,490925348289355796),(755,70126147029229946415054908),(757,1144046255204147305),(758,257522661221325975313480646677),(762,572025875709927444),(763,954848891298914397),(764,1144046262788145326),(765,1144045712428351662),(769,279808000407376934012453265424),(771,1148557009375371469),(773,8449622214436684669076),(784,5152356036069617329068758263267504),(795,486445941273698389),(797,1130522268155822230),(799,139102583947432),(805,8560329682331609587799),(807,1139533865389334624),(809,21103969164387794083857317581204062274),(811,534854477731978015660810477628),(816,77077913128302342915104820),(818,1139536064412590180),(819,11275272294),(829,9335034403677772824780),(830,1153060609405583580),(831,633901773380059439514267467926),(840,594282856124500891624589729940),(845,1013427024684040328),(846,963886879765110888),(847,68726724927524),(856,860291444220592181),(857,69826572509239),(858,4949482416688577880360226479358100),(862,1153060608667254972),(864,42540427871885943911077496508270485557),(870,4685968447862754295870),(871,16711598134),(872,1121513419298078772),(877,5111711973283449530799767854121013),(881,77379960331966627763953717),(886,32040223852359431087235076),(891,1769950938648330244),(892,1787965337157812228),(893,69826572312638),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,68726724984891),(900,3318025),(902,2150183031989975479446664110243861),(905,9445872495206566863053),(906,3318037),(907,3350805),(908,117659086553174),(910,1139529467276443805),(911,626472622282310627746025013436),(912,139104663568468),(913,3350807),(914,61026586763311),(915,1067410293070004260),(917,6510313551),(920,3252517),(921,1139528367697264668),(922,3350821),(924,20771479608895618989079653222183116804),(926,3350823),(927,4612194982366663901220),(929,1783483730447679532),(931,1819512527466643500),(932,9335047914476721348704),(934,9335047913376740253780),(936,16845365310),(937,53332421115933),(938,6936818032816577216652),(939,95044101807844200755955096425434424701236416518406188),(941,1139528367697477686),(946,3318087),(948,1139547059529613432),(949,14942340130748496445506),(951,3837386691972967055367),(954,32989308690452),(955,15053110685878018850874),(956,486445941139406933),(958,8560329690577946796094),(959,3318109),(960,68727060865041),(962,32040260853936719080628262),(963,80273342496875),(968,3173222820734921252885),(970,9408924972111030304974),(972,1026900988382969956),(974,4685860351023115575332),(975,954843394345042004),(976,1134987379439861884),(977,1143994578694602878),(979,963850593599782998),(980,819735405523927094),(981,1035908187637710950),(983,9445746396616225054880),(984,657604719426961424),(988,9445872513900143747260),(994,8389492795),(995,11602052043619336105338043776985409518871897423930),(999,77078319244940828349309135),(1000,4612172464368527114293),(1004,9335137996365948010692),(1005,1008886589873487968),(1009,32039153918684608174850087),(1017,631425893449098665299034153170),(1025,53332018872397),(1026,567041827846159126976353247292),(1027,968354193227153534),(1029,468429892288651341),(1031,13503588686185794158670),(1032,4686022491057880162372),(1033,123314344747336099095494722),(1036,76473561187227784720392404),(1039,8523849775),(1044,9445872501254350430382),(1045,1153060608667254963),(1048,77380587638373577205080233),(1052,3837377668281373466660),(1059,126459139006569),(1066,138548934582325),(1078,9335137994716412084412),(1079,544991085953859592),(1086,508966138500735047),(1092,1117012568181407864),(1094,572019281995948094),(1100,77380144857964065217847501),(1101,1148557009375502556),(1103,140202833707143),(1104,544757697290689814531754999892),(1106,609136020532996765649785241748),(1108,1116972980930379896),(1110,9371909859826039488560),(1111,1035927977974374454),(1112,633901773527669425848832401556),(1118,1135033558257049705),(1149,631425288912419899384035377314),(1156,1148550411634647238),(1158,125359426093156),(1167,6912925778),(1168,1035913684323213340),(1169,8523849790),(1173,8523505726),(1174,1135039055815188585),(1175,140201424240694),(1176,32989040254996),(1178,72845455396146612939227281),(1179,34088551882774),(1186,8744711522236567945300),(1188,2080875),(1193,9408979022454189686972),(1197,553977392339886100),(1206,8523849838),(1208,69826370822199),(1210,69827377872958),(1213,8523825207),(1214,8523849783),(1221,3173137230899041058820),(1222,30240126828564),(1223,495453140528414807),(1226,9445872508951536042172),(1229,262470492037476332793191841836),(1230,69824827408446),(1234,69826572509246),(1235,9335025395928627650708),(1239,10469425180),(1240,876598),(1241,11342381110),(1247,17047691390),(1248,8523571262),(1251,1148557008301629628),(1253,69827377725500),(1255,16040058942),(1257,563017030140600349),(1258,69822679760934),(1259,9002984003701568995476),(1260,628941247698974383220416757902),(1262,7584096288),(1266,34088551882790),(1268,17614360195764021198591594200123359236),(1269,623995533130310267332200071364),(1271,32989040255012),(1273,55531511914578),(1275,9335097462319832735908),(1276,69822679785510),(1277,60480052568151),(1278,1139514621251829917),(1279,69823015346224),(1285,7584096348),(1289,567041827846159105529970335794),(1290,8855464076159572877366),(1291,68723168157716),(1294,68723637919776),(1295,633901471333153050184327495884),(1296,572025877857533981),(1298,1148555905367113890),(1299,68723033899040),(1302,30240126844950),(1303,7584096273),(1304,55531511914516),(1305,1153060608063275196),(1306,572025878663045173),(1311,1026920776303419446),(1315,6510313489),(1317,67623992074260),(1318,75566940623001156505264275),(1319,508963939007643716),(1321,563000536661000252),(1322,508962288934977606),(1327,6493974575108024533128),(1330,8560329651539981877303),(1335,6715317457704702353462),(1336,9002984002601855197205),(1337,8560320698775009263749),(1340,8117526762517664342163),(1341,6715263423303052083232),(1343,563000534983155732),(1344,9408695262138332397718),(1345,119688268305299409180672066),(1347,2039860),(1358,9445818464106941358256),(1360,8892267488468502978696),(1367,136349576364152),(1368,314470321470415540720478142508),(1373,563017031214735420),(1375,68723436593188),(1376,6912925718),(1377,626464157218722869561577939092),(1379,8855473099851636269140),(1380,56630687973398),(1387,508963937061052424),(1389,56631627538470),(1390,42540427933790804778689814218214670496),(1391,1080963974248079414),(1395,544997684566949905),(1401,29140279623709),(1403,47832447107091),(1405,508963937866588197),(1408,74357830281905344559308966),(1410,8855464076159304409142),(1411,1144039658134380649),(1412,1026920778719633462),(1413,1026937271394050132),(1417,4169432579003291901989),(1421,68725986533393),(1422,508963939007627272),(1423,382843355748802580),(1424,76473450434695300312703060),(1428,968371786755506323),(1431,47832917008403),(1432,53332421550148),(1433,53332421550112),(1438,131956697145449),(1439,69822679752751),(1441,1144034165945630846),(1445,9408884439712303276198),(1447,8389361723),(1448,69827176046639),(1449,6912925747),(1451,307042983687519092713074475052),(1454,68725651120160),(1455,131951059804241),(1456,468430992672219143),(1463,468429892825489444),(1464,901257829432703996034072281156),(1465,1040491),(1466,1040443),(1468,468430992873545735),(1469,1148557009039925461),(1471,981897982155816976),(1472,69827377455136),(1473,37782953708079925550268453),(1474,4612172464368527114300),(1475,468427692124020744),(1481,58830852235332),(1482,68725181423645),(1486,2271899778577775274351287710793772),(1487,819740898182479925),(1488,69822209974304),(1489,981902380337037398),(1491,314468809833471633322032873516),(1492,626471413061253001856599474333),(1494,73752887684684622807072900),(1495,508963937866604583),(1496,604180029024783576819063898120),(1498,118211728097364),(1500,69822679760918),(1502,794641),(1503,9297978721614351212598),(1508,66498484090639526938181777),(1514,6510207008),(1515,563007134804754509),(1517,8255234135),(1519,69822679785494),(1522,56628540227631),(1534,76473782561672966145056988),(1536,9335065929974743072916),(1539,4612194982366663966780),(1542,1067410293070250052),(1549,62870636653085369849487496),(1552,1000287592003346619396503273478),(1555,69827377668125),(1557,508963939007438885),(1560,307042983687519092713074475045),(1563,55531042127892),(1565,68725987041312),(1566,10256777048639016419346),(1569,1148550411634647206),(1577,86321663098964),(1578,72845344589573134576918664),(1579,66498483964537087903039633),(1580,544991085618315332),(1586,29140413816852),(1588,46732935602205),(1592,9335178530960543547549),(1594,119311306784854),(1595,9335065929974743187604),(1596,53330475188253),(1598,9076770979996205965462),(1600,77380587539282836839481501),(1601,69823015346208),(1602,9002984002601856114836),(1604,68723033915428),(1611,9335137996365948010660),(1613,81917643235378),(1618,29140078297108),(1619,15089819494550180372486),(1620,563003285440069692),(1621,131956831363177),(1623,972863841108033671),(1624,572025878662783005),(1627,563000534513369133),(1629,391858251249369095),(1637,1116979029250982008),(1638,30830043577577798159613956),(1640,8892344050210917433480),(1647,9003096605238333579460),(1649,14831853648),(1650,1134986279256858705),(1654,136354543009912),(1656,32038674285319895036256262),(1661,508967238012510256),(1666,1008926177124515936),(1669,8389402653),(1683,17114431584),(1684,9076870068535266394247),(1686,140204377211000),(1687,10134519862),(1692,1819512527802261548),(1693,5838921747),(1697,68723637919792),(1698,454910295165779973),(1699,262474118187664802384907116550),(1700,1842030525804879918),(1707,14610298722576773791788),(1709,9408924972660920434886),(1710,69827377856572),(1712,981897982156128310),(1713,60480119693399),(1719,69827176489039),(1720,1002768005627685544232784904196),(1721,6912958551),(1725,391858251249393671),(1726,62126568210477),(1733,32040297616812779986280454),(1734,9003096601389706879145),(1735,1819524075560099884),(1738,140200551743650),(1741,68726725247029),(1744,247607957420766206619247853574),(1745,1819512527668027438),(1747,563000534983155748),(1748,16912449590),(1751,468430992873914404),(1752,69827176136751),(1754,1499188),(1756,10804756496),(1762,52896740328292604724740232),(1763,6494042131851214160008),(1770,15033172022),(1771,572019282331631663),(1774,9445872513899338244253),(1781,4686035998007800537143),(1788,4058752127208773836847),(1789,2292169807571370293487072987627524),(1796,4612194982366664106037),(1797,563009331076177940),(1798,68726724927508),(1800,572025879736918069),(1802,572019281996062807),(1803,9408915964910768808070),(1804,1130507972356915350),(1805,1117024664285020265),(1807,139648111247486),(1808,563005485268770869),(1810,3837386691973973835783),(1811,277331515939669825596911108140),(1813,136354542370936),(1817,62128917037073),(1818,10773348928149528936452),(1820,8855464099249048592480),(1823,66527366406229),(1824,66527232188501),(1825,9335151509363719110844),(1830,1107989974220161190),(1834,1842034377115516977),(1846,3099179116718851145732),(1848,76472675441733133644497041),(1851,7584096285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506472 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x396408865301c9 0x146c3bc8623092a 0x30a07acb310c6e 0x188c07240c383f6) (w 0x147c6d7807916de 0x62417480f50186 0x21142dd8b310196 0x21040cb844f106e)) (q (w 0x2c41d805f0072 0x13c442780850d42 0x2c0cb851e8187 0xe4420855d0a12) (w 0x30c42580131086 0x1224323804081cb 0x18dc2cc86bd0d72 0x2c41d819705d2))) (q (q (w 0x194402f88490dc2 0xe4420855d010a 0x30c42580131086 0x1060c084f1109e) (w 0x1e2c5f280670df9 0x13ea0b5c2590b62 0x20d40b5849507e6 0x2c41d8845054a)) (q (w 0x213c00988430d42 0x39402081850c6e 0x17c042800b1076 0x210c01c88410aba) (w 0x213c061884b0026 0x1354150404189e2 0x16ec2ae866680bf 0x112042c0391082)))) (q (q (q (w 0x106c5ab40418082 0x11658f843d05a2 0x106c21a82e516ad 0x18bc23e8b568187) (w 0x9cc06184391706 0x1160fd804504ea 0x1a72061c0410209 0x20fc06b884b0b76)) (q (w 0xe4020863f0186 0x2e5454340418016 0x128c01b800d1096 0x1f4c005883b013e) (w 0x177441e40378082 0x59402f40c3806e 0x30c613884d08d6 0x1043e9800b1076))) (q (q (w 0x2d5a02fc037107a 0x1e459881fb02fe 0x1de428083e907e6 0x210441b8197010a) (w 0x2c41d84990072 0xe602087d302ae 0xe441f40858bfa 0x20fa01cc5fd00be)) (q (w 0x2884427405f810a 0x1b9436f884d0036 0x1043e9800b1076 0xaba005c05f0072) (w 0x2e00588490082 0x2c41f8037010d 0x6e1e988ea8017 0x23f201bc3ed0651))))) (q (q (q (q (w 0x139448d82071c2a 0x148c47884f71226 0xe615387190556 0xe601c82ab0ed1) (w 0x300401080b703b9 0xcd419d83db1166 0x11c432289a68083 0xb0445980d918e2)) (q (w 0x319413c847f0fbe 0x74a02fc599119a 0x1b9411c845d0afe 0x31dc22688ad0852) (w 0x19e425d847116f6 0x1d0c1798790810b 0x67c04288b30136 0x17c05b89e904ea))) (q (q (w 0xb8c2cc8181030e 0x1dbc02084511b5e 0x14299850917ca 0xa9c12c83ab050e) (w 0xe446686650ad2 0x124028886e80bf 0x21e4fc811e810b 0x21466682f70f21)) (q (w 0x140cc80bb010e 0x1c9c35f4085850e 0x362a043c2c104ea 0x1a3410980c382aa) (w 0x18bc46b88ad05f2 0xa1c2cc851116f6 0x333206bc8cd04b2 0xbe46eb80e582aa)))) (q (q (q (w 0x2dec5fe88d711a2 0x196c25d8287000a 0xbe410980e4820b 0x2e8c27088d7115a) (w 0xa1c00281050776 0x1c054829e820b 0x61c082416b84b2 0x21c4f780d702d6)) (q (w 0x10a4213845d0526 0x300463b8645082e 0x22cc25d865b08e2 0x23341d580b7010a) (w 0x21612c85690082 0x3640bb81ab0371 0x21e0b484c308e2 0x1dfc468810f0b59))) (q (q (w 0x1b8c25486e50db2 0x106c28d8599075a 0x22cc61b843f0c52 0x1f7c16082c3010e) (w 0x1040428c6504f2 0x9641d586a109ee 0xe43328569054e 0x2b22020c05f119a)) (q (w 0x140da828d0842 0x180c122405f850e 0x6dc736874f02a6 0x128418e831b165e) (w 0x7241ad89fb00be 0x216143800517ca 0x55408886ff0861 0x61c042816b05aa)))))) (q (q (q (q (q (w 0x1449889ef0f0a 0x15a412c83ab050e 0xfc35081e5001e 0x13dc2728206810f) (w 0x16b45908ac681af 0x35c13389fb09ca 0x21c16082cf0e66 0x1994020803f001e)) (q (w 0xe600582a70072 0x2a020c9b30015 0x35e44080878546 0x2672020c2870081) (w 0xbfc02b410585e2 0x43e6f5809e80af 0x5fe19285d90799 0x2a0c4c1910015))) (q (q (w 0x646286865f1b1a 0x1ab20cbc57b0015 0x13d46d341b394e2 0x6d61688b4f14fe) (w 0x2ca20d7c1af0015 0x2efc43841b98246 0x279417b81b4837b 0x21c20dac259196e)) (q (w 0xfc46b41c594de 0x385c2a841dd918a 0x3443941fd8a9a 0x2a102c87510e2) (w 0xfc3df407780ee 0x23c6e242138f7a 0x9541128e4c8433 0x226430e857b04a2)))) (q (q (q (w 0x17342718ba30812 0x1a5c36486c505e2 0x19f441586830d2a 0x235c2da880d018e) (w 0xb82110c6e5031a 0x8e430e80bf0bde 0x7dc3ef84030642 0x1b942da880d0986)) (q (w 0x25ec43940bf8582 0x31c34182218442 0x63446b88b3017e 0xc4c00540bf8dca) (w 0x88446b40bf817e 0x1b940638683031a 0x24d407f82e0831b 0x1f7c20181530f7e))) (q (q (w 0x122426184bf03ee 0x2fc0d588b3031a 0x2fe0b282c1101a 0x1ee40fb88310015) (w 0x2fe37280bf10da 0x21ca07fc5770015 0x6ae01c818d8b7a 0x2d445d041f7817e)) (q (w 0x1dac1c68103058e 0x1a140ac83f91876 0x1be037800a8207 0x2a0d8c1b10015) (w 0x27cc46241938326 0x8864e582e511ea 0x9920d6c1ad0015 0x89655086611836))))) (q (q (q (q (w 0x236447a810f10ed 0x90e155800a821f 0x94648d80970685 0x2e0a0d9c1b31261) (w 0x160c4f24255886a 0x1b4c10f8a9c84af 0x12041df8ba2843f 0x76e01781da84bb)) (q (w 0x23f2130c93702aa 0x2012131c5610ad6 0x3c3ad4265869a 0x30840be426f90e6) (w 0x1dac4cd8735194e 0xde4025887d1026 0x85c2458495163a 0xfec30782410c12))) (q (q (w 0x266c39a817c842f 0x5f624584951026 0x27f4064806b0461 0x59c0a5813f0276) (w 0xcf4005414b8106 0x23404e814f024a 0x20c07d816700d6 0x13a42778d610296)) (q (w 0x864156409d8ffa 0x5e4038846d05d2 0x1c607d81670a2e 0x4ec03881230f51) (w 0x1ff404e80c91ce2 0x13bc6b0808302ce 0x3643ad807189d2 0x9bc2398880813b)))) (q (q (q (w 0x27465780710eb6 0x51c01a406b80d6 0x111411b87a9069a 0x2204239871d02e2) (w 0x1d6c137865b01b2 0x1ac0b387fd10e6 0x12dc6b0403580e2 0x5541d9406b8996)) (q (w 0x23462940718f22 0x326264874c813b 0xcb20a3c57b0fb1 0x74c005414b8022) (w 0x5c60cb842e829f 0x16920bcc57d0015 0xe0c01241d388fe 0x119c03d808913ae))) (q (q (w 0x1e8432d80110296 0x8c612188888433 0xe5c10c87a7001e 0x1e840088391073a) (w 0x1e9c00788a88433 0x52c10c82bd0da2 0x86600883310f42 0xccc21781470015)) (q (w 0x51c3cc42378296 0xccc21785690016 0x8dc3d041478296 0x1ea417c8454846f) (w 0x3e4151837f0096 0x41c39580451016 0x20e458f851103f6 0x32c598809f01ea))))))) (q (q (q (q (q (q (w 0x1e6419d801d0f0e 0x1e7c191800b046e 0x32e3d081470432 0x2dc418e82750879) (w 0x2d5c3c78d390a42 0x2cc40678bd50ed6 0x3d612c83ab0676 0x86433d80cb100d)) (q (w 0xe5c1c8839d0f42 0x137433d40cb8022 0x441cb8391073a 0x1e8406587db0432) (w 0x16642d287aa81f3 0x31c33f86730f32 0x39c26184610c76 0x2246348bdf004a))) (q (q (w 0x1b9407c87a308d6 0xcbc21780cb0fb6 0x86433d879f0662 0xe5c1c887a1073a) (w 0xe441ce82310022 0x2a1c044c011072e 0x3e604f81e48197 0xe1a058c4dd0161)) (q (w 0x38425641078b1e 0x2861c780a081c3 0xc120f2c6591031 0x162471341fb8ce2) (w 0x8de145809e8463 0x2e72120c5690ef1 0x19b40fe42718b12 0x9ce3428db083fb)))) (q (q (q (w 0xdca0bfc36102fd 0x162423f42838b42 0xa2e09a898a850b 0x2a126c24d0015) (w 0x63c005424f849e 0xa4e2b9800a831f 0x2a129c2530015 0x91c00542498492)) (q (w 0x73e0e7800a848f 0x2a0e1c1c30015 0x1cc005407580ea 0x1b6036800a80e7) (w 0x2a0e8c1d10015 0x71c0054195832a 0x72e0e5800a838f 0x2a0e0c1c10015))) (q (q (w 0x2e4c3e3400b854e 0xe7426f867a852b 0x8640088391072e 0x2246da429d8f42) (w 0x188c4018294853f 0x25ec4958b750d96 0xa7c3d482f90676 0x341427887a31662)) (q (w 0xc8c19d8147053a 0xe441cb839d0cf6 0x1e7c3cc87a10022 0x32e06588a90432) (w 0x32c2da81970a4d 0xc0c217814b0666 0x14b2044c7a10112 0x1634065c42d0326))))) (q (q (q (q (w 0x51e04483330296 0x8662cc81810d3d 0x1e7c32f80df0a5a 0x2241cb839d028e) (w 0xccc0a581710196 0x32c26f87da8197 0x51e0d785508197 0xcec26f8b871a09)) (q (w 0x15a41cb839d0722 0x11120b8c0cb0f32 0x2c6c0128c5319c6 0x1e7c26f8d0507fa) (w 0xe44044814b02e2 0x2e1a0b8c397073a 0x11ac3cf8d050676 0xe741c8817108ce))) (q (q (w 0x32c3cc8569072e 0x176c089417180ca 0x65c32f852c8227 0x5c404287a6852b) (w 0x67c0a780770f62 0xeac4f7818713d2 0x14242ad89310ede 0xc8c21982950f32)) (q (w 0x44199814b0f0e 0x96404482d1085e 0x22a404387a90016 0xb8c02241718486) (w 0xcec0bd85090aa6 0x1e9c06589ef0f32 0xb4400e83230686 0x1e7c2b182590112)))) (q (q (q (w 0x90c3d488a902e2 0x7600880870016 0x1dc22983e70449 0x36d43d4812d1b72) (w 0x1d0a022ca4716fe 0x2a424f86f90596 0x24c40c3818503b6 0xb44044417193de)) (q (w 0x266c0f182e2844b 0x97c3d3868708ce 0x1e1c1918ac90c5e 0x2242b1850917ae) (w 0xb9424f8e6c84bf 0x5c412f429d8156 0x2dc0c287870646 0x24c44f78187053a))) (q (q (w 0x158c28482590ede 0x37e20b8c0890866 0x1ea411281710e4a 0x14243ed8563010e) (w 0x134402287a684bf 0x97c06982bf057a 0xcc4350814b085e 0x158c1cb839d0722)) (q (w 0x149a022c7db0112 0x197c0cb82950432 0x224199814b085e 0x1146ad87aa81a7) (w 0x8661978333085e 0x52c3188ce30895 0x152c2e686c484bf 0xcbc198833304be)))))) (q (q (q (q (q (w 0x7212fc0890d0a 0x17ec0f08249033a 0x763d58397085e 0x97c00e86eb143d) (w 0x1e8c58d802501b2 0x19e4350842f0432 0x104c06987990112 0xff41cb84f70722)) (q (w 0x21c3d4401d8f62 0x44c1128171033b 0x142402287a30d0a 0x15a404484f70f56) (w 0x1882022c0d30f32 0x97c1f380a5041a 0x32c401280d902ce 0x743d1825300ee))) (q (q (w 0x10bc02280ff0432 0x34c3cc86790d42 0x2d0a00ec08909ee 0x67404482d709ca) (w 0x743ed8021004a 0xe441ce83970296 0x172a00ec00b0022 0x28c2012c7db09be)) (q (w 0x125c03c8ca904ea 0x32c3cc85690676 0x39043d340458112 0x1e7c0058011008a) (w 0x19d40a34079803a 0x24243d182370f52 0x1e43cc85630f56 0x1143d383430aae)))) (q (q (q (w 0x1e7c1998089092e 0x44197800b003a 0xe741cb8025085e 0x7600e80110722) (w 0x7600e82431151 0x7ba012cb5101f9 0x62a022c24f0492 0x1bf4077872d0006)) (q (w 0x368c16182cd0e02 0xa440d2827904f6 0x1e612c828f0f22 0x2262db83490a55) (w 0x1924297856111a1 0x4c23788cb0886 0x197c1a484b911a6 0x32e21283648027))) (q (q (w 0x15ac465879511a1 0x32c1c780130ac6 0x4e25c83490cbe 0x197c28682930a51) (w 0x34e1668d7c8197 0x17044fb81891751 0x38e460340fd8cb2 0x72089c8d911c2)) (q (w 0x2d2078c0f701e2 0x292c06e40b58252 0x37632b8abb016e 0x4a649880b70cad) (w 0xa4c286819514e5 0x52e63287e0828f 0x5c60c0879d0325 0x27a0c9c25318a9))))) (q (q (q (q (w 0x3640a5419d92fa 0x25f443a414b816e 0x193c4728087034b 0x83612188e3089e) (w 0x2cbc5f282571b41 0xbdc12c81550636 0x2c1688dd50433 0x193c47288dd111e)) (q (w 0x89612188e3089e 0xc601980311319 0x236211bc2c90ee9 0x158c2b488db1886) (w 0x834473824311c6 0x7f431a8bac84af 0x97e00e84291886 0xdec3af81e3068d))) (q (q (w 0x7241ad870306fa 0x74053825f11b6 0x19403780750236 0x834473888f029e) (w 0x22d412c814b05a2 0xbc0c082570686 0x21d40058547142e 0x113c32788e5010e)) (q (w 0x21208dc24311c6 0x236446d87850756 0xbc08d819701fe 0xb4412c8547142e) (w 0x21c43a88dd0016 0xd0c227864f11ca 0x46e12188e304ae 0x236a02fc28900bd)))) (q (q (q (w 0x65c07f88d915b6 0xf142db8d048297 0x1b6c2758a830a56 0x56c3f081db0132) (w 0x122439481510262 0x1bdc0db81f1044e 0x3ac46c8531036a 0x28b43c280b7005e)) (q (w 0xb4412c8547142e 0x2bdc0a5800b0382 0x21c43a811b033e 0x83447388dd111e) (w 0x90c471864f11ca 0x10646bd4099889e 0x1c5469d80c50dfe 0x237444781851a72))) (q (q (w 0x193c4728547005e 0x46e12188e3089e 0x23646218e3f11b5 0x96413c831b0236) (w 0x8e4513815305a2 0x239404388750f82 0x90c471844f0c9e 0x26412981c30016)) (q (w 0x349a0a5c20d11ce 0x23640a588b50112 0x96413c831b0236 0xb44513887502a6) (w 0x2c04381cb039e 0x26411c82530f82 0x193c472820d11ce 0x226227824311c6)))))))) (q (q (q (q (q (q (q (w 0x2afc2a381df1a85 0xa0204cc69f0b46 0xd4c46d81af0526 0x23941a18283131e) (w 0x113c12188e30c9e 0x181404488e10c02 0x168c1e7875f0132 0x1a7c55f88750c56)) (q (w 0x83446e85471912 0x239404488e1044a 0x90c471844f0c9e 0x14dc0aa80e28133) (w 0x285c017818b0e5a 0x223c0f98dd504b2 0x193c47282d111ba 0x26412188e3089e))) (q (q (w 0x20c69340e391b2 0x168c15c8ae70f82 0x4c43f086ed03e2 0x2dc01787390912) (w 0x239c46e8259142e 0x2641688225041a 0x2244708d4311b2 0x23940718a2702a2)) (q (w 0x113c12188e30c9e 0x362a04cc00b1baa 0xa643c2839f010a 0x18940198cbb0016) (w 0x2aec39f81130c4e 0x143c11288dd111e 0x166c2b287c50686 0x239404488e10132)))) (q (q (q (w 0x90c471844f0c9e 0xcc168800a8067 0x238c227864f11ca 0x49a019cdd50486) (w 0x61428e408585f6 0xb8c61840898b52 0x26628485a51b5e 0x38e07f81ad1601)) (q (w 0x6400f80230039 0x325c0b785488033 0xaec32180450a4e 0x16d40088995018e) (w 0x1862011c1970cb2 0x38c1248507181a 0x2262063c0ff0bd2 0x80c47d41138ade))) (q (q (w 0x187208dc5e50ba2 0x14a2093c4090b7e 0x4c632c85c30312 0x52e03780750039) (w 0x13c40adc08704dd 0x69c0d0887682df 0x21c4441887f037a 0x26c40b78135010e)) (q (w 0x68446441899baa 0x62e1a184971c42 0x2a0d3c033118d 0xd0c43941898312) (w 0x39541c641b590e2 0x1e429c8a54836f 0xc6418a8cfb13ca 0x70e12c8be507f6))))) (q (q (q (q (w 0x74a09cc4370271 0x142419d819905c6 0x9645f281cb80f2 0x314c45041cf8f22) (w 0x125c0cd41d38192 0x4041bf419b9c42 0x10fc21e802b0836 0x140608031131a)) (q (w 0x2c4c2d54101850e 0x2ec07382f3062e 0x27bc49881bb0f22 0x5640e18c9b0426) (w 0x277408083fb02a2 0xe5446588d10922 0x1433c83430316 0x32ac1628259050e))) (q (q (w 0xfec5de84528203 0x40445c88bf1166 0x13c423b81a71956 0x40600581890cf2) (w 0x21da04ccb310131 0x6f444181a11c42 0x62e24b84fc8313 0x1f5c3db806b0069)) (q (w 0x4d4043818880d7 0x5be0b7800b1362 0x620c4c087115d 0x65c17641a198aa) (w 0xcec04c41c38dae 0x13c446588c9019e 0x4d42fe86a10386 0x7cc38640998686)))) (q (q (q (w 0xd0c4f789310642 0x5f65ea817c8407 0x13cc12980770341 0x36e467281a189d6) (w 0xb340be8501148e 0x1fbc07a8be50406 0x31a40c5890b11fe 0x2c09a85fd04b2)) (q (w 0x2660b781010132 0x12dc07ac4f30031 0x355a0bec8c91136 0xb8c14281cf0136) (w 0xeac28485a50ede 0x31540be833b0332 0x1efc5f2825300ee 0x13c446588cd0e66))) (q (q (w 0x5441a181350202 0x96404c815702b2 0x1f2a04dc00b02de 0xd0c0cd87ef0342) (w 0x62e083890a82fb 0x5440b7810102fa 0x26c04c815702b2 0x75400c40998016)) (q (w 0x377425b8c9705e2 0x24c449081810f22 0x1a4c2ab8c6913de 0xb0444d86d7007e) (w 0xfe00588470602 0xfc45e858d0015 0x5bc04c8557108e 0x11ec1cd403f8202)))))) (q (q (q (q (q (w 0xbcc0998c208133 0x2644cd876b0802 0x26e27e82590756 0x26a0b7c5f709f9) (w 0x2f54056850904d6 0x2f940e486a10386 0x74a04dc56304b2 0x28c4fe8091011a)) (q (w 0x94c03b83e71542 0x55c3de84530fba 0x56c04d815102b2 0x158c44388bb1012) (w 0x3ca04dc00b1166 0x150461d827f04e2 0xd6c113851917aa 0x17b450b40ad8ac6))) (q (q (w 0x55c04388710a8e 0x158c44388bb015a 0x22cc04d88c30016 0x4042fe86c309e2) (w 0x16aa01fc03f1172 0xbcc69c86ed1ae2 0xd0c27888c68137 0xfc45a88db0ac6)) (q (w 0x1b646ee80b0807f 0x139401f40ad8d26 0x3ce0438204807f 0xe2080c0910031) (w 0xa44c640bf817e 0xa60188b1d0056 0xae710858d10ed 0x56e11b82311c19)))) (q (q (q (w 0x5be3ee815702dd 0x8dc13c814503bd 0xbc12c82fc828b 0x179a0beca170a8e) (w 0x1d4a0d0ca53066a 0x5bc46141c382ae 0x58410b824082df 0x83c1da841082c3)) (q (w 0x74e04080a507b2 0xfec19d816106fd 0x2b7c0da41618052 0x7562f980fc836b) (w 0x13ac1b781490116 0x27c24887df09e6 0x31a433680110b1a 0xfc149850d036a))) (q (q (w 0x58446441df89e2 0x2cf400d834311a2 0x69c0da800503be 0x14c200dc08709e2) (w 0x137400d416182aa 0x80e12a8a5283bf 0x1bb40b0420d970a 0xec15c81f102c3)) (q (w 0x5a424481750a56 0xd1464d81a10176 0x151c1688a170302 0x143c14980ad0922) (w 0x344668005007e 0x6d463485b304b2 0x124201dc1df0036 0xec46480391c12))))) (q (q (q (q (w 0x77c0da88d10ad6 0x6e043801b001a 0x294a01cc1e51135 0x1a8443a8a3f037a) (w 0xcec2b4820c8077 0x285c083819b11b2 0x2b616882590a8e 0x22a01dc0870075)) (q (w 0x1864203825d1052 0x2ef43df82530c3e 0x232419d8569018e 0x231c36b81f50072) (w 0x1794336809f0922 0x163201cc03f01fe 0xfc01d80c781fe 0x1bb201dc03905a2))) (q (q (w 0x15a414b8da1196e 0x3041a184191976 0xa1c12c85470176 0xec09a8393015a) (w 0xb440d38497018e 0x13c400d803f0072 0x2c412781268073 0x6bc2a6864303f6)) (q (w 0x1b7c07f85e50cda 0x15a4101817a8077 0x285c09588c90676 0x2fc24882d10a8e) (w 0x21cc12c84dd001a 0xe426e800d0076 0x6e008803f0036 0x1401483fb1bf5)))) (q (q (q (w 0x6c0054039850e 0xdb40d8805c8037 0x6c3618bb48077 0x98429b870e80bb) (w 0x5ac056c02f018a 0x3240ea81488177 0x19b427984eb0116 0x2fe00882930a1a)) (q (w 0x70c24e8bd503b1 0x2fc3ee40c182ae 0xfc04388710182 0x221c45a88bf00ba) (w 0x279205fc01b1176 0x34ec01c86ff1a72 0x2fc45b83ab08ae 0x221c45d856b0052))) (q (q (w 0x14cc043887104b2 0x22d445988bf007e 0x21c205fc01b00ba 0x5bc096808702fa) (w 0x17445980bf0922 0x12d205fc01b116a 0x13ac4f2824f033e 0x7d41788d9509e6)) (q (w 0x3fc2f2866d0dae 0x32616d817c818f 0xfc00880c71186 0x17445980bf116a) (w 0x139400d808710e2 0x59c5e4401b8016 0x2fe023828a80bb 0x1b7c26b81130031))))))) (q (q (q (q (q (q (w 0xb0429240c78bca 0x110c05b83bb1262 0x44e32d84c5190a 0x49e50b82610a8d) (w 0x1b60368073085d 0x220c50a87d110ed 0x342c05d8a1680e7 0x1c5c3af41498a8e)) (q (w 0x17606c805c82df 0x31520bac0db0039 0x1ec3f0417b82ce 0x5f616882cf11ca) (w 0x68646283950fe1 0x277445f83950fd5 0x13a42778018836b 0x756043887e8387))) (q (q (w 0x91c12689fd0059 0x20c0b380a5122a 0x2d7c244849700ee 0x22fc27f84fd07ce) (w 0x6d400881c313ba 0x2442748018805b 0x59c129817b0146 0xf9c1fe87cd00ee)) (q (w 0x24601684f109fe 0x2e9a038c2f900e1 0xdea052c76b03ce 0xd7c71241b58092) (w 0x9dc313862b101e 0xc84653843703e6 0x13f405282cd194a 0xfa43b5879b071a)))) (q (q (q (w 0x25240678b3309fe 0xb42fe84f1014b 0x92067c091026a 0x289c1138b810206) (w 0x2a471a40258d0a 0x40405141c38df2 0x2a84738410182f6 0x17f4012809d1186)) (q (w 0x1dc0b380a31176 0x12243de801104a6 0x13f41f383fd07d2 0x4d404880cf09fe) (w 0x57c0804025805a 0x27603b82530123 0x26ba067c4f10341 0x2940674101872a))) (q (q (w 0xb42fe84f1026a 0x21c0e2402d804a 0x13f43ee82cf06c6 0x9401684f1118a) (w 0x2442038018804b 0x1af2016c25318aa 0x24616083190716 0x122404881391261)) (q (w 0x1bbc1fd802909f6 0x2474274802d122e 0x1dc04388850336 0x113c33c81590f9a) (w 0x243c09a815109ee 0xd43db409189e2 0x28d40ac80871106 0x351c49840358912))))) (q (q (q (q (w 0x1b2c3c881cf0e4a 0x1e744fc82f9009a 0x2965ba82591772 0x13c42278949006a) (w 0x220c277806a806b 0x1c4043806b825a 0xd43958159089e 0x940488b73146a)) (q (w 0xbfc39286ca806b 0x10fc01886f680e3 0x55461e87910e36 0x5e00b8259026a) (w 0x22fc4d280d31b15 0x13403b84e9005a 0x2ee44fc82f90f7a 0x96445d815102b2))) (q (q (w 0x13c4462807100ce 0x5cc28983668063 0x1cf4317827b0eca 0x6a405780a90e76) (w 0x1a344b885cf0072 0x21c2026cbaf04b2 0xd401280870062 0x1b144ad86ca8063)) (q (w 0xc40ab89ae806b 0x1f9c0524091804a 0x13c422781570342 0x2460488031004a) (w 0xc404881570fb9 0x3f400c4025804a 0xf5c28684e901c6 0x2b7c45781bd0ce6)))) (q (q (q (w 0x4424485571612 0xc627e8025010e 0x564043802b00d5 0xae01880250aae) (w 0x16d409880e31751 0x2ea2018c1e50cb2 0xac080406b8262 0x1434018891c8057)) (q (w 0x17ac583819b0ce6 0x13c4227890f012e 0x4401580250aae 0x28cc33984588063) (w 0x19e43778cab125a 0x325a048c55709e2 0x22f432c85b51c86 0xc7a052c557108e))) (q (q (w 0x362c59f821d006a 0xb0c04880a50a66 0x24c40c081f90582 0x5c3c8879d0912) (w 0xbe451a89f902aa 0x13dc227803116e6 0x33c018c02b004a 0x1fbc0b88306806b)) (q (w 0x28d410481bf1242 0xc4227803518d2 0x1aa015c0250056 0x230c4a281e50cb2) (w 0x25f4008850d117e 0x143407184f1118a 0xc645c8673117e 0xc1c0c082cf13dd)))))) (q (q (q (q (q (w 0xc43ee8cb11186 0x22fc45c808710e2 0x2c2c2b585630ad2 0x942ab802b118a) (w 0x175c6a4402589e2 0x204c0db86cb0636 0xae24a848b0df6 0x246a018c4f1137d)) (q (w 0xc6018803589e2 0x2202015c0670055 0x1401580678d9e 0x1417c8066800b) (w 0x160438031058a 0x1600282431225 0x13a015c15f0059 0xbe41f7403182f2))) (q (q (w 0x1fc5ea899a809f 0xc7a033c931059a 0x52c01687c90476 0x2460ae80ef014e) (w 0x3fc2da850d00d5 0x13a4048406b8022 0xa4417c844f0286 0x204c39182f904b2)) (q (w 0x229c4838067009e 0x122c24a80050062 0x320c13a879c809f 0xb2027c44f009e) (w 0x5643e4807709d2 0xc4027802d82a2 0xc44408035000a 0x1f22002c087000a)))) (q (q (q (w 0xc61f383fd013a 0xb4274804f89fe 0x42c70c8ddc80cf 0x24627488811112) (w 0x1bec4098d491906 0x1bbc48988a7120e 0x24204ec4f70d86 0xda4119809d05f2)) (q (w 0x32040d685510a9a 0x122401a86c30dde 0x386c286855709ee 0x244c00282630ce6) (w 0x1bba048c01100ce 0x143464080fd07ee 0x1dc1db409d8022 0xda411482350f92))) (q (q (w 0x15442a6815102b2 0x27410881ad0122 0x386c131850d0ce6 0x142ab84f70912) (w 0x1612180671226 0x2302033c60707ed 0x244a002c00500f6 0x90c002409193ba)) (q (w 0xb3c49880d6800b 0x10942338447016e 0x126446087210fda 0x90c00284890fda) (w 0x111c31888a4800b 0x31d406c80fb02ba 0x7204ec425089e 0x13a407086390372))))) (q (q (q (q (w 0x3ec21d844718fa 0x10942278c7501b2 0x1fb4244809d0ce6 0x246424b88c1093e) (w 0x74a002c243000a 0x48c036801d007a 0x57c738813f03ae 0x20412682eb03c2)) (q (w 0x1dc0c9403d8022 0x20626f88e280db 0x371a002c0050486 0x142c462409d848e) (w 0x135426d85d2814b 0x86c5d78222819f 0x31a446040e185fe 0x40600881ee81fb))) (q (q (w 0x27f2085c0111449 0x44197412d8022 0x4fe0088ac28273 0x1120a1c0111ce1) (w 0x4408d40458022 0x33e25d80ce8023 0xfec0ab80050a01 0x46e3f6891311c6)) (q (w 0x244a0afc2cf06c5 0x35c47e80350d66 0x46e26f811a82cf 0x96405c80bd03d9) (w 0x19c1b1891a817b 0x19e3f682cf0236 0xd60ab85970069 0x1fb401a80671231)))) (q (q (q (w 0x35c04087ed01fa 0x13a40188500806b 0x1601a8005005a 0x59a016ca351231) (w 0xc626f88e3000a 0x1552033c1b10305 0xdbc09685f91466 0x6c403180950126)) (q (w 0x19cc08a8ccb06da 0x4b43aa810080c7 0x63c0e94081813a 0x274040812d049a) (w 0x315c444409380fa 0x22a409184ef06de 0x38cc3e4803b0126 0x238c043888105f2))) (q (q (w 0x38ca049c4e91226 0x21c3e4888105f2 0x18c049409580ee 0xd40ae86ef0062) (w 0x238c489891b012a 0x238c23388c1005a 0xec3e4402d9236 0x220466582f91c66)) (q (w 0x57404a8041023a 0xc401a891b005a 0x3ec27888e31226 0xb400288e2805b) (w 0xbe43c8400589be 0x161218004805b 0x34b2018c5990195 0x6bc32540358c0e))))))))) (q (q (q (q (q (q (q (q (w 0x272c25386aa8077 0x61c1ba40418d0a 0x16c4ec4063830a 0x24e243814280b7) (w 0xeda02ec42300b9 0x1dc12380a307aa 0x3640a1808f02c6 0x1f240af87ed0992)) (q (w 0x1da448d82f91c66 0x13dc48980051232 0x1e242b68378811f 0xd4c4fc81a90e7a) (w 0x65c1bb88fd0a9e 0x112c19a83510a1e 0x8ac03e83e7084e 0x274550802b0622))) (q (q (w 0x1dc04981e90422 0x1f24129814300da 0x27c3908287177a 0x3ac073808f0bfa) (w 0x1da406c84c917be 0x57c3f6815d1232 0x246c00288d309ee 0x1b606b891b12fa)) (q (w 0x23403ec0cd02e9 0xd4c082805a811b 0xd4685891880b7 0x23040368e771226) (w 0xd600288d30242 0x36469680830101 0x5743b484c9007a 0x80452f403d80ee)))) (q (q (q (w 0x131c02e813b0572 0x176041815d01b2 0x13cc02e80431181 0x1dc01e89191a5a) (w 0x1b404881590f92 0xd43f684f7000a 0x1dc015403d9226 0x1b4275804e8087)) (q (w 0x13e01e80350fda 0x1b4040c4eb0085 0x1f2401e80350fda 0x105201ac04f02b2) (w 0x14143d78713080a 0x25f448c403d8976 0x11c40b284d9007a 0x23f201ec03511c6))) (q (q (w 0xf43748207111a 0x234c489819d1182 0x246c17c8035000a 0x1394471403d9102) (w 0x38aa01ec03d006a 0x6ea027c8c1033a 0x94c03b8cd1011a 0x534036c16508e2)) (q (w 0x1f24129807719a2 0x139448d859702a6 0xf444085231232 0x33b201ec03511c6) (w 0x10a42dc408381a2 0x2abc34d814b08ea 0xd447184710106 0x13c01e87ed01b2))))) (q (q (q (q (w 0x1401a88e311a6 0x111a002c0871102 0x3ac1254015802a 0x90c002403581d2) (w 0xc60188d5c800b 0x12c01c80bf1459 0xe605c8b1d149e 0xf612c872501c1)) (q (w 0x1f7a025c26711fd 0x282a027c7ef001e 0x1f8c29e4083891a 0x350c11e86010a76) (w 0x9e42d1862b028a 0x16b4007891c811b 0x32c43b408f889e 0x16642cd818110f2))) (q (q (w 0x2461688e0d04fa 0x2ac44cd83ff12e9 0x5fc6b983a50bea 0x1411b835b0ac6) (w 0x1c45ba8d8a8127 0x275417c80d302aa 0x94459409584b2 0x232a04ec005116a)) (q (w 0x221204fc90109e2 0x62051c87309e2 0x8a050c4e90142 0x2352011c6e503ca) (w 0x28205fc91d09e2 0x16a46ae40a187ae 0x13c447340d385b2 0x13c448740d7918e)))) (q (q (q (w 0x9bc44140e1919a 0xb642f18e0a81d3 0x1d4c5ea876a81d7 0xb3c0298157093a) (w 0xb3408b89fe80a7 0x8c42b4875681fb 0x1d4408941058d0a 0xbe4067846300aa)) (q (w 0xb40ed4055884a 0xb5c50b89ef02aa 0xb616882f917be 0x1a146b7848d174d) (w 0x9645ed83c2819f 0x1be40a98478822b 0x2cbc50e831b0496 0x151c01789e900be))) (q (q (w 0x9640e48be5142e 0x142b18343026a 0x4cc020411785a2 0x24c3b580cf1b1e) (w 0xe946b989cb010a 0x158c1a1835b02fe 0x9e2042c2d1000a 0x4bc02040cf96a6)) (q (w 0xd0c0bf8d730126 0x10616880050ac6 0x9cc17a83ad0209 0x24e4918d5d1396) (w 0x27e2072c0e513c9 0x2322061c2f90186 0x245a082c8f509e2 0x1df208dc8d109e2)))))) (q (q (q (q (q (w 0x48617c89f9033e 0x1f7a096c0f91199 0x2312097c7f109e2 0x1fc046413b8036) (w 0x157c08382d11c1a 0x3ac0ad408d800a 0x195c05b8e0c81d7 0x12083c2d10b36)) (q (w 0x25f446b41438ad6 0x69c0fb88d4828b 0x1426f81ea829b 0xc20adc005056a) (w 0x96416882770302 0x235c00980b08063 0x6c0a240138062 0x2344439814d0026))) (q (q (w 0x21c0ad8005034e 0x74305826c8027 0x1094080843b00fa 0x11ac32f81470322) (w 0x19cc28680e307ae 0x137c0d280d68063 0x1532058c0870026 0xbe44fc819f139e)) (q (w 0xc401180bf1106 0x25c2011c6730a1a 0x67c22c854d0b9a 0xbe407e89f902aa) (w 0x8c481811b10fe 0x8e33984f10a1a 0xb040be81e50d7d 0x4040c0869713de)))) (q (q (q (w 0x19642da8131060e 0x238443a88e501c6 0x4c33980b10046 0x56c04385570a1a) (w 0x236c26f88ca8027 0x4e002856b0026 0x22c06886350231 0x17943e784710032)) (q (w 0x235c00d84d70cda 0x21cc49880b712fa 0x3fc00282d1010e 0x53446886a11196) (w 0x3192011c1a711a2 0x55412c8135017a 0x137c011403185f2 0x10f401b87c08117))) (q (q (w 0x23743c884e90056 0x664032880b02aa 0x27419d837b18b2 0x23943f0835300f6) (w 0xbe44be80310242 0x21d400980d701fe 0x236400288db010e 0x8e011808b11c2)) (q (w 0x69c70881ab11a9 0x11c4083402b9192 0x43454080a2806f 0x2b7449886b10362) (w 0x82c05b80d900fa 0x1d2432d864d0582 0x1a4c3f989c71162 0xdc46a8b7b0db2))))) (q (q (q (q (w 0x6c23888c90bfa 0x69c002802b11ae 0x4e01180131196 0x4a015c0871429) (w 0x25443a401389be 0x35c46e8023010e 0x13843ca40138026 0x21c439897d11ae)) (q (w 0x4c46588d1029a 0x25f40c6402389be 0x21cc4668094806f 0x582045c023010e) (w 0x32c2e481f102d6 0x182c4f78181005e 0x1a841688931016e 0x964238850f026a))) (q (q (w 0x2c411788d48163 0x235c00d808710e6 0x1446688cb0116 0x137c01185fd0026) (w 0x2c040f2806a8047 0x67c32c88e100f6 0x27e447280950fc2 0xa4c46e802d0062)) (q (w 0x21c43a80d70a1a 0x4c0d388db0ce6 0x34c04940138046 0x4d4168808710ee) (w 0x14009800f0316 0x14009800f1b52 0x14009844f01e6 0x3e403881108047)))) (q (q (q (w 0x4d417c897d11e6 0x8c0098005001e 0x1c6103849080d7 0x4c227808b92fa) (w 0x8e011806b0d86 0x17f4168802b1ab9 0x14009800f1b52 0x3e408481108057)) (q (w 0xac17c897d11e6 0x4c002800f026a 0x3844038402b8046 0x22dc00986c3089e) (w 0xcc00680230056 0x87a011c0050026 0x10240ff801102a2 0x19b42f287cf0032))) (q (q (w 0x21c44284d70dbe 0x1409d847101fe 0x1394583401183aa 0xd740da402b800a) (w 0x5ac01781e3199a 0x8643c289ef016e 0x23c1d582d1142e 0x11c409a84e511ea)) (q (w 0x44015818b04b2 0x34011813b001e 0x4600280130066 0x78c66680510369) (w 0x41a015c16b005e 0x113c0748877160a 0x2432035c5fd000a 0x4ec23882d10252))))))) (q (q (q (q (q (q (w 0x4c0198005001a 0x18d40e381fc80e3 0x1d40668429175a 0x24c2037c14b00de) (w 0x1d605b80d910aa 0x12431a86491761 0x67c6c581fd00a2 0x24dc51682f305ee)) (q (w 0x1bc08e80e701ee 0x3c401381368093 0x1240e8811d01ce 0x1c448e88f30756) (w 0x62c12c844f02ca 0x21c035814300ea 0x4ec00784710022 0x4c019800d0046))) (q (q (w 0x2dc00a4011800a 0x337c07584e30692 0xbec2428599075a 0xb444e589230912) (w 0x143c22780e90d0a 0x17f400284710cbe 0x8406c86da802b 0x2cbc6d08855097a)) (q (w 0x594078806d02aa 0x21c00a825905f2 0xcc09a86790322 0x51c009800f0a1e) (w 0x37a00ac0050022 0x16640b284d90f5e 0xb444e58d5d0912 0x1ba4238844f01d2)))) (q (q (q (w 0x1b0c0028679001e 0x1f2c19a8ad68047 0x4740dd89eb00ca 0x1d40b280f10c16) (w 0x25f448a8027925a 0x19e400a80870046 0x14007850d0526 0x11c400881470cbe)) (q (w 0x31a00ac0130066 0x10a40a5402389c2 0x59470f8447023a 0x383435780b70912) (w 0x50416880cb0b32 0x197c0068023011e 0x8e0028471028e 0x1260a8816d14f5))) (q (q (w 0x6ec0328ad70f6d 0x34bc0028679023a 0x182c4f583350092 0x21fc1688091016e) (w 0x143414980e915be 0x11c40a3865f001e 0x540118087000a 0x4c22780110066)) (q (w 0x14b41a480b28093 0x245c48a85470302 0x197c007850d0526 0x2c2028c023000a) (w 0x8c002800f0316 0xcc00880150092 0x12402880270026 0xa4c33c8023010e))))) (q (q (q (q (w 0x197c002800f0a1a 0xcc2388011028e 0x12008c0150026 0x22c462401581e6) (w 0x3400880150036 0x4c2278033000a 0x5604388788023 0xeac01540238022)) (q (w 0x27bc49887850432 0x211c011825900ea 0x99c47b813511d2 0xb4401985df08e2) (w 0x4c22780110096 0x2d740044023800a 0x1f94244868902a6 0x10a423a84470366))) (q (q (w 0x4740dd814b0f86 0x2dc1a6816501e2 0x86450b8a13005e 0x21c43c82590a8e) (w 0xb44011850f0cbe 0x12c47b81350cf2 0x1400885df08e2 0x260098033089e)) (q (w 0x463db81630375 0x1f404380fb177a 0x63423384250876 0x14cc00480050cf2) (w 0x2d435a81008047 0x7f42148123035a 0x14340a3865f003a 0x166406f401d8526)))) (q (q (q (w 0x34a42e683e10c12 0x57469784eb003a 0x51c43f8adf07f6 0x221433682930a1a) (w 0x3a468587d701b2 0x21c00285330012 0x2932013c023089e 0x4e4080810b0852)) (q (w 0x242403080e30322 0x21c442866d004e 0x9e28681470cbe 0x16642a781c10a51) (w 0x36e46ae85cd00b6 0x2ef41688cb112da 0x1b0c01d80e91a5e 0x51c2868293004e))) (q (q (w 0x2422784f70cbe 0x9e00280230a66 0x1dc1e2805d125d 0x183c1d487b7036e) (w 0x1e0404187051b36 0x21fc50a807307f6 0xb4443b800f0316 0x113c0748d0b0fae)) (q (w 0x1eda015c005026a 0x13ac0158043177a 0x342c3eb80271612 0x24011844f01d2) (w 0x21c44280050a66 0x34c70880928057 0x21c43b80e905a2 0x113c09a80270056)))))) (q (q (q (q (q (w 0x8c00785330316 0x2bec1594023800a 0x24b448a83fb0182 0x9dc0c580c9026a) (w 0x9e002825904f2 0x1dc00e80670031 0x1f2c6dc805909d6 0x1d406082c110aa)) (q (w 0x4ac48a8027145e 0x32448e866d01e2 0x4d428781470a1a 0x62c011844f0866) (w 0x1400785330012 0xae0648008804f 0x44414682f300c5 0x4d410c82770f0a))) (q (q (w 0x16407a403384b2 0x14cc0048bbd0f96 0x13ac0ae802300ea 0x23cc01982c110aa) (w 0x62c013802b123a 0x142198533001e 0x4ac46b40278046 0xd240f885c90142)) (q (w 0x49c29680cb0dda 0x342c50b8181005e 0x38421986a10a8e 0x8c2998009004e) (w 0xa4c286865f0a1e 0x2bec01c80ba8057 0xcd408d856b07f6 0x604017852d060e)))) (q (q (q (w 0x38412c827704f2 0x143400285330012 0xdac5a540338526 0xfd41ef81b1003e) (w 0x57446b801d027e 0x4bc03d80d90992 0x3c401982c1059e 0x51c32f80230866)) (q (w 0x9c01580bf0262 0x2200ec50d0526 0x2774004401f8292 0xac5de82448057) (w 0x31e410a85370e96 0x5ac056815715e6 0x9641d5827704f2 0x10cc01180e10012))) (q (q (w 0x1a4438f402b8a66 0x13240ae88d712a6 0xb3c097807b01b2 0x2fc32d802b0582) (w 0x7408283ab003e 0x13dc33c802701c2 0x96421985330012 0x9e200ec0050046)) (q (w 0x1b2a00fc27703b6 0x7c16180c3043a 0x3f44ea815516e6 0x14cc004893702be) (w 0x8c17c82590866 0x1594094401d803a 0x16344f9810e8047 0x25f446280a50832))))) (q (q (q (q (w 0x14143801b09ee 0xdc46b40278d42 0x14cc004801b004e 0x2322013c005003a) (w 0x30c18380570536 0x11543ce807f0302 0x3f45328155013a 0x124409681dd05f2)) (q (w 0x13dc00d80ff004e 0x1400e85330012 0xa4c05282208057 0x1a84013897d05a2) (w 0x7429980090036 0x4240724027800a 0x14fc597856b0052 0xbe40028009026a))) (q (q (w 0x125401e899a8053 0x15ac1fd86fb009a 0xa404e88d1002e 0x2f7c4ea81551382) (w 0x4b40ee82f901fa 0x4d401580270922 0x2427b82590036 0x94002801d0a66)) (q (w 0x1400e85330012 0x155c2c68b06804f 0x77446b83430922 0x6e002801b118a) (w 0x21c014ca3510e1 0x14cc004801d004e 0x14cc004801d0036 0xae04380e88037)))) (q (q (q (w 0x9400280270036 0x142998009003a 0x7621980c88037 0xf1c1fd83f30bc1) (w 0x358c5de841f08a6 0x22f40258be5123e 0x6c09a818b003a 0x76002800f04b2)) (q (w 0x1ce402f81330565 0x72408b89e90046 0x10cc09a8563022a 0xbc168825917ca) (w 0x240028547142e 0x14007818b08e2 0x8c272891c8047 0x740d38005001e))) (q (q (w 0xfa4034837c803b 0x18bc343899b06ae 0x1c055850917ae 0x1d1c05686ed0e12) (w 0x151c017825917ca 0x342c09382f3142e 0x1e0028563026a 0x2bec011c0810235)) (q (w 0x89c0ac84f90f7e 0x151c0978007196e 0x235c12c84331a16 0x7404f8563119a) (w 0x2772003c0050036 0x254c08d83fb05a6 0x142b182c101da 0x9e46b86930cb6)))))))) (q (q (q (q (q (w 0x2ef450580230f7d 0x142431787770132 0xbcc37680ab079e 0x10cc0278261015a) (w 0xbc5f288cd11ae 0x9c12c827913de 0x6c04f800711aa 0x26a011c01d000a)) (q (w 0xbc0118c790172 0x4d4013827913de 0x6c04f88cd04b2 0x7400388d5000a) (w 0x204615811a8047 0x55c0ac804f0f7e 0xb344f781f30642 0x158c46b80070046))) (q (q (w 0x1400d801d013e 0x1c08f88c6800f 0x6541324007803a 0x5600d8014803b) (w 0x2d8400f825b19e1 0x27ec56d821d1582 0xb4421985090112 0x5bc06240239a16)) (q (w 0x2a40008047081e 0x45a9801e8003 0x61ad8ac1019e 0x342c16884330046) (w 0x3c00d818b0312 0x8e0038015000a 0x13640ff84e10031 0x6636f847102ca)))) (q (q (q (w 0x374043888510fe 0x1ea2013c47105a2 0x11d41a68349113e 0x8632f84710042) (w 0x2dc0dd801d1a5d 0x21fc1d1808d0f6e 0xb4400286790032 0x1f5c0b2888508e2)) (q (w 0x9c44288770042 0x8c0d38563010e 0xac0038005002a 0x63200cc005000e) (w 0x266a003c019000e 0x40bf85a91ae6 0x542428b75115e 0x207c1d3897d05a2))) (q (q (w 0x6c09a89d30316 0x1a14002800f0866 0x1040e64001800e 0x25f443d8d5d010a) (w 0x4d4000800905a2 0xddc0744001800e 0x6c00080098096 0x60438005000e)) (q (w 0x3e0008037000d 0x31c40228615029d 0x18bc34184ab0d76 0x49428785090302) (w 0x4f40a581c3131a 0x29e400180a9015e 0x232c09a80ef02ba 0x2f7c12c865b0036))))) (q (q (q (w 0x27e40cf82f902aa 0x235426480d9000e 0x1c043988001001e 0xb041618da30e86) (w 0x2f7c0aa804f003e 0x10cc17c803101fa 0x9640d1800f119a 0x6c00088cb000e)) (q (w 0x14007802b000a 0x1e12888c48003 0xd2007c97d0051 0x345ef82d705a2) (w 0x1c00781a7040a 0x6c0008679007e 0x24002400d800a 0xfc33c8007001a))) (q (q (w 0x1e002801b0002 0x1a004c97d10f1 0xfc0a24007810e 0x1c00080050036) (w 0x1b32006c007031a 0x12546a48ab1064e 0x1e4400b893100fe 0x233445981351382)) (w 0x232c12c81a301fa 0xfc00388d705f2 0x3e002801b0002 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14363041845),(2,983093),(3,14362009653),(4,1035927978377191526),(5,52),(6,14362320949),(7,963827501371940917),(8,614083548195098270467266879504),(9,56081536172085),(11,3394588265863916740661),(13,1892405),(15,25389656059914327735590918),(18,968390476238168117),(21,117656066662454),(22,572025877924601909),(24,572004435367469085),(31,140203169316985),(41,38387305919393554017648669),(42,76472860093849490994683957),(58,1135024214085394485),(60,2150190463861488566461502144815150),(61,139102651064477),(62,14295408774),(67,183),(75,1144040757646008425),(81,100064014549046),(95,138546921832534),(106,549493036313665555),(107,123153758814294),(126,69822679785517),(129,38388006936217795735076881),(137,626473225712081155448010891317),(151,85770363387932),(154,67),(165,1196169),(166,1085485166262747222),(170,34088551882759),(175,572010482681421853),(187,544758907139085345617897300116),(190,8265109736046195089461),(209,572013781216280623),(220,968371786956832915),(221,614083548195143307569361199157),(225,8052839599858236519689328462446596),(229,144297005627724252969659032919832495554566),(278,4685941425712012869679),(308,76472528043445121845854343),(424,125358017388676),(452,12839492374438441771036),(606,9298154425771694202933),(641,20605184107795874617124120365495451668),(713,76774759498350972927189045),(725,17614360195764928077464281604348329988),(857,69826572509239),(864,42540427871885943911077496508270485557),(886,32040223852359431087235076),(895,1823994134176776196),(896,3318039),(920,3252517),(929,1783483730447679532),(931,1819512527466643500),(936,16845365310),(959,3318109),(968,3173222820734921252885),(1106,609136020532996765649785241748),(1111,1035927977974374454),(1176,32989040254996),(1210,69827377872958),(1234,69826572509246),(1271,32989040255012),(1276,69822679785510),(1315,6510313489),(1465,1040491),(1468,468430992873545735),(1487,819740898182479925),(1502,794641),(1519,69822679785494),(1522,56628540227631),(1552,1000287592003346619396503273478),(1566,10256777048639016419346),(1596,53330475188253),(1618,29140078297108),(1669,8389402653),(1698,454910295165779973),(1719,69827176489039),(1745,1819512527668027438),(1756,10804756496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506472 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x3c0a689a511a1 0x235c17c88cb001a 0x1c002801b007e 0x156c03c400f8002) (w 0x233445981a3001e 0x235c17c82591196 0x6c000803f000e 0x14006802b000a)) (q (w 0x6ec5de87cc8003 0x342c09780fb02ba 0x164c49880b70cf2 0x28c212846709e2) (w 0x1e0028001089e 0x16ac3768b790dfd 0xc8417981f30e8e 0x4bc0ab8c790172))) (q (q (w 0x4d400380bf00f6 0x240412c8be5121e 0x164c4f78931005e 0x6c278842508ce) (w 0x1e000844f0146 0x1c006c4df01ad 0x1eda003c001089e 0x3ec0ae80d90376)) (q (w 0x342c6b787d70206 0x19e4342802d0012 0x6c5b9813508ce 0x14000844f000e) (w 0x52c32081b8801f 0x1fbc0ae811d114a 0xc4212846700ea 0x45ef80e7089e)))) (q (q (q (w 0x36e200ac0070036 0x111c08e8489148e 0xd4427782688033 0x119c00c80db00fa) (w 0x70c287865b084a 0x30f405380030296 0x368c3a187010e62 0x1ec08987e50346)) (q (w 0x7c3a882c3002a 0x3f45ef815501ce 0x10cc12c82f90062 0x2dcc09a842508ce) (w 0x422780070036 0x2dc0084003801e 0x1433c8ca5047e 0x2e7c0ab832100a6))) (q (q (w 0x220c03d80fb0fae 0x4d45b9800f0006 0xe003800108ce 0xb4007c4df10e9) (w 0x5da008c001089e 0x1d43f784bd02d2 0x7c160817d00aa 0xbe40188bdf02aa)) (q (w 0x1094233843304b2 0x440078001089e 0xe00380010006 0xc00280250001) (w 0x1b9426a86c0800f 0x5a4359801f117e 0x9643ee88b508d6 0x230c3c881ca802b))))) (q (q (q (w 0x660008155089e 0x1a2c00b83890a05 0x1bfc3bf841d01aa 0x1e42848d451842) (w 0x55400c80150f22 0xbe40188bdf045a 0x4c001813504b2 0x42278b73000e)) (q (w 0x340008007001e 0xe000844f000e 0x3400180070021 0xe000844f000e) (w 0x92003c5630009 0x1c47f87e500f6 0x14000801b02be 0x158c00940078006))) (q (q (w 0x42278005000e 0x6c00288af0006 0x14d44ba40078006 0x6c4fc800905f2) (w 0x6c45780070006 0xc04b8003000a 0x1400084f10036 0xb010e)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h76 h79 h92 h100 h111 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),Z2031,Z2863⟩,⟨⟨Z287,Z4062,Z287,Z287⟩,(R u92 Z1328 92),(R u111 (R u101 Z2304 101) 111),Z3099⟩,⟨⟨(R u76 Z548 76),Z4153,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1579 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3326⟩,⟨Z883,(R u37 Z1873 37),(R Z2696 u100 100),Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z2911⟩,⟨⟨Z403,Z4094,Z403,Z403⟩,(R u92 (R u76 Z1423 76) 92),Z2346,Z3158⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3428⟩,⟨Z953,Z1905,Z2767,Z3865⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4026 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1197 32),Z2160,(R u121 Z2938 121)⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,Z1500,Z2370,Z3210⟩,⟨Z722,Z1729,(R (R Z2619 u59 59) u179 179),Z3519⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),Z2796,Z3909⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2220,(R u121 Z2981 121)⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,Z1533,(R u111 Z2416 111),Z3301⟩,⟨(R u79 Z807 79),Z1782,(R u36 Z2653 36),Z3644⟩,⟨(R u85 Z1060 85),(R u111 (R u101 Z1998 101) 111),Z2830,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3996,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),Z2051,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4082,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1352,Z2329,(R u57 Z3112 57)⟩,⟨⟨(R u79 Z556 79),Z4157,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u79 Z1596 79),(R u57 Z2490 57),Z3357⟩,⟨(R Z904 u20 20),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37),Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R u76 Z1436 76) 92),Z2353,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z650,(R u37 (R u1 Z1677 1) 37),Z2589,Z3470⟩,⟨(R Z959 u20 20),(R u37 Z1910 37),Z2771,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4030 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1215,Z2167,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z486 76),Z4125,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1507,Z2374,(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R u111 (R u79 Z765 79) 111),Z1755,Z2639,Z3525⟩,⟨(R u92 Z1024 92),(R u37 Z1961 37),Z2803,Z3915⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4048,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u121 Z1274 121),Z2255,(R u121 Z3028 121)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,Z1545,(R u111 (R u79 Z2421 79) 111),(R Z3312 u96 96)⟩,⟨(R u76 Z816 76),Z1808,(R u36 Z2661 36),Z3661⟩,⟨(R u85 Z1066 85),(R u36 Z2016 36),Z2839,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4000,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,(R Z2058 u100 100),Z2887⟩,⟨⟨(R u79 Z335 79),Z4086,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2335,Z3129⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z4161,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R Z1601 u96 96),Z2548,Z3415⟩,⟨Z922,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1169 85),Z2112,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1449 21),Z2359,Z3198⟩,⟨Z684,(R u101 (R u65 Z1703 65) 101),Z2593,Z3491⟩,⟨Z972,(R u101 Z1932 101),Z2777,Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4034,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R u121 Z2973 121)⟩,⟨⟨Z492,Z4129,Z492,Z492⟩,(R u32 Z1513 32),Z2379,(R u111 Z3251 111)⟩,⟨Z777,(R Z1761 u100 100),Z2644,Z3551⟩,⟨(R u92 Z1035 92),(R (R Z1983 u47 47) u167 167),Z2812,Z3942⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4054,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1288,(R u76 Z2262 76),(R u121 Z3038 121)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4145,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1553,(R u111 (R u79 Z2427 79) 111),(R Z3316 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z2675,Z3668⟩,⟨Z1076,Z2020,Z2849,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1140 21),(R u57 Z2067 57),Z2907⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u92 Z1372 92),Z2342,(R u121 Z3143 121)⟩,⟨⟨(R u92 (R u76 Z610 76) 92),Z4165,(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,(R u32 Z1620 32),Z2560,Z3422⟩,⟨Z929,(R u101 Z1895 101),Z2753,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4021 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨⟨Z465,Z4117,Z465,Z465⟩,(R u85 Z1481 85),Z2366,Z3206⟩,⟨Z718,(R u36 Z1724 36),Z2613,Z3501⟩,⟨Z982,(R u101 Z1936 101),Z2792,Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2198,(R u121 Z2977 121)⟩,⟨⟨(R u76 Z498 76),Z4133,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1518,(R u111 (R u79 Z2412 79) 111),Z3293⟩,⟨(R u32 Z797 32),(R u36 Z1772 36),Z2648,Z3612⟩,⟨(R u21 Z1048 21),(R u101 Z1988 101),Z2823,Z3947⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4058,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3052⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4149,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u32 Z1560 32),Z2450,Z3321⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2684,Z3742⟩,⟨(R u21 Z1081 21),Z2026,Z2856,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1106 85),Z2045,Z2869⟩,⟨⟨Z288,Z4063,Z288,Z288⟩,Z1331,(R u101 Z2311 101),Z3105⟩,⟨⟨(R u79 Z550 79),Z4154,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u79 Z1591 79),(R u111 Z2467 111),Z3327⟩,⟨Z900,(R u37 Z1874 37),(R Z2697 u100 100),Z3769⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u151 151),Z2086,(R u57 Z2923 57)⟩,⟨⟨Z404,Z4095,Z404,Z404⟩,(R u92 (R u76 Z1428 76) 92),Z2348,Z3166⟩,⟨(R u79 Z645 79),Z1659,Z2579,Z3430⟩,⟨Z954,(R u37 Z1906 37),Z2768,Z3866⟩⟩,⟨⟨⟨Z87,(R Z4027 u20 20),Z87,Z87⟩,(R u32 Z1202 32),Z2164,(R u121 Z2939 121)⟩,⟨⟨(R Z480 u12 12),Z4122,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1501 32),Z2371,Z3211⟩,⟨Z723,Z1730,Z2625,Z3521⟩,⟨(R u92 Z1020 92),Z1957,Z2797,Z3911⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u121 Z1265 121),Z2250,(R u121 Z2982 121)⟩,⟨⟨Z504,Z4138,Z504,Z504⟩,Z1536,(R u111 (R u79 Z2417 79) 111),Z3302⟩,⟨(R u79 (R u76 Z808 76) 79),Z1784,(R u36 Z2655 36),Z3645⟩,⟨(R u85 Z1061 85),(R u111 (R u101 Z1999 101) 111),Z2832,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1111 85),Z2052,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1353,Z2330,(R u57 Z3117 57)⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1597,Z2511,Z3372⟩,⟨(R Z906 u20 20),(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u92 (R u76 Z1440 76) 92),Z2354,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z654,(R u37 (R u1 Z1678 1) 37),Z2590,Z3471⟩,⟨Z968,(R u37 Z1911 37),Z2774,Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4031 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1218,Z2168,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z488 76),Z4126,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1510,Z2375,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R u111 (R u79 Z766 79) 111),Z1756,Z2641,Z3545⟩,⟨(R u92 Z1026 92),(R u37 Z1970 37),Z2804,Z3916⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4049,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1277 121),(R u76 Z2256 76),(R u121 Z3029 121)⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,Z1546,(R u111 (R u79 Z2424 79) 111),(R Z3313 u96 96)⟩,⟨Z818,Z1810,(R u36 Z2664 36),Z3663⟩,⟨(R u85 Z1068 85),(R u36 Z2017 36),Z2840,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R Z2059 u100 100),Z2893⟩,⟨⟨(R u79 Z343 79),Z4087,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2339,(R u121 Z3132 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4162,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u32 Z1608 32),Z2551,Z3417⟩,⟨Z924,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4017 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1170 85),Z2117,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z449 65),Z4114,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1452 21),Z2361,Z3199⟩,⟨Z690,(R u101 (R u65 Z1704 65) 101),Z2594,Z3495⟩,⟨Z979,(R u101 Z1933 101),Z2778,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1227,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,(R u32 Z1514 32),Z2381,Z3259⟩,⟨(R u32 Z791 32),Z1765,Z2645,Z3602⟩,⟨Z1038,(R u101 Z1985 101),Z2813,(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z179,Z4055,Z179,Z179⟩,Z1296,(R u76 Z2265 76),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z541 76),Z4146,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u32 Z1554 32),(R u111 (R u79 Z2428 79) 111),Z3317⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),Z2677,Z3670⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),Z2850,(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),(R u57 Z2070 57),Z2908⟩,⟨⟨Z395,Z4091,Z395,Z395⟩,(R u92 Z1375 92),Z2343,(R u121 Z3144 121)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4166,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨Z930,(R u101 Z1896 101),Z2764,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4023 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1190 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z469,Z4118,Z469,Z469⟩,(R u85 Z1482 85),Z2367,Z3207⟩,⟨Z719,(R u36 Z1726 36),(R (R Z2615 u59 59) u179 179),Z3505⟩,⟨Z983,(R u101 Z1937 101),Z2793,Z3905⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),(R u111 Z2201 111),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z500 76),Z4134,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1519,(R u111 Z2413 111),Z3295⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1773 36),Z2649,Z3613⟩,⟨(R u21 Z1052 21),(R u111 (R u101 Z1995 101) 111),Z2824,Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4059,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R u92 Z3088 92)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4150,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u32 Z1562 32),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3322⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2686,Z3743⟩,⟨(R u21 Z1083 21),(R u36 Z2028 36),Z2858,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1107 85),Z2046,Z2872⟩,⟨⟨Z290,Z4064,Z290,Z290⟩,Z1339,(R u111 (R u101 Z2316 101) 111),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z551 79),Z4155,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1592,Z2487,Z3328⟩,⟨Z901,(R u37 Z1875 37),(R Z2699 u100 100),Z3773⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨Z405,Z4096,Z405,Z405⟩,(R u92 (R u76 Z1430 76) 92),Z2349,Z3168⟩,⟨(R u79 Z647 79),(R u37 (R u1 Z1666 1) 37),Z2586,Z3447⟩,⟨Z956,(R u37 Z1907 37),Z2769,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4028 u20 20),Z88,Z88⟩,(R Z1205 u20 20),Z2165,(R u121 Z2940 121)⟩,⟨⟨(R Z481 u12 12),Z4123,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u32 Z1503 32),Z2372,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R u111 (R u79 Z754 79) 111),Z1732,Z2630,Z3522⟩,⟨Z1022,Z1958,Z2798,Z3913⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,(R u121 Z1268 121),Z2252,(R u121 Z3026 121)⟩,⟨⟨Z505,Z4139,Z505,Z505⟩,Z1543,(R u111 (R u79 Z2418 79) 111),Z3304⟩,⟨(R u79 (R u76 Z810 76) 79),Z1785,Z2658,Z3649⟩,⟨(R u85 Z1062 85),(R u101 Z2000 101),Z2837,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1112 85),Z2053,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1358,Z2332,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z592 76),Z4159,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u79 Z1598 79),(R u121 Z2516 121),Z3378⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4014,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z420 1),Z4100,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R u92 Z1442 92) u96 96),Z2356,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),Z2591,Z3488⟩,⟨Z969,(R u37 Z1913 37),Z2775,Z3896⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1220,Z2169,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z489 76),Z4127,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u32 Z1511 32),Z2376,(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨(R u111 (R u79 Z768 79) 111),Z1758,Z2642,Z3546⟩,⟨(R u92 Z1029 92),(R u37 Z1971 37),Z2806,Z3917⟩⟩,⟨⟨⟨Z173,Z4051,Z173,Z173⟩,(R u121 Z1280 121),(R u76 Z2259 76),(R u121 Z3036 121)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4143,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1547 u96 96),(R u111 Z2425 111),(R Z3314 u96 96)⟩,⟨(R u76 Z821 76),Z1811,(R Z2669 u20 20),Z3665⟩,⟨(R u85 Z1073 85),(R u36 Z2018 36),Z2841,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1131 21),(R Z2060 u100 100),Z2896⟩,⟨⟨(R u79 Z344 79),Z4088,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,(R u121 Z3137 121)⟩,⟨⟨(R u76 Z606 76),Z4163,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u32 Z1609 32),Z2554,Z3418⟩,⟨Z925,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4018 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1171 85),Z2124,(R u121 Z2932 121)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u21 Z1456 21),Z2362,Z3204⟩,⟨(R Z693 u142 142),Z1712,Z2601,Z3496⟩,⟨Z980,(R u101 Z1934 101),Z2790,Z3901⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1229 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨⟨(R u76 Z496 76),Z4131,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u32 Z1515 32),(R u111 Z2409 111),Z3291⟩,⟨Z792,(R u36 Z1770 36),Z2646,Z3608⟩,⟨(R u21 Z1044 21),(R u111 (R u101 Z1986 101) 111),Z2814,Z3944⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4056,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1305,(R u76 Z2268 76),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z542 76),Z4147,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 Z1557 32),(R u111 Z2429 111),Z3318⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1821 36),Z2678,Z3697⟩,⟨(R u21 Z1078 21),(R u36 Z2023 36),Z2851,(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u57 Z2074 57),Z2909⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1393,Z2344,(R u121 Z3150 121)⟩,⟨⟨(R u76 Z613 76),Z4167,(R u76 Z613 76),(R u76 Z613 76)⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3425⟩,⟨Z934,(R u101 Z1898 101),Z2765,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4024 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1191 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨⟨Z476,Z4119,Z476,Z476⟩,(R u85 Z1490 85),Z2368,Z3208⟩,⟨Z720,(R u36 Z1727 36),(R (R Z2616 u59 59) u179 179),Z3506⟩,⟨Z985,(R u101 Z1938 101),Z2794,Z3907⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1245 57),(R u111 Z2207 111),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z501 76),Z4135,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1525,(R u111 Z2414 111),Z3296⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1774 36),(R u36 Z2650 36),Z3632⟩,⟨(R u21 Z1053 21),(R u101 Z1996 101),Z2826,Z3950⟩⟩,⟨⟨⟨Z284,Z4060,Z284,Z284⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R u92 Z3091 92)⟩,⟨⟨(R u76 Z546 76),Z4151,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1566,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3323⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2691,Z3746⟩,⟨(R u21 Z1085 21),(R u36 Z2029 36),Z2859,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),Z2047,Z2875⟩,⟨⟨Z291,Z4081,Z291,Z291⟩,Z1341,(R u111 (R u101 Z2317 101) 111),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z555 79),Z4156,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u79 Z1595 79),Z2488,Z3352⟩,⟨Z903,(R u37 Z1878 37),Z2700,Z3774⟩⟩,⟨⟨⟨Z35,Z4011,Z35,Z35⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨Z406,Z4097,Z406,Z406⟩,(R u92 (R u76 Z1434 76) 92),Z2351,Z3178⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1672 1) 37),Z2588,Z3469⟩,⟨(R Z957 u20 20),(R u37 Z1908 37),Z2770,Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4029 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1214,Z2166,(R u121 Z2941 121)⟩,⟨⟨(R Z483 u12 12),Z4124,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u32 Z1504 32),Z2373,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z761 79),Z1737,Z2636,Z3524⟩,⟨(R u92 Z1023 92),(R u37 Z1959 37),Z2802,Z3914⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4047,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u121 Z1271 121),(R u76 Z2253 76),(R u121 Z3027 121)⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1544,(R u111 Z2420 111),Z3307⟩,⟨(R u76 Z814 76),Z1791,(R u36 Z2659 36),Z3651⟩,⟨(R u85 Z1064 85),Z2011,Z2838,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3999,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1128,Z2057,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4085,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2333,(R u57 Z3124 57)⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4160,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,(R u79 Z1599 79),Z2541,Z3412⟩,⟨Z921,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4015,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1168 85),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1447,Z2358,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z683,(R u101 (R u65 Z1698 65) 101),Z2592,Z3489⟩,⟨Z971,(R Z1931 u166 166),Z2776,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4033 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1221,Z2170,(R u121 Z2945 121)⟩,⟨⟨Z491,Z4128,Z491,Z491⟩,(R u32 Z1512 32),Z2378,(R u111 Z3240 111)⟩,⟨(R u79 Z771 79),(R Z1760 u100 100),Z2643,Z3547⟩,⟨(R u92 Z1033 92),(R u37 Z1974 37),Z2811,Z3941⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4052,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1282,Z2261,(R u121 Z3037 121)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4144,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1548 u96 96),(R u111 (R u79 Z2426 79) 111),(R Z3315 u96 96)⟩,⟨Z830,(R Z1813 u100 100),Z2674,Z3666⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2019,Z2842,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1133 21),Z2064,Z2906⟩,⟨⟨(R u79 Z346 79),Z4089,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1369 92),Z2341,(R u121 Z3138 121)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z4164,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,(R u32 Z1614 32),Z2557,Z3420⟩,⟨Z927,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3822⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4020 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2135,(R u121 Z2933 121)⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,(R u85 Z1475 85),Z2365,Z3205⟩,⟨Z709,(R u36 Z1723 36),Z2604,Z3500⟩,⟨Z981,(R u101 Z1935 101),Z2791,Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z497 76),Z4132,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u32 Z1516 32),(R u111 Z2411 111),Z3292⟩,⟨(R u32 Z793 32),(R u36 Z1771 36),Z2647,Z3610⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),Z2815,Z3945⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4057,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2270 u100 100),(R u121 Z3041 121)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4148,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u32 Z1558 32),Z2435,Z3319⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1824 36),Z2680,Z3703⟩,⟨(R u21 Z1080 21),Z2025,Z2855,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z2910⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,(R u92 Z1422 92),Z2345,Z3155⟩,⟨Z618,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3427⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),Z2766,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4025 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1196 32),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,Z1496,Z2369,Z3209⟩,⟨Z721,(R u36 Z1728 36),(R (R Z2618 u59 59) u179 179),Z3517⟩,⟨Z1016,(R u101 Z1939 101),Z2795,Z3908⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),(R u111 Z2214 111),(R u121 Z2980 121)⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,Z1532,(R u111 (R u79 Z2415 79) 111),Z3298⟩,⟨(R u79 Z805 79),(R u36 Z1775 36),Z2652,Z3641⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z2829,Z3951⟩⟩,⟨⟨⟨Z286,Z4061,Z286,Z286⟩,(R u92 Z1325 92),(R (R Z2299 u47 47) u173 173),(R u92 Z3096 92)⟩,⟨⟨(R u76 Z547 76),Z4152,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1571,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3325⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2694 u100 100),Z3747⟩,⟨(R u85 Z1103 85),(R u36 Z2030 36),Z2862,Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
