import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 4094042157) (lf 53331750412305) (lf 1711436586065690716)) (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 14967087323) (lf 3522841)) (node (lf 30238650327059) (lf 139100906021045) (lf 13134568224772871192612) (lf 3195211)) (node (lf 125906229436549) (lf 15503843527) (lf 16040714415) (lf 3391869))) (node (node (node (lf 2483101701) (lf 16644333688) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 6107619411) (lf 210015244730430)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 101717107957927) (lf 68725718556749) (lf 3309863)) (node (lf 1269787) (lf 4228243487) (lf 131407143297191) (lf 3490135)) (node (lf 127004935774343) (lf 745549) (lf 140753461969072) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 136350717116456) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 1531274456545656852) (lf 17249067257)) (node (node (lf 29139004465171) (lf 139652339056726) (lf 29139004465171) (lf 29139004465171)) (lf 136351858475176) (lf 139103053717709) (lf 3309875)) (node (lf 8117414155484147122316) (lf 21475344444) (lf 893035) (lf 3342691)) (node (lf 2751766537) (lf 6241787981) (lf 1859763) (lf 125354795368476))) (node (node (node (lf 7305658333200028598407) (lf 12214362166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 122609976533143) (lf 3350935)) (node (node (lf 99516339626117) (lf 136354877866086) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150620029082) (lf 1144037465621446862) (lf 3350935)) (node (lf 1859747) (lf 11953868503918561476612) (lf 16980484269) (lf 3342703)) (node (lf 385069) (lf 5436465223) (lf 17249018041) (lf 15033171998)))) (node (node (node (node (lf 1204357) (lf 14362001443) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 9961593105863934074886) (lf 15435874371) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 101716973625493) (lf 1810525) (lf 3326235)) (node (lf 47832447049751) (lf 139100905971869) (lf 129757741858980) (lf 3342667)) (node (lf 1368103) (lf 15503777927) (lf 17248936173) (lf 3539325))) (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 14295916691) (lf 141304358887647)) (node (node (lf 10134659219) (lf 14227955796) (lf 10134659219) (lf 10134659219)) (lf 7010591510958326464662) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 10404369013426366930962) (lf 69823216672815) (lf 1071983720075411622) (lf 3277149)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 1007667) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 14832804037) (lf 141304224751841)) (node (node (lf 5704491029) (lf 15772418144) (lf 5704491029) (lf 5704491029)) (lf 4094124059) (lf 8265136760400524181660) (lf 3424565)) (node (lf 1288063580369010710) (lf 1597507) (lf 1941739) (lf 3211625)) (node (lf 101716168335525) (lf 7315497029) (lf 16712130791) (lf 136349911810076))) (node (node (node (lf 1140924421) (lf 123157516910646) (lf 1140924421) (lf 1140924421)) (lf 3691405331) (lf 1843415) (lf 3547567)) (node (node (lf 954848892909928580) (lf 16644923512) (lf 954848892909928580) (lf 954848892909928580)) (lf 8389107771) (lf 23623114844) (lf 3506497)) (node (lf 29139809902597) (lf 15369674949) (lf 139104127393965) (lf 3506547)) (node (lf 1433773) (lf 5302181903) (lf 8389615707) (lf 1925150)))) (node (node (node (node (lf 1335431) (lf 15301640227) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 15101206733) (lf 1153060609606910172)) (node (node (lf 26939175837705) (lf 1597547) (lf 26939175837705) (lf 26939175837705)) (lf 828761849185206420) (lf 68725718605909) (lf 3359007)) (node (lf 118209782145159) (lf 1135011022429847708) (lf 1892455) (lf 3391829)) (node (lf 56628540203047) (lf 14027382981) (lf 17248936113) (lf 3441023))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 7449468943) (lf 8043744303020015894674) (lf 9445881521099734106302)) (node (node (lf 14161207443) (lf 139652204838996) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651826838) (lf 123709890977949) (lf 3326251)) (node (lf 51129237069845) (lf 140200551866551) (lf 8121016421) (lf 3375457)) (node (lf 1384489) (lf 1695939) (lf 2056439) (lf 92369446043676))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 990909030104334484) (lf 3162371)) (node (node (lf 29139004465157) (lf 126459138850916) (lf 29139004465157) (lf 29139004465157)) (lf 12685107379) (lf 123710025162959) (lf 3359031)) (node (lf 1335331) (lf 811075) (lf 1941613) (lf 3178861)) (node (lf 97318121808009) (lf 15906513101) (lf 17114783959) (lf 1335326))) (node (node (node (lf 9731907719) (lf 15772074038) (lf 9731907719) (lf 9731907719)) (lf 12148170899) (lf 16711950549) (lf 3244303)) (node (node (lf 3691175955) (lf 17047576702) (lf 3691175955) (lf 3691175955)) (lf 8389107765) (lf 6913040483) (lf 3227973)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 69826438291503) (lf 3424633)) (node (lf 1433763) (lf 14966989007) (lf 17114833147) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 1728595) (lf 1153060608667254972)) (node (node (lf 7674638247921714299016) (lf 16912449603) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036711974) (lf 53332555767837) (lf 3195173)) (node (lf 18790662164) (lf 8523341883) (lf 61029808365639) (lf 3359063)) (node (lf 96218610196615) (lf 1712325) (lf 140753462198480) (lf 100065222246416))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040468655) (lf 12544200348022960848916) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 136901614297257) (lf 139103322218709) (lf 3244337)) (node (lf 88521223348365) (lf 139650796044462) (lf 197920146899044) (lf 3514795)) (node (lf 26940786663433) (lf 1925339) (lf 2056419) (lf 13087506460))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 83418980840616371454885892) (lf 138553766936676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819325083) (lf 140202699579599) (lf 3522871)) (node (lf 811043) (lf 1859779) (lf 16980484325) (lf 3211631)) (node (lf 792726454291169416) (lf 15906611405) (lf 16577650871) (lf 548894))) (node (node (node (lf 11342585993) (lf 14227767363) (lf 11342585993) (lf 11342585993)) (lf 6863008549520194945170) (lf 1794139) (lf 3375385)) (node (lf 5838725143) (lf 68723570810925) (lf 1876069) (lf 3260743)) (node (lf 99517145063557) (lf 56630687948871) (lf 16040911055) (lf 3539321)) (node (lf 1925307) (lf 16040845519) (lf 17114816699) (lf 12214255651))))) (node (node (node (node (node (lf 155653) (lf 1597603) (lf 155653) (lf 155653)) (lf 3288702989) (lf 53331750395921) (lf 1711436586065690684)) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 1387141674136010772) (lf 14832853203) (lf 3244315)) (node (lf 47832446984211) (lf 139100906021021) (lf 130307497681061) (lf 3244363)) (node (lf 6641602578041397330052) (lf 13893165191) (lf 140203773452495) (lf 3416479))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 3288719375) (lf 5839151123) (lf 1720444884832075838)) (node (node (lf 3422724115) (lf 123159530176596) (lf 3422724115) (lf 3422724115)) (lf 105015777091751) (lf 51132995575837) (lf 3424553)) (node (lf 17044376608787) (lf 8523341871) (lf 135805189808295) (lf 3539287)) (node (lf 100617059360903) (lf 647235) (lf 140753327751344) (lf 126453501706256))) (node (node (node (lf 1543626759) (lf 138549740404776) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 14832804051) (lf 141304358969569)) (node (node (lf 46732801122323) (lf 125359358771296) (lf 46732801122323) (lf 46732801122323)) (lf 136351858458792) (lf 121510330736797) (lf 3326259)) (node (lf 8117414157133615890572) (lf 175926021685296) (lf 909419) (lf 3391845)) (node (lf 3288670217) (lf 7315529805) (lf 1728691) (lf 126454307012636))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 9076798001593970114710) (lf 3416479)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 1843297) (lf 3375425)) (node (lf 1351717) (lf 11953940561512599404548) (lf 15906480301) (lf 3482023)) (node (lf 483373) (lf 7449747535) (lf 140754200477880) (lf 15301640222)))) (node (node (node (node (lf 1335429) (lf 14362632278) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 14027448465) (lf 141304224768189)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 103915996881045) (lf 53332555817045) (lf 3440925)) (node (lf 47832446984199) (lf 139100905906333) (lf 125909249589412) (lf 3359055)) (node (lf 30239724216359) (lf 127008023109831) (lf 16040960209) (lf 3359103))) (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 14698602707) (lf 141304358887615)) (node (node (lf 12013707411) (lf 15772319828) (lf 12013707411) (lf 12013707411)) (lf 9076653869361651925158) (lf 105181121531399715726917660) (lf 3244331)) (node (lf 102814874558611) (lf 69823216672799) (lf 1108012517094375590) (lf 3293533)) (node (lf 8486322024707362447522) (lf 1695949) (lf 811091) (lf 10469228572))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 14832803989) (lf 17249050849)) (node (node (lf 3556941829) (lf 136354475212896) (lf 3556941829) (lf 3556941829)) (lf 8254890043) (lf 9298167940976811278492) (lf 3473717)) (node (lf 1288063580369010702) (lf 565315) (lf 1958123) (lf 3228009)) (node (lf 101716705222823) (lf 5167947789) (lf 16712130775) (lf 138548935098396))) (node (node (node (lf 2751537157) (lf 125356540198966) (lf 2751537157) (lf 2751537157)) (lf 92484965266054652776169490) (lf 16711950551) (lf 3383707)) (node (node (lf 954862087049461892) (lf 16912449643) (lf 954862087049461892) (lf 954862087049461892)) (lf 68723570860085) (lf 23623114832) (lf 3522881)) (node (lf 55528894308389) (lf 14295801989) (lf 9298226494919463764140) (lf 3252619)) (node (lf 1417379) (lf 7449731087) (lf 8389615675) (lf 16643981342)))) (node (node (node (node (lf 1597575) (lf 15302156388) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 1843409) (lf 1153060609606910140)) (node (node (lf 44533509398537) (lf 1925315) (lf 44533509398537) (lf 44533509398537)) (lf 846776247694688404) (lf 68725718605853) (lf 3490079)) (node (lf 117657878806662) (lf 1564735) (lf 7449927751) (lf 3424597)) (node (lf 56628540137479) (lf 1630405) (lf 17248919761) (lf 3506559))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 91277957943850287122137102) (lf 1744981) (lf 9445881521099733975230)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 9076653868811560468630) (lf 139103053766869) (lf 3457327)) (node (lf 51131384569877) (lf 140200551833775) (lf 6913040425) (lf 3408225)) (node (lf 26940786663461) (lf 1794255) (lf 2023651) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 1761367) (lf 3187075)) (node (node (lf 46731190509573) (lf 15301697636) (lf 46731190509573) (lf 46731190509573)) (lf 12685107355) (lf 140202833862871) (lf 3408183)) (node (lf 303139) (lf 1614019) (lf 68726792429645) (lf 3244397)) (node (lf 101716168319113) (lf 14832738501) (lf 17114783927) (lf 11274616862))) (node (node (node (lf 11342520455) (lf 136351656640566) (lf 11342520455) (lf 11342520455)) (lf 12550856883) (lf 2040021) (lf 3293455)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 4094009373) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 99517413531813) (lf 125908377182341) (lf 69826438094895) (lf 3449251)) (node (lf 1532079) (lf 16040730831) (lf 16980599003) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 5839167571) (lf 2089087)) (node (node (lf 7674638256168252850312) (lf 16913031292) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396149973036711958) (lf 68725987057741) (lf 3227941)) (node (lf 153933104447496) (lf 4228309039) (lf 61029808136231) (lf 3408215)) (node (lf 127005338443943) (lf 1613961) (lf 140753462198448) (lf 116557896908816))) (node (node (node (lf 1006706695) (lf 126455112319016) (lf 1006706695) (lf 1006706695)) (lf 12819226791) (lf 1531274456545771540) (lf 141304359002361)) (node (node (lf 1946329107) (lf 15772336214) (lf 1946329107) (lf 1946329107)) (lf 136901614280873) (lf 139103322218701) (lf 3326257)) (node (lf 6936696433977169445004) (lf 139650796011694) (lf 197918938923048) (lf 3539297)) (node (lf 2751782921) (lf 1053962173398220994) (lf 2056403) (lf 116558702215196))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 11879653521) (lf 188022327394326) (lf 3260675)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 16845889723) (lf 9371954918371161194702) (lf 3277117)) (node (lf 1351843) (lf 1613893) (lf 15906676941) (lf 3244399)) (node (lf 828755251310133384) (lf 14832738445) (lf 2039929) (lf 1597470))) (node (node (node (lf 756683911430455428) (lf 14228676692) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482805) (lf 6241869907) (lf 3408153)) (node (lf 3691175943) (lf 68723570810909) (lf 7315693637) (lf 3293511)) (node (lf 125906229469349) (lf 47834057990151) (lf 16040911023) (lf 3187075)) (node (lf 1053944579064430754) (lf 16040714383) (lf 16846119099) (lf 12215148598))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 1513254010252525584) (lf 1711436586065559612)) (node (node (lf 918828891648401540) (lf 15301640259) (lf 918828891648401540) (lf 918828891648401540)) (lf 103916265447589) (lf 14967070931) (lf 3277083)) (node (lf 30238650327047) (lf 103915996946589) (lf 130307497435301) (lf 3260747)) (node (lf 8412490009117514285188) (lf 15503909063) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14430150867) (lf 210015244632126)) (node (node (lf 1812127763) (lf 125358553464916) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 68725718556701) (lf 3522857)) (node (lf 50029859676187) (lf 8523341855) (lf 1108016365720846534) (lf 3391835)) (node (lf 127005875364007) (lf 745551) (lf 1007715) (lf 136349106503696))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 3288719401) (lf 14295916693) (lf 17249067233)) (node (node (lf 1946329093) (lf 126458870415456) (lf 1946329093) (lf 1946329093)) (lf 4228358203) (lf 139103053717661) (lf 3375413)) (node (lf 10551816850382935736334) (lf 21475344432) (lf 876643) (lf 3457381)) (node (lf 10920688686960707141640) (lf 5436448781) (lf 1126035161941164210) (lf 10469859356))) (node (node (node (lf 1140924423) (lf 116560447045686) (lf 1140924423) (lf 1140924423)) (lf 3557187603) (lf 1761493) (lf 3449251)) (node (node (lf 117110136348821) (lf 139653412798566) (lf 117110136348821) (lf 117110136348821)) (lf 4094124085) (lf 193520556802128) (lf 3408193)) (node (lf 29140078370853) (lf 14295867589) (lf 139104127590605) (lf 3359091)) (node (lf 876591) (lf 5436465167) (lf 2056315) (lf 15435874334)))) (node (node (node (node (lf 1597573) (lf 15033172003) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 1712333) (lf 141304224653501)) (node (node (lf 26939175854089) (lf 876611) (lf 26939175854089) (lf 26939175854089)) (lf 846777897163571364) (lf 68725987057755) (lf 3490077)) (node (lf 84023517546408279781031942) (lf 851282596235411612) (lf 1062975421309026468) (lf 3178833)) (node (lf 30239321546759) (lf 127008023044231) (lf 16040960177) (lf 3383707))) (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 14430134419) (lf 140203773386943)) (node (node (lf 14161191059) (lf 136353669906516) (lf 14161191059) (lf 14161191059)) (lf 9076653869361651925142) (lf 105181121517887267174711324) (lf 3260715)) (node (lf 119859250946194) (lf 69823216607263) (lf 1108016365720617126) (lf 3342685)) (node (lf 8486285992611741450374) (lf 1679555) (lf 679987) (lf 10469269532))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 14295802005) (lf 17249018081)) (node (node (lf 5704425477) (lf 138553498501216) (lf 5704425477) (lf 5704425477)) (lf 4228341811) (lf 123710025195735) (lf 3506485)) (node (lf 1288063580368977934) (lf 581699) (lf 1925347) (lf 3309929)) (node (lf 101716168335497) (lf 7315628109) (lf 16712130743) (lf 139648446742556))) (node (node (node (lf 2751602697) (lf 126456051843126) (lf 2751602697) (lf 2751602697)) (lf 12282405043) (lf 2040023) (lf 3178761)) (node (node (lf 1237015) (lf 16913358972) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 193520556802128) (lf 3547567)) (node (lf 55528894341157) (lf 15369543813) (lf 1957999) (lf 3375481)) (node (lf 1532077) (lf 12322920481182758518798) (lf 8523833435) (lf 16912449566)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 1712273) (lf 1153060609606779068)) (node (node (lf 97316510998665) (lf 16643981379) (lf 97316510998665) (lf 97316510998665)) (lf 846777897163456660) (lf 53332555767885) (lf 3522847)) (node (lf 1543675913) (lf 4228341815) (lf 7449927719) (lf 3490133)) (node (lf 88859811084653856798556166) (lf 1712327) (lf 17248919729) (lf 3539327))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 51132995510293) (lf 9445881521099197104318)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 101717107974313) (lf 121510733455517) (lf 3178801)) (node (lf 10478164998020038606868) (lf 105015844192430) (lf 8121016361) (lf 3440993)) (node (lf 22542605918217) (lf 1925327) (lf 2023635) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 188022327492678) (lf 3195139)) (node (node (lf 46732801187861) (lf 15772450916) (lf 46732801187861) (lf 46732801187861)) (lf 16845873339) (lf 140202833862863) (lf 3424567)) (node (lf 319523) (lf 1630403) (lf 68726792429613) (lf 3309933)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 16577781975) (lf 12080021534))) (node (node (node (lf 9731907717) (lf 138550679928886) (lf 9731907717) (lf 9731907717)) (lf 12282388627) (lf 2040033) (lf 3277077)) (node (node (lf 2080563207) (lf 139654620758136) (lf 2080563207) (lf 2080563207)) (lf 8389107757) (lf 15504023779) (lf 3342661)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 13503516619794991923246) (lf 3473785)) (node (lf 1925295) (lf 14966972615) (lf 16980598971) (lf 12080021539)))) (node (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 6107603027) (lf 210015244730478)) (node (node (lf 1204243) (lf 17046683715) (lf 1204243) (lf 1204243)) (lf 1396146124410372118) (lf 53332555702301) (lf 3309861)) (node (lf 18790662152) (lf 4228309023) (lf 13208364209366475784230) (lf 3424599)) (node (lf 100616656707719) (lf 1712265) (lf 130857723101360) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 1531270608053633044) (lf 17249067261)) (node (node (lf 3556941843) (lf 136353804124246) (lf 3556941843) (lf 3556941843)) (lf 101717040857256) (lf 123709890863261) (lf 3227955)) (node (lf 8117288054694580748428) (lf 175926021685296) (lf 197920146898984) (lf 3195235)) (node (lf 26940786647049) (lf 1679437) (lf 2056371) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 797232803100295312) (lf 14967038151) (lf 3293443)) (node (node (lf 117108525670547) (lf 15435915366) (lf 117108525670547) (lf 117108525670547)) (lf 12550824091) (lf 1008928926708973774) (lf 3277119)) (node (lf 1368227) (lf 55531042086981) (lf 15906676909) (lf 3285391)) (node (lf 828759099802173576) (lf 8707854109071898083468) (lf 3080313) (lf 14227767326))) (node (node (node (lf 24740957921293) (lf 14362001475) (lf 24740957921293) (lf 24740957921293)) (lf 1387141674136125476) (lf 6241869851) (lf 3424537)) (node (lf 5838659591) (lf 95509714816837451367415836) (lf 6778560549) (lf 3342663)) (node (lf 125905424130181) (lf 56630687883271) (lf 17114718415) (lf 3219847)) (node (lf 1417261) (lf 8781650092566125265038) (lf 2072701) (lf 548899))))) (node (node (node (node (node (lf 1106053) (lf 14228414548) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 1712335) (lf 14020088513050138345532)) (node (node (lf 918828892453732493) (lf 15302418532) (lf 918828892453732493) (lf 918828892453732493)) (lf 103916265447573) (lf 14698569883) (lf 3293467)) (node (lf 47830836371463) (lf 139100905971885) (lf 129757741859012) (lf 3293515)) (node (lf 8412526040113556504708) (lf 14430036103) (lf 9372022478413690945710) (lf 3506557))) (node (node (node (lf 4630683653) (lf 17046683683) (lf 4630683653) (lf 4630683653)) (lf 4228243495) (lf 14698586323) (lf 1720444884832075838)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 105015642742935) (lf 68725718491165) (lf 3162411)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 1108016365720846502) (lf 3178845)) (node (lf 127005875298439) (lf 876635) (lf 1007699) (lf 138548129792016))) (node (node (node (lf 4764852231) (lf 100067638165556) (lf 4764852231) (lf 4764852231)) (lf 3288719377) (lf 121510330785941) (lf 17249050873)) (node (node (lf 3557007381) (lf 15033262176) (lf 3557007381) (lf 3557007381)) (lf 4094124083) (lf 139103053652125) (lf 3391797)) (node (lf 1288046537603203086) (lf 21475328048) (lf 1007723) (lf 3457383)) (node (lf 97318121824421) (lf 6241755205) (lf 17114800375) (lf 15771861020))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 3959873587) (lf 16711868629) (lf 3514795)) (node (node (lf 117110136283269) (lf 16643981419) (lf 117110136283269) (lf 117110136283269)) (lf 4094124061) (lf 193520556802128) (lf 3440961)) (node (lf 55528357437477) (lf 15369609413) (lf 139104127590573) (lf 3391859)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 8523849851) (lf 876574)))) (node (node (node (node (lf 1204359) (lf 15033720928) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 14027432081) (lf 139104127525053)) (node (node (lf 44531361898505) (lf 1925187) (lf 44531361898505) (lf 44531361898505)) (lf 846777897163571348) (lf 53332555816989) (lf 3522845)) (node (lf 118209782145171) (lf 1135011022429913260) (lf 129757741613220) (lf 3375445)) (node (lf 56628540153895) (lf 8486466157489704943750) (lf 17248936145) (lf 3408255))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 7449600047) (lf 14698569875) (lf 9445881521099734106334)) (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 9076626847213796245654) (lf 139103322218715) (lf 3309867)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 9076870067985174806694) (lf 3318163)) (node (lf 8486322024707295297670) (lf 1794253) (lf 1666398938913718322) (lf 10940022812))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (lf 11215841098488869093392) (lf 121510330671253) (lf 1157564759124410592)) (node (node (lf 5704687637) (lf 139653010145376) (lf 5704687637) (lf 5704687637)) (lf 12819341499) (lf 140202833862875) (lf 3522869)) (node (lf 15033704592) (lf 680003) (lf 2056427) (lf 3342697)) (node (lf 101716705222821) (lf 14832771277) (lf 17114783975) (lf 286750))) (node (node (node (lf 9740061023700435124228) (lf 12214689846) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550840499) (lf 1843413) (lf 3211535)) (node (node (lf 2080563219) (lf 17046683755) (lf 2080563219) (lf 2080563219)) (lf 4094074909) (lf 1859683) (lf 3178821)) (node (lf 55528894275589) (lf 125908377247941) (lf 69826438291535) (lf 3408249)) (node (lf 1925293) (lf 14027448519) (lf 8523833403) (lf 17046683678)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 15101206673) (lf 1139548160517701820)) (node (node (lf 97317584773257) (lf 16644595832) (lf 97317584773257) (lf 97317584773257)) (lf 1499191) (lf 68725987057749) (lf 3178789)) (node (lf 153933104447496) (lf 4228341791) (lf 6912794663) (lf 3539285)) (node (lf 100617059377319) (lf 1630345) (lf 15906513073) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 1531274456545771588) (lf 9445881518900173848766)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297269) (lf 139103053766813) (lf 3211569)) (node (lf 10478164998020038557708) (lf 139650796044470) (lf 8120999977) (lf 3490145)) (node (lf 2751782949) (lf 1794243) (lf 2023603) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 12080472116) (lf 10134610055) (lf 10134610055)) (lf 11879686313) (lf 188022327492630) (lf 3227907)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 12819325107) (lf 140202699612375) (lf 3506487)) (node (lf 417827) (lf 1728707) (lf 13429720636300764741676) (lf 3342701)) (node (lf 828759099802173604) (lf 13758931085) (lf 16577781943) (lf 12214255646))) (node (node (node (lf 11342520453) (lf 139650191573046) (lf 11342520453) (lf 11342520453)) (lf 12550824083) (lf 136354475983060) (lf 3277079)) (node (node (lf 3691241495) (lf 139654889193596) (lf 3691241495) (lf 3691241495)) (lf 8389107741) (lf 8634112179769926238370) (lf 3227975)) (node (lf 125905692598437) (lf 1630279) (lf 17114718439) (lf 3506553)) (node (lf 1532067) (lf 16040714439) (lf 17114816731) (lf 12080930868)))) (node (node (node (node (lf 1409359877) (lf 16643981347) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 5704933395) (lf 1720444884832075838)) (node (node (lf 1543675923) (lf 17047249022) (lf 1543675923) (lf 1543675923)) (lf 1396149973036613654) (lf 68725987057693) (lf 3211559)) (node (lf 18790645768) (lf 8523341879) (lf 127008828350631) (lf 3473751)) (node (lf 127005875314855) (lf 114362498449544) (lf 1153052362329948336) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 12544200348022960848916) (lf 141304359002337)) (node (node (lf 5704425491) (lf 138552827412566) (lf 5704425491) (lf 5704425491)) (lf 136351858475188) (lf 139103322218653) (lf 3277107)) (node (lf 8117414157133615939724) (lf 175926021685296) (lf 1925227) (lf 3228003)) (node (lf 3288670245) (lf 5436448837) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 14430036119) (lf 3326211)) (node (node (lf 117110136283283) (lf 15772467302) (lf 117110136283283) (lf 117110136283283)) (lf 16845856923) (lf 1144037465621479638) (lf 3326271)) (node (lf 1466531) (lf 55531042021381) (lf 16980484301) (lf 3309935)) (node (lf 828759099802157192) (lf 1695823) (lf 16712130745) (lf 14362001438))) (node (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (lf 1387141674136125460) (lf 12765696388745191374874) (lf 3490073)) (node (lf 5838921751) (lf 103916399665309) (lf 59930162274341) (lf 3162443)) (node (lf 125906229502117) (lf 12027736546106338197510) (lf 17114718383) (lf 3375485)) (node (lf 3288703013) (lf 1712209) (lf 68726792364093) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x115247cc31d0681 0x13143e448fb86f2 0x23f617182ef0c2e 0xaa615485b70561) (w 0xac633e87730e69 0xa5247fc26d0559 0x1882480c0e102f2 0x106c22b49038bce)) (q (w 0x18042d38436920b 0x24262d38620920f 0x116a3a1c7830e85 0x242e33c866b0e32) (w 0xf5c042490d823a 0x2446067827e921f 0x1e3438c491384c2 0x245e3c686d0922b))) (q (q (w 0x46414d89198cf2 0x2476067891b84c2 0x1ccc48fc7830f01 0x248e27486011243) (w 0x12492c5530936 0x149a493c06700d6 0x462494c5b70b82 0xb4c096492b81fe)) (q (w 0x19e2096c13d0286 0x24be22b892d922a 0x24c631085a90535 0x199433387910dae) (w 0x115a499c71d0e42 0x98414d49358b5a 0x184249cc109126f 0x106c21d493b8be2)))) (q (q (q (w 0x24fe3c6878a927b 0x24cc22b49418efe 0x9fa4a1c41b0212 0x16b41778945818e) (w 0x252607c845a928f 0x214a4a5c63b1275 0x18424a6c85d0ab2 0x11cc426494f8b62)) (q (w 0x1db24a9c85b12a3 0x17744aac78b0f1a 0x1c643c6870e92af 0x106c22a843912b3) (w 0x25763c186e492b7 0x18524afc77d0e01 0x1e3439849618be2 0x13ac4b2c78b12c7))) (q (q (w 0x11544ac843c92cf 0x1d942d749698836 0x1dcc36447658cd6 0x1861c3806092d7) (w 0x1c424b6c9170d89 0x25c6399896f8f06 0x10e620d84e70872 0x1c624b9c5590a0d)) (q (w 0x1ce439b496392c6 0x1b1a4bbc6e912eb 0x1dcc389497992ba 0x4dc21f868b12f7) (w 0x1a2e2d3861c887f 0x1e0c399497d88aa 0x26062f8861292ff 0x5cc0bd88d503f5))))) (q (q (q (q (w 0xc7c310498382b6 0x261e3c686e2930b 0x230a4c4c63f12c1 0x245c371498b8a62) (w 0x263e1a28299131b 0x7ea23ec47d09cd 0x16dc14744e782e6 0x8b411482989323)) (q (w 0x8b613082808453 0x16a4131861d065d 0x171c2e588c09327 0x265e2ac8618932b) (w 0x1dda346c6670d19 0x266639b85dd0cce 0xea4357872f0e0d 0x15fc0fd499b83ce))) (q (q (w 0xaba4cfc54b133b 0x9c414749a1833a 0x25f24d2c0df1347 0x18521f4c3e907d6) (w 0x1984358497d85c6 0x1e0c3b746b183ce 0x26a62ee89a78d8e 0x174c15649ab845a)) (q (w 0x26be4848454935b 0xd124d8c3090c29 0x25dc1a249b38626 0x8340fd49b589d6) (w 0x26e63c186c6936f 0x225e41088970031 0x26ee263855f0c31 0x1c544dec7390d99)))) (q (q (q (w 0x270621e8281137f 0x270e0cf85d70a59 0x3944e2c309051d 0x27260cb82a8938f) (w 0x1e2a4e5c33103f5 0x273e1a289cd930e 0xda414985c308a1 0x1ce438a49d182f6)) (q (w 0x171c31d85e293a7 0x275e15d85e293ab 0x1b9c4ecc7730ee1 0x10f44b7876e93b7) (w 0x277e20d89dd8bba 0xaba4f0c5ed0c41 0xaba4f1c5b50b86 0x12dc1dd49e58ba6))) (q (q (w 0x27a62d6843c93cf 0x772357c6af03cd 0x12fc4d849eb8342 0x27be484845693db) (w 0x1f6e3e887db0031 0x27124f8c5d9055d 0xc7c14f49c584da 0x26364c6834093e7)) (q (w 0x27d633586d10539 0x25ae13f896b0f09 0x23024fbc7730f09 0xd0418f89f98c82) (w 0x18142f389f893f7 0x27f6121834693f3 0x180a4ffc5091149 0xc7c14c49419282)))))) (q (q (q (q (q (w 0xc7c4c682989403 0x25764ae87809407 0xda42854a058682 0x28262fd85c4940f) (w 0x1d62505c5ad04fd 0x257e2ba83a912be 0x1c844d74a0d8646 0x1b5c33286670f22)) (q (w 0x283e18f82990daa 0x1c72508c2f7068d 0x28563c88a138ee6 0x16b44c28a1788aa) (w 0xd12507ca0f0b52 0x17c43174a19864a 0x1e443b986d49437 0x287631082990dab))) (q (q (w 0x1aac50fc76b0cad 0xc1c0fd4a21800a 0x1a8e3b986a29447 0xa3c511c3011445) (w 0x1450f8702944b 0x24843024a1f8752 0x139e2738290944f 0x180a514c26104f9)) (q (w 0x1dac3814a2b8f02 0x28be1368290945b 0x141a518c31f131d 0xc7c1a24a338aca) (w 0x9dc2fa85c4946b 0x28e61308298946f 0x28ee181830b03f5 0x18824f3c4c713cd)))) (q (q (q (w 0xc942758a3d92ca 0x197e330865e947f 0x6205bc271016d 0x9cc2e2466181b6) (w 0x10dc1ad85069483 0x291639984e89487 0x1ce43904a478cc6 0x13a2525c6d71493)) (q (w 0x293e24b8a4d8e62 0x293c335871908a9 0x36c4d14a4f8836 0x294613981fa9347) (w 0x2932529c0e11389 0x115452ac7190cd6 0x49a52cc41b14af 0x179c30041278142))) (q (q (w 0x297618f8a3894b7 0x10ea52fc5f30b89 0x7ea530c49901aa 0x17cc2fa83bb0ad2) (w 0x279c51d86190c2a 0x25fe4bf86c68ad3 0xd02490c92109d9 0x213a4bbc4e912ee)) (q (w 0x178c22e82bb14b2 0x13a24f3c49706ee 0x11544334a5992e2 0xbc413f4a6384c2) (w 0x1c643668a6314cb 0x1c3c38a866b0cce 0x9fa531c0cf0876 0x125c17884e912fe))))) (q (q (q (q (w 0x125c53185ad019e 0x298e20d845492ff 0x299e0d482350b41 0x11741ca897f13ce) (w 0x17c0ae85c906ee 0x2814302497f8a42 0x25e64bc834093cf 0x158c1dd4a6984fe)) (q (w 0xd542d0859b07de 0x6a40fd81cb07df 0x17dc2fc823b0bc6 0x25fc31786370a9e) (w 0x148402f815d0b92 0x291e523878092ff 0x13a22b1c5630b31 0xe542b14a27944e))) (q (q (w 0x17dc2fc83bb03f6 0x18dc31883f50a9e 0x5742b1c3550546 0x1684108859894d7) (w 0x29b652a89488423 0x25fc0d28a6b0bc5 0x22824bfc5210b92 0x117431b4a6b88e6)) (q (w 0xb6c22e862e94df 0x29bc11d82a3066a 0x116a22eca6b0bc6 0x17dc26e4a6f9496) (w 0x29c631b863107ea 0x17141fa848509b9 0xcd416d82d70c5e 0x178c538823b0546)))) (q (q (q (w 0x138c2e4845d08a6 0x15aa16bc51f0a42 0x168222ec5990422 0x72c0d44a71872a) (w 0x25fc16b4a73846a 0x25fe2fc81fa85af 0xd1c53ac95d0c05 0x292c14e4a7785e2)) (q (w 0x3fc130845b14f3 0x29f6239886494f7 0x29fe0c48377141e 0x2432540c4731065) (w 0x27f42d04a8381f2 0x15443318a2a950b 0x90c1a385990dca 0x254c178839514e2))) (q (q (w 0x29fc15b85210bb6 0x22c2515ca6b0bce 0x28ae5158a8788e6 0x9f40b1816b13fd) (w 0x154437286630d8e 0x27fe1788a77068e 0x28aa340c6690d01 0x17242f182d7070a)) (q (w 0x106c1c288669457 0x1b9451a4a778876 0x2a2e2a8859a9513 0x13b2546c0c90f65) (w 0x16843998a8f87fe 0x179c30087810cc6 0xaec0e5885f1516 0x125c29085c90bc6))))))) (q (q (q (q (q (q (w 0x25ee4bd87849517 0x15441ad86010882 0x10ea548c5090a16 0x1c54549c6050b4e) (w 0x1b3433286670f0a 0xbc448986c98d92 0x1c5654580cf092e 0x18143c389d314ed)) (q (w 0x1c5443b85e705e2 0x2a2c067819f092e 0x196432b80048e2b 0x5ac54888da94ef) (w 0x9fc14185a902c6 0x2a2e24b82f10d92 0x16b433287130875 0x1b24302827f0f0a))) (q (q (w 0x147c54588448e27 0x28ac06782d70e2a 0x10ec4ac84548f0b 0x16b421d49598836) (w 0x1b1c3888a8b8502 0x2a5e1788712952b 0x179c51580cf092e 0xf442b547858f0a)) (q (w 0x213a54cc59b0b42 0x2a6e1bb8385149e 0x7a40fa82351531 0x178c54d82b70352) (w 0x28ac38a85c90f0a 0x17f402f815d05ae 0x1b408e4a9b8a42 0x299a54fc7a9153b)))) (q (q (q (w 0x57442f82b7072a 0x17242f1852100be 0x141c2a8892294cf 0x299c2f384970726) (w 0x28ac38a87851536 0x282216bc51f05ae 0x33c54b47158856 0x28ae35887608f0b)) (q (w 0xffc533c5510b39 0x1dfc2768601152f 0x180254dc4970e62 0x90c1a24aa18792) (w 0xab254dc6e31536 0x29460ae81a514a2 0xa32551c0b90881 0xb6c2e24aa584da))) (q (q (w 0x1a9633486a4954f 0x6236cc6690db1 0x2aa6147890104e2 0x187a555c19b03f5) (w 0x33c1164aad8626 0x19a633486ce955f 0x1802367ca2103cd 0xadc5174a218aa2)) (q (w 0x2ace0678a949563 0x11040b1835b0a15 0x2ad606787111566 0x1b262d486c904fd) (w 0x1e163c282f1019e 0x1aac0f34ab7892e 0x2aee4bd843a9573 0x2af62d485ad0c02))))) (q (q (q (q (w 0x7ea55fc7030751 0x2aa4560c30505fe 0xb542734aa98576 0x1812273c54f0b7a) (w 0x1e0421b8ac38b4e 0x23da562c6630e22 0x2902563c6410c8e 0x72c0fd81a90bea)) (q (w 0x5742d08211046a 0x26c42de82929593 0x18c08f4acb8612 0x1b1c3c1867a959b) (w 0x2b46019828e959f 0xa02569c213051d 0x33c5464ad5819e 0x2ce0598278951b))) (q (q (w 0x2612040c0810435 0x1b443c58a010b52 0xadc552421b8cd6 0x2b66373834495af) (w 0x23fa56dc2b109d9 0x159c2844add856e 0x2b861ad843c95bf 0x1882571c0f7053d)) (q (w 0x2b9e5008ae58b52 0xa7c48cc9190239 0x2bae4b7867a95d3 0x2bb632986510009) (w 0x10ea577c32b15c5 0x19ec578c6630e22 0x2bd618e87ec95e7 0x1c8433386d7053e)))) (q (q (q (w 0xddc43a80ff08b2 0x1f2a390c41b0312 0x2e4064828f1582 0xcc3304af791da) (w 0xadc5608ad7051e 0xddc4ac466184da 0x69433087cb0932 0xd540ae805f11da)) (q (w 0x2be605885c492b3 0xadc1368af712b1 0xe1445f815d034a 0x1c861c288bf0e42) (w 0x11524acc9150d89 0x3e43f64af786ee 0x19ac33c811915f7 0x33c20d8af70e32))) (q (q (w 0x2bfe496845895fb 0x2c0620d80ff1256 0x22fc3908afd10b9 0x12642744721870a) (w 0x2c0e53c845895fb 0x293a582c0ed08b5 0x153c4bf4b0786ee 0x199c39b84e892ff)) (q (w 0xd1c39bc6e90ccf 0x2c2e57581189613 0x55c56a4b0d8876 0x245c54d4b0f82a6) (w 0x1904460831f1402 0x296652c843a9537 0x2302588c4970b4e 0x190433182431512)))))) (q (q (q (q (q (w 0x10ec2a887110b3a 0x2c4454d85ad157a 0x125c2908189072a 0xe1439082d7160e) (w 0xe143908b0710ce 0xc4c17b83409513 0x1b9408c80ed15ba 0xbdc3024a9b8cf6)) (q (w 0x1c443c0843b0b4e 0x19843de8a9b0cc6 0x17241aa8a89034a 0x22ec24b805f02ba) (w 0x1c845838ab7109e 0x6943304711870a 0x2aa40d4466182ba 0x1e044fc4a8982ba))) (q (q (w 0x199439a84e893f3 0x3ec08e8a9b8cfa 0x196432b8927000a 0xbd417481e70d56) (w 0x202443e849713f2 0x3ec08e49f99172 0x195c49380051553 0xba40f386ab0cb2)) (q (w 0x19ec37289fb05ea 0x66c41a89f90cc6 0x19844338a89043a 0x2fc06680c90f7a) (w 0x2adc42787110172 0x21f440488b91176 0xe1402f8355160e 0x22d2388c72105ae)))) (q (q (q (w 0x33c55a8a9502d6 0x1dce3b9867c8e43 0x27ee08c89f98dce 0xd14544c3250fa9) (w 0x2ad618e829e952b 0x71255ec41b1619 0x191c3884b0782c6 0x2c4e2f886309623)) (q (w 0xe1407f80f70fbd 0x2c545318866962b 0x2c5638c838506ee 0x2aca539c15d14e5) (w 0x1b940b584990cc6 0x20d442788b50f7a 0x18541718a63068e 0x2b241dd85bb0906))) (q (q (w 0x15242af85590ad2 0xadc2d085990486 0xd5458a819f034a 0x148402f815d06ee) (w 0xe041ca85e30a3e 0xe142e487111622 0x1e0c3904ab38e32 0x1ef408c84990cf6)) (q (w 0x20d42b4884f151a 0x5740cf81a5056e 0x1c8645d85c90bc6 0x298c39089f310cd) (w 0x147c0c4837706aa 0x219c189829e93e7 0x172446087211626 0x106c22c47218312))))) (q (q (q (q (w 0x1c6455989f30e42 0x14841bb83550da2 0x1c4458883810a3e 0x29843e646d1870a) (w 0x23c442f841b0ad2 0xadc1518b131182 0x1c860ae85c9034a 0x13a44f9c4990f69)) (q (w 0x21c4589823b0ad2 0x178c0ae872110ee 0x29cc2d047218b92 0x2c56290805f1567) (w 0x184420d848914ad 0x2c5e2a4854f1176 0xf8c56a85a90c39 0x1c0c1b183a902d6))) (q (q (w 0x194c32c87910dde 0x122c32886570cca 0x10f438e84eb092a 0x295c079806b124e) (w 0x1f143d8841b14c6 0x1ef43d987ad0f6e 0x251c5304651951a 0x47c57e86508ca7)) (q (w 0x2c5c2b48a8d0232 0x2c540cf81a5056e 0x5741bb83550e42 0xe041ca85e30a42) (w 0xe142e487111622 0x1cc438786c50cf2 0x2aca328c6d10cd6 0x14841ca805f052e)))) (q (q (q (w 0x172458885e30ca2 0x1b4607c87d68ca3 0x1944381c38514d5 0x11cc53f88b08e23) (w 0x8ec0d28b130e22 0x1c462e486510a42 0x8bc2ba83191455 0x29c238ec61d0c42)) (q (w 0x2b3c14047218a42 0x261c38c4a2b823e 0xbbc22a8347130f 0x15a456487bb0832) (w 0x11cc1ca89531156 0xddc1aa85db0702 0x6a415b86510a3e 0x178c02f815d0e22))) (q (q (w 0x1c8412185c90a42 0x254c53d88648ad3 0x15a40cf82bb08e6 0x19440c483770bb6) (w 0x194438185c90bc6 0x1c0e130829c8ad3 0x283c388c3851141 0xddc4a487dc8e43)) (q (w 0x15a6323856894af 0x5740d4826d1449 0x11642d6829c944b 0x2ace1b9850a94ff) (w 0x29b624f8a6d0fb9 0x1c42564c31f13cd 0x11cc457837714da 0x2b22536c5690ca2)))))))) (q (q (q (q (q (q (q (w 0x1c844584ac98bce 0xb5c0c483770c82 0x19844328569115e 0x17c4558a6d0f76) (w 0x1986239865106aa 0x1c8633187810c01 0x47a536c2f10c05 0x249c33e8b118196)) (q (w 0x1cd432b8665000a 0xf8c35584eb0cb2 0x27fc124871d03ce 0x240c30e83190646) (w 0x22a443c88050a22 0x195e32088b10bce 0x13ac3018243152d 0x1b8c398877f068e))) (q (q (w 0x108c07e86568cb3 0x1e2c22a845b0b5a 0x179c32c866b0e32 0x20cc32088b105e2) (w 0xddc53d8865033e 0x213428f85210312 0x194445782d70cc2 0xb5e32887110ad2)) (q (w 0x1e0413f85a90c09 0xd0228fc6630d8e 0x11cc16b45698dca 0x19fc4de827e85af) (w 0x258c27546518232 0x97c156465788b6 0x198654187ec8cb3 0x1eaa331c1c3068d)))) (q (q (q (w 0x2e422846658282 0x10a413a85c48cd7 0x1aae2d4827e8cfb 0x28e2363c6470b41) (w 0x25e413e4711863a 0x295422d471985e2 0x1e2e19286208f03 0xb7e16f82dd0b89)) (q (w 0xd1a169c2d3061d 0x292c22c430f849a 0x25e61098310924f 0x26124dec0b10861) (w 0x29cc53849ff8bce 0x25b413f4a4b80be 0x292e2908a4a92db 0x158a4b5c96b0c05))) (q (q (w 0x17240ae8a4b034a 0x14862e485e30a42 0x14842b1c475119d 0xadc2f1452185ae) (w 0x2a0e0648b009497 0x141a54bc2d70ac5 0x11cc4514b1586ce 0x27ee4fd8346962f)) (q (w 0x2c6623980c91145 0x2a5a58dc31d0fc1 0x166a290c5210c82 0x2b8a1e8c5a107a2) (w 0x171248cc0f71232 0xee42a68893137a 0x4408949bd8a9e 0x3243da4a97802a))))) (q (q (q (q (w 0x324252893c963b 0x2c86252843a963f 0xce2591c64d0bc5 0x14aa592c1e903da) (w 0x44a593c5c909ea 0xc42594c009000e 0x2b4456b4b2b859e 0x43c44b4ad184da)) (q (w 0x2bce5798116965b 0x2aee2528abb0c09 0x7b413781850519 0x17402f82ae965f) (w 0x15bc2b8899a9663 0x2cd627a85269667 0x278c156823b0359 0x49409a49e38b86))) (q (q (w 0x1d1e3b18746824b 0x2cde2b683770a5d 0x25e23a2c7630e89 0x25e6148828f059e) (w 0x2ce618980ed0559 0x2cee0c483770a55 0x116259ec1a50555 0x27dc3b84b3f8832)) (q (w 0x1db24fbc6050ee3 0x15b42924b41922a 0xa9c02d81a89687 0x15643094b458476) (w 0x2d2630988ec968f 0x2d2e453841b116d 0x14aa4dbc237136d 0x16e4318405580aa)))) (q (q (q (w 0x2d3e2e0828c969b 0x16825a8c5c10521 0x197c0024b538826 0x2d562e785268cbf) (w 0x2d5e27a85d50a55 0xce25acc1a7055d 0xccc4e54b5b859e 0x2d7625286049397)) (q (w 0xaaa5afc1810521 0xccc3188b61847a 0xaba5b1c5d30be2 0x2d9613688ff0476) (w 0x7ea5b3c9cd0c49 0x2da62d885f516ca 0x23fa59ec5d71679 0x2d945ad4b6b8bae))) (q (q (w 0x2b4c1484b5b91fe 0x1bae37686ea95a7 0x28563c58a1508ad 0x2d6c1474b6d8bce) (w 0x179c3024b5b84da 0x9b45b18a2296df 0x2dce02d82aa96e3 0x2d0a58ac55b1629)) (q (w 0x13d42924b4386ee 0x1a56376869496eb 0xc3a4a0c9411205 0x179c3c5430f85ee) (w 0x17744ed834496ef 0x25fa5bdc32516f3 0x2df631b86330afe 0xd8c1d48a2d0de1)))))) (q (q (q (q (q (w 0x2ddc19289ce8de3 0x18442dc850c939f 0x18d42d88636945b 0xbc10a81848c6b) (w 0xc6018890e8c6f 0x18da487c15d1689 0x5740d5463782b6 0x9e60af82788357)) (q (w 0xe3a2c3c54b0b0d 0xd6427b438f86aa 0x10c61ab843089ef 0x6a21bac35306e9) (w 0x5740d741a982ba 0x6b60ae81ac835f 0x6122b5c5490ad5 0x56c0c1418582b6))) (q (q (w 0x61e0ad81868307 0x2ca56ec5cd15b9 0x173452540b385ba 0x26de0ad89b685bb) (w 0x6522abc5410aad 0x55c135419582aa 0xd8e1a5836284d7 0xd821bfc34d06fd)) (q (w 0x150c2ba43618696 0x13ce2a284f28aeb 0x27aa0b8c15302e1 0xadc56849eb80e6) (w 0x2b460848ab49497 0xfba528c5d714a1 0x7dc59743ef83de 0x278e2da89e2965f)))) (q (q (q (w 0x264a599c5431665 0x1974002499384c2 0x195632a80048cbb 0x79a002c65b0009) (w 0x1aa40f3465b8d4e 0x79e35681e68d4f 0x9aa119c6b30465 0x1afc13546a98d7a)) (q (w 0x1ace360826a8d5b 0xea2135c6c304d5 0x1c041d446bd8dfe 0x1b0638283a88d7f) (w 0xea2361c7070751 0x1c2c1f643a98e12 0x11fe392847e87db 0x13ca37fc73f09e5))) (q (q (w 0x1cf427947018e82 0x1c163b385ae89e7 0x1a422d7c7690b5d 0x1e341f646918f1a) (w 0x11fe3c1847e87db 0x8ca382c7830e09 0x1ce433f42338ec6 0x1a4e39c86928cff)) (q (w 0x196a347c6ed0d1d 0x1dec35e465b8ef6 0x1a663be86988d7b 0x1a9a32ac77d0ca9) (w 0x1df435f46a78efa 0x13ce3be84f28d7f 0x1bda34dc76b0d35 0x1dac3a546ed8ed6))))) (q (q (q (q (w 0x1aa63b586a88def 0x1be237fc76b0dfd 0x1d7400246f98eba 0x79e3ae81e6800b) (w 0x19ca360c75d0d81 0x1cbc34346738e5e 0x1bce39786f28d0f 0x1caa37dc72f0df5)) (q (w 0x1cbc32e47078e5e 0x1b0e39786c28cbb 0x1a2236fc6e10dbd 0x1b8435d46898dc2) (w 0x9ae370826a8d77 0x62370c8930031 0xd5c00c43b18762 0xd4e1a9801886af))) (q (q (w 0x62384c7ff0031 0xd2400c470b9122 0xd561aa80188693 0x621acc3590031) (w 0xedc00c43ad875a 0x1c964188018876f 0x62395c8870031 0x226c00c472f90f6)) (q (w 0x1cf644f80188e73 0x6239fc87f0031 0x222c00c474190c6 0x1d7644180188e97) (w 0x623b1c84b0031 0x5c1dd40198f72 0x1d9e40183ba802f 0xeea006c00d0775)))) (q (q (q (w 0x20743b340138026 0x1b8640e86e08777 0x2ca27bc16109ed 0x54438440b382be) (w 0x1c2e40d870a8e13 0xd621a4c8010691 0x564380435982c2 0x13ce0ac84f28e03)) (q (w 0x1c9237fc1590dfd 0x204c39547258fe6 0x1cbe403872e8e57 0x1cf239cc8250e71) (w 0x202c39f473d9052 0x1d063fd87408e7f 0x1d723a5c8170e95 0x1fdc3b1475d901e))) (q (q (w 0x663d780188ec7 0x1b3a3b3ca510551 0x5a43b4c26504c6 0x225a3b5c28304fe) (w 0x23a40068013002e 0xc74084829a8ef7 0x1e0e2eb852a8efb 0x1b6414d478d833e)) (q (w 0xc323ffc7950f73 0x18442d185f504ae 0x1662401c5590c32 0x4a40ec55b0822) (w 0x1852418c4cf09aa 0xc44147484b8432 0x218e2de85f915a6 0xd0243dc9cb1359))))))) (q (q (q (q (q (q (w 0x21fe19285dd13b6 0x15dc2cd488385de 0x18cc11f8334910f 0x1df2445c5f11436) (w 0x5e4148489184c2 0x1eca44dc26d1127 0x24e244fc2f105ee 0x25b618e826112da)) (q (w 0x149a4edc9db0bb9 0x2d162bb8a51833e 0x1faa5bfc5d309ea 0x13a25c0c29b01ee) (w 0x15b430f4b838912 0x2e162dc85e50a5e 0xa325c3c5ef1309 0x2cbc1378b898066))) (q (q (w 0x107c20e8a1e965f 0x47c57584409717 0x25bc4f4827e95d7 0x1b243894b8d9372) (w 0x1c4e2f886328d93 0x2cbe1378b2f051d 0x1cba5c7c0f114ed 0x31408f4b9181b6)) (q (w 0x43400286769727 0x2fc07d865e821b 0x19de08f811d019a 0x2e5607880bf0231) (w 0x19dc03580670cbd 0x25942744677972a 0x2e5e24589e1172b 0x2e6607882690535)))) (q (q (q (w 0x13a25cdc48b086d 0x17443894b9d8916 0x2fc0778118973f 0x24fc484843a9743) (w 0x13a4399873112de 0xfe426b877a9747 0x2e962e88b13173e 0x10ec5d3c5ad0535)) (q (w 0x19ec33c896f122e 0x1faa5d4c0f70232 0x17d430a4bab863a 0x2ebe19287ea975b) (w 0xbf617e81e70db5 0x13a236dc0050ce9 0xcac3124bb1891e 0xf661ec86149767))) (q (q (w 0x2e962f88981174a 0x19725dacbaf0689 0x16a414c4bb78176 0x2eee0c6829c9773) (w 0x23c400680130e79 0xc9e1938620977b 0x2efe03380f50239 0x24c25c7c0fb171d)) (q (w 0x1cc436c8bc1927e 0x125c2764bc38e76 0x151c30188ea978b 0x151c3004bc78a82) (w 0x2f2e13387049793 0x2cb25e6c5eb0c09 0x89430f4b2d8222 0xd2c21b4bcf8442))))) (q (q (q (q (w 0x8943124bd1869e 0x9b41604bd38442 0x2f3a5eac2950526 0x2ee6110821f1772) (w 0x1c325ebc65b0d69 0x1bd25ecc4050d7a 0xd2c01383610cbe 0x2f6e31e8a1a8deb)) (q (w 0x2ae25cfc63d173d 0xea2354c2cd0d52 0x87c14f46bb8d76 0x15045e44bdd8442) (w 0x2f7e10086089793 0x3625f0c2e91799 0x33408f46db8db6 0xd745c54be380d6))) (q (q (w 0x2e2e5e8843b0882 0x1ae25f2c6810ef1 0x15dc2d046b994ee 0x2fa6094814a97cf) (w 0x2efc08e80ef0ca9 0x2fb61f2808897d7 0xe961d283a10809 0x1ca405f80bb0959)) (q (w 0x101655f86c114ee 0x2fbe14985bd0c29 0x2fc62a385430c39 0x2fce18c85ef0c41) (w 0x15dc5fac3850a49 0xd04164814a97ef 0x2efc53b8ab9062e 0x2fee171834097f3)))) (q (q (q (w 0x2ff627583e30c39 0x13aa5ffc3190681 0xdc1a94c0187ca 0xba418b83409807) (w 0x2fa61118be8980b 0x10ea554c0671551 0x1caa603c0bf014e 0x302600680170026)) (q (w 0x4625efc20517bd 0x39c39c4c0b8cfe 0x17442bb852c981b 0x10940728450981f) (w 0x304e18986209823 0xd12601c15b1805 0x17bc30f4c158642 0x306626287aa982f))) (q (q (w 0x260260dc57d1435 0x307e1838c1d8ac2 0x2582610cb2f03f5 0x1d542ab4c238c7a) (w 0x1d842ba4c258d86 0x2efc5d086ce984f 0x1bac3408c0517c6 0x13a2614c249048a)) (q (w 0x30a624b8c290e76 0x168431e88d90fc6 0x221440888d30aee 0x15442d14c2b8486) (w 0x179c24b864f0c02 0x2fb2616c4e30bfa 0x2fac0a584eb0cde 0x1f8c0908325177e)))))) (q (q (q (q (q (w 0xc245ea86370282 0x3243e08c2d11b2 0x25d45f1811f0172 0x1ddc3408695123e) (w 0x236c2ee87790ede 0x9143d084151856 0x6c412181c3049a 0x119445288851022)) (q (w 0x18de29b853511a2 0x2e8419082f50d9d 0xd1c6028be3177e 0x1cec3758681068a) (w 0x288a367c49709d2 0x18f46118b130476 0x15dc3f186cf11b2 0x234c46a8813181e))) (q (q (w 0x1e862ea88851022 0x1e8446d8b7b0fc5 0xe1423288a50c6e 0x18de29b853511a2) (w 0x1e862ee86670eed 0x18de31b8bed8912 0x288a615c5770a4d 0xba45ff4c2d8afe)) (q (w 0x91412486ae97ff 0x30c61918344985f 0x30ce2bd81a50a4d 0x22fc3de83091845) (w 0x307a61ac4970932 0x14dc45a4c378c7a 0x4c39f46378c6e 0x30e645d8017001a)))) (q (q (q (w 0x188261dc6eb17fd 0x30fe3718c3d927e 0x11944568c290fd5 0x310644a88e7103e) (w 0x310e5f0895d1809 0x1492197c6dd065d 0xe142bb84630b7e 0x2f844ae8bfe8dbb)) (q (w 0x311e1718b6e988b 0x125c624c4651159 0x31362dc86389897 0x303c36e8525121e) (w 0x1b761c285d50aee 0x1fac62086cf1891 0x22f444a88e7103e 0x272c319490f8c6e))) (q (q (w 0x31062f8863d183e 0x2e92627c6eb0681 0x307c4e58b13185a 0x23cc47488210c7a) (w 0x30fc1a04ba58bb2 0x12b461fc2e7185b 0x266c39383190bde 0x2fcc4cd4c518d7a)) (q (w 0x315620e843698a7 0x1842610ca231841 0x1dec2af859f079e 0x18c426b84d9046e) (w 0x307c610857f1436 0x20842e885f10c7a 0xd0260fc8f311d2 0x19da610c7730dce))))) (q (q (q (q (w 0xea462887950d02 0x3146124824518a6 0x271c36c825f1701 0x278445687c90f2a) (w 0x207c628848b091e 0xc7c479889511ce 0x271e0d88c1f11ea 0x2e065d282c1183d)) (q (w 0x10141498049160d 0x47408f8be30172 0x47a351c7730d46 0x305c17e49f993f2) (w 0x2e845fc834107d6 0x1a5434086eb064a 0x914398893f0e76 0x207c13d87eb0492))) (q (q (w 0x2ed41f5c89511ce 0x1194456873b0dd6 0x1a545fc4b0780d6 0x17bc31187950dd6) (w 0x1ac5d08a771572 0xc94124824500ce 0x2e9649f86248c47 0x1fac19286230cf2)) (q (w 0x188e44a88e7103e 0x188c5b3cb670689 0x2c1c27583e307ca 0x11944568499175e) (w 0x9141248c528c47 0x1cc4375893f068a 0x188c5ec84eb0e76 0x207c2458495175e)))) (q (q (q (w 0x1194456889511ce 0x107c086462380da 0x2e8c21d8119064a 0x1ccc4b7873b0d02) (w 0x2fe43f54c1789d2 0x239c12282490112 0x207c44a8a770ce2 0x2fc0648b07176a)) (q (w 0x1bac3408695182e 0x1b431184e90e76 0x225440f806b00ce 0x243c0d88b8111ea) (w 0x18dc45e8465115a 0x19c63408be28c47 0x2fe21f5c73b07d6 0x1a0434a8be31742))) (q (q (w 0xc9431287950dd6 0x13ac1f183e50fd6 0x207c122824907d6 0x7121f5c89511ce) (w 0xacc17e818902ce 0xc4c18c832301da 0x1a941a28347023a 0x185a0b3c6eb0d02)) (q (w 0x2ebc5b34b078bea 0x59c39d84eb07c6 0x207c13d849907d6 0x22b413685d911ce) (w 0xfac0b34c1788ca 0x1cec340811f0192 0x207c13d8c1709d2 0x22b413685d911ce))))))))) (q (q (q (q (q (q (q (q (w 0x259c6294c1788ca 0x934122824917b2 0x1a8c3738bb4983f 0x12643e48309183e) (w 0x239c40f848b092a 0x1a8e13688f3112a 0x2fac5fc866f0111 0x91412487eb177e)) (q (w 0x301c0648167049a 0x25bc08e811f17c6 0x1ccc37586810d2a 0x305c35184e90e76) (w 0x9b423288ad0c46 0x207c13d88730bb2 0x23d446b889511ce 0x6c445e890f1702))) (q (q (w 0xfac4e341678c6e 0x11944568499092a 0x13ac1f183a887d7 0x1ba43b989750cee) (w 0xfac1a28b670dce 0x2254473881f092a 0xc7c23288ad172e 0x9242f782fc87d7)) (q (w 0xd141a08985048a 0x1cc406486eb127e 0xfac2748ba30e76 0xc7c1608465115a) (w 0x207c13d8167052e 0x243c5c088f511ce 0x59e31b81b1117a 0x2f021f5c6930299)))) (q (q (q (w 0xd143718623922e 0x19be3af85748c6f 0x16a404486270ce6 0xa6c022818f0316) (w 0x245c49f814d15de 0x3dc08e86790d22 0x8f40fd40458656 0x16e42fa852b0a4a)) (q (w 0x22630c86150ac2 0x1dea2c6c58d0c25 0x1b3a313c407081a 0x28145b746739852) (w 0x1b3e2fa86128d47 0x1b641a281b915dd 0x2e54481490f8dd6 0x2a945258184938f))) (q (q (w 0x15ec2964a05856e 0x117e2e5845f15df 0x184a5c0c9f90689 0x2e560fd8a230ac2) (w 0x2efc5d08be314ed 0x2efe2f38a26976b 0x149a5e0c0131805 0x19042bb862f0b72)) (q (w 0x18bc2dc852497d7 0x19045f5857705ae 0x127c17b89e697d7 0x29d653a834093cf) (w 0x1a4439a8c010299 0x3dc08e86790ee6 0x12640648ba297f3 0x1dcc1268ad89803))))) (q (q (q (q (w 0x3dc5fc811d008a 0x2fe64b7843c808b 0x2ef25cdc41d1735 0x1cc25dec8f1002e) (w 0x24fc5734ba5974a 0x301e3ca862495cf 0x246260bc56d0c49 0x1cdc1a24919863a)) (q (w 0x191c18489ba983f 0x314631d89809853 0x13a262bc0b91389 0x125c5d14c59892e) (w 0x317620184ec98b7 0xa3262fc49f09d1 0x13aa630c15f02b6 0x14aa631c11f0562))) (q (q (w 0x21d2632c4630b7e 0x39c00c4c67892e 0xc7c4f34c6981ca 0x6ec08e49e78bce) (w 0x245c14d4c6b853e 0xd042d48c6d8dc6 0x13a4487873a98df 0xd52022c32b008a)) (q (w 0x1794300490f81be 0x25764ae834698e3 0x188a634c0df18d1 0x8f40d44623863e) (w 0x2b62639c52b0a4a 0x14cc3f24ad98ee6 0x13de2a684f698eb 0x300231bc31f0c6d)))) (q (q (q (w 0x25c421d4c77864a 0x2e265c4828e92e3 0x314263cc0c915e1 0x26c43da4c7b87b2) (w 0x59a63ec4890932 0x259430e4c7f88da 0x179c30e496589d2 0x320e2be845c9903)) (q (w 0x32162af84c11275 0x321e15b8b711409 0x32260728ac1051d 0x21f440486730fbd) (w 0x31fc45f8a6b1172 0x191c16e467382ce 0x19cc0b388671917 0x85c56b4c8d98fe))) (q (q (w 0x17c45b88c870c26 0x2d9a643c2b70c76 0x90c56c4c8f864a 0x16041d486c70cee) (w 0x30e40fd83df080e 0x18642fa85f30ac2 0xc7c61483091362 0x125424588c10f7a)) (q (w 0x11cc4508c350932 0x202440588bb0912 0x19de32388b910fa 0x9bc61184830b89) (w 0x2e545118c3909ee 0x157c2bf857d0aee 0x1e7420a85a30d8e 0x202c45d8243049a)))))) (q (q (q (q (q (w 0x30d62f885c70c8e 0x307e5898313183d 0x31ec2e284831871 0x288c27b826f1846) (w 0x15fc2be8577172a 0x171c2f88c35183e 0x307e323880b1176 0x307c46080450fbd)) (q (w 0x32340b386730cee 0x91c60a404598fe 0x19ce27d843682cf 0xffc33bc99909d9) (w 0x3dc18e829a982b 0xd8c3798754983f 0x82c01387558aae 0xd744834c358876))) (q (q (w 0xd7648f896f0aa6 0x31fe07b831d0299 0x7625ebcbd7049d 0x64414c4c8d80c6) (w 0x64c14e4c918636 0x1abc55c865d171e 0x65c19982aa9927 0x325e2bb859c992b)) (q (w 0xaaa64cc24b068d 0x67c6074c9b832e 0x17445fb4c0f870a 0x32763b785dc97ef) (w 0x3dc55a4c9f92de 0xd7c0668440956b 0x328e29085269943 0x32962e3861b0a4a)))) (q (q (q (w 0xd02653c9750eed 0x7cc19d4ca9863e 0xfd41c74337866e 0xfd62e98b128677) (w 0x1842655c64b0c21 0x175c5ac4cad8ab2 0x181e2a9860696b3 0x168a02ac05300a9)) (q (w 0x169c22b4caf8ab6 0x13a44b184569963 0x329e65384ea92c7 0x258a659c1091209) (w 0x32de5138cb58b4e 0x32e657686ef06c5 0x612490c9210c11 0x114265dc29115a6))) (q (q (w 0x5fc2844cbd884e 0x17242f14cbf8aba 0x149416b85269983 0x330e27a850885af) (w 0x178a662c91508ad 0x13d42834cc78c82 0x2d8611f8b609993 0x2b72665c1a7164d)) (q (w 0x2dce13685cd16e6 0x3312666c6470bc5 0x13ac51f87310b4e 0x333e1ff859e947f) (w 0x13a2668c05b0359 0x13d416b4a3d947a 0xfa41f64cd38b92 0x15644a78ccc87d3))))) (q (q (q (q (w 0x253e11a81ac87db 0x2d7a66ac4130b45 0x10844b14b5f81c2 0x2f7c1a34cd7891a) (w 0x255c30f4bdf85ea 0x55c14c4cd98bce 0x3fc22c4cdb82aa 0x337e5a085dc99bb)) (q (w 0x33861a7834d19ba 0xd2c1a780cf13b9 0x338e48b876c93bb 0x339e14d8ce58bba) (w 0x13d42e24ce984c2 0x33b6130827e99d7 0x10da605cc0b0d99 0x125c5e84cef92de))) (q (q (w 0xa3c1388c0297a3 0x31c08c4cf1852a 0x33c6678845099e7 0x110267ac31d0689) (w 0x24ca67bc0c90932 0x4243ec4cf9863e 0x33ee1a7834d08b2 0x2f4267ec9bf04fd)) (q (w 0x4244b14cff993e 0x340e3b685dc9a03 0x21f2682cce110f9 0x1db448a846519ba) (w 0x1774683c34f069a 0x342e234887c9a13 0xbdc351c4a50d45 0x343e48a8cfa9a1b)))) (q (q (q (w 0x1492688ccdf08b1 0x173c2c18d138702 0x173c2bb862e9a2b 0x346617883409a2f) (w 0x177268dc17b03ad 0xb2c5e54d1d8ef2 0x2fd2165c351069e 0x2fd627a8bcb8baa)) (q (w 0x347e1a7834d08b1 0x34862be84d50c69 0x33be2ee8cef0edd 0x60a691c0d504fd) (w 0x14142284d25842e 0x34a626286169a4f 0x1c8a695c5f113d9 0x13d450347b98f72))) (q (q (w 0xb2c10082fc9a5b 0x342668488788597 0x13a2697c0cf1601 0x34c618e80f71786) (w 0x34ce372896f19ed 0x21241848a830f6d 0x33ec39186691226 0xd02541c2e3069a)) (q (w 0x34de1788d3598da 0x23e269cc24d0689 0xc7c30f4d3b8dc6 0x34fe18e898c9a7b) (w 0x524349c6930dad 0x350607b8c1f063a 0xa6a6a1c5590a11 0x10f26a2c261063e))))))) (q (q (q (q (q (q (w 0x351e1a5834f019e 0x141a6a4c2850a11 0xc7c3124d4b86d2 0x2f44687870e9a9b) (w 0xb2a5e8c47310f2 0x1ff41a2834117ba 0xb2e36c86eb111a 0x2262673c5a919cd)) (q (w 0x15f431a4d0f99fe 0x354613087049a9f 0x341643084691a09 0x26126a9c2390b31) (w 0x17726aac5e712ae 0x276c1a34d578eee 0x1b3e2ac86ce93b7 0x142a6acc2370b3d))) (q (q (w 0x33f421e4d5b89ea 0x357618f833e99fb 0x357e2ea83850a59 0x22526b0c38518e5) (w 0x21e2682cd0508ea 0x275c42484731a5e 0x1822697c861069a 0xbc413e4d6385e2)) (q (w 0x22045e888609acb 0x1b646034bd19a0a 0x259e4b38624980f 0x2f462368bd110f9) (w 0x177e2db85df051d 0x221444e85f1168d 0xd340c78533141e 0x14044424a0f90c2)))) (q (q (q (w 0x17c46288b470aa2 0x359e32383510696 0x32940b185c10525 0x33e444e85771ace) (w 0x34bc4178a0f1112 0x33c3a188490bbe 0x2c04541871b0172 0x11cc43c80ff19f6)) (q (w 0xd345e888990c8e 0x283e236887d10c2 0x2a0e2f88309168d 0x166a5e8c4070b41) (w 0x2f5a67dc5a307e6 0x34223fec88d0ffa 0x3414440886119fe 0xb2a5ebca0f112a))) (q (q (w 0x33dc3ec80f7063a 0x2f5c1a5887913ba 0x17743b7896f0ef2 0x283c44a8d051102) (w 0x21842ee8d0710c2 0x143a165ca0f112a 0x16042cd486182c6 0x2f5e1898340941f)) (q (w 0x141a682c535105d 0x16fc683c50b1a4a 0x349632589969a13 0x1842697c5d90565) (w 0x359e2f885590c7a 0x35a61a7834d08a9 0x35ae25c863f1275 0x185a6b6c19f055d))))) (q (q (q (q (w 0x4cc1a04d6f8912 0x35ce1218b789ae3 0x306a6bac4d30c5d 0x8540c14c1b89aa) (w 0x35e615a828e9aef 0x21f43ec80f91a21 0x11946bdc34f069a 0xad40bd8a2e9afb)) (q (w 0x27744248d051aff 0x25bc21e80b90596 0x21e41a585dd0ede 0xa4a682c34f1afa) (w 0x3606165826d0612 0x341668285311109 0xad444089c51a1d 0xb2c29b882f08d2))) (q (q (w 0x2e44ee88491af6 0x25bc21e80c90f6e 0xd3c1a585dd0ede 0xb82687cd7d10f2) (w 0x7ec1a485f50256 0x3604151817f0302 0x69c44c8ac1144a 0x22042958cff034a)) (q (w 0x13d46bf8469070a 0x34144448d0f110a 0x10f405c80c90f6e 0x21243b7826d12de) (w 0x35f443c89dd0bba 0x223c4008d7b0bb2 0x4ae165834b069e 0x320a226c44d0a15)))) (q (q (q (w 0x289632283ab0812 0x1cba641c9350539 0x22ac009800d002e 0x15ec128859a99ff) (w 0x772682c6191476 0xaaa687c19b04a2 0x106c6884d7b8bae 0xd422783749a23)) (q (w 0x35f62e78524889f 0x14b2520c5d71481 0x248a6c0c5770b9e 0xdc0c149238bce) (w 0x361628382131b07 0x18442dc8d878a12 0x36263238559132e 0x25926c5c4f50f19))) (q (q (w 0x2c1a6c6c4970bce 0x197a583c1fb1476 0x2b126c7c0c301ae 0x272c1fa4ac5892e) (w 0x3fc49a829a87eb 0x7ea6c8c915122e 0x18543088219059e 0x1da63b4827e9b27)) (q (w 0x365607c8cdf08ad 0x13422c4d978836 0x1db436c8915053a 0xdfa6ccc10b0ef2) (w 0xc7c4f74d9b87c2 0x54c0ab8d649b3b 0x368652489049b3f 0x24e40848da38dae)))))) (q (q (q (q (q (w 0x106c6d085ae9b4b 0x24226d0c15902ae 0xc9466f845712ae 0x1fc46bf88109b4f) (w 0x1eb26d4c5350a62 0x1a0457e811918ae 0x241448a87310e46 0xadc6d085e71046)) (q (w 0x3686236880898af 0x315c6d5c0f90f9d 0x315e6d08473100a 0x36b624f82f7144d) (w 0xb726d7c5cd1999 0x11d44064db18c76 0x4626d9c43b092e 0x13dc57c4c219842))) (q (q (w 0x315c320882695f3 0x203623a880d05ba 0x2e0262bc4731009 0x2625c0c06d049a) (w 0x317a04cc09b0272 0x39c449409b92ea 0x224e08889a08273 0x2a9a4d0c31316f1)) (q (w 0x5cc0bd81fb09ee 0xa32553c81902a2 0x36d615a826d059e 0x2f962ee8be5023d) (w 0x83c0ef8db780c6 0x2a9c6da81fb051a 0x2e440c8151015a 0xabc0cf88ff16ca)))) (q (q (q (w 0x203440f82b504da 0x7ec1078b88954f 0x5e401581df1b6a 0x23fc0ce8aa70e12) (w 0x20640a882af16ca 0x76a553c2b504da 0x355a6dac1790056 0x36e608c8d578cfe)) (q (w 0x207c5538dbb81da 0x369a553c0b9101a 0x36f63e78da781f2 0x174c2ec88271012) (w 0x2a9e406881f154e 0x16c0cf8af90225 0xd0418989ad0556 0x139c2ee87790dd6))) (q (q (w 0xad4136815105c6 0x174c2298aa71afe 0x207c3e78da7104e 0xad4136828f101a) (w 0x209c2e98c95154e 0x207c13687cf1b4e 0x1c2202dc2b5101a 0x2a9c157810f1136)) (q (w 0x9b42ec82b51126 0x67c6d4881489cf 0x207c02d880909ce 0x242202dcaa7101a) (w 0x104c2ce44e7927e 0x2be60d28b34954f 0x1fc259acdbd103d 0x203440f805b0a6a))))) (q (q (q (q (w 0x20442bd8af8992b 0x325440a85d70a6e 0x16c3f8880d103e 0x2d5e1c28b56992b) (w 0x1d6a6d4c5371022 0x297c00b475b8dda 0x141c6018367085a 0x208a6dec5590a12)) (q (w 0x15b42bc8dbd1902 0x2fdc0d38525104e 0x175c40c8da9070a 0x205429b881109ea) (w 0x32044134da98a6a 0x5a6dec56d0aee 0x156c38481fb0bf6 0x281c283818102fe))) (q (q (w 0x1c1420d880506d2 0x20640a881570bca 0x149c0d38c9502b2 0x204427a85250702) (w 0x14d440a85d70a6e 0x16c3f8880d103e 0x1c2620c845482b3 0x14941bb81590b8a)) (q (w 0x205427a85d71b7a 0x20446d488090a6a 0x207c02d87f10a6e 0x10da0acc26d101a) (w 0x20142fa841b1ade 0x5fc1ad836903f6 0x288c2ac85090a0e 0x36a440481591046)))) (q (q (q (w 0x1db44b78915127e 0x20640a885dd0ede 0x204427a8c9504da 0x1fc429a88150a6e) (w 0x16e406881f00b6 0x2fda0a8c68b08ad 0x1b408f415989ea 0x1fc62ac8cc28d17)) (q (w 0x16c3fc80ff1209 0xa7436b8a4918ae 0x1fe40ab815501fe 0x2b7a0aacda100b6) (w 0x6c4160480d82fe 0x15dc2e78b129023 0x336c18e87ce902b 0x1fe40aa881f19ca))) (q (q (w 0xffc275405b80b6 0x1f3e24b893c82ab 0x367a3fcc19b15dd 0x206602d87f51372) (w 0x2f4249ec36908a1 0x11cc40f4aef8afa 0x201440c876f0bba 0x2f462bb8ca49033)) (q (w 0x36ca64ac2730555 0x106c58786cd13a6 0x206402d87f5019e 0x33964d48b0e99b7) (w 0x1fd440c8cdb103e 0xae42f1481980b6 0x36ac08c4cdb8b9a 0x2c3c366867f019e)))))))) (q (q (q (q (q (q (q (w 0x315c587c05b0fea 0x367e4d4827c98af 0x12b26d4c3250681 0x315c59a4dab8782) (w 0xf842d38454966b 0x175c57c4db397fa 0x315c4d4881e95f3 0x131431e861498af)) (q (w 0x9f406382e30f5a 0x209c2f88c570502 0x20140a98157166a 0x1fd440c8823161e) (w 0x55e6d0815380b6 0x166c2d183f30b0d 0x1eb62fa8a4087e7 0x1862402cce51009))) (q (q (w 0x119440248198ac2 0x55c40f81531012 0x1bfa02dc05b0fea 0xd44380415386a2) (w 0xd461a884f282af 0x2dca227c3d3089d 0x18f440a44f3856e 0x1c062e78cc68dff)) (q (w 0x2faa3fac2b51135 0x172416b48058b9e 0x20262e78b4485af 0xfb240ac5c919d5) (w 0x176444943ed8c8e 0x208e31e8a82903f 0xd72413c5f110c5 0x17c463d435d8942)))) (q (q (q (w 0x224e1da8a2490c7 0x2e1244dc5d31881 0xecc2704a258b62 0x16cc29644df89be) (w 0x171c66344e18a52 0x14b631d88628a53 0x218e29a853711a1 0x4fa541c16b1355)) (q (w 0xea21ebc3d307ae 0x2eda587c48b092a 0x349a59ac05b018a 0x185430c8bef0b76) (w 0x2d160728309098a 0x16045b9c0171781 0x6140e783990b42 0xa3c0fd803707aa))) (q (q (w 0x17cc0ad821708a2 0x153c2dd85bd0bea 0xc244d88bef0c32 0xa025c2c4c501ca) (w 0x16c65c4bb782de 0x158412c85a29783 0x26fe4df828297d7 0x184c24482e30876)) (q (w 0x12dc4d84bef8c22 0xe642cc4c418be6 0x31ee27b85c498af 0x32e648b89151905) (w 0x331e21180f308b1 0x24b608c892d1209 0x16b4302897b1641 0x1ff435c497b8b52))))) (q (q (q (q (w 0x46a35cc05b049e 0x235460447fd81fe 0x33962e985c49813 0xc1c30c4d278be2) (w 0x12ec6044da18ac2 0x364c5be4dbd895e 0x133c50d857f0432 0x2624308855f1812)) (q (w 0x204c46a8c1b1b7a 0x27c37a4dbd8be2 0x1bd602d811f023a 0x21126dfc0f308ad) (w 0xde450f4dc18a6e 0x16c482845501e6 0x243e073890e943f 0x118a6e1c39308a1))) (q (q (w 0xa72231c5d10856 0x10da6e2c10304d2 0x247c4b784a11542 0xe41ed80869543) (w 0x9b46bc40398892 0xf6e4fb85dc810f 0xc7c1308c6d067d 0x31b62f6861c93ef)) (q (w 0x115a6bcc0f902a1 0x339c30f4dc781f2 0x372e37e837e9b93 0x1142488c2631221) (w 0x3e408e4dcd8b7e 0x13ac1e084e89b9f 0x1c7602d871c9ba3 0x1daa599c05b1665)))) (q (q (q (w 0x16c576476b80b6 0x1602d800495db 0x197a32ac05b0ca9 0x16c53b465f80b6) (w 0x197602d865c94ef 0x1ac2357c05b0d5d 0x16c55c46b180b6 0x196e02d865a9573)) (q (w 0x79a353c05b0d4d 0x16c5c541e780b6 0x43602d810c9717 0x266a629c05b18a5) (w 0x16c354499b80b6 0x30be02d8c2e8d53 0x2ed217ec05b05f9 0x16c2024bb580b6))) (q (q (w 0x1b6e02d86da880b 0x324a5c7c05b171d 0x16c3b44c9380b6 0x16e02d8d8e8ed3) (w 0x363e12183ff0b45 0x336a6e9c647115d 0x2b945344dd58c8e 0x37441d44dd7864a)) (q (w 0x197435081949bb3 0x21ac298886c8d43 0x377636087289bb7 0x10c32f4ddf9b56) (w 0x4c406081490296 0x10c0a540c181a2 0x30c02d81290292 0x1a2439380c11b56)))))) (q (q (q (q (q (w 0x37441f183a90d7a 0x1a442a184e909d6 0x10e37489750dc6 0x30645a8d2d116d) (w 0x27642ee88950085 0x240c31283410dce 0xc9431085ef13c2 0x197435740d19bae)) (q (w 0x2f64125899a8263 0x21f423388788497 0x24544b78d691a8e 0xd0437186e50086) (w 0x18842f78dd701a2 0xc94312890313c2 0x34649482ae8087 0x29426ebc0cf14d1))) (q (q (w 0x5ac41a4de189ea 0x313c3ca4de3916a 0x1672021c3250086 0x19b26f2c217041a) (w 0x1a726f3c06f15da 0x2fa26f4c1710cba 0x197453b86af0d06 0x178c2e3887697d3)) (q (w 0x122c52c4deb99b6 0x171c2e488e49bdb 0x37c607f892c9bdf 0x5c00680130eb9) (w 0x10342cc4df39192 0x197c1d44df58abe 0xd1c18a8c2e9bef 0x15642d14df98682)))) (q (q (q (w 0x37f60b582809bf7 0x37fe0ee802d03ad 0x1384555c15d1555 0x9fc0128de89c03) (w 0x3e44964de984fa 0x381615a8aa49c07 0x18e2703c2250ae9 0x34fc14d4e099396)) (q (w 0xbbc6914e0b863a 0x35b62eb8d6c9a47 0x114209cc2b50271 0x17041704e0d81ce) (w 0x3fc14d4e0f8b72 0x25bc5454e1184c2 0x2a2e3bc876f0cd2 0x352a6f0c5d71bc1))) (q (q (w 0x2942709c54d0a92 0x2b43704a518bae 0x153c5c4828f0b8a 0x1bb41bf46e18a9a) (w 0x2ccc30f46ed957e 0x2b8e0c78ae29c2b 0x33461558cd10559 0x138270bc5cf0c61)) (q (w 0x3fc65c4e1986ee 0x387607f845a9c37 0x2c126e5c65f1b95 0x1f1a582c2b306ee) (w 0x29fa3e3c8ed1a52 0x1de43b686d9122a 0xddc43880ff0bba 0x149c2928189033e))))) (q (q (q (q (w 0x152c2a68bcb1176 0x14246c185069797 0x388608184569c3f 0x232432684170b31) (w 0x15242a582d71c47 0xe1445d4e258a9a 0x21c418f8b789c4f 0x384c29b88d49c53)) (q (w 0x245422a841b1156 0x42431b4e138eda 0x23c443888bb0fd2 0x14946be85d70baa) (w 0x38ae121854d0a96 0x116a31bc0ff0c6d 0xb8c4ed4e2d99f2 0x23a470985dc9c5f))) (q (q (w 0x38ac71383771c4a 0x7d40f7825d107e 0x173c4d086389c27 0x23544c185089c4b) (w 0x15342a481f903ea 0x15342a58a509307 0x23a44788e2914a3 0x90c2a6854b05ae)) (q (w 0x2b9a713ce131192 0x2b9e3bc876d0db2 0x38947134e298bba 0x153c46482d711d2) (w 0x3896121854d0a96 0x1b6407f8ba719b9 0x389e3b689150ef2 0xc7c47885cf0c71)))) (q (q (q (w 0x35cc2a5854f0626 0x38c623a88e88c73 0x21c231cce250c72 0x18e6709863914a2) (w 0x1db448a893f135d 0x23c4474831f0bba 0x38a24d7c5cf0b92 0x186c26d8e31063e)) (q (w 0x294443883b9076a 0x14845e588e8876b 0xe140c48523076a 0xed67098e2b0c72) (w 0x21c41da89af0a4d 0xddc1c28a511176 0x15342a58e131c56 0x136e18e87e8876b))) (q (q (w 0xb8c17782f10f8d 0x1102290c5490a9e 0x185c1ad8489019e 0x148447688ab0a0e) (w 0x153c4fe82e305e2 0x1de4375854d0a92 0x14862ee876f12de 0x237c290853111a9)) (q (w 0x9b41554521876a 0x216429889828a47 0x14861da88df0a42 0x152c2a785d11ae9) (w 0x2c4c66d83348c73 0x7e40fa854b0c76 0x316445541f98b8e 0x384443847c791da))))))) (q (q (q (q (q (q (w 0x1f1c2338cdb1176 0x1b8c374891712ea 0x216418982f1067e 0x152c2a789d70c62) (w 0x7e447685c70486 0x8bc4cd41f98c82 0x14840fc88e88f8f 0x1fa40678e0283f3)) (q (w 0x18e445588591176 0x2324321847113ae 0x148447485c703f2 0x9b44de82ae83f3) (w 0x148471846398b9a 0x18dc23688ba8c87 0xbb435849838486 0x15bc58789af85ca))) (q (q (w 0x2d9c5d18a690ae2 0xaa4157831304be 0x2164067892d01da 0x14fc23688bb0c72) (w 0xed446f8243111e 0x173415c88ab1192 0x23c4321898310e2 0x11cc29088e903f2)) (q (w 0x1fa20fcc52111d2 0x1934464452181ee 0x190e55b88c88a7f 0x17843f4c4150b31) (w 0x7bc12e85490a96 0x1e1442c498383ea 0x21c44768639092e 0x22ec2cc86370c8e)))) (q (q (q (w 0x11cc23684151156 0x97412185490a96 0x7e44c181f503de 0x9742a4854b1c46) (w 0x18e60fa81ef03f2 0x23a24c1c65f0df9 0xed446f883f0a6a 0x266a31cc1f90c72)) (q (w 0x3b415949bd85ea 0x26ca528c31313fb 0x19142cc49b38486 0x15242a584171797) (w 0xed429a88de9aeb 0x26d2709c1f9107e 0x18c42cc831307fe 0x384c47485c70c82))) (q (q (w 0x18e44788d751192 0x153c0f781f904ba 0x90c2a481f50a96 0x17a4248860083f3) (w 0x26d607c89048c73 0x153c17182f11691 0x71c2844b498a92 0x35d60fc854d0a92)) (q (w 0x276a3b0c6b10ec1 0x35d446a4e1385e2 0x237c29a8531107e 0x11b4218483f876a) (w 0x171422280ad1aeb 0x6bc2e6826d1562 0x15341dc81f50a9e 0x20fc47481c7076a))))) (q (q (q (q (w 0x14844fd4e2383f2 0x388c0ce88710486 0x148617180b903f2 0x21c40c48243131d) (w 0xa3412f8e23033a 0x7e40e581c70a42 0x388c0ce887109b6 0x190447844db83f2)) (q (w 0x21c40c482431462 0x275c12f8e23033a 0x72c26d82910b6e 0x20fc47481f9038e) (w 0x148623a864289b7 0x171c07f89f711e1 0x336c2f18b4910e2 0x23a426d88590486))) (q (q (w 0x190e0fc81cb107e 0x190c45d85cb0bc5 0x7e40e5883f11d2 0x20fc23688e88c87) (w 0x27de55b88ec931f 0x21644fdc0cf14b1 0x263c45d841b09b6 0x125c32388ec89b7)) (q (w 0x190c41f88e909b6 0x263e23988aa89b7 0x14fc41f88e909b6 0x136e321883f11d2) (w 0x9742a4854b0fd1 0x7be0f784db03ea 0x193432389f71191 0x7be41f88e903de)))) (q (q (q (w 0x21641368d750b89 0xee42a7843303de 0x17340d6800f0a9a 0x7e40fa84db0356) (w 0x263c41f88e9076a 0x23220d5c83f11d2 0x263470841ef88ea 0x152c0d5859a83eb)) (q (w 0x179c30141f98a92 0x24d43ff8624876b 0xee607f831f19f2 0x7e226dc64703f1) (w 0x2e5c70a453f8c82 0x9b427986e08a9f 0x153c189831f10e2 0x24fc5b78bdf05c6))) (q (q (w 0x1cc4375891f06ba 0xffc276873b0e66 0x125c46f8c450b3a 0x15342a4854b05ae) (w 0x23c42f381ab111e 0x11cc45584db11da 0x16720f7c1ef0a7e 0x7bc46a85070732)) (q (w 0x6ac2a685490a96 0x11cc29088aa83df 0x7bc42c84db11da 0x24d428d8a1c83df) (w 0xc7c1dc8cf91c5a 0x21c445d852181fe 0x17242e685cb11be 0x14fc47885e703de)))))) (q (q (q (q (q (w 0x2cca0f7c4db11da 0x17840f744db891a 0x58c14141ef83f2 0x14fe20d843683f3) (w 0x24cc2a6c9350ffd 0xc7c2a7c0ff13fe 0x190e0b5827c8b97 0x1b8606580bd1925)) (q (w 0x4623f4cb8f1571 0x98c13e47ff81e2 0x21662b7861c907f 0x30ba438c65b0ea1) (w 0x329c2ee488f8cba 0x167445dc3ff1157 0x23a40d585490a96 0x33c14141ef83de))) (q (q (w 0x7bc55388c891ab 0x6ae0d585490a96 0x29da0f7c97509d5 0x276a2a4cab9031a) (w 0x3f432f454b85ea 0xbac30148c981e6 0xd6c4ef48df8bd6 0x23b606789aa91d3)) (q (w 0x23c6020803f14fd 0x1a9c34f498d81fe 0xc64357498f832a 0x106c55049f78646) (w 0x28c60c4829e943b 0x29fe6f481ff04f9 0x1df25a4c3e31335 0x3172622c109126a)))) (q (q (q (w 0x6cc51c4c5d8936 0x62451c41b3867e 0x3f408d4ca78626 0xbdc5ae4d7580ce) (w 0x260e4c18d9a96bb 0x1acc16682c7067d 0x27b632589ec9bd3 0x1f0c4718d2b11c9)) (q (w 0x174c6de4d2b918a 0x21ac46188d911b6 0x192c25f8aca9b7b 0x38561f38c809597) (w 0x1ca42554e2388aa 0x104c23b44ab8d82 0x114c1bb8acd073e 0x38a66cd84549c4b))) (q (q (w 0x38ae07e80670239 0x38c624885e907b5 0x180a719c0f90fa5 0xb343594e358aaa) (w 0x6942bd84e0859b 0x38e64648b0e9c6f 0x38ee30b85e50c39 0x180a71ec9890fc1)) (q (w 0x8c5e04e3f8bd6 0x390e011811e9c83 0xa0a722c51b053d 0x151c5364e478bfe) (w 0xbbc1414e498a82 0x393606787d49c97 0x1f52727c0170ec5 0x394e0678e5181f2))))) (q (q (q (q (w 0x393e00680131c9d 0xa0a72ac3e109d5 0x38d272bc2ed02da 0x305c2704e3585ea) (w 0x39662f88cac982f 0x217442f88530c7e 0xba471f4e5b90a2 0x39761f38e3a9c7f)) (q (w 0x14aa5b4c1ab16d1 0x304c1564e5f834e 0x1d92609c5b10bca 0xa0a730c5470a8a) (w 0xc9a731c16505da 0x2f6427543278bde 0x17bc16286209ccb 0x15dc27a8d7c9ccf))) (q (q (w 0x39ae2e982b29cd3 0x39b62508491157d 0x39be46184bf0f81 0x20fa738c5590a1d) (w 0xc8455c483f85d6 0xf1c5e04e73862e 0x143273ac43b087a 0x16a43004e778c1e)) (q (w 0x214c6b3885c9cf3 0x36044714e7b90be 0xb8c0fc8a2c9cfb 0x26720fcc559132e) (w 0x16cc5be8a1b059e 0x39c4283815b0426 0x6ac2f88b470ab2 0xbe0178d76933b)))) (q (q (q (w 0x30aa6bbc5771c2d 0x1a72615c5cf09ea 0x3a061b18e7f8de6 0x12bc25d8c1b1c9d) (w 0x214442f863f1cb6 0x16e42834e4f8356 0x3a0e0138dca9cb7 0x1d9a0fdc1ab03f5)) (q (w 0x6ac54c47678356 0x28ee0d58a3a9533 0x1172560c1ab1581 0x6ac4db445d8356) (w 0x272e0d589ca936f 0x2dc2511c1ab1445 0x6ac43d4b718356 0x360d5800c90f7))) (q (q (w 0x5a009c1ab0025 0x6ac41840178356 0x226e0d5889a9063 0x2e52044c1ab0111) (w 0x6ac6444b958356 0x321e0d58c869913 0xfd26c9c1ab1b25 0x6ac68243f58356)) (q (w 0x2c1e0d58b069a0b 0x38225b9c1ab16e5 0x6ac7004e098356 0x6ae0d58aaa9c03) (w 0x205a555cbc911d5 0x57440988291856 0x3a1e00687629d0b 0x35f2744c31b0d5d)))))))))) (q (q (q (q (q (q (w 0x5c3a04e8b8aee 0x5c39c4e8d801a 0x5c009874a9d1f 0x9846cc4e91801a) (w 0x15fc5a94d9980b6 0x5c0098e869d27 0x3a562ae85089d0f 0x56c1484e9782ee)) (q (w 0x15742874e9982be 0x5c3924e9b82ee 0x2dc40434e9d801a 0x16dc137888a9d3f) (w 0x3a8606788469117 0x9f26ccc41b1b31 0x4c7474ea38b52 0xbb43574e8f801a))) (q (q (w 0x33c4284ea585ca 0x3aa675186049d4f 0x2672755c57f1445 0x33c429499d8c7a) (w 0x3abe176899a9d5b 0x356a758c25b03b9 0x272c64d4eb382f6 0x57454b82ae9937)) (q (w 0x3ad6032811c952f 0x7ea75bc0f90231 0x76475cc25104ae 0x3af607c8cf29d77) (w 0x381275fc69702e1 0x25d462c4e0582f6 0x2c4c1fc84dc9d83 0x8e45114ec38e26)))) (q (q (q (w 0x10346fa86130b46 0x15fc2cf4ec58abe 0xf3c1808a231d72 0x17c42af86110c26) (w 0x5c00980189d8f 0x329c37f4ec9801a 0x35fc4614ca79b02 0x27943fd4ecb90a2)) (q (w 0x11fa4f2c15f02ba 0x1cc1cf447f8bd2 0x3b3e0148e749d9b 0x3b46176816d04f9) (w 0x166a769c1ff068d 0x3a7276ac57704ae 0x4c7464e9d8026 0x3b6658f87cc9daf))) (q (q (w 0x2e406489c50f99 0x3b7607c87ee9db7 0x1e3276fc26d1ad9 0x652770cd6d0b82) (w 0xf841d44ee3844e 0x13ac5ce8dd11192 0x24aa772c34d019a 0x772773c7790d02)) (q (w 0x17d40fd4ee99d72 0x2fc066865e9dd7 0x238c4e287c29ddb 0x23644e287c09ddf) (w 0x288c11b81d49de3 0x3b2e76588689de7 0x3ba277acda70fa9 0x3b846b6839704e6))))) (q (q (q (q (w 0x381c19f4d6d833e 0x2f3c19f4e078c3e 0x3ba62ac8e5a9dc3 0x81c0b84ef7995a) (w 0x3bee1408ef984fe 0x1f3277ec0c90f91 0x3243df4eff8192 0x3c0e07e865c9e03)) (q (w 0x25d44828ee508a9 0x2db2772c41b1492 0x3c163f58b6d81f2 0x25c2255c3c70955) (w 0x106c4b8cafd0932 0x3bce1458ef29e0f 0x2aee2f382f71575 0x3ac256fc17715bd))) (q (q (w 0x15ec2934eb180f2 0x12c6258877a9e13 0x3c2e128819903b9 0x167a585cb0b1641) (w 0x288c30782510b02 0x3c3e67c89049e1b 0x32b2788c1090fd5 0x159c0fd4f138c96)) (q (w 0x3c5e1ba839e9e2b 0x3b361c184071d99 0x3c662e3863b13ad 0x1fe278dc3231205) (w 0x7ea78ecd0f072e 0xa3c14a826f02e6 0x1382790cac11e3f 0x6844f583890b22)))) (q (q (q (w 0x3c964c6811c9e47 0x1ce2793c4971619 0x3372794c0e101b6 0x3fc7874f2b86ee) (w 0x1faa797c8471e5b 0x21cc798c31f1286 0x46c011843c9e67 0x2b6656c811c9e6b)) (q (w 0x1faa79bc31d0fa9 0x10247864f3981f2 0x12c625e84b09e77 0x3cf62bf825116a5) (w 0x3cfe2ad83670a1d 0x3d0626784d50ef5 0x3a1a7a1c4991619 0x3b827a2c4af0976))) (q (q (w 0x5bc3b48ee18646 0x1c5c33482831cae 0x10f45c686e50f1e 0xc7c4a187ec9e8f) (w 0x13827a4c8751287 0xdb42874f4b8ada 0x3c1447a4f4d82fa 0x3d3e49a827e9e0b)) (q (w 0x2e327a8cbd70559 0x2db43eb4f538052 0x3d5e2d9850a9eab 0x1f827acc91f1ac5) (w 0x2cc41aa4f5b96da 0x3d7e06a8f069ebb 0x2fe27b0ce030fd9 0x12444cd4bf986b6)))))) (q (q (q (w 0x21c42ab4f638942 0x25b64b687ea90e3 0x13927b2ca771ce5 0x24547a74e299c52) (w 0x46433d86791372 0x27e64fc83409e9f 0x2472368c0ff0da1 0xe5c0ee491d863a)) (q (w 0x230a7b3c19f0f1a 0x11d44344f6988ea 0xdf41bc8df69ed7 0x3d2e1bb8f4a9bef) (w 0x314a798cf3111e9 0x53431283e50462 0x1c8c52486950f26 0x28fc4b189050782))) (w 0x3db61928b970836 0xa0473a80290879 0x7b7c9b912de 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(23,98967322140813),(24,108313439240333),(28,4482939936853616213817596201468037),(33,572010483016966175),(34,1026920227353051177),(42,1108012517093875847),(45,15089819494550180372486),(48,7932847631706153353351),(64,71333560125763489279221905),(67,846777347407683732),(68,633901773749043862782241898658),(76,62870636581021727692275848),(77,235853633560605),(89,100067639189659),(91,7748447747163028619411),(96,7896165820435117408342),(104,74357719596911461265621142),(134,212945636025492529259076435972),(146,85837127803408787481796628),(147,10404224882845128286229),(149,991299),(150,66498963579883003948712076),(152,262463237744553761983627837444),(156,7859137233649826865285),(168,14094852773213029195798),(169,218259904036963),(170,23624032353),(171,224307217989731),(172,140203236565207),(179,175925014814737),(184,10773348923201055662084),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(202,10847144907794660253702),(212,819750800968704134),(213,1040433780048076967),(214,1035923583082487942),(215,1035927981531652230),(217,792375319181330021054232731685),(243,1806001728584532012),(247,28790497360),(250,391847256468676661),(252,762648444787333532176175505428),(253,102266259734690),(264,140753461969069),(269,227057674412070),(276,1396146124410445839),(278,1387138925356941332),(281,128452426897000134244352014),(293,2150158271677774314969489413120046),(309,15089697890763104739346),(316,837769598330101906),(340,855785096552431766),(344,2892057),(357,1491011),(358,14905252968024146075666),(361,1135011022027194523),(363,1121527164602957921),(366,140754199961781),(367,1108009767241474203),(382,307041168527758110209454997532),(391,1441220602986995729),(403,210015244214303),(407,120897230824728158263427102),(411,17047216310),(413,1035950524204638342),(420,80273342496835),(424,216060880781411),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,1878069770868924493),(432,1459212463857246212),(433,1459221259950268420),(442,1026937276964839556),(447,1468229558850871302),(455,1035945575865442438),(466,184724061036560),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(474,1711437685778645052),(475,986377388634980484),(476,69826371051575),(477,119860593524899),(488,140753461944496),(491,7564052382712339865754),(492,9445872513899875115196),(493,563017031751532604),(500,8377581055865997461109547511439430),(501,1932078327082958862),(502,1139547610292125880),(503,9445804942310728138925),(505,9445877009802451091630),(506,77380661434355418943291554),(514,20605184100368234123130393486312914948),(536,981902380739747986),(540,29319845718424222238801940),(543,227806659927749087301724176396),(550,1031448573777313941),(551,125359158239381),(558,9445868003702574022860),(559,9187518998430524686487),(561,9408839397120100843670),(574,1585320401255923739),(575,15385147558010829815834),(597,2515281263158786803703399991230492),(600,9150598491985956544632),(621,21104030009139818081447655068085469228),(623,139653010940118),(624,130857387475110),(627,227057674641470),(633,1121500773102297223),(635,15436906723),(655,15385147558008749203476),(656,572024229798273079),(657,9076653869361651949734),(660,17114800312),(662,1148557009912176828),(671,1531274456680013892),(676,17613609726801645310645872814238875652),(677,68727597301805),(678,14131746239366994255894),(679,572025877991768119),(683,1639370194458083372),(689,139654687866976),(692,27917795388),(693,1135037413527748780),(698,1648378493358686254),(707,1144045712428351662),(710,9445872513900009193649),(727,1927607717301207090),(741,69827377684535),(751,1121532109519233172),(771,114852565098902885036040252),(785,227057674412054),(787,136354073288824),(794,1153061708313116862),(795,69824827285552),(796,1711436585126027349),(801,11363649245956354228265),(808,270245118055989268),(809,12545173132139743846429),(810,1769950938648330244),(811,436896997980028950),(812,9076653869361651695667),(813,1751958533056086060),(814,1823994134176776196),(815,1842008532686258180),(816,1134975281657331720),(817,175925887311881),(818,66497856748212035271245852),(819,28790497372),(820,3547445),(821,990909030104334357),(823,1819515279198765102),(824,238049972002821),(825,12544276918013390397522),(827,66526963794000),(830,9224480046622218576019),(831,3514649),(832,3547417),(835,3318043),(836,3350811),(837,153934379515921),(838,3514653),(839,3547421),(840,3383583),(841,2547999),(842,3547423),(844,3219749),(845,3252517),(848,252559716987521837668862312452),(849,4686035991409052844061),(850,3547433),(851,1769972931565568044),(852,262462330902642123870004674578),(853,1387176309222187028),(854,14757656497436332810258),(855,1819512527466643500),(856,1842030525603495980),(857,14905230450026009223186),(860,1176501089039917271056484411686916),(861,11252991316006586122306),(862,14352044320389790793794),(863,14499618272979467206722),(864,14794766178158820032578),(865,14942340130748496445506),(867,1139547610896007344),(868,4612100396326377136148),(871,1153060608197230779),(872,12214525975),(874,3137847),(876,3547447),(877,207993875794555023565875363844),(878,1148544913472413864),(879,3350847),(880,421967749342159459622661977500297076244501),(885,3547457),(886,262474119257666047147430658054),(888,262473514794756239832709087236),(889,3318085),(890,10330555025432120459270),(891,3252585),(892,3285319),(893,3318087),(895,140204712976574),(896,140204444541112),(897,1396146124611698710),(898,1878068121400131634),(899,3318109),(900,188030649032774),(901,80273342496875),(904,1396146124611698719),(905,9445881522749001416894),(906,9076816018191838306482),(908,562984041838952484),(910,115457101795689243911766060),(912,1878069772278399068),(914,756685010740740136),(917,1026900988382969956),(919,954843394345042004),(923,21542740060),(924,1134987379439861884),(926,1143994578694602878),(927,963850593599782998),(928,819735405523927094),(929,3416421),(930,3481957),(931,3481959),(933,1035908187637710950),(938,4021840609817492029444),(941,3006791),(942,1008886589873487968),(944,1652879341253935148),(945,810728206269186100),(946,1860053722890649650),(947,8523251547150365327510),(948,51177427936563469212387987540404125700),(949,51177427936563469212387987541813526534),(952,3121529),(953,3449113),(957,1117012568181407864),(958,1396163716932059167),(960,436899747228860438),(961,1040455772025577638),(962,68725651447861),(965,210015244730399),(966,1040455772025577641),(976,8120967260),(982,9335092957069864034487),(988,1544768760739938326),(995,2251609936497372893390938420232236),(999,12544348973408069525524),(1005,80273342496798),(1012,262463237744594295481530769412),(1016,139103724937380),(1018,824258248953725061),(1020,1108012515215138985),(1022,1261055728110698504),(1023,153935319040019),(1025,633901773121805018081938186396),(1026,1148554809681100897),(1028,1148544913740587177),(1030,1139536614974202029),(1032,136351858475049),(1034,9224493560170953719986),(1036,1153060607593250989),(1038,1153052361860325581),(1039,7932928714643804070023),(1041,1148557008569802909),(1043,9408969982265559056532),(1048,1148541615004549255),(1055,1387177408666705956),(1061,9445872513899875238061),(1068,1720444884832018511),(1072,129757741613093),(1073,126459139006505),(1080,32947139744644019507281964),(1085,77075810226508334890238102),(1087,69827109027871),(1089,572023676686557213),(1091,1153061708178972848),(1093,77380661434346622783234227),(1095,262463237744567271133242507268),(1096,1396163716932083743),(1097,1148556458747240655),(1099,1116972980930379896),(1101,9408979010355669147810),(1103,98966516506685),(1109,8120967248),(1117,14026743905),(1124,1842020080779714564),(1130,1387155418501259300),(1135,1711436585125765173),(1140,887275652884635668),(1142,544982287847432228),(1144,103374594950219899986845703),(1148,175925887426591),(1149,1540287703248683087),(1150,626473226892776360600414953525),(1151,9076653869361651949718),(1152,6936804533563372576901),(1153,210015244755006),(1154,188022327517206),(1155,114860497212369227316109380),(1156,210015244410942),(1157,154487222747158),(1158,47833453608968),(1159,7859209291242790887558),(1160,1387155418501308469),(1161,1387155418501275701),(1162,3383639),(1163,3383607),(1164,30239120154632),(1165,279253417023684628),(1166,382836208453279766),(1167,3416445),(1168,4612172460519632535612),(1169,572025879401341020),(1170,563017030409396301),(1171,1400667318371532822),(1172,130857387319462),(1173,153937466810388),(1174,47834460241940),(1175,154487222845462),(1176,14094708658021731852310),(1177,1544804495337644054),(1178,188022327238678),(1179,1396149973036736534),(1180,11437373172956055117855),(1181,1153061709319864540),(1182,1031445275242807444),(1183,3383679),(1184,4686036011753104982076),(1185,9297731038477850157111),(1186,1387141674136125469),(1187,169330361147421),(1188,188022327394335),(1189,1148557009912430812),(1190,1067452076055625780),(1191,1035925232349929606),(1192,136901277941812),(1193,98964100251700),(1194,3137913),(1195,3137657),(1196,2810165),(1197,3394592769464081088532),(1198,25568968752),(1199,274854729019115366590001463342),(1200,1153061709319733436),(1201,436899747228958742),(1202,572024230268117084),(1203,572017632325795902),(1204,391859901523591188),(1205,37783433354932895502188564),(1206,74957828426530855745658900),(1207,3416405),(1208,436895898602283028),(1209,139103590695108),(1210,3514721),(1211,53332488470588),(1212,76169374120719644240347284),(1213,37782326446705681365180436),(1214,1153060609606778941),(1215,1148555905367113890),(1216,1153061709319864508),(1217,30830597092504843537399812),(1218,210015244730423),(1219,2810177),(1220,1148557008301686972),(1221,1026943868463800416),(1222,12618969110134265028615),(1223,262474118076930293647676858374),(1224,1112492474403037332),(1225,945882303675257345175426809886),(1226,136905774579798),(1227,1153060608197492924),(1228,2891897),(1229,262470492037476332793191841836),(1230,1148557008570138820),(1231,1148549309102653602),(1232,12818784304),(1233,846777897163399315),(1234,959370087072440467),(1235,3088693),(1236,2531449),(1237,544965795038658580),(1238,9408695262688423854230),(1239,1842030525804879918),(1240,9445872513898734067869),(1241,21476401329),(1242,188022327517215),(1243,105015844151461),(1244,3416373),(1245,1153060606586618013),(1246,2535563670948496279326199804018734),(1247,1535760461839237140),(1248,25692699239112873404039188),(1249,1071983718196240553),(1250,9334881264245931221140),(1251,572025878663102526),(1252,7010591510958125162646),(1253,1148522920622260386),(1254,3137857),(1255,69827377365023),(1256,69219120699700039325655188),(1257,3514709),(1258,140204713124024),(1259,1153058410314768553),(1260,3449209),(1261,8120664112),(1262,66526158282805),(1263,544983389372448788),(1264,210015244476478),(1265,569516195697485668369336287366),(1266,1148519070989205558),(1267,572025878662799389),(1268,1531270607113969684),(1269,1040432680804884615),(1270,1139548159779184797),(1271,14094852773211485487126),(1272,7932928714643804045462),(1273,6715317457704702353462),(1274,1860016886029533206),(1275,1819524075560099884),(1276,34088887156744),(1277,436899747094741045),(1278,9076653868811560468503),(1279,210015244754999),(1280,1396185707164614694),(1281,571990141716283430),(1282,75264044833085625088704680),(1283,125909249728676),(1284,9076816018191502762162),(1285,1387154318989631508),(1286,2576140874392781259207890914787391),(1287,1153051260871901359),(1288,175930249445405),(1289,3449175),(1290,4686022481711024300054),(1291,210562315862086),(1292,175930383663135),(1293,9445881522749001547998),(1294,15385147574503235821645),(1295,465523892308099012833678752973926841761796),(1296,1711498158918287452),(1297,1139514621721690274),(1298,115461677079162465094197310),(1299,563017030140919868),(1300,1387141674270367780),(1301,238718270457413640),(1302,77380587570812985120686244),(1303,828762948898160788),(1304,1396207697866973206),(1305,1139536614974398660),(1306,175930383720496),(1307,9335160511064274591891),(1308,1396149973036736550),(1309,1139514621251829917),(1310,572024229395660862),(1311,4685909891720205819926),(1312,9224412492627606724791),(1313,102767402561894836414881874),(1314,27918082140),(1315,25569271900),(1316,3514711),(1317,1121499673590669445),(1318,27649646684),(1319,563003285574426694),(1320,9076622340864583655447),(1321,9334881264245931221125),(1322,23019135068),(1323,1540347634148630612),(1324,436899747094741012),(1325,1711437685778645084),(1326,1396185707164639270),(1327,9335160511064878760114),(1328,12544222866021097578525),(1329,188022327517254),(1330,1387177408264028180),(1331,130855843790957),(1332,279256165802983444),(1333,136903559659604),(1334,1711436586065690677),(1335,170979897163798),(1336,140753461895344),(1337,833265998501306502),(1338,563017030878871612),(1339,1787965337157812228),(1340,1544764912113598486),(1341,391851654179627046),(1342,136901412159542),(1343,51177306242105847302383461005527236614),(1344,136900472635432),(1345,4464566959640202780692),(1346,1441292634220527676),(1347,139654687866964),(1348,98964569841716),(1349,13909259409475521249300),(1350,98966516178965),(1351,193528073035868),(1352,567044848352607465658708041748),(1353,114860497212360430753120276),(1354,1441250845328310320),(1355,9076761955752708817059),(1356,9445868003702573760684),(1357,18858385500),(1358,153934379532305),(1359,10331320674755994263574),(1360,15385147574503101579341),(1361,1531305793096949828),(1362,846777897297813668),(1363,130857723240624),(1364,153935319212039),(1365,208924121587804),(1366,1720480069539807342),(1367,1387155418165714980),(1368,1121496924677243028),(1369,1031448573777313925),(1370,170427993604127),(1371,68725986992181),(1372,1783483730447679532),(1373,4686035991410394767380),(1374,414379000178327572),(1375,14610298737421724516418),(1376,851279847053607069),(1377,1711436584052219964),(1378,15385147560759206117436),(1379,141303955308668),(1380,572025878327296055),(1381,9335065910730000933012),(1382,18791604244),(1383,2531609),(1384,1396163716931960863),(1385,828761849185280148),(1386,1387155418031472676),(1387,1121499673590669476),(1388,34088081866760),(1389,154487894016080),(1390,1121500773102297238),(1391,1139536614974136489),(1392,1531332180906229780),(1393,11437445230550092947487),(1394,210015244238899),(1395,1697926882668240934),(1396,279253416017051656),(1397,414377899525832712),(1398,1751936540138848260),(1399,140754602811568),(1400,1878051627853299732),(1401,3394583760612337287176),(1402,138546787115063),(1403,188029843726418),(1404,1071983720276615343),(1405,138546787311639),(1406,193520556744733),(1407,1265559329550417942),(1408,391859901523484692),(1409,26297162157928486757777430),(1410,846825343151766333608108015703),(1411,76473265944715673285705885),(1412,53332488454192),(1413,4612068869477637472276),(1414,414377900465373204),(1415,123314344747336099095494722),(1416,153935184723973),(1417,9445881522749001547966),(1418,15369781453),(1419,136904230830164),(1420,1121519458960252949),(1421,123151745278007),(1422,819740899793092629),(1423,1531292598621872157),(1424,12544348966810663755796),(1425,136905708282040),(1426,17047216301),(1427,1121523316177813670),(1428,14362534021),(1429,1135012122142802076),(1430,9150553435095270719608),(1431,8412562077158187901096),(1432,9076694401758298259591),(1433,314470321470415540720478142508),(1434,1823994134915096582),(1435,9076838540034976899143),(1436,9076626847213795401751),(1437,1108012517093335079),(1438,8523251547150365376687),(1439,1540347076876484630),(1440,3088727),(1441,1108012517093662791),(1442,9445872502353392214173),(1443,1153060609606852796),(1444,2251609936497483573855380341899308),(1445,1035945576267300947),(1446,9445881518900173889726),(1447,1022420481855627428),(1448,1022418282630906004),(1449,140753462108336),(1450,1148548762367180966),(1451,127008962699430),(1452,8523224525002509566087),(1453,76775866172376166591283348),(1454,1711436586065502237),(1455,8449437547608159789189),(1456,9076874545743393079471),(1457,77380661434325732129390767),(1458,9076626847213997645974),(1459,69826370846768),(1460,626473526762809314453939830934),(1461,8523251547150365401238),(1462,572025877991931935),(1463,1711437685778513980),(1464,633902378470018916152197423266),(1465,981897982156251301),(1466,1108016365720871110),(1467,210015244754975),(1468,8120680496),(1469,69827108929567),(1470,77380661402821425928437922),(1471,1148544913941913769),(1472,34087612088337),(1473,23624130657),(1474,9445872501803636400285),(1475,210015244214327),(1476,846777897163571333),(1477,6896281739058667973788143892611076),(1478,15384967400829514850324),(1479,1787965339640979460),(1480,64079746868077093224218708),(1481,153933574111237),(1482,77380587633839737786450082),(1483,572010485097603134),(1484,170428463505427),(1485,1531277205727518788),(1486,193520556793941),(1487,1148557008100319422),(1488,153937332396051),(1489,4685909894469320687636),(1490,194072326029374),(1491,1396161518378606614),(1492,3394583749619435692052),(1493,136347495424055),(1494,1153060607593251003),(1495,136347965653055),(1496,193520556793885),(1497,1720444884026318879),(1498,14647975849154721423391),(1499,11363649242107861958661),(1500,14094708658021262041135),(1501,11437229051169969717255),(1502,1144034165945630846),(1503,572025878663102524),(1504,30225949706249592599789572),(1505,1589840491611349014),(1506,1585335794821406800),(1507,208924121587772),(1508,208915598762076),(1509,1148548762702717136),(1510,1711436584052031547),(1511,1720444884831576111),(1512,140204444541154),(1513,210015244132399),(1514,9150431836806961201300),(1515,21476401212),(1516,32039854998555396720312336),(1517,1148557009711120606),(1518,1396146124343336982),(1519,1711543788650594349),(1520,208915598639163),(1521,153937332477957),(1522,8120336392),(1523,1153061707843240112),(1524,26125523829298031266073451462563738204488008253444),(1525,1153060606787821713),(1526,14832050273),(1527,5192923331761277002917761473871892),(1528,25636626539),(1529,25636626491),(1530,130857387729111),(1531,140203236540631),(1532,1878109352213757972),(1533,21476384830),(1534,14094897809210108289103),(1535,175930384293947),(1536,572010484694761501),(1537,108312969494662),(1538,175930249535519),(1539,170982581846078),(1540,1026940575633997924),(1541,20736819220),(1542,76170185763930494244798588),(1543,1148544913002389673),(1544,8117535783463230546077),(1545,115461676867485037076070527),(1546,114907086069852),(1547,14094352912690812280894),(1548,1139532216054038556),(1549,9445881522749001441487),(1550,1153061709319471277),(1551,170427993702431),(1552,34088887173140),(1553,140204712886460),(1554,269902968788186869195566759980),(1555,1837529677708247086),(1556,1139547608681193629),(1557,140203236565158),(1558,69827176153148),(1559,1819512527466668073),(1560,175930383663151),(1561,1108012517094252719),(1562,6896289166396672231168338775547965),(1563,140204712566957),(1564,981902380337037398),(1565,238052791263291),(1566,227057674960958),(1567,572024227046580253),(1568,1153060607526084765),(1569,68725651234847),(1570,1540401502701936671),(1571,1711471770773463132),(1572,136353871233108),(1573,9150553403207352852573),(1574,9408947493957323702462),(1575,29058646076),(1576,1148557009912430780),(1577,7748194937404771573581172024131628),(1578,1531274456948449348),(1579,140753462198469),(1580,193522435891285),(1581,4686035998007666130964),(1582,1585335794821341201),(1583,193522435891229),(1584,103366442524835),(1585,53331682820104),(1586,74357461301979076122427542),(1587,9297978721614351212598),(1588,959366236432547868),(1589,11438242367684137525270),(1590,210015244632155),(1591,553976843054014486),(1592,1711505855499567196),(1593,74357461319984127709347974),(1594,126450615525406),(1595,572010484694507549),(1596,1878051627853299741),(1597,9224480048822248685746),(1598,5192923331759285186911614091829302),(1599,157233854013454),(1600,210015244755054),(1601,12618969110134265266198),(1602,1153061709319676109),(1603,631425893781140035533712720034),(1604,64382089111547529435299997),(1605,139104932520117),(1606,792726454291169289),(1607,69826370732063),(1608,1396172513025081391),(1609,421967749342159459622661963987299036446724),(1610,9076653871010986516646),(1611,1148547662855405744),(1612,175925887344657),(1613,5172623571047844377542671662915746),(1614,3407993),(1615,2793593),(1616,1531279404817883141),(1617,75264709141078651300274302),(1618,1148554810150936802),(1619,93701159999149065516802101),(1620,175930383761463),(1621,1139548160517742812),(1622,1153060609606852828),(1623,1153047412648550576),(1624,188024743452694),(1625,1540278907021221919),(1626,553996086655246358),(1627,4612122918174616682518),(1628,1860034478551121942),(1629,68915560935102388437680260),(1630,990912328840544404),(1631,125909249466541),(1632,140754200355000),(1633,129757876101284),(1634,227054990278678),(1635,188022327394323),(1636,129757876101316),(1637,9187519006128649724039),(1638,139104933036216),(1639,1153052362329686097),(1640,609136019573626447386241253544),(1641,1121527164602982497),(1642,140753327890608),(1643,563003285842878486),(1644,572025880273862718),(1645,140754199961769),(1646,1540278906820018231),(1647,2809977),(1648,66526292500535),(1649,3088695),(1650,9408965501757622247602),(1651,554009278781251606),(1652,544969643463712790),(1653,9224480049372071608498),(1654,1387141674270367764),(1655,544986138151632964),(1656,544758000333941088814342766726),(1657,153935184896022),(1658,175925551824927),(1659,1531277205324726301),(1660,188574767439894),(1661,140753327743152),(1662,25692699239116721896177684),(1663,981901280825409620),(1664,3579082729299630284831),(1665,3375225),(1666,633901773380108981306104496285),(1667,8449626707038980866180),(1668,8449559153044570308740),(1669,15100198979),(1670,572025877857550365),(1671,1040432680737775752),(1672,544983389372465174),(1673,1108016365720846543),(1674,140203236540623),(1675,1153061709118496990),(1676,175930249560117),(1677,8449437547608025669798),(1678,3539065),(1679,188022327369750),(1680,1153061707440578750),(1681,1387155418031472669),(1682,1139536614907412668),(1683,9408979012556504359090),(1684,9335178530960543547549),(1685,633894820027031418338370387996),(1686,127008962683044),(1687,7932955736241568268438),(1688,572010485164466207),(1689,1445708812404686877),(1690,279256165937201174),(1691,4611965271844411818006),(1692,175926021529617),(1693,226503422304287),(1694,1720444884832075831),(1695,170978085101599),(1696,30239925461018),(1697,139103590695076),(1698,1396185707164639254),(1699,186922681524277),(1700,8707894651363075236021),(1701,129757741859029),(1702,210015244632119),(1703,1153061707239252158),(1704,15385134050509878386741),(1705,1153051260939018415),(1706,69827377963063),(1707,2302073),(1708,9445804952206936891567),(1709,127008962543780),(1710,1441221703773904944),(1711,130857387614374),(1712,74357461319993473558184070),(1713,1711436585126035509),(1714,1387177408264028196),(1715,140204712960220),(1716,22951944259),(1717,1148557009039925461),(1718,8523224525001905684630),(1719,1139548160517439581),(1720,1441203012210237461),(1721,11879260222),(1722,1261055727171174407),(1723,1153061709118496958),(1724,14094852773213029195807),(1725,8523251547150365376678),(1726,1148548762367180998),(1727,1031424932129874068),(1728,140203236311206),(1729,887308094182588581),(1730,71335072983966311997833381),(1731,8707894651363075195048),(1732,9335174023513095176360),(1733,1040457421293019305),(1734,572025879535558741),(1735,140753326710833),(1736,227054990114871),(1737,77380587633858430155210914),(1738,66526292623391),(1739,66526292647967),(1740,1012748896604056054748563283989),(1741,1468229559052197894),(1742,14094852773211485429782),(1743,544968543817842724),(1744,1153060607593193645),(1745,170979897286678),(1746,3210116308882340356127),(1747,69827109249055),(1748,175930383761439),(1749,105181121517887267174752284),(1750,68727664812061),(1751,139104932528311),(1752,1148557009911996597),(1753,945892588104301574292467490895),(1754,6789217063577542893701),(1755,9194905620),(1756,8120352788),(1757,10134429716),(1758,77379664738155608218009654),(1759,188022327492627),(1760,1144006672785547365),(1761,990909030104359060),(1762,1396163716931960851),(1763,188022327492639),(1764,115457101791187840623108118),(1765,30830486412040401280090116),(1766,1022438075987951764),(1767,153937466613768),(1768,23623114829),(1769,1157562007659970644),(1770,139104932520105),(1771,382840057213919282),(1772,123323420585954960200024130),(1773,1035953270835585078),(1774,12876304794493026664514),(1775,20605184100368234344513846969725632540),(1776,1071983720276615337),(1777,8412679160296561352741),(1778,130855843766437),(1779,19948751844240868136501252),(1780,122113313940507691361632274),(1781,9445854463212917866550),(1782,436899197338927124),(1783,136905774579814),(1784,47834460512276),(1785,1008926177124515936),(1786,140754468847821),(1787,2150190460839210870385628521054212),(1788,14906410421716219519017),(1789,1153060608197394608),(1790,11363649242107862130708),(1791,828759099802173573),(1792,8781690619463803961513),(1793,47834460315668),(1794,1031427681043259561),(1795,7748786737422446591969367220011068),(1796,631424986976139917556459077794),(1797,270246217567690774),(1798,8117526774614708363397),(1799,1022421581635739802),(1800,1396163717401862197),(1801,68727597342768),(1802,1720444885033148487),(1803,9445881521099197178046),(1804,130857387212871),(1805,227054990057510),(1806,188022327394359),(1807,8707894651362471149736),(1808,1540278906819895315),(1809,115465033918169381509677135),(1810,84633957912955481148153876),(1811,1697904892972613687),(1812,7140255030003477060620525169688582),(1813,153937466695687),(1814,572004986129932310),(1815,12684566576),(1816,563016479982395452),(1817,92364815532055),(1818,1711436586065633325),(1819,127006882062511),(1820,2150175606465433851069546549665796),(1821,115461750888668854173556846),(1822,9408979009256492367902),(1823,208915598770235),(1824,30225949706249592599814150),(1825,153936258564101),(1826,93695846661227923003334678),(1827,93091900287288364071419924),(1828,208915598762037),(1829,1387137824704405524),(1830,98961750999061),(1831,626472015457704107058121146420),(1832,98961885397015),(1833,810695767386939413),(1834,193520556695623),(1835,1387164214124453908),(1836,1153061709319807196),(1837,138004548853956),(1838,945862663279975253389777428551),(1839,9076838540037124972679),(1840,227056332455986),(1841,1387137825308483604),(1842,871541827770201218354283823120),(1843,210015244230715),(1844,140203236565190),(1845,9408695262138332397718),(1846,119688268305299409180672066),(1847,9335079443514820132892),(1848,139103590449316),(1849,1783483730783207455),(1850,6896266878942124250284575321800708),(1851,76473007717346079250292900),(1852,1711436585126035507),(1853,8117378109642684268596),(1854,9408974493560760926310),(1855,2662693),(1856,1319609671501783044),(1857,252563344687448504474666156038),(1858,89618654216292),(1859,981897982156111924),(1860,14905446627756328017964),(1861,140203236540614),(1862,8043708269823003770934),(1863,1135026966690889852),(1864,1035947774888738918),(1865,1153061707440324783),(1866,125909249400996),(1867,125909249401001),(1868,101167217795220),(1869,125907236135081),(1870,981897982156013608),(1871,5192928284426210489173364251574420),(1872,819754093932625941),(1873,1387176309222187044),(1874,1819512527668027438),(1875,1008905279020638229),(1876,114859316620739711664037924),(1877,9408979019701920637090),(1878,1026919677798555669),(1879,2150158270771006118243477641142318),(1880,101166412513425),(1881,1040457421158785193),(1882,153933104422919),(1883,153937466613780),(1884,102266461036706),(1885,6862949995027451101320),(1886,1261055727976570909),(1887,14315123785353289572356),(1888,235853633560661),(1889,633902378470275643323539177662),(1890,9445872513897727434914),(1891,77380661434337276867190946),(1892,981897982155915292),(1893,67706081564503874487107636),(1894,113812608196743),(1895,56494218272293881969218881507607855110),(1896,1387164214124494893),(1897,175925887344677),(1898,9445881513402145546409),(1899,981897982156128310),(1900,102768066315863743793913941),(1901,628950011304289882315237793813),(1902,139646433157143),(1903,8523224525002711048342),(1904,14094753694022032130095),(1905,10847144917140509089798),(1906,15827783850135449673749),(1907,207263780757524),(1908,139105067114692),(1909,1139548706112372898),(1910,1842018981268070406),(1911,569508035411300763278066368540),(1912,564556275254159242178469855260),(1913,42040709774929214065692443350488227976),(1914,810717760035938356),(1915,1153060608197492932),(1916,6247705145132758223095811149037572),(1917,762659319474213650280250245124),(1918,1116978477548609557),(1919,1144000075715485717),(1920,1008892084881104917),(1921,14942254549157745410052),(1922,9372062950879570616402),(1923,436896998315237396),(1924,1108012517094187174),(1925,828758550046113927),(1926,5192923322995532342541559224672418),(1927,572004987136565270),(1928,1116958684124471319),(1929,1139548160047980764),(1930,9335119980315284979874),(1931,68916594074382001775902852),(1932,1148557009911980201),(1933,210015244754991),(1934,1108012514275614889),(1935,56826302738953897734586516),(1936,55617266207346879662104724),(1937,1157552110176641159),(1938,103374595819432222470094855),(1939,4612122914325990129684),(1940,9297974251003831173244),(1941,1540340479806816311),(1942,69824827531319),(1943,6715425560588031008820),(1944,9372062948128576938039),(1945,9150404785519161172053),(1946,102769025226775806978719749),(1947,98960274808884),(1948,136347495620631),(1949,5192923324204937777502104847720610),(1950,1153061707440316585),(1951,15369609380),(1952,9408956494009484279928),(1953,3579051201349902581780),(1954,9335065932723052249140),(1955,1416263395516071665452384538681071099355234310),(1956,9297978738109106020437),(1957,127004733988935),(1958,129757741392005),(1959,391846156487016468),(1960,96723142196017547772608572),(1961,126033652911562739270451205),(1962,6715186868708268720182),(1963,135805055565988),(1964,1878069771338743861),(1965,8264713370900475076690),(1966,609126650177158998776142250116),(1967,436896998315434013),(1968,1134975281657454612),(1969,2535563671855448907461402672087084),(1970,262463237929012188374643032068),(1971,8523413676736950698153),(1972,136904499298400),(1973,136901412257846),(1974,2576128492271751886425417639518230),(1975,69288037731723697135179020372218626054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc60848da30ef9 0x10ea3dcc7b91209 0x38e2255c43d0956 0x106c21e843b06be) (w 0x2edc71c84e89ee7 0x1c5c4b786690e66 0x2d9a71cc0cf1ee6 0x39545314f75848e)) (q (w 0x3de670187ea9eef 0x10cc22984e308ed 0x3c4678888729ef7 0x3db602182ed1ed9) (w 0x4a437186910295 0x3a2618a8e888d23 0x3df678985b91a85 0xc0c51d8eb9141d))) (q (q (w 0x1b3c75c8cfa8607 0x2dca67dc5590606 0x3bdc2f984090822 0x200e7898f7d1006) (w 0x25bc5c68ecf0505 0x396c3084ecf9372 0xa0a77bc56506ce 0x122452c4f7f8042)) (q (w 0x3e0e0678df09f03 0x35b27c2ce030fc1 0x1b646a24d6d8572 0x3e261898ba29f0f) (w 0x3e2e3fc8a3b0111 0x1f5a7c6ccdb10d9 0xb8c3554f8f9c06 0x1e4c30a8f7317fa)))) (q (q (q (w 0x17cc334896f0e62 0x1c8c38d89151492 0xe241c084551d1a 0x157c4358f8b06ee) (w 0x24b42e48d050ab2 0x1fec20d8a590912 0x19e408c46ab9baa 0x3e2e66d8f6a9d1b)) (q (w 0x1f327c8ca3b0c29 0x56c6a14f9381aa 0x29e653c84569f2b 0x17c431883f90e25) (w 0xddc0c48b268e27 0x3e6617182829f2f 0xa727cdc32b0f71 0x3e7607f82611b46))) (q (q (w 0xa0a7cfc56d05ad 0x15e42704fa18cd2 0x1c0298f169f47 0x3e9627e843c9e2f) (w 0x60a7d3cacf0235 0x15e42d04fa98426 0x3eb62bc85989f57 0x3e6a7d7c4810ef5)) (q (w 0x6042854f9b8212 0x16c37e4fb186da 0x16e20d843b1c52 0x14dc3d884bf106d) (w 0x14dc4614e299cde 0x350c4094e6f906e 0x56c0b087f30a6e 0x37066e088da9f67))))) (q (q (q (q (w 0x20aa7dac5850a4d 0x3ee64298fb78a6e 0x260a741c3e71d05 0x139404f80d30096) (w 0x25d421d8455120a 0x1db43bb896f122a 0x34e24c841b0ede 0x290a4c1c0b915c1)) (q (w 0x265c5a384890b72 0x104c6fd4a438ab2 0x3eee0b58bee95c3 0x39d66a382651ce9) (w 0x25a61a6834b12d1 0x2d062ee8b411209 0x1a047214fbd81fe 0x17744ef87791782))) (q (q (w 0x1dbc2518af09c87 0x128e20d85dd1c86 0x1772578cd5110ad 0x3cc2514d519dce) (w 0xd2c340811901fa 0x128e2ee89df0ef2 0x1de2721c57b16a5 0x390c4364fbf9f42)) (q (w 0x2b3c1414e4390d2 0x3e8e1c08fa29f83 0x19a45c684fd0505 0x7727e1c7230e36) (w 0x158476a4fc5832e 0x7ec0d58fb49dab 0xd9c5194fb58b9e 0x3eae2038faa9467)))) (q (q (q (w 0xfd27e3c2bd1981 0x3f2662885770ac2 0x15ec2bc83bb03f5 0x16e42f985f505ae) (w 0x258a7e5c55f0ac2 0x18542448a591ca6 0x2592729c41b1f96 0x16e42f282d70ada)) (q (w 0x394c30c86130912 0x394e7538f8492cb 0x3de27c2c47512ca 0x3e167c2885b019e) (w 0x3f362bb85791779 0xb5c0b083f50fdd 0xfd27e7c4b71f9a 0x1ebc3e68fd18aee))) (q (q (w 0x19a414182ef1f9e 0x10ec586871701f2 0x122420d816b019e 0x1fdc7e8885e9f9f) (w 0x3f2c30a8fcf1fa7 0x1ea27e5c5610abe 0x10343408beb0d16 0x15ec7e6871703f6)) (q (w 0x17d406782d70876 0x217c24485b90be6 0x314430c86131052 0x3f223d4c41b1f96) (w 0x3f1c3d488cf101e 0x3e458647a988ea 0x17c430a87eb0912 0x1ea442d88f5019e)))))) (q (q (q (q (q (w 0x7ea3d4c41b1f0a 0x30cc30c8f858ac2 0x3f2e30a85b90bea 0x230c4b28fc911b5) (w 0x235c40984751f8e 0x3f443f747a98f52 0x1b3433f8eb70fa2 0x3f4c0b580cf0506)) (q (w 0x217c2f98fba92cb 0x166c20685771f9a 0xc2c1078a8d0b46 0xb8c20d89650ac2) (w 0x351c72a8f7292cb 0x274c4ba845517e2 0x1b143668915127e 0x5ac0678283125a))) (q (q (w 0x380c3ea4fbb8836 0x13841218a709f93 0x1ba42bd81a5068e 0xb8c5468ee51476) (w 0x3eec3fb88571f92 0x11d44b28e5305c6 0xa8c1ca8d8092cb 0x25947e34e538422)) (q (w 0x19fc75b87ea92cb 0x5ac06782830d9a 0x1584107859a9f77 0xfd46d288729f8f) (w 0x1bfc18987eb1f8e 0x1faa6d2c8210aee 0x3f461718fcf8086 0xb8c4b28fbb10b5)))) (q (q (q (w 0x3ab470187e292cb 0x1ea63d489651d5b 0x232a068c5d701a1 0x2596323864b1ef6) (w 0x323c50c82310d21 0x1461786af0d0a 0xb945cb81070cba 0xc940218f6d05da)) (q (w 0x1fac06180d71ebe 0x41e4b287a88187 0x166a118c5791a25 0x14cc4724691846a) (w 0x23124b2c8db0f53 0x380c63a4d1388ea 0x31d60838ead019e 0x2152756c53310d9))) (q (q (w 0x41c63a88530a66 0xc2c2bf83f4820f 0x16042cc4c759476 0x8f611e86909edb) (w 0x18ca348c9cd15c9 0xfd44e5857d1f5e 0x260430a85610abe 0x174c31e85f11042)) (q (w 0x3ebe29988e09ef7 0xe647ddc20d0b45 0x2d1a1ccce1f0a12 0x15642d885b31b0e) (w 0x106c52c4d878c8e 0x3f566c484891fa7 0x141a7ebc4750fc1 0x3adc7eb43998732))))) (q (q (q (q (w 0x10ec38b86811faa 0x41c6c484890836 0x29444bb4fd5819e 0x2a3451d823d12c6) (w 0x17045a382e31f92 0x11d41cc88510b72 0x33347ea87f7057a 0x191c6c484891b0e)) (q (w 0x361e08385590836 0x11e413283c51bed 0x33f421f895b0872 0x143c79f835b0992) (w 0x1f240b1816911c2 0x2fbc24482e31b4a 0x17c472c898118ea 0x239c2ac841b0866))) (q (q (w 0xf162718821112a 0x189c70f8fbb0a11 0x186430984b70b72 0x1f247e884398ab2) (w 0x216c1e288f51ebe 0x387c1068508878b 0xb3c1618cd0887f 0x2d1c25f820f061a)) (q (w 0x16e42e084f5195a 0x166411c843f0b66 0x15644658ae10826 0x31d47e788f492b7) (w 0x3543e4843905c6 0x216c410895b078a 0x1dea1e2c1071b0e 0x131c25b86271eda)))) (q (q (q (w 0x28ec70f85b9195a 0x20842ac84390616 0x354177896c8873 0xf1443984390f92) (w 0xf166c3885b020e 0x10e62f984b70c2d 0x256e3258f811195 0x1c3c4b6c93f0c39)) (q (w 0xd6c6f2843d0ada 0x179470f85070a12 0x189c4ad86170b72 0x18f447a85590872) (w 0x3d7c3e4841b1fa2 0x192c465863d11ea 0x225447380c310b6 0x192c465863d11ea))) (q (q (w 0x6247a540c390b6 0x361c06183c492b7 0x380c3e940c3820e 0x256447d4107819e) (w 0x33c20d8e3904fe 0x30c083882a878b 0x41e25f89888187 0x16e42fa8c3303f5)) (q (w 0x1a0475b87d297df 0xfd42c28a3a99fb 0x369675b87e09b0f 0x361a71cc58507e9) (w 0x3cc7674e598616 0x3e0623a88369edb 0x13aa7ddce030fdd 0x19747524fc98802))))))) (q (q (q (q (q (q (w 0x3c562fa8f149f9f 0x27da7e8c63b1f75 0x264c13e4fd58d86 0x3f5e131899a9327) (w 0x28ec30a8f150c31 0x3f662448d929e2b 0x25f27edc2cf0619 0x984691497d8bca)) (q (w 0x3f766c886789a47 0x2be278ac4bf1e29 0x20c1ee45858b0a 0x15941b384c7081e) (w 0x5960b2827c881f 0x10c2348c69114d1 0xb8405ac0b5090e 0x118a243c2731482))) (q (q (w 0x9b409c446389ae 0x3b7e15a8ede8273 0x3e5260dc63f1835 0x192c5704f9582c2) (w 0x30ce2eb8c3295c3 0x2f027efc4211b8d 0x174c7044bc18696 0x31962ea8c649c13)) (q (w 0x39026e5c34d1b95 0x57c54b4e41869a 0x3b1e31e8ec6952f 0x3cf2790ce991e41) (w 0x318478f4f3d8c8a 0x31d631e8c749e3f 0x1bc24bdc4a512f5 0x393c42e434b8696)))) (q (q (q (w 0x1bb61a686ec8de3 0x3a7a445c26d1115 0xd346fb4e4f856a 0x247607b891c9bef) (w 0x37b201cc44b0071 0x16f46094ded8842 0xa1e1438ef29827 0x1c7274fc64b1e75)) (q (w 0xc244d1471d97e2 0x7ec1cd8f0a9de7 0x85c0c28c6104de 0x11442828cf1000e) (w 0xa3c2de86170b86 0xc240728295098a 0x2d165a28b848b87 0x258a5c2c0411c81))) (q (q (w 0x106c50f4cf181f2 0x39062e48ccc943f 0x1cf40f4833909e5 0x294c5978c87140a) (w 0xadc1848c611de6 0x2cc65988cca965f 0x3bcc59789d50e7a 0x9b415b85c914a6)) (q (w 0x11d44b888ce965f 0x2cbc20d8c870f9a 0x7ec05687ac92e3 0x158c6698b6101d2) (w 0x25c427a817f13aa 0xa3c5c48aa518c2 0x9b415b85c90866 0x275441440e9965e))))) (q (q (q (q (w 0x288c5b08af88ac7 0x9b42e480e912e2 0x3a606182b70ac6 0xe0404484891619) (w 0x30a46208bbd01fe 0x172420d85fd158e 0x3d0c3e683091052 0x21dc23a88cf01fe)) (q (w 0x3c5c53945638836 0x101c1c08aef1f46 0x18ec2f88d1709ba 0x3fc586452d8a5a) (w 0x1854240852c8f5b 0x14b631d85f11a2e 0x8ec11b8a711b01 0x1bfc0b0852d1446))) (q (q (w 0x14b631d857717a2 0x390423a84530866 0x37c443b45638ac6 0x3a42b184f517a2) (w 0x159c62840e98186 0x2a5c6438b711396 0xadc31d8b6319a2 0x114c7dd826d0b9a)) (q (w 0x3e3a074c0e90186 0x1f4a074c0e91be2 0xf846e545639a02 0x29c664580c292e3) (w 0x29ce2ac8d49168d 0x3e3a597c36716e5 0x8e40fd4b639e5a 0x2d8a5b8c5a30b32)))) (q (q (q (w 0x2dc2074c0e914e2 0x2d8e2dc8407101a 0x37aa5b8c2b91f1d 0x3e2a5b8cb711fa2) (w 0x3a2645c64909c6 0x3e125b8cdf116e2 0x28ec30a86190bea 0x101c2c085a09a03)) (q (w 0x3c5e2f98ed69bd7 0x3d1a79dc6151376 0xf1450f85a906be 0x27ec24a8ded1f86) (w 0xf1649680fd0836 0x21ac6568ef71e2d 0x37ac79d82e3078a 0x1aac7c68d0104a2))) (q (q (w 0x27ec3da84890c8e 0x1fec165841b1ebe 0x380c3f08dd510de 0xf146ea8846878b) (w 0xf165b880e91916 0xf147018f830fa9 0x16c463e8a58878b 0x106c3238dd5199a)) (q (w 0x375443446ab8576 0x3a41e28c8b0d56 0xe0c1cf40e99be2 0x1aae0bd8d42878b) (w 0xaca074c0e91ef1 0x185a4fdc5b10b7a 0x396c30b4a1f8b72 0x20325b8c48906b6)))))) (q (q (q (q (q (w 0x1b3c5a381fb0b72 0x31f62cc82391446 0xfd23adc75b0ae9 0x18f44108f7b1d56) (w 0xf644c04c8b986e 0x1fac12f8f7087b3 0x27d64fa86789be3 0x3e8c7d582350351)) (q (w 0x31f663e8ae09c07 0x1892348c6910681 0x380c0064e5b9686 0x3cb476b4eab800e) (w 0x14c1cf4ef7977a 0xdd41c08fa31c06 0x21aa701c4071d56 0x3ab64168eab9d5a))) (q (q (w 0x25944224f1781fe 0x380c78b8ead1e1e 0x10cc6148c411dee 0x3cb43e649658c8e) (w 0x2d8a701c0c90f6a 0x3bdc5a385590d9e 0xc246148c4112ca 0x380a367c6471c06)) (q (w 0x259666685df0612 0x1b3c4148f2d0ff5 0x1b3e07480c314e2 0xbf2538c06d15b1) (w 0xd0412282491cce 0x1ba43c98baf068a 0x17f406780c91dca 0x23d442088e701d2)))) (q (q (q (w 0xe7a367c6cf1196 0x14b47554ad980c6 0x10cc2298ccd05ba 0x31aa5b1c63b0b8e) (w 0x364439186790db2 0x10c2614c41b08ae 0xa4c2e281850012 0x3b0c18987b904be)) (q (w 0x10cc22983091882 0x30dc31d85c70be2 0x1f0429987c28863 0x3243d74c6b8192) (w 0x3fc2188c6a8f5f 0x114c666852d09ee 0xa5c2e380b90866 0xcd4389443196c6))) (q (q (w 0x143c2bf8c56866b 0xc0414287af172a 0x15645a385291046 0x258a5b1c63b0be2) (w 0x315e20d8b9581fe 0x30c0748b630861 0x12242b144318d9e 0x20b406487b11362)) (q (w 0x17c4074841b1b62 0x10c4367863b0186 0xb046f88b888863 0x30dc645818510e6) (w 0x30c77e830917aa 0x258a2b1c0e90172 0x33c43f54bd58836 0x10c42b186ce98d7))))) (q (q (q (q (w 0x30c0748efd1046 0x30aa218c4310d9e 0x18d22b1c6ff0476 0x166c26482370902) (w 0x208c65685591d8a 0x17c45a38a230afe 0x14b446244c98c7a 0x97c36c828f15c6)) (q (w 0xc4c48287b90e46 0xc246208ec30fc2 0x10cc2298f0101fe 0x21a431d85c70172) (w 0x3a44078c87106e 0x1b3c06184311196 0x13d42c18ca48a5b 0x30c5b1852c8b37))) (q (q (w 0x1b3c21888cb01d2 0x2b4c59481848187 0xadc1368ab116b6 0x14b606487b08863) (w 0x30a367c18915d1 0x8dc2d047b988ea 0x2ba606a87b495c7 0x28525b1cf9310bd)) (q (w 0x31063f58a1581f2 0x26c408385e511ea 0x33c25f885b0612 0x30c074841b1dfa) (w 0x261c48247b98f72 0x30c32587b8930f 0x1ee66c886e28187 0x301c64849b1868a)))) (q (q (q (w 0x3cba603c31f0ae2 0x321e067885f019e 0x4a4037808f08f9 0x29dc57686830cda) (w 0x2b4463f8149007e 0x1cc436c86951b9e 0x364413387230cf2 0x3a8418e8f7108ae)) (q (w 0x6c420d863b19b6 0x3347538a8d025e 0x212472680f9017e 0x1be07480cf0186) (w 0x30c0378dd5190d 0x21da037c47501d2 0xc242ef408f9db6 0x2e46ea8ccd163a))) (q (q (w 0x30c03780e90576 0x2e415d896488fb 0x30c0378f1901d2 0x1f0a037c47d052e) (w 0x33c42d447d8192 0x11da2efc06f01d2 0x1a0e219866d88a6 0x3ae47e2496580de)) (q (w 0x321e04383011446 0x3cc2652ca231e3d 0x3bf44398309020e 0x1bc06180e9056a) (w 0x1faa061c5df12ca 0x21cc47a825f1f36 0xc244e28107051e 0x259403780e90172)))))))) (q (q (q (q (q (q (q (w 0x1bc77e80c30bbe 0x14dc3f1406f81d2 0x20ea074c7d30187 0x177e43188390a62) (w 0x106c4ef8b710875 0x1bc2ee876f12de 0x259629a88c49073 0x176c3364b71906e)) (q (w 0x3b92336c43300de 0x272c37f4df197e2 0x27f46884e03986e 0x13842d08377046e) (w 0x27f62eb81a50af6 0x122471480c90875 0x104c4fe4e2989c6 0x25bc7148fcb1446))) (q (q (w 0x177c2eb85dd0ede 0x1bc7d9826d0836 0x14d447249fd8c96 0x104c63e4e29908a) (w 0x3ecc32589fd0ab2 0x1bc2ed82c10586 0x3f1c30949fd8cda 0x1bfc2bb89cb0ac2)) (q (w 0x395263ec5f10c7a 0x245422a877712ea 0x393620d85dd0eda 0x16c24a848b0dd9) (w 0x16e20d84570096 0x25bc20d84551c9a 0x25d43b689150ede 0x1892726c5dd0eee)))) (q (q (q (w 0x245422a8ae712b6 0x277a573c76d127e 0x28cc5de843916c6 0x84c283835b0462) (w 0x330c27a806f1c3e 0xf9c38e4e558ab2 0x179420d84551c76 0x28cc6f94e3b8c2e)) (q (w 0x2ef2755c4f50462 0x3ab62d885f30462 0x156430b848919dd 0x288c2bf85989d8b) (w 0x18f42648b470826 0x20e276dc5590be2 0x18942f28ec51d06 0xc7c4c281030612))) (q (q (w 0x2bf42ac886d0f86 0x12c49f877712ea 0x1db448a845708aa 0x40e037841b0bba) (w 0x1db449f8bf11c99 0x2bdc6be49858bba 0x39365c18d9295ef 0x11541bb8d810476)) (q (w 0x1db43bb891512ea 0x1bfc7d9841b0bba 0x1bc2ef85f10c7a 0x302429b8e9c9d07) (w 0x3a0c7378c1b099e 0x15dc68b85cf1bea 0x1bc2ef85f10c7a 0x3bde29b886a9d07))))) (q (q (q (q (w 0xc7c5734f17905a 0x3c7e6d387e295cf 0x3a0c6e08da701d1 0x221c72a4e8380de) (w 0x3a0c27a8559087e 0x288c5f78ec4910f 0x1564283835b101a 0x203627a8c330bae)) (q (w 0x221e72a863d110d 0x221c10985b11d89 0xd6c661841b1c3e 0x3a0c2ac84f50a0e) (w 0x16c4784488780de 0x288c244823d195a 0x141c1ad8a43086e 0x233a11ec55909ea))) (q (q (w 0x3ab2264cfb30992 0x1f341848ec51466 0x10dc11e84990c7a 0x13242ee876f12de) (w 0x13d4283835b110e 0x1bc7d9841b0866 0x2f0211ece830ab2 0x139404f804b077e)) (q (w 0x10dc013845708aa 0x25bc48a89750876 0x1dbc3b687770912 0x2dc471485dd1ace) (w 0x13e4037841b047a 0x84c71d423d9d06 0x1db449f891503fa 0x10dc2448cc30a22)))) (q (q (q (w 0x156427a850706b6 0x1dbc4b7841b1d06 0x1326037823d0bba 0x1ed437683091cb9) (w 0x12545f884570096 0x115457380d31736 0x14443b6893f122a 0x25bc20d84370912)) (q (w 0xb2c03785dd0ede 0x10e44c88eaa81a7 0xc7c6b887bf0612 0x1bac4fe80d310d2) (w 0x1dbc4b784370ef2 0xd6c4ef80b90bba 0x387c406823d0a0e 0x3a0c2ac84f50992))) (q (q (w 0x34e20d806f1f66 0xf9c289805b10a9 0x170415644c9869a 0x84c762480d8b66) (w 0x141c2848e1f06b6 0x24fc2ac8c13101a 0x20b2519c5dd0eda 0x28cc18f886d0a6a)) (q (w 0x27f426486250626 0x25d43b7896f1d06 0x24fc5f884550eee 0x34c5b8845701da) (w 0x8f42ee876d122a 0x20e2264c06f0836 0x16cc5ad80b90516 0x15644fe8e710a0e)))))) (q (q (q (q (q (w 0x115c076861b1d06 0x8f42ee876d122a 0x28ce264806f0836 0xc2477785350f61) (w 0xd6c4ef8ec50172 0x27f42fe8c131466 0x25d457e893f1d06 0x2dc422b80ed0eee)) (q (w 0x17743b6891501a6 0x1324037841b047a 0x144c6a6882c9467 0x132451981030a6a) (w 0x34c5b88455069a 0x17743b68915127e 0x3a0c037841b047a 0x3a4429a8e9c81a7))) (q (q (w 0x166425784bb0afa 0x156471484131ace 0x12bc7e641038c96 0x3b6c75685991956) (w 0x221c28383670826 0x3ecc219810309ea 0x192c741855900de 0x3614661410381a6)) (q (w 0x33443eb423d89ea 0x16cc2e08313064a 0x10fc11c833f1aba 0x104c57085990486) (w 0x1bac3258559047a 0x10fe17185dd0ef2 0x288c2098d5315c1 0x1dbc4b78a43087e)))) (q (q (q (w 0x34c32581030bba 0x3ecc20d8e830ab2 0x2612069c9fd00de 0x396c22a410393ba) (w 0x33c08c443f864a 0x11541f0805a8993 0x23bc44e885f09d6 0x24543b7896f0836)) (q (w 0x16e3bb89750eda 0x18f437f8ed51395 0x16e02d88ce910f 0xfbe75c83ef1f69) (w 0x106c02d857715ed 0x17743b689150a22 0xf7c6e5498580de 0x10dc26e809f004e))) (q (q (w 0x364c24484810876 0x11541bb804b0ff2 0x18f437f8d1708ae 0x16cc2dc816100b6) (w 0x34c20d8453130a 0x24543b7896f0a22 0x16e03785dd0eda 0x1fbc75b80cf10bd)) (q (w 0x12062ee87790d02 0x28e476b498580de 0x67c6c984bb1e8a 0x36043fc818902ba) (w 0xc4c267845506ee 0x1bfc68b85cf1836 0x16c32589850be2 0x1de43b686d9122a))))) (q (q (q (q (w 0x34c037841b0bba 0x221c0b08808930b 0x236c29888e49013 0x214c2988854910f) (w 0x28ce6e387e293fb 0x1f924c5c98b1189 0x1bc20d85311b8e 0x1db448a841b1466)) (q (w 0x261603789850bba 0x277c1ad8e2508a9 0x176c20d8433019e 0x1db448a87790d02) (w 0xc4c3124a338bba 0x13842e0856d0566 0x115c1bb80ed0a56 0x175c48a893f08aa))) (q (q (w 0x3bd4519806e9487 0x21a24c2c98500de 0x14ec081874f1b32 0x40e4ee85dd0a22) (w 0x1db4081819f1485 0x6c420d85dd13be 0x34c27c805b1dea 0x156427a850706b6)) (q (w 0x341202dc06f130a 0x192c7ca8559097e 0x2dcc2098fac8207 0x40c40184af0976) (w 0x330c283805b0c96 0x26142ac80d309ea 0xb8c01e8f6c80b7 0x33c41c811f0232)))) (q (q (q (w 0x1dbc4ee84f90836 0x1bc2ee87790d02 0x128a081c9850ab2 0x168a251c7b3151a) (w 0x1ddc1218975151e 0x122417185dd13b6 0x39ec428863d1302 0x1bc2fe810310be)) (q (w 0x200e4c2855909f2 0x189241cc51308a9 0x11542898a339512 0x17743b68915127e) (w 0x16c42a88030836 0x1f0a02dc10300de 0x128a289c8e518ea 0x40c57082511e2a))) (q (q (w 0x13e47ca805b0c96 0x16e069806f130a 0xfd41fc84851d21 0x18f440b889b1d8e) (w 0xf847b94103986e 0x11545f884eb170a 0x245449f8975023e 0x3cc24a868112de)) (q (w 0x1de43b7876d0eee 0x17744ef892d14b2 0x1f02242c9690836 0x14c477844a38a62) (w 0x271405c847d0192 0x3b4496447d8172 0x200e02d80d31dbe 0x13dc44381031a4d))))))) (q (q (q (q (q (q (w 0x23c401410384da 0x14c40818809056a 0x192c14b85fd1b7a 0x1bc02d866d09c6) (w 0x5847ec408f81a6 0x1fe43c68a250876 0x1db41bb896f127e 0x106c2ee8d110ede)) (q (w 0x175c037866d0c96 0x35ec1898edf01da 0x16c15a819f04da 0x3a64652410381a6) (w 0x40c1bb80b90ff2 0x3b7c2eb80ed1a22 0x23c069805b056a 0x2eb40fd408f80de))) (q (q (w 0x2b340ee41039446 0xad4081819704a2 0x205a401c64b1b42 0x200a44dc8130a62) (w 0x11f444d843b0912 0x1de43b7868112de 0x106c2fe808f0bba 0x34c02d82b50cda)) (q (w 0x15dc5aa408f80de 0x11f60ae81611052 0x15ec7008f2b1c85 0x7ce28881f304a2) (w 0x7cc0818ee70ff5 0x245404784e301a6 0x10ec2448da10eda 0x16c20d876f12de)))) (q (q (q (w 0x1bc2ee866d0c96 0x12fc7de8b1c9007 0x2b2c3d7496980de 0x40a3d7c0b902b6) (w 0x106c4b48da103e6 0x1db448a864b09c6 0x1bc04780d30bba 0x16c33688030f5e)) (q (w 0x1ebe2518d2a83e7 0x7cc0478d511bb5 0x17c44f6480380de 0x138c2fe88870f5e) (w 0x200c0648f0f0c96 0x1bc0f98ddb01fe 0x1be047866d00b6 0x4c00b800d06b1))) (q (q (w 0x12ec2dc8b471d3e 0x3e547be8d43095e 0x19b4325806f02f6 0x185202dc0d300b6) (w 0x9cc7da406f8b72 0x2a1c47a408f8b82 0x3f2c26287dc81a7 0x191c3f541f38bae)) (q (w 0x38dc51d466d83e6 0x115407c83770cda 0x1eea3d7c05b08ae 0x232a401c7c908e6) (w 0x366c2754969962e 0x1a2c6e88e64930b 0x24fc33f897517fa 0x5ac14086c50d9a))))) (q (q (q (q (w 0x216c42088d7138b 0x271441949ed91ce 0x254c23988a51152 0x19b602d866c938b) (w 0x28961a08a510231 0x170452186e30cf2 0xb8c51d8c33034a 0x175c63e80d30cda)) (q (w 0xf9c376466d80b6 0x2a3623788ac9513 0x11cc3974a8f88ea 0x2c00888211597) (w 0x3e44974acd802a 0xf845ec4ae79d6e 0x37442758bb115ef 0x19fc4ba84550d16))) (q (q (w 0xa0c36286cd122a 0x21e4454883302d6 0x254c23982ef114a 0x2b9c33688030fd6) (w 0x27b2336c05b159a 0x169c1a78421138a 0x31f4069866d0b5a 0x25a2336c05b159a)) (q (w 0x19b602d866d151e 0x2832401cae70fd5 0x25a6484861d17fa 0x1cec3ca8dd117e2) (w 0x28aa4e2c34f0b4e 0xaf472049ed82d6 0x462336c66d10e6 0x302c140492f925e)))) (q (q (q (w 0x28ae13280f3141b 0x24ba547cbfd0e39 0x1f4a497c42301e6 0x242c08c4acd864a) (w 0x2c5e07e80411217 0x395c141816f0ed1 0x366c23d845482df 0x115a37dc6fb0d86)) (q (w 0x1bec23d8b1d81fa 0x11d44514b558d86 0xe625d6c8ad1737 0x302e27a86470ab2) (w 0xda44b94cab8cda 0x16c4568d2b89ea 0x354e23788ca9a9b 0x19b63368cab1a99))) (q (q (w 0x3e427582b10231 0x32ae20a85a08563 0xa0a6a6c05b0fb9 0x1de433489db037a) (w 0x157c1dd41bd8bba 0x1bc2eb8fcb0462 0x361630a85f30c32 0x47c5c181bd05c6)) (q (w 0x1de43bb868112ea 0x3e46dc4d998bba 0x3664700c7d51b7b 0x13144b088769b33) (w 0x3a943da8b790646 0xb8c17282ef185e 0x1ac0de80f30cba 0x1a046ba811f0232)))))) (q (q (q (q (q (w 0x21bc43285dd0ef2 0x16c6cc82cb108e 0x17c4425893a92c3 0x177467e87789097) (w 0x115249dc66d12c2 0x36f46a649618842 0x27dc31e87ee99fb 0x6f4752824516f2)) (q (w 0x1f543f38e630cba 0x46403580f30fb2 0x1a043348d75023e 0x36f449d85dd0ef2) (w 0xc4c32c493b8cda 0x1f4a32cc34104fe 0x24ee3368dbd1276 0x372a6ccc25f0565))) (q (q (w 0xf9c3e34dbd87ce 0x116c0a884211212 0x1f1e5f98dd108ae 0x13143df82ef0379) (w 0x70c1a24e258972 0x18542de82ad0626 0x38940de82e30bae 0x3b4161805b0fba)) (q (w 0x1a0408f86eb01f2 0x1f4c2ed85dd0ef2 0x18f446741c381f2 0x38f43f74e378c96) (w 0x30bc1a24e259c4a 0x6f432e82e513ee 0x192c46388811cc6 0x17743bc86690dd6)))) (q (q (q (w 0x389602d87dd1c4a 0x1ac71282e30379 0x47c07e80f301f2 0x70c2ee87790d02) (w 0x19b407c893b0fa6 0x3e43eb80f90faa 0x17743bc86810232 0x32c43c541bd8cda)) (q (w 0x16c6ea88ac8387 0x37fc10b81868cdb 0x10844e2493b83ae 0xcba4e2c8f508ae) (w 0x20244e241e783ce 0x46433c8681122a 0x19b428884731e72 0x13043bd432f837a))) (q (q (w 0x16b44014dff8966 0x8dc0fd480384fe 0x38ee23988ca9c4b 0xcbe0de866d065e) (w 0x245449f856d02a1 0x13ac1bb873109c2 0x16c53e466d8cae 0x336a197c32f10e6)) (q (w 0x38f679c86498c92 0x46433d89b91005 0xb8c6d488f49007 0x20842eb8fcb1012) (w 0x17943c588f49c87 0x22b425c86151312 0xb8c4014e5580b6 0x3adc33c893f1caa))))) (q (q (q (q (w 0x192442d8e3d0fd6 0x2b9c27386789007 0x23d43f583251d6e 0x139e32488030c7e) (w 0x139c439847110c9 0xcbe0de805b065e 0x9fc5fe83231d5d 0x16b42d384211212)) (q (w 0x19a45218bf31ba2 0x25d43b6893f0ef2 0x3b22273c5dd0eee 0x3e8c26284b30982) (w 0x13a43df46499b0a 0x1922401c489098a 0x3f2a324c19f05de 0x175c3fb885117da))) (q (q (w 0x9fc12f8a249c7b 0x1bac3408669144b 0x38f42ee86490ef2 0x192667e819f0bae) (w 0xd1c08f82431919 0x19a4646c28302c6 0x17743bc86eb0d02 0x19241718e01033e)) (q (w 0x306660c86148c93 0x2fc4521834f09cd 0x1fbc2ee876d127e 0x1de43408eb7033e) (w 0x1a0475b87e10bba 0x28921a7c5dd0ef2 0x18f41a744e785de 0x169c2108968869f)))) (q (q (q (w 0x17743b6893f1486 0x214442f89991ba2 0x18f41a788571092 0x2aca1a7c19f0a22) (w 0xd3c324496982fa 0x2c121a7c1bd065e 0xc4c2b684e11252 0x290c2d389090c3a)) (q (w 0x192649f89150bae 0x12e625c84bf0f75 0x27ec293823f0671 0x175c30a806f0bea) (w 0xb8c32584b9033e 0x16c08c80ed191a 0x19a4375868109ce 0x175c0cf85dd0ef2))) (q (q (w 0xd641aa878c80df 0x1f4410c8d86897f 0x17c431f86110f56 0x139c25c806f1312) (w 0x1bac34086691d6e 0x175c02d85dd0ef2 0x6f41978e01033e 0xbcc357406f869e)) (q (w 0x91c1a241bd85ce 0x1a0475b87d685cf 0xcbc03785dd0ef2 0xcbe0cf864880df) (w 0x1db21a7c26304fd 0x35ea25cc5dd065e 0x15b4189852f0b82 0x116c0a8890906ee))))))))) (q (q (q (q (q (q (q (q (w 0x175c48a893f08ae 0x17747c387788a5f 0x3864713498981fe 0x24fc6e485dd0ada) (w 0x3fc48b8a3101fe 0x1ba512cd0313f7 0x108c3504a319aa2 0x108c73086a69487)) (q (w 0xb140ca86a10d3e 0x89c010898d040e 0x384414e87fd19da 0x1b643408669122a) (w 0x26ac2ee87790eda 0x3fc14b82cb04c2 0x32e44ad8150832b 0x24ac03742c59c3a))) (q (q (w 0x115c1948a428ffb 0xb2c48a8d911972 0x1f724adc0ff052e 0x3adc521c7eb08e2) (w 0x1df45214b0580b6 0x16c5828679122e 0x3b4c1414a4384c2 0x1be43944b0585da)) (q (w 0x251c02684ad1b36 0x13a46e884eb0842 0x290c3f0845708b6 0x245439d829d0efa) (w 0x19e434089b9122e 0x16c2fe87fd0cf6 0x98451880ff0a22 0x24fc162406f80de)))) (q (q (q (w 0x7d2162c0ff122a 0x1bc4a946f9863a 0x116a037c05b1462 0x42c14e8729809a) (w 0x28c62628f908ffb 0x67c0cd8d010f69 0x370c3c64a4382ba 0x1eaa67ec5b90b76)) (q (w 0x369c3f04d519b4e 0x11bc6e1c8cb1b0f 0x4c00b83529b93 0xdbe1b9836f0776) (w 0x1f721b9c1a51a01 0x3724700c8ad1b4e 0x94449d4dc980b6 0x34146808a430ab2))) (q (q (w 0x1fec3da82bf098a 0x131472187ea9277 0x1b8c3b685dd0f92 0x1bc063893b065e) (w 0x30bc78187c69277 0x361417189db0492 0x1ec43db880317e6 0x25d448a84e30f6a)) (q (w 0x1db449f8bf10eee 0x5741b947b78bba 0x3c5a3e3c64906e7 0x15ec1ff85990ab2) (w 0x1f1c3fd8d0109d6 0x1ddc4ba87b7098a 0x14ba3dbc5dd0eda 0x2b8c6bd47c79e72))))) (q (q (q (q (w 0x1cc427583ff1252 0xdcc680857b0f8e 0x21cc41087c9098a 0x31c49d82c30f6e) (w 0x372403780bd0196 0xaa23dbc05b1c02 0x369c3eb47c780ba 0x1edc3258dc29277)) (q (w 0x28ec2c486169487 0x16fc784852715c7 0x2b8c2704d058b76 0x114467e83930ff2) (w 0x20843e484c51a0a 0xcbc0cf876d0bba 0x1046e54ae38bae 0x45422d815107ce))) (q (q (w 0x36aa08ac0bd0196 0x1bf43968d9b12c2 0x45408e80fd1192 0x2b8c49d88728e5b) (w 0x22b24b0c0c70172 0x16c4b088650972 0x185c2ac80e88973 0x369c08e80ed1826)) (q (w 0x24fc08a87790d02 0x14442ee876d122a 0x6946a884c51476 0x17743b6864902ba) (w 0x19c6e54115818e 0x54434083e7023a 0x245449f89c508b6 0xe946d549618c36)))) (q (q (q (w 0x19c576870d0e4e 0x47454e84e909d6 0x17f44b086790e62 0x210479c889500b6) (w 0x32c0638511022a 0x1cb42744115817a 0x245449f897509d6 0x1de43b687770d02)) (q (w 0x45416588730bba 0x31c288805b0bfa 0xb0c70084b90196 0x16c3db8a430972) (w 0x10845ec411580de 0x2a7422b815107ce 0x3bd442d43a588b6 0x1faa08ac1150973))) (q (q (w 0x1b5c52481c38386 0x3fc6a286d90f2a 0xc7c512470d9312 0x454386885b0e4f) (w 0x32e4394895a822b 0x452386c91501fe 0x16c5d6472988e6 0x7cc19289088e5b)) (q (w 0x19240d28a3b0f5e 0x176c02d8915127e 0x2a120f9c1150c8e 0x34047e5857b05c6) (w 0x13ac27483ff0912 0x1cb40f986e30e62 0x219440387bb0c8e 0x17242ed805b0e52)))))) (q (q (q (q (q (w 0x7ce03780c7022a 0x351467c86d513dd 0x7cc36ac0ff063e 0x1ca602d895083e7) (w 0xd1c1a08319185d 0x7cc39481148e5b 0x212c71c8a30822b 0x1f820f9c5f1098a)) (q (w 0x1ca636c8261183e 0x306c2af84cf1d91 0x17c42e78d6b1a2e 0x1ebe71b87cd0f7e) (w 0x7cc3bc872910d1 0x232c40788cf0bba 0x1bc06387af08de 0x26ea394c1151c6e))) (q (q (w 0x33fc43287af98ea 0x1db418984cf1b22 0x173c37f8d171836 0x1eec45185dd0be2) (w 0x1ca445688071162 0x31c08a805b1c6e 0x2634350472980de 0x25461bb8b3e8f6f)) (q (w 0x10121b2c36508a1 0x13ac6e8804107c2 0x25247ef84e9023a 0x23bc44e87ef01f2) (w 0xb0c54b8e4c92b7 0x18f437f88090666 0x114c2eb895b0be2 0x1bc06581150bfa)))) (q (q (q (w 0x24543bc86810e52 0x17743bb89750eda 0x13145fd861492c3 0x1bfc1898e110f6a) (w 0x25844ad85f10c7a 0x1b64340891512ea 0x1de43b687770dd6 0x31c08a85fd0bba)) (q (w 0x1ca6394806f0196 0x1fac6c882e31a75 0x7cc189861510e6 0x17c431e86ff098a) (w 0x1ca441088f50f92 0x7ce03780c7022a 0x474164803b17d1 0x3f7c0fe8341068a))) (q (q (w 0x272c07c8149029a 0x24546c888650fba 0xc4c37586810d2a 0x177437f87790eda) (w 0x22a445688071162 0x45402d81f310f2 0x1bc05e80cb018e 0x13720f9c4730293)) (q (w 0x272a164c3ab075e 0x185425b8ec30ac2 0x2e6c2718e5918a2 0x17c440385c908a6) (w 0x1bc06387bb0c76 0x16c0a481151162 0xb8c37c414983e6 0x1df43ee4107820e))))) (q (q (q (q (w 0x256e130805b0e53 0x2524275804112e1 0x19fc5248975023a 0x41c451895b0dae) (w 0x1f7407c814910ca 0x16c0f988b10f76 0x32c06381150a22 0x2132083c06f017a)) (q (w 0x41c02d814988de 0x17746c8876c83e7 0x211c3dc834092b7 0x212c30a83f505c6) (w 0x15dc31e85f10fee 0x41c42f86ff0626 0x11c6e54961822a 0x1a5448a814d1292))) (q (q (w 0x1cc421180c507be 0x33c43d984dd0e76 0x122426284b309d2 0x1bfc68b831312c2) (w 0x3e40f988510c7a 0x1bc28884530faa 0x217c2f8805b109a 0x115a037c115020e)) (q (w 0x108c71041158842 0x1376132865c83e7 0x2586194818b1471 0x24243128b3708a9) (w 0x26260858bba92e3 0x26363d888830fa5 0x1f824e2c6b1184d 0x9843214a259b52)))) (q (q (q (w 0x27d64fa81189487 0x2b9c33d89b9128d 0x33b24a3c0c71d7a 0x226a542c119159e) (w 0x31c3284a979f2a 0x2b9e2ac823c95c7 0x9840848a6f0ef9 0x2cde07f8a9c94df)) (q (w 0x2cfe48b89151889 0xeec5d6c4270b89 0x17125ddc15f02c2 0x212c27b830d05a2) (w 0x3b0c25984271ace 0x167a168c5f10dfe 0x1d2a186c561041e 0xbbc3da484b8a66))) (q (q (w 0x185451882d09827 0x3b0c58984b30afe 0xfc418642d18be2 0x9a40508d40861b) (w 0x2c4e0638f4e9463 0x47a60fc5ad08a9 0x32e47464c279f82 0x9841778ae2988b)) (q (w 0x31462f98cac95c7 0x33f60b08bd1102d 0x7e622880b903f1 0x174c1fa830d1435) (w 0x133c68b430d8afa 0x34161898d909a03 0x9342cf840b0f3d 0x13046f9440b8486))))))) (q (q (q (q (q (q (w 0x283c0fd4d418966 0x16e42fa8adf1d72 0x16e46a44a0f8ab2 0x32b41f689971b12) (w 0xeec1ab43ed8ab2 0xc747ee8eb695bf 0x40e6d081029a93 0x190c17182ef1831)) (q (w 0x1df43f185f10fa6 0x6f46fc477d84c2 0x30661228344837b 0x23220dec1bd0636) (w 0x1a432f40c5818a 0x2c5c6a8c3a917b2 0x2ec4063811f125e 0x1a2a58bc4eb1ba2))) (q (q (w 0x15344f740c5818a 0x153619581091266 0x114c16883331c99 0x20b42e985f10fe6) (w 0x14dc3e949ef908a 0x35ae2ee876d167e 0x272c27b8bad1d85 0x30dc2e9826d1c06)) (q (w 0x211441689ef0be2 0x35ac29b84530fe6 0x27be2ee877712ea 0x8ac1f3875b06fd) (w 0x2b9414c84550a36 0xc7c08589090c4a 0x13144be410b9b3a 0x1f4c4c680430f16)))) (q (q (q (w 0x17743b6893f0a6e 0x266c1798c988533 0x1d6e6d9837f97b2 0x37442448103043a) (w 0x1ec45d884eb09d2 0x35a43f9882b168a 0xa6429b8bf317e2 0x245449f877712ea)) (q (w 0x17743bc86eb0eda 0x174c435429993de 0x114c3f182d1167e 0xbbc1a083131026) (w 0x1bac3b6827b0532 0x21aa168c5dd0ef2 0x131430a8c750efa 0xa6440982d10f82))) (q (q (w 0x1de433486d90be2 0x2cfc69d42d18bba 0x15fc1fa886b0fc6 0x204c611810305c6) (w 0x2cfc526477d986e 0xfd43f1886b0f83 0x12242598c090afa 0xb444298c370efa)) (q (w 0xb4614c8813190a 0x245c48a893f0215 0x37445d8875a8217 0x1ddc375897509d6) (w 0x24fc5f989150ef2 0x204e78f88da8eb7 0xa66737829905a2 0x3062168c36b1c19))))) (q (q (q (q (w 0xda40fc497d8646 0x16ec2ee87790cd2 0xa2c22841f9995a 0x5542cf498d945a) (w 0x26361b4898c82ab 0x32b42dd85591056 0x21524f7c1f9132e 0x7e44cb8ae70a6a)) (q (w 0x265c2dd898d13de 0x13b20fcc559195a 0x27be17183471b1e 0x141a0fccbed03f1) (w 0x4c006801706b2 0xa62516c55906de 0x158c5b841f983f2 0x2dc22b1c80f1446))) (q (q (w 0x26042b18ae795ce 0x158e0fc82990ab2 0x2b9a5d6c25303f5 0x30de14c81f904f6) (w 0x16ec61b898d10a1 0x7e414c8559195a 0x30de2038598931b 0x16042058b7b0fc1)) (q (w 0x26346a08ae71446 0x20dc40782990ab2 0x102e0fc8563119e 0x35045b88579186d) (w 0x15640fc840b132e 0xd6473b41f98532 0x4c006836f002e 0x35ea14cc4c10966)))) (q (q (q (w 0x31843fb436f834e 0x130619287e08817 0x158e1718da90fa5 0x1d6c1918bd30689) (w 0x20f4417863d108a 0x1db449f87790dd6 0x177427181f90eb7 0x17b43c587d2931b)) (q (w 0x13a42758db31bbe 0x20bc02d85fd1ba2 0x1db449f8915107a 0x21142ee877712ea) (w 0x263427181f90c7a 0x12b66ee84ac8f17 0xea41d280c517b1 0x2ec46e884eb1b66))) (q (q (w 0xe9603588c8818b 0x2c424c6c06b1725 0x36cc275499780d6 0x1db4573c93f122a) (w 0x23ba5c9c77712ea 0x2d543374c3797e2 0x1e2e29b878a8cdf 0x245449f87730189)) (q (w 0xc8c1bf86e30dce 0x2f641268b790632 0x3164cc8bb109d6 0xdfe5fe83e1142d) (w 0xd1a5aacb930bb9 0x3742630c2f30492 0x18f44094c999332 0x1e2e3c584e303f2)))))) (q (q (q (q (q (w 0x204e30e822f0ae9 0x1bb269dc5a71212 0x12e22a84570096 0x17726a0c1a709c1) (w 0x138c0fc87b10eb6 0x32645aa80c48eb7 0x38a444487c311ba 0x14d41b4850709ea)) (q (w 0x138c0fc863d0eb6 0x60a062c78b0ab2 0x34a407180e50616 0x39c428385b91b9a) (w 0x156406284c506d2 0x13d46a540c58f16 0xcb431241f99c52 0xcb607f8cf28617))) (q (q (w 0x1d6e06580bd0cbd 0x116c1f0848f0809 0x7c27584e91ba2 0x1e2e1b4839e880b) (w 0xad41838c9b1445 0x1b6a64cc5d304da 0x7c02084050846 0x47408c845708b6)) (q (w 0xc8c2ba44059ad2 0xd1a2bac9e118da 0x9840f987fd14fe 0x359c6118ddb05c6) (w 0x144416584e90912 0x19a436c86eb0a62 0x25d43b689150ef2 0x1f8a0f9c5dd0eee)))) (q (q (q (w 0x12244f747fd8a62 0x17c42ac8d67168e 0x25d43bc86eb0c7a 0x6c40f949ef8eee) (w 0x2cfc3f241f3818a 0x376a53fc5dd0eda 0x42e28888870216 0x3a1c7ed85b30e25)) (q (w 0x13142598e9b0a0e 0x253473d8b4706d2 0x18f464281f313fa 0x3142fe861b0be2) (w 0x141a0f9c53100de 0x200c1b480b91b9a 0x138c07f832d0232 0x1ddc4ba87790d02))) (q (q (w 0x20e463647138bba 0x2c5c256894d8842 0x21dc5aa84e91ba2 0x25d42ac871310de) (w 0x1a0448a893f0216 0x17743bc876d0eee 0x7cc165805b0bfa 0xc7c67385208e27)) (q (w 0x1c4c423885f01fe 0x1edc08e41f383e6 0x1b643408915053a 0x2f43bc876d0636) (w 0x6542ee8ce90196 0x2154389c0ff04c2 0x1bc0f982cb10da 0x39c20f9c0c50362))))) (q (q (q (q (w 0x26c23dbc17b06d2 0x2bbc3f18243063a 0x32143be84b31812 0xfc450d477d8c7a) (w 0xa642d98f0d0afa 0x1aac7ca8d67168e 0xa6631e85f102f6 0x31414c877d10d5)) (q (w 0x33e420242998a62 0x42c46d86790e62 0x1edc07f853111a6 0x9ec062805b0bfa) (w 0x376a085c1f30532 0x314288810b0f6e 0xc4c4ad410b83e6 0x150c20242998dfe))) (q (q (w 0xee45e189330cf2 0xfc607f831f058a 0x1a0448a89750809 0x17743bc876d0eee) (w 0xfc447780ff0d57 0x16c2fe8a7f0532 0x3e4355429984f6 0x9ec02d85fd0fae)) (q (w 0x42c0f9829910de 0x34ec2ba804a8217 0x374407e86fb0ebe 0x25d4274840509d6) (w 0x1ddc3408915127e 0x2d542ee87790eda 0x374458b84ac83e7 0x1de43408b9309d2)))) (q (q (q (w 0xa662ee877712ea 0x2bbc213800d06ad 0x67415081cb1a4e 0x32142e985f10cfa) (w 0x31c27341cb8c7a 0x31d4251851287e3 0x1852202c61b1136 0x25d408584051706)) (q (w 0x18f42f885dd0eee 0x72c0768658880b 0x31c17783f10232 0x42c06285d3080a) (w 0x1bac4fe889b09ee 0x17743bc86690d02 0x2534191866e8397 0x374414c89e118da))) (q (q (w 0x2fc46b484e909d6 0x25d40e5888716aa 0x1db43bb8915127e 0x16c2fe89fd0bba) (w 0x393c22386148397 0x17c431e8c991a4e 0x23740f9429984da 0x369c3f185311112)) (q (w 0x72c13d8299110e 0x16c2fe84f71136 0x264a0e5c10b018a 0x1b7c2ce81ff0ada) (w 0xffc1218bd313ee 0x276c1a083a90d86 0x2ec45aa84eb1ba2 0x19a437582ef1106)))))))) (q (q (q (q (q (q (w 0x35a43bb89750ef2 0x1db449f8bf1122a 0x4c1ac42998bba 0x3214259830d002e) (w 0x156431e8d671302 0x17741778fbe861b 0xaca1f8c85f018e 0x17042d9880d0392)) (q (w 0xfc414c8ef4880b 0x2e4646429982c6 0xb8c37586810cd2 0x34a43bc8dcd032e) (w 0x1f342ee84c5160e 0x3e621f8c5b910be 0x16e46e686170172 0x19a44ba8803088f))) (q (q (w 0x138c2ee87790eee 0xc3414c83f11dea 0x3a6c738850702c6 0x156408583691e9a) (w 0xa6606281cb1f2a 0x288c75c819703ad 0xad40bd8e050602 0x3140e58f950532)) (q (w 0xa6603781cb8216 0xa1c5f785910b19 0x2c9427081dd190e 0x175c25f805d00a2) (w 0x9b46bd8edf1012 0x3292143c19f056a 0x175c14380df1e3a 0x20a209cc139056a)))) (q (q (q (w 0x4e4400881b03e6 0x16c2fe829904f6 0x42c0e588090a22 0x58450340c5818a) (w 0x223432d410b82b6 0x3f40b8869715da 0xa0c110826304ca 0xd0413f8119160a)) (q (w 0x1bac17780c713b6 0x17743bc86690d02 0x72c7bf811e8397 0x19a434082ef018e) (w 0x2dc20e5c5dd0ef2 0x262a0f9c46f018a 0x24ba143c46f018a 0xdf422d4299817a))) (q (q (w 0x108c6df430d81fa 0x1314334844687e3 0x72c2ee87bf0ef2 0x39c40b1817b10a2) (w 0x3142ac83690a0e 0xa1c23784f90362 0x341437f41f383e6 0xc7c4fd4287919e)) (q (w 0x17743b682870947 0x39bc037813910d2 0x3160f980c5101e 0x148a09ccc3d0ed9) (w 0xa1e0cf82b50bae 0x762062c46f0189 0x7ec02a89290472 0x9c413783530356))))) (q (q (q (q (w 0x34ac0f940558b6e 0x196c35a40c5818a 0xdf448641ab849e 0x32c20f9c0fd00ce) (w 0x12fe07f852119f2 0x22e2273cbaf11e9 0x21bc47788dd181e 0x11944544513907a)) (q (w 0x14864758aab092e 0x75a291c2e3178d 0x18b42704575856a 0x11b445c458d98ca) (w 0x23740ac88d28b6f 0x144a32cc8b911de 0x19642db88e70a6e 0x234c4f785208a27))) (q (q (w 0x17743b7891f0a62 0x23bc2898469118e 0x247c53645139172 0x11b447345218ede) (w 0x144e45c85130cb3 0x1f9a337ca6d10ad 0x1db449f861f064a 0x1aae2a185470bba)) (q (w 0x2dd236fc9cd0c3d 0x1aac28946fb8af2 0x1aae19286248a27 0x19623afca0b0875) (w 0x1522289c8b90a26 0x154453645498316 0x1df632688cc8cb3 0x22ba3dbc91f0c11)))) (q (q (q (w 0x6a2400c8cd08de 0x200e293852500be 0x20262d682651d9d 0x213a40dc05f0565) (w 0x1cba441c84d00b6 0x4440580c500b6 0x387a446c0150016 0x33fa4adc509042a)) (q (w 0x11024c9cc3900b6 0x1a04066811f0046 0x1106399896f0e76 0x160e2c1838b1af9) (w 0x27ee6408f4b08a9 0x29fe08e801f0231 0xfc63f869315a1 0x316436d86938076))) (q (q (w 0x1cc45188a7f023a 0x3fc59f8d490cf2 0x47404984ea9557 0x3fc6c886790e62) (w 0x2ae258bc7b9068a 0x2e2a5aacbdf17c2 0x328408c811f007a 0x2dd62e48b749717)) (q (w 0x2e4e734805f1855 0x2bda0b2c2f902c9 0x3f7c4a484eb1ba2 0x1ddc4ba876d122a) (w 0x30261238bd895ef 0x2de42ee8ce317b9 0x99c01f813097bb 0xa6c14f8a7f023a)))))) (q (q (q (q (q (w 0x1b645cc868117ba 0x2ee2607c5dd0ef2 0x304400c495792ae 0x122424b849f0e5e) (w 0x219c02d88648033 0x30f617780429823 0x6943b3823f01a1 0xbc402140d183d2)) (q (w 0x319629488b08ecf 0x143a643c0a90225 0x9fc0b185a90cb2 0x2af232cc2f10506) (w 0x3144514c8d894a 0xbc46cf4c9980b6 0x329602288349937 0x338e0ae81610a55))) (q (q (w 0x33a640585d5070a 0x33ce26c84d71d0d 0x341642780c51105 0x1c94693c5330e55) (w 0x2eee2fb8bba8e4b 0x2d1a695c4890c11 0x143269dc5f10c7a 0x14360b0815b0ab2)) (q (w 0x14440ad8f3f1135 0x35ae18a83409a97 0x226a6c2c41f0875 0x363e2888d898216) (w 0x2eee1d983af1775 0x33726cdcf590edd 0x394188495992b2 0x57c0f5840b0522)))) (q (q (q (w 0xc463fb81f702b6 0x12a432e84211639 0x32c06780c7017a 0xbd4744440b8e0e) (w 0x12a61308d368843 0x197258ec2e31c09 0x114269bc0bf019a 0x3676244849f18d2)) (q (w 0xf6a672c26d19c9 0xfbc6be4d9f8b52 0x15dc2dc85f70bf2 0x7521f7c6451a2e) (w 0xd126d0c2b5033a 0x19526d9cc2f1d12 0x25644894655817a 0x247c75449598836))) (q (q (w 0x1cec39986691b7f 0x36fe4dc8dbe9b87 0x28ae05e816b1455 0x372602d849711ed) (w 0x182e2de860b051d 0xfca1c5c38b0df5 0xfce0f4820d042e 0x3fc5148acf0239)) (q (w 0x377625a8bbc959f 0x1662700c4651161 0x12d40064e038c9e 0x8144ed4e198986) (w 0x13d43c14e1f8416 0x152617585489c43 0x28a40b280bd0196 0x1b64334829d045a))))) (q (q (q (q (w 0x23bc42f8d1d04c2 0x31447b8163113a 0xe7a0b2c84501fe 0x38de20a838900e2) (w 0xb8c6954a9f953e 0x10a406f89a5127a 0x332454f85510e7a 0x38a46e0818106d2)) (q (w 0x1dbc48f87790d02 0x3fc06288f70bba 0x59414b85db0582 0x34c70088c10362) (w 0x98464d41659162 0x13ec6588602953f 0x1db448a876f123e 0x180c2d285009963))) (q (q (w 0x1a7c7928ee28b4b 0xc6c18a829d0d4e 0x1692695c0ff0536 0x34ac17a85551962) (w 0x1d0c3bc86810db2 0x1db448a876f123e 0x169629880ff0bba 0x16925eec31b17b9)) (q (w 0x1db448a88ef126a 0x5ec46d80ff0bba 0x31447b8a9f10be 0x34c70088c11162) (w 0x5960b2884502c6 0x169605c8eb70fdd 0xb8c4438bd7050d 0x1bac42f85a5010e)))) (w 0x23042ee87790d02 0x5a589f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,4361203391989789400602839052197981),(23,98967322140813),(24,108313439240333),(28,547233879010451197975512285317),(33,572010483016966175),(34,1026920227353051177),(37,846783027168961058541601931340),(42,38386042690662957084099721668462919812),(45,16979255381),(48,7932847631706153353351),(55,139103724535895),(64,71333560125763489279221905),(67,846777347407683732),(68,633901773749043862782241898658),(71,77077544220451813343961250),(76,62870636581021727692275848),(77,235853633560605),(89,100067639189659),(90,117661972979867),(91,7748447747163028619411),(96,7896165820435117408342),(97,125352446074910),(98,139102516093015),(104,1040432681274695830),(105,139646433427540),(116,125355600846878),(129,9445872497403442348194),(131,1139537711398051893),(133,15369674915),(134,212945636025492529259076435972),(138,188022595969046),(146,85837127803408787481796628),(147,10404224882845128286229),(149,991299),(150,66498963579883003948712076),(152,262463237744553761983627837444),(156,207266465660990),(164,123707138408500),(168,14094852773213029195798),(169,218259904036963),(170,12987660880253854023777),(171,224307217989731),(172,140203236565207),(178,1144005023517802551),(179,175925014814737),(183,6247244631740855176926266120110086),(184,10773348923201055662084),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(202,36573769570976976991485972),(212,819750800968704134),(213,32038674262801896899411984),(214,1035923583082487942),(215,1035927981531652230),(217,792375319181330021054232731685),(222,14906410421715883859997),(225,115465034463106038147768342),(229,4464562473632761446429),(243,311992928758686608703401328670),(247,28790497360),(249,56630687637511),(250,391847256468676661),(252,76775497440173167433728121),(253,102266259734690),(264,140753461969069),(269,227057674412070),(276,1396146124410445839),(278,1387138925356941332),(280,135255434215631),(281,128452426897000134244352014),(286,8707903660211597377704),(293,2150158271677774314969489413120046),(309,15089697890763104739346),(316,837769598330101906),(323,1040435979809628329),(332,5838905363),(340,855785096552431766),(344,436896997979709460),(354,1860113648220561463),(356,123160269340877),(357,1491011),(358,14905252968024146075666),(360,990909030104211589),(361,1135011022027194523),(363,1121527164602957921),(366,140754199961781),(367,1108009767241474203),(371,175926021578769),(382,307041168527758110209454997532),(385,633901773380000877872617373853),(389,1720444884026253343),(390,188023401275399),(391,1441220602986995729),(392,1135024216435089460),(403,210015244214303),(406,1261055728110968861),(407,15238051037014668599383),(410,633902378470275633975542595758),(411,17047216310),(413,1035950524204638342),(420,80273342496835),(421,32040223973969267557703684),(423,1387141674538803220),(424,216060880781411),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,1878069770868924493),(432,1459212463857246212),(433,1459221259950268420),(434,990909030104408212),(439,8523251547150365376647),(441,77380587548290036698243229),(442,1026937276964839556),(447,871548175553122928988525305935),(453,1108012517295841487),(455,1035945575865442438),(460,9445795941160599322792),(466,15089828501748629823497),(468,15053020595190753755202),(470,923326993851793540),(472,932334193106534532),(474,1711437685778645052),(475,986377388634980484),(476,69826371051575),(477,119860593524899),(482,936862535100989575),(488,140753461944496),(491,7564052382712339865754),(492,9445881522749269713084),(493,563017031751532604),(500,8377581055865997461109547511439430),(501,1932078327082958862),(502,9445872513349582553256),(503,9408879932815751585954),(504,22951944211),(505,1153061158020030629),(506,77380661434355418943291554),(514,8375677594009993519254),(517,8215222669483448878810431394062357),(519,1139536613564719249),(528,14905532219789083648055),(536,5152348607824438992527745109786772),(540,1139540462795194525),(543,7748727293939270622000969662742559),(544,194069977014277),(547,6247608626919592062976466960687140),(550,1031448573777313941),(551,125359158239381),(558,9445868003702574022860),(559,9187518998430524686487),(561,1148538315932745878),(574,15503483006),(575,15385147558010829815834),(576,9371756706654732345429),(578,4686017983609291055124),(579,5071174397523272421231499501068471),(593,15238051006225121468471),(596,562984041973194774),(597,462804624196584106184806590227570263031828),(598,2515281262251981731506388558430236),(600,9150598491985956544632),(604,1116991672157921332),(607,69825901289527),(608,123153825923135),(612,153937332576278),(621,21104030009139818081447655068085469228),(622,14942159966420623998980),(623,139653010940118),(624,130857387475110),(627,139654620708927),(633,1121500773102297223),(635,15436906723),(646,139103590449315),(649,7181353014),(655,15385147558008749203476),(656,1697925787183579189),(657,208924122259563),(660,17114800312),(662,756690505009790997),(663,1022608294705032921026428330006),(671,1531274456680013892),(676,170158797070203461017491916287379673071620),(677,68727597301805),(678,69824827285535),(679,572025877991768119),(683,1639370194458083372),(689,1441255795882713128),(692,27917795388),(693,1135037413527748780),(698,6752323579278615953572),(705,1148544913740849359),(706,1148544913941913775),(707,1144045712428351662),(710,77077544364577448055324822),(717,1148554809681158351),(722,628938224240592070901676941364),(727,1927607717301207090),(731,16710983766),(737,1139527816062607517),(741,69827377684535),(751,126459139391609),(771,114852565098902885036040252),(773,9482766002593493065876),(785,227057674412054),(787,136354073288824),(794,1153061708313116862),(795,69824827285552),(796,1711436585126027349),(801,11363649245956354228265),(804,15238051037014467272791),(808,270245118055989268),(809,12545173132139743846429),(810,14499438108649581494276),(811,436896997980028950),(812,114859317089171251877290004),(813,1751958533056086060),(814,1823994134176776196),(815,1842008532686258180),(816,1134975281657331720),(817,175925887311881),(818,66497856748212035271245852),(819,28790497372),(820,3547445),(821,990909030104334357),(822,69821590973787791239544854),(823,14020336212679850819691),(824,238049972002821),(825,12544276918013390397522),(827,66526963794000),(830,9224480046622218576019),(831,3514649),(832,3547417),(833,136354474942549),(835,3318043),(836,3350811),(837,153934379515921),(838,3514653),(839,3547421),(840,571991241563480084),(841,391843406231445511),(842,3547423),(844,3219749),(845,3252517),(848,252559716987521837668862312452),(849,4686035991409052844061),(850,3547433),(851,1769972931565568044),(852,262462330902642123870004674578),(853,210015244632095),(854,14757656497436332810258),(855,1819512527466643500),(856,1842030525603495980),(857,14905230450026009223186),(860,1176501089039917271056484411686916),(861,11252991316006586122306),(862,14352044320389790793794),(863,14499618272979467206722),(864,14794766178158820032578),(865,14942340130748496445506),(867,1139547610896007344),(868,4612100396326377136148),(871,752135226322501640),(872,12214525975),(874,69824827285557),(876,3547447),(877,207993875794555023565875363844),(878,1148544913472413864),(879,1445725307562475582),(880,421967749342159459622661977500297076244501),(885,3547457),(886,32040297760945562395926534),(888,74355579301687959164289076),(889,3318085),(890,10330555025432120459270),(891,3252585),(892,391846156621488159),(893,1108012517295775942),(895,140204712976574),(896,140204444541112),(897,1396146124611698710),(898,1878068121400131634),(899,3318109),(900,188030649032774),(901,80273342496875),(902,124826276807620178953437188),(904,1396146124611698719),(905,36573769570983024439762984),(906,9076816018191838306482),(908,562984041838952484),(910,14093884496543828525100),(912,1878069772278399068),(914,8412471982622296277095),(915,1040401341031833655),(916,11437936136655317950514),(917,1026900988382969956),(918,14906410433264178659369),(919,954843394345042004),(923,21542740060),(924,1134987379439861884),(926,1143994578694602878),(927,963850593599782998),(928,819735405523927094),(929,3416421),(930,3481957),(931,3481959),(933,1035908187637710950),(938,4021840609817492029444),(941,1842008535035191302),(942,1008886589873487968),(943,102770058275970783923052564),(944,1652879341253935148),(945,810728206269186100),(946,1860053722890649650),(947,572025878662783007),(948,51177427936563469212387987540404125700),(949,51177427936563469212387987541813526534),(952,3121529),(953,3449113),(957,1117012568181407864),(958,1157563659410440288),(960,436899747228860438),(961,1040455772025577638),(962,68725651447861),(965,1031441426616467592),(966,1040455772025577641),(976,8120967260),(980,1144040757645844521),(982,3394592769464886288404),(983,77380661434337277001351325),(987,1878069771338743868),(988,176477455237175),(992,436899747228737567),(995,7342659926432953974919),(999,12544348973408069525524),(1005,80273342496798),(1012,262463237744594295481530769412),(1016,139103724937380),(1018,824258248953725061),(1020,1108012515215138985),(1022,125352446582814),(1023,153935319040019),(1024,138546787385428),(1025,74357719596934550942761128),(1026,1148554809681100897),(1028,8458012418422712550114701357514758),(1030,1022421581367271574),(1032,136351858475049),(1033,115465919361883271307313215),(1034,9224493560170953719986),(1036,1153060607593250989),(1037,74356280566225577106915463),(1038,1153052361860325581),(1039,7932928714643804070023),(1041,1148557008569802909),(1043,9408969982265559056532),(1048,1148541615004549255),(1052,1540292102368976978),(1055,1387177408666705956),(1061,8486159873128128094249),(1068,1720444884832018511),(1072,129757741613093),(1073,126459139006505),(1080,32947139744644019507281964),(1085,77075810226508334890238102),(1087,69827109027871),(1089,1139528367697461300),(1091,1144040764491153529),(1093,9445881522747390468275),(1094,139102583545977),(1095,262463237744567271133242507268),(1096,1396163716932083743),(1097,1148556458747240655),(1099,1116972980930379896),(1101,126459139350649),(1103,98966516506685),(1109,8120967248),(1117,14026743905),(1124,1842020080779714564),(1130,1387155418501259300),(1135,1711436585125765173),(1140,887275652884635668),(1142,544982287847432228),(1144,103374594950219899986845703),(1148,175925887426591),(1149,1540287703248683087),(1150,626473226892776360600414953525),(1151,9076653869361651949718),(1152,6936804533563372576901),(1153,210015244755006),(1154,188022327517206),(1155,114860497212369227316109380),(1156,210015244410942),(1157,47833453608980),(1158,47833453608968),(1159,7859209291242790887558),(1160,1387155418501308469),(1161,1387155418501275701),(1162,3383639),(1163,3383607),(1164,30239120154632),(1165,279253417023684628),(1166,46732935602207),(1167,3416445),(1168,4612172460519632535612),(1169,572025879401341020),(1170,563017030409396301),(1171,1400667318371532822),(1172,130857387319462),(1173,153937466810388),(1174,47834460241940),(1175,5838635027),(1176,14094708658021731852310),(1177,1544804495337644054),(1178,188022327238678),(1179,1396149973036736534),(1180,11437373172956055117855),(1181,819724959290679350),(1182,1031445275242807444),(1183,3383679),(1184,4686036011753104982076),(1185,9297731038477850157111),(1186,1387141674136125469),(1187,47832312832029),(1188,188022327394335),(1189,1148557009912430812),(1190,14094852773212559466583),(1191,1035925232349929606),(1192,1540347084392816662),(1193,98964100251700),(1194,3137913),(1195,11437553349376742924335),(1196,3210116313280722427957),(1197,8707894651362471116941),(1198,25568968752),(1199,274854729019115366590001463342),(1200,11437553313092724973609),(1201,436899747228958742),(1202,1035951067718484009),(1203,572017632325795902),(1204,1031448573777354885),(1205,37783433354932895502188564),(1206,227057674961006),(1207,3416405),(1208,7748727293939270622022412823879742),(1209,139103590695108),(1210,3514721),(1211,53332488470588),(1212,76169374120719644240347284),(1213,4612068857384486019092),(1214,175930383654953),(1215,1148555905367113890),(1216,1153061709319864508),(1217,1531332185201221714),(1218,12987976057451650277382),(1219,176477455425558),(1220,11437373169107428777991),(1221,1035953273654157408),(1222,153934379589637),(1223,262474118076930293647676858374),(1224,1112492474403037332),(1225,9335034403677772824780),(1226,136905774579798),(1227,153935184994309),(1228,2891897),(1229,262470492037476332793191841836),(1230,1148557008570138820),(1231,1148549309102653602),(1232,12818784304),(1233,846777897163399315),(1234,959370087072440467),(1235,3088693),(1236,2531449),(1237,544965795038658580),(1238,9408695262688423854230),(1239,1842030525804879918),(1240,47832917008432),(1241,21476401329),(1242,188022327517215),(1243,105015844151461),(1244,3416373),(1245,1153060606586618013),(1246,2535563670948496279326199804018734),(1247,1535760461839237140),(1248,25692699239112873404039188),(1249,1071983718196240553),(1250,33551602663459632861003820),(1251,572025878663102526),(1252,7010591510958125162646),(1253,1148522920622260386),(1254,3137857),(1255,69827377365023),(1256,69219120699700039325655188),(1257,3514709),(1258,140204713124024),(1259,1153058410314768553),(1260,3449209),(1261,8120664112),(1262,66526158282805),(1263,544983389372448788),(1264,210015244476478),(1265,569516195697485668369336287366),(1266,1148519070989205558),(1267,572025878662799389),(1268,1531270607113969684),(1269,1040432680804884615),(1270,3726481021160122384392),(1271,1697997264231637089),(1272,7932928714643804045462),(1273,6715317457704702353462),(1274,247725469846388756),(1275,1819524075560099884),(1276,34088887156744),(1277,945889561694751010236702318674),(1278,1035953270701367348),(1279,210015244754999),(1280,1396185707164614694),(1281,571990141716283430),(1282,75264044833085625088704680),(1283,125909249728676),(1284,9076816018191502762162),(1285,1387154318989631508),(1286,238718270457430036),(1287,77380587638366978658607266),(1288,175930249445405),(1289,3449175),(1290,572024228724490271),(1291,210562315862086),(1292,175930383663135),(1293,9445881522749001547998),(1294,15385147574503235821645),(1295,1139540463332327612),(1296,1711498158918287452),(1297,1139514621721690274),(1298,1441275034584481852),(1299,563017030140919868),(1300,1387141674270367780),(1301,454911394677334035),(1302,9335083945472764264652),(1303,828762948898160788),(1304,30238650310675),(1305,1720474022225756212),(1306,175930383720496),(1307,9335160511064274591891),(1308,1396149973036736550),(1309,1139514621251829917),(1310,572024229395660862),(1311,4685909891720205819926),(1312,9224412492627606724791),(1313,11363649245956488470569),(1314,27918082140),(1315,25569271900),(1316,3514711),(1317,1121499673590669445),(1318,27649646684),(1319,563003285574426694),(1320,9076622340864583655447),(1321,9334881264245931221125),(1322,23019135068),(1323,1540347634148630612),(1324,436899747094741012),(1325,1711437685778645084),(1326,1396185707164639270),(1327,9335160511064878760114),(1328,12544222866021097578525),(1329,188022327517254),(1330,1387177408264028180),(1331,130855843790957),(1332,279256165802983444),(1333,136903559659604),(1334,1711436586065690677),(1335,391851654179627039),(1336,279249567927681041),(1337,77380587633863380306436277),(1338,563017030878871612),(1339,1787965337157812228),(1340,3210102794234831880214),(1341,391851654179627046),(1342,136901412159542),(1343,18790662149),(1344,136900472635432),(1345,4464566959640202780692),(1346,270246217768943636),(1347,139654687866964),(1348,33551602663466231138934790),(1349,13909259409475521249300),(1350,136354542321748),(1351,115465402853049207440023596),(1352,567044848352607465658708041748),(1353,114860497212360430753120276),(1354,1441250845328310320),(1355,139103657287801),(1356,9445868003702573760684),(1357,18858385500),(1358,153934379532305),(1359,563016477566214180),(1360,15385147574503101579341),(1361,1531305793096949828),(1362,846777897297813668),(1363,130857723240624),(1364,153935319212039),(1365,309514329482501460123195793436),(1366,1720480069539807342),(1367,1387155418165714980),(1368,1121496924677243028),(1369,1031448573777313925),(1370,170427993604127),(1371,68725986992181),(1372,1783483730447679532),(1373,4686035991410394767380),(1374,414379000178327572),(1375,14610298737421724516418),(1376,851279847053607069),(1377,1711436584052219964),(1378,15385147560759206117436),(1379,141303955308668),(1380,572025878327296055),(1381,1121476580557750356),(1382,92367500075048),(1383,3210003715043231039496),(1384,1396163716931960863),(1385,828761849185280148),(1386,1387155418031472676),(1387,1121499673590669476),(1388,114362498449417),(1389,154487894016080),(1390,1121500773102297238),(1391,65894242622850078675615876),(1392,139103590686896),(1393,30240126771222),(1394,210015244238899),(1395,15238595941778422685775),(1396,6715317451105015078933),(1397,414377899525832712),(1398,1751936540138848260),(1399,140754602811568),(1400,126037158072189611890327607),(1401,3394583760612337287176),(1402,138546787115063),(1403,113945169645319423181185040),(1404,1071983720276615343),(1405,138546787311639),(1406,193520556744733),(1407,1265559329550417942),(1408,391859901523484692),(1409,26297162157928486757777430),(1410,1441321209106374676),(1411,76473265944715673285705885),(1412,53332488454192),(1413,4612068869477637472276),(1414,414377900465373204),(1415,123314344747336099095494722),(1416,153935184723973),(1417,391846156487073814),(1418,15369781453),(1419,436896996771946513),(1420,1121519458960252949),(1421,123151745278007),(1422,1031424932129873981),(1423,1531292598621872157),(1424,12544348966810663755796),(1425,136905708282040),(1426,17047216301),(1427,1121523316177813670),(1428,14362534021),(1429,1135012122142802076),(1430,9150553435095270719608),(1431,1031444175261311141),(1432,616568497025452864129841119367),(1433,314470321470415540720478142508),(1434,1823994134915096582),(1435,1261055728110870545),(1436,9076626847213795401751),(1437,1108012517093335079),(1438,8523251547150365376687),(1439,227054990057503),(1440,66526292647958),(1441,1108012517093662791),(1442,1153060607123431581),(1443,1153060609606852796),(1444,2251609936497483573855380341899308),(1445,1035945576267300947),(1446,9445881518900173889726),(1447,1022420481855627428),(1448,1022418282630906004),(1449,140753462108336),(1450,119697677108564914904727598),(1451,127008962699430),(1452,8523224525002509566087),(1453,76775866172376166591283348),(1454,1711436586065502237),(1455,8449437547608159789189),(1456,9076874545743393079471),(1457,9371756723147742289941),(1458,9076626847213997645974),(1459,69826370846768),(1460,626473526762809314453939830934),(1461,8523251547150365401238),(1462,572025877991931935),(1463,1711437685778513980),(1464,1035951070872805472),(1465,981897982156251301),(1466,1121527164602982598),(1467,210015244754975),(1468,8120680496),(1469,69827108929567),(1470,77380661402821425928437922),(1471,1148544913941913769),(1472,34087612088337),(1473,23624130657),(1474,3689691127350883926025),(1475,210015244214327),(1476,846777897163571333),(1477,841883855432596268745663037460),(1478,15384967400829514850324),(1479,1787965339640979460),(1480,64079746868077093224218708),(1481,140203236565127),(1482,436899747228958775),(1483,572010485097603134),(1484,170428463505427),(1485,136903425523796),(1486,193520556793941),(1487,1148557008100319422),(1488,153937332396051),(1489,4685909894469320687636),(1490,194072326029374),(1491,1396161518378606614),(1492,3394583749619435692052),(1493,136347495424055),(1494,837766849014022289),(1495,136347965653055),(1496,193520556793885),(1497,1720444884026318879),(1498,14647975849154721423391),(1499,11363649242107861958661),(1500,14094708658021262041135),(1501,1148553159608279203),(1502,1144034165945630846),(1503,572025878663102524),(1504,3689691126247949647876),(1505,1589840491611349014),(1506,1585335794821406800),(1507,208924121587772),(1508,208915598762076),(1509,1148548762702717136),(1510,1711436584052031547),(1511,1720444884831576111),(1512,140204444541154),(1513,210015244132399),(1514,436899747228983318),(1515,21476401212),(1516,32039854998555396720312336),(1517,1148557009711120606),(1518,66524144853014),(1519,1711543788650594349),(1520,208915598639163),(1521,153937332477957),(1522,8120336392),(1523,1153061707843240112),(1524,26125523829298031266073451462563738204488008253444),(1525,1153060606787821713),(1526,14832050273),(1527,76473819464162811703558306),(1528,25636626539),(1529,25636626491),(1530,130857387729111),(1531,140203236540631),(1532,1878109352213757972),(1533,21476384830),(1534,14094897809210108289103),(1535,175930384293947),(1536,572010484694761501),(1537,108312969494662),(1538,175930249535519),(1539,572013781216280623),(1540,262470492148165809932798926895),(1541,9335174024613210783912),(1542,76170185763930494244798588),(1543,36573917050357822918066198),(1544,1139528367697477686),(1545,819740898182479925),(1546,114907086069852),(1547,14094352912690812280894),(1548,175926021578793),(1549,1148557009711014095),(1550,1153061709319471277),(1551,188022327394355),(1552,34088887173140),(1553,140204712886460),(1554,269902968788186869195566759980),(1555,270245117116448776),(1556,3210116308882340257814),(1557,140203236565158),(1558,69827176153148),(1559,1819512527466668073),(1560,175930383663151),(1561,127008761110703),(1562,6896289166396672231168338775547965),(1563,25637666923),(1564,981902380337037398),(1565,238052791263291),(1566,572010482547023901),(1567,572024227046580253),(1568,9150157084790876725330),(1569,68725651234847),(1570,391843406701314068),(1571,1711471770773463132),(1572,136353871233108),(1573,9150553403207352852573),(1574,9408947493957323702462),(1575,29058646076),(1576,1153060608197492955),(1577,7748194937404771573581172024131628),(1578,1531274456948449348),(1579,436899747228983351),(1580,193522435891285),(1581,4686035998007666130964),(1582,1585335794821341201),(1583,193522435891229),(1584,175924880678941),(1585,53331682820104),(1586,1121512867796861012),(1587,9297978721614351212598),(1588,959366236432547868),(1589,9150125545847710736466),(1590,210015244632155),(1591,553976843054014486),(1592,1711505855499567196),(1593,74357461319984127709347974),(1594,9408978992213727133853),(1595,572010484694507549),(1596,1878051627853299741),(1597,9224480048822248685746),(1598,1148557008704037026),(1599,157233854013454),(1600,210015244755054),(1601,12618969110134265266198),(1602,1153061709319676109),(1603,117657878831238),(1604,64382089111547529435299997),(1605,9408979024649320308856),(1606,4612077878326159654932),(1607,69826370732063),(1608,1396172513025081391),(1609,421967749342159459622661963987299036446724),(1610,9076653871010986516646),(1611,1148547662855405744),(1612,1139533859148005463),(1613,563016477431971876),(1614,3407993),(1615,2793593),(1616,1531279404817883141),(1617,75264709141078651300274302),(1618,8412679167448890220630),(1619,93701159999149065516802101),(1620,175930383761463),(1621,140753461706897),(1622,1153060609606852828),(1623,1153047412648550576),(1625,1540278907021221919),(1626,553996086655246358),(1627,4612122918174616682518),(1628,1860034478551121942),(1629,68915560935102388437680260),(1630,990912328840544404),(1631,125909249466541),(1632,140754200355000),(1633,129757876101284),(1634,227054990278678),(1635,188022327394323),(1636,129757876101316),(1637,9187519006128649724039),(1638,139104933036216),(1639,1153052362329686097),(1640,609136019573626447386241253544),(1641,1121527164602982497),(1642,140753327890608),(1643,563003285842878486),(1644,572025880273862718),(1645,140754199961769),(1646,1540278906820018231),(1647,2809977),(1648,66526292500535),(1649,135255433986211),(1650,9408965501757622247605),(1651,554009278781251606),(1652,15503482966),(1653,9224480049372071608498),(1654,1387141674270367764),(1655,544986138151632964),(1656,436899747228958751),(1657,9408843898519966613556),(1658,175925551824927),(1659,1531277205324726301),(1660,188574767439894),(1661,77380587539275689678356637),(1662,140204443983974),(1663,981901280825409620),(1664,9445881521098727366875),(1665,3375225),(1666,1139528365549494324),(1667,8449626707038980866180),(1668,8449559153044570308740),(1669,15100198979),(1670,572025877857550365),(1671,1040432680737775752),(1672,544983389372465174),(1673,136904633532512),(1674,140203236540623),(1675,1153061709118496990),(1676,175930249560117),(1677,8449437547608025669798),(1678,3539065),(1679,188022327369750),(1680,1153061707440578750),(1681,1387155418165714973),(1682,1139536614907412668),(1683,8412372896833289904169),(1684,9335178530960543547549),(1686,127008962683044),(1687,7932955736241568268438),(1688,572010485164466207),(1689,1445708812404686877),(1690,279256165937201174),(1691,1824004582758588422),(1692,175926021529617),(1693,140204712960188),(1694,1720444884832075831),(1695,170978085101599),(1696,1071983718196240519),(1697,139103590695076),(1698,1396185707164639254),(1699,186922681524277),(1700,47832447049748),(1701,112710881583207),(1702,139102448705566),(1703,1153061707239252158),(1704,2150158271677774314969486728437766),(1705,136353737015392),(1706,69827377963063),(1707,2302073),(1708,9445804952206936891567),(1709,127008962543780),(1710,1441221703773904944),(1711,130857387614374),(1712,74357461319993473558184070),(1713,1711436585126035509),(1714,1387177408264028196),(1715,140204712960220),(1716,22951944259),(1717,175925887459383),(1718,9187518980837935956118),(1719,1139548160517439581),(1720,1441203012210237461),(1721,11879260222),(1722,1261055727171174407),(1723,1153061709118496958),(1724,14094852773213029195807),(1725,8523251547150365376678),(1726,1148548762367180998),(1727,1031424932129874068),(1728,140203236311206),(1729,887308094182588581),(1730,1531274456545263635),(1731,1008876143640313943),(1732,126458132717689),(1733,1040457421293019305),(1734,572025879535558741),(1735,117108928094311),(1736,227054990114871),(1737,77380587633858430155210914),(1738,66526292623391),(1739,66526292647967),(1740,9076653868810755031091),(1741,1697925786243924021),(1742,527425932573040667241065750621),(1743,563016480049299507),(1744,55315034761450421757214855),(1745,170979897286678),(1746,1261131047409213460),(1747,69827109249055),(1748,175930383761439),(1749,105181121517887267174752284),(1750,68727664812061),(1751,139104932528311),(1752,1148557009911996597),(1753,122113314174698170788184105),(1754,6789217063577542893701),(1755,9194905620),(1756,8120352788),(1757,10134429716),(1758,4095636590559383044100),(1759,15385147558008749203492),(1760,1144039660952993913),(1761,13023964316573926596644),(1762,1396163716931960851),(1763,188022327492639),(1764,9371513496330056687701),(1765,3763487110841554223108),(1766,1022438075987951764),(1767,153937466613768),(1768,23623114829),(1769,1157562007659970644),(1770,139104932520105),(1771,382840057213919282),(1772,123323420585954960200024130),(1773,1035953270835585078),(1774,76774943965789516234727550),(1775,20605184100368234344513846969725632540),(1776,1071983720276615337),(1777,8412679160296561352741),(1778,130855843766437),(1779,19948751844240868136501252),(1780,122113313940507691361632274),(1781,140751381332143),(1782,436899197473169428),(1783,136905774579814),(1784,129671388038151777913839637),(1785,1008926177124515936),(1786,140754468847821),(1787,262474421489161483201370275844),(1788,14906410421716219519017),(1789,1153060608197394608),(1790,11363649242107862130708),(1791,9335169515514951745656),(1792,139652406165588),(1793,76776087821565667518972112),(1794,1031427681043259561),(1795,7748786737422446591969367220011068),(1796,77078245444448234050519202),(1797,270246217567690774),(1798,8117526774614708363397),(1799,1022421581635739802),(1800,1396163717401862197),(1801,68727597342768),(1802,1720444885033148487),(1803,9445881521099197178046),(1804,995412629462950021),(1805,227054990057510),(1806,188022327394359),(1807,8121065517),(1808,1040457421293019302),(1809,115465033918169381509677135),(1810,860289795288826018),(1811,1697904892972613687),(1812,1144040760464621689),(1813,153937466695687),(1814,572004986129932310),(1815,12684566576),(1816,563016479982395452),(1817,92364815532055),(1818,1711436586065633325),(1819,127006747533447),(1821,123159597482080),(1823,208915598770235),(1824,139104932913336),(1826,93695846661227923003334678),(1827,93091900287288364071419924),(1828,208915598762037),(1829,1387137824704405524),(1832,98961885397015),(1833,633902377916805748973685366957),(1835,1387164214124453908),(1839,9076838540037124972679),(1840,227056332455986),(1841,1387137825308483604),(1843,210015244230715),(1844,140203236565190),(1845,9408695262138332397718),(1846,119688268305299409180672066),(1848,139103590449316),(1849,1783483730783207455),(1850,6896266878942124191754822730432516),(1852,1711436585126035507),(1854,9408974493560760926310),(1855,2662693),(1856,1319609671501783044),(1858,89618654216292),(1859,981897982156111924),(1860,1819512527802261548),(1861,140203236540614),(1863,1135026966690889852),(1865,1153061707440324783),(1866,125909249400996),(1867,125909249401001),(1868,101167217795220),(1869,125907236135081),(1870,981897982156013608),(1872,819754093932625941),(1873,1387176309222187044),(1874,1819512527668027438),(1875,1008905279020638229),(1880,101166412513425),(1881,1040457421158785193),(1882,153933104422919),(1883,153937466613780),(1884,102266461036706),(1885,6862949995027451101320),(1887,14315123785353289572356),(1888,235853633560661),(1893,67706081564503874487107636),(1894,113812608196743),(1895,69288037731723697135210547218877661190),(1896,1387164214124494893),(1899,981897982156128310),(1900,102768066315863743793913941),(1901,9408979014205906002082),(1902,139646433157143),(1903,1040432131384615062),(1904,14094753694022032130095),(1905,10847144917140509089798),(1906,15827783850135449673749),(1907,207263780757524),(1908,139105067114692),(1909,1139548706112372898),(1910,1842018981268070406),(1913,1139511872942481555),(1915,1026920778719215657),(1916,6247705145132758223095811149037572),(1917,762659319474213650280250245124),(1918,1116978477548609557),(1919,1144000075715485717),(1920,1008892084881104917),(1922,9372062950879570616402),(1923,436896998315237396),(1924,1108012517094187174),(1925,828758550046113927),(1928,1116992771199787031),(1929,1139548160047980764),(1930,77380587539285585618550941),(1932,1148557009911980201),(1933,210015244754991),(1935,1026890542149828695),(1936,6789217066326523355284),(1937,1157552110176641159),(1939,4612122914325990129684),(1940,9297974251003831173244),(1945,9150404785519161172053),(1946,102769025226775806978719749),(1947,98960274808884),(1948,136347495620631),(1950,140202833469609),(1951,15369609380),(1952,9408956494009484279928),(1956,9297978738109106020437),(1959,391846156487016468),(1960,96723142196017547772608572),(1961,126033652911562739270451205),(1962,6715186868708268720182),(1963,135805055565988),(1965,8264713370900475076690),(1966,609126650177158998776142250116),(1968,1134975281657454612),(1969,2535563671855448907461402672087084),(1970,262463237929012188374643032068),(1971,8523413676736950698153),(1972,136904499298400),(1973,136901412257846),(1975,69288037731723697135179020372218626054),(1978,572017629976715281),(1979,12988048112296238161999),(1984,136900472733736),(1985,47834460512309),(1988,7047228246642213429268),(1994,16980418723),(1995,1121523316176773159),(1998,391859900516835366),(1999,1121523315975774305),(2000,1950091627557322772),(2001,15503843494),(2002,12544240880419606929428),(2003,169876023050248),(2004,851279296895164548),(2007,1117019159478968361),(2008,125909249466501),(2010,77077544414110445611589794),(2011,810740300024422452),(2012,1026919682362253364),(2014,66526292647991),(2020,193520556695569),(2022,1076487319165960318),(2023,262463237855265752722788368388),(2025,436899747228983316),(2026,314468809833471633322033012780),(2027,2150158270771006118239079124811820),(2031,188022595969055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc07e8eb5049d 0x88435786a70cba 0x32c658c3470682 0xbc413282630506) (w 0x227447788450b4a 0x19a434086eb02c6 0x31447b85dd0ef2 0x23dc2aa85371182)) (q (w 0x380446088b1018a 0x16960b2887701a6 0x236c0fcc1b103f1 0x22c406985510b4a) (w 0x197407e89349a57 0xd1c1a082210d5e 0x98c14180cb1c3e 0x5ec42f82f104ca))) (q (q (w 0x169446d8d2b108a 0x1bac0b1889d11de 0x1db448a87790cd2 0x22c406288f70bba) (w 0x16960698e011182 0x8c42ad8cbd1779 0x13d40fc83691a57 0x21147148dc10bae)) (q (w 0x217c3e680e5010e 0x29b424482e305ee 0x16a42d28e790c06 0x23dc2ee876f123e) (w 0x380446088b1018a 0x16960b2887701a6 0x175c27a85051a55 0x34ae4228e2903f2)))) (q (q (q (w 0x13d4118855b1bb9 0x38a40fc8d2b0bae 0x39404388451b82 0x21dc17182f70f9a) (w 0x169464d885f02ca 0x230406288f702c6 0x276c45880d31c02 0xa1c44341f981a6)) (q (w 0x11bc4674d2b82f6 0x211412687ef15ee 0x22c42ee889d11de 0x7e40698e011182) (w 0x23940318d0e95ef 0x32243f785311b9e 0x2bdc0bd82b511b6 0x17743bc86811052))) (q (q (w 0x169464d885f04da 0x22c406288f702c6 0x21dc0698e011182 0xc4c6954af782ca) (w 0x17743bc86eb0682 0x19c59a8c2e9a1f 0x301475b8d0f108a 0x1bac44e88ef1b9e)) (q (w 0xbdc2ee87790d02 0x2bdc3e687ef11ee 0x169464d885f03f2 0x23dc0b1816510ee) (w 0x22c470088c1018a 0xb4c0a140d381a6 0x13f446d413d827a 0x19a448f82830cb2))))) (q (q (q (q (w 0x277c3bc876f06b6 0xbc406788f50bba 0x19a448f86588287 0x2f020b2c7790ede) (w 0x7fc14141f98796 0x328c5ba42d38402 0xd521e5c4f51bde 0x238a055c0330156)) (q (w 0x14dc46c44fd8a6a 0x2bde3228be68b4b 0x2ed455c8e731831 0x1a0448f8c0517be) (w 0x1f5439d87330dd6 0x125c42b884918b2 0x3066739834497cf 0x213c5eac0f917a9))) (q (q (w 0x11dc3ea849708da 0x216a23bc4e30866 0xecc2654ca38bba 0x2cec22d43b38756) (w 0x2cee07f89151c36 0x29d2687cb770fa9 0x1b645684a7598de 0x34ae6c88a4c98df)) (q (w 0x2174239846d1105 0x37be11f81fa9bbb 0x38a620484111d0d 0x168c2d082191bdd) (w 0x125c7e94def859e 0x171c5a682d69c73 0x32045a18454969b 0x38f62068cae9687)))) (q (q (q (w 0x33221c5c5d50715 0x355c08e4e438ab6 0x21442448c149c9b 0x179c1ed4c158826) (w 0x305423a885a87b7 0x33c43ea4e4f90a2 0x15746644e558836 0x122472a89529cb3)) (q (w 0x266a727cc151c9e 0x11b44274e5591f6 0x305660a885b1c9e 0x3dc2ee8ce70271) (w 0x22ac42d41398656 0x345a455c5fd1bba 0x2bf44284ce799e6 0x17743bb897508d2))) (q (q (w 0x28ec3d98465109a 0xe147dc85d50ff2 0x377442d8d0513fa 0x339a3d9c7f70bfa) (w 0x17c431e85771bea 0x17f46ee885b1a0a 0x185c2c4861499cf 0x37743d0885a99e7)) (q (w 0x86c4234e4f8bfa 0x14ac3c681890437 0x6240cf821a8f1b 0x16e467984e08437) (w 0x393c244878d0436 0x1ecc1c285d51f72 0x217c68285dd0eda 0x377442d89fd19ce)))))) (q (q (q (q (q (w 0x11a4428421b8bfa 0x216c682821b0f1b 0x3a1a10dc5fd1bba 0x168c60a840718a2) (w 0x1ece10d85591c7a 0x2b8442883ff1155 0x24fc51948ab8436 0x18f442f85dd0eda)) (q (w 0x22ac2ce856d0f66 0x377442d821b0ab2 0x1e3468247b38bfa 0x1e362fe8ddd10b6) (w 0x17745bd89ef10bd 0x1f542fe8ddd10b6 0x86c3d982430f1a 0x1e36013834a8437))) (q (q (w 0x2a523d9c5d117b5 0x13643d948ab8486 0x204c31047b38afa 0x27be4cc8afc9027) (w 0x176413a810f055d 0x1cc1c1878a9467 0x2a5624b8bd48f17 0x32041178e671379)) (q (w 0x3a1a5eac5e70c42 0x303a266c4cd09a2 0xc844de44d18402 0x26f66028345068e) (w 0x286a5edc63d1909 0x17c43198d93047e 0x267e4cf8e0898a3 0x19a406a8a0b14c1)))) (q (q (q (w 0x356399896f0e76 0x1952505c2d91c49 0x17e475c46558196 0x2292530c5a10c5e) (w 0x83c7124c858a62 0x339e0ea820f859e 0x67c15a8db51561 0x844d54ab182f2)) (q (w 0x1d82588cb110196 0x240c4098e67045e 0x3d92117c5e718da 0x29da3b0c0ef01ea) (w 0x196a409c0ef01ea 0x2f0218bc321062e 0xc8621e843b078e 0x31b644c80c510f1))) (q (q (w 0x36d62eb83891cbd 0x2822712c4f5197d 0x3a3c0fd8a09885e 0x175c41282311866) (w 0xa3c15280b69c9f 0x156c72740b784da 0x36d47d8873904da 0xaca152ce2509ea)) (q (w 0x175c0d28af9047e 0xfdc58a801695f3 0x10bc27a878307ef 0xb3c151828e9c9f) (w 0x8c400b42a384da 0xb3e285850907aa 0x175c2438b6b050a 0x10b421485bb09ea))))) (q (q (q (q (w 0x149a058c42f0162 0x2b405882a31c9e 0x149a056c4f50bae 0x17142fd878307ee) (w 0x175c27a826d015a 0x2dac14482ce8163 0xb6c05880b70152 0x171416f82d50bf6)) (q (w 0x9b427a85d7015a 0x2c617b87ba815b 0x69405bccbf03f5 0xa8e056801509ea) (w 0xabc0fd82891d29 0x5413680a915f2 0x175c27a82a3015a 0x142410c8292859f))) (q (q (w 0x3c240fd421982fe 0x2b415182cf0432 0x9b427a85d7002a 0xa8e27a8db4815b) (w 0x141a167c15b0fe1 0x3ec4151855906a6 0xb6e05684f5059e 0x23dc16fcda70fd9)) (q (w 0x17744aa8c8087ef 0xb3e1678824885f 0x5740d38fb106a9 0x13d42eb85270a4a) (w 0x1e0e2bb8487815a 0x142c01a8db506a5 0x9b427a817f0432 0x25b43b64035815a)))) (q (q (q (w 0x162416e88970bba 0x1cf439c85070bce 0x2b427a82a306a6 0x1e0c16d84870ada) (w 0x344210cc4f51f62 0xb744108cd914a2 0xb3c284858906ee 0x3a14405880719c6)) (q (w 0x15b410c815b02ba 0x175c28884f9090e 0xd4a0aec26d09ea 0xd540c0850b1566) (w 0x13d42938525034e 0x175c0ae810b015a 0xb7421788968433 0x141c2ac8589054a))) (q (q (w 0x3ec41b48d2d01a6 0x8642b685771b6a 0x2b427a815d0866 0x175c1c68e5e82bb) (w 0xdc42bc800c8433 0x1dc452d42a386a6 0x1d7400c82a58bba 0x1ce416e889708d2)) (q (w 0xeb47e685590b12 0x142c28381810aa2 0xd40fd87150546 0x14ac2928ce3034a) (w 0x864056826d0bae 0x5741c284f502ba 0x2b62158a5e806b 0x2d6a0aec11116b1))))))) (q (q (q (q (q (q (w 0xa8e1368ad310f6 0xb6e419805b1069 0xdc6456805b1179 0x11fa1c6c02f07b9) (w 0xb0a215c41d0922 0x10be15982a904da 0x396223fc273136d 0x1b64478448786d2)) (q (w 0x1e0e3b689150ef2 0x23c64c68e2b14ed 0x25562dc85f91f69 0x25b630d847d1b11) (w 0x226c14989830a15 0x5840ad815f0836 0x11a462c880e82c3 0xbc43fb81610e7e))) (q (q (w 0x44005801505c6 0x1ddc4ba876f12de 0x2f5c30d847d0bba 0x201c2ee87790dd6) (w 0x2a5c412416192da 0x58630d847d02c2 0x2bdc68b823712fd 0xa6c771829c846f)) (q (w 0xcfc102860292db 0x26fc21e433f85ea 0x3fc493829e936f 0x14441e549278836) (w 0x2ae0ad80aa8797 0x33ea528c63d1839 0x3e545074a5f9f2a 0x2a5e1078dee941f)))) (q (q (q (w 0x2fba4e2c5431389 0x3a641514ab38b62 0x29c61268a708547 0x377a57cc0ff1889) (w 0x79460443c18782 0x226671808883cb 0x92a02ac15f00a9 0x2f245aa41e583ca)) (q (w 0x2d565f88bd48497 0x23623fec7fd0fc9 0x2bda5b5c8e30a62 0x2bc44374bd58826) (w 0x21d22a2c5470a8a 0x2172578c05b1dce 0x1c6c4824bef819e 0x6dc0ca4c0981fe))) (q (q (w 0xa7460489b9045a 0x3fc06782611b46 0x8b64748164836f 0x1772474c5dd019e) (w 0x1544430422d845a 0xd6c21a8d631b7e 0xa4a21ac2f1123e 0x1dbc05c891f0a46)) (q (w 0x148e02d85dd13be 0x39b443a84a311ed 0xdec4b78e69086e 0x34443b7876d06ee) (w 0xb2c20d805b0bba 0x23dc79e8ac08947 0x232425148618f96 0x1bdc3a780cd1dda))))) (q (q (q (q (w 0x144427c81b10a76 0x15429180350596 0xd6c27a8fb1197e 0xd6c4ef817b1d66) (w 0x133c1f740559d66 0x2bdc0e38c2a87df 0x217c0db88768947 0x23a47ce8874836f)) (q (w 0x3ef4423452380b6 0x6240cf85230def 0x24fc4fd452380aa 0x21d42ee876d122a) (w 0x106c02d86f711da 0xacc2d48aac91db 0x3b407e8f6f127e 0x34444ee876f0eda))) (q (q (w 0x3944067841b0bba 0x15b4139809d1a22 0x36d40fd837706aa 0x30cc6c585d71bc2) (w 0x23b627c84f511da 0x277642f814311ed 0x5f4251852311da 0x176c0ad816302ee)) (q (w 0x128e02a841300b6 0x148e02d8b7f13b9 0x62476b8a7b1d0d 0x30ac68a83ef06ee) (w 0x11f429181b71cd2 0x15427a85110bb6 0x21d20dbc4a31e7e 0x15437b805b11d2)))) (q (q (q (w 0x15437b80cf032a 0x1c1202ac5110362 0x1dbc18980ed1b32 0x17742f38cd91a22) (w 0x2bec68843ef8836 0xfbc02d8d8b06ee 0x175c6f083770ada 0x6dc02a8d8b033e)) (q (w 0x6c429d874906a2 0x3cfa02ac51109f2 0x1fb20dbc55b071a 0x1db448a893f087e) (w 0x13d42eb841b0bba 0x2f243c6435180b6 0x19ba1c6c4370876 0x24fc5a143ef8a82))) (q (q (w 0xd442ee876d122a 0xd4627a841b0bae 0x3d2221fc3671c85 0x277a1a8c35100b6) (w 0xe00180a30696 0x28e16682c71c0d 0x1d6438280030d5a 0x1b0435f86c302a6)) (q (w 0x30dc02542c7957e 0x287430d8511059b 0x24fc711876f0bce 0x106c2ee876d122a) (w 0x18e4105822e8947 0x388c25183a71c62 0x1db448f8915127e 0x106c1a885dd0ede)))))) (q (q (q (q (q (w 0x30d462a420b8a22 0xe842488e310c72 0x1dbc48f896f0836 0xd54734422f8bba) (w 0x2ef400b8013001a 0xe86637872286a3 0x21dc0c487ef1966 0x13d41a88d151f46)) (q (w 0x200a1d3c20b08fa 0x128e2ce8527046a 0x26fa1d3c43f074d 0x2d8c3e6843b05f6) (w 0x2f2a291c8f710be 0x122425e85230aee 0x156c79f81b702c6 0x175c118835106ce))) (q (q (w 0x106c02d83a7006a 0x11f402a84f50826 0x17dc68040558416 0x15424081b78c8a) (w 0x303a1a8c0350416 0x3ef443b43a785ea 0x1540db83510903 0x26d43eb40558416)) (q (w 0x3ef42ee876d122a 0xd462d48aa08417 0xa4c2e0826f016d 0x3245f7886102f6) (w 0x335205bc8250172 0x12f64e5855d1ae6 0x23a400180a304d5 0x1b0c0a987590eca)))) (q (q (q (w 0x388c1d48abf0d7e 0x28743758915127e 0x179c3bc876f0eda 0x237444488e50bba) (w 0x11e402a84f90836 0x143a051c20b052e 0x9ae0bd8d7f1306 0x9ac17185510769)) (q (w 0x20e4640426b9c0a 0x17743b68915127e 0x2d02051c0a30836 0x2f02051c0a31dba) (w 0x3cc07e83c70046 0x46421d843d023e 0xfda23cc41b0192 0x12f2051c05b0146))) (q (q (w 0x133c319831302c2 0x28c32285d30bee 0x272c5be40a38416 0x3a3c1b38e9b0417) (w 0x174c4128a610afa 0x148e4e58c94897b 0x3a6c75c81cf038e 0x3a3c1b38f3f1c7a)) (q (w 0x19142e984bd09aa 0x2fba25ec8250826 0x12aa29dc0b91afe 0x11e44a6853b11f6) (w 0x1a044b78915127e 0x17743bc876f0eda 0x106c27184bd11ee 0x226447580a309f2))))) (q (q (q (q (w 0x15447185351086 0x2bc42ee447980b6 0x21d42a687ec8957 0x12aa25ec05b08f2) (w 0x12f447b8f3d016e 0x238c29a884308f2 0x344205bc05500b6 0x8b4423447981fe)) (q (w 0xe7c1bb84791d42 0x3cfc0bd836703a2 0x8b6322848083a3 0x12045778fbd1dad) (w 0x12ae1168e3d0146 0x15f426a89a10c69 0x28c2408fbd1dae 0x104c255824303a2))) (q (q (w 0x37da0e8c22d016e 0x33405f829d06a2 0x1dbc77385170db2 0x17741178d110ef2) (w 0x20ec41e80ff0836 0x15427c81d1105a 0x3ef449d41d1816e 0x3ef443641d183a2)) (q (w 0x74602a81d10a6a 0x8b602a8d970fc9 0x3a72105c5d30415 0x15f412b820d1e7e) (w 0x104c2ae821119aa 0xeec0b08d4e86a3 0x14d41a8820b1a96 0x276c58e885e8957)))) (q (q (q (w 0x176c5a982430286 0x2b0476c44bd816e 0x217c3b78e0512de 0x20a42ed81430bba) (w 0x2ef229dc0b70a2f 0x12f412885811c7a 0x74405188450a76 0x39aa25ec22d0a6a)) (q (w 0xe7c13989ad039a 0xcec1a981fb0226 0x20c41dd8017001a 0x325475c453b89aa) (w 0x38f46a581c7039e 0x174c209853b1e7e 0x3cf4255853506a2 0x5860b089ca8957))) (q (q (w 0x5842558d970fa5 0x15422984bd06a2 0x8b429a81d10146 0x65c15a8d1a8147) (w 0x50c28b885f04a2 0x14d40518645108a 0x74405b85db045a 0x369c47487d48147)) (q (w 0x1dbc4b7891f04d6 0x2dc05185dd03a2 0x23a4163422d8836 0x13e411788dd1112) (w 0x1bac3b785e7143a 0x245449f8e230ef2 0x9ae20d85dd0eda 0x2ddc13585350fa5)))))))) (q (q (q (q (q (q (q (w 0x74414b8055045a 0x28c2ee876d127e 0xd6c56c4055816e 0x8bc27d8c548147) (w 0x247c4b784910c72 0x1ff205bc5dd0ede 0x74602a8b4101f2 0x247c4b7867314b5)) (q (w 0x14dc421422d871a 0x25bc116422f91b2 0xba4359422d923e 0x9ae2f383b514da) (w 0x81410488d51bd1 0xc13585ff0aae 0x1b0c0a987510e0a 0x234c7de8e6d0d7a))) (q (q (w 0x247c3bc86690dd6 0x388c2f38a1d045a 0x2dc3b6893f122a 0xe20d85dd0ede) (w 0x175c3fc82b51e41 0x388c1ae82cc82a7 0x744288841b016e 0x1db449f89150ede)) (q (w 0x16c16f861b0bba 0x23644428002816f 0x144402a805b016e 0x8d4293400383a2) (w 0x2de2e785b912fe 0x385c4e586d11209 0x15dc3228af7016e 0x17743b689150826)))) (q (q (q (w 0x8b60e8800308fa 0x245476f80ed1209 0x50c42f85dd0eda 0xcdc02d88f70bb6) (w 0x8b402a8dc103a2 0xc24042358006 0xa1c0a1885e84d7 0x370447b823504d6)) (q (w 0x15402d85db045a 0x15d2116c00303a2 0x67c0a1885f02e6 0x370447b826b04ae) (w 0x74402a805b0bb6 0x842001c22d0006 0x8b400185770c8a 0x28a2001c41303a2))) (q (q (w 0x19a417c83b50412 0x1563b7891f0ef2 0x22d40a1c05b1149 0x2ddc4e68da883a3) (w 0x8d617d8944845b 0x128a135c36d0a15 0x1754292817b0722 0xb1e6648cc309ea)) (q (w 0xd12166c0ff08ad 0x34dc6178df90842 0x1a043758e2b1256 0x16c06288a6866f) (w 0xd4423888e086a3 0x11a445b805b114e 0xe461f18c80871b 0x7ea02ac0550bb9))))) (q (q (q (q (w 0x108640689c91d2e 0x1082240c1111a5d 0x20ca210c2ad04e6 0x23da251c843018a) (w 0x146c0a844ab9286 0x1b6437581b2897b 0x1a0439d8ae68367 0x1cec7bb44fb8cf2)) (q (w 0x37f442e45178e46 0x23cc1908de715ba 0xc4c21e85dd0046 0x1e4c5fe86250b52) (w 0x1c3c3b68a631492 0x2b9c1f083e30802 0x19a420d889909d6 0x37f4421453b8a2e))) (q (q (w 0x23cc56e8d6d10ba 0x16a421e85dd170a 0x238c4b3861d0626 0x298c47d83e107ce) (w 0x25bc48a893f13b2 0x14ec39987310e6a 0x106c41285170cd2 0x11d400188f287cf)) (q (w 0x1fb229dc6830a2f 0x3cc5e045758d56 0x10f42648e2b17c6 0x1b94373896f0ee6) (w 0x394c4e546398836 0x3fc614466f8aee 0x2d34189866f10ea 0x209456387010aee)))) (q (q (q (w 0x210c29d8517119a 0x368c14f46738c36 0x21d40c780ff0d07 0x21d457a853b05ba) (w 0x3d82356c53b05ba 0x238c56386ad17de 0x210c29d861b0ce6 0x2f8c6fb8a628ce7)) (q (w 0x2f8a356c67b0e36 0xc84172899b09f6 0x26e44b78ecf1cc6 0x3f431c897d0d5a) (w 0x37b4496892f092a 0x21745f7841b14b2 0x145c466889911d6 0xb8c6d487ec8643))) (q (q (w 0x2e4772828f0dd2 0xadc1368afb125a 0x210c47585330642 0x145c466867311ee) (w 0x19c438b43218a76 0x2fbc496843d1192 0x106c44c85390e9e 0x236401a853b0bb6)) (q (w 0x6c683453991c6 0x3f429c835b1782 0x2964496892f092a 0x236427a803517de) (w 0xc8447188430836 0x14e628b88cd10ea 0x24bc27d83e7023d 0x233449680fd01da)))))) (q (q (q (q (q (w 0x19c439143e78a2e 0xf9c1d4804b1192 0x29646f6892d092a 0x233420d889911d6) (w 0x2ca465d404b8a2e 0x2e42188bee87cf 0x23dc42184530096 0xc8429d85cd0ce6)) (q (w 0x12e43a853909f2 0x12e02586730955 0x19a408d81b5155d 0x241453c87230d02) (w 0x98420d80ff019e 0xb26164845c836b 0x2d32190cf070f95 0x19ea218c6410aee))) (q (q (w 0x1a045da453997f2 0x19c60678f608c73 0x377415d85290955 0x12ae29d86710096) (w 0x10042f781e50685 0x28fc1928a150dd6 0x1fb4391848b092a 0x3b4171890512c6)) (q (w 0x106c44c8b5b010e 0x1e9c466852911ee 0x377415d85cd00f2 0x23ac25588750a2e) (w 0x1e6025853b0ce2 0x1e405c80db0641 0x377403b80730e72 0x233429d86710096)))) (q (q (q (w 0x3ca43e540798a2e 0xc4c0ce8ba30932 0x145c46688ff055e 0x12c15d852911ee) (w 0x19c46ee826d0b9a 0x4fa190c0b90a76 0x2b0416c8031029e 0x2c9419c839f1d62)) (q (w 0xffc279819d1e16 0x38427587391eba 0x126448a87cb0e62 0x2a44b189050912) (w 0x106c412832101da 0x173403c82bb0a52 0x145c4668ddd04da 0xc6025853b0ce2))) (q (q (w 0xc9c1a183e303c9 0x1e4c51f83250d56 0x1fb424584950dd6 0x24144b187231492) (w 0x2d6c04380ed05c6 0x23dc20d88990062 0x145c46682bb0a52 0x19c44758ddd0b9a)) (q (w 0x23dc7a4804b0a76 0x19c46ee82bb0a52 0x1e0a018c53b0096 0x1c9c47b4079807a) (w 0xe5c43a88bf1cd2 0x1d40c1803508ca 0x238c11784871a5a 0x387203ac8430a6a))))) (q (q (q (q (w 0x32f443a848914aa 0xda44128035121e 0x2bec485413f86ee 0x24f425a87cb018e) (w 0x4fc42e81830066 0xe0445f8e8f084e 0x20041cf846506ee 0x121c21f8e3700ea)) (q (w 0x8bc2198d2d06d2 0x210c20a853511c6 0x2fdc2ba88f680eb 0x24fc5fa856d09ea) (w 0x14ec45f85dd0eda 0x238c2ed8075115e 0x1d611788430a6a 0x1b473483770cc1))) (q (q (w 0x14d447180750f4e 0x19e209fc22f1086 0x33aa16ccb37058a 0x3a3c13985fb084e) (w 0x175c619823103f6 0x10fc24384f5104a 0x4fc16c88f68643 0xc8443a80750f4e)) (q (w 0x14d44718031115e 0x1fb209fc22f1086 0x17743b6893f1766 0x23dc5fa856d10ea) (w 0x4fc45f84f517ee 0x210c29a88e3045e 0x1a045f7868a85b3 0xb6401a85dd0ef2)))) (q (q (q (w 0x4fc45f8465115e 0x14d447180750f4e 0x24f203ac843045e 0x9b44f8413f896a) (w 0x125c39b8d38845f 0x220c23b803085b3 0x47a19cc84d109e 0x21321a1c119074a)) (q (w 0x2cfc3ea43a588ca 0x38a4108823688ef 0x1fdc2bb81b70c6a 0x10cc19c42378c8a) (w 0x12ae5da8c188673 0x214228bcbb51ce5 0x11b423a89530672 0x99c69a43398bb6))) (q (q (w 0x90c4e7453b85d2 0x17ee79b88468aeb 0x2eb2330cb6119a1 0x34dc357425984b2) (w 0x19ce1928a3c8ce3 0x1074215812714b1 0xbd44fb8b330d0e 0x28f46c6873305d2)) (q (w 0x179c2748a271b5a 0x10762f38672824f 0x25f471a8e2318a5 0x1bac48f8915127e) (w 0x179c39d87330e62 0x266c61d87948857 0xdfc275468798a6 0x9244ae8e3486ff))))))) (q (q (q (q (q (q (w 0x273478d46ad85ea 0x25d457346b392fa 0x14fa35ec6e30dd2 0x2cc2e2453f892e) (w 0x387c1da40b3816a 0x1afe49482b2816b 0xd0237bc3391945 0xce425c4735913e)) (q (w 0x1c7671a871c8973 0x270a25cc4b910bd 0x86c42e4749870a 0x216c192875199b2) (w 0x1d662b687d50672 0x217c25c884f0e92 0x2fd43ac885e8e93 0x14dc25c884f10a6))) (q (q (w 0xce442d87491056 0x52600181488973 0x1d260a08c15192d 0x84c3a4889f1961) (w 0x215c0ec8217042a 0x18c0fe81b11092 0x29fc3758c051c9a 0x21742ee87790d02)) (q (w 0xce442d884f0436 0x39cc0328a768eb3 0x90c12a83450f2e 0x1bac3408a7f0eb2) (w 0x1f5472685dd0ef2 0x3b408780a9015e 0x67c25c884910ae 0x2740fe833910b6)))) (q (q (q (w 0x23401d8de684ab 0x2e43a48121028a 0x46410b82150426 0x1a540ec873514fe) (w 0x18c12186eb0d02 0x17747268b790ef2 0x6c4424884f1ca2 0xce442d821b10ba)) (q (w 0xe142c641218626 0x95473587d50242 0x67c25c809d04ea 0x12e41c48d80813b) (w 0x1dc75d4121833e 0x274090876302ea 0x2760cf87f703da 0x11841bb845b109d))) (q (q (w 0x3b44aa8e091386 0x272c0cf808f1cd6 0x337c25c87f7013a 0x12e419c885b0aee) (w 0xce442d8fb7011f 0x7ec4bf8a40813b 0x161427a84870243 0x514531884c828b)) (q (w 0x17743b689150e12 0x12e43fb8e6906ee 0x214c19c885b109e 0x2f9c428409d813a) (w 0x20ac25c86dd09a6 0x86c42e884d011e 0x1bc2047c09d08ca 0x138c19c885b0a62))))) (q (q (q (q (w 0x3a5c4fe409d8c36 0x145c319882b0b72 0x7f442488570626 0x1de434087f70416) (w 0xce442d808f0bba 0x5d62ae8cd4828b 0x2de4121853110a6 0x216c0478855028a)) (q (w 0x1fdc322820b0672 0x154455341458bb2 0x15b42b78f6314b6 0x179c66c8c05179e) (w 0x36a4100821b10ba 0x1db4375891f127e 0x177412187790ede 0x51442f832516f6))) (q (q (w 0x23c42a884910ae 0x2cca0a2c33910b6 0xc9c31282010bda 0x1bac49f8da90c42) (w 0x2dec2ee87790eda 0xc9419c885b1092 0x134c266885f077a 0x5160478855028a)) (q (w 0x217410ac99918b1 0x95619c885b0436 0x21420a2c14510a2 0x34140018031152a) (w 0xce442d8145109e 0x343c42e41458faa 0x119419c885b1a0a 0x12243358eb688c3)))) (q (q (q (w 0x27f43d0884f06d2 0xce442d884d08ca 0x216c2ee87790d02 0x51404787d50672) (w 0x514426846f10a2 0x12e653f8df6811f 0xce442d84191b29 0x21340478425109e)) (q (w 0x1802047c7d5028a 0x51624d84e50786 0x252407c83f10971 0x109618d865a8787) (w 0x216a25cc48d12bd 0x211a266c3391a06 0x11de266808f08ee 0x213c42882550749))) (q (q (w 0x24fc230425588ee 0x213a1d2c6f70eda 0xe94426800308d2 0xe9619c885b04aa) (w 0x211c2698d91109d 0x1db411b8255011e 0xce442d82550bba 0x17ea11bc3a510be)) (q (w 0x8de11b8461811e 0x215419c853510b5 0x95211bc82b046e 0xe9a04ec5d1013a) (w 0xc4c1d3c8f901ee 0x215c3fb8b7d0faa 0x191404788471092 0x216c2e8825509a6)))))) (q (q (q (q (q (w 0x14c0d744778672 0x95c0bb81d703be 0xafc42d847713fa 0x15fc11b808f0672) (w 0x215404e87790dd6 0x524427409d8dee 0x95419c885b013a 0x11846b98b52813b)) (q (w 0x216c04e82550c8a 0x38fc7b1409d8672 0xcfc2b8856f14b6 0x16742f38cd90aa2) (w 0x22ac10d841310ba 0x1de43b786eb123e 0x215c232884d0bba 0xc7c42a82551092))) (q (q (w 0x27442f808f108e 0x39120a4c33910b6 0x33643bc8e270db2 0x341407f885d0bba) (w 0x211c19c885b109e 0x15b43a841af811e 0x217c18f81af0292 0x23c4238855013a)) (q (w 0x240a047c33910b6 0x35cc2d0409d927e 0x6dc2bb8e2908c2 0x23c1d2885f0c8a) (w 0x23e12a833910b6 0x374427582011691 0x1aac5e989e1064e 0x1bac49f89751b52)))) (q (q (q (w 0x2de43bc876d0eee 0x83c2cf4149864a 0x13542be84090c6a 0x2d1c25784bb1872) (w 0x17c44058f130ab2 0x86e37f88b6835f 0x8de25784bb1871 0x17743bc86eb074d)) (q (w 0xce606f8c0c84ab 0xa521d2c0f11925 0x22ba1d3cb4f089a 0x3140a1444d8932) (w 0x11864d489128287 0x34d216ac2d503f5 0x1b1223bccf9126a 0x6cc514409d813a))) (q (q (w 0x4ac44a41b38cd2 0x12ee413808e895f 0x133645f8031115d 0x250226ac4970875) (w 0x15dc1e544e58bce 0x265402d88b08797 0x28f228bcccd13aa 0x8ca2c6c9630b4e)) (q (w 0x8a42b881911772 0xf243aa42298652 0x8a442c899a8467 0x24fc3bc86d90eea) (w 0x1b645d342298eda 0x1ddc4ba8afc8b3f 0xbec24f8d9e8bf7 0xf0c6e54635846a))))) (q (q (q (q (w 0x13ac6e883e10082 0x1db448a8cd71292 0x29fc08e877712ea 0xea232dc7790d02) (w 0x269c31a466b9f92 0x134c10546358bba 0x1bde0678a8a8de3 0x1c2646080031161)) (q (w 0x1cd63de80030f75 0x1d2661c800319fd 0x1d4602980510551 0x1d5645b8003114d) (w 0xa0a3acc5731901 0xbe41da87638412 0x1e0e6f887ce8eeb 0x1e3624b849f0f75))) (q (q (w 0x12b23cbc4891279 0xd4445b44ad9ba2 0x1f5664c88b286a3 0x136a0a1c1431169) (w 0x11b460844db8936 0x32023fec4730fef 0x307c13e4801942e 0x1e543c886691426)) (q (w 0x363443b48039902 0x1ff443a886517a2 0x13d47b582d70ada 0xb94488482788e6) (w 0x25f4752872c9057 0x20c623684cc8e5b 0x16447b343218642 0x13d415c8cdb1073)))) (q (q (q (w 0x69c3e38cca908f 0x9d438c8c030626 0x58c01a808f04be 0x1c662e48b3084bf) (w 0x1f746d684490cc9 0x3462332c0a9015e 0x199415683130dbe 0x1d9c12f871906a6)) (q (w 0x256c01b80d30bce 0x17842838509047a 0x2f442b685c90b12 0x2adc27a82d7108e) (w 0xe6211ec035011e 0x13d416b8035108e 0xe66504801684bf 0x7ec1cc836d06a5))) (q (q (w 0x172412f855d0ab6 0x13d416b85791866 0x97e11e84f51b6a 0x29b43bf893f1901) (w 0x356c2a880d30bce 0x2f442b6825f1992 0x23c55b84f505ae 0x1d9c3ef425f806a)) (q (w 0x58c06982191006 0xddc28385091806 0xa840fd8b270aba 0x330412f827504e6) (w 0x30cc5e8856d047a 0x2adc27a82d705e2 0x201a10cc035011e 0x23c55b82190216))))))))) (q (q (q (q (q (q (q (q (w 0x358a10cc321006a 0x370c274423d948e 0x4862c2812084bf 0xd410c8dd51815) (w 0x33c3e74219904e 0xb5e2d48a6c8543 0x1e1c284827f0aa2 0x1c5c4e981630cd2)) (q (w 0x33c20d843d136e 0x11d4466432185e2 0x161623a88b28af3 0x302a332c05b1165) (w 0x8b43f046df806a 0x11c4467871985e2 0x13d45e88035011e 0xa0a3b3c6df0af2))) (q (q (w 0x29b43c486691d4e 0x233c45182f10bce 0x15440b18475011e 0x2f4401a8cc91ab6) (w 0x1d9c36f857909ea 0x120e24188148f8f 0x13d445183211165 0x1f1c1ad876708ea)) (q (w 0xd404786df0af2 0x86610c882708da 0x209c10c88471bc1 0xc8620d8b6c8433) (w 0x23c236fc46d10cd 0x9ec15e476787e2 0x205617b87b68f8f 0x25aa413c2f50d61)))) (q (q (q (w 0x211e17885ad0b4e 0x281216bc2d704fd 0x21262798b251656 0x21363dd805b0f79) (w 0xa3a427ccb51b59 0x11404748519582 0x2a0454a87d2808b 0x1b3433f8da490a7)) (q (w 0x12c17880cf0506 0x22cc0d888a300b6 0x864461816b08da 0x1c642bc404b88e6) (w 0xae438088cf1baa 0x12e434804b106e 0x20e60cf88390a4d 0x270c04380a91eb9))) (q (q (w 0xa1c1368591041e 0x284c22d40879dbe 0x54c5bb83770f22 0x2a408789791166) (w 0x21c0ee805106b2 0x3b7c07687e11072 0x203c0cf82871562 0x1724720877d04da)) (q (w 0xb7415b8701119e 0x163c04c879e850f 0x14402b84e11702 0x3d7419281a71092) (w 0x2e405487e10eba 0x9b440782191976 0x1c0446785c91c82 0xa1c41b82dd056e))))) (q (q (q (q (w 0x15e434804b011e 0x2c6407684c11841 0xb8c38088cf0f7e 0x117c08944c1856e) (w 0x292c2608ac1034a 0x203c02b8009000e 0x26434804b011e 0xb8c3df86a31145)) (q (w 0x15e52580e101ce 0x37c3df8d0d1145 0xc4c02b875d01b6 0x172447f82a316b2) (w 0x350202bc26d056e 0x32ec054875d1eba 0x1302089c26d101e 0x292c1078b3d1582))) (q (q (w 0x15c00485910226 0x1c043be88cf050e 0xadc13682dd1c82 0x203c434804b011e) (w 0x385a004c2190b92 0x12e5e885770b72 0xdfa004c4750011 0x249425c40578856)) (q (w 0x320478d8ae709d2 0x25d43bf893f0bce 0x103476b41138f0e 0x388c38e41a5880e) (w 0x274c48a893f0f0e 0x125c20d84370e1e 0x3f46de42878bce 0x258c1af8d8d01e6)))) (q (q (q (w 0x125c20d8a4f050e 0x21dc143c47310ca 0x8644358511100a 0xb221bfc6df0012) (w 0xa1c43b86410aee 0x21ac2718511034a 0x114c00485fd0432 0x1e620d2c37f0dbe)) (q (w 0xc4c416841505b2 0x10c404789d708ba 0x21dc55b86410aee 0x21ac2e48511050e) (w 0x1b7c00485fd0432 0x6941d7847310ca 0x6943fe8874834b 0x33fa143ccdb034b))) (q (q (w 0x2c3a16cc4b7098e 0x10ec4be8bfd0d62 0x24fc374873b1cc6 0x19fc34089b912de) (w 0x16b4131867b0cf2 0x33c4f6811f0b52 0x1cb426e8dfc86ff 0x1afa1d7c6e90d9a)) (q (w 0x28ec54b83730af6 0x122424c8615109a 0x25d426480ed09d2 0x2fac55983af0cfe) (w 0x19c036879d082a 0x31f4460837f00d6 0x22d443e88a1019e 0x1bc16d880b0a26)))))) (q (q (q (q (q (w 0x1724239846d099a 0xb7404780090432 0x29aa033c1a5050e 0x23c0338009156e) (w 0x1be23681a505ba 0xdce399878f151d 0x266c065837b0cb9 0x20fc14183ef0d5e)) (q (w 0x12341b989b9123e 0x289c35686b3124a 0x5ac2f382f11456 0x15a1a6c34d011e) (w 0x190c4e285ad0746 0x150c1b989b9107e 0xd3440186ad124a 0x289c24686b302d6))) (q (q (w 0x15e04785e705e2 0x144402b84731149 0x19c0378ab70432 0x240d282dd011e) (w 0x2adc1438a8080af 0x69416e808f00ce 0x2a1a02bc0570012 0xb74047806f956e)) (q (w 0x240d2805700ce 0x19c337843080cf 0x3304004805708fa 0x2adc0224057834a) (w 0x5741ac883880cf 0x15c2e4826d1562 0x69415c819f1466 0x179c6d6800882bb)))) (q (q (q (w 0x15c3238473099a 0x1eec0708b90850f 0xc4c05c8c5b069b 0x2447f82a316b2) (w 0x13342e4828704da 0x11cc02b864708da 0x1ef21bdc1a5056e 0x2a455e873f01c2)) (q (w 0x2a624b80ed0172 0xb8c5b78ec10f0d 0xdfe24b826d051e 0x2e40548f8906dd) (w 0x2a6136849706fe 0x13cc59e834d10a1 0x1eec403826d056e 0x10406c811686df))) (q (q (w 0x1b0437686750002 0x284c1f8845b07c2 0x192433687910cf2 0xdbc18982a71206) (w 0x21e4452892519ae 0x3b405488a11152 0x13342f3828706f6 0x9ec15b846d08e6)) (q (w 0x69400482190a22 0x240a000c0570c8e 0x32c2020cd19139a 0x32c05e865d1c56) (w 0x3d3c01e816e8153 0x1af427d80a9023e 0xc8c18c89f70d0e 0x12341b989b90082))))) (q (q (q (q (w 0x24940898a271c6a 0x22844548879114a 0x133455b82f10bce 0x2410c851108da) (w 0x404780570c8e 0x574422400188e6 0x86455b8067011e 0x19040008ac70012)) (q (w 0x223a054c45300ae 0x1e1c1a28be317c2 0x3cc07e86eb0d02 0x1f3c793871713a6) (w 0x23fc15183130172 0x2adc047841b092e 0x3c9c05c83e681b3 0x23c13680d901da))) (q (q (w 0x2adc03380a90836 0x23bc44e81a50b92 0x242f08219158e 0x15c32080010362) (w 0x15c3208001150e 0x19040008a8681b3 0x54c77f411380ae 0x77471c8c87072e)) (q (w 0x35b4558808713d6 0x2adc054808f1182 0x364422819f0226 0x423e8ac70bc2) (w 0x240d280570c82 0x2adc01840018b92 0x37245ca400980b6 0x230420d8475119e)))) (q (q (q (w 0x98453240578002 0x2a1c2368056810f 0x9c406f829280af 0x3662c485088153) (w 0x2f1c1a381ff1961 0x247c33f86e304fa 0x1b4c36b89171372 0x44e17880cb017a)) (q (w 0x1a8401f804d1219 0xc6c18a8113053a 0xa5c16582f103ea 0x32c05e826101fe) (w 0x45e23984cc8227 0x41c28881b10226 0x44e000845304f6 0x2cfc13d81070fd9))) (q (q (w 0x407f81190cf2 0x46433d89b9010e 0x44e00080ff0226 0x14ea0a9c2bb0e01) (w 0x54c047415d862a 0x1f7a0a9c0570226 0x1f7a0d2c5e70ce6 0x1994451421980b6)) (q (w 0x6cc3ca89fe850f 0xbe42a4436f85e2 0x9f41b9c2970596 0xdfe2778f9e86f7) (w 0x10721b7c31f06dd 0x18ec62843a3892e 0xf9e26287bc875f 0x16321f7c00d15bd))))))) (q (q (q (q (q (q (w 0xb14526442b863e 0x10ae07f842a886f 0x337222fc0f70239 0x1b64509829f1f2e) (w 0xc7c69e87950f22 0x1e5214fc00101fe 0xc7c69e829f0b3e 0xa7e2f3800101fe)) (q (w 0x149c1bb8189124d 0xc7c14f856d16ea 0xa1c0188bd100ae 0x172423a88a31166) (w 0xa7e23684f50002 0x2e645548be30261 0x1b643408bff12fa 0xc7c14b82cb0dd6))) (q (q (w 0x1e7c20a82c88263 0x16e4189862f14e2 0x19045e885770096 0x445980ff0b92) (w 0xb242e580568593 0x22cc0008031106e 0x12e62e580308593 0xaec25c870100ad)) (q (w 0x445982870592 0x11d4236829f011e 0xc7c0258056853f 0x2e6a025c0010626) (w 0x334a14fc473053e 0xa7c27a817b01b2 0x3662e4808f13ae 0x1ef2164c01307dd)))) (q (q (q (w 0x4621f7c8bf13ce 0x172c45044b99ae2 0x11cc457846d0983 0xaec3808ccd00ae) (w 0x137604780010b92 0x26c43cd82431955 0x10c43208313162e 0xa7c2e580570aee)) (q (w 0x13be23688a10002 0x15dc36382431361 0xb8c044453b8002 0x38b423b848906ee) (w 0x105429d8057086e 0x374c0258a710f36 0x228407f84ef115e 0x42e4883308da))) (q (q (w 0x12e23984dd053e 0xa7c047846d1949 0x29cc2bd8eea8113 0x13d466982cf1c4a) (w 0x390432382bb0112 0xa7c04785fd00b6 0x4c43ca40898096 0x179c564861f05ea)) (q (w 0x15b441a8057063e 0x13d466980d917a2 0x2244188001092e 0x22e414f804b0866) (w 0x268c791873e81b3 0x2b241f782e31202 0xaec4eb870100ae 0x23c2e480d9194a))))) (q (q (q (q (w 0x10cc0448831092e 0x11b414f80010096 0x424b8c5681b3 0x12c21980891062) (w 0x2f5a025c0d9053e 0x11b441a40898dd6 0x4c61c98b2681b3 0xa7e239846d1141)) (q (w 0x20c2167cba509d1 0xe543fc43ef88e6 0x17c46118d93152e 0x12245d487de886f) (w 0xaf4189846d086e 0xa5c2e48e410862 0x41c14f80cf0002 0x144467e804b04f6))) (q (q (w 0x161215ec0570c76 0x11b4025827b020e 0x72409842bd857a 0x302c2ac87f11992) (w 0x4c6025827b1c82 0x2e3c6f382471571 0xb9408f80f101f6 0x2edc1038119146a)) (q (w 0x1b8c4898ad51bfa 0x1b5c48b89b90cfe 0x98414b82cb0da6 0x41c45a80cf0002) (w 0x2d9a123c04b04f6 0x3ec350821f0456 0xc7c6a28a011732 0xb2c2888dfd176e)))) (q (q (q (w 0x40678261052e 0x12c13d8107116a 0x2ee40dc898e8457 0xb9451a811f05da) (w 0x98418f8a010682 0x4067851101f6 0x1b3433f86c5127e 0x91c11589b90dca)) (q (w 0xa7c15e846d0262 0x12c13d81070b6e 0x11b409882471a8a 0x42db829f057a) (w 0x4c6025827b020e 0x29a20dccfa71bf9 0x2f0c275422b85ca 0xe62123c0f70656))) (q (q (w 0x2adc450427784ee 0x12c2668113057b 0xfc4c741138262 0x24dc08d8dfd044e) (w 0x1c8c36c86810cd2 0x116458182f905d6 0x3fc067841b12b2 0x22cc46388c31146)) (q (w 0xaf4459411b84c2 0xcae2e58152857b 0xe664898b3b0d89 0x40da80671165) (w 0x4c41f7846d08ea 0xa72033c04b09f2 0x6e436289170376 0x181a0ddc2611bfa)))))) (q (q (q (q (q (w 0x155474444318936 0x1bbc21883610a02 0xa7432e8aed06e6 0x1d143c48e111312) (w 0x1b143658669122e 0x5ac13082970596 0x11cc45484751146 0x108c0dd80cb0b4e)) (q (w 0x19c14f80ff0b56 0x12c000813107de 0x4c41f782611aca 0x6ee000804b02d6) (w 0x3fc025826114f1 0x6ec0008067053e 0x290c66286c486c3 0x1ac0dc437386e6))) (q (q (w 0x28ac1b941b98196 0x3fc0dd83610372 0x984033829f1152 0x4c41f784730002) (w 0xb3400040678096 0x5b4175898e8373 0x1a7c32a828119da 0x19a4708896d044e)) (q (w 0x14440dc87230db2 0xfbc13082970596 0x3fc033804b0262 0xdfc382416d8002) (w 0x1e4c0a985e71902 0x2adc38d8a491066 0x984288811b19ba 0xfbc236847308ea)))) (q (q (q (w 0x19c27c804b0262 0x151438d411b8002 0x46c02681b902da 0x12c13d8001052e) (w 0x46e23a82bc809b 0x4c41f7846d08e6 0x13453c41538096 0x12c130815301fe)) (q (w 0xcac419404d8002 0x19c02681530836 0x4c41f784730002 0x228c0898832809b) (w 0x19e236847308ea 0x230c27a82f10731 0x42e48067156e 0x12c09883ef08ea))) (q (q (w 0x12a033c153009a 0x54c0338001036a 0x2c9c0c489f48227 0x3fc02582610726) (w 0x44c452800102a6 0x28320b6c04d08e6 0x9840b68d5b02c6 0x40a980ff0096)) (q (w 0x1342398113114a 0x19a41bd829c82db 0x31ca0dac2610db2 0x17240c1800714ae) (w 0x13d40d8827b052e 0x6d4391804d114a 0x5b405e80cb02c6 0x3fc23981131152))))) (q (q (q (q (w 0x4c41f7806702a6 0x5020dcc0010096 0x3c05982790906 0xe4c5b98c730bee) (w 0x15c664859b06ce 0x32040f682170426 0xbc0da87950372 0x9ec14b85c902c6)) (q (w 0x6c409883ef08da 0x40a980ff00ce 0x15b427a87bb1152 0x229423a88a319a6) (w 0x2e402684730226 0x12c0b680cb017a 0x32041e58056805f 0x62414e86d90f2a))) (q (q (w 0xbc6ad8393164e 0x228c4528cd30ada 0x9840a980ff0226 0x11cc23a80010096) (w 0xbe026813107de 0x8d4366867f0659 0x4c41f78261005e 0x60a980010096)) (q (w 0x375a017c31f0951 0x274489404b84c2 0x23a026c31f05e2 0xc5421240578576) (w 0x27636c8a3880cf 0x196a059cd9d011d 0xfc4089c5dd01f2 0x4c62ee876d122a)))) (q (q (q (w 0x19c20a0cb89011d 0x20ca0a9c1910326 0x2d44fb416d8006 0x11bc0b68840816b) (w 0xc7412a416d88ea 0x6e623a8840836b 0x18c2072c0e5011d 0x317a0ddc57f1ab2)) (q (w 0x88472a42138e66 0x34641a385ad04c6 0x1ba413f8b05091a 0x19fc4dc851f122a) (w 0x89e178867b0cf2 0x23a11ac2f10d91 0x126c28f425595ba 0x23a13cc67b044e))) (q (q (w 0x89c08f427184e2 0x2c147eb827e844f 0xaee1a083470442 0xb362f4848d144d) (w 0xcae2a984031241 0x210c23688531069 0xd86525808e865b 0xdce47580c51151)) (q (w 0x1c9c02d84bf114d 0xdfe0638b0486f7 0xd1c53681ff1d45 0x7721ccc2ed1c3e) (w 0x2a4a1e5c1d90512 0x4da1f7c7170f12 0xfbe25283ef0d1e 0x23a182c305011d)))))))) (q (q (q (q (q (q (w 0xa34047417382e6 0xa46148808e851b 0x23a201c8ff011d 0xadc047428f851e) (w 0xa4e149808e856f 0x23a14ac295011d 0x9ec07544259202 0x386070808e81d7)) (q (w 0x23a06dc0db011d 0x39c04740df81be 0xa26144808e81cf 0x23a0bcc179011d) (w 0x9b404742b5856a 0x9be137808e84db 0x23a17fc2ff011d 0x5ec04743018602))) (q (q (w 0x5fe0bf808e82f7 0xb0a0c0c181011d 0x9ec15f42c384f6 0x60e13d8182857f) (w 0x23a0c3c27b030d 0xa2c0474285850a 0xc26184808e8517 0x23a183c307011d)) (q (w 0x275c047443193a2 0x120e552808e886f 0x23a254cad7011d 0x2b0404744dd94a6) (w 0xb7616e808e89df 0x23a29dcad3011d 0x288c047454592f2 0x154e5ad808e8a93)))) (q (q (q (w 0x23a2c2cb65011d 0x1fd4047458996a2 0x1646644808e8b1f 0x23a2cdcc69011d) (w 0x2d7c04744f389e6 0x1726411808e8b3f 0x23a2f0c27b1a11 0x28bc04745e99afe)) (q (w 0x187e5a2808e8c0f 0x23a31dc27b1b05 0x2da4047465b9c1a 0x19b6445808e8ccb) (w 0x23a337cedf011d 0x264404746719c0a 0x1a7e4d1808e8ceb 0x23a351cf19011d))) (q (q (w 0x170c04746af9916 0x1afe779808e8b87 0x41a360cfb1011d 0x3b6c047410784f6) (w 0x40e081808e8d8f 0x23a365cdb1011d 0x9ec09e40198032 0x1b7e672808e827b)) (q (w 0x23a376c27b1f51 0x3684047460b8c16 0x1c064d2808e8ddf 0x23a13dc27b17dd) (w 0xd404742a38546 0xb1e163808e806b 0x23a117c22f011d 0x2a404743a7874e))))) (q (q (q (q (w 0xb46168808e8153 0x23a19cc339011d 0x3894047434d869a 0x23e1e5808e8e0b) (w 0xd7e1af89e9176d 0xf2e21e85ad15a9 0x229a38ec0230042 0x23d23a2c8ad0002)) (q (w 0x13d4135477d9e66 0x35c7a9828284d7 0x1e263bc86690ede 0x20e041836707b9) (w 0x2d1a1eec0c91b71 0x3146a647999dd2 0x86610c87dc8f9f 0x1fc63a2805b116d))) (q (q (w 0xa4a3fac2e30525 0x142a3fcc26f05fe 0xba441345898b12 0x2e0427d8fd48ffb) (w 0x123c17981330d16 0x1dcc3b34133893a 0x1d9e37186e7122a 0x1d9c1a08c6113ed)) (q (w 0x127424786c3157e 0x29dc59a892e891f 0xc644fb8ab91c56 0xd04630897d131a) (w 0x123e24786bd09f6 0x1cec5d88dd118a5 0x19e434084fb127e 0x24ba24ec97d18c2)))) (q (q (q (w 0x1bfc47048038176 0xb8c1a083130a66 0x12246b38c2311ae 0x23d462f88f309d2) (w 0x23c4340849d0e76 0x200c44a88e70ece 0x1abc3e08872893b 0x1d9c42788f28ecf)) (q (w 0x36b23b3c94701f2 0x1d9c3f548058b4e 0x245407681c28ecf 0x247c16b41c3927e) (w 0x135c317480f9372 0x1f72317c5d10bee 0x374455f4823836a 0x32c416ca77104f))) (q (q (w 0xc602d80309063 0x1d7a41cc7350f91 0xa723afc9b912de 0x34d2082c18d020a) (w 0x22fa424c26105de 0xf9e17882ef07ce 0x29b42abc3cd0aad 0x266a302c2f10c0a)) (q (w 0x5ec287484f97fa 0x214e29988b490a3 0x69645084970349 0x28a4033c0671d7d) (w 0x215606b8669189e 0x8d417884351589 0x5242ee4435892e 0x237c0b5855690af)))))) (q (q (q (q (w 0x1de433481e3107e 0x147a0f1c76f123e 0x132a17dc2fb093e 0x18d445f44cb945a) (w 0x101c3c5451f8f7a 0x10a416485e106ae 0x20d22abc3690216 0x1a2a2f0c8b70a6a)) (q (w 0x232c3d2884115b6 0x4fe072813e8f17 0x19646df80b90f2d 0x132a32cc36905e2) (w 0xb22259c4c50966 0x1efa265c429084e 0x2e4063893d096a 0x37cc1b4879782ca))) (q (q (w 0x22ec3ea88cd0bba 0x119420684070996 0x386c434485b88de 0x77c0ec82b50312) (w 0x216c0bd88510b2e 0xe741b485dd0eda 0x11bc45d84651166 0x1de4375830e90b7)) (q (w 0x4fc3df485d8bba 0x1e7c6f9885d027f 0x11943ea88cd082a 0x101c26588bb106e) (w 0x17743cb846f081a 0x1f544668df306d2 0x101c26588bb08ca 0x1e7e42d846f081a)))) (q (q (q (w 0x1f5446687970bb9 0x1e5e237836908ca 0x17c04782431421 0x37c3ae8073073e) (w 0x11bc1b4893d0cb6 0x112c3fa860880bf 0x1bac48f805f0912 0x1e7c2ee87790ede)) (q (w 0x11bc23287d5119a 0x17041b488510aa2 0x4fc3cb817b140e 0x1f8202fc46f0f2e) (w 0x13e40728ecb036a 0x1f5446688c71102 0xf12047c46f08ca 0x37c1d8813f80e6))) (q (q (w 0x23c1d9893d0cb6 0x42c0bd8f3f1be6 0x11943ea879f06d2 0x1efa047c05f08de) (w 0x119445984f90396 0xec21d9c1b108de 0x42c1d980e301ba 0x4fe1b4879f027e)) (q (w 0x24f42448d9b0bb9 0x143c6f98551027e 0x1f5446683691e7e 0x11bc047805f08ca) (w 0xbf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,123703179010133),(2,1805979735667294212),(4,53332153114677),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,4361203381411245748106015319760948),(23,572025875844210710),(24,8322211925),(26,127008962437172),(28,547233879010451197975512285317),(32,69827377479733),(33,572010483016966175),(34,1026874047126208553),(37,382840057213935669),(38,572025877857493045),(42,4686036011199792324653),(43,136901614182452),(45,16979255381),(47,69218862431761762008113248),(48,7932847631706153353351),(51,262473513798528459466831339524),(55,9372067455029289426997),(58,138549740404857),(60,1697904891965546503),(64,71333560125763489279221905),(65,71335072956955161271705745),(67,1387177408398270484),(68,29059702844),(71,69218862431761759122227252),(76,62870636581021727692275848),(77,235853633560605),(78,1950092727203307558),(81,114362497409033),(84,959370085729984564),(85,896314743211597958),(86,9335160511064878801074),(88,954848891298807869),(89,527425932572828993108897931316),(90,1000370404381486663093304418364),(91,77078282337941328869294242),(96,7896165820435117408342),(97,125352446074910),(98,139102516093015),(104,1040432681274695830),(105,139649050722388),(106,13023838211936069525533),(108,136900472651816),(109,86321663205428),(111,117107988783156),(112,86321663090740),(114,117108525670452),(115,117107988668468),(116,125355600846878),(117,954845044417790005),(129,9445872497402972487732),(130,11437229051169969790983),(131,139103723774005),(133,15369674915),(134,212945636025492529259076435972),(137,37783396452457892075003922),(138,188022595969046),(139,138555176960124),(141,9187442435584235847733),(144,631419243951253399769156255906),(146,85837127803408787481796628),(147,21104029996760417688589353667940335646),(149,991299),(150,66498963579883003948712076),(152,4612231012262926278687),(153,21103644608692004916113428888053587985),(156,69827108986911),(158,623988277066311086771828523061),(160,846777896961876020),(161,1139536064412590180),(162,14021110831815758454861),(164,113945944516667357480370207),(168,14094852773213029195798),(169,2150190459327278751542655389589525),(170,12987660880253854023777),(171,224307217989731),(172,140203236565207),(174,68723436609558),(176,1148522920622260345),(178,13909876463652198326292),(179,175925014814737),(182,123706333126696),(183,6247244631740855176926266120110086),(184,10773348923201055662084),(185,95119098552372),(186,1153047413789163693),(188,92919806599220),(189,125905424130100),(191,125905692565556),(192,125905155432500),(193,774711505958502453),(194,1026915284316102788),(195,1026915284114505781),(202,36573769570976976991485972),(210,7896161296496068403286),(212,819750800968704134),(213,32038674262801896899411984),(214,1035923583082487942),(215,77380661434350473959882838),(217,15975159623998408925225),(218,4612231012260845641759),(219,140203236532443),(220,123706333397032),(221,77380661420849021664755887),(222,14906410421715883859997),(225,15238127580613329223767),(229,4464562473632761446429),(232,1139536064413335652),(241,113954688291365544941494313),(242,262470492148165809932799000625),(243,311992928758686608703401328670),(247,28790497360),(249,56630687637511),(250,391847256468676661),(252,3689659573012676001796),(253,102266259734690),(261,9445881505702342918306),(263,105016045478050),(264,140753461969069),(265,228706807980061),(266,68727597703253),(268,139102583947294),(269,9408979005958091751510),(275,20771337624602265345176693796805705736),(276,4203863353638295425099728155474822014477680684),(277,279255616047169556),(278,69827377463327),(279,7932928714642998607924),(280,135255434215631),(281,490947339595644932),(282,563000536660877332),(283,9335065932723589333078),(286,563009333559525429),(291,572010484359159839),(293,14611532850166615474222),(298,1121500773102043188),(300,102266460979345),(303,4612122918172804685860),(309,127008962281605),(310,12282388532),(311,12550823988),(312,12013690932),(315,9076816011044274528403),(316,46691668915620048241965111133765804052),(317,1134975281522974741),(322,103916265316404),(323,1139533865390080096),(324,101715899752500),(325,103914923008052),(326,846777896962129972),(327,846777896961998900),(328,828760198978109492),(329,846774597487591476),(330,846777896022474804),(332,5838905363),(335,16710811732),(336,12544348973408069525557),(337,9076626847211917049908),(338,572025880273846364),(340,855785096552431766),(344,436896997979709460),(346,101717107875892),(347,136901614297140),(349,53175367076025051668119190957935992852),(350,8265105231898758266933),(351,136351858475061),(353,136351858360373),(354,1860113648220561463),(355,71939794170730649237241908),(356,981900731069595794),(357,1491011),(358,68725987041340),(359,572017632325894206),(360,990909030103818292),(361,1387137825576951828),(362,1130507421997170850),(363,114859316620748507757060116),(364,9335047913376740253780),(365,1139528367697362984),(366,140754199961652),(367,1134976933408219223),(371,175926021578769),(381,15385147560757058314260),(382,307041168527758110209454997532),(383,103916399468596),(384,139100906020916),(385,633901773380000877872617373853),(386,103915459944500),(387,139100905906228),(388,139100905775156),(389,1720444884026253343),(390,188023401275399),(391,1441220602986995729),(392,1135024216435089460),(395,1751958533391613983),(400,572025877991956511),(403,210015244214303),(405,37782658542159797596684305),(406,1135044006570106920),(407,15238051037014668599383),(410,633902378470275633975542595758),(411,8782592875430738974736639282569257),(412,9298118361792853803060),(413,1035950524204638342),(415,14020966716627682312237),(417,15090697708023262289940),(420,80273342496835),(421,32040223973969267557703684),(422,7822090597270244720668),(423,1387141674538803220),(424,1139537163924217958),(425,887298196832829572),(426,896305396087570564),(427,950348591616016516),(428,124804368744580),(430,1878069770868924493),(431,102770058316503180099354629),(432,1121499673590276148),(433,1459221259950268420),(434,990909030104408212),(439,572025875844210729),(440,1139547059529613432),(441,558512881428783188),(442,1026937276964839556),(445,9335007334245144911927),(447,1441321209106374685),(453,127008962699471),(454,139103657795686),(455,1035945575865442438),(456,1720444885033164879),(460,114859760166774358537576493),(464,1544782504635187231),(465,572025878663045151),(466,421967749342159459622661963987299036487684),(467,8449568155846046941236),(468,15053020595190753755202),(470,923326993851793540),(471,77078356174465468966076578),(472,932334193106534532),(474,1711437685778645052),(475,986377388634980484),(476,69826371051575),(477,119860593524899),(480,2515281262251981731508037960089628),(481,846835615589746795945136848927),(485,102770058244436240212721684),(488,140753461944496),(491,7564052382712339865754),(492,9445881522749269713084),(493,572025880273715260),(494,66526157971478),(499,8154424768003639320629),(500,8377581055865997461109547511439430),(501,1932078327082958862),(502,9445872513349582553256),(503,4612068857383009550348),(504,22951944211),(505,1153061158020030629),(506,77380661434355418943291554),(507,1144052852139696215),(513,9076653869361651695668),(514,8375677594009993519254),(517,8215222669483448878810431394062357),(519,1139536613564719249),(526,572025878663102495),(528,609135717342171543728343498902),(530,6936804526965497307188),(533,572010485164728375),(535,74962477469975819721162902),(536,69219120699700038520176692),(538,15385615950514420883509),(539,1153058410314670132),(540,1139540462795194525),(543,15504023757),(544,194069977014277),(547,6247608626919592062976466960687140),(550,9298113844446847803421),(551,125359158239381),(558,9445868003702574022860),(559,153935319130120),(560,544982288182992949),(561,1148538315932745878),(571,4685864841978694787094),(572,544983389372465207),(574,15503483006),(575,860288146155643045),(576,7932955736241568268423),(577,846777897297674292),(578,4686017983609291055124),(579,127008962683053),(583,2576128492271973256361502482702365),(590,119995037722297792964403229),(593,6198664521646495924264),(596,1121499673590530100),(597,6491064351630204812161234313224223),(598,58488547095799759426026121008758931484),(599,2031683),(600,9150598491985956544632),(601,76473007708338881136541900),(604,11807177266201228451862),(605,9408969982263881269300),(606,945889557857544494134734413846),(607,69825901289527),(608,7896161296496068296759),(612,153937332576278),(613,117112150016204),(614,138552828133500),(616,299613528476531288644071596054),(618,12544348973407935283220),(621,2576175538225075449395465035399212),(622,9334881264244320411700),(623,139653010940118),(624,130857387475110),(626,572025879401054268),(627,139654620708927),(631,851275997957562420),(633,1121500773101920308),(635,15436906723),(637,1265581320789745743),(638,1135033558257049641),(646,139103590449315),(649,7181353014),(651,1139547609150980222),(655,76170222544813254528122933),(656,1697925787183579189),(657,631423775873361286408464285858),(660,17114800312),(662,756690505009790997),(663,1022608294705032921026428330006),(668,1265619802891370516),(669,828760199582089268),(671,12544348973408069525572),(674,76169374120717993496444980),(676,1139514621251829812),(677,68727597301805),(678,69824827285535),(679,572025877991768119),(681,76775866172376164510892084),(683,69219046912736390414368821),(689,1441255795882713128),(692,27917795388),(693,1135037413527748780),(698,97315302907935),(700,138555176222816),(705,1148544913740849359),(706,9076626847213594787892),(707,1144045712428351662),(708,8449491592452016078900),(710,4685909894469454905366),(711,824251650474549300),(712,64382089098034530724585524),(717,959348643239198748),(719,8449437545957482864692),(722,1135032458745421865),(727,1927607717301207090),(731,16710983766),(737,1139527816062410804),(740,1148557008569606196),(741,69827377684535),(751,126459139391609),(752,1035945573314666582),(756,1031424931324395572),(765,207264452091933),(770,114861382656092462492590124),(771,828762947757178932),(773,9482766002593492795444),(783,1153060607123234868),(785,227057674412054),(787,136354073288824),(791,1153061708313092311),(794,563016480384786461),(795,69824827285552),(796,15976668343618211487775),(797,887303695867617333),(801,11363649245956354228265),(804,15238051037014467272791),(808,270245118055989268),(809,12545173132139743846429),(810,1769950940997263366),(811,436896997980028950),(812,8458705732248341134289310287568932),(814,1823994134176776196),(815,1842008532686258180),(816,609138741132487128346504085672),(817,175925887311881),(818,626473526762809309505466318900),(819,28790497372),(820,3547445),(821,1010265461440143033958463455249),(822,9445881522747390451764),(823,1040432130579152948),(824,1031427681043161140),(825,572024229395660831),(826,1112492474402766900),(827,66526963794000),(830,9224480046622218576019),(831,3514649),(832,3547417),(833,3210116308882340233238),(835,2576175536713438473953523349700652),(836,3350811),(837,153934379515921),(838,3514653),(839,3547421),(840,571991241563480084),(841,391843406231445511),(842,3547423),(844,3219749),(845,3252517),(847,846777895552704564),(848,252559716987521837668862312452),(849,1148557009911881780),(850,3547433),(851,1769972931565568044),(852,262462330902642123870004674578),(853,210015244632095),(854,563017030408970281),(855,9408979024649319809076),(856,1842030525603495980),(857,69827377356841),(860,1176501089039917271056484411686916),(861,11252991316006586122306),(862,1445725305884565583),(863,1139511871331786804),(864,125909249073204),(865,14942340130748496445506),(867,9408979014205905846324),(868,4612100396326377136148),(869,1148557009911996468),(871,752135226322501640),(872,12214525975),(874,69824827285557),(876,3547447),(877,207993875794555023565875363844),(878,1148544913472413864),(879,9408965501757622247476),(880,421967749342159459622661977500297076244501),(885,3547457),(886,851272699623800885),(887,55314850262481736611979316),(888,77380661308241984993198242),(889,3318085),(890,10330555025432120459270),(891,1697907642758242340),(892,391846156621488159),(893,1108012517295775942),(895,140204712976574),(896,959370087072161844),(897,1396146124611698710),(898,127008962355252),(899,3318109),(900,9371959417022582866041),(901,80273342496875),(902,124826276807620178953437188),(904,1396146124611698719),(905,36573769570983024439762984),(906,9076816018191838306482),(908,1008876143908749365),(910,102770058244427991660699653),(912,1878069772278399068),(914,8412471982622296277095),(915,1040401341031833655),(916,11437936136655317950514),(917,1026900988382969956),(918,14906410433264178602025),(919,954843394345042004),(922,8301998720048258031644),(923,21542740060),(924,1134987379439861884),(926,1143994578694602878),(927,963850593599782998),(928,819735405523927094),(929,3416421),(930,116556286443604),(931,3481959),(932,68010121097625910757654649),(933,1035908187637710950),(936,855785096552194183),(938,8486515701484524347494),(940,1720444885033148463),(941,1842008535035191302),(942,1008886589873487968),(943,15384998935372755279892),(944,32038969473756370651242500),(945,11363685274753373151252),(946,1860053722890649650),(947,77078171125978457598255133),(948,51177427936563469212387987540404125700),(949,51177427936563469212387987541813526534),(952,3121529),(953,3449113),(954,114859316629765052390809620),(957,1117012568181407864),(958,9372062982215652008021),(960,436899747228860438),(961,1062268018666987468950791184469),(962,68725651447861),(964,1697903792789823493),(965,614085965530201628673372192788),(966,954848891298914397),(972,1153060608197296316),(975,125908377280633),(976,8120967260),(980,1144040757645844521),(982,3394592769464886288404),(983,77380661434337277001351325),(985,140204712845519),(987,1878069771338743868),(988,176477455237175),(992,436899747228737567),(995,101717040758837),(999,139096341798942),(1002,1139533865389334624),(1005,80273342496798),(1012,262463237744594295481530769412),(1016,9335088446873300566118),(1019,1139547609150963766),(1020,842263300809064500),(1022,1842040974185308206),(1023,153935319040019),(1024,4686036005154626093126),(1025,5838708755),(1026,68725986975773),(1028,8458012418422712550114701357514758),(1030,1022421581367271574),(1031,15385147566804842225684),(1032,136351858475049),(1033,1787965338030366724),(1034,1878069771338743837),(1036,1153060607593250989),(1037,74356280566225577106915463),(1038,1153052361860325581),(1039,7932928714643804070023),(1041,64077680670587608313118775),(1043,119696643127111072675905602),(1045,169330495414325),(1046,7139670653093488380752792299552772),(1048,58488181990141856815126893760396541958),(1052,9150598488138068492316),(1055,1387177408666705956),(1059,563009332619681812),(1060,279253417023741974),(1061,8486159873128128094249),(1062,1139528367697264668),(1063,4259921471595942850919671708045275787168170028),(1064,1062975419295539252),(1065,1026938369697562665),(1066,71946615454890258442583377360760143893),(1067,4686017988557764313119),(1068,1720444884832018511),(1073,126459139006505),(1080,32947139744644019507281964),(1085,77075810226508334890238102),(1087,69827109027871),(1091,1144040764491153529),(1094,139102583545977),(1096,1396163716932083743),(1097,1148556458747240655),(1099,1116972980930379896),(1101,126459139350649),(1124,1842020080779714564),(1135,1711436585125765173),(1144,119996218165282677155143698),(1149,1540287703248683087),(1150,626473226892776360600414953525),(1153,210015244755006),(1154,188022327517206),(1155,114860497212369227316109380),(1156,210015244410942),(1157,47833453608980),(1158,47833453608968),(1161,1387155418501275701),(1162,3383639),(1164,30239120154632),(1165,279253417023684628),(1166,46732935602207),(1167,3416445),(1169,572025879401341020),(1170,563017030409396301),(1171,3210116313280856645670),(1176,14094708658021731852310),(1177,1544804495337644054),(1178,188022327238678),(1179,1396149973036736534),(1180,11437373172956055117855),(1182,1031445275242807444),(1183,3383679),(1187,47832312832029),(1188,188022327394335),(1189,1148557009912430812),(1191,1035925232349929606),(1192,1540347084392816662),(1195,11437553349376742924335),(1199,274854729019115366590001463342),(1200,11437553313092724973609),(1201,436899747228958742),(1202,1035951067718484009),(1203,572017632325795902),(1204,1031448573777354885),(1207,3416405),(1208,7748727293939270622022412823879742),(1209,139103590695108),(1210,3514721),(1211,53332488470588),(1213,4612068857384486019092),(1214,175930383654953),(1215,1148555905367113890),(1216,1153061709319864508),(1218,12987976057451650277382),(1219,176477455425558),(1221,1035953273654157408),(1222,153934379589637),(1223,262474118076930293647676858374),(1225,9335034403677772824780),(1226,136905774579798),(1227,153935184994309),(1229,262470492037476332793191841836),(1230,1148557008570138820),(1231,77078245372370848803291298),(1232,12818784304),(1236,2531449),(1237,544965795038658580),(1239,1842030525804879918),(1240,47832917008432),(1241,21476401329),(1243,25692699239116721896062996),(1244,3416373),(1245,1153060606586618013),(1246,6490680590218210865775342847918111),(1248,25692699239112873404039188),(1251,572025878663102526),(1253,1148522920622260386),(1257,3514709),(1260,3449209),(1261,8120664112),(1264,210015244476478),(1265,569516195697485668369336287366),(1266,1148519070989205558),(1270,3726481021160122384392),(1271,66526963736605),(1273,6715317457704702353462),(1275,1819524075560099884),(1276,34088887156744),(1281,571990141716283430),(1283,125909249728676),(1285,860284847150874779),(1287,9445872514449094074537),(1288,175930249445405),(1289,3449175),(1290,572024228724490271),(1291,210562315862086),(1292,175930383663135),(1293,9445881522749001547998),(1295,1139540463332327612),(1296,1711498158918287452),(1298,1441275034584481852),(1299,563017030140919868),(1300,1387141674270367780),(1304,30238650310675),(1305,968375087236694163),(1306,175930383720496),(1307,9335160511064274591891),(1308,1396149973036736550),(1309,1139514621251829917),(1310,572024229395660862),(1311,4685909891720205819926),(1314,27918082140),(1315,25569271900),(1316,3514711),(1319,563003285574426694),(1320,140204712624301),(1326,1396185707164639270),(1327,9445872502352989462685),(1331,130855843790957),(1333,136903559659604),(1334,1711436586065690677),(1335,391851654179627039),(1338,4612172441276031361046),(1339,1787965337157812228),(1342,136901412159542),(1343,18790662149),(1345,4464566959640202780692),(1346,270246217768943636),(1347,139654687866964),(1348,33551602663466231138934790),(1350,136354542321748),(1352,567044848352607465658708041748),(1354,563003285574426655),(1355,1153035866635477154),(1356,9445868003702573760684),(1357,18858385500),(1358,153934379532305),(1359,563016477566214180),(1361,1531305793096949828),(1364,153935319212039),(1365,309514329482501460123195793436),(1367,1387155418165714980),(1369,9335183031809378451618),(1370,170427993604127),(1371,68725986992181),(1372,1783483730447679532),(1373,4686035991410394767380),(1375,14610298737421724516418),(1377,1711436584052219964),(1378,15385147560759206117436),(1379,141303955308668),(1381,1121476580557750356),(1382,92367500075048),(1383,3210003715043231039496),(1384,1396163716931960863),(1386,1387155418031472676),(1392,139103590686896),(1393,30240126771222),(1394,210015244238899),(1395,15238595941778422685775),(1396,6715317451105015078933),(1397,414377899525832712),(1398,1751936540138848260),(1401,3394583760612337287176),(1402,138546787115063),(1403,1148544913673683120),(1404,47832447107092),(1405,138546787311639),(1406,193520556744733),(1407,1265559329550417942),(1408,391859901523484692),(1410,1441321209106374676),(1411,76473265944715673285705885),(1412,53332488454192),(1413,4612068869477637472276),(1414,414377900465373204),(1415,123314344747336099095494722),(1416,1261074419808641029),(1417,391846156487073814),(1418,15369781453),(1421,123151745278007),(1423,1531292598621872157),(1424,12544348966810663755796),(1425,136905708282040),(1428,14362534021),(1430,9150553435095270719608),(1431,1031444175261311141),(1433,314470321470415540720478142508),(1434,1823994134915096582),(1436,9076626847213795401751),(1439,227054990057503),(1443,1153060609606852796),(1445,1035945576267300947),(1450,945824578020894679779133374525),(1451,127008962699430),(1454,1711436586065502237),(1456,9076874545743393079471),(1459,69826370846768),(1461,1135033565236396153),(1462,572025877991931935),(1463,1711437685778513980),(1464,1035951070872805472),(1465,981897982156251301),(1467,210015244754975),(1468,8120680496),(1469,69827108929567),(1472,34087612088337),(1473,23624130657),(1475,210015244214327),(1477,841883855432596268745663037460),(1478,15384967400829514850324),(1479,1787965339640979460),(1481,140203236565127),(1483,572010485097603134),(1484,170428463505427),(1485,136903425523796),(1486,193520556793941),(1487,1148557008100319422),(1488,153937332396051),(1489,4685909894469320687636),(1492,3394583749619435692052),(1493,136347495424055),(1495,136347965653055),(1496,193520556793885),(1498,14647975849154721423391),(1500,14094708658021262041135),(1501,1148553159608279203),(1503,572025878663102524),(1505,1589840491611349014),(1506,1585335794821406800),(1510,1711436584052031547),(1511,1720444884831576111),(1513,210015244132399),(1514,140203236532400),(1516,32039854998555396720312336),(1517,140204712829133),(1518,66524144853014),(1519,1711543788650594349),(1520,208915598639163),(1522,8120336392),(1524,26125523829298031266073451462563738204488008253444),(1526,14832050273),(1528,25636626539),(1529,25636626491),(1531,140203236540631),(1533,21476384830),(1534,14094897809210108289103),(1535,175930384293947),(1536,572010484694761501),(1537,108312969494662),(1538,175930249535519),(1539,572013781216280623),(1544,1139528367697477686),(1545,819740898182479925),(1547,14094352912690812280894),(1549,1148557009711014095),(1551,188022327394355),(1553,140204712886460),(1554,269902968788186869195566759980),(1555,270245117116448776),(1557,140203236565158),(1558,69827176153148),(1559,1819512527466668073),(1560,175930383663151),(1564,981902380337037398),(1566,572010482547023901),(1567,572024227046580253),(1568,9150157084790876725330),(1569,68725651234847),(1571,1711471770773463132),(1572,136353871233108),(1573,9150553403207352852573),(1574,9408947493957323702462),(1575,29058646076),(1576,77380661434359819607441570),(1577,7748194937404771573581172024131628),(1580,193522435891285),(1582,1585335794821341201),(1583,193522435891229),(1584,175924880678941),(1585,53331682820104),(1586,1121512867796861012),(1587,9297978721614351212598),(1589,9150125545847710736466),(1590,558512880086581315),(1592,1711505855499567196),(1594,9408978992213727133853),(1595,572010484694507549),(1596,1878051627853299741),(1597,9224480048822248685746),(1598,1148557008704037026),(1599,157233854013454),(1600,210015244755054),(1601,12618969110134265266198),(1602,1026937271394033748),(1603,117657878831238),(1606,4612077878326159654932),(1607,69826370732063),(1608,1396172513025081391),(1609,421967749342159459622661963987299036446724),(1613,563016477431971876),(1614,3407993),(1615,2793593),(1616,1531279404817883141),(1619,93701159999149065516802101),(1620,175930383761463),(1622,1153060609606852828),(1623,1153047412648550576),(1624,435607954788804544792073746029211063304196),(1627,4612122918174616682518),(1628,1860034478551121942),(1630,990912328840544404),(1635,188022327394323),(1636,129757876101316),(1638,139104933036216),(1639,1153052362329686097),(1640,609136019573626447386241253544),(1643,563003285842878486),(1644,572025880273862718),(1646,1540278906820018231),(1648,66526292500535),(1651,472950223541155074972583215240),(1652,15503482966),(1654,1387141674270367764),(1655,544986138151632964),(1656,436899747228958751),(1657,1139548160719028412),(1658,175925551824927),(1659,1531277205324726301),(1669,15100198979),(1673,136904633532512),(1674,140203236540623),(1675,1153061709118496990),(1676,175930249560117),(1678,3539065),(1679,188022327369750),(1680,1153061707440578750),(1681,1387155418165714973),(1682,1139536614907412668),(1683,8412372896833289904169),(1684,9335178530960543547549),(1685,436899747228794935),(1686,127008962683044),(1688,572010485164466207),(1689,1445708812404686877),(1691,1824004582758588422),(1692,175926021529617),(1693,140204712960188),(1694,1720444884832075831),(1695,170978085101599),(1697,139103590695076),(1698,1396185707164639254),(1699,186922681524277),(1700,47832447049748),(1704,2150158271677774314969486728437766),(1705,136353737015392),(1706,69827377963063),(1707,2302073),(1710,1441221703773904944),(1711,130857387614374),(1712,74357461319993473558184070),(1713,1711436585126035509),(1715,140204712960220),(1716,22951944259),(1717,175925887459383),(1719,1139548160517439581),(1720,1441203012210237461),(1722,1261055727171174407),(1723,1153061709118496958),(1724,14094852773213029195807),(1725,8523251547150365376678),(1726,1148548762367180998),(1728,140203236311206),(1730,1531274456545263635),(1731,1008876143640313943),(1734,572025879535558741),(1735,117108928094311),(1736,227054990114871),(1746,1261131047409213460),(1747,69827109249055),(1748,175930383761439),(1749,105181121517887267174752284),(1750,68727664812061),(1751,139104932528311),(1753,122113314174698170788184105),(1755,9194905620),(1756,8120352788),(1757,10134429716),(1759,15385147558008749203492),(1762,1396163716931960851),(1763,188022327492639),(1766,1022438075987951764),(1767,153937466613768),(1768,23623114829),(1769,1157562007659970644),(1770,139104932520105),(1772,123323420585954960200024130),(1773,1035953270835585078),(1777,8412679160296561352741),(1778,130855843766437),(1779,19948751844240868136501252),(1781,140751381332143),(1784,129671388038151777913839637),(1785,1008926177124515936),(1786,140754468847821),(1787,262474421489161483201370275844),(1789,1153060608197394608),(1790,11363649242107862130708),(1791,9335169515514951745656),(1792,139652406165588),(1793,76776087821565667518972112),(1797,270246217567690774),(1799,1022421581635739802),(1801,68727597342768),(1802,1720444885033148487),(1804,995412629462950021),(1805,227054990057510),(1806,188022327394359),(1808,1040457421293019302),(1813,153937466695687),(1815,12684566576),(1817,92364815532055),(1820,563003285574426644),(1821,123159597482080),(1822,140752857964720),(1823,208915598770235),(1827,93091900287288364071419924),(1828,208915598762037),(1829,1387137824704405524),(1830,8120352776),(1835,1387164214124453908),(1840,227056332455986),(1841,1387137825308483604),(1843,210015244230715),(1844,140203236565190),(1848,139103590449316),(1849,1783483730783207455),(1850,6896266878942124191754822730432516),(1854,9408974493560760926310),(1855,2662693),(1856,1319609671501783044),(1858,89618654216292),(1860,1819512527802261548),(1861,140203236540614),(1865,1153061707440324783),(1869,125907236135081),(1870,981897982156013608),(1883,153937466613780),(1884,102266461036706),(1894,113812608196743),(1896,1387164214124494893),(1899,981897982156128310),(1904,14094753694022032130095),(1906,15827783850135449673749),(1907,207263780757524),(1915,1026920778719215657),(1916,6247705145132758223095811149037572),(1917,762659319474213650280250245124),(1918,1116978477548609557),(1920,1008892084881104917),(1922,9372062950879570616402),(1924,1108012517094187174),(1928,1116992771199787031),(1930,77380587539285585618550941),(1933,210015244754991),(1935,1026890542149828695),(1939,4612122914325990129684),(1946,102769025226775806978719749),(1948,136347495620631),(1951,15369609380),(1952,9408956494009484279928),(1959,391846156487016468),(1960,96723142196017547772608572),(1962,6715186868708268720182),(1963,135805055565988),(1965,8264713370900475076690),(1966,609126650177158998776142250116),(1969,2535563671855448907461402672087084),(1972,136904499298400),(1973,136901412257846),(1978,572017629976715281),(1984,136900472733736),(1985,47834460512309),(2000,1950091627557322772),(2001,15503843494),(2002,12544240880419606929428),(2007,1117019159478968361),(2014,66526292647991),(2023,262463237855265752722788368388),(2031,188022595969055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fe334891f0cb1 0xece2ee87790ede 0x23c23287d5119a 0x17e02f816308de) (w 0x5ea047c1630765 0x281c58a89690aae 0x17e02f85bf084e 0x25921e2c2c313c5)) (q (w 0x109c58a82c90462 0x20dc2da85bf0852 0x2332225c46f00be 0x11bc23287d5011e) (w 0x34b45b8408f8896 0x23e237805f011e 0xe7c02980510565 0x17dc58a8df28897))) (q (q (w 0x17440d46598b72 0x17c01a8b7080bb 0x259232dc08f08de 0x18c72647978702) (w 0x1e7c1b48797073e 0x21a407f805f106e 0x11bc23288b30cb6 0xd5413885c48cb7)) (q (w 0x2e4c73486c10996 0x19645b884f5087e 0x17c237810b0cb6 0x5fc287408f811e) (w 0x173c5b845c58aba 0x17e237805f011e 0x233c2328d871165 0x257a02fc46f00be)))) (q (q (q (w 0x2fc40a88e150a36 0x245449f8e1b1c3a 0x1db4194849b091a 0xb2c2ee854f054a) (w 0x154403a80ff052e 0x39203ac05f0ab2 0x132c49e80b91356 0x3044af816307be)) (q (w 0x22e414b82cb09f2 0xca429a808f88ca 0x1db449f8c811206 0x126c24687bd0bba) (w 0x20d41528489093e 0x17c2328075117e 0x1d62ac855b0aa2 0x98402a88df0451))) (q (q (w 0x126c2f382970596 0x1dbc48f82a5091a 0x39421840558bba 0x32043ac808e8453) (w 0xb8c114805516aa 0x247c49f87bd076a 0x122424f849b091a 0x1774152876f0eda)) (q (w 0xb2c23288b9117e 0x156c2a8805f052e 0x238a02ac0750ab2 0x386c70e81510a36) (w 0x1db448a893f058a 0x1546aa80ff0bba 0x12f438640558ab2 0x245407f8e1b1c3a))))) (q (q (q (q (w 0x6c41f380cb127e 0x24f413e85dd0eda 0x26ac3bc80b90cd2 0x119442882610bba) (w 0x143c0b185070b7e 0x2a2203ac36900aa 0x387408a8151031a 0x24fc65c8975028a)) (q (w 0x1db43bb891f122a 0x238c2f385dd0ede 0x23e07f853511ba 0x31404784bf1075) (w 0x5460728dcc811f 0x332403a808f0bc1 0x17c232836900aa 0xe7c1bb845a80ab))) (q (q (w 0x1db448a80ff00c6 0xda42ee80ff1c9a 0xfe425940758f3e 0x267431e8d670b32) (w 0x11bc1b4855917b6 0x6362d98c4c811f 0x22fc114c1b50fbd 0x1d445c88c1011e)) (q (w 0xa5c165879f08ca 0x12246e6405580aa 0x1d608c8d2b0172 0x17a194c4270aad) (w 0x4c43eb43e797da 0x3342213c86f07f3 0x21d2218c62b0586 0x119443380c5084e)))) (q (q (q (w 0x63202ac05f00aa 0x168a0c6c33b0afa 0x17041068de50862 0x121c2ae85070a1e) (w 0x11cc1b481e91d36 0x7a602a85d30f3e 0xe7a02ec05d0895 0x65c039824100b2)) (q (w 0x7ec0c1857f04a2 0x1742e08273140e 0x272c2e9879f06d2 0x16602a810b03d2) (w 0x7241cf80ab0565 0xda40c1842103a6 0x7a44e585d30f3e 0x16464380550216))) (q (q (w 0x6341c740ab88ca 0xe7c0e682c2831b 0x170440682b3031a 0x16464380ab140e) (w 0x1e7c239846506d2 0x42c0f489cb0ba6 0x6341cf405980aa 0x1c019802b140e)) (q (w 0x1e7c232836900b2 0x15408581e91396 0x16427a812080b3 0x111402a810b03d2) (w 0x245460f828080b3 0x17743bc876d0cd2 0x48628f83770157 0x4840e6cdb7073d)))))) (q (q (q (q (q (w 0x119405c879f01ba 0x141c02f855902c6 0x732090ca0706d2 0x1e7c085812106aa) (w 0x281c01983690172 0x1dbc09f88be8243 0xddc2ee80ab0ef2 0x60c0908073073e)) (q (w 0x58c01985590aba 0x1e7c1b48a070a0e 0x2ae23284450172 0x111c22283b3117d) (w 0x11942ee87790cd2 0x140c1f3836902c6 0x10140c141218156 0x15b418980ed1bca))) (q (q (w 0x48430e8621126a 0x245449f82810b52 0x17743bc876d0cd2 0x2ac05c80550f3e) (w 0x164069803302c6 0x136c64041218866 0x1f343e182a50eea 0x1de4334863511be)) (q (w 0x1db449f876f123e 0xc34416413f8bba 0x23ac47187cb1762 0xe3c66383df027e) (w 0x38c1cf851f06ee 0x2e4003801b0056 0x1ddc4ba876d122a 0x3544275413f8bba)))) (q (q (q (w 0x2ec45f28ae71ba2 0x24541f8877712ea 0x1fb20e6c5dd0eda 0x17418989091b8e) (w 0x7343e580dd06b2 0x23ac47b88e3061a 0x17042d980b9117e 0x17743b6893f122a)) (q (w 0x12bc2ee813f02ca 0x484738850f0aa2 0x2e402c80ab09ea 0x1e7c239846506d2) (w 0x178202cc05500be 0x17743b6891508aa 0x8c4016839f06ee 0x1064265832902fa))) (q (q (w 0x24f45038b150b6a 0x11941b480591b9a 0x123a016c3e70f3e 0x210c3d387cb0266) (w 0x336416788bf11d6 0x53c1fe812d0ada 0x137c038804f010a 0xc4c4e5839f01a6)) (q (w 0xd5c02e8383095e 0x16d421484cb0ab2 0x281c2838b150d82 0x373449e8cbd0bd2) (w 0x11bc239810b0866 0x17141f3805f0f3e 0x154016826d06d2 0x272c02e404f88ca))))) (q (q (q (q (w 0x1fb46d388f70ba6 0x119408588bf0672 0x9b41b485c50f3e 0x1660278055005a) (w 0x39c4283828b143d 0xb41f383690ab2 0x240c06940ab809e 0x1a1a090c3131396)) (q (w 0x1f0c78d885905ea 0x123424f849b0f8a 0x15442f382a5076a 0x16cc2e9850701a6) (w 0x1db449f876f123e 0x36ec20140d38bba 0x1db449f812101a6 0x42c21982890bba))) (q (q (w 0x2e401a83690b8a 0x17c257804f01ca 0x1642398055005a 0x317c3e640d38156) (w 0x1ddc49f89751206 0xc4c4e585dd0eda 0x3d5c503835900ba 0x39c055805901a6)) (q (w 0x9b402780e501be 0x17c02a802d0b8a 0xb61b4810b0f3e 0x126c3408a130785) (w 0x10743ca879108f6 0x23d43f5890316da 0x42c02e83131396 0x171423788cb11ce)))) (q (q (q (w 0x34b447083691eae 0x11cc232802d117a 0x1d2027ca070b82 0x3fc3f58b3f0cf2) (w 0xda423788cb0626 0x119423988bd10e6 0x127c3db4055805a 0xb8c08c87c90cf6)) (q (w 0x16241d380b901ca 0x2aaa02cc50f0aa2 0x1fac3c0805f893e 0xb04039839f06ee) (w 0x13c43980ff00b2 0x22f423788cb112a 0xda42328473005a 0xb8c5238608809f))) (q (q (w 0x2cc44b80a900b3 0x16414940758b7e 0x15442e0807501ce 0x232c02780b30a1e) (w 0xda42378473005a 0xe2027ca070b7e 0x23d201cc2d11c32 0x21cc02a86310b96)) (q (w 0x16e423288bd1eae 0xb428785930b16 0xda4503804f08e6 0x2e43fc87c880ab) (w 0x68c34581fb061e 0xc4c08e80ed0566 0x1bac340893f1206 0x1b4275873b0e62))))))) (q (q (q (q (q (q (w 0x2a64e5863080b3 0x1d437780591081 0xe402a80a911ea 0x165c2c585930f4a) (w 0xffc20a8407073a 0x17042df8551009e 0x3d5c503850f0b72 0xb423788cb0216)) (q (w 0xe61b485c508e6 0x320412685150389 0x1cec39886a5127e 0xd4470816309d6) (w 0x1b423788cb07fe 0x5ec42084150f4a 0x13e01684730072 0x1d9a02ac4b502a1))) (q (q (w 0x23d402a87c9093e 0xda423788cb009e 0xb43138465117a 0x127c3c5404f88e6) (w 0x232c05c80e50f92 0x13b440a873280ab 0x24f424484b50f92 0x13c283855100aa)) (q (w 0x103420386270996 0x11bc46583ff082a 0x5ec1b48473005a 0x31c436f404f8072) (w 0x1ccc48f892311ea 0x122422184e900ab 0x166239846f1196 0x11cc01684e91195)))) (q (q (q (w 0x10a402a406d88de 0x4842e9805d112e 0x1cc4491893f11ea 0x1544136843300da) (w 0xe40c0804f0a0e 0x232c08583690b8a 0x1562378473005a 0x225c02e89cb1e09)) (q (w 0x24f42da84190852 0x15424f87c901ca 0x164136846f1196 0x22f402785070aa2) (w 0xe40c0847308ca 0x42c1b4802d0b8a 0xaac4a7859c80ab 0x25409d40598cc2))) (q (q (w 0x1ec04b80af0f92 0x253c1cf842f0ece 0xda4701859d031a 0x119445e846f1196) (w 0xb423988970b66 0x10bc0578e0e80db 0x8e44a781fb00eb 0x6b403a407b8b66)) (q (w 0x193c314857f133e 0xa14036807b0b46 0x2cc44b80df00b2 0x11cc01688cb00ba) (w 0x17f41b485c508de 0x16e413680350302 0x1542d985030b7e 0x42c01c817b009e))))) (q (q (q (q (w 0x1fac2ba85a280b3 0x1644e588f50c9e 0x42c02780550a06 0x17f41b485c508de) (w 0xe601684730072 0x22543f5805f0f81 0x119445e803910e6 0x11cc016846f1196)) (q (w 0x63c61588e08073 0xa2c30b404f8312 0x399c1a04055927a 0x12744be8ab90632) (w 0x1cc4375893f18c2 0x23c47a84e90e76 0x37fc26284070f92 0x16fc42080550912))) (q (q (w 0x39c428388510b72 0xda401c88f30ab2 0x22f423788cb11ce 0xe62328473005a) (w 0x1cec33480c71c95 0x13140b187c909d2 0x11bc46583691ce2 0x122401c8473005a)) (q (w 0x1662a8823c80ab 0x11bc46583690a1e 0xb402a88f30912 0x97a02ec03908e6) (w 0x23cc02e816305e2 0x11bc465848900aa 0x15601c8473005a 0x24f46e68b150995)))) (q (q (q (w 0x3d3a02ec05506d2 0x1b605c805f9e72 0x1c4b48b290789 0x16d458a82310652) (w 0x1b449e8dcd00ba 0x119445e83690216 0xe4178847300aa 0x7bc366406d805a)) (q (w 0x101c02e80b90506 0x11bc46582f107fe 0x17601c8473005a 0x24f41cf891512a1) (w 0x28a405c80630d8a 0x21cc07f8a85159e 0x15423288bd06d2 0xb401c82f108e6))) (q (q (w 0x101202ec06d00ba 0x1bb40e183410626 0x23f401986e510e6 0x1b144dc84bf0c2e) (w 0x238447a85b91b9a 0x41c6b38507088e 0xda402e88f30ab2 0x1194239802d117a)) (q (w 0x1b60b180550072 0x4641d480211191 0x9e438d88fb044e 0x203c423848d0936) (w 0x225402e805905e2 0x22f423788cb11ce 0x34b4470803908ca 0x11cc0168e7111e6)))))) (q (q (q (q (q (w 0x373405c850f0aa2 0x1541b4806d140e 0xe623288bc805b 0x1561a18e2b0eb5) (w 0x210202ccfdf0785 0xc4251405d88e6 0x1dbc48f80b480db 0x17743bc86eb0682)) (q (w 0x1ee3228d2080eb 0x1f4a047c83104fd 0x1b441e83f10226 0x20dc2ee876d122a) (w 0x5fc149406d88de 0x8145ff884e812b 0x3b844ed849b091a 0x179c1788b6f14da))) (q (q (w 0x1db449f87790dd6 0x25e2ee877712ea 0x1f4a054c48d09d1 0x119441a40ab90ae) (w 0x11a441b406d80da 0x176036805c816b 0x3e02036c5c7075d 0xb941a740d3865a)) (q (w 0x48632383ec8227 0x27642ee884101a6 0x210c566890281a7 0x2102096c0d30f22) (w 0x48441e882f0156 0x158c69240ab825a 0x1b9c09680ab106e 0x316442140ab81a6)))) (q (q (q (w 0x1ddc4ba88451ace 0x17441980ab0bba 0x135c2b28e9c81a7 0x1b416d894b09b2) (w 0x1fcc0698841065a 0x1b6055884500ba 0xc0dc40ab816a 0x1b441b80ab106a)) (q (w 0x3272036c05d1066 0x7fc51440ab886a 0x33c72386f681a7 0xf2a096c7790cd2) (w 0x141c284835b02c6 0x300c2844133819e 0x4fe0f289bc8277 0x12651c8049126d))) (q (q (w 0x1b20a8cd331951 0x17743bb89751706 0x596551829280db 0x2104196805b01b1) (w 0x1b602e883300da 0x606036816d106d 0x6040c6c4691069 0x36fa036c06d106e)) (q (w 0xbc46b18ac509fe 0x28ea0c0c91f092e 0x10342af89bb0376 0x18f42f88e9d0347) (w 0x6b62e887f30f66 0x11b40dcc2151081 0x177a0e2c05d1066 0x210c0d684d70dba))))) (q (q (q (q (w 0x1f4c42b8845038a 0x20bc41e846d1082 0xd7a036c0b500da 0x5b441a40b581ae) (w 0xcb40dc40d780da 0xb6c01880d7106e 0x174419806d106a 0x106c06487ac80db)) (q (w 0x20ca06bc031094a 0x5b6036805d0a5a 0x106c0b68e331619 0x1744198031094a) (w 0x3640b6c06d0f62 0x5b60b6818c81b3 0x1ec402e85fb1065 0x17740b6883700da))) (q (q (w 0x1faa02ec0d91082 0x1be43f5406d8a9a 0x5b648e87de81b3 0x1d120c6c049131d) (w 0x197439641ad8a66 0x339c15541b9932e 0xe442b783e8838b 0x1720e6c93f122a)) (q (w 0x3ec57641d38ce2 0x319c43241e981e2 0x83657a8a3883df 0x89e3c6844d0f95) (w 0x230211cc9f310c9 0x1dba11ec8b100b6 0x33bc2ee85a70e42 0x25bc48f89068483)))) (q (q (q (w 0x21940018866850b 0x31e4372428990d2 0x280c1a0884d0b5a 0xa2e18f82e30612) (w 0x12242f286730431 0x6c43238121168e 0x14242dc86128583 0x18ea16dc5590c8e)) (q (w 0x34ec16d879907e6 0xb8c42986470002 0xc3e0d88001116e 0xca6065806b184d) (w 0x309a196c0cf053d 0xa0c4dc86e50cc6 0x2baa187c32d061e 0xd6c22488a10382))) (q (q (w 0x1564090850f0912 0xcb418781631bc6 0xa2c16041c18362 0xb414f86c71182) (w 0x11409084891016 0x63c0d884751166 0x191c0e082dd10ce 0x7ea090c001116e)) (q (w 0x158475c8c391bd6 0x18642f985f50abe 0x174323880b0c2a 0x5b443341c18242) (w 0x2284090805d1baa 0xc7c5d1428b88e6 0x19d428b80b90583 0x191c1458057086e)))))))) (q (q (q (q (q (q (q (w 0x48402e8dd510ce 0x11d445984731142 0xa2e17181c10912 0x283c6a18b2f0a0d) (w 0x156432385b90be6 0x16cc0e78ccc861f 0xf3c7388507195e 0xcb62ac864707a6)) (q (w 0x4dc67b801d03f1 0x3c434689d3023e 0x2b8c366867b01f6 0x32421b89130ebe) (w 0x141c1ad815083f3 0x22cc0fc85b3132a 0x30e20a8c4f91142 0x5443de8a5f096e))) (q (q (w 0xc3c6568489065a 0x219c23a86470ab2 0x11cc090805d1baa 0xc7c02541518516) (w 0x16c446084370097 0x202c18186131302 0x1746ea88670c8e 0xa2c23988a10242)) (q (w 0x19ec4e98b8a83f3 0x33c489875f0d9a 0x113c766873e8607 0x10dc33a84250d7e) (w 0x7e4307830300ae 0x131c25b8c3907be 0x375443386471172 0x11cc450812100ba)))) (q (q (q (w 0x12240a888b50516 0xb0606482c083f3 0x24403e8e890679 0x4dc650865d1bce) (w 0x3c434689d3023e 0x1b34372867b01f6 0x1a8c489875f15c6 0x1ef406482c11182)) (q (w 0x21f445c848903f2 0x48402e8dd510ce 0x22d414584751166 0x1f623988a102a2) (w 0xb04460816d0d45 0x1746ea88670932 0x22cc23988a10242 0x5b4184409188ea))) (q (q (w 0x1f40e080910f7a 0x375443384731142 0x1b9203ec12100ba 0x33c32840918ebe) (w 0x48634a87948193 0x6bc46082e310fd 0x1f7c03e88bd0c96 0x168c1218b7a82a3)) (q (w 0x349411b84090fbe 0x6bc2ac88c102a2 0x54603e88bd0c96 0x1de43758da90fbd) (w 0x1ff45e78c3082db 0x2a436183a900ea 0x1de437585e718ba 0x1ddc4ba876d127e))))) (q (q (q (q (w 0x77c02e40758bba 0x77e2e0828e8383 0xb820bdc17b00b9 0x14fc01841f984de) (w 0xa2e29b872a846f 0x172160c5bd051d 0xc543f441db83b6 0x26cc1e843038636)) (q (w 0x15ec6af430f8c62 0xc6412486b0865b 0x25f44d78341068e 0x4241f586d68673) (w 0x8843b441099272 0x1bac334834106fe 0x36e44ed8779007a 0x31c17785dd17ca))) (q (q (w 0xcf600088b68677 0xac2a481970389 0xad4136858f0282 0xc3f5402b82f2) (w 0x1e94001879a838b 0x106c55d43438f3a 0x3a401a87e486af 0x3a63f5805d0a6a)) (q (w 0xd7e2e682b71999 0x7ea074c7ed01d2 0x19c40b984f7146e 0x161433785490906) (w 0xac3ed810f085a 0x176407482b5103e 0xd7c3f587cf0fbe 0xae13687ed0fa2)))) (q (q (q (w 0x3a63a585310e55 0x6d21afcbb51571 0xb2c45782891152 0xdfe2f883d886d3) (w 0xe0e43380c51821 0xe3e26384b71dad 0xb621c8c8570fb5 0x17546b042d9898a)) (q (w 0x225c145805c873b 0x4ec4b9428b88da 0x4ee1ac828b0ab2 0x2082120c4970481) (w 0xb4397824108da 0x1ce42a883d50ad6 0xd4c0f5835b0276 0x4ec2848d268277))) (q (q (w 0xa5c1ce874b00ba 0x208209dcc0306b2 0x33a444d41eb88ea 0xa2e2a885088483) (w 0xc0f5439d854a 0x11a439f846f0e5e 0x14cc02e41eb86a6 0x252c39c8ab7086e)) (q (w 0x7c42cc85870b8e 0x43a581eb0eba 0x107409343a786a6 0x190439c873d092e) (w 0x43a583a70c8e 0x7ac3ae83490e16 0xeac206872f0e56 0xdd41ea83d3077a)))))) (q (q (q (q (q (w 0xe9e1208352824f 0x8da1d5c127112e 0x7ac3ae835b193e 0xeac09388970e5e) (w 0xe9c2338820824f 0xe9e39f812706a6 0xeae5fe80a918a5 0x226c1d7c4731041)) (q (w 0x11cc09343b388fa 0xb1419787fa876b 0x14dc02e85dd0eda 0xecc1da88971136) (w 0xd4c3958127074e 0x49c0858352824f 0x1d0409d873e858b 0xa4415b8df100ae))) (q (q (w 0x2e4067878f0f0e 0x154454882850c02 0xd4c0af835b0a12 0x1d7439784970bce) (w 0x49c6a1873903d6 0x225a09dc3591806 0x1cbc24b813b073a 0x1ce40f5875d058a)) (q (w 0xd6460181271a86 0x1dbc14582848277 0x363c39785dd092e 0x1ce40f5875d06b6) (w 0x3a141ac8c031a86 0xd4c09d812709f2 0x17471f833682bf 0xadc02b87870e82)))) (q (q (q (w 0x8dc55b871713a6 0x1c2c397846d0e7e 0x7ac3ae835b0692 0x20a42948d430e72) (w 0x208428485510276 0xd64093835302be 0x49c1a9810b1806 0x42c28687248217)) (q (w 0x4ee44683ae824f 0x40afc241112d 0x4ec2298127102e 0x212a093c10b0a1a) (w 0x49c397803119d2 0x42c286872b00ba 0x11b40af41278e72 0x1ce4229810b0a1a))) (q (q (w 0x2eec19a83ba8277 0x7dc0f885c717b6 0x12fc39e415f8c8e 0x37543a5874102be) (w 0x16c41088070002 0x49c09d873f111a 0x11cc3bd41278e72 0xeb41d883b7018a)) (q (w 0x1cfa09dc739024e 0x1d2a09dc13b08ca 0x1c2c1c8415f8a62 0x264c23688970692) (w 0xeb439c83b70276 0x57a0f5c1270762 0x42c4b9872b17ee 0x264c236889706b2))))) (q (q (q (q (w 0xec41d683b70276 0x1d720afc739024e 0x264c0f581f188d2 0x57c39e87390276) (w 0x49c1db83ad0762 0x4ee48e87da824f 0xdca0afc03118d9 0x5c16441eb8062)) (q (w 0xa162cd834c83ef 0x1fc2145cb1f0061 0x293c01842c586a2 0xa8615080308593) (w 0x1e62197ce390061 0x316401843358c8e 0xd4e01686c6869b 0x1bc21b9ca950061))) (q (q (w 0x18fc0d743918c8a 0xe762a08870835f 0x11da00cc10b0031 0xbc440743a7863e) (w 0xece2f38ee0875f 0xc20e6c3790399 0x81461243b58f06 0xeee066871c840b)) (q (w 0x9b414b89e510f5 0x14ec16a82c0877b 0x95c02e42c18b7a 0x5ce0b9805c84af) (w 0x17215cc2b900b9 0x71c02e425b84b6 0x946128805c838f 0x172039c07300b9)))) (q (q (q (w 0xad402e417982f2 0x65e0cb805c856b 0x1720ccc19900b9 0x68402e419b8336) (w 0x67e0cf805c8343 0x1720bbc17700b9 0x1dc02e417d82fa 0x73e0e7805c80ef)) (q (w 0x1720e4c1c900b9 0x15c02e419d833a 0x75e0eb805c80af 0x1720eac1d500b9) (w 0x76402e41dd83ba 0x6a60d881a880bb 0x60a0c2c1b10309 0x6c412e41838362))) (q (q (w 0x9760d882c283b3 0x9e20d8c1b10f8d 0x13441a0427985e2 0x5ec28542c396f2) (w 0x142c10b818285ab 0x8546f942178a0e 0x49c01684690e5e 0xf0e1d883b7075a)) (q (w 0x14aa1e2c46d112d 0xf0c1e243cb833e 0x119410a872e8787 0xedc2348df3024e) (w 0x14821d6c3ad0762 0xec664d85dd0b52 0xd640168e8b01d1 0x3a644b815b06aa))))))) (q (q (q (q (q (q (w 0xede29b802d0e55 0x1f6a0d4c23b0351 0x1cf211dc5e70ce6 0xf2a152ce69054a) (w 0x85c69343c58bae 0xf0c0ad850a842f 0xeb21e1c3590216 0x1492120c4530482)) (q (w 0xd642bb847d06aa 0xf0c12043ad8e7a 0xf4655b81268797 0x225c1e8846b0eb9) (w 0x119c39743cb8796 0xedc39743d18796 0x17743b8809687ab 0x3a42858240812f))) (q (q (w 0x1c2c1a480970e7a 0x1cbc09383590216 0x7c41e888970796 0x30bc0f1824a83e3) (w 0x1dac05e865d14ee 0x15471589970eae 0x19a434086eb05e2 0x78e3b7891f0ef2)) (q (w 0x92c127849b0cd5 0x195453b865f0d6e 0xb340b780cb017a 0x5be68c822105e2) (w 0x1d2c120c5cf0759 0x3a4285872b0a62 0x11cc44b80970e7a 0x42c093870b0692)))) (q (q (q (w 0x3a6237875d06b2 0x4ee074813b0e5d 0x92e2e682b90bc5 0x1d74326813b0e82) (w 0x3a43978127156e 0x1d7464f82a08277 0x1cbc0f8873f0006 0x85c3a540e981d2)) (q (w 0x3a444b80010276 0xa3a074c3590216 0xcbc5df80b905c6 0x9b415b85290e7a) (w 0x1d74093849701d2 0xefc6fb413b88ea 0x1cec11b8cdd178a 0x2fc06687170e46))) (q (q (w 0x106c0ae8f27066e 0x15c066c0ff19ae 0x1d0425f873d0a52 0xd2423a875d0276) (w 0x1d2c07481270e16 0x4ee44b8acb0002 0x1d7439e80190475 0x49c02b846b0a52)) (q (w 0x225c09d873f01d2 0x4ec1e1873e83e3 0x43a581f11a4e 0x643d0413b912e) (w 0x4ec07484690eba 0xd541524019824e 0x14d40ad85510e96 0x42c16a850b0a0e))))) (q (q (q (q (w 0x1d7424b80e906b2 0x6439f813b0006 0x90439e415b824e 0x25bc49f83b503e3) (w 0x17743b7876d0eee 0x56c39585310e96 0x1cfc09d80030eba 0x1c9c39f415b8032)) (q (w 0xd5210bc13b0032 0x1d0415a83c50622 0x14c43a581f1042e 0x49c2fe8359076e) (w 0x56c397813b01d2 0x85e18f8930824f 0xf52093c1270e55 0x3a409382d502b6))) (q (q (w 0x42e09d810b06b2 0x19dc244813d044d 0x49e1ff8413119a 0xfec327846316e5) (w 0xd9c282859d0b46 0x49a09ec39f08d2 0x104c2068085029e 0x5ec075813d082a)) (q (w 0x13342ed805d02ee 0x26842404085805a 0x94412b81fb04e6 0x1cc03080850486) (w 0x238c26685350222 0x3c4128e21005a 0x215c3f6400f800e 0x21623488cd00c3)))) (q (q (q (w 0x3ae4758899099a 0x119445f8d790fd9 0x360447b84e10ada 0x49e49f89150712) (w 0x4f63f68da7117d 0x67c2ee81270ed9 0xe246c088f701d6 0x23645b58537033e)) (q (w 0x6740d384fc81d7 0x3c1c384cc824f 0x3e09380eb005a 0x28cc15a827b17c9) (w 0x22bc03180770032 0x39d200cc02d099a 0xf1c1b140eb8b5a 0x107c6c28127887a))) (q (q (w 0x1a5c34e8aed0de6 0xeec01e80eb1df6 0x19a44b78be51b72 0x22642ee87790ede) (w 0x5ec0ed41a7819e 0x14d400c81a7056a 0x22bc2668b5711c6 0xfda00cc4f9005a)) (q (w 0x9d415a8d7b02c2 0x1db20c3c10b030e 0x149a0d3c5dd0c92 0x1f2c2bb8e191b9a) (w 0x22640d3833b11ee 0x6c7d185d711d6 0xce0bc803306d6 0x15dc6c083951bc9)))))) (q (q (q (q (q (w 0xcc0c388bf07ee 0x6446c853716d6 0xe5c6c04033917e 0x236429b805d07ee) (w 0xcc45f801916d6 0x2bc71782e08067 0xfdc0b0897f0566 0x9cc12188bf0bae)) (q (w 0x209412b825103f6 0x58459482b2830f 0x20940fd82730bae 0x89c0d388f6844f) (w 0x94412b81870e72 0x14dc5b588bf0066 0xce232801911b2 0x23dc47588990109))) (q (q (w 0xcc2668d5f0aee 0x3e8200cc01916d6 0xcec5f287790042 0xce06382ef0bba) (w 0x3e0cf800f0031 0x6669b8d850cb9 0x2163e48efd0249 0x49612b825103f5)) (q (w 0x7720c3c4971ac5 0x3bc5f441a7833e 0x2d45ce84c901ea 0x25d450c8465115a) (w 0x1a0434a866912de 0x1e543c787930dd6 0xb94192889511ce 0x3be61e804305da)))) (q (q (q (w 0x22b2113c63d0f5d 0xb1211bc8bd0efa 0x8ee2298107018a 0xabc18985c112e1) (w 0x67c29780ed0552 0x90649f89150bae 0x9ee1c18b7710e9 0x20fc13f802502e1)) (q (w 0x1a6435382eb04c6 0x38c06e810a854b 0x2f4132828081bb 0x14dc73488c281c7) (w 0x1382140c0011196 0x3f3a0d0c3890342 0x24fc10b41018202 0x85e3bc876d0db2))) (q (q (w 0xaa4157847f03b9 0xb860cb81fa85ab 0x21ec4e582730552 0xcde0bd86068623) (w 0x148a19dc2eb069d 0x67c71043498ba6 0x4ec4e584f2869f 0x1efa09dc17902e6)) (q (w 0xb540ed435586ae 0x75a16ac19d00e6 0x35d21abc2ab041e 0xd6607e837d15fe) (w 0x6ea1b3c02d1315 0xdfc3088549079e 0x31420ddc5f10abe 0xdae2e884d7096e))))) (q (q (q (q (w 0x7020d0c5770341 0x66402981fb02e6 0x6660b981d680a7 0x3c221bfc02d16d5) (w 0x206410543878336 0xe5601b81828713 0x95e2ae82570b45 0x2de57b8211016d)) (q (w 0x14c0eb43978aee 0x4c006810a80a7 0x4e204800d802e 0x54005801101d1) (w 0x3a60c48702802f 0x5de2b381770a11 0x8ba1d6c1730905 0x44615a819d0222))) (q (q (w 0xc1e15a83070759 0xb2c18e80f70585 0xeb63f082c3852e 0xed60b8869b0ea5) (w 0xe921dbc1bb0019 0x1e3427443bf960a 0x1f721e1c77712ea 0x1f721e3c76d167e)) (q (w 0xb0c3f643cb8586 0x18121e7c7790dd6 0xb0c3ef43b5876a 0xdac0d1800c87a3) (w 0x68e2f8863d0f66 0x25bc1c786530f69 0x1dbc3d98d670cd2 0x2ac2ee88750ef2)))) (q (q (q (w 0x68a1b5c8691bb6 0x59c55c41a38ba2 0x2e8407a88131bce 0x3bea0b3c3bb01eb) (w 0x10f424a80291d02 0x12dc1c4438f8876 0x89c63a800d09ae 0x59a113c63d0f66)) (q (w 0x33c582882b1a8e 0x1bac340896f02cf 0x2f946dc87790ede 0x1eaa1c4c0cf0bba) (w 0x1fb43ec82270066 0x2adc4d48389002e 0xf561b584530a26 0x17743bc86690711))) (q (q (w 0x114c28983d50fc2 0x2de446e8e888713 0x70477d82430a62 0x3c403186970cba) (w 0x2f940f4816301f6 0x2c4455784c9160a 0xafc1658261019e 0x1a0437585db052e)) (q (w 0xe242ee87790cd2 0x39fc0b841e988d2 0x128410484ff06c6 0xebc3c48283171a) (w 0x19a43b782f10f0a 0x1eea104c0cf0ef2 0xbc417788af0346 0xe741d74389802e))))))))) (q (q (q (q (q (q (q (q (w 0x5c41d843af8676 0x3014739839d0d36 0x1dbc48f86690732 0x5c62ee87790dd6) (w 0x79c2f583b5107d 0x31741d780cb02e2 0x88415286b7049e 0x1ddc4ba89db0682)) (q (w 0x1dbc48f86690732 0xbc42ee87790dd6 0x1eec11388af02e3 0x5c30d88650066) (w 0xa9645188791152 0x276c1a081ff00cd 0x19a413e827f004a 0x22a42ee87790dd6))) (q (q (w 0x14c4152838904c2 0x19e23481e9114e 0x7a63bc853110a9 0x2ac2668c751a75) (w 0x5c45a87bd10ce 0x1ddc4ba834c84fb 0x7fc45c81e884ff 0x9fc13e8ced1452)) (q (w 0x1de4334865313b6 0x7a62ee876f12de 0xc42668d3b1169 0x7a60f482e305e2) (w 0x9f63ea82091199 0x23420f4c53103d1 0xb1447181810156 0x17743b7827d03d2)))) (q (q (q (w 0x8242ee40ab80ce 0x14c445a81af099a 0x19c05587550006 0x1b6444887dc8157) (w 0x2e0c6b341818ef2 0x1ad412741af9146 0x79418b82210802 0xe647098c050682)) (q (w 0x1f742758dd1059a 0x1bac45188791152 0x1dbc48f87790cd2 0xbc42ee877712ea) (w 0x1ddc4ba81af115e 0xd220d7c8a50bba 0x3cfc09281cf038e 0x1ec26787491c7a))) (q (q (w 0x191412b81610416 0x6042ee41c78826 0x22940d781c710ca 0x2ac45388a10a62) (w 0x2b200bc01700ce 0x13dc00684d70cda 0x1ecc31e83530376 0x231c1d640678ba2)) (q (w 0xd6c2e081648157 0x13ba0b2c50f0a12 0x5ec0e98357032e 0x17720c0c2b504da) (w 0x23ac43a81af879e 0x7a610a8868839f 0x1de437582150155 0x8544c540ab8bba))))) (q (q (q (q (w 0x2ae05581e88413 0x8545b541cf839e 0x19c0e781811316 0x56a0e7c0170ba2) (w 0x56e00a800b0022 0x9fe46689ef0f95 0x9fa152c9ef0f85 0x22420140ab8156)) (q (w 0x177417180ed0ef2 0x2dac3e581d307ba 0x18c0e04089856a 0x276c08f824304ff) (w 0x74c19b82e30172 0x1de434082b502f6 0xd2610483178bba 0x17440e780ab0112))) (q (q (w 0x22600b815b00ce 0x25bc48f8ac309a9 0x11a404440ab892e 0x73e29888b48113) (w 0xd6e02d83510b92 0x22ca1c4cc5910d1 0x25d41c482151f7a 0x8221dac5dd0eee)) (q (w 0x13341da85d30302 0x2240ad801706b6 0xd441a981ce8413 0x3b9a02dc15b00b6) (w 0xe2410a88b31e02 0x13342ee877712ea 0x82402d84cd0692 0xa220e7c089002e)))) (q (q (q (w 0x16c0e384cd0452 0x22e443e8531116a 0x73c27180030eaa 0x16e00b815b0112) (w 0x22a40c0882310c9 0x19c45785d110f2 0x14c44528017100e 0x1772044c05b114e)) (q (w 0x22bc45180890786 0x16c00b880700ce 0x83c0ea406788d2 0xf0c4574089854e) (w 0x37140c4805c8303 0x4bc3fc86db024a 0x18c03c801f0db2 0x39343bc81810172))) (q (q (w 0xd4c0bd85dd1b72 0x321407f8879100e 0xd4c1b487dc803f 0x1bac1e5405d900e) (w 0x17464241818ef2 0x7e4508865003e 0x19c00f83171909 0x5e00b805b114e)) (q (w 0x16200fc4d70019 0x56c403405b9ba2 0x19e7d2838e80bb 0x18f4317830f0019) (w 0x2420adc5f10f66 0x56c6098ae90472 0x17443a88690346 0x1b640ad820c8123)))))) (q (q (q (q (q (w 0x2442ee87790dd6 0x357c0cf81890b9e 0x21a2048c0170aee 0x2441788461156e) (w 0x5c2bb8d5f033e 0x308c1718c4e8123 0xe04426800d096e 0x1b643348ca71a46)) (q (w 0x31f443385dd0ef2 0x18f437f8df50626 0x15dc02e8031099a 0x9f42ee41c7802e) (w 0x24604881c7156e 0xe5c2c184110019 0x19142698d170b72 0x268431841c7836e))) (q (q (w 0x104c5ea83970486 0x24432285770b9e 0x32048c05d002e 0x1ecc31e81bb0c5e) (w 0x7560078874839f 0x7c40bc83570905 0xad40cf8a330222 0x73c0ea81e904da)) (q (w 0x173c02e861b0aee 0xa320f4c091002e 0x23ac0d7420984de 0x8542e78577039e) (w 0x5c0f4809100ba 0x66c27781de835f 0x77e2bb8d811afa 0x357c0c48ab50fc1)))) (q (q (q (w 0x6bc2ee87790db2 0x6be00b81e90aee 0x67c18381611af5 0xf420b0c26d056a) (w 0xe0c2ee87790dd6 0xc426688b902c2 0x5860d78091002e 0x76c14a8073190d)) (q (w 0x35ec4e5817306ae 0x9b415a819f055e 0x1bac16141e98b9e 0x83610c85dd0ef2) (w 0x34540fd827703e1 0x5ec21f826b070e 0x173c30d84f50e0a 0x8540b041f18342))) (q (q (w 0x7a47de886882c3 0x1740d781611166 0xeda0b0c091002e 0x7c20d7c6451836) (w 0x1bac18741e980ba 0xe5c2ee86450ef2 0x7a4449800d0822 0x15dc0db8645035e)) (q (w 0x24400b85cf00ba 0x67c6af409182c2 0x3a20b0c0170aee 0x90c55c81d7171e) (w 0x276c1cc831b062a 0x58c01282bf1a32 0x22bc1788a9f010e 0x1b64334891f02b6))))) (q (q (q (q (w 0x17743bc876f0dd6 0x173c2ed816110ca 0x15dc04888791152 0x3f422d4025802e) (w 0x24544ba839902de 0x384c3758669123e 0x1de43b7876d0eee 0x17744528377115e)) (q (w 0x67c6158d81020e 0x5c45188791152 0x21e04880251142 0x98401287291141) (w 0x21942ee87790db2 0x1d22012c091010e 0x8ec44985b9061e 0x21940cf8c2b0a4e))) (q (q (w 0x144437586d91122 0x22840db85770b9e 0x943ee8645038e 0x3474048805d002e) (w 0x22a40c085dc804b 0x13bc0e48292810f 0xa140cd85c103be 0x6846af838517ee)) (q (w 0x228c2ee83c3025e 0x15dc0e788af038e 0x17400b85cf004a 0x4940cc40e98122) (w 0x67c6bd83311396 0x17720adc26d056a 0x3a44508161878e 0x5c012815b10ca)))) (q (q (q (w 0x1f9200bc09100ba 0x4040d94025863a 0x1c4418e818b126e 0x24613086d9020a) (w 0x1c5204ac3050129 0x159c04040e984de 0x2312040c30902fe 0x10f2080c8cd0dfe)) (q (w 0x86c266410586c6 0x218c37f88d882df 0x276a0c0c0170a6e 0x89c152418b85da) (w 0x5bc0ac836b11c6 0x17429a81810202 0x238a080c0170062 0x6040b7835302b2))) (q (q (w 0x5c02e81010a6a 0x1f92080c0310626 0x564461419982b2 0x77e7098100835f) (w 0x86e436815910d5 0x402114cb150019 0xd44614101842a 0x8e629a8537118a)) (q (w 0x5c0ef810110d2 0x14d40cc81808203 0x6ec00f4181802e 0x174431e8b9f0f66) (w 0xc741898180803f 0xf241ce41818202 0x60610a81808333 0xc4c018853502dd))))))) (q (q (q (q (q (q (w 0x60610a8181002e 0x27e134809f0539 0x2b1430480270465 0x9e24b891f0156) (w 0x4060c08b1b0201 0x5641bb84791165 0x14dc46288c30502 0x35da0c0c0170a6a)) (q (w 0x104c3228577016e 0x16e42fb8228816f 0x134c0e3863310c6 0x191400b805d0ba2) (w 0x2dc3aa41df80f6 0x5c02e853503be 0x4065bc83130202 0x6a66158b930351))) (q (q (w 0x1740ac8c7d11b1 0x22d20efc0170a6e 0x2f840cc41a98352 0x247c24b8187158a) (w 0xbac5e6418785e2 0x8a631e8dfa8333 0x1054114821511c5 0x218c462824d0f46)) (q (w 0x40412180170a6a 0x73c2bf85488453 0x1ffa119c5d11a76 0xa5c165865d1a6e) (w 0x342af815484d7 0x90c31e87b30c5e 0x77c10d41558aee 0x77e00b85370a22)))) (q (q (q (w 0x77c4338c7d0999 0x55446c41df80ba 0x6a40b7415582b2 0x1ddc4ba81550a22) (w 0xc40ef82970bba 0x5c08085370452 0x4b41d84155842a 0x22cc11c80310bba)) (q (w 0x5540c081af10d2 0x5c1148537037e 0x556234812d8202 0x105c29a8af70ea9) (w 0x176c12681550686 0x4b40808243002e 0x4b6124854a8203 0x333a0aac24503c5))) (q (q (w 0x15843cd84eb04b2 0xcc431689cb1a72 0x286c31e805d0626 0x15dc2e7863d0dfe) (w 0x276c1cc815480bb 0x17445782f102ab 0x1bac334891f12ea 0x17743bc876f0eee)) (q (w 0x228443c88a9006a 0x229c29b88a502b2 0x17608080170a6a 0x228402e816110c9) (w 0x229c29b88a502b2 0x17608080170a6a 0x19140db881d0019 0x17445141618aee))))) (q (q (q (q (w 0x2294734838102c2 0x5c29a8537114e 0xefc08c40178202 0x180a02ec2611922) (w 0x2e46dc4101840a 0x5be232801682c3 0x1dda0c0c3ad10d1 0xb9402e409b8136)) (q (w 0x42a02ecb1119da 0x2e00a800b0022 0x4603b817d0381 0x5637588c70301) (w 0x71a0becb8f0e05 0x543bc41818016 0x6be0cf8d808353 0x5340a580a50251))) (q (q (w 0x150c69e8512814b 0x13d4099414b8a8e 0x287c6a141338ab2 0x71e5dc8344837f) (w 0x77e599830b1335 0xc7c0d980491f9d 0x8aa024c6d912c2 0x9cc17041b384c6)) (q (w 0x78e15682a903fa 0x1322102c0010fc9 0x1a04334896f02ce 0x318c39d87330dd6) (w 0xd2a10dc0cf09d6 0x10040d540298052 0xc7c4b38c0716ce 0x26e437482ba8453)))) (q (q (q (w 0x272115c67b0cfe 0x18945b38795043e 0x8a204ec31f0ae6 0x1a54052421f9666) (w 0x77c5b387950446 0x185a052c1e10ae2 0x395c01441df8b7a 0xa64dc8b8d0506)) (q (w 0x15a20f0c22709cd 0x2c3c4cd89af0052 0x8a60d984950916 0x323c0cf856d1abd) (w 0x86c05281e511c2 0x4bc58786890fd6 0x225447384950916 0x33c0d9822711ea))) (q (q (w 0x3bc3f540a58016 0x2c1c2dc81768437 0x28ec46b85590c2e 0x87c29e41778016) (w 0x122c4d7899b0e9e 0x98444a88e7092a 0x12e02582e505da 0x1b0c3a68c070a79)) (q (w 0x98447a804b013a 0x125424588730346 0x12e005889511ce 0x2d9c20082ed0355) (w 0x8a42b789670d22 0x784025409d8366 0x26bc3a741ab8016 0x6ac04e853d0d22)))))) (q (q (q (q (q (w 0x89c47a889511ce 0x276005804b019e 0x5dc2b9821b0c49 0x27410e8323014a) (w 0x1224025822711ea 0x3124025c46d0016 0x12c229829e813b 0x1264624404b813a)) (q (w 0x12e236804b0f92 0x23ca04ec0f71c15 0x12e236804b1896 0x2c18981e313ed) (w 0x125c2368c48814b 0x6ae29988d682ef 0x27b20d1c00b0345 0x242457289c10146))) (q (q (w 0xc94067816b01de 0x10fc21c800c8147 0x235c37d80ef8ab2 0x2e043d284150146) (w 0x33c021832505c6 0x68c47a83850baa 0x12643e488e10fd6 0x5dc4798465115a)) (q (w 0x18e455c40a38096 0x323c35582450f2a 0x10c17682e51666 0x12540d188f50fd6) (w 0x1f2447388950916 0x119445680a30932 0x11b4025817711e6 0x350c1ca85068097)))) (q (q (q (w 0x191c2ac8cad0b72 0x5de1c688c48147 0x232a0d9c4691145 0x12e025846d08d2) (w 0x7864718497114d 0x78e26184b50019 0xd0210dc3251745 0x34c43f5421d8ec2)) (q (w 0x22b406a84e8843f 0x356177804b08ca 0x68c47a821b0fd5 0x232a0d1cab711e6) (w 0x68c3e440d581aa 0x119445680cf01aa 0x7ea025c8cb0096 0x2c51d40d58016))) (q (q (w 0x7ee00584ee8347 0x152210dc00b1395 0x2c2c842278016 0x96600583f48453) (w 0x1992131c00b160d 0x2c559426f8016 0x9de0058f1484e7 0xd4a13ec00b18e9)) (q (w 0x2c08142818016 0xa260058a968207 0x282a107c00b041d 0x2c105429d8016) (w 0xa960058f5c8417 0xb02153c00b0721 0x2c0dd42bb8016 0xb060058c7c8377))))) (q (q (q (q (w 0x22209dc00b0275 0x2c09240898016 0x14e0058052824b 0xd5a170c00b072d) (w 0x2c18842eb8016 0x73e00581ce860b 0x56a0f8c00b03e1 0x2c00f415b8016)) (q (w 0x2de00580b6803f 0x12a005c00b0465 0x156421c404b88d2 0x1e14451423391ae) (w 0x12e236804a8617 0x1f72188c6eb1449 0x2adc4714317819e 0xbc404e4331914e))) (q (q (w 0xd0e13088af0fba 0xd26436836f11c5 0x1faa1a5c53310d5 0xd5e1788353845a) (w 0x2c4a13cc2790231 0x9f461142ef85de 0xd8e237837086b7 0x27e433d802913ed)) (q (w 0x8aa014c0cf023e 0x8c4db422b85e2 0x8ac08c88c90042 0x106c06782f10052) (w 0x1e1425083a90d86 0xea424d832a8043 0xbba011c0650eb6 0x12c45e87c91e72)))) (q (q (q (w 0xf0448a81148053 0x3adc2c6867909f6 0xc407c82b1064a 0x27dc2b88f748457) (w 0x1a453b865d1572 0x225411587ea80d3 0x22f4014812f11ce 0x3c447a7422b8096)) (q (w 0x23d461182e304fa 0xdc426288bd0456 0x8ae014804b11e6 0x8ac158c3631195) (w 0x20a115c04b11e6 0x17c45e40838ab6 0x17e11582f10096 0x1cec3ad81151bb1))) (q (q (w 0x1a0427d837d122a 0x8ae08e890d0cf2 0x532032c06500d1 0xc3401d87230d2a) (w 0xbb417280651bce 0x3e419280430456 0x41c47085330fd6 0x2f406588e7112a)) (q (w 0x33c456802d11ae 0x12c45e88f500be 0x195c20080228077 0xec1ab88f28047) (w 0x2a34465403b91ea 0xee02f80cf0076 0xb8c13e80d910e5 0x12c45e84c51846)))))))) (q (q (q (q (q (q (w 0x17c06788ad0052 0xe4c6e640298076 0x15dc0cf8d810a4e 0x8c48640438ba6) (w 0x126c65b4023859a 0xddc0d788e11bee 0x1472032c2cd11ce 0x1d1c02188e109e2)) (q (w 0x126c5ec83e3007e 0x8c6f3871f0912 0x243422d87810cae 0x2e4473889500ca) (w 0xb3401d80bd0196 0x33c456802d11ae 0x1be443980f900be 0xa447982f10fd6))) (q (q (w 0x190a011c04b117a 0x19e44dc8915126a 0x1bac331403b8cf6 0x1c8a032c73b007f) (w 0xf844a4403f807e 0xea403284eb007e 0x126c01d8dcf00aa 0x3e4011816b04be)) (q (w 0x239c44a82cd0fd6 0xb446b804b117a 0xbc402f80cf115a 0x22b46a9802911e6) (w 0x1872011c05f019e 0x5ac0c34029942e 0x97c39982210492 0x125c1a689771612)))) (q (q (q (w 0xca201dc03105e2 0x11d4011403f82d2 0x17e03e88be80ab 0x13a2032c4730045) (w 0x1cc0854069895a 0x814011407780ee 0xbe07f802e80fb 0x264588009119d)) (q (w 0x8a06cc3311189 0x17a0a6c04b14d6 0x10cc02580230236 0x3fc48d411b829a) (w 0x61e36a811a829b 0x1f0c17184c51845 0x2394012884903ea 0x402588e3058a))) (q (q (w 0x9608d80ff0046 0x6be08d80ff1215 0x4545828dd11335 0x26e448a86e90e76) (w 0x1a041bc83150636 0x53433d86790cfe 0x3fc1658119035e 0x23408e414d8236)) (q (w 0x29bc02382230d72 0x26c433c82ed05ca 0xc7459f809d0212 0x53406580bd0fba) (w 0x9403288a91146 0x46c0c380ff04c2 0x17f40328342804b 0x29f40114025804a))))) (q (q (q (q (w 0x8c1258055004a 0x2adc7c18868804b 0x3daa023c11b0062 0x8c7c18031156e) (w 0x462012c11b004a 0x1b9433d83411672 0x8c125802480ab 0x23636a8874804b)) (q (w 0x234023802f14f9 0x46c01286470c9a 0x19040238a870046 0xbe01180250c9a) (w 0x94323804b022d 0x11cc06c40478046 0x21640f2408d8002 0x29243758793068e))) (q (q (w 0x37dc32b845b0e46 0x179c13c80cb017a 0xbc45df849b059a 0x42a04ec0410632) (w 0xab432e82750036 0x3cc07e82d5014a 0x22a443c809d01da 0x2adc020831300ca)) (q (w 0x11c08d82b90b9a 0x191c326802f011a 0x2002017c023004a 0x1244010856f06f2) (w 0x11cc451830b0836 0x2340178881118e 0x8c012864d0c8e 0x233a017c0470236)))) (q (q (q (w 0x19340178ac700de 0x9601180250c82 0x12c1a484730589 0xd2a017c0230002) (w 0x12fc01d8865005a 0x106012802f0236 0x15e42398475050d 0x14cc01688c2808f)) (q (w 0x94020802f08ea 0x134451402f8046 0x11c017847510d2 0xbe011804b0082) (w 0x8c000852911c9 0x10601281b1005e 0x14a4023c02d11b5 0x8c0d8802f0a66))) (q (q (w 0x22020c041004a 0x6c4017811b0a52 0x11d402080250046 0x1af439640098046) (w 0x1daa017c3a90cba 0x232401740418766 0xfc07980fd0936 0xbc404e8bbf059a)) (q (w 0x2c2424480a2805f 0x22bc4fb8c2f03fa 0x229c4548879005e 0xec03280230002) (w 0x13618c811b004a 0x25d42d485ed011d 0x1ba435e8c2d1372 0x1974396804d0dca)))))) (q (q (q (q (w 0xa6443c88a9007e 0x401d88a703e6 0x46c01280650046 0xdb41f98182809b) (w 0x134171833505b6 0xbc4578dd30c36 0x445388a910f2 0x46c012803b00ca)) (q (w 0x14cc0e8404d8046 0x21e401788af009a 0x12c01d88a71152 0x46c01280230002) (w 0x285403e402f80ca 0xee01885e70836 0xbc0328b9b0045 0xee08d803b005f))) (q (q (w 0xa62b783790051 0xbc436484910041 0x179c01d8029019e 0x46c017841b0062) (w 0x106c50a87e70fb2 0x46c01780310bce 0xa6108821a8043 0x229a017c07b0afa)) (q (w 0x11a01dc00108e6 0xec01288b10a66 0x84a010c0230042 0x4a2023c0c705f6) (w 0x1bac34a8147180a 0x252432b872307ca 0x146fb83a90d0a 0x15f412c40058936)))) (q (q (w 0x9f46118a5105b2 0x243ee89470f76 0x8c01086410236 0x197c002400980ca) (w 0x3e40f98299196e 0xb3401f80470fba 0x21e400484cd05e2 0x9402580651152)) (w 0x1608d80230076 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,123703179010133),(2,65977207914549),(5,1148557008570081332),(6,14631420108),(7,9298199445277173030952),(8,1031425481549848616),(9,123709689569484),(10,1950181796168540256),(11,17114497145),(12,122416283436329225825599492),(15,1148557007630352436),(17,16643981365),(18,8053497896),(19,126035128831256813606764588),(20,9445881514500113817783),(21,100613635866654),(22,1876181),(23,9445881507353288368311),(24,8322211925),(25,544993833457721373),(26,127008962437172),(28,136353737015382),(32,34896920129756052148408557316661920382030545321990),(33,77077544387103691992367144),(34,1026874047126208553),(36,8782597827190121217891506290049028),(39,77078171616883458881953831),(41,56221839806623085169639464),(42,125737361866768647964819476),(43,136901613223976),(44,103373488231170262975479839),(45,871613161145138883792630112287),(46,435612943491313339643826040559154233778196),(47,136903559970902),(48,76167012667229241594355778),(50,14295171125),(51,56498437043202909633437706374795796500),(52,7139715221655244057045731404955676),(54,1116962534630023223),(57,9195020328),(58,314474553374939047715848863761),(59,9799016488),(60,1697904891965546503),(64,76473007492139706985095220),(65,8449599692039964041361),(66,5760818392849094546946796638666783),(67,116556353404983),(68,472950223541218124266982146088),(72,1072088112990577050584747335684),(74,8449410521610939695156),(75,38388007003776739223027765),(76,62870636581021727692275848),(77,207266331238429),(79,1396146123604926483),(84,193522435891291),(85,15385147560759206051860),(86,9335160511064878801074),(88,954848891298807869),(89,527425932572828993108897931316),(90,12545173134338767101957),(91,140203236532414),(96,7896165820435117408342),(97,125352446074910),(98,139102516093015),(100,382838957232504854),(102,2535563674878206218898587181834281),(104,1040432681274695830),(105,11363464595622852960301),(106,12483674284),(107,47834460512285),(109,86321663205428),(110,117108525670534),(111,117107988783156),(112,86321663090740),(113,169328347742227),(114,117108525670452),(115,117107988668468),(116,9076816018191838306356),(117,841829452995734164010535272452),(119,9335092958718863048861),(122,3568500365629846266116855844693788411654381572),(128,517249969381977048935142073243001726402609),(129,1153060607593136180),(130,841897153395179037689869664260),(131,139103723774005),(133,9798992004),(134,212945636025492529259076435972),(136,968374534258720808),(137,169328750534676),(138,188022595969046),(141,8053768245),(144,3137823),(146,12483698728),(147,841897153395215068136558723076),(149,991299),(150,68727597277225),(152,4612231012262926278687),(153,102770059001130599620190261),(156,69827108986911),(157,631424682420066456053293154344),(158,1135024762365378681),(159,53171655395067583523121085750423535647),(160,846777896961876020),(161,1139536064412590180),(162,14021110831815758454861),(164,113945944516667357480370207),(165,210015244607574),(168,1139536614907363414),(169,2150190459327278751542655389589525),(170,4237654786705502295170832609844058296441806889),(171,224307217989731),(172,140203236565207),(173,1148544910853832744),(174,68723436609558),(175,68177841807427),(176,10000211990),(178,841870561786871402707760619572),(179,462837194379983143331490326912289204264969),(182,1697974715786379324),(183,17114521721),(184,2555893131643849021985530078208040),(185,95118829191208),(186,1153047413789163693),(187,139103656788064),(188,90718635196456),(189,125905154768936),(190,119997324875345461044887556),(191,125905692565556),(192,140203236532439),(194,1026915284114505769),(197,66524010643501),(198,421967749321867146498696024031951474458663),(202,36573769570976976991485972),(203,100617059360808),(204,1711436584052023349),(205,127005338427432),(206,100616522227752),(207,127005875298344),(208,140203235794984),(209,139100905914525),(210,7896161296496068403286),(211,8523224525002375233576),(212,1697980217035792480),(213,1117018059967356969),(214,954829098478895145),(217,118211727851604),(218,4612231012260845641759),(219,140203236532443),(220,6491064357977840128391881859153926),(221,9445881522749001277492),(222,14906410421715883859997),(223,9335115476717939425444),(224,828759099466383400),(225,15238127580613329223767),(226,1117016408485175326),(227,115464223085589967931891759),(228,101716034101288),(229,4464562473632761446429),(230,15237582630763155349583),(231,9408979023553499947060),(232,1139536064413335652),(233,1031427681042202664),(234,9298199412841378136104),(235,828759099600830504),(236,797232803100098601),(237,828753601908244520),(238,828759099600601128),(239,1139540462862303411),(240,9298194957618987671645),(241,121510330744989),(243,311992928758686608703401328670),(244,9408879935014102794280),(245,68177841971287),(247,9298113876332685008950),(248,1148544913940840488),(249,56630687637511),(251,119860929085644),(252,9224227824150619832372),(253,103915527053364),(260,846779546632224820),(261,1153061707239055532),(262,9335016388173643989047),(263,12819341489),(266,68727597703253),(267,207266465112086),(268,139102583947294),(269,140200551833772),(270,792313664112103621507208634372),(271,9150157083689821634615),(275,139100905914420),(276,7859141735599918260276),(278,69827377463327),(279,7932928714642998607924),(280,135255434215631),(281,76473708662077538261991524),(282,563000536660877332),(283,9372062999814012846200),(284,8264965570280584282153),(285,1139477233024032821),(286,1144053407936053374),(288,124830114099735461374910504),(291,572010484359159839),(296,11879702568),(298,1121500773102043188),(299,1153047412648288296),(301,11879456808),(302,136351857418281),(305,9335115471767049961629),(309,14943123754333335764996),(310,12282388532),(311,76473819184913245789143092),(312,12013690932),(313,1139548709937668268),(315,9445872502354197463197),(317,115460311799385593162940447),(319,828759099465596937),(320,140204712960052),(322,671110017394835484),(324,140751448563901),(325,186922815889437),(326,846777896962129972),(327,846777896961998900),(328,828760198978109492),(329,846774597487591476),(330,846777896022474804),(334,105015240130715),(335,16710811732),(336,1531277205459083317),(337,9076626847211917049908),(338,74356280539203979342659716),(339,1148541614467506348),(340,855785096552431766),(344,1139547059528859744),(346,101717106917416),(347,136901614297140),(349,1130504673217904692),(350,8265105231898758266933),(351,136351858475061),(352,140204712976567),(353,1441218408326029343),(354,1139537163924963430),(355,71939794170730649237241908),(356,53332153114694),(357,1491011),(359,572017632325894206),(360,990909030103818292),(361,1387137825576951828),(363,114859316620748507757060116),(366,140754199961652),(367,1134976933408219223),(368,9445881521648483180752),(371,175926021578769),(373,609123627862609962203474067496),(382,307041168527758110209454997532),(383,103916399468596),(384,139100906020916),(385,32038969473762418837610500),(386,9408668240540165390376),(387,1139511322648936488),(388,139100905775156),(390,188023401275399),(391,96723511450691433710600397),(392,1950181792477347900),(395,116551789559829),(400,572025877991956511),(403,210015244214303),(406,127008022847654),(407,53332153114644),(411,8449437548705657290792),(412,15090877874001274118185),(413,1387177408666705940),(414,136903559790678),(415,14020966716627682312237),(423,1040457421293019176),(424,1139537163924217958),(425,1116962534965837884),(426,554644290392851331150665916436),(428,3800421137434477232135),(429,1148557007965839517),(430,1878069770868924493),(431,5679337158002905117586178705793055),(432,1121499673590276148),(433,1139547060267827320),(434,990909030104408212),(435,1035951073892704352),(440,1139547059529613432),(441,53332153114655),(442,1026937276964839556),(445,9335007334245144911927),(447,1135033564229763193),(449,1139528365683712054),(453,127008962699471),(460,114859760166774358537576493),(464,1544782504635187231),(465,572025878663045151),(466,421967749342159459622661963987299036487684),(467,572004985458843670),(469,520009945263184050020176301457185836482604),(471,8458527413569567915109957092343828),(473,14094753694022233456687),(476,69826371051575),(477,12545173125540526235653),(478,9408668240540165390388),(482,1040455772025577512),(491,7564052382712339865754),(493,572025880273715260),(503,4612068857383009550348),(504,22951944211),(508,55010737023477890375409718),(517,8215222669483448878810431394062357),(519,1139536613564719249),(526,572025878663102495),(533,572010485164728375),(540,1139540462795194525),(544,194069977014277),(558,9445868003702574022860),(559,153935319130120),(577,846777897297674292),(578,4686017983609291055124),(583,2576128492271973256361502482702365),(590,119995037722297792964403229),(596,1121499673590530100),(597,6491064351630204812161234313224223),(600,9150598491985956544632),(604,11807177266201228451862),(605,9408969982263881269300),(607,69825901289527),(608,7896161296496068296759),(612,153937332576278),(614,138552828133500),(616,299613528476531288644071596054),(618,12544348973407935283220),(622,9334881264244320411700),(624,130857387475110),(626,572025879401054268),(633,1121500773101920308),(635,15436906723),(649,7181353014),(660,17114800312),(668,1265619802891370516),(669,828760199582089268),(674,76169374120717993496444980),(681,76775866172376164510892084),(700,138555176222816),(710,4685909894469454905366),(719,8449437545957482864692),(722,1135032458745421865),(727,1927607717301207090),(731,16710983766),(737,1139527816062410804),(738,125907236134964),(741,69827377684535),(773,9482766002593492795444),(783,1153060607123234868),(785,227057674412054),(787,136354073288824),(794,563016480384786461),(795,69824827285552),(815,1842008532686258180),(819,28790497372),(820,3547445),(822,9445881522747390451764),(825,572024229395660831),(830,9224480046622218576019),(831,3514649),(832,3547417),(833,3210116308882340233238),(839,3547421),(841,391843406231445511),(842,3547423),(847,846777895552704564),(848,252559716987521837668862312452),(852,262462330902642123870004674578),(854,563017030408970281),(855,9408979024649319809076),(857,69827377356841),(861,11252991316006586122306),(862,1445725305884565583),(863,1139511871331786804),(869,1148557009911996468),(871,752135226322501640),(872,12214525975),(874,69824827285557),(876,3547447),(877,207993875794555023565875363844),(880,421967749342159459622661977500297076244501),(885,3547457),(889,3318085),(890,10330555025432120459270),(896,959370087072161844),(898,127008962355252),(899,3318109),(900,9371959417022582866041),(905,36573769570983024439762984),(908,1008876143908749365),(918,14906410433264178602025),(922,8301998720048258031644),(923,21542740060),(929,3416421),(930,116556286443604),(936,855785096552194183),(945,11363685274753373151252),(946,1860053722890649650),(953,3449113),(964,1697903792789823493),(966,954848891298914397),(976,8120967260),(980,1144040757645844521),(985,140204712845519),(988,176477455237175),(1002,1139533865389334624),(1019,1139547609150963766),(1025,5838708755),(1026,68725986975773),(1028,8458012418422712550114701357514758),(1032,136351858475049),(1038,1153052361860325581),(1043,119696643127111072675905602),(1045,169330495414325),(1052,9150598488138068492316),(1067,4686017988557764313119),(1091,1144040764491153529),(1144,119996218165282677155143698),(1153,210015244755006),(1154,188022327517206),(1162,3383639),(1164,30239120154632),(1167,3416445),(1170,563017030409396301),(1171,3210116313280856645670),(1177,1544804495337644054),(1183,3383679),(1188,188022327394335),(1195,11437553349376742924335),(1201,436899747228958742),(1207,3416405),(1210,3514721),(1213,4612068857384486019092),(1214,175930383654953),(1218,12987976057451650277382),(1219,176477455425558),(1221,1035953273654157408),(1222,153934379589637),(1223,262474118076930293647676858374),(1227,153935184994309),(1229,262470492037476332793191841836),(1237,544965795038658580),(1244,3416373),(1251,572025878663102526),(1261,8120664112),(1264,210015244476478),(1271,66526963736605),(1288,175930249445405),(1289,3449175),(1290,572024228724490271),(1292,175930383663135),(1296,1711498158918287452),(1299,563017030140919868),(1300,1387141674270367780),(1304,30238650310675),(1305,968375087236694163),(1306,175930383720496),(1310,572024229395660862),(1311,4685909891720205819926),(1314,27918082140),(1316,3514711),(1326,1396185707164639270),(1331,130855843790957),(1334,1711436586065690677),(1338,4612172441276031361046),(1339,1787965337157812228),(1343,18790662149),(1345,4464566959640202780692),(1356,9445868003702573760684),(1357,18858385500),(1358,153934379532305),(1359,563016477566214180),(1364,153935319212039),(1370,170427993604127),(1371,68725986992181),(1372,1783483730447679532),(1373,4686035991410394767380),(1375,14610298737421724516418),(1379,141303955308668),(1384,1396163716931960863),(1386,1387155418031472676),(1392,139103590686896),(1398,1751936540138848260),(1401,3394583760612337287176),(1404,47832447107092),(1405,138546787311639),(1406,193520556744733),(1408,391859901523484692),(1412,53332488454192),(1413,4612068869477637472276),(1414,414377900465373204),(1416,1261074419808641029),(1421,123151745278007),(1424,12544348966810663755796),(1425,136905708282040),(1430,9150553435095270719608),(1434,1823994134915096582),(1439,227054990057503),(1445,1035945576267300947),(1454,1711436586065502237),(1456,9076874545743393079471),(1463,1711437685778513980),(1467,210015244754975),(1468,8120680496),(1472,34087612088337),(1475,210015244214327),(1483,572010485097603134),(1484,170428463505427),(1485,136903425523796),(1488,153937332396051),(1492,3394583749619435692052),(1493,136347495424055),(1495,136347965653055),(1498,14647975849154721423391),(1500,14094708658021262041135),(1503,572025878663102524),(1505,1589840491611349014),(1513,210015244132399),(1514,140203236532400),(1516,32039854998555396720312336),(1518,66524144853014),(1519,1711543788650594349),(1520,208915598639163),(1522,8120336392),(1529,25636626491),(1531,140203236540631),(1533,21476384830),(1534,14094897809210108289103),(1535,175930384293947),(1536,572010484694761501),(1538,175930249535519),(1544,1139528367697477686),(1547,14094352912690812280894),(1558,69827176153148),(1567,572024227046580253),(1568,9150157084790876725330),(1569,68725651234847),(1571,1711471770773463132),(1580,193522435891285),(1586,1121512867796861012),(1589,9150125545847710736466),(1595,572010484694507549),(1597,9224480048822248685746),(1599,157233854013454),(1600,210015244755054),(1601,12618969110134265266198),(1603,117657878831238),(1606,4612077878326159654932),(1607,69826370732063),(1608,1396172513025081391),(1609,421967749342159459622661963987299036446724),(1624,435607954788804544792073746029211063304196),(1627,4612122918174616682518),(1630,990912328840544404),(1635,188022327394323),(1636,129757876101316),(1643,563003285842878486),(1648,66526292500535),(1654,1387141674270367764),(1656,436899747228958751),(1657,1139548160719028412),(1658,175925551824927),(1669,15100198979),(1673,136904633532512),(1676,175930249560117),(1679,188022327369750),(1684,9335178530960543547549),(1685,436899747228794935),(1686,127008962683044),(1694,1720444884832075831),(1695,170978085101599),(1697,139103590695076),(1698,1396185707164639254),(1699,186922681524277),(1700,47832447049748),(1705,136353737015392),(1706,69827377963063),(1707,2302073),(1710,1441221703773904944),(1711,130857387614374),(1716,22951944259),(1717,175925887459383),(1719,1139548160517439581),(1720,1441203012210237461),(1722,1261055727171174407),(1731,1008876143640313943),(1734,572025879535558741),(1736,227054990114871),(1746,1261131047409213460),(1747,69827109249055),(1748,175930383761439),(1749,105181121517887267174752284),(1750,68727664812061),(1751,139104932528311),(1753,122113314174698170788184105),(1756,8120352788),(1766,1022438075987951764),(1768,23623114829),(1769,1157562007659970644),(1779,19948751844240868136501252),(1787,262474421489161483201370275844),(1790,11363649242107862130708),(1792,139652406165588),(1813,153937466695687),(1821,123159597482080),(1822,140752857964720),(1828,208915598762037),(1830,8120352776),(1840,227056332455986),(1841,1387137825308483604),(1854,9408974493560760926310),(1865,1153061707440324783),(1883,153937466613780),(1896,1387164214124494893),(1906,15827783850135449673749),(1915,1026920778719215657),(1916,6247705145132758223095811149037572),(1918,1116978477548609557),(1920,1008892084881104917),(1933,210015244754991),(1935,1026890542149828695),(1946,102769025226775806978719749),(1951,15369609380),(1952,9408956494009484279928),(1960,96723142196017547772608572),(1962,6715186868708268720182),(1965,8264713370900475076690),(1969,2535563671855448907461402672087084),(1972,136904499298400),(1973,136901412257846),(2001,15503843494),(2002,12544240880419606929428),(2007,1117019159478968361),(2014,66526292647991),(2031,188022595969055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752600 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c00280651735 0x324404867a800b 0x468940099d6e 0x1f8407c80088043) (w 0x2adc17880cf1102 0xd6429984750062 0x106c0678ab70042 0x9408d80050062)) (q (w 0x263c0be40058046 0x2614b82cb1572 0x52c51a8bb90319 0x1bac36a831f14ba) (w 0x1db449f87790db2 0x238a010c0050bba 0x3143de402386a2 0x34f447740258f96))) (q (q (w 0xee2a385430a26 0x1b646a280f10091 0x11e6a38878807f 0x12024c1970555) (w 0x215c3eb40338066 0x219c0b788768097 0x18644c8060809b 0x22da032c8570fbd)) (q (w 0x22fa037c8e502de 0x320203dc8f702de 0x5bc3f7407d8a86 0x5bc467408d8fbe) (w 0x984370408f9166 0x4e2088012813b 0x28e1308c910749 0x29645c816f11dd)))) (q (q (q (w 0x31e43e816f1139 0xb5a064c38310e9 0x357206cc2f90ec6 0x238a069c2ed01a6) (w 0x380446040f382ee 0xc7c0c68a5c81fb 0x45e161808c8213 0x22d208dc7790dd6)) (q (w 0x1f92094c8db02de 0x71c084414d8292 0x4ae09580048213 0x99407180a700cd) (w 0x19e01e83bb021a 0x1774095814d01e5 0x2e1c01040f3800a 0x142ee876d127e))) (q (q (w 0x1324033811e8043 0x5363ee8067819e 0x4ac0a4802108ca 0x25bc3bc86690d02) (w 0x8600285dd0ede 0xc7c52e8189182d 0x1db449f87790db2 0x5f623488c282ef)) (q (w 0x43407180a71f49 0x46408f803d01ea 0x2d605a882b019e 0x4ac0d9813302fa) (w 0xe140bb81d508ca 0x1a0437580f30042 0x1dbc4b787790cd2 0x24fc01d80050bba))))) (q (q (q (q (w 0x140b785dd0eda 0xc6c1738de68043 0x3ec0788009023e 0x132458880cf1056) (w 0x1b6434086691162 0x17743bc84650dd6 0x140b780a50256 0xee6ab80048013)) (q (w 0x38e171848919e5 0x1dbc375896f0169 0xec00285dd0ef2 0x13a4071834081e7) (w 0x1b344dc89750dca 0x3b4159831301e6 0x1194458803b0992 0x138409485b90b82))) (q (q (w 0x1340cf834f078a 0x1ec052812b0012 0x1bc0b783850baa 0x233a004c0050042) (w 0x5bc010800908d2 0x4ac0324009800a 0x8600280091172 0x20ac45c831f0211)) (q (w 0x54405a88b48077 0x24fc23788a10076 0x1b64340866912de 0x1de43b7876d0dd6) (w 0x1445c812b0bba 0x2445f80211166 0xee08d85dc8043 0x230205ac0051172)))) (q (q (q (w 0x2d402640e38582 0x22dc45f802101c6 0x12004c0050012 0x57c389402185be) (w 0x37402140b5800a 0x67c7d181a103c6 0x9405a80c901bb 0x133401088f70066)) (q (w 0x7ac0af823b0046 0x26002800908a6 0x144d5820719d9 0x33c23288a68043) (w 0x19a4169818a81e7 0x1407ac5dd0ef2 0x11941768da9062e 0x242ee87790dd6))) (q (q (w 0x33c07a40fb800a 0x5bc07d84651162 0x30207ac009000a 0xbb47688a2902c6) (w 0x19a401080cf1142 0x41c00485dd0ef2 0x1413080f50046 0x140b685dc8043)) (q (w 0x219c071810705da 0x8c00481070042 0x22fa004c00501ea 0x3c0644021816a) (w 0x3d401180090042 0x5a401f4009800a 0x3cc2ee89ab0ef2 0x1422988dd00de)))))) (q (q (q (q (q (w 0x5da007c2970596 0x3c00285dd070a 0x29401d400f8012 0x14229800f0043) (w 0x13a40828daa801f 0x1d942f684eb1ba2 0x9940538dfd02ae 0x36e45f2803d0372)) (q (w 0x1dbc4b786690eda 0x265c019877712ea 0x1c1c37983390d02 0x17743bc86eb0e5a) (w 0xe2c077403b800a 0x52418b803a807f 0x119402384530a26 0x1dbc4b7800f0012))) (q (q (w 0xd7a01dc0050bba 0x11a43f040b592fa 0x1bac08981b3016a 0x11c22985130cd2) (w 0x1a04232876f12de 0x30600285dd0ef2 0xec06080cf0365 0xee007800908ca)) (q (w 0x25bc29b81330251 0x306002867b1372 0xfc071c5370251 0xcc3e680d10346) (w 0x31c289811901da 0x119445880cf0182 0x114c0b7806f009a 0x176c01d825d000a)))) (q (q (q (w 0x3e00780050012 0x14176824913b5 0x1fb2007c00f0012 0x33c4158e63016a) (w 0x1a043348465115e 0x1ec2ee87790dd6 0x114c007889911d6 0x34b2007c009000a)) (q (w 0x2a0c4d588b502c6 0x22e4032403b800a 0x1f7a01fc00510fa 0x33c4158e63016a) (w 0xfc459846f1142 0x1de437586810cd2 0x22e443e80090bba 0x140078023020e))) (q (q (w 0x32c048808c807f 0x21f42ee803b0ef2 0x41c46080171172 0xb04433403b800a) (w 0xfc08388c10076 0x1400780230012 0x2401685a48047 0x140078023099a)) (q (w 0x3e0f585128013 0x34c1a082e50145 0xb2c0a5831f1a8a 0x33c07e4023852e) (w 0xb2c01180a500ba 0x1b6437582971622 0x24fc3bc86690d02 0x5bc22985dd0eda))))) (q (q (q (q (w 0x215c0a6403b800a 0x19a43408465008e 0x17743b7896f0ef2 0x2401d800f08a6) (w 0x59c033403f800a 0x22c406784c9023e 0x3c01f80c708ca 0x1bac229816f0076)) (q (w 0x25bc3bc86690d02 0x1400485dd0ede 0x12fc58880228077 0x19a434086d90dd6) (w 0x17743b6893f0ef2 0x21f40324023800a 0x86201fc005018a 0x1dbc4b7804710ae))) (q (q (w 0xec002803f0bba 0x240028023001e 0xbb4172809c801f 0x98464882970596) (w 0x7fc18a809c8047 0x8c4ed83411452 0x19a434086eb00ba 0x98464882970596)) (q (w 0x142ee87790db2 0xfe0f588b88047 0x9446084c506b5 0xcc01180c9018a) (w 0x8f2012c005007e 0x21f40124033802e 0xec0078033018a 0x22007c009000a)))) (q (q (q (w 0x3e002800f0a6a 0x33c0758ef915a9 0x640538126804b 0x1a5c34e8aed0de6) (w 0x228a00cc0cf004a 0x94413b402586ce 0x144423480248067 0x960048005001e)) (q (w 0x47c1dd803d0031 0x19a44b780cf0232 0x17743bc876f0d02 0x240028531004a) (w 0x192c0198ae08033 0x54406281cb0e6a 0x14c400c87d50286 0x66004800f000a))) (q (q (w 0x140af8d0b1101 0x9429a8018804b 0x3e0028009001e 0x3c00288eb00c1) (w 0x23ac02d87ec8033 0x2334234813c804b 0x660078019000a 0x144447b837f002d)) (q (w 0x14004800f0032 0x392409580968013 0x17743b7891f001f 0x1ef200cc0050012) (w 0x472019c7cd02de 0x18c68c8b110606 0x7fc0e086eb0d02 0x276c0b187790486))))))) (q (q (q (q (q (q (w 0xa5c54f85dd057e 0x2417880050bb6 0xf60b78e008077 0xf415e80dd1181) (w 0xcc55b803b009a 0x138c095806f014a 0x6400280090c6a 0xee00b88b08067)) (q (w 0x2c4418a80bd1961 0xbc4340819519c2 0x247c1cc8e491a32 0x1de437586690ede) (w 0x1f5a01ec0050bba 0x12243f287ef0086 0x79c19d81990172 0xe641108131007a))) (q (q (w 0xbc468c8e4913b6 0x25bc48f82a10076 0x1de43b786eb0cd2 0x2400c80330bba) (w 0x3c0024019800a 0x3c2988170801f 0x247c0048e490046 0x1400c85dd0ede)) (q (w 0x35a403e80968033 0x17743b6893f122a 0x19a406c4023800a 0xce3b7891f0ef2) (w 0xc01ec46f0075 0x11bc3ee403f800a 0x1400182f1045a 0x347c65840038e32)))) (q (q (q (w 0xbc460280f90732 0x1de433486810dd6 0x247c724876d122a 0x32c00285dd0ede) (w 0xc01f87e1017a 0xfc6d280090032 0x17743bc86810006 0xe0048019000a)) (q (w 0x30b2021c4690fbd 0x11e2f382f1064a 0x240028043007a 0x23a01ec0cf0006) (w 0x24002803d0e32 0x10a01ec0030032 0x10e0048003008e 0x10c2ee83110ef1))) (q (q (w 0x241788019000a 0x1e24375821c8087 0x17746dc87790066 0x1fbc02dc2f1000a) (w 0x23c23780171162 0xf402180a5018e 0x2400280190006 0x14dc01688b48007)) (q (w 0x660018469000a 0xa0c1d9816b075d 0xcc3758669127e 0x12843bc876f0eda) (w 0x1406785dd046a 0x11c3ee403d85e2 0x640048003007a 0x36a400787e08033))))) (q (q (q (q (w 0x247c3bc86eb05e2 0x2400285dd0ede 0x14dc002400f8032 0xcc17880408033) (w 0x19a434086eb1aea 0x17743b6893f0ef2 0x102c3964033800a 0xbc45b78a6d079a)) (q (w 0x247c3bc86eb0bce 0x17743b689150ede 0x1f4019403d800a 0x142ee876d127e) (w 0xcc011803c8067 0x17743b6893f00fa 0x1db448a8d69000a 0x2400780050bba))) (q (q (w 0x14046800f8006 0x1401680e28047 0x5c02d88b08067 0x1406380a50066) (w 0x33c019803a807b 0xc0048023007a 0xfc011c005001e 0x22140aa4033801e)) (q (w 0x247c3bc86690dd6 0xbc400285dd0ede 0xc0048019005a 0x247c0048e490046) (w 0xe00285dd0ede 0x5c45882a1119d 0x142ee876f12de 0x3c01180330006)))) (q (q (q (w 0xc1848d288007 0x2600180e8800b 0x18dc18f84d1074d 0x6d4046400f81fe) (w 0x108c22b40198596 0xce69f8ab48047 0xa5c165802314ed 0x83c3a8403d81fe)) (q (w 0x67415a81d703b6 0x35bc0b2403f8006 0x350c2dc8bfb0006 0x10e33987ea8083) (w 0x132023c53500dd 0x3a025c86f0096 0x3ef400b88b11152 0x1774772877680b7))) (q (q (w 0x21944378877090a 0x16e00b82cb00b6 0x1f7202ec0710131 0xb404340618272) (w 0x1be477811680cf 0x80424b8b8705f9 0x27bc4ab87a10006 0xc7c0a58a350682)) (q (w 0x24fc3bc86d90dd6 0x1bc038c5dd0eda 0x17743bc86eb002e 0x16c025802d00ce) (w 0x6fa025c02d0596 0x125c47985590612 0x5ec01688ad0912 0x28840b2405b8006)))))) (q (q (q (q (q (w 0x19e001896f123e 0x16c03dc31f138d 0x23602d84e8810f 0x324464980bf09a9) (w 0x238403385a90b4e 0x13e401381f105c6 0x2f844b7817b11ce 0xc01688ad123e)) (q (w 0x1bac36c891f17be 0x23439d87330882 0x23d401688ad00b6 0x87c47a4027810e) (w 0x23cc45e80878016 0x22b402d80270062 0x172013c003005a 0x1e94129808b0c4e))) (q (q (w 0x5fc0858b8104c6 0x182c146859f0172 0x186430b81df063e 0xc2435f88f50872) (w 0x23cc45e800b0ab2 0x22b424484970062 0x13a402dc003005a 0x21cc16580271022)) (q (w 0x2f7c6d9405d8096 0x247c554826b17c2 0x1ccc22086eb0d02 0x22b402e808b8e76) (w 0x204402d88e7005a 0x12c43982cb004e 0x22f4001808680bb 0x16c02e803111e6)))) (q (q (q (w 0x9c01688ad1022 0x9e02582cb10e6 0xb44568499043d 0x3c400e8c9280b7) (w 0x238418d83150406 0xd045088119023e 0x1b94369867b02b2 0x2ac1f7897b117a)) (q (w 0xa0447982f701ae 0xc473802d115a 0x1f2477e805b11ea 0xb445682cb004e) (w 0x8f200ec04b10e6 0x11b4140805f097e 0x176c0168745115e 0x11b402f40278006))) (q (q (w 0x9e013804b8062 0xb401387f710e9 0xbfc1044027803a 0x1304458405b8006) (w 0xb402b852908da 0x1ac36d405d8006 0x2be40f989191462 0x4bc001818f0fba)) (q (w 0xcc3ee4087805a 0x63c14f80870162 0x176c016874500ba 0x17624b807a8067) (w 0x4402982710215 0x16c05c81250522 0x35c20d87cd161a 0x11b402e88c101fe))))) (q (q (q (q (w 0x125c0bd80570a52 0x3162008c0030066 0xcc2db84970116 0x3343f240538022) (w 0x14c1b9805d8fce 0x4601980010022 0x16ba019c46d0039 0xbd428c83230d52)) (q (w 0x271c6c680bf1dca 0x179c1978bbf0592 0x1f5a029c0030836 0x2194019886706e6) (w 0x74165802d0022 0x10743ee4011804e 0x9e018805e803b 0xa3a019c0030521))) (q (q (w 0xc149407b8006 0x22e0018294810f 0x37a046c00301c9 0xc07340918006) (w 0x266001826c812f 0xc0204ec00305fd 0xc18440a38006 0x2c60018482814f)) (q (w 0x95205ec0030951 0xc26e40bf8006 0x31e00181fa8183 0xb72065c00306c1) (w 0xc29d40cf8006 0x34e001854481a3 0x12ea06cc003044d 0xc17e40dd8006)))) (q (q (q (w 0x38e00186da81bf 0x8a2022c0030089 0xc27940e58006 0x3a6001814081cf) (w 0x187a075c0030b3d 0xc13740ef8006 0x3ce001855281e3 0x1a7a07ac0030cd9)) (q (w 0xc35740fb8006 0x41600186be81fb 0x1b2a081c0030205 0xc05941078006) (w 0x42600187008167 0xd2086c0030545 0xc16340358006 0x45e001822e8227))) (q (q (w 0xa1208dc00305a1 0xc38241278006 0x4ae00185c28253 0xada06dc00301b5) (w 0xc07041318006 0x4ce00185c481c3 0x5ea02bc00300ad 0xc015413d8006)) (q (w 0x50600182ba8057 0x5e20a6c00303f1 0xc1de41558006 0x56600182b482af) (w 0x6ea0afc00302e5 0xc0e941658006 0x5a6001833682cf 0x4ea0b5c003060d)))))))) (q (q (q (q (q (q (q (w 0xc088413b8006 0x7e001801e8223 0x73a005c0030015 0xc11c416d8006) (w 0x206001808082e3 0x56a04ac0030129 0xc0f4415b8006 0x5ce29a88f48007)) (q (w 0x4a4089857b01a9 0x1bac09e80408227 0x17743b7896f0ef2 0x233c18f85591146) (w 0x4429a802d002e 0x1046aa88cc8083 0x440168017119e 0x185c1e9800c8083))) (q (q (w 0x44c05185f50012 0x15641c585d51992 0x228c01888cd1166 0x355427a802d0022) (w 0x5c4678041118a 0x232a004c011005a 0x106008800908da 0x7040eb80630d9d)) (q (w 0x16c4678125063e 0x3fc09e80570a52 0x63c58d868280b7 0x231406b87bf00b6) (w 0x4445180ff0002 0x232c02088b3005a 0x11a4004c0110012 0x247c62380668083)))) (q (q (q (w 0x384085405b8bce 0x1c241bd815080cf 0x1332051c02d002e 0x5c38480a31aaa) (w 0x28e0208009005a 0xb4266847506e1 0xb423a823681af 0x2402080a30c36)) (q (w 0x54c79a8a7681c3 0x16a4133833f1572 0x1c8c36c8b990536 0x1b8c3bf86790e1e) (w 0x106c07f8d91120a 0x2c32089c1930322 0x4a60c881531ec6 0x3fc341831d0225))) (q (q (w 0x3a4c06a4113863a 0x104c3228257024a 0x238408987ea82a3 0x239c45e88f50006) (w 0x35c0168475115a 0x13c5d586828007 0x22b445e88f501fe 0x38423a8003005a)) (q (w 0x2416580410146 0x4423488688007 0x301405a40098006 0x1a043758325067e) (w 0x17743b7891f0ef2 0x106c7aa40418bce 0x24608886710ea 0x26001802d10ca))))) (q (q (q (q (w 0x21dc00b8f6b10e5 0x4401680030012 0x260d485dc8007 0xdc2008c57911e5) (w 0x22f2027c4cd004e 0xec45640a3867a 0x23e04788ca81af 0x17743bc86eb00dd)) (q (w 0x386234808e80df 0x44e45e80171181 0x54c09483791601 0x4a607f841b0062) (w 0x13c41c8efd1615 0xbaa0bbc8bd0836 0x3642d98179832e 0x26401688af1a86))) (q (q (w 0xc0b38159027a 0x23cc0bc80d882f7 0x59c0ac813d0132 0x1bac7a841798006) (w 0x17746dc877901da 0x2e40b382e30132 0xc0bec15902d2 0x1f2c63b802a82ff)) (q (w 0x65c06c80c7119a 0x11ac06782eb158e 0x2642ec817f02f2 0xc0b38159027a) (w 0x16cc0bf417982f6 0x5e402784cd1a86 0x5e609e802d02f6 0x5ee00185d902f9)))) (q (q (q (w 0x228c458878d0039 0x5ec456846b0a52 0xfc093812f005a 0x59c0ac8169027a) (w 0x734080401d8006 0x124c3b7876d123e 0xf6c2ee89db094e 0x22a427c803b0bce)) (q (w 0xb445388a110f2 0x2fa080c003006a 0x2014189896301da 0x228c458878d138e) (w 0x40445684750a52 0x49c097801d1142 0x5a409e802d007e 0xc0b382e302b2))) (q (q (w 0x9fc08f401d82f2 0x276c3bc82430d02 0x59c171813d0bba 0xc0ac81690172) (w 0x2ac3998c58817f 0x2e417188cb0203 0x2fc0bc801d02d2 0x11b4001816702b2)) (q (w 0x1e3c5bb87ea823f 0x31c3e484a500b6 0x56409e82eb032e 0xc0b385d90132) (w 0xa9c0f6815080b7 0x47c235805b11ea 0x2fc00e81790006 0x106c24b8c6a80b7)))))) (q (q (q (q (q (w 0x289a08fc8bd1196 0xc0b382e3092e 0x5ee0bc85e7003a 0x2e40bd83551165) (w 0xbac0cb80c702d2 0x2fc02d811f0b9a 0x56409e8179003a 0x5ee00181670132)) (q (w 0x5ec467832f1181 0x5a405c811f0a52 0x2fc0bc800302b2 0x42a08fc01d00b6) (w 0x5a404c80eb01b6 0x18ca075c00302b2 0x5441448f410bf2 0x59c09e84131e7e))) (q (q (w 0x23d432280030ba6 0xfc07588391576 0x4f401688bd0836 0x5640b480b902ce) (w 0x16c08f81790006 0x47c23a801d017e 0x2c842d38b5c803b 0x22b201fc96f123e)) (q (w 0xb4453801d0a6a 0x16e2368003006a 0x2fe1938afd01bd 0x2fc4408bf30169) (w 0x144c6d48a190492 0x24fc340829708a6 0x25f43bb89750eda 0x16c2ee87790dd6)))) (q (q (q (w 0xc015801d0006 0x12242c08262816b 0x103c04082cf001a 0x9342ce87a50ada) (w 0xc942ac801d0486 0x13e405382330c4e 0x25d45da88268103 0x1b9c374856f0ee6)) (q (w 0xc945cb8a19191e 0x20460087c881d7 0x144c00e832501d6 0x225402d829708a6) (w 0x1fac001803511c2 0x20605a88f31196 0x74023c035008d 0x2d622980810006))) (q (q (w 0x2d4479800b11e9 0xa005c4690102 0x11e00e8453008e 0x14d44448bb50fc9) (w 0x4b44be8ab90d02 0x1de43758bff006a 0x144c00e805b0bba 0x11c001829708a6)) (q (w 0x2a6c5da40478016 0x92412284971572 0x1fac040c4971886 0xa5c2298513003a) (w 0x2254005805b0006 0x2d602388cb008e 0xd1c17a8a9b0955 0x47e24b8737092e))))) (q (q (q (q (w 0x7446580b50fd6 0xc14b84530a26 0x11c44a805b0016 0x2e404a8efc8017) (w 0x2a023c0030132 0xdc2005c46d08d2 0xb426682c50a6a 0x2c001801d006a)) (q (w 0xd40b988e480b7 0x22f204ac01d0006 0xc14b85130082 0x22b2020c01d0016) (w 0x10205ac8a11b4e 0xb400580b510fa 0xb402d80b50642 0x3d0410540418016))) (q (q (w 0x5c00181751c7a 0x76202dc645005a 0x3d0440e80830afe 0xbc258801d0416) (w 0x5c00186450826 0x3ada017c05b005a 0xbc02381330a72 0x5c1b988cb02ee)) (q (w 0x44c07c841b012a 0x2c016804101ae 0x1a045098058805f 0x28f43ca87910936) (w 0x19342f389031146 0x229c45085e31ba6 0x2c01a802d1152 0xc01781310b9a)))) (q (q (q (w 0x2040754041864a 0x22dc2f1864d1166 0xd414b851310fa 0xc09885cd003a) (w 0xbc0058041004e 0x2c02080270642 0xb46324041805e 0x2302023c0030262)) (q (w 0x16600181310a52 0x4c42e68b23119d 0x4c41b985290006 0x11c00580590006) (w 0x1ea017c02f0082 0x1f7a020c0b905c6 0x1f72005c02f0016 0x289a023c02d005e))) (q (q (w 0x26419784970082 0x10601885e70006 0x16604a80170fd5 0x74001821502e1) (w 0x7600580470062 0x232c02dc49700a5 0xa5c00e88e111ce 0x11c0188003006a)) (q (w 0x11c01781c50016 0xbc01680590016 0x193402087e0803b 0x4c42e6802f0bc6) (w 0x2c0238003003a 0xbc29487ee8017 0x2c001801d0262 0x22f409c87de8007))))))) (q (q (q (q (q (q (w 0x184432400b90ce 0x2e0058465115a 0x11943ee887910ad 0x42a00ec2970a26) (w 0xca016c091012e 0x432017c09702aa 0xbc596810b0122 0x22b402281590222)) (q (w 0x2c04c85d9003a 0x19445e401d8006 0xa5c289801d10fa 0x43c086400b8016) (w 0x444017810b0122 0x762ec809902b2 0x2c45184651165 0xce03288b28017))) (q (q (w 0xb2c0a480710fad 0x17743b6893f0296 0x2c2ee8779002a 0xd60908c7e802b) (w 0x13ac1a280930239 0x188c5e186e30cf2 0xd43124041863e 0x1045ec83e307ca)) (q (w 0x1fac18f80f7048e 0x2e5c165849511ce 0x232c10f8873063e 0x56005801510e6) (w 0x36a45e98201017d 0x1bac62c802b1432 0x25d43b6893f0ef2 0xa5c28985dd0eee)))) (q (q (q (w 0x37a01ac0150016 0x8045f9890317a6 0x414060810a808f 0x28640238da880b3) (w 0x1bac09787e1064a 0x17743b6893f0ef2 0x45c0cf898a808f 0x11c7808db901da)) (q (w 0xc14b851302b2 0x2c00a803502e2 0x1fac1d188f2806b 0x11e088815900b2) (w 0x11c3e48baf1801 0x5401a88cb008a 0xca005c0030016 0x2c43e88bd1172))) (q (q (w 0x25c0aa808a8017 0x3ca00ac1090216 0xcb2019c0b901da 0x36c03340358336) (w 0x166236800a808f 0x16402f84730349 0x11b445940598016 0x3a005c0590016)) (q (w 0x3e14b82cb03d6 0x374408a83e30d75 0x2f0c49984eb049e 0xe9c0208201044a) (w 0x239c31b83b9063e 0x10607f82970596 0x2c02085cb001d 0x3246d3802a8083))))) (q (q (q (q (w 0x16540ee405988a6 0x40c00a861700e6 0x183400a405f81b2 0x7742ce85a100e6) (w 0xaa402f8251047e 0x5ac078845306e2 0x36400a406182b2 0x560ac8197033a)) (q (w 0x16341ff848900c1 0x1fac18980f9147e 0xdc400a81590552 0x17a030c00b08a6) (w 0x114202fc0d50bea 0x1dc01684290736 0x17c12881dd00e6 0x70c39884e90912))) (q (q (w 0x540ac816b00c2 0x21cc005845306e2 0x2c020805911e6 0x1d42468bd8802b) (w 0x1f45fe84e909d6 0x24fc4ba81451ad2 0x1db43bb891f122a 0x179c00585dd0ede)) (q (w 0xe6c0594059802a 0x7745b080730b6a 0x26406885fd1532 0xc128819702b2) (w 0x39403d82e3177e 0x17e0ac8099011a 0x14c398824111c1 0x17c456849718b2)))) (q (q (q (w 0x21cc6d681590f92 0x179c327805911ce 0x186c02080150bfa 0x10623980158016) (w 0x176c02084bf0e89 0x2c2298015004e 0x13346d7886480b3 0x114c01380590082)) (q (w 0x16600a80570016 0x17e02c85cb0015 0x219443681ef00a5 0x2292029c5fd10de) (w 0xc46988d100b6 0x4945b08a6680b7 0xb8c04e80c709ca 0x53c1eb40618132))) (q (q (w 0x7741ba825b053a 0xa94073819d073e 0x3ec0af812700ee 0x18406580b100f6) (w 0x1e4c4ba84eb07fe 0x173404c80571206 0x1ea030c0030f76 0xaac0238197018e)) (q (w 0x1eec030831301ce 0x1862e6809900ae 0x125c197803312c5 0x184019c61b0836) (w 0x46d680530b9a 0x10400580570bce 0x5600a805900be 0x1b8c33c84b90f91)))))) (q (q (q (q (q (w 0x188c095842b063e 0x3c07f881111e6 0x23c455f400f852e 0x1066e8803100d2) (w 0x16600185a511e5 0x17e00180c50355 0x924179848f1611 0xc8c18c8ab880c3)) (q (w 0x157c11881f680cb 0x46c0028dcd197a 0x175c0c28273006e 0x2640538087098a) (w 0xd9400640378006 0x142dc85bb0462 0x131401b85610872 0x30fa002c5d7014e))) (q (q (w 0x278402040378bde 0x1af449f877312ea 0x25f437186e70dd2 0x18440180371572) (w 0x225424e806100ca 0x14470403791ce 0xdc3e4808d00be 0x314439800b018a)) (q (w 0x2c007800b00b2 0x14dc0e84005802a 0x22b400a8453099a 0xc0058031000a) (w 0x3c6c09683aa800b 0x25d40a2876d127e 0x1dbc48f85e70eee 0x24fc6b4807d0bba)))) (q (q (q (w 0x2c2ee876d122a 0x16ac37a8500801f 0x58c53b845500d6 0x38ac1f884eb07c2) (w 0x25d44cd80871572 0x17fc34087431426 0x1e4c24682e305d2 0x30b43ca878f0f22)) (q (w 0x24942198903138e 0x22545d785e70d5a 0x172c439809911ce 0x235c6d687c9011a) (w 0x3c35980030bce 0xde00280150016 0x3c45684970085 0x5400280370bce))) (q (q (w 0x2192007c473000b 0x1d146e980cf097e 0xde2ed8453004e 0x173409880330359) (w 0x2c2e5805300b6 0x2c01b85db0002 0x160078005002a 0x2362007c0c910e5)) (q (w 0x5600188d70286 0x38ec00580051b0d 0x29fc01e4033800a 0x3d6a01bc0ff1552) (w 0xcc45180310836 0x11a4002c0050016 0xce00188b50017 0x114c00a847103a1))))) (q (q (q (q (w 0xc00288d90066 0x1060da87e2807b 0x10e0018f1f0065 0x229420d8a150fc5) (w 0x235c00285e708e2 0xc01e80330086 0x3c40cf8c7a8067 0x42c216810f1466)) (q (w 0x564088816b01d2 0xf600180990bb2 0x1445f846f0419 0x10e6aa800b1172) (w 0x2de40318243034d 0xc4c15780ed1c9a 0x5642eb819f0556 0x14dc45b80538132))) (q (q (w 0x10c43380330a62 0x11d445e40438016 0x2e02180050016 0x85c229827b0fad) (w 0x1b442ee876d127e 0x14c43f240438016 0x2c6d3804300a6 0x1b400540438066)) (q (w 0x10c0ac887300b3 0x138c1b1801080b7 0x16202fc453000a 0x2343e440598086) (w 0xd4c17182f700f6 0x17c02c88730132 0x166005804300b6 0x164456841b1881)))) (q (q (q (w 0x2c021805f0bce 0x12019c0330a6e 0xc84018404388de 0x2c3f58043115a) (w 0x1600284750066 0x5400188d30081 0x235c43588db02de 0x2e00280030596)) (q (w 0x2a019c24319e9 0x3d405640418a62 0x1ecc0b2862d001a 0x17440b6801f0c7a) (w 0x23cc47a851109ee 0x1040018005117a 0x35243718d70801b 0x7e18e8d2b167e))) (q (q (w 0x3bc3f587c90562 0x114c1b888f50c7a 0x29fc0714043800a 0x2cfc6a486791462) (w 0x23ca00fc0ff003e 0x104439800d0086 0x2940268019001b 0x199c36b4019800a)) (q (w 0xbd453a4043892e 0x2ad40a9804d8aaa 0xc745d4815d0086 0x35aa021c49701ee) (w 0x10c3f5405985d2 0xe406b88e70596 0x2c006801910e6 0x6445e80e1000a))))))))) (q (q (q (q (q (q (w 0x2ac5224019800a 0x1f2425282f71dfa 0xc32021c00501ae 0x16e00f81930742) (w 0xb2c23788cb0fd6 0x10cc00c804110e6 0x1861b987ea80bf 0x29fc5d08fdf1bed)) (q (w 0x1b5c1ae867f1492 0x4a456889270da6 0xc7407f815d009a 0x35c47382cb009b) (w 0x34439801900be 0x1fac00280410016 0x37433e400b8082 0x5c443400d8216))) (q (q (w 0x7429880148033 0xccc02440158016 0x762e981590132 0x221a006c02d0019) (w 0x32016c003000a 0x584069400d8ba6 0x67415782ab01da 0x174c00e80e5001a)) (q (w 0xbc00a85fd005a 0x56404c851109ee 0x144400c80030016 0x2c200ac003000a) (w 0x14410d815f0112 0x660ce82af0556 0x26401780e5001a 0x3600e85d302b2)))) (q (q (q (w 0xc12016c0d90079 0x5640af8155165a 0x22a017c00511ea 0x40201ec047018e) (w 0x3bf400280e105ee 0x444017803d0f92 0x44c01688f302b2 0x23d400680d7003a)) (q (w 0x144427b800b002a 0xf2016c003000a 0x55c157815f033a 0x742e981590132) (w 0x56404c8018805f 0x5400588f50ba6 0x53406a4019800a 0x504057815f0436))) (q (q (w 0x64643810b007a 0x114c00e80c7005e 0x54005815911ea 0x323200cc005005a) (w 0x3e400c87c91dfa 0x3406b80310fd6 0x13dc005801511ea 0xc002802d0a22)) (q (w 0xdf403f8de68033 0x48c57984591bee 0x225447380f9010a 0x4d438789150836) (w 0xa2c38b868f026e 0x3bf401887c9094a 0xc417b801b0fd6 0x1c0aa803d0f92))))) (q (q (q (q (w 0x35c0ac801d0032 0x2c00a88f5001a 0x14016851109ee 0x1403740078006) (w 0x1fba005c00510ee 0x35c06288f7036a 0x21dc477800b1f7a 0x82005c0050596)) (q (w 0x2c0b78867000a 0x1e401180e2802b 0x1a0408c811d14fe 0x3fc3b689150ef2) (w 0x5c2ee84330596 0x1e43508c828033 0x4745ee8a7f0176 0xb2c07f80190232))) (q (q (w 0x24543bc86810db2 0x21a200cc5dd0eda 0x21bc00b846f07f2 0x5bc0038019001e) (w 0xe4005c00b002a 0x1ec0e48086801f 0x357c2e080c7008e 0x15dc5fb80350342)) (q (w 0x23d445e800711c2 0x3c02180050016 0x15dc047816d11e6 0x1c47085cf0302) (w 0x1400588bd11ea 0x19e4349845e801f 0x1fac00ac01f167e 0x21cc00784330033)))) (q (q (q (w 0x1d1200dc00b0596 0x3c003801b00c2 0x2c6a9801b8016 0xb843dc830e803f) (w 0x6dc0098bab08ba 0x23842e785770c8a 0xdc400d88cb11ea 0x1c00f887308a6)) (q (w 0x14001800b001e 0x3e07f89868017 0x13dc472800d002d 0x1c0298003000a) (w 0x56c47a400d8016 0x34005800511c2 0x2e2398007800e 0x1f72006c0051162))) (q (q (w 0x11b445188a1002a 0xb2c005886508ea 0x1c025800b800e 0x561b987ee8027) (w 0x2c00dc46d1182 0x15c2948005000e 0xc7b4401f800e 0x22cc02687e08043)) (q (w 0x8423a88c5118e 0x2c165800108da 0x3dac0098007003e 0x32005c01f000e) (w 0x3600380570a52 0x14a400280070036 0x4ea009c00700ae 0x176c06380bd01f6)))))) (q (q (q (q (q (w 0x2c00e800700ae 0x233c23a80068037 0x15200ec0050026 0x1efc78082f7007e) (w 0x173404c805708ea 0x41c008801b001a 0x1c2ed800b003a 0x14dc46d40078026)) (q (w 0x2e0018007000a 0x2ae2006c53711e9 0x1645ee8037025a 0xc003804501fe) (w 0x23d400087a88023 0xc00388db0016 0x4473e400b800a 0x39841bb8189031e))) (q (q (w 0x9a42118cc7013e 0x4647158a7f01c6 0x1de434086d90dd6 0x3fc2ee876d122a) (w 0x460018007008a 0x2cd404d88eb0379 0x1bac08c80111c56 0x3fc2ee87790d02)) (q (w 0x460018007008a 0x38ac01289851291 0xb2c0084013800e 0x1c0058045018a) (w 0xc0038ef70006 0xc02240098012 0xb2c00c4011800e 0x11cc439801108e6)))) (q (q (q (w 0x260048e3b0012 0x3adc53f83f101c5 0x460038e2b01f2 0x1db448a812f0186) (w 0x1142ee87790d02 0x24546b48003000e 0x1c02285dd0eda 0x2bec02240198006)) (q (w 0xaa00dc003000e 0x2ec32f86fd0026 0x1f2c4c6801b1b72 0x1ddc4ba876d122a) (w 0x17743bc86811c56 0x2400c8045018a 0x1eaa009c003000e 0x1a043b689150022))) (q (q (w 0x177404d80190ef2 0x4c0018007008a 0x4429b88848023 0x240b88003000e) (w 0x3f44794011800e 0xf945ec401388e6 0x1a54398814709d6 0x33c439189150936)) (q (w 0x11407c8cd708ae 0x108c0508003000e 0x2a7475b8a7f01c6 0x225447380131c56) (w 0x11407c800b08e6 0x4fa00cc003000e 0x13ac0548dd107c2 0x1ba439d8949180a))))) (q (q (q (q (w 0x19e433f8681122a 0x239c00980450032 0x1c0058473112a 0x11cc09787eb0006) (w 0x1fac07c8cb68033 0x643e4849f05ee 0x2c009804508e6 0x240088003000e)) (q (w 0x2623780111c76 0x2194451805b0fb9 0x19040678475053e 0xec458874510f2) (w 0x26002800901ae 0xc0028045011d 0x10cc004400b800e 0x1c00688da8023))) (q (q (w 0x47a006c003000a 0x1c00480310102 0x225447387eb0027 0x3400b88cb0016) (w 0x66234800b8022 0x2384007803317a9 0x225446b88e7009a 0xc0088009002e)) (q (w 0x21cc02781130fd6 0x140048011002e 0x2dc2bb8028801f 0x3c7d786450826) (w 0x3400b88d70032 0xc00880070016 0x233a006c46d0017 0x2400688c1002a)))) (q (q (q (w 0x3344684005800a 0x446988c3116a 0x1c005800d004e 0xb2c29980030012) (w 0x2c0028641019e 0x33c402e4003800e 0x23140518b4b03c2 0x17f42ed80010006)) (q (w 0x33c165800d004e 0x1c00580050c82 0x1f5a000c0110012 0x21bc43488670026) (w 0x3406782cb0002 0x600580050c82 0x84750015 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h44 h47 h52 h58 h59 h64 h79 h100 h108 h120 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),Z2020,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z287,Z4085,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3439⟩,⟨Z524,Z1533,(R Z2566 u58 58),Z3663⟩,⟨Z929,(R u100 Z1797 100),(R u120 Z2842 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1369,Z2346,Z3505⟩,⟨Z618,(R u32 Z1561 32),Z2639,Z3722⟩,⟨Z972,(R u37 Z1875 37),(R u120 (R Z2910 u116 116) 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R (R Z2143 u44 44) u58 58),(R u120 Z3295 120)⟩,⟨⟨Z465,Z4132,Z465,Z465⟩,(R (R Z1445 u76 76) u96 96),Z2372,Z3560⟩,⟨Z722,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3774⟩,⟨(R u52 Z1005 52),(R u37 Z1907 37),(R u121 Z2943 121),Z3953⟩⟩,⟨⟨⟨Z139,Z4051,Z139,Z139⟩,(R u57 Z1239 57),Z2214,Z3328⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,Z1496,(R Z2433 u79 79),Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1734 u36 36),(R u120 Z2794 120),Z3825⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R u108 Z3097 108),(R Z3972 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3997,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u120 Z2045 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4089,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1328,Z2329,Z3449⟩,⟨Z531,Z1545,(R (R Z2589 u116 116) u122 122),Z3670⟩,⟨Z936,(R u100 Z1801 100),(R u120 Z2887 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),(R u121 Z2100 121),Z3245⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1388,Z2351,Z3519⟩,⟨(R Z643 u5 5),Z1571,(R Z2643 u116 116),Z3746⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),(R u108 Z2154 108),Z3302⟩,⟨⟨(R u12 Z472 12),Z4136,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u21 Z1455 21),Z2377,Z3566⟩,⟨(R (R Z747 u16 16) u47 47),Z1659,(R u101 (R u85 Z2736 85) 101),Z3794⟩,⟨Z1017,(R u37 Z1911 37),(R u121 Z3027 121),Z3958⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4056,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1251 57),(R u108 (R u100 Z2254 100) 108),Z3339⟩,⟨⟨(R Z507 u76 76),Z4157,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u32 Z1504 32),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3618⟩,⟨Z897,(R u100 Z1752 100),Z2799,Z3840⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),(R u57 Z3111 57),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4001,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u120 Z2051 120),(R Z3205 u122 122)⟩,⟨⟨Z365,Z4093,Z365,Z365⟩,(R Z1338 u122 122),Z2335,Z3460⟩,⟨Z558,(R Z1550 u96 96),Z2594,Z3708⟩,⟨Z954,(R u100 Z1845 100),(R u120 Z2894 120),Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1145 21),Z2112,Z3259⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1392,Z2359,Z3525⟩,⟨Z678,Z1592,(R u52 Z2649 52),Z3758⟩,⟨Z989,(R u101 Z1894 101),(R u121 Z2935 121),Z3943⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1215 120),(R Z2168 u122 122),Z3317⟩,⟨⟨Z476,Z4141,Z476,Z476⟩,(R u85 Z1478 85),Z2413,Z3572⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),Z2753,Z3810⟩,⟨Z1027,(R u101 Z1934 101),(R u121 Z3037 121),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4060,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1271 121),(R u108 Z2261 108),Z3385⟩,⟨⟨(R u12 Z515 12),Z4161,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u32 Z1513 32),(R u57 Z2490 57),Z3635⟩,⟨Z906,Z1757,Z2824,Z3860⟩,⟨(R u85 Z1065 85),(R u101 Z1986 101),(R u121 Z3132 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),Z2064,(R Z3210 u122 122)⟩,⟨⟨Z402,Z4099,Z402,Z402⟩,(R (R Z1363 u28 28) u59 59),Z2342,Z3489⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u32 Z1557 32),Z2606,Z3716⟩,⟨Z968,(R u108 (R u100 Z1855 100) 108),(R u120 (R Z2906 u116 116) 120),Z3902⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R u85 Z1159 85),(R Z2139 u44 44),Z3263⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1429,Z2367,Z3547⟩,⟨Z708,(R (R Z1603 u79 79) u96 96),(R (R u52 (R Z2668 u36 36) 52) u56 56),Z3763⟩,⟨Z995,(R u101 Z1901 101),(R u121 Z2939 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨Z484,Z4146,Z484,Z484⟩,(R u85 Z1487 85),Z2425,Z3579⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 Z2790 120),Z3820⟩,⟨(R Z1038 u116 116),(R u101 Z1939 101),(R u121 Z3041 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4081,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1282,Z2276,Z3432⟩,⟨(R u12 Z519 12),Z1518,Z2541,Z3647⟩,⟨Z923,Z1782,(R u120 Z2838 120),Z3864⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u121 Z3144 121),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1079 21),Z2026,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2307 101),Z3445⟩,⟨Z528,Z1536,Z2574,Z3665⟩,⟨Z930,(R u100 Z1798 100),Z2849,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1132 21),(R u57 Z2080 57),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4115,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1372,Z2347,Z3510⟩,⟨Z619,(R u32 Z1562 32),Z2640,Z3724⟩,⟨Z979,(R u37 Z1878 37),(R u120 (R Z2911 u116 116) 120),Z3911⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4032,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R u108 Z2144 108),Z3296⟩,⟨⟨Z469,Z4133,Z469,Z469⟩,(R (R Z1446 u76 76) u96 96),Z2373,Z3561⟩,⟨Z723,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3776⟩,⟨(R u52 Z1008 52),(R u37 Z1908 37),(R u121 Z2944 121),Z3954⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,(R u57 Z1242 57),Z2222,Z3331⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,Z1500,Z2435,Z3614⟩,⟨Z883,(R Z1735 u36 36),(R u120 Z2795 120),Z3830⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R (R Z3100 u116 116) u122 122),(R Z3973 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u120 Z2047 120),Z3188⟩,⟨⟨Z332,Z4090,Z332,Z332⟩,Z1331,Z2330,Z3454⟩,⟨Z532,Z1546,(R (R Z2591 u116 116) u122 122),Z3680⟩,⟨Z941,Z1808,(R u120 Z2888 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4017,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3246⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1389,Z2353,Z3521⟩,⟨Z650,Z1572,(R Z2644 u116 116),Z3747⟩,⟨Z984,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1196 32),(R u108 Z2156 108),(R u120 Z3304 120)⟩,⟨⟨(R u12 Z473 12),Z4138,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1456 21),Z2379,Z3568⟩,⟨(R (R Z748 u16 16) u47 47),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3795⟩,⟨Z1020,(R u37 Z1912 37),(R u121 Z3028 121),Z3959⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4057,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1256,(R u108 Z2255 108),Z3341⟩,⟨⟨(R Z509 u76 76),Z4158,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1507,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3619⟩,⟨Z898,(R u100 Z1753 100),Z2804,Z3854⟩,⟨(R u85 Z1061 85),(R u37 Z1974 37),(R u57 Z3112 57),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2054 100) 120),(R Z3206 u122 122)⟩,⟨⟨Z372,Z4094,Z372,Z372⟩,(R Z1339 u122 122),Z2339,Z3465⟩,⟨(R (R Z560 u76 76) u79 79),Z1553,(R u52 Z2600 52),Z3710⟩,⟨Z956,(R u108 (R u100 Z1846 100) 108),(R u120 Z2899 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1154,Z2117,Z3260⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1393,Z2361,Z3540⟩,⟨Z690,Z1597,(R u52 Z2651 52),Z3759⟩,⟨Z990,(R u101 Z1895 101),(R u121 Z2936 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1218 120),Z2170,Z3318⟩,⟨⟨Z477,Z4142,Z477,Z477⟩,(R u85 Z1481 85),Z2414,Z3574⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),Z2770,Z3813⟩,⟨Z1029,(R u101 Z1936 101),(R u121 Z3038 121),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4062,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1274 121),(R u108 (R u100 Z2263 100) 108),Z3388⟩,⟨⟨(R u12 Z516 12),Z4165,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u32 Z1514 32),Z2511,Z3639⟩,⟨Z920,Z1758,Z2826,Z3861⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z3137 121),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,Z1128,(R u57 Z2067 57),Z3211⟩,⟨⟨Z404,Z4100,Z404,Z404⟩,(R (R Z1364 u28 28) u59 59),Z2343,Z3491⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1558 32),Z2613,Z3718⟩,⟨Z969,(R u108 (R u100 Z1859 100) 108),(R u120 (R Z2907 u116 116) 120),Z3907⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4027,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1166 85),(R (R Z2140 u44 44) u58 58),Z3291⟩,⟨⟨(R u12 Z460 12),Z4128,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1435,Z2369,Z3551⟩,⟨Z718,(R (R Z1604 u79 79) u96 96),(R (R u52 (R Z2670 u36 36) 52) u56 56),Z3764⟩,⟨(R u52 Z999 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1227 120),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3323⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R u85 Z1488 85),Z2429,Z3602⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R u120 Z2791 120),Z3821⟩,⟨(R Z1039 u116 116),(R u101 Z1940 101),Z3052,(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4082,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1288,(R u37 Z2281 37),Z3433⟩,⟨(R u12 Z520 12),Z1519,(R u52 Z2553 52),Z3649⟩,⟨Z924,Z1783,(R u120 Z2839 120),Z3866⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u121 Z3150 121),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3995,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4087,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1325,(R u101 Z2313 101),Z3446⟩,⟨Z529,Z1543,Z2586,Z3666⟩,⟨Z932,(R u100 Z1799 100),Z2850,Z3876⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4116,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,Z2348,Z3515⟩,⟨Z622,(R u32 Z1563 32),(R Z2641 u116 116),Z3735⟩,⟨Z980,(R u37 Z1879 37),(R u57 Z2923 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1187 32),(R u108 Z2147 108),(R u120 Z3298 120)⟩,⟨⟨(R u12 Z470 12),Z4134,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1449 21),Z2374,Z3563⟩,⟨(R Z745 u16 16),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨(R Z1010 u28 28),(R u37 Z1909 37),(R (R u121 Z2945 121) u122 122),Z3955⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4054,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1245 57),(R u108 (R u100 Z2251 100) 108),Z3333⟩,⟨⟨Z504,Z4153,Z504,Z504⟩,(R u32 Z1501 32),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3615⟩,⟨Z894,(R u100 Z1749 100),Z2796,Z3833⟩,⟨(R u21 Z1052 21),(R u37 Z1962 37),Z3105,(R Z3974 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u120 (R u100 Z2049 100) 120),Z3199⟩,⟨⟨Z359,Z4091,Z359,Z359⟩,(R Z1336 u122 122),Z2332,Z3456⟩,⟨Z538,(R Z1547 u96 96),(R Z2592 u122 122),Z3689⟩,⟨Z944,Z1811,(R u120 Z2889 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3257⟩,⟨⟨(R u65 Z441 65),Z4121,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1390,Z2354,Z3522⟩,⟨(R (R Z670 u69 69) u79 79),Z1573,(R Z2645 u116 116),Z3749⟩,⟨Z985,(R u101 Z1890 101),(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4039,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1199 32),(R u108 Z2158 108),(R u120 Z3307 120)⟩,⟨⟨(R u12 Z474 12),Z4139,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u21 Z1458 21),Z2409,Z3569⟩,⟨(R (R Z749 u16 16) u47 47),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3799⟩,⟨Z1023,(R u37 Z1913 37),(R u121 Z3029 121),Z3960⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4058,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1265 121),(R u108 (R u100 Z2257 100) 108),Z3351⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u32 Z1511 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z901,(R u100 Z1754 100),Z2806,Z3858⟩,⟨(R u85 Z1062 85),(R Z1983 u47 47),(R u57 Z3117 57),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),(R Z3207 u122 122)⟩,⟨⟨Z391,Z4097,Z391,Z391⟩,(R Z1340 u122 122),Z2340,Z3467⟩,⟨(R u12 Z567 12),(R u32 Z1554 32),(R u52 Z2601 52),Z3713⟩,⟨Z959,(R u108 (R u100 Z1849 100) 108),(R u120 Z2900 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2135,Z3261⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1422,Z2362,Z3545⟩,⟨(R Z694 u16 16),(R (R Z1600 u79 79) u96 96),(R u52 Z2656 52),Z3760⟩,⟨Z992,(R u101 Z1896 101),(R u121 Z2937 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3319⟩,⟨⟨Z478,Z4143,Z478,Z478⟩,(R u85 Z1482 85),Z2416,Z3575⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2771,Z3816⟩,⟨Z1036,(R u101 Z1937 101),(R u121 Z3039 121),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4063,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1277 121),(R u108 (R u100 Z2266 100) 108),Z3417⟩,⟨⟨(R u12 Z517 12),Z4166,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u32 Z1515 32),(R u121 Z2516 121),Z3641⟩,⟨Z921,Z1763,(R Z2829 u56 56),Z3862⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R u121 Z3138 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R u57 Z2070 57),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z406,Z4101,Z406,Z406⟩,(R (R Z1365 u28 28) u59 59),Z2344,Z3495⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1559 32),(R Z2620 u59 59),Z3719⟩,⟨Z970,(R u108 (R u100 Z1862 100) 108),(R u120 (R Z2908 u116 116) 120),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),(R u120 Z3292 120)⟩,⟨⟨(R u12 Z462 12),Z4130,(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1441 u76 76) u96 96),Z2370,Z3557⟩,⟨Z719,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R u52 (R Z2672 u36 36) 52) u56 56),Z3767⟩,⟨Z1001,Z1905,(R u121 Z2941 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1229 u96 96),(R u108 Z2201 108),Z3325⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,(R u85 Z1490 85),(R Z2430 u79 79),Z3610⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,(R u120 Z2792 120),Z3823⟩,⟨(R Z1040 u116 116),Z1957,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z261,Z4083,Z261,Z261⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2285 37),Z3434⟩,⟨(R u12 Z521 12),Z1525,(R u52 Z2557 52),Z3651⟩,⟨Z925,Z1785,(R u120 Z2840 120),Z3868⟩,⟨Z1076,Z2009,Z3158,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3996,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u120 (R u100 Z2043 100) 120),(R Z3183 u58 58)⟩,⟨⟨(R Z297 u69 69),Z4088,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1326,(R u101 Z2320 101),Z3447⟩,⟨Z530,Z1544,(R (R Z2588 u116 116) u122 122),Z3668⟩,⟨Z934,(R u100 Z1800 100),Z2858,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1384,Z2349,Z3517⟩,⟨(R Z639 u5 5),Z1569,(R Z2642 u116 116),Z3742⟩,⟨Z982,(R u37 Z1885 37),(R u57 Z2924 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4034,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1190 32),Z2150,(R u120 Z3301 120)⟩,⟨⟨(R u12 Z471 12),Z4135,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1452 21),Z2375,Z3564⟩,⟨(R (R Z746 u16 16) u47 47),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨Z1016,(R u37 Z1910 37),(R u121 Z3026 121),Z3956⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1248 57),(R u108 Z2252 108),Z3337⟩,⟨⟨Z505,Z4156,Z505,Z505⟩,(R u32 Z1503 32),(R (R (R Z2457 u16 16) u44 44) u47 47),Z3616⟩,⟨Z896,(R u100 Z1750 100),Z2797,Z3835⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u57 Z3106 57),(R Z3975 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),(R u100 Z2050 100),Z3204⟩,⟨⟨Z360,Z4092,Z360,Z360⟩,(R Z1337 u122 122),Z2333,Z3458⟩,⟨Z554,(R Z1548 u96 96),(R (R Z2593 u116 116) u122 122),Z3707⟩,⟨Z945,Z1817,(R u120 Z2893 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3258⟩,⟨⟨(R u65 Z443 65),Z4122,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1391,Z2358,Z3524⟩,⟨Z671,Z1579,Z2646,Z3756⟩,⟨Z988,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3942⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1205 u56 56),Z2161,(R Z3313 u96 96)⟩,⟨⟨(R u12 Z475 12),Z4140,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u85 Z1475 85),Z2411,Z3570⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3800⟩,⟨Z1026,(R u101 Z1933 101),(R u121 Z3036 121),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4059,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1268 121),(R u108 (R u100 Z2260 100) 108),Z3384⟩,⟨⟨(R u12 Z513 12),Z4160,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u32 Z1512 32),Z2488,Z3632⟩,⟨Z903,Z1755,Z2823,Z3859⟩,⟨(R u85 Z1064 85),(R u101 Z1985 101),(R u57 Z3118 57),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u120 Z2057 120),(R Z3209 u122 122)⟩,⟨⟨Z396,Z4098,Z396,Z396⟩,Z1341,Z2341,Z3488⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u32 Z1556 32),(R u52 Z2604 52),Z3715⟩,⟨Z967,(R u108 (R u100 Z1853 100) 108),(R u120 Z2901 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),Z3262⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,Z1424,Z2365,Z3546⟩,⟨(R Z697 u16 16),(R (R Z1602 u79 79) u96 96),(R u52 Z2662 52),Z3762⟩,⟨(R u52 Z993 52),(R u101 Z1898 101),(R u121 Z2938 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4044,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u120 Z1221 120),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3321⟩,⟨⟨Z479,Z4145,Z479,Z479⟩,(R u85 Z1484 85),Z2420,Z3578⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2776 u56 56),Z3817⟩,⟨(R Z1037 u116 116),(R u101 Z1938 101),(R u121 Z3040 121),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4064,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1280 121),(R u108 (R Z2272 u76 76) 108),Z3427⟩,⟨⟨(R u12 Z518 12),Z4167,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u32 Z1516 32),Z2537,Z3645⟩,⟨Z922,Z1765,(R u120 Z2837 120),Z3863⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),(R u121 Z3143 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4102,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u28 28) u59 59),Z2345,Z3500⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1560 32),Z2636,Z3721⟩,⟨Z971,(R (R u100 Z1867 100) u116 116),(R u120 Z2909 120),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R Z2142 u58 58),Z3293⟩,⟨⟨(R u12 Z463 12),Z4131,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1443 u76 76) u96 96),Z2371,Z3559⟩,⟨Z721,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2700,Z3769⟩,⟨(R u52 Z1002 52),(R u37 Z1906 37),(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R u108 Z2205 108),Z3327⟩,⟨⟨Z495,Z4149,Z495,Z495⟩,(R u85 Z1493 85),(R Z2431 u79 79),Z3612⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R u120 Z2793 120),Z3824⟩,⟨(R Z1041 u116 116),Z1958,(R u108 Z3088 108),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z262,Z4084,Z262,Z262⟩,(R (R Z1311 u28 28) u58 58),(R Z2299 u47 47),Z3437⟩,⟨(R u12 Z522 12),Z1532,Z2560,Z3661⟩,⟨Z927,(R Z1788 u36 36),(R u120 Z2841 120),Z3873⟩,⟨(R u21 Z1077 21),Z2011,Z3178,Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
