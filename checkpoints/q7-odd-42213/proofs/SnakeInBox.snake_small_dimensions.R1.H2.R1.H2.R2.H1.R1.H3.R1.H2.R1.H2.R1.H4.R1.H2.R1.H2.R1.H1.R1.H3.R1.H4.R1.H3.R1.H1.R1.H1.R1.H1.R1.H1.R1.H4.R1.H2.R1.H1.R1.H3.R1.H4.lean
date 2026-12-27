import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2744733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925283) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 7315628109) (lf 139104127590573)) (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 3288702993) (lf 14295916741) (lf 16980598971)) (node (lf 14429642899) (lf 1548349) (lf 139103053717661) (lf 3178789)) (node (lf 1351717) (lf 1859779) (lf 486445941139456036) (lf 3211631))) (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 7449862223) (lf 140203773255855)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 1108007568553853078) (lf 1153060609606779068)) (node (lf 14698127515) (lf 68723570745373) (lf 12913288357932669026382) (lf 3227955)) (node (lf 125906229469349) (lf 1630279) (lf 495453140528414790) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 117659958689846) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 6510223437) (lf 1007699)) (node (lf 1728659) (lf 34638307680295) (lf 53332555817045) (lf 9445881518900173848766)) (node (lf 14966841505) (lf 4228309039) (lf 17114587351) (lf 3342661)) (node (lf 88859811120685952352403462) (lf 13356277897) (lf 860263) (lf 13087506460))) (node (node (node (lf 22541129293829) (lf 15435874371) (lf 22541129293829) (lf 22541129293829)) (lf 16040468655) (lf 5704933395) (lf 1126035161941164210)) (node (lf 954862087519223940) (lf 9076653868811560468630) (lf 105180088500219139439820828) (lf 3350935)) (node (lf 1319057) (lf 4228259873) (lf 1153045214564942032) (lf 3244381)) (node (lf 468400752277372964) (lf 1695949) (lf 1007723) (lf 548899)))) (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 385069) (lf 14832738501) (lf 1135037413930401964)) (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 3288670225) (lf 52232641470535) (lf 68727732019293)) (node (lf 14429905047) (lf 33539064504349) (lf 9298167940976811344028) (lf 3162407)) (node (lf 55528894308389) (lf 11953868503918561476612) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 9463472261) (lf 116560312827956) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 16040730831) (lf 7449976913)) (node (node (lf 114910844690577) (lf 15772467302) (lf 114910844690577) (lf 114910844690577)) (lf 12550856883) (lf 6241869907) (lf 69827243532351)) (node (lf 1286173) (lf 139100906021021) (lf 15101321435) (lf 3277117)) (node (lf 6641602578041397330052) (lf 12027664488512300269574) (lf 495452590436827174) (lf 123154966773776))) (node (node (node (lf 4765048839) (lf 12214689846) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 679987)) (node (lf 1286291) (lf 34088551858214) (lf 51133398294557) (lf 17249059040)) (node (lf 999903581619568782) (lf 69823216672815) (lf 53332690051153) (lf 3293511)) (node (lf 100616656707719) (lf 127557309087940) (lf 7047258153) (lf 125354795368476))) (node (node (node (lf 9731907719) (lf 1925315) (lf 9731907719) (lf 9731907719)) (lf 12819226767) (lf 14698586323) (lf 16577781975)) (node (lf 1252030384766599174) (lf 12416622761) (lf 139103322218715) (lf 3326221)) (node (lf 15100813469) (lf 4161241120) (lf 1153045214564843680) (lf 3162463)) (node (lf 97318121824421) (lf 1695939) (lf 2056427) (lf 14227767331)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 15906480269) (lf 7449927727)) (node (node (lf 1216014781417381894) (lf 125359358771296) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 97318457409704) (lf 47834259308566) (lf 68727664902204)) (node (lf 1515681) (lf 4094074909) (lf 53332690034775) (lf 3309863)) (node (lf 55528894275589) (lf 13758931077) (lf 1062977070777794724) (lf 3277179))) (node (node (node (lf 1155205) (lf 126455917625396) (lf 1155205) (lf 1155205)) (lf 7315234853) (lf 13893165199) (lf 7315726385)) (node (node (lf 7674638256168252850316) (lf 16913358972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 414348759850500108) (lf 139100905906333) (lf 140202833862863) (lf 3277119)) (node (lf 56628003282983) (lf 13893165191) (lf 8781695141208057757862) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 15101206733) (lf 2023635)) (node (lf 1286277) (lf 105015642841239) (lf 53332555767837) (lf 3195139)) (node (lf 2214830097) (lf 17114325179) (lf 53332622934096) (lf 3244363)) (node (lf 127005875364007) (lf 127557309087880) (lf 128108608659625) (lf 138548935098396))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (lf 3288719401) (lf 14698569875) (lf 8523849851)) (node (lf 14429642899) (lf 8254890043) (lf 139103053766813) (lf 3293463)) (node (lf 303139) (lf 1597507) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 128105521160359) (lf 1925339) (lf 7315693613) (lf 15033720928)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 6376005711) (lf 69826438291503)) (node (node (lf 13892722831) (lf 138553498501216) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 1108007568553951430) (lf 141304224768237)) (node (lf 1270064576834273307) (lf 8389107741) (lf 69825498701903) (lf 3244331)) (node (lf 99517413531813) (lf 125908377247941) (lf 57731273252903) (lf 10939924496))) (node (node (node (lf 1613957) (lf 139650057355316) (lf 1613957) (lf 1613957)) (lf 11879686285) (lf 1712209) (lf 60480387940400)) (node (lf 3422740499) (lf 3557179428) (lf 14967070875) (lf 9445881521099734106334)) (node (lf 14832345229) (lf 1135011022027194524) (lf 14967070935) (lf 3195205)) (node (lf 56628540203047) (lf 118211393151111) (lf 1908841) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 1008921229322190992) (lf 2056371)) (node (lf 1745029) (lf 9076653869361651925158) (lf 68725718556749) (lf 3260675)) (node (lf 1297089471455658000) (lf 17114325167) (lf 123710025212065) (lf 3178833)) (node (lf 8486322024707295297670) (lf 745551) (lf 1925227) (lf 12080021539))) (node (node (node (lf 1122437) (lf 126458065109076) (lf 1122437) (lf 1122437)) (lf 3288719377) (lf 6174711890) (lf 8523833403)) (node (lf 12282159239) (lf 12819341499) (lf 139103322218701) (lf 3326235)) (node (lf 1351843) (lf 811075) (lf 55531981545509) (lf 3342691)) (node (lf 128105521225897) (lf 6241787981) (lf 68726792429645) (lf 15436374118))))) (node (node (node (node (node (lf 155653) (lf 16912769148) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 14027432133) (lf 130307497500845)) (node (node (lf 1384585) (lf 123159664394326) (lf 1384585) (lf 1384585)) (lf 401453) (lf 14832804037) (lf 17114816731)) (node (lf 118209782145171) (lf 4094124085) (lf 139103053652125) (lf 3227941)) (node (lf 29140078370853) (lf 1613893) (lf 468429893160960036) (lf 3285391))) (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 6375989263) (lf 1144045712696983758)) (node (node (lf 26940249612297) (lf 138553766936676) (lf 26940249612297) (lf 26940249612297)) (lf 92484965266054652776169490) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (lf 14698111123) (lf 95509714816837451367415836) (lf 12913288357382577635406) (lf 3277107)) (node (lf 125905424130181) (lf 56630687948871) (lf 495453140528414758) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 123157516910646) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 53331750395921) (lf 1007667)) (node (lf 12013723795) (lf 34638307680279) (lf 68725987057755) (lf 9408965512754617893054)) (node (lf 855771900466610318) (lf 8523341879) (lf 17114587343) (lf 3162439)) (node (lf 100617059377319) (lf 15638077639) (lf 7047274537) (lf 116558702215196))) (node (node (node (lf 1188959098322862084) (lf 15436636262) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12819226791) (lf 6107619411) (lf 17114783975)) (node (lf 1237015) (lf 101717107974313) (lf 105181121531399715726917660) (lf 3178761)) (node (lf 1843361) (lf 4094042145) (lf 1013431976714698912) (lf 3277149)) (node (lf 468396903785332744) (lf 1679555) (lf 1941739) (lf 1597475)))) (node (node (node (node (lf 9518817198302440767492) (lf 100066832859176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 15906480325) (lf 1957999)) (node (node (lf 95118293082253) (lf 15772336214) (lf 95118293082253) (lf 95118293082253)) (lf 401425) (lf 52232641372183) (lf 68727731888189)) (node (lf 118209782145159) (lf 68723570860085) (lf 9298167940976811278492) (lf 3211559)) (node (lf 55528088969221) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 3162491))) (node (node (node (lf 1122437) (lf 117659824472116) (lf 1122437) (lf 1122437)) (lf 4094042157) (lf 14027448463) (lf 7449976881)) (node (node (lf 6493974569610265067656) (lf 138553901154406) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 8255152219) (lf 69826438225983)) (node (lf 33537319477275) (lf 103915996946589) (lf 123710025162959) (lf 3309885)) (node (lf 8412526040113556504708) (lf 12027736546106338197510) (lf 131407143297191) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 15772074038) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 15101206735) (lf 67076786634802)) (node (lf 1482899) (lf 34088551858198) (lf 68725718605853) (lf 17249042656)) (node (lf 999903581619536014) (lf 11732696719070832541742) (lf 53332690051105) (lf 3342663)) (node (lf 127005875314855) (lf 114362498449544) (lf 7047258153) (lf 126454307012636))) (node (node (node (lf 11342520455) (lf 16912449603) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 14295916691) (lf 16577781943)) (node (lf 1252047976952643590) (lf 101717040857256) (lf 123709890977949) (lf 3211535)) (node (lf 123705863938193) (lf 34088887386144) (lf 1153045214430625952) (lf 3211615)) (node (lf 101716705222823) (lf 1794255) (lf 1941613) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 8707854109071898083468) (lf 8523735119)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 97318457409680) (lf 51682885550102) (lf 68727664771132)) (node (lf 1515657) (lf 8389107765) (lf 69825498701915) (lf 3326247)) (node (lf 88253503491431971867082756) (lf 15369674949) (lf 1892455) (lf 3309947))) (node (node (node (lf 11074117765) (lf 12080472116) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 16040845519) (lf 7315529777)) (node (node (lf 7674638256168252850312) (lf 17046683755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661834789) (lf 14967087323) (lf 69826371108926)) (node (lf 10537361549) (lf 851282596235411612) (lf 15101321423) (lf 3326271)) (node (lf 30239321546759) (lf 15503909063) (lf 9076843046387410583718) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 14027432081) (lf 2023603)) (node (lf 1482909) (lf 100617327796375) (lf 68725987057741) (lf 3219847)) (node (lf 53328528777233) (lf 12819292335) (lf 53332622934048) (lf 3260747)) (node (lf 127005875298439) (lf 127557309071496) (lf 15638257833) (lf 139648446742556))) (node (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 8043744303020015894674) (lf 8389615707)) (node (lf 1237127) (lf 4228341811) (lf 123709890928845) (lf 3326231)) (node (lf 319523) (lf 565315) (lf 15504023779) (lf 3162467)) (node (lf 101716705222821) (lf 1053962173398220994) (lf 8389501005) (lf 15301640227)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 7449747535) (lf 110621361574202983892762670)) (node (node (lf 11745222791) (lf 139653010145376) (lf 11745222791) (lf 11745222791)) (lf 3557187603) (lf 999917328870719638) (lf 141304224653533)) (node (lf 1270064576834265106) (lf 33538661785629) (lf 69825364451415) (lf 3260715)) (node (lf 95119098552453) (lf 125907840311429) (lf 61029808365639) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 15906250925) (lf 6510223439) (lf 60480119504944)) (node (lf 369322658980085779) (lf 4026966052) (lf 14698569883) (lf 9445881521099734106302)) (node (lf 8117414157133615939724) (lf 1564735) (lf 17114587355) (lf 3227973)) (node (lf 56628540137479) (lf 127008023044231) (lf 7047274597) (lf 98966515908636))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4058562945784431820814) (lf 1728595) (lf 1859795)) (node (lf 1745077) (lf 9076653869361651925142) (lf 51132995575837) (lf 3293443)) (node (lf 1319069) (lf 1144019321196298414) (lf 141302345490593) (lf 3211601)) (node (lf 1384489) (lf 876623) (lf 893035) (lf 12080930868))) (node (node (node (lf 11342520453) (lf 14227955796) (lf 11342520453) (lf 11342520453)) (lf 3288703017) (lf 5704925252) (lf 114248139091603012690067514)) (node (lf 14429642887) (lf 12819325083) (lf 123709890863261) (lf 3211553)) (node (lf 1368227) (lf 1614019) (lf 57731139018789) (lf 3178861)) (node (lf 128104984289417) (lf 7315529805) (lf 68726792429613) (lf 876579))))) (node (node (node (node (node (lf 155655) (lf 17046683683) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 14832771277) (lf 139104127393965)) (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670225) (lf 120960574963908) (lf 17114816699)) (node (lf 12282159239) (lf 4094124061) (lf 9298167940976811344076) (lf 3309861)) (node (lf 55528357437477) (lf 55531042086981) (lf 486445941139210276) (lf 3309935))) (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 14027448519) (lf 1076488969238724782)) (node (node (lf 44532435656713) (lf 139653278580836) (lf 44532435656713) (lf 44532435656713)) (lf 12282405043) (lf 1794139) (lf 1153060608667254972)) (node (lf 14698373275) (lf 103916399665309) (lf 123710025195735) (lf 3309875)) (node (lf 125906229502117) (lf 56630151012359) (lf 468430992672604198) (lf 116557896908816))) (node (node (node (lf 2617434119) (lf 125356540198966) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 5436448785) (lf 811091)) (node (lf 12013756563) (lf 30239992635415) (lf 53332555816989) (lf 141304359002337)) (node (lf 999887088542466190) (lf 8523341871) (lf 9371954918371161194702) (lf 3211591)) (node (lf 96218610196615) (lf 15637995657) (lf 7047274537) (lf 117658213859356))) (node (node (node (lf 9731907719) (lf 876611) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 5839151123) (lf 17114783959)) (node (lf 47832446984211) (lf 12416639157) (lf 105181121517887267174711324) (lf 3293449)) (node (lf 15100813457) (lf 34088887386144) (lf 1153045214564941984) (lf 3293533)) (node (lf 468400752277372936) (lf 1794253) (lf 1958123) (lf 1335363)))) (node (node (node (node (lf 1106053) (lf 11274838056) (lf 1106053) (lf 1106053)) (lf 483375) (lf 15906611405) (lf 8523735143)) (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 51682885648454) (lf 68726792364093)) (node (lf 1319063) (lf 68723570860061) (lf 9298167940976408625308) (lf 3227943)) (node (lf 29140078338053) (lf 14295867589) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 14966972615) (lf 7449944145)) (node (node (lf 7674566190327676371080) (lf 139653412798566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 6376087635) (lf 69827176546398)) (node (lf 51131384569883) (lf 139100905971885) (lf 140202833862871) (lf 3326269)) (node (lf 1368103) (lf 14430101703) (lf 9076870068535266394310) (lf 126453501706256))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 14027448465) (lf 2056439)) (node (lf 1745043) (lf 30239925518358) (lf 53332555767885) (lf 3162371)) (node (lf 999903581216882830) (lf 12819325111) (lf 53332689952801) (lf 3162443)) (node (lf 127004935774343) (lf 1044949476048404616) (lf 860201) (lf 10469859356))) (node (node (node (lf 1122439) (lf 16913031292) (lf 1122439) (lf 1122439)) (lf 16040452239) (lf 14698602707) (lf 16577650871)) (node (lf 1237139) (lf 4228358203) (lf 139103053766869) (lf 3211543)) (node (lf 15100813457) (lf 4161142816) (lf 1859683) (lf 3293535)) (node (lf 97318121824393) (lf 1925327) (lf 8389501029) (lf 14362632278)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 1695823) (lf 8523735087)) (node (node (lf 113809185431687) (lf 15033262176) (lf 113809185431687) (lf 113809185431687)) (lf 1466419) (lf 122609976631495) (lf 563017030879117372)) (node (lf 101165808402568) (lf 4094009373) (lf 53332690001999) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 14295801989) (lf 61029942616135) (lf 3342715))) (node (node (node (lf 13221601413) (lf 15772057652) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 16040714383) (lf 60480388137040)) (node (node (lf 7674638256168252833928) (lf 17047576702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988906012708) (lf 14832853203) (lf 141304358887647)) (node (lf 12684861595) (lf 1135011022429913244) (lf 17114603743) (lf 3350935)) (node (lf 56628540153895) (lf 14430036103) (lf 9076870068535266164902) (lf 10469269532))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 123709085556881) (lf 2056419)) (node (lf 1745053) (lf 105015642742935) (lf 53332555702301) (lf 3227907)) (node (lf 6509830173) (lf 140200551833775) (lf 53332622835744) (lf 3293515)) (node (lf 6715398561535624495238) (lf 647245) (lf 15638241449) (lf 11274616867))) (node (node (node (lf 9731907717) (lf 123159530176596) (lf 9731907717) (lf 9731907717)) (lf 3288719401) (lf 1744981) (lf 8389615675)) (node (lf 1499287) (lf 4228341787) (lf 139103322218709) (lf 3162395)) (node (lf 417827) (lf 581699) (lf 1876069) (lf 3228003)) (node (lf 128104984289445) (lf 1679437) (lf 8389500973) (lf 15302156388)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 6375989319) (lf 140203773452495)) (node (node (lf 13892706439) (lf 126459138850916) (lf 13892706439) (lf 13892706439)) (lf 3959873587) (lf 1108007568553951382) (lf 1153060609606910172)) (node (lf 10537361555) (lf 68723570810925) (lf 69825364418639) (lf 3309867)) (node (lf 125905692598437) (lf 125908377182341) (lf 56631493189671) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 53331750412305) (lf 59380607877168)) (node (lf 1237139) (lf 846777897163571364) (lf 9224371956933029675162) (lf 9445881521099733975230)) (node (lf 10805797015) (lf 4228341815) (lf 140202699579599) (lf 3260741)) (node (lf 88858040197222780681601030) (lf 8486466157489704943750) (lf 7047274597) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 5839167571) (lf 1859763)) (node (lf 12147990661) (lf 9076626847213796245654) (lf 68725718556701) (lf 3318163)) (node (lf 10805813393) (lf 4228358193) (lf 141302345474209) (lf 3293521)) (node (lf 26940786663461) (lf 876635) (lf 909419) (lf 12214255651))) (node (node (node (lf 11342585993) (lf 15772319828) (lf 11342585993) (lf 11342585993)) (lf 26941055115281) (lf 6174711876) (lf 17114833147)) (node (lf 14429905047) (lf 12550824091) (lf 139103322218653) (lf 3244321)) (node (lf 1466531) (lf 1630403) (lf 59930162274341) (lf 3309933)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 110016824868412175078228012) (lf 1925155))))) (node (node (node (node (node (lf 286727) (lf 17046986878) (lf 286727) (lf 286727)) (lf 8560118009301034107016) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 86321394720901) (lf 126458199326806) (lf 86321394720901) (lf 86321394720901)) (lf 401449) (lf 1761367) (lf 2072701)) (node (lf 14429642887) (lf 8389107771) (lf 8265136760400524181660) (lf 3326245)) (node (lf 29139809902597) (lf 55531042021381) (lf 130307766132933) (lf 3342703))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14966989007) (lf 1144045712696787118)) (node (node (lf 44533509398537) (lf 15435915366) (lf 44533509398537) (lf 44533509398537)) (lf 12550840499) (lf 6376104027) (lf 2089087)) (node (lf 981886983818403986) (lf 139100906021045) (lf 140202833862875) (lf 3195197)) (node (lf 125906229436549) (lf 56630687883271) (lf 495453140528185382) (lf 117657408552976))) (node (node (node (lf 4764917767) (lf 126456051843126) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 6510223377) (lf 811059)) (node (lf 14161240211) (lf 34638307581975) (lf 68725718605909) (lf 17249059068)) (node (lf 999903581619568790) (lf 69823216705591) (lf 1843297) (lf 3227975)) (node (lf 127005338443943) (lf 14027366537) (lf 860261) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 14430150867) (lf 17114783927)) (node (lf 47832446984199) (lf 12416639145) (lf 123709890978005) (lf 3326217)) (node (lf 10805813393) (lf 4161241136) (lf 9445746397716005126304) (lf 3342685)) (node (lf 468400752277356552) (lf 1925325) (lf 1925347) (lf 1597603)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (lf 876603) (lf 14832738445) (lf 7449927759)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 51682885648406) (lf 68727664902236)) (node (lf 1515671) (lf 4094074925) (lf 1826911) (lf 3260711)) (node (lf 55528894341157) (lf 15369609413) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 13221568645) (lf 125356405981236) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 16040714439) (lf 7449747505)) (node (node (lf 7674638247921714299016) (lf 16912449643) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 8255168603) (lf 69827176546366)) (node (lf 51131384602653) (lf 139100905971869) (lf 15101321431) (lf 3162431)) (node (lf 30239724216359) (lf 15503843527) (lf 9076870068535266394278) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 123709085573265) (lf 2023651)) (node (lf 12147990675) (lf 34088551759894) (lf 68725987057749) (lf 3187075)) (node (lf 1318945) (lf 140200551866551) (lf 53332555735073) (lf 3195211)) (node (lf 100617059360903) (lf 127556637982856) (lf 15638257893) (lf 15771861020))) (node (node (node (lf 11342520455) (lf 17046683715) (lf 11342520455) (lf 11342520455)) (lf 1450033) (lf 14430134419) (lf 2056315)) (node (lf 12282159251) (lf 4094124083) (lf 121510733455517) (lf 3277079)) (node (lf 1335331) (lf 4026925088) (lf 6913040483) (lf 3318163)) (node (lf 128104984289447) (lf 1794243) (lf 7315693645) (lf 15033172003)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 5436465223) (lf 69826438291535)) (node (node (lf 11745239183) (lf 15772418144) (lf 11745239183) (lf 11745239183)) (lf 3691421747) (lf 118211661586583) (lf 68726725247036)) (node (lf 1270046982634954770) (lf 8389107757) (lf 69825498701911) (lf 3195179)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 61029942616103) (lf 85771570872336))) (node (node (node (lf 1351813) (lf 138550545711156) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 8781650092566125265038) (lf 60480388137008)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 4026966066) (lf 14832853147) (lf 140204578824383)) (node (lf 12684894365) (lf 1135011022429847708) (lf 140202699612375) (lf 3178821)) (node (lf 56627600613383) (lf 15503777927) (lf 9076870067985174806694) (lf 10940022812))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 15101206673) (lf 2056403)) (node (lf 1482885) (lf 7010591510958326464662) (lf 68725987057693) (lf 3252619)) (node (lf 6509830161) (lf 17114325175) (lf 53332488618016) (lf 3342667)) (node (lf 8486285992611741450374) (lf 876621) (lf 128108541542568) (lf 11275624488))) (node (node (node (lf 11342520453) (lf 125358553464916) (lf 11342520453) (lf 11342520453)) (lf 401455) (lf 50583239802948) (lf 8523833435)) (node (lf 1761431) (lf 8254906427) (lf 123709890928797) (lf 3293467)) (node (lf 811043) (lf 680003) (lf 59930162520133) (lf 3309923)) (node (lf 101716705222793) (lf 5436448837) (lf 7315497005) (lf 15435874339)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 7449731143) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 15301697636) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 1108003719927611542) (lf 1153060609606910140)) (node (lf 12550643867) (lf 68723570810909) (lf 12913153249393756520526) (lf 3326251)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 61029808136231) (lf 100065222246416))) (node (node (node (lf 1543577607) (lf 116560447045686) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 5436465169) (lf 1007715)) (node (lf 1269907) (lf 1499191) (lf 1810525) (lf 9445881521099197104318)) (node (lf 12819112087) (lf 8523341883) (lf 14967038159) (lf 3293509)) (node (lf 88859811084653856798556166) (lf 14027382981) (lf 57731273498665) (lf 10469531676))) (node (node (node (lf 22541129293831) (lf 15302418532) (lf 22541129293831) (lf 22541129293831)) (lf 12819243183) (lf 6107603027) (lf 1728691)) (node (lf 14295670941) (lf 9076653869361651826838) (lf 68725718491165) (lf 3326211)) (node (lf 15100813469) (lf 4228358177) (lf 141302345375905) (lf 3178845)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 876643) (lf 12215148598))) (node (node (node (lf 1187977) (lf 138552693194836) (lf 1187977) (lf 1187977)) (lf 3288703017) (lf 14832804051) (lf 16980599003)) (node (lf 12282159251) (lf 9224227824150620029082) (lf 139103053717709) (lf 3293473)) (node (lf 1859747) (lf 1728707) (lf 486445941139456068) (lf 3342701)) (node (lf 8560118009301034123428) (lf 7315497029) (lf 139104127590605) (lf 1335403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123233dc5e10cf5 0x211a45cc3a30a2a 0x194c16f48bb8b82 0xa9416d42d785ae) (w 0x22f633886b085bf 0x6a245fc45d091d 0x11da460c0d101a6 0x1ac2461c68f0c82)) (q (w 0x14f424c48c58c82 0x191c16648c78cca 0x6bc16448c98b4a 0x1c640ca82110692) (w 0x1b5436786d70e02 0x16ba465c00b0d9a 0x1aba466c6530cba 0x190c16548cf8c1a))) (q (q (w 0x123a469c6b111a3 0xa5c16548d58c92 0x236633e869c91af 0x127246dc45d08f1) (w 0x237e07b88dd8cca 0x238607680f3003d 0x126e24d86510941 0x49a471c52b075a)) (q (w 0x1c3a472c2ab0552 0x58c08a470f8f06 0x23a62b785a091cf 0x1a82475c78f0e9d) (w 0xcb435048ed8cfa 0x2372477c6c50cfa 0x20a441c84670a82 0x170431d48f19056)))) (q (q (q (w 0x23d61ab82d691e7 0x23de333835705b5 0x16ca47cc5d50b11 0x23ee1d986690396) (w 0x127a47ec3b30b65 0x14bc24e48ff8766 0x240e32086ac9203 0x1a7a482c38d0909)) (q (w 0xed425049078cfa 0x892250c6650a82 0x5e40cc81a11142 0x242e1da849a9213) (w 0x242a486c3430d61 0x1b14476490f8a5a 0x244e2de88909223 0x50a48ac6ed01d1))) (q (q (w 0x36c3e1491782b6 0x94c16449198f76 0x56c0a2425384ae 0x246e14b82b884af) (w 0x247625f85eb0d45 0x247e40880db1011 0x20fa490c5410935 0x1bc2491c82301b6)) (q (w 0x36c44046dd8dba 0x183447946f19072 0x1c743b78754924b 0xb72493c21107be) (w 0xed400f49298392 0x844370871e9257 0x24b633382da8e3f 0xb6a497c1c905ad))))) (q (q (q (q (w 0x191c2c149318556 0x24d619786a09267 0x237a49bc33b06d9 0x35441448df8a82) (w 0x246648c80d31273 0x24ee40482e71045 0x24ec17482e51015 0x1ee417387bc9277)) (q (w 0xf3c20183d0927b 0x1bce37086f2927f 0x21224a0c2350449 0x11ea4a1c81b05ce) (w 0xaac00f494588ba 0xd3e1a78224928f 0x127a495c37d1255 0x5ec10149498cbe))) (q (q (w 0x17ac352494b82f2 0x253e292890a929b 0x126a4a8c5350295 0x19dc35849538a5e) (w 0x194432f82dc92ab 0x256633f84bc92af 0x11ea4adc66705b9 0x1c74108495d8c92)) (q (w 0x257e27a89108e3b 0x25860b185350ad1 0x258e2e981cd0409 0xb7249ac4fd1269) (w 0x72c33583b7128e 0x12cc20483f2928f 0x25962b4856b085a 0x3dc3f6885711c1)))) (q (q (q (w 0x214c3f588e092cf 0x25a633682dc91c3 0x25ae0bd817d0fbe 0x213c07c80ef003d) (w 0x62415d496d90e2 0x25c62f6869692df 0xdba4b9c4d70d25 0x53c1b74975850e)) (q (w 0x25e6338869292ef 0x2aa4bdc3430591 0x12e42a2497d8266 0x52c0a1842d0973) (w 0x25fe32f82fe885b 0xada4c0c3930b19 0x19f435c49838c92 0x261e3c486d4930b))) (q (q (w 0x18224c4c00b0e32 0x262e2c4858d0482 0x2636193832d0449 0xf7c00589870ea1) (w 0x263e01381e2930f 0x2c36886d31229 0x264614b82b48da7 0x12324c9c7890ea1)) (q (w 0x13c425e49958a2e 0x17fc2c449978242 0xab434086609333 0x267632382c89337) (w 0x8924cfc2970591 0x160a4d0c3290662 0xbec1ad49a38312 0x1b7a4d2c14b028a)))))) (q (q (q (q (q (w 0x19142bf46df8dc2 0xaa433046e188ee 0x11dc1c18588934f 0x26ae0c481e09353) (w 0xaa411249ad8b92 0x26c6338868e935f 0x19824d9c343133d 0x134423c49b58cfe)) (q (w 0x26e60c082b8936f 0xada4ddc5410d71 0x17b442249bd8626 0x270622e848c937f) (w 0x8924e1c28706d9 0x17d434849c58d0a 0x1a424e4c313138f 0x14e424e49cb8c56))) (q (q (w 0x273e2238554939b 0x2a4e8c5ed0d1d 0x11e236ac6d70daa 0x51a36bc2b90c92) (w 0xffc34749d3823e 0x275e137836c93ab 0x5ec0e889af05b5 0x276e15282bc93b3)) (q (w 0x8420e3c1c70449 0xe0c2c649899312 0x190c15b49dd8302 0x1c6638c821093bf) (w 0x278623c86410d1d 0xf7a4f1c63f0afd 0xc9411247518ea2 0x190434943258656)))) (q (q (q (w 0x1b0a4f2c4770657 0x48425e49e78a1e 0x27ae341853b13d3 0xa3c11249ed88da) (w 0x266e237899a93df 0xaba4f8c2871359 0x47c17f40c5818a 0x27ce300858a855f)) (q (w 0x25ec4fac6430d61 0x1b3c366800a93ef 0x1b3e4db87d08d9b 0x124a4fcc4d10aa5) (w 0xd5c36149fb81c6 0x27162f489c493fb 0x154a4ffc4710cc1 0xe0c23b4a018a1e))) (q (q (w 0xdb431785569407 0x281e33e86ba940b 0xb3a504c45d1329 0x13443de4a0b8676) (w 0x283e14b82cc941b 0x1a42508c39d0b19 0xa3c05a4a138626 0x190c3494a158116)) (q (w 0x1e3437a4a17856e 0x286628788dc8deb 0x208250dc29505b5 0x2b250ec8130a2e) (w 0x58408a407180e2 0x2886233849c943f 0x23ae1ef88eb0ed5 0x21c0384a238a46))))) (q (q (q (q (w 0x2896132809e80e3 0xce2513c28506dd 0x243219ac335042e 0x28a628b83398ce2) (w 0x18da515c52f0ac5 0x191c2c04a2d8bd6 0x1682518c2b9145f 0x137446d4a338c8a)) (q (w 0x196411a82bc946b 0x1ab251bc23b0d3e 0x137423c4a398c1a 0x28f630f82249477) (w 0x28fe23685250931 0x40c520c46f093d 0x1e3c39c4a438cda 0x15c02c82dc8e73))) (q (q (w 0x291e2178626948b 0x292630b8619124d 0x16ba525c6450b49 0x98c0eb4a4d8ae6) (w 0x197c4ab82db149f 0xb6c5228a4e94a3 0x293e07e849f05ba 0x15aa529c63f0b41)) (q (w 0x295e27c8a5588a2 0x25aa52cc52f0ad1 0x293e5278a5b81fa 0x16da52ec5ed0d21) (w 0x45252fc60b0742 0x292c2484a618056 0x298e1d085a49497 0x98c16a805503a9)))) (q (q (q (w 0x299634f88b085ab 0x2502533c60d10f1 0x13c2d9494184be 0x29ae32e82bc94d3) (w 0x16da536c6630b65 0x101c2b54a6f8cd2 0x1b7e36f800a94e3 0x126a539c5250935)) (q (w 0x25c0a54a758a5a 0xd3e1aa834e94ef 0xb621aac4dd0d2d 0x98c16e4a7984ce) (w 0x168a131c2a505be 0x19ac16f4a7b8ade 0x29fe1db83d094fb 0xb5a540c52d11b9))) (q (q (w 0x1acc541c1ad0676 0x2a1e3068636950b 0xcec544c60b0d85 0x2a361a782de9517) (w 0x2a32547c56f0b49 0x26421b4a8d8cce 0x13402880aa9523 0x2a5606086609527)) (q (w 0x159252dc2bf14b5 0x19c43574a978a1e 0x213418c87bc9533 0x22ac18c87ca9537) (w 0xf7c4c9873a953b 0x17b42f989938716 0xa9407a88f6953f 0x8941a886bc9543))))))) (q (q (q (q (q (q (w 0x19343604aa3938a 0x14451246bf8d7e 0xb560bd82d48d83 0xef2311c5e50c45) (w 0x179431243bd86fa 0x11ce1bf84728c4b 0x7521cfc37b073d 0x5ec0ec41d582f6)) (q (w 0x75e0bd81d683b3 0x181a313c5e50c4d 0x178c30446078bc6 0x6a60bc81a88c13) (w 0x3120d5c1790355 0xb9455040c585fa 0x25060bc894085fb 0x17f2512c5e5148d))) (q (q (w 0x5cc0de45fd8bb6 0x7060b981c0837b 0xa8a0dfc173037d 0x5e446042a382ea) (w 0xe2e1b9838a9183 0xeaa1d4c3750751 0x5c40c943ab86ea 0xe261b983888327)) (q (w 0x15c230dc5dd0c35 0x5c40ca45718bbe 0x65e0b88196832b 0x258a250c1070941) (w 0x201c4b6496380de 0x1c60b3807092db 0x259251bc32d146d 0x19ac4ec496586f6)))) (q (q (q (w 0x291e3288a5093b3 0x2a7a4a3c37d128d 0x17745244a518bb6 0x293e15f8a4e9493) (w 0x2a465c1711195 0x1b4400546db8db6 0x2e36c800a8da3 0x84236cc7150421)) (q (w 0x1c6c10847158e2e 0x1c5e39082a28423 0xa8a38dc7230545 0x1d341ef42a38e4a) (w 0x1c8e3a783de8e43 0xf7a392c75307bd 0x1d5c1ef474d8eaa 0x1d3e3ba857087bf))) (q (q (w 0x15c23a9c7790ae1 0x1dcc2b847558eee 0x1d5e3c8867a8ae3 0x19ea3b9c7950cf5) (w 0x1e2c33d47758f26 0x1cbe3c6872e8cf7 0x1d0a384c78d0e11 0x1e343b447438f1a)) (q (w 0x1b663c686d88ed3 0x15c2390c78d0e41 0x1e3433d45718f1a 0x1c9e3c787268cf7) (w 0x1c52368c78f0da1 0x1e3c39147158f1e 0x1c0e3c487028e47 0x1cea386c7890e19))))) (q (q (q (q (w 0x1e243a3473b8f12 0x1c5e3c487168e8f 0x1cf23a7c7890e9d 0x1e0c005473d8f06) (w 0x8463c182108017 0x1b92392c7830e49 0x1dbc37b46e58ede 0x1bfe3b786fe8def)) (q (w 0x1d2239fc76f0e7d 0x1dbc3ae47498ede 0x1d963b787648ebb 0x1b6a3b6c76f0ed9) (w 0x1dbc3a646db8ede 0x1cce39a87328e9b 0x1be2383c7350e0d 0x1cd438946f98e6a))) (q (q (w 0x1b9e39a86e68e27 0x1ba2396c7350e59 0x21a400f46e98e6a 0xfa61f4801e8e6b) (w 0x7a1bfc37f003d 0x1f8c00f437b86f6 0xdc61b8801e8edf 0x7a1bec37d003d)) (q (w 0xf8c00f43818702 0xfbe1f7801e87c7 0x7a3bbc80f003d 0x214c00f477990be) (w 0x1e26436801e8f07 0x7a3c5c871003d 0x20f400f478d90ae 0x1e46431801e8f1f)))) (q (q (q (w 0x7a3c9c85b003d 0x1e8c00f4795904e 0x7e3e0801e8f47 0xfca00ec01d07e5) (w 0x4c1f947c18fce 0x6600c83f28027 0x1cd21f9c8010f81 0x5f406247359002)) (q (w 0x5be0b7876e818b 0xe021b8c7e506e1 0x5dc3a9438182fe 0x1d560bb87548ea7) (w 0x1d3a2b8c1770ae1 0x1f5c3bb474f82ee 0x1dde3fa87788edf 0x1e223bcc7eb0f05))) (q (q (w 0x201c3c547839006 0x1e2e3f6878c8f13 0x1e423c6c7df0f1d 0x1fc43c9478f8ff2) (w 0x1e4e3ed87948f23 0x7a3cac7990f45 0x276416b401f8f6e 0x1e8e1b98a508f33)) (q (w 0x28c23e0c66d149d 0x6242c247e38312 0x62449982b48fcf 0xc4418987d0901f) (w 0xa6c14c8988904f 0xaec15b8187107b 0x3e4077837a90a7 0x216e33585b290af)))))) (q (q (q (q (q (w 0x14c400c485f8396 0x2a1453d48638a4e 0x91435048698c1a 0x6aa438c60710db) (w 0x174c4b18203046a 0xa5c15b41ab839a 0x258e1a7892c9267 0x1dba4ecc31106dd)) (q (w 0x20c2518c0cd01b2 0xa2c1b64a4f8c1a 0x215c1be83ce94a3 0x20ba542c0ef01f2) (w 0x171c4524a9f8b8e 0x2a962e388449543 0x21da553c5c71145 0xc643dd4aa98b8e))) (q (q (w 0x7241bf4aab8626 0x21c434e4aad92ae 0x19f4242840b10e3 0x1dba557c4f511b2) (w 0x1e4a558c0f901de 0x16ba559c0f901de 0x62415a4ab58396 0x2ae652e8643156f)) (q (w 0x261a55dc6791219 0xada4c3c46108be 0x6dc4c44abd92ba 0x19f435e49898362) (w 0x2b063058636957f 0x6b40f04ac38bd6 0x144c4aa4ac58302 0x10ec22083de92ab)))) (q (q (q (w 0x2b262f78634958f 0x29ea565c657093d 0x247431e4acd836a 0xa9c157491d8aae) (w 0x176c2ee8636959f 0x5cc0b881e095a3 0x14e4236899695a7 0xecc2db49978cfe)) (q (w 0x1d343be85fc95ab 0x2b6614f82ca95af 0x154a56dc4c108ed 0x2b7e2608add8a26) (w 0x15e4570c1c103c1 0x2b963328abe95c7 0x192a573c40d0c0d 0x15043614ae98aee))) (q (q (w 0xc8c108872895d7 0x2b762628adc8e53 0x1ac2576c60d14f5 0x150424c4aef8a1e) (w 0x2bce0da85a495e3 0xec41e54af58ade 0x231e1d688c695ef 0x168257cc4ff1209)) (q (w 0xb2257dc56f0c1a 0x13344934afd8c86 0x1ac42a886130cf2 0xb3257fc9550d66) (w 0x643c44b018366 0x2d2581c8b50026 0x11e2043c08700ea 0x2c1e3518b05897e))))) (q (q (q (q (w 0x155a584c5eb0c69 0x177431a4b0b8882 0x108431a4b0d8bb6 0x2c461d987ca961f) (w 0x15fa083c1071215 0x21744358b138bda 0x22ba58ac37306f2 0x2c5e2ed85e10d22)) (q (w 0x1a3a58cc67114b9 0x18cc2ab4b1b8bc2 0x2c7e29f849a963b 0xc34590c6750d25) (w 0x2c9633286c29647 0x2c9e126824f0d5d 0x2ca61bb837308ed 0x2cae2f085dd0d5d))) (q (q (w 0x9341258afd164d 0x2cb6390875895fb 0x1602597c357157d 0x191c2d24b318bbe) (w 0x2c6e2ed8b1a9667 0x1a5a59ac56f0c95 0xe143704b378456 0xc1c5904b398bf2)) (q (w 0xfdc4f1868e9643 0x11c2d24b3b8bf2 0x93c1258a7a967b 0x2cfe2b78580849f) (w 0x11e423e8385130d 0x10842d049879652 0x11459e4b29883a 0xe261fb8388967b)))) (q (q (q (w 0x15fa5a0c33b0591 0x10042c24b438ade 0x1774356458587fa 0x19e43584b458bc2) (w 0xecc2d64b47867e 0x2d2e2b78b3c9693 0x1ab25a6c5eb0d39 0x2d3e28c85550836)) (q (w 0x1a42598c5db1661 0xec1bd49e393c6 0x7400c877696a3 0x8b459b4b538026) (w 0x2d5623388fe966f 0x2d425abc33b0d61 0xc041b74b5182f2 0x2d6e08482e096b3))) (q (q (w 0x12725aec50f0935 0xfec3704b5f8cbe 0xe845ae4b6187ee 0x176c2ef857e96bb) (w 0x2d9633c86ae96c7 0x2d9e3cb85010f61 0x1c725b4c01d06f9 0x1e2a5b5c27104f6)) (q (w 0x222c00e80130032 0x1cc6398834a96db 0x19b41da810b093d 0x2b3420f85a496df) (w 0x2dc60da856f0b7e 0x126a5b9c60b0d59 0x2dde0718b758742 0x1f3a5bcc3b307a1)))))))) (q (q (q (q (q (q (q (w 0x645a84b7b865e 0x1464289874c96fb 0x1464289875096ff 0x2b6e22f8ada9703) (w 0x2c0e45a801d1605 0x1aca5c1c5411101 0x135c2a94b858c16 0x5f40bc82bc970f)) (q (w 0x128c32d85b29713 0xeb41da8b689717 0x2e36339868e96d3 0xf425c7c3b30935) (w 0xe7c1e74b9180d2 0x26d41f94b93927e 0x26d61c0837d02fa 0x752469c34311a5))) (q (q (w 0x7562d985ad04ce 0x2e561e8802f0791 0x291a5cbc39f0791 0x125e15f849712d6) (w 0x18924b5c1b503c1 0x2b944c28a4784d6 0xe4422983ca9733 0x42c24d439180ea)) (q (w 0x11bc1bf4b9b876a 0x2e7e33886ac973b 0x189a5d0c0930155 0x93c1b64ba38852) (w 0x2e9e0c08200974b 0xea2594cb290aa9 0xe144614ba98092 0x6e41644bab8bf2)))) (q (q (q (w 0x6ec1664bad8682 0x106c20b85a0975f 0x1a5a594cb291763 0x14dc24c4bb38bd6) (w 0x14341f28508976b 0x2cc014808e8a13 0x5544fc40298162 0x2ede07182d68a1b)) (q (w 0x14cc5dcc44b0ad1 0x2ef630686349777 0x51c0a28269013d 0x9a61f58529013f) (w 0x23a5dfc6250d75 0x8e4018840f0272 0x1dba09cc0ad0166 0x4540658bc180da))) (q (q (w 0x3cc3b74bc381ae 0x2f0e06b8bc301da 0x15925e2c4730cc1 0x3dc4804bc7897e) (w 0x2f262f585909203 0x1272534c04d14d1 0x171c40b4bcb81fa 0x3f44ab849e979b)) (q (w 0x2f46223863c979f 0x4525e9c06d06fd 0x1940b08bd581e6 0x2f6630686b297af) (w 0xe2a5edc50f020d 0x1a8a5eec6cd0e6e 0x19e44934bdf8c02 0x1acc358841f0c2a))))) (q (q (q (q (w 0x3443b74be1891a 0x29e25f2c0c917c7 0x184c3564a7984d6 0x2fa6233848497cf) (w 0x1afc35e8a791389 0xe4c2424a79869e 0x15bc2dd858097d7 0xc5c59b836e97db)) (q (w 0x129c2568478966f 0x21742e38b14895b 0x2ae61898ab897df 0x21425f8c0f70939) (w 0x58c2b24bf388f6 0x272e4e586ae97eb 0x52a5fbc5170a19 0x2fba5fcc6bf04da))) (q (q (w 0x171c42e4bef8d0e 0x2ff61c9885c97f7 0xa5c15b83110f7d 0xdcc2e3857e97ff) (w 0x5942b14c0186f2 0x115c2b14c0388ae 0x301e0718490980b 0x16b2604c37706ea)) (q (w 0x302e331861d075e 0x26f2606c5cb0b05 0xc6448c49bd852e 0x304623388de981f) (w 0x158a609c4390ac5 0x2d2260ac52b0896 0x300442e4c178cd2 0x7400983709803)))) (q (q (q (w 0xdcc0c48c0c9833 0x9040d44c0d86f2 0x23fe33488fe9837 0x1afa60eca8f10c1) (w 0x150c35f4c1f8a6a 0x308e28086a29843 0xdc25cbcb95172d 0xd640a54c2581b2)) (q (w 0x30a6142836c984f 0x1aba615c31314b9 0x15c24e4c2d8686 0xee424d4c2f8932) (w 0xa5c1a182ca8773 0x30ce03588e69863 0x30d635c8a470d79 0xada61bc3930b11))) (q (q (w 0x30ee14b8c398622 0x36c06a8bff1049 0x2ffe1b9837717e6 0x209261ec46715f1) (w 0xddc23d4c3f81b6 0xa5c3254c4186e6 0x311629f81069887 0xa2c623c15106d9)) (q (w 0x312e1db83ce9893 0xedc2b981cd14d9 0x17ac2ff8c0094db 0x3ec297890a9803) (w 0x313636385649217 0xf2a627c4510ac5 0x15aa628c451071e 0x253c00c4c5382c6)))))) (q (q (q (q (q (w 0x6460c494f91c6 0x31560a8836e9833 0xee260cc8671831 0x31444a743b981f6) (w 0x253e03680fb076a 0x1632628c2470c11 0x14cc2b14c578ae6 0x2566292895898b3)) (q (w 0x316e292852b1831 0x215262ec34306cd 0x10a435f4c5f891a 0x14bc62f4c61884e) (w 0x317e1bb83750a1e 0xf2a41dcbff1075 0xc5c4e34bff80f2 0x318e0af8562938f))) (q (q (w 0x9143044c6589f6 0x31a6143863a98cf 0xc4c34b4c6b8c16 0x31be03f83d098db) (w 0x2762638c46f11fd 0x5541b44c7382aa 0x31de04c813898eb 0x126c03684270795)) (q (w 0x1b41f44c7981f6 0x1ac03b837098f7 0x31fe1db85ac98fb 0x16325f4c39317d1) (w 0x31ec1e74c8194d6 0x1f945b48c191486 0x273263dc83b10ce 0x19b463d89cd88da)))) (q (q (q (w 0x45263dc83b01fa 0x19b424e82db0282 0xb820a0c83b01fa 0x29440eb8c838676) (w 0xb9c0d481570426 0xaac237814105ca 0x1e8442c859106e2 0x114420383b50766)) (q (w 0x3f41e983cf08a6 0x50663d883b0cda 0xb8463dc1ad03c9 0xa140ab836d0676) (w 0x32144808858990b 0x11bc47f88610b8a 0x20343d083710556 0x174041807f00da))) (q (q (w 0x20ec33680fd0282 0x3216236849c8283 0x19b42288c1918b6 0x55c5284c5b9076) (w 0x2144268847c990f 0x216406880d90f7e 0xf4c1e7842518b6 0x3f41b9814100f2)) (q (w 0x36c5f941419076 0x163460d858898b7 0x31cc42c4c1b8cb6 0x17142d284f503ba) (w 0x15cc34a886110d6 0x6042c8858d0bd6 0xdd415b82bb0c86 0x1a5618884bf06f2))))) (q (q (q (q (w 0x214406a84850f7e 0x2094173880d1882 0x306a644c83b05ca 0x21446448c8b81b2) (w 0x20ec17282e71882 0x19744dc858c9913 0x38c43788f7052a 0xddc1ba8491132a)) (q (w 0x50442a8c891076 0x145c17e886e991b 0x20942468c8f9076 0x21541bb8375191a) (w 0x239a646c8590282 0x50442a8c891812 0x1a542424141991a 0x31f43df880d1836))) (q (q (w 0x11ec42880cd01aa 0xdcc158816314c2 0x5046448377191a 0xdcc1bb8c5a8d2b) (w 0x1a5634a8c5b904a 0x12c077807906e1 0x50641d81410d2a 0x45234ac1cb0405)) (q (w 0x322607c8c7d80da 0x32360668b6f1849 0x20ec620885108ce 0xa1c18883669923) (w 0xb5c19d80d50f7e 0xde41ba85a5035a 0x21844068c3f1076 0x16e41bb8375180e)))) (q (q (q (w 0x173c2ea8c9110aa 0xdcc1bb8bf30282 0x3f42488854980f 0x32461bb837501c6) (w 0x18f2649c28706cd 0xb8264ac6a30bd6 0x199c32f8c9786ae 0x5444ec4c999076)) (q (w 0x35409c87bf0f42 0x14c64c84850222 0x6b41e283c3184a 0x20ec17288250b4a) (w 0xde443083750b72 0x139c0aa88588f43 0x10143df8c1913b2 0x10ac64c848501aa))) (q (q (w 0x3094036805b0796 0x6b4306886f0f42 0x218414385a50b42 0xde41ba85cf019a) (w 0xb9c40681410b72 0x20ec60382e5104a 0x1e8619d83668283 0x2fca603c15706dd)) (q (w 0x5061b983770282 0x2fce1bb83750921 0x50641d8c910281 0x27f2612c66d05c1) (w 0x6b42d249fd8cce 0x32661ab82d89923 0x30760d681cb1839 0x209460688f5101a))))))) (q (q (q (q (q (q (w 0x12444378c8f01c6 0xdd42e38995091a 0x50442e883b06ee 0x326e606880c991f) (w 0x323c17282e7104a 0x323e0a0885d1076 0x21542338c8d1075 0x20c64d4c8d991e)) (q (w 0x31066208850991f 0x172c43081cb1019 0x310264dc83b0b7a 0x20c4734c8d991a) (w 0x327e04183d2993b 0x21725fdc14117f5 0x2fba647c141191e 0x181434e4ca18282))) (q (q (w 0xd3c2178c1909f2 0x1f943628ae5130a 0x195c41d866d10ce 0x255a572c49508da) (w 0x2bec17388610396 0x1a8c180880f101a 0xdcc1ba85c71802 0x195c0a0885d1076)) (q (w 0x3062407cca110d6 0x3f44078c0191c6 0x2b94437846d1076 0x323442c8ca110d6) (w 0x216427c8c00901f 0x3f4650886b191a 0x2982572c46d1076 0xb9c556869d0ab6)))) (q (q (q (w 0x30342bf880d0bd6 0x20ec1bc83730fca 0x50442e8c8d10b2 0x126c32b8ca110d6) (w 0x2fec2378ae5101e 0x2164480883b01fa 0x156e41d866d191a 0x2362407c4f50909)) (q (w 0x239a572c4f50d8a 0x323c606880d05ce 0x217464688591076 0x156c42a8c090282) (w 0x156e0e582dc8283 0x2f3a0a0c14118b5 0x2fee336804d009e 0x2fbe5f783930281))) (q (q (w 0x300641d83751839 0x302619d826f06cd 0xada60ec66d1441 0x143c2b14c5b852a) (w 0x3034173880c991b 0xe4c1e3885d022a 0x50441d81630ac6 0x2fbc4358c5f09ea)) (q (w 0xb5a1e3c0db104a 0x303440682e71802 0x50441d839310ba 0x30625f7c83b06ae) (w 0x127429c853f071a 0x265442a866d08ce 0xddc1ba8bef10de 0xf1c42c81411076))))) (q (q (q (q (w 0x251c2d9438d987e 0xb74430880d0cba 0x217464d85bd0b96 0x20ec3f28393072a) (w 0xf1e1c685b90282 0x19ac43085bd17f9 0xe340a0883b078e 0x20342e58bfc878f)) (q (w 0x20ec1c683c705ce 0xe5442b438d8282 0x50441d87e5071a 0xe3625f86a28283) (w 0x239a1e3c0830229 0x504620485780da 0x217629686b88283 0x702430c2f706cd))) (q (q (w 0x8fc0d449478e1a 0x2fbe3338c96847f 0x2ff62e9807b0405 0x64009801d0ef1) (w 0xd445674c0190fa 0x32c06b8778959f 0x12741dd8b9c981b 0x1de25cec6690936)) (q (w 0x189a60cc0c901a2 0xa9c15e4c3f84c2 0x19ac16c4c418342 0x323e22e849098bf) (w 0xf7a64bc6630b59 0x2d5264dc401094e 0x19ac4d34b558cd2 0xd1c1a48926934f)))) (q (q (q (w 0x328e26785529943 0x6f201dc03b0351 0x32962d085a504aa 0x2a42653c57310bd) (w 0x133c4f24a91889a 0x8ec12380b09953 0x62418985fc9957 0x13a42368958995b)) (q (w 0xbee17d812692b3 0x32be22584510031 0x1a7412282f90449 0x20f415b4cb18d42) (w 0x19942368bb4907b 0x32ce17d8144976b 0x19c44b9c31f12e5 0xa6c01386d2996b))) (q (q (w 0x1b4e15b82bb052e 0x329a65bc0fd0935 0x13cc4824ca78ba2 0x39c5808194920b) (w 0x1c7438c86db0e06 0x9b421a86249973 0xb3402484909977 0x105c1d54cbd81ce)) (q (w 0x33063a68774997f 0x5ba569c28715a5 0x127a661c0bd020a 0x18342d14cc581fa) (w 0x12fc4bc4cc78fee 0x24a608589289993 0x32da665c5b915a5 0x174c6634ccd8a5a)))))) (q (q (q (q (q (w 0x5de2dc817702e6 0xb72663c10905b9 0x35c0b781c901f2 0xb8c15286670196) (w 0x333c0bb8804999f 0x5dc66587d482ef 0x80c1a6894082ef 0x72403582d7040a)) (q (w 0x1ff406580d702de 0x330a0bbc2e302ee 0x5ba0bbc17701ae 0x123a0b7c0cb01ae) (w 0x29323fec6c30a1e 0x1734569480583a2 0x5de0bb8a4d8faa 0x123a661c5cd0fa9))) (q (q (w 0x2b4c3ea49039206 0x2b4e07188e68fab 0x332e0ba81730599 0x1f540418ad30599) (w 0x5dc3ee817502e6 0x5ca3eac5b902e7 0x7340b74ad38b8e 0x17043fb80830406)) (q (w 0x1f5456987f30342 0x5be0b98cc302e6 0x5be0b782e91499 0xdba0b9c1a513e5) (w 0x1bcc56347d5963a 0x236c0aa80eb0aae 0x1ed4268847908be 0x1c06d80d30fd2)))) (q (q (q (w 0x1fbc3fd87e10012 0x5dc3ee8ccb02de 0x17ac18086a2800f 0x155c31e836f097e) (w 0xa2c22381570013 0x5de2b98b4882df 0x1ed6305850f0d7d 0x1b0c3eec6570945)) (q (w 0x19c428b86ac8fc3 0x1fbe26788da8fd3 0x280a3f9c4070b11 0xc044a647f7897e) (w 0x5d40b882b88ff7 0x2c2a003c0070fb2 0x109c2b54171899a 0x1f661fc84e482eb))) (q (q (w 0x2d3c20b86411329 0x20163358804949b 0x1552569c2a9055d 0xe841e74b0b8872) (w 0xc4c2678a16963b 0x23ee2b988fa9693 0x1d52638c0f118e1 0xde43a7475586f2)) (q (w 0x1d4e1bc87528e9f 0x31421bcc3790ae1 0x36c60644118822 0x2a3e2de8a8e8ae3) (w 0x2d2a606c5bd14f5 0x19b44944b4b8b7a 0x31462ed8c9a9253 0x2bea47dc5d111f5))))) (q (q (q (q (w 0x13645d54afb8b76 0x2f3e3368bce9757 0x2aba0d5c00d0355 0x176c56b4aaf8d8a) (w 0x2e663328b9895af 0x32b2589c5c71625 0x199c53c4c9b845e 0x16c432785b494f3)) (q (w 0x16d62df8acc8b63 0x2ce20d5c06f0355 0xfe45b04acd89b2 0x2cee1fc8b3a96c3) (w 0x32b61e780391725 0x330e2e285cb1139 0x246a520c0bd1481 0x13341ef4ccb8312))) (q (q (w 0x15bc4d14ccf8982 0x2df600e8b7c9347 0xae2668c7530c95 0x1c5ee4cd38322) (w 0x3356362898497bb 0x27ba597c667165d 0x3104101820704ba 0x26742d149ef8342)) (q (w 0x224c2da881499af 0x22845a94cd99086 0x19f4333866096a7 0x213417e88b699b7) (w 0x7241014cdd906e 0x101c3034cdf80d6 0x5400680e099c3 0x1c8c3b5852099c7)))) (q (q (q (w 0x339e43788b319cb 0x128a674c5ef0afd 0x49a675c66508da 0x33b60a5814d02b6) (w 0x33be072829f0599 0x275626c89d508ed 0x65a678c2550c35 0x1c040cb4cf38452)) (q (w 0x33de30f86c299eb 0x16dc51ec5e51479 0x5d42b24cf98cc6 0x33ee27e86a282eb) (w 0x33f612582550c75 0x159a5f3c64117cd 0x2b5a67fc44b0a62 0x340631a863b045a))) (q (q (w 0x3aa681c3170d25 0x341616582c9008a 0x341e02a80590935 0x3426025804f0935) (w 0x3c29781011739 0x17c4493400f8036 0x1c2c1858107fe 0x19a41d98a3e9a17)) (q (w 0x19dc28d86ac947f 0x343e0b281449a1b 0xeaa468c8d10d5d 0x2c142b14d118e96) (w 0x146c28e8926960b 0x113c0094d13800e 0x1b145974d1588aa 0x15541fc85529a2f))))))))) (q (q (q (q (q (q (q (q (w 0x29260038a489a33 0x214a57fc00715fd 0x1c4c44853800e 0x1b3600386cc9313) (w 0x1b42005c0070015 0x1c36f46d1800e 0x1b5600386d48dbf 0x1c7236dc0070db5)) (q (w 0x1c38f471d800e 0x1c6600387188e3f 0x1c5236cc0070db1 0x1c1084715800e) (w 0x261e00389868423 0x2daa493c007124d 0x1c3944b6b800e 0x2f860038be08e53))) (q (q (w 0x1b4a650c0071941 0x1c41e46d3800e 0x1e0038cb8907b 0x32e603581c90409) (w 0x1d8a68dc2e71099 0x1f663ec8d1d8e4a 0x1c720bbc5cf02ed 0xa044934d1f8db6)) (q (w 0x72c2e885ae8503 0x1f40fe4d218ae6 0x1b8e36686e29a47 0x34960ca86db0e09) (w 0x349e38c870d0379 0x3302694c51d0d65 0x330632589870956 0x1d5c695c5170d65)))) (q (q (q (w 0x643c847578c96 0x34b644b801d0026 0x2daa697c6df07bd 0x34c61b4836f067a) (w 0x168a5c3c155170d 0x1272699c2cd0c8e 0x34d6237866d0206 0x16ba69bc1890571)) (q (w 0x19743298d398ba6 0x71e0bd81c69a77 0x49a131c2e504c5 0x307269ec0c70976) (w 0x1d7c2704c1d81fa 0x9544cf44e18e42 0x131c65089271532 0x34fe18e830b09b2))) (q (q (w 0x184c35684190c69 0x245636889149a83 0x876109821d0665 0x276a108c2110e61) (w 0xeec2d9473185c6 0x1d426a1c669039a 0x26ba6a2c5150a22 0x26be16b89630386)) (q (w 0x158a6a3c4dd142d 0x156a6a4c40d080e 0x72c2db455b8cd6 0x35363358d209a97) (w 0x2ad26a7c5cf186d 0x179463f4ab58cd6 0x1d1c1d54c7f8bce 0x28d43e74d518ea2))))) (q (q (q (q (w 0x2f408a4d5381a6 0x3bc07c8734817b 0x355e0da899e9aab 0x155a6acc0e71a5d) (w 0x19c44674d5b888e 0x179c2f18c369abb 0x54e0a98556986f 0x11226afc2d91095)) (q (w 0x145c28e83fb165a 0x2a1c481863b1a1a 0x2cb643385d90c1a 0x249a5bacb750b4d) (w 0x33439a4d618bea 0x35960da81e49ac7 0x30da6b3c4f510f9 0x1b7c6884d698baa))) (q (q (w 0xb841d089fa9a23 0x35ae33585b713f7 0x35b64588c230f9d 0x35be2f185e90d39) (w 0xee2c5803b0b11 0x35c62f385e30432 0x24c26b9c4650c95 0x123a498c7351aaa)) (q (w 0x35c39a4d5581ca 0x35de1db8d758196 0x5402b805319d9 0x1540288cec9af3) (w 0x32c0934d7b802a 0xa426bfc0d31afb 0x360610f82190ba6 0x360e1e884570525)))) (q (q (q (w 0x26926c2c0fd0229 0x49a4d2c05700a6 0x14c4d2814d02ba 0xd6c1f8801500ae) (w 0xdf20a6c21f0446 0xdf205fc039017e 0xa426c3c0d10192 0x12426c4c21f0432)) (q (w 0xd0c1b64d8b922a 0x19a42d781cb1096 0x362413785171116 0x1b0a6c6c5e70bca) (w 0x363445a8663126e 0x36362f2826f0bd2 0x267c6c7c0d31069 0xcec1ab81ad1096))) (q (q (w 0x17a433186c30b5e 0x222a6c8c5e70bca 0x364445a8517182e 0x17946c681550f9e) (w 0x305e44b8d810bce 0x87c45089090b15 0x24262f385e30446 0x2ad62f385e51569)) (q (w 0x20042d8814d1b0d 0x55c3d781550f9e 0x2ad4425834306da 0x9bc2f28d81116a) (w 0x27da0a6cd89112e 0x22d41a1814d035a 0x362455a884b182e 0x34c3e7414d9b02)))))) (q (q (q (q (q (w 0x5546c6c835182f 0xcec0d6836d133e 0x53433186c30b5e 0x225c6c08ab51096) (w 0x9bc2f385e50bd2 0x33c39a414d9b12 0xd9c18c87cf01ba 0x335436188b10676)) (q (w 0x9bc2f285e90cc6 0x36466c481cd029a 0x25ec18082950579 0x7a46c888b518ba) (w 0x362413781ad03d6 0x36446bb85b09b23 0x33ec3e74d778bca 0x364618983111162))) (q (q (w 0x178c2f483670602 0x198c3614d9384de 0x17a419d8343116a 0x364c41a4d958bca) (w 0x36046ca814d1aee 0x35de6c88834829b 0x2ad26c8c9570939 0x36240a6884b1b02)) (q (w 0x1c2c1178714829b 0x18fc33b81bf1a16 0x243402286130c2a 0x234c62e8b470d66) (w 0x219c2ec834313ee 0x143c0ed859304de 0x174445085b9029a 0xd0c4fb4d819b12)))) (q (q (q (w 0x17943358d4a9b27 0x360445a4d4b8bce 0x179410c85b119f2 0x212c2f382231002) (w 0x22d2400cd891a96 0x6b40f78c971b26 0x17946a5884b1002 0x5342878d890bce)) (q (w 0x33e606c8d629003 0xe8428789c110fa 0x5341d983b71116 0x3d4473414d9002) (w 0x29926b1c0831003 0x178c2f486c91aba 0x3606353814d1152 0x8cc5d88bad124d))) (q (q (w 0x190c31f867707f6 0x233c543863b16ca 0x219c2ec85c10c1a 0xd0c0a688a904de) (w 0x22c418988349b27 0x5443e78cfb01a6 0x9bc6c98c5c9b2f 0x178c2f48d969b27)) (q (w 0x122c5964d978602 0x233c359863f0b42 0x22a413785c10c1a 0x365c1b64d99829a) (w 0xd9c1808d8104de 0x19b4445826f1b32 0xb5a6cbcd931096 0x36761738d9b81ea))))) (q (q (q (q (w 0x22a42e0826f1659 0xcec6ce4b2d829a 0x365e6c9884b1b2e 0x21f4458845d160d) (w 0x1f3c06d83191b3f 0xc042f185e901a6 0x6042f68bec9b43 0x53445480830406)) (q (w 0x342a6d1c90905d2 0x80c44b81810a22 0xe8c35f80830d8a 0x22c445f8c8f0a1e) (w 0x219c2ec85e51b46 0xba41a0833d0ade 0x16f419d80db10fa 0x212c484814d1152))) (q (q (w 0x22d4332888b0cce 0x38c1e34da39b2e 0xdbc0a782e91b46 0x1994445826f1b42) (w 0xd9a6d1cd97116a 0x222c1378da31b42 0x368e6cb88b50cca 0xc0418883131ad9)) (q (w 0x367c6b6c5e30bd2 0x17a449983010626 0x369641a8d9f8bc6 0x199c445884b1b46) (w 0x365e6cb88b50cca 0x11742c487f70d45 0xc4c6b688b110fa 0x179c2f185e90602)))) (q (q (q (w 0xa5414b8d5e8fef 0x162c0c081f3056a 0x179c2f183670676 0x12fc23e4d5f84de) (w 0x21f42c486a30706 0xc041898d6d1162 0x179c2f185e91abe 0x10e431e4d5f9b2e)) (q (w 0x1b5c2be8c9f04de 0x53445485bd0706 0x1a8c25f8d6d10fa 0xc042f183131162) (w 0x1a8c25f847d0bd2 0xc0445085e30bd2 0x35b443e83131162 0x2bac45a46d79abe))) (q (q (w 0x212c6d3c3431b47 0xcec2f285e91b3a 0x17a429686c29b53 0x36a41b34dab8bca) (w 0x36a66cb826f0dae 0xd0c6d6cd9d1095 0x14d43614daf8676 0xcec6d788b51b63)) (q (w 0x36626d7c5e50bd2 0x1b1445a82930142 0x1f3c45884fd0d4a 0xd9c18083110626) (w 0x178c10f82191b5e 0x334c36a4daf84de 0xa5c5d687191b67 0x1ff44258b4b01ca))))))) (q (q (q (q (q (q (w 0x17642f285e91b3a 0x11740a688a910ce 0x1c640728db28ffb 0xa5c5d682cb197a) (w 0x11743fe83571096 0x35b46cc887d116a 0xd9c0ab830f0606 0x9bc43385d906da)) (q (w 0x36bc44b814d1152 0x1b5c4998dac8ffb 0x36a444587fd0676 0x1b5e6cb8d5f1142) (w 0x305a5a5c19f0e69 0x36a61b78d5f82aa 0x1b0c29a889704de 0x20d46cb85e50bd2))) (q (q (w 0x36b613787a10dae 0x212c17182a505b1 0x36b445a8c0918ba 0x1b5c41a8d9704de) (w 0x36b624582ce9813 0x20d44458da11811 0xcec6d34c098dae 0x16026d0c5e50bd2)) (q (w 0x4526d3c22f0466 0x20d407b814f05d2 0x36be1378da106da 0xa944948b4b0405) (w 0xa9416e810305c6 0x365c6d7884b05c6 0x2d2e60486d7106a 0x1eba6d7c2a5198d)))) (q (q (q (w 0x34c3e7815100fa 0x36bc4258da106da 0x20d46048b4b03ee 0x7de1378d970dae) (w 0x36841a186651169 0x16f461b88a08daf 0x17a4332885c9697 0x964493485d8bca)) (q (w 0x30de08482d69813 0x365e181830f0e3d 0xc4c62e4da1999e 0x36ce07a82dc9b5f) (w 0x86415e80d3066d 0xa6c4c44db58446 0x2ccc4bd4db78532 0x19b44804b33836a))) (q (q (w 0x14bc69a4db988ce 0xf9c2c5839e9b77 0x249a1cfc5e70bc6 0x36f618383e7862e) (w 0x20d46b881891141 0x36fe40e82d705ca 0x292a371c6e300c5 0xa42525c3a701ce)) (q (w 0x7de10f821903ee 0x8646e0c1db0521 0x1ff46c74dc3843e 0x17a435c85411116) (w 0xdb40aa87cf0bca 0x20740fb85d51142 0x1ae6137833b1b86 0x1a7c6da8da51115))))) (q (q (q (q (w 0xc0435c86530cca 0x17a41ab83671096 0x7e40fa826f0bc6 0xcec6e1881d03ee) (w 0xaf41808da88d73 0x222c4258d9f106a 0x1aec32986650cce 0x9bc2f285e90d72)) (q (w 0x370c40e81f903ea 0x32439a46b983ee 0x363e06887348ffb 0x1f3c6cfc0bd17ae) (w 0x367a6d2c14f02aa 0x59c14881fb03f2 0x86410f81f70526 0x194c4f385529b3f))) (q (q (w 0xc0435182bd097e 0x1b2c4ec883506de 0x275c19d8d9f0f9e 0x7ec0fa81f91b4a) (w 0x151c35c82930522 0x87c2f285e90432 0x7d60fb826f0bc6 0x7ee33984c70d1d)) (q (w 0x1d6c39c87230712 0x9c1fb8bb10892 0x17642c0857f0c7a 0x22a42b7826f10ce) (w 0x175445085ed029a 0xa4445880a10b72 0x87c10c86c50526 0xe260fa889703ee)))) (q (q (q (w 0x1ae62f2833b183d 0xd9c18983191b19 0x225c1c486b904de 0xc0434f473983ea) (w 0x178c2f483670eb7 0x225c1c486b904de 0x7d639c88b103ea 0xcec1a18c371095)) (q (w 0x1ce607b849a8713 0x22d24f3c14f0229 0x27da60fc1f51b26 0xc4c5324c378a1e) (w 0x29962f185e90602 0x17a41528d771b01 0xc040fa88b50bc6 0x7e41c48367198e))) (q (q (w 0x22d40fb826f1b12 0x307c425866d03ea 0x2cb419d8bb68713 0xa4405081f91b32) (w 0x7dc10f82190526 0xe2444581f5116a 0xe246cc888a83ef 0x86410f82930142)) (q (w 0x1a8a149c1f5116a 0xe2627a80d50666 0x7dc42583430525 0x27da0fac1f5116a) (w 0x6d41a18b331b5a 0x1340f681d683ef 0x7bc0f4858a83db 0xa4e0fa85e70bc6)))))) (q (q (q (q (q (w 0x86454783a11b05 0x7bc10f81ed035a 0x22840a688a903ea 0x1e1a596cd890526) (w 0x12243254bb78e3e 0x1dac17b82f30a46 0xc04391892706d6 0x155c2aa891d094e)) (q (w 0x9bc43385d90bd2 0x10e453d8611083e 0x15fc2f785f107a2 0xf3c1c18b131162) (w 0x2a3c1d0821f03da 0x7bc5a58b2d112e 0x22842b781f5035a 0x5344548d890526))) (q (q (w 0x15407a81d886d7 0x5340f6836b13ce 0x7d46c481eb043e 0xa4c5a588a115da) (w 0x7d40d68d8903de 0x16420f5c14d1152 0xe7a149c1ef03d2 0x178c0f48293072e)) (q (w 0x86414881eb03ea 0x7bc14841e9843e 0x7a40fa821f0432 0xa4e308892683d3) (w 0x7ac10f81ed1959 0x7a44508a8f0742 0x7bc0d6814d1152 0x87c10c829103ea)))) (q (q (q (w 0x7a63388690829b 0x35720f5c251124d 0xc6460b41ed8686 0x212c0d689b283df) (w 0x179c2f28ab50b5e 0xdae2618a4883eb 0x142a1cfc5170aa1 0xd6c6bc448981aa)) (q (w 0x279e19d8d9a8a47 0x2bb62f885ef124d 0x58c07b8a611739 0x2cb60c0858e9627) (w 0x20725a5c0370351 0xa6415a4c179212 0x331e14e82c8983f 0x35de28c86170d59))) (q (q (w 0x79a6c0c9890b49 0x2a3a6c1c18504f6 0x2d920dbc1b7074e 0x2f9c2464a8f867e) (w 0xcbc67d4be7882e 0x1f3a6c4c5e30bd2 0x19a40bb4d8d8622 0x3666143863c9b27)) (q (w 0x36aa6cfc3571b61 0x129c3474da58cca 0xc2c3484da98ce6 0x134c4934dab8cea) (w 0x36c62e98ab49b5b 0x352e45483a11a95 0x16e42e08ab51151 0x1ae636286b89b6b))))) (q (q (q (q (w 0x36326b7c4f51add 0xfec2fe4dc399f6 0x12fc18086a49b8b 0x372623c82b71b8f) (w 0x249a42ec6c510b9 0x17a46cf4dcb8456 0x28e26cfc6670bca 0xa0c1b34dcd8ce2)) (q (w 0x8b431a4dcf862e 0x374e1c189449ba3 0x163a6eac277124d 0x1a8a6ebc5e70bc6) (w 0x155c25f84d516f6 0x37662f185e90882 0x4626edc4570acd 0x1c5438542f585ea))) (q (q (w 0x377e1fc863c9bbb 0x13826f0c33b06d1 0x18d26f1c6910be6 0x37962f9868f07f2) (w 0x6fa6f3c5ed0c69 0xcfc38e4ddd9bba 0x32246ba4de9868a 0x233a6f5c16305ca)) (q (w 0x236c6b34ded94a6 0xd9c180812f0d46 0x359e2f185e906da 0x37be03e82e911cd) (w 0x1ebc6f780f31ae9 0x359c143828b103a 0xd0c4588d890f9e 0xda26b3cdeb1096)))) (q (q (q (w 0x35f40a34def82a2 0xfc407b81630a5e 0x88c1ad88b11b12 0x37ac6b3888b043e) (w 0x35ec6ba4d678d4e 0xb941f8822305ae 0x377c3474d7d81ea 0xd9c1838d130be6)) (q (w 0x18544e388670bb2 0x1a3a6efc6710d5e 0x1b1c6ef862b178e 0x19c435786870d4e) (w 0x11744ea4bc78a1e 0xce40b18bc693ab 0x359c6f5884b0686 0xfc46bf8146978f))) (q (q (w 0x35fe10f822306b6 0x58c24d89a51ae9 0x143c353821f01ee 0x359c6f5884b0672) (w 0x21f24d2cbc71116 0x1cd25e3c0db1aa6 0x354e08a8a611a12 0xaac2f385e91529)) (q (w 0x236c199838c952b 0x88c2f482190192 0x359e066887d0bc6 0x375c188896f1141) (w 0x34401b80390f9e 0x20d46b38ddf8e6a 0x33ea6f5c2e7103a 0x14c0a18127026a)))))))) (q (q (q (q (q (q (q (w 0x17a433581d30b6e 0x178c1f882230bca 0x3472093c0150bce 0x4a428784e317ce) (w 0x38422e88db160a 0x269443385d910fa 0x8641c48439112e 0x26942f182230bd2)) (q (w 0x18ec1fd88b1112e 0x22a43068a871a1a 0x37ac00a800d024e 0x269445882870676) (w 0x36173881d112e 0xd9c093c3011b85 0x2074143800d026b 0x20d42f185e905ce))) (q (q (w 0x364588897134a 0x26945308d670e69 0x3607a800c8713 0x3407a8c890711) (w 0x24ca006c8971162 0x49e2f185e9024e 0x225c4d288351162 0x225c0b1800d1096)) (q (w 0xe266ef881c801b 0xcec2978d79196d 0xe2409a83f10446 0xb9c40e82871b76) (w 0x269441a85e30bd2 0x1cd40608900826b 0x4d408a8a6117f6 0x30607e866d02c6)))) (q (q (q (w 0x49e4d281271069 0x4d6454866915a9 0x222c06081271095 0x3644b88b1001a) (w 0x3343e78d4710f9 0xc4c060c7350192 0x214a093c9a5106a 0x219c2ec82bb0306)) (q (w 0xe2601e8367068a 0xe2413d8b2710a5 0x219c2ec8127007a 0x20d41898671024f) (w 0xe26173881d134a 0x1f3c6a380d910f9 0x20d4189838901a2 0x29840934389934a))) (q (q (w 0xe240b18671103a 0x269441a831301ea 0x302093c897001a 0x49c08a8a6100d6) (w 0xc4c07a81630712 0x225c4d2800d106a 0x49e499884a8183 0x20d400683130182)) (q (w 0xf7a006c897134a 0x11746e440c1883e 0x16421c4c2970bc6 0x169a1e0c3c50782) (w 0x31243d743c5835a 0x1ae43e7896108ae 0x22c235ccd890d8a 0x225c35c89a5978e))))) (q (q (q (q (w 0x21f235cc00d116a 0xe263628d6f0712 0x212c1c489bd1161 0x3445a88971b3e) (w 0xd9a1c4c6b9106a 0xba440e828703de 0x58c46f846f1aa6 0x369419d852d01ee)) (q (w 0x324a0f7c85d1162 0x29443d746b98626 0xb9c6a9814f02da 0x207429680fd1a6a) (w 0xcec0f788350d72 0x49c42e88b11b4a 0x22c40f788350626 0x22d41c4888b10ba))) (q (q (w 0x305a006c897001a 0x342dc85c70b9a 0xe262e6800c83df 0xada42ec5c10019) (w 0xa5c2e388a10fee 0x2ad442581ef106a 0xe2440e885d1152 0x7d256ac00d0b72)) (q (w 0x22a456a888b0cd2 0x16e41c4881d10ba 0x7d60f78835001a 0x225c29a8d95133d) (w 0x2ad442581ef106a 0x16bc0d68389103a 0x179c0fa88b50cc6 0x16e42f2885d1152)))) (q (q (q (w 0x1d6c458400d801a 0x178c2f4833918ba 0x7d619d8d7c83df 0x7bc4258d5f06da) (w 0x22d42a382870d92 0xfb42a38545001a 0x22d428b848707e2 0x2f620f7c81d001a)) (q (w 0x3d42ad88a903ea 0xfb42a38545054a 0x22d428b848707e2 0x7be0f782e9001a) (w 0x34641b682810f5d 0x26540a78161083e 0x1acc4aa8d7f04aa 0xd0c07189f7118a))) (q (q (w 0x2d1c0f7884b11a6 0x151c2a288670bb2 0x145c24383f107da 0x1a720f7c00d116a) (w 0x21c21c8551097e 0x1ebc08e80930e6a 0x17a40aa81570f9e 0x21e006814d0bc6)) (q (w 0x178c2a98dc706dd 0x21c0a341f5801a 0x110457f40878296 0x35b4187887d17c2) (w 0x1acc4aa83670c2a 0x145c43385d9118a 0x21c0fa4281801a 0x27243098dac810f)))))) (q (q (q (q (q (w 0xc4c3f489790986 0xd1404388b10ce2 0xa1c36482810676 0x151c2a288670bb2) (w 0x20d424383f107da 0x22d428b8b4703de 0x3d4043c81d001a 0xa0614289d883eb)) (q (w 0x56c0b087cf0f5e 0x38c0434389829e 0xe240fa884b11a6 0x3445a8517103a) (w 0x168a043c1ef106a 0xe2651c81f58c7e 0x6b445483ed8c1a 0x3428b8d9d1b62))) (q (q (w 0x2f646a589948a8b 0x145c2a2833b118a 0x63415a4545801a 0x1c2c38a86d1061e) (w 0x265412a859f037e 0x39407388c50d66 0xa5c46989b30686 0x145c5a388670bb2)) (q (w 0x1514425418d801a 0x22d404381db031a 0xae2043c1ef106a 0x6b45f7818d852a) (w 0x173c450818913e2 0x377a0f7c2fd106a 0x3d40f78c7f152a 0x7be17e88350cce)))) (q (q (q (w 0x3546eb8dd310f9 0x175c10cc2191182 0x2fbc6df818c8a8b 0x6b417e883501ea) (w 0x6366b888a113e2 0xada3adcc730019 0x24c414a80d11b1a 0x63242ec1c911ee)) (q (w 0x1f3c1ab81ef0a8a 0x20d440e82870eb6 0x63604382fd010e 0x36720f7c2fd010d) (w 0x199c1ab80f510ba 0x7bc41a818d05ce 0x357c006418d810e 0x25aa2a2c83503df))) (q (q (w 0x365449388a9045e 0x10ec2a9850f0a22 0xc04351891d097e 0xd042a2836f1bb2) (w 0x178c2ec85e9067a 0x340c6884b10ce 0x21f22a2c287106a 0x1f3c25f8c2311b6)) (q (w 0xdb418081550d46 0x17a4143854506ce 0x2dea2a2c00d0bc6 0x12fc49386a3098a) (w 0x17a42aa85530876 0x376443385e30bb2 0x1444493485d801a 0xa0c19e885d0a2a))))) (q (q (q (q (w 0x17641b78369049a 0x6344258dd910ce 0x24c6ba485d801a 0x12fc2ab84390166) (w 0x7bc42e83010d46 0x20743d7816100fa 0x178c2f4854502de 0x26940068835029a)) (q (w 0x332c4504545906a 0x634425881d0432 0x2074143875b0f9e 0x39c36a42198a8a) (w 0xd9c0ee899e8eb7 0x15140c681268f5f 0x21766678478824f 0x17645d688b90e3e))) (q (q (w 0x117414b800d10ce 0x22a42e98c96912f 0x21f44e083a1112e 0x49c6b6830f0606) (w 0x212c04385e70bca 0x230610c8545031a 0x249a48ec1bb1495 0x17641a0835f02e2)) (q (w 0x34e22ecc00d10ce 0x6b444b88a90cc6 0x179c2f285d9133e 0xc3c00685110a2a) (w 0x49c6b6887d0606 0x15140c6884b010e 0x168a043c8c10432 0xda2093c25104b2)))) (q (q (q (w 0xb9416f833b03de 0x21c445866d01fa 0x27c40bb88a0831b 0xb8451c81ad1152) (w 0x179415b82950c86 0x21c445866d01fa 0x368c0c688350676 0x222c33685e50bd2)) (q (w 0xb6a0bbc33b010e 0x5dc40e82e718b6 0x21c445866d01fa 0x5de19d818d106a) (w 0x8662f285e915d5 0x151645a89f5056d 0x21c445866d0432 0x8660c6883502ee))) (q (q (w 0x20d410c83570a89 0x20d20bbc177031a 0x5543e780d31266 0x222c36b800d06d2) (w 0x5dc425818d810e 0x21f44fc87ce82ef 0x3406d80d31abe 0x6b40da81348433)) (q (w 0x20d209ac5e70bca 0x116c58342198432 0x29922a2c5e30bd2 0xed424f86650d92) (w 0x26e22ecc00d0a8e 0x72449481fd052a 0x178e035814d05ce 0x3242a285d90e69))))))) (q (q (q (q (q (q (w 0xc04043888b01a2 0xc443e783131162 0x5dc2a2cd6d10fa 0x1b5c46b41778432) (w 0x5dc07180fd1096 0x5de043888b0432 0xb7c19d81ef1385 0x21c445866d05ca)) (q (w 0x169445441ef903a 0xb241d083b30c8e 0x21c44581350936 0x4d636b81770a1e) (w 0x212a10cc0871116 0x222c41a81ef026a 0x363a09ac81d010e 0x21c4458d351736))) (q (q (w 0x1ff20f7c1770a1e 0x55c61445d981a2 0x30e432489b68bcb 0x7bc10c884a8bcf) (w 0x207409a85e70f9e 0x133c4bc4135801a 0x3074599884a83df 0xe84043888b0a1e)) (q (w 0x19a40bb88b51152 0x119c24d849d11ba 0x222c40e813510fa 0x4d60bb850f010e) (w 0x21c44585e30bb1 0x15140c64219826a 0x34c41a82191096 0xe0c1da83ca831b)))) (q (q (q (w 0x222c6ba847d00d6 0x4d42ab8439010e 0x6343e784d102aa 0x179c41a4135801a) (w 0x340c687cf026a 0x23742918cf8826b 0x21f42338c1d0936 0xfc4111821f026a)) (q (w 0x5dc28780871116 0x21e043888b01ee 0x4d604385cd1039 0x5de09a8db5010d) (w 0xadc2bd87f71141 0x11ec41a82971236 0x117404385b901a6 0x6360bb884b1116))) (q (q (w 0x179c41a85c71211 0x4d400680870b72 0x246c0358ba6801b 0x21c2dc814d0bb2) (w 0x20d436b899f035a 0x343e7818d01a6 0x3609a81771096 0x228209ac5cd010d)) (q (w 0x3443e8d690b8e 0x3609a881d010e 0x1c72043c41f0c75 0x79209ac74d030a) (w 0x5361d580430092 0x5de21084190c75 0x6361b783151bd1 0x18dc5b085f11a25))))) (q (q (q (q (w 0xcfc1a286ab0c76 0x1854571421995a2 0x2e433b8d0d0c96 0x1d2c36887230e26) (w 0x11c1b9814d0e8a 0x87c5f38086843f 0x345a10fc48d15a2 0x354424842238a6a)) (q (w 0x53465f808687e3 0x123402386df0e96 0x22fc072845d117e 0x39c36f40878282) (w 0x15163628abe8a47 0xd9a2eccde91a51 0x178e15182f305de 0x17a63de8bef0fa5))) (q (q (w 0x1784107871b0c95 0x7840c28a48841f 0x1d8c27146d794f6 0xf64271471b8e4a) (w 0x1f3e65f848c8e6b 0x154c20b84c10ea1 0x11742aa848d1a32 0x1ff65b085568fef)) (q (w 0x16d467785dd1a5d 0xbcc151481d836a 0x79c12581c085e7 0x1240f1483583c6) (w 0x219e3af84e29097 0x21f60cb820b0545 0x1a8c445c66f0d59 0x9c14381e6912f)))) (q (q (q (w 0x19d434848a1804a 0x79410481c09153 0x22c641a8cf3032e 0x824117834b06c9) (w 0x82e67981970416 0x1aba1b2c37317b9 0x344245ac6790b3e 0xd0c0fb82cf0366)) (q (w 0x1174248841d17e6 0x78c67981e49183 0x24a61fe8bdc9213 0x22b2498c02517b9) (w 0x269616e866b0cce 0x26e62ed85e11425 0x2d1c5b5818d06d9 0x20b41118838831b))) (q (q (w 0xaea532c823106e 0x2ad60c48a958622 0x2e7c5a2841f124d 0x63c15d4ad586ea) (w 0x12ac0604ae3861e 0x3066f486b10d66 0x2e7c45e825915a9 0x1d245b5821e95ab)) (q (w 0x2e4325856f0756 0x5045a3890d122a 0x12ac1ec848d008e 0xe1c1fe88bf08ba) (w 0xd9c6c18de895ff 0x6340a8812f00c6 0xf7c3a686e716d6 0x1c844338b470282)))))) (q (q (q (q (q (w 0x6140f048678282 0x3045b581c1160f 0x87a060cb470e22 0xb9453e421f850e) (w 0x34a41a1821e94fb 0x87e433841f0746 0x1d1c05c8b350755 0x107c1ef87510dbe)) (q (w 0x87c0238b9f0ce2 0x11e41fe814115fe 0xe1c45f848d008e 0x178a10fc45d08f6) (w 0x192c05c86db050e 0xc8c1b345e38ade 0x834104825110cf 0x18c14281e10382))) (q (q (w 0x1c4c3738579106a 0x1d143a5864b0e4e 0x178c68883ab0172 0x12342f1c0470282) (w 0x7840c288668e4f 0x192c161829d16d6 0x3444395856f036a 0x50439380e50db6)) (q (w 0x1324263848d008e 0x22fc22e83d90956 0xd6450342c3870e 0x226a393c6630c3e) (w 0x324a395c84305fa 0x192c660830505ee 0x2e41d584e30ade 0x1c8436f87470ebe)))) (q (q (q (w 0xff40a083df0ea2 0x11ec1c3804708f2 0x5ec54642f788ba 0x3417282a5134a) (w 0x219e06987d28ebf 0x23bc49a875f0f79 0x38c43386c50cfa 0x105c634475f897e)) (q (w 0xb0c17b8935883e 0x22fc10f847908f6 0x29ea17bc45d091a 0xd9c1a581b104b2) (w 0x192c33a868b16d6 0x1d3439986df0172 0x11c2b783a307be 0x2bfe49a8d50934b))) (q (q (w 0x2dee20b841f1bcd 0x2e9e0a58cbb0d85 0x20744d24bc786ae 0x35424d2c0470746) (w 0xb0c17b89a516f6 0x11e41fe8141043e 0xe1c45f848d008e 0x344210fc45d08f6)) (q (w 0x2e4005820f103a 0xf6c1ee85df0c96 0x5041c3821f0bc2 0x11c23c847b07fa) (w 0x2e45f845d091a 0x34341d5859b0c95 0x18a107c3d90956 0xe8c0c688b102a2))))) (q (q (q (q (w 0x1d84107899309c6 0x1c243a187070dce 0x1cdc3a0873f0e76 0x5045ee838b0172) (w 0x636246804707fa 0x5040c680e517b9 0x1174246804707fa 0x7020c6c8a1117e)) (q (w 0x8c438981e10b3e 0xc5c20f869107be 0xce4338820904f6 0x6342638ad5173e) (w 0x11c1fe8141168e 0x63645f845d091a 0x239a107cb850b61 0xcbc02e87bd05ca))) (q (q (w 0x219c2ce89111212 0x264c25584c90c96 0x1c1c25f845d0746 0x87e1fe838b0e82) (w 0x19ec105820d15c1 0x192c3af828502a2 0x22c43aa83d900c6 0x38c22e821f0756)) (q (w 0x3374532873f0172 0x5040238bdd01ca 0x1cdc3a187090e5e 0xe2c3a086e70e0e) (w 0x394532872b07fa 0x11c1fe814117ba 0x836172895a8417 0x1d5210fc6dd01d1)))) (q (q (q (w 0x12ac1d5864b0e92 0x228410542c387b2 0x63422e848d117e 0x9440cb81e08417) (w 0x2dac1b3834b0412 0x1c1c32586750d16 0x1d0439f872f06f2 0xe2c1d180b90e6e)) (q (w 0x11c1fe899317ba 0x65e263845d1142 0x24c40da898f17b9 0x65c0728aff05ef) (w 0x5040c6820b098e 0x11c23c847b07fa 0x2c45f845d091a 0x6361438ad08017))) (q (q (w 0xd84694400b8016 0x249c20b841f0aaa 0x249a0cbcb4704e2 0x1c62105c3a30362) (w 0x34a41a28339928e 0x7941058d51083e 0x19ee5a38d83032e 0xb1c38e818503c5)) (q (w 0x107c6948349068e 0x39436f86db199e 0x117424680470cf6 0x65a33dc4c1117e) (w 0x301c031419784f6 0x333c10586e71b4e 0x5042b783a30dae 0x1b9406046d78982)))))))))) (q (q (q (w 0x55c1a280630dce 0x105c20f85551a52 0x2d1c0cb86d71aa2 0x22fc22e848d008e) (w 0x3060a0867b0982 0xd1c1638b070e31 0x155469480a30692 0x1b546678417083e)) (q (w 0x30407286e30dbe 0x123402381410cf6 0xb82051c8bf08ba 0x28a060c33b0cba) (w 0x2182051c38707fa 0x1d342f1877505e2 0x192a0cbc9350282 0x22e404345e385e2))) (q (q (w 0x65c07286df199e 0x5041c380a3050e 0x1174246804707fa 0x134426784c1117e) (w 0x1bcc00180e8810f 0xff40a08ccf1326 0xc17b40a38982 0x24d44c98d510146)) (q (w 0x11c1fe8141010e 0x130445f845d091a 0x65e06987cc810f 0x1344043867b9066) (w 0x117423c847b0016 0xfb45418bd88017 0x10f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,76473781931089843005554720),(5,3837346153531020050473),(6,235),(7,127008694263955),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(20,515044718053547161499015979150),(29,71335183677961894102401192),(56,936835043887792261),(67,55617339886213689806479454),(79,67102983767830900373586054),(81,17614299425298978765985462970919084038),(94,101165808377992),(95,896324638614970502),(96,9076820501996967739455),(98,100067639189659),(131,14899929223),(147,468430992672546863),(154,17614319690372888063741565640026431525),(156,8154397717272777048200),(160,67),(166,98531291680769657035685929),(169,436899746758762513),(183,1139548151658323985),(184,53332018831392),(185,9335097462319832539309),(186,1153045214430617760),(187,57180980633648),(198,7181500457),(201,10773132750418941878276),(202,10773348923201055662084),(203,12147580956),(212,810742502202318980),(213,8523422683936004055175),(219,463926292795170823),(222,10846928735012546469894),(223,10847144907794660253702),(224,10847144912193109417990),(227,8634116660276118233255),(234,609136625549358428175966994566),(235,1035923583082487942),(236,1035927981531652230),(244,69827377856572),(245,2150158270771006118244577152696359),(246,69827377815607),(247,572025878663045180),(250,554003234286264358),(251,4685941425714160394281),(253,68726725238869),(261,144296839210555928168030771995941166981159),(262,9408663735841429176470),(263,70126220825214540153864254),(264,38085074311363111413989420),(268,2576123541720815721441772662415408),(270,103915929854108),(271,1823987537442652166),(273,140204712927415),(287,810740302977540228),(295,468430992873758767),(297,30239925592079),(299,999885439275024526),(305,1107986125795221654),(308,68010157747887788702957702),(320,238713322386726929),(329,2251609940426824538008949281472556),(337,14905230450026009223186),(343,9224227824150620029085),(353,252569994591212212169598189574),(362,105014636109975),(363,855785096552431766),(367,9076653869361651949718),(377,14905252968024146075666),(378,1270064577169817627),(379,17282053281004062463399841271317151750),(381,981889732597473426),(382,17114259637),(402,8633927506343123763357),(405,68725651431484),(410,138551150149788),(412,262474118076966323544475885574),(423,9408893424920318804130),(426,563009332753956893),(434,3689691126247949647876),(437,21104030009139818081447655068085469228),(440,80273342496835),(444,213861857525859),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(452,4685968447862754492454),(453,1459221259950268420),(454,1139548160517439581),(456,112713230590085),(463,572010485164728400),(468,1468220762757849094),(469,1468229558850871302),(476,122060220784775),(478,1035945575865442438),(480,1062975419496824969),(482,752161617890566214),(483,101166412464278),(495,15053020595190753755202),(497,923326993851793540),(499,2535563670948496279326199804018734),(500,932334193106534532),(502,572014334193680422),(503,986377388634980484),(504,17614339972785212019921104479910543366),(505,119860593524899),(520,16913375373),(534,628941247698974383220416757902),(569,981902380739747986),(580,9298167940976811352268),(587,569517405619501529370367164550),(589,122060220711062),(592,17114521735),(598,6376087637),(604,9371954918370892693659),(624,2150173130585465956269840052797468),(644,1135030266232471708),(646,53332622876701),(657,123615875086332472095555588),(674,9408979023552627589310),(685,8523224525002509721750),(696,12147802196),(706,468429892825489444),(728,1071984270166769830),(730,495452590638030889),(748,122106193749526507837579308),(753,441397847553171506),(754,53330475032593),(755,53332018634781),(756,53803323994527483543601180),(766,13429788191944442740780),(771,130307430383788),(772,138554371571884),(781,13503584176538181550126),(785,139654017630414),(786,131407076245678),(787,139654017433774),(829,7181074460),(842,70126220762173494038659208),(860,68723637919785),(863,1153061708313116862),(864,113260906021007),(870,1751936540138848260),(871,9297861642867714990162),(872,1769950938648330244),(873,2545947952736230367238),(874,1787965337157812228),(876,1751958533056086060),(877,1823994134176776196),(878,3318039),(879,1842008532686258180),(880,3984965149814021595204),(881,2435051291319650533380),(882,3318025),(883,3350793),(884,3350797),(888,139646433132596),(889,3350807),(890,3186971),(891,3318043),(892,3350811),(895,3318049),(897,3252517),(902,3252519),(903,3285287),(905,3350823),(906,1769972931565568044),(907,14646976032994075500562),(908,1783483730447679532),(909,2515281263158786803703400460992540),(910,1819512527466643500),(911,1842030525603495980),(912,14352044320389790793794),(913,14499618272979467206722),(914,14794766178158820032578),(915,1153061709319823535),(916,307041168527758110209454997532),(917,1008905830789808182),(918,3350845),(920,846777347407683748),(921,3350847),(922,105181121531399714988720156),(924,14899929286),(925,3252549),(926,3285317),(927,3318085),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,218259904036963),(936,14610298737421724516418),(937,224307217989731),(938,222108194734179),(939,544472392338743929706584993514618278592562),(941,119989097627488584571437060),(942,3318097),(946,3318109),(948,3187039),(950,3318111),(951,756685010740740136),(953,15053110685878018850874),(954,14905536733288342437946),(955,1026900988382969956),(956,954843394345042004),(961,1134987379439861884),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,1008886589873487968),(969,810728206269186100),(970,657604719426961424),(972,70730683699002957085638806),(976,12818284592),(977,4612176960270029594628),(983,2287666511357753499685),(986,1153061705090981983),(992,69521167673649961752740008),(999,98531217857769513719308294),(1002,490945691871838240),(1004,20605184100368234344513846969725632540),(1006,9261373532570748764310),(1008,631423777755100336306609701014),(1009,486445941139087401),(1011,3984965149812410720297),(1012,572025879535558743),(1015,68725987008597),(1017,8560320698774741164228),(1019,980480551227332701892322541600),(1021,1153060607592603709),(1022,31435797989182994966487072),(1024,123707407655048),(1026,8781695141208258961583),(1031,1139534415078768836),(1038,140213118500505720982149428001397092171780),(1043,138548934582325),(1050,727940178934492589958258294790),(1053,1491011),(1054,262463237818372264577114095620),(1061,3837242545447534395399),(1065,262463237818372264577114382342),(1067,123707407384711),(1069,8560329705973257527462),(1070,123314344747331700847657026),(1071,8560329705973257527465),(1073,9408893443614701092999),(1075,139650124464156),(1076,455617248347862546894679744606),(1078,9445872513899875238061),(1080,9445872513899271258316),(1086,8194816467083355486296141260275716),(1093,137997233012830),(1099,76473265944723366846775390),(1104,57179235491845),(1108,68726724984891),(1114,4685936904520669290535),(1116,463924093772251215),(1117,126456051867702),(1118,69827377741886),(1119,51682885672982),(1120,21103604038919223993065111063061741572),(1121,563009333223923780),(1122,69825297276990),(1123,140202162667727),(1124,3837386676579804168214),(1125,1416241616446957777358985134688689933623803908),(1126,1071984270166614182),(1127,69827176489022),(1128,572017629976780822),(1129,69825297047574),(1130,51682885394454),(1131,34088551882774),(1132,1153061709319864540),(1133,6174728277),(1134,1148539965200285846),(1135,17114521810),(1136,116558367064148),(1137,123709488226454),(1138,981885336094474395),(1139,123707407384712),(1140,495453140528439366),(1141,12950091770787864870978),(1142,1153061709319733436),(1143,9408979012007419617453),(1144,6641503475754548756532),(1145,60480052396080),(1146,1148519072331514006),(1147,1148519072331612310),(1148,1062975421309026473),(1149,1040457422433869993),(1150,9076843046387410722982),(1151,127008023134358),(1152,135255031472338),(1153,572017632124526614),(1154,123709354033357),(1155,1153061709319864508),(1156,722988418703555085364703068164),(1157,15101255815),(1158,69827176415287),(1159,1148541614467235975),(1160,1148557008301686972),(1161,1026943867390058592),(1162,2435213424755130548228),(1163,855770251199168654),(1164,5637570588),(1165,3691421732),(1166,468430991934283783),(1167,92364614303784),(1168,140202162569366),(1169,100061195714612),(1170,69825901232176),(1171,262470492037476332793191841836),(1172,30226576895548098724544516),(1173,968383332164452484),(1174,9408695262688423854230),(1175,7010591510957722353799),(1177,4026982453),(1179,12818186272),(1180,98966583279668),(1181,101708449873960),(1182,833251696594714652),(1183,127557107761288),(1184,1053947328648847525),(1185,101712006660136),(1186,5839167556),(1188,1108003719122149526),(1189,1044936279962443912),(1190,1153060607593250925),(1191,1053968221987332231),(1192,9408852891972372971662),(1193,123709488152726),(1194,69825498669118),(1195,950360688727212182),(1196,1139534415481462938),(1198,5704810547),(1199,1148557008301629628),(1200,140754602959056),(1201,631420148985217471730276384918),(1202,77379886544987041975279776),(1203,10134519894),(1204,7932928714643804045462),(1205,3837386668332997222436),(1206,1143997327339405366),(1207,55529364168745),(1208,68726255484988),(1209,563017030140600349),(1210,4026867744),(1211,10805018672),(1212,69827377725500),(1213,69822679760934),(1214,53198639728297634123858056),(1215,9224322400842373619866),(1216,1044961022799683748),(1217,5570527285),(1218,9445881522749001547998),(1219,32040260876468462655946756),(1220,2150190453584585897409895756611588),(1221,76170960756909156876255428),(1222,9335106447525834768546),(1224,32989040255012),(1225,262473514794756239832709087236),(1226,572010484829143110),(1227,139102919516317),(1228,9335097462319832735940),(1229,9335160511064610136211),(1230,54429986775078),(1231,34088551882790),(1232,9335106447525364908189),(1233,3837386693623106936873),(1235,9224412492627606724791),(1236,71335183677961888196108370),(1237,3837377660034230853670),(1238,454892702644117542),(1239,5172593862300327173842513933123734),(1240,69827377856604),(1241,69822679785510),(1242,5132058759699407531524040141357188),(1243,53332018872349),(1244,8389484597),(1245,9445881521099734106327),(1246,8389058613),(1247,1026920778988101686),(1248,51682885673030),(1249,4161085472),(1250,1148555905367113890),(1251,8389607469),(1252,68727664451629),(1253,4686036011750017957937),(1254,135254628819094),(1255,53332622442513),(1256,68727664844892),(1257,8191210155471317213334),(1258,563017029469773901),(1259,11878776864),(1260,29140279623709),(1261,846777897297813668),(1262,1044961022798503973),(1263,8254881845),(1264,68726725247061),(1265,4612172464368527114300),(1266,563000536661000252),(1267,101167352037439),(1268,9224371956933029675165),(1269,1148538865957093533),(1270,1148538865957134493),(1271,38884624962770200765417829327782944904),(1272,55528894308390),(1273,9335097462319832473764),(1274,69825297104947),(1275,572008833883758630),(1276,436900846605959197),(1277,609126650398519927660924878935),(1278,1148555359906676919),(1279,9224480046622621188243),(1280,122602056810528),(1281,108308070047826),(1282,499952891126595616),(1283,9445881522749001547966),(1284,572010484829167686),(1285,105007051751446),(1286,6715317457704702353462),(1287,30240126844950),(1288,8560320698775009263749),(1289,68727664902197),(1290,62870525954606529082695816),(1291,68725651243061),(1292,1148536116573552735),(1293,9076653869361651695667),(1294,9371909852130196578344),(1295,101165137272968),(1296,1108007568553975958),(1297,311992929939422362203222278210),(1298,139654017376430),(1299,32988100558865),(1300,572025878663061559),(1301,1013430876867526816),(1302,130299510718512),(1303,486445941139071012),(1304,117109263745064),(1305,495453140528291910),(1306,68725315903517),(1307,9445872477612233072813),(1308,69827176489054),(1309,68725181661213),(1310,9408915964908889538722),(1311,127008694296791),(1312,135254360244371),(1313,118210789040275),(1314,9076694401758298259591),(1315,131407076245695),(1316,314470321470415540720478142508),(1317,3837386685925653004295),(1318,4685909891720273322016),(1319,1035926878865449012),(1320,4161011729),(1321,554003234286264390),(1322,1153045214430601376),(1323,1153060607928934560),(1324,1153045214095081632),(1325,118209849516195),(1326,68727664844860),(1327,9076838540034976899143),(1328,101165808402565),(1329,896273507364388902),(1330,6641395388264651079732),(1331,1035944471051493460),(1332,9076843046387410083975),(1333,1022420481855627428),(1334,9408884439714383601799),(1335,8781690634858913120422),(1336,9445800442560800989344),(1337,1013430327111630998),(1338,1148541614467629206),(1339,8191210148874247389329),(1340,5192928278685214803058177340702882),(1341,495453140528439334),(1342,1040435979809628310),(1343,1044962121102721159),(1344,1148541614467727510),(1346,8560113498003617153156),(1347,572016533284118576),(1348,9408965512753543889007),(1349,9408965512753543241791),(1350,631420148985217473379543826582),(1351,8523726907),(1352,1071978770998018193),(1353,6494006103054195196039),(1354,3557064733),(1355,1153045214430232671),(1356,69827377872958),(1357,1135007172124975158),(1358,1135033560404377661),(1359,125356406022196),(1360,139653278580841),(1361,633902378211967181993612247202),(1362,125356540239926),(1363,138553766936681),(1364,125358553505876),(1365,98966516506685),(1366,522466313918402277334697787524),(1367,9408979013657022865618),(1368,824251100920053800),(1369,824257697989820468),(1370,55528894308381),(1371,454896551270432809),(1372,68726255165481),(1373,69825297080375),(1374,46733808074805),(1375,9445881522749001416894),(1376,131398888128560),(1377,131407545172016),(1378,752191854459879465),(1379,15053020599039849799746),(1380,495453140394049613),(1381,1130538760830238870),(1382,563007134804648013),(1383,9408965480865357799581),(1384,7181500464),(1385,9224227824150620070045),(1387,307042076661112988414421516332),(1388,34088551628819),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1392,5963285945831363328468749115490310),(1393,6778429485),(1394,1148557009039925461),(1395,130307430523052),(1396,4501496501875354673202),(1397,9408965512754617835710),(1398,269902968825080357342314709038),(1399,122604070322238),(1400,1148553159339819206),(1401,3837386691973973729321),(1402,3837386693623241170985),(1403,936862535100989575),(1404,139102516822221),(1405,69825901404230),(1406,69822679752751),(1408,247725470047715335),(1409,1144034165945630846),(1410,8302034746646521880658),(1412,130299510718544),(1413,114905475432480),(1414,7181500496),(1415,486445940736655439),(1416,968383331761438748),(1417,8523409194030191804578),(1418,138553766772803),(1419,16912310332),(1420,69827377799228),(1421,8389484636),(1422,127556503273543),(1423,118211393142934),(1424,8389361723),(1425,68725651234845),(1426,9408965508355497582782),(1427,69827176046639),(1428,3837386691975785865248),(1429,8523702334),(1430,1062975421309026341),(1431,1153061709319749815),(1432,58830852235300),(1433,4685941425713019543593),(1434,549495786166698034),(1435,68725651120160),(1436,4612154448320146350157),(1437,563007134804615245),(1438,468430992672219143),(1439,486445941273698340),(1440,105007051849766),(1441,486445941273698372),(1442,8523702366),(1443,8523595835),(1444,68725986992181),(1445,98967590600869),(1446,1153060609606778989),(1447,572024229395554336),(1448,108312969494662),(1449,1026940575633997924),(1450,127008023158934),(1451,105011884277854),(1452,12683968544),(1453,9076766462650871070886),(1454,118207567093831),(1455,1108007568553697430),(1456,468429892288651341),(1457,58830852235332),(1458,69826370846779),(1459,8154420226473410658320),(1460,70730204196258027511496836),(1461,1819512527466668073),(1462,981902380337037398),(1463,118211594346631),(1464,463926292258414633),(1465,131400163344478),(1466,67103315764164038528655398),(1467,122060219670551),(1468,1044962121573073032),(1469,563007134804598855),(1470,8634058124478226407589),(1471,122408425186410819356295234),(1472,119688342092277903713206338),(1473,1004420928631717972),(1475,68725987065885),(1476,103366442524835),(1477,609136625549340423124380074134),(1478,68726725247067),(1479,127008492937366),(1480,1044949476047986823),(1481,8560316187477793636484),(1482,127557309087877),(1483,8560316187478465282246),(1484,77380661434351023514378446),(1485,122060220588167),(1486,8523395679379461947524),(1487,69827377872990),(1488,6493974569610130817159),(1489,139654017458350),(1490,3837386693622704234528),(1491,631424986976103888759909777558),(1492,1468220762757849127),(1493,68726255427661),(1494,56628540227631),(1495,463901001544548359),(1496,468430992672694351),(1497,130300517253180),(1498,140202431144134),(1499,1652879341253935148),(1500,1153045214564835488),(1501,140752589545632),(1502,572016533284118608),(1503,633902378359595182179011248302),(1504,756685010942066728),(1505,828761848514084904),(1506,619044376919506660841263349906),(1507,631424986976103888759440015510),(1508,1044961020786016365),(1509,1108007568553951415),(1510,125355600715816),(1511,968382783885336742),(1512,486445940870610961),(1513,950348591616041092),(1514,101165808287879),(1515,12349218951),(1516,69825901346878),(1517,14429511775),(1519,9335178527112722612397),(1521,756691058860015656),(1522,92369513922600),(1524,125908847091925),(1525,125908847075538),(1526,59380540940324),(1528,135254830145746),(1530,140752589668572),(1531,572010484829167645),(1532,77380661294717441678770326),(1533,968375087236456583),(1534,8523224517305122979973),(1535,114362498449541),(1536,981901280825409620),(1537,123709958094993),(1538,1013431976714305681),(1540,2251609936497372893390938420232236),(1541,1148545463832297679),(1542,60480052568102),(1543,68725114380340),(1544,17114521813),(1545,1013431976714305617),(1546,1013430876867518624),(1548,116558769733716),(1549,70126147096801536703266948),(1551,32989308690468),(1552,1153061708312993982),(1554,7932955736241568268438),(1555,9408839372927153651854),(1556,34087612186641),(1557,68727664844853),(1558,69827176546359),(1559,1108007568553951367),(1560,69822679785494),(1561,1013411082570743943),(1562,77380661420849021262217422),(1563,1004372540053184550),(1564,3557179421),(1565,3691421725),(1566,139102651064525),(1567,139654017433777),(1568,8449455565305607004329),(1569,549493036112338997),(1570,14430101639),(1571,34088081924113),(1572,4160987153),(1573,1044962120297414791),(1574,9372081020260507680928),(1575,1013431976714674336),(1576,15053034108739421585474),(1577,140752589652176),(1578,32988570296337),(1579,1044962122512498852),(1580,1013430876397756576),(1581,12012978229),(1582,69823015346224),(1583,8523251547150365376678),(1584,1153061706366836926),(1585,1013431976714698909),(1586,1013431975909367965),(1587,138554371571901),(1588,60480119504937),(1589,131398619496489),(1590,68726725247029),(1591,127557309087889),(1592,15503909011),(1593,53329871110173),(1594,53330475188253),(1595,8154397743112306958472),(1596,968387732627292295),(1597,752158315597078536),(1598,101165808402567),(1600,70126147029243144514740388),(1601,9076622340864584368191),(1602,1108007568822427798),(1603,6510067729),(1604,101167351988359),(1605,70126147105816983369056424),(1606,1013430876397371487),(1607,47834460635158),(1608,752158319288533062),(1609,4161241129),(1610,76473782453557429170470960),(1611,9408911461862038323398),(1612,9408947464267556602022),(1613,110016271317446433922424869),(1614,123707407540374),(1615,127557309071529),(1616,2576128490155799620174094440783916),(1617,563003286044188704),(1618,727940178971584252433408524294),(1619,1040457421293019305),(1620,563003285440069692),(1621,8744693534779314937998),(1622,1044960472104222856),(1623,1053966022494265479),(1624,633901773896631326170330546338),(1625,549711270947254737214635131022),(1626,572025878662783005),(1627,122060220711095),(1628,8560118013149794607239),(1629,16040902799),(1630,391858251249369095),(1631,1468229559052197894),(1632,94295721447257509439898436353551808694102473471737860),(1633,126459138875433),(1634,1108003719927611575),(1635,34088820334630),(1636,121504558719036),(1637,55529028624425),(1638,1148541614467629239),(1639,123314344747336099095494722),(1640,15053092659383337893938),(1641,55528894382085),(1642,9408979023553500029150),(1643,4058752127206357917734),(1644,69521499588933697965695072),(1645,9408979012556504359090),(1646,1134976383651856436),(1647,8560118013149324804231),(1648,130307430424748),(1649,116560313417863),(1650,311992929976338370547801489474),(1651,76771438557433324471173196),(1652,468429893161033796),(1653,9408839397120100843670),(1654,67103426624814250410000526),(1655,47832447107091),(1656,13503584176538181550119),(1658,14315123789751604518916),(1659,77078245480481981489201327),(1662,57179973738535),(1663,9445881507354093674656),(1664,2515291169097210980392989583048770),(1665,68727664771117),(1666,10256777048639016419346),(1667,122060220457095),(1668,122060220211335),(1669,17614380564842425028692158333682303012),(1670,69826371084375),(1671,8302034716959037333646),(1672,30830486412040401280090116),(1673,2576128491667288936085707345477676),(1674,8634089656273022886021),(1676,53332622811168),(1677,1135008822265348150),(1678,12876304794493026664514),(1679,262463237744553761983627837444),(1680,9076870067985376010409),(1681,6789194545579406164113),(1682,247607956756593339174915981316),(1683,262460819745340580137078677510),(1684,572017631654699070),(1685,572017632325853246),(1686,1008926177124515936),(1688,14905446626106859135008),(1689,4058752127205888016406),(1690,122060220588179),(1691,55528894382121),(1693,1071983716921057446),(1694,116010960257179),(1695,21104029996757394931255398484823957557),(1696,572024230133956687),(1697,8560329705974398263431),(1698,119687567288493311217205314),(1699,562996686692458525),(1700,1067476821644779680),(1702,1071983720276615337),(1703,1062976521022226645),(1704,262474119257666047147430658054),(1706,423386199232012307),(1707,463904850171043881),(1708,17614096576439607659654618920056406020),(1709,53332488224785),(1710,69827377815614),(1712,2535571103424878000936832075251758),(1713,123707407655081),(1714,3837386668332997222408),(1717,4827785482278566801817606686490711),(1721,549493036447842323),(1723,572024229798355023),(1725,8191336257911895941255),(1728,144297005627753958997277645950011090026500),(1730,968375087236645000),(1731,109412279885958),(1733,215426352397799705313294729220),(1736,74357129229043508522041494),(1737,130857387729111),(1739,1842030525804879918),(1740,59380607877161),(1741,104465954168998),(1742,104465886945446),(1744,2150175606465360032561456914800686),(1748,68726725271643),(1749,68726724976693),(1751,572025875844210736),(1753,1107986675685277862),(1755,2150190453584401461496005454520324),(1756,123709488275639),(1758,309517049676330112222436499502),(1760,97318457409577),(1762,13429788191944442781740),(1765,2150158270771006118243477641109550),(1766,69827377815646),(1767,8389115949),(1768,495453138984509485),(1769,13221158997),(1770,262470492037476332793191866412),(1773,9445746397716004733073),(1774,262474118076930293647676858374),(1776,12818284576),(1777,170161456337578082284215043043392762642460),(1778,563017031013433421),(1780,1819524075560099884),(1782,4685968447862754295870),(1783,34088887230481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744733,get4 s2744733 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744733 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213236bc1d30b65 0x87c5b5470785ca 0x17842ef864a843f 0x105c20f86348e13) (w 0x9ce13987188e5f 0x1d060c1830f0575 0x1c6a3a1c22d03cd 0x1ac43598677083e)) (q (w 0x218639f838a8ebf 0x22c602381411229 0x232a498c6150d65 0x232e0c482970306) (w 0x1d3249ac09300b5 0x27d435682f3083e 0x1c7a4a3cb450c86 0xbb4358427f84fe))) (q (q (w 0x61c48a46798cf2 0x79a4adc0470282 0xa644588025043e 0x87e023895b0572) (w 0x22fc22e848d08f6 0x1df464d86369163 0xb0c1c5859b0e7e 0xff422e84ab0c96)) (q (w 0xe2a161c2710312 0xff427187630e7a 0x1c6439d838a8efb 0xc4c3be82c30e77) (w 0x6241fe8c390606 0xa6c15c82b70306 0x11e423d88b10006 0x22fc22e848d008e)))) (q (q (q (w 0x2c5c18988ae8587 0x2c0c682c28efb 0x22c633382e08587 0x1d424adc4010bf9) (w 0x9ca4c7c4d9098e 0x1b8c0f1427384fa 0x1b5438c82730496 0xc2c60f42738282)) (q (w 0xf561ea873484fb 0x5044c4827303c1 0x11e4494847a8e6b 0x12ac17887729253) (w 0x12ae0c3891a85e3 0x12ac22e8ccb1251 0x39c07281410957 0xb0e16188bf0016))) (q (q (w 0xc0c1af83790ead 0xadc2aa87370e7a 0x22e420b841f0716 0x87c05180030536) (w 0x22fc22e848d008e 0x12aa10fc4cd0982 0x87a1bcc04701ca 0x22fc0a08379031a)) (q (w 0x117423d845d091a 0x87e161845d08f2 0x87c1bcc4cf08f1 0x87e00582c308ba) (w 0x1d2c4d58cbf19f9 0x1b6c39a871d04e6 0x8cc14d82990dbe 0x1f8c15c82bb070e))))) (q (q (q (q (w 0x624598814108f6 0x117424688bf008e 0x2daa005c00b043e 0x10d4361421f8532) (w 0x10c42542c38296 0x11401f81e28957 0xd9a255c4ab0922 0x138c1888c39043e)) (q (w 0x1d343928de90ec6 0x18f43b585490a42 0x1d041fe8ad70e46 0x63423c847b095a) (w 0x8fa10fc28702ee 0x87a019c58f0066 0x87e005814108ba 0x8fe0c1831b0575))) (q (q (w 0xe1c628829b0dbd 0x11e423d87e30572 0x10746c547358312 0xae439a83870536) (w 0x6240a0845d08f6 0x87c39ac1890956 0x2ea39ec00b08ba 0x1aa4668475781ca)) (q (w 0x212e16682cb036a 0x87e39e8ccb043d 0x1cf620c842118d1 0xaec58b81871326) (w 0x12b426c86870626 0x11740a0847908f6 0x1cd410fc21f0016 0x169a39ac00b08ba)))) (q (q (q (w 0x332c10f4989836a 0x22d4248421f8e6a 0x1dac37680e90a42 0x1d3438888350e46) (w 0xda239ac1e30282 0xbcc17787350a96 0xc01380250546 0x1d3439087370716)) (q (w 0x11ec1fe84ad0282 0x20d2151c45d08f2 0x1bbc01380250e1e 0x168405c80e9122a) (w 0xa8c20e84210922 0x117423d86470282 0x2184382887c8547 0xa8c00280010956))) (q (q (w 0x117423c847b07fa 0xbbe07c87908547 0x63410f82a30015 0x1cf41fe8ce48547) (w 0x37a45b242f38282 0x124413d8b6b0b3e 0x3a441a81e703c6 0x1c440018027004a)) (q (w 0x1d3439186ed1326 0x1c240a082f30a3a 0xff400584ad0546 0x3a622e847908f6) (w 0x24241c5873f0e09 0x1074248803f008a 0xbce00089930002 0x11ec25683fd01d2)))))) (q (q (q (q (q (w 0x50422e870908f2 0x3a6151821f0016 0x199c68083571511 0xa8e41c88230cfa) (w 0x19f4004c2870011 0x152c26682a310ce 0x117423c84d10a92 0x144428a850f0282)) (q (w 0x2c074851719ba 0x3e43c140e9843e 0x1bbe097836c8547 0x1c16331861f19a9) (w 0x1c3e39e818d19c9 0x1b7a39ac0e515b1 0x147417983df1142 0x1c3c1a187351656))) (q (q (w 0x9c01281e28e1f 0x1c3a012ccef0dbe 0x11e423d83fd095a 0x33920f1c14108ba) (w 0x18040d4470f8e7a 0x87c0f180e88ed7 0x1cd446041e38016 0x3411248358686)) (q (w 0x21860068964844b 0x26823ccc00d0f31 0x34192487d801a 0x22d6006898a864b) (w 0xd3a460c00d1281 0x344c6434f801a 0x24560068aa29213 0x258a4a0c00d1519)))) (q (q (q (w 0x340094963801a 0x6600680188027 0x218a00ec00d0039 0x345b44863801a) (w 0x262e0068a7892cb 0x32c24a7c00d129d 0x34657498d801a 0x269600689ee9343)) (q (w 0x2df24d5c00d1a29 0x340e349ef801a 0x3600689ae838f 0x78a4d7c29d0c95) (w 0xa742f14a798d0e 0xdb4160864a8bc7 0x942f18b6b0eea 0x1d3417987551a62))) (q (q (w 0x11ec2a584cd199e 0x87c22e818d08f2 0x145434380e90282 0x29e400585110a2e) (w 0x11ec26682f68583 0x6d46778a4b08f2 0x1a1c0748a790582 0x2b82160c14108ba)) (q (w 0x3bc17742f7845e 0x178e1d5849085df 0x1e0a3aac41d1aa1 0x19d44d7477581da) (w 0x1cae395882c935f 0x1f4a525c0130f25 0x339253cc7bd05fa 0x1c3a541c491083a))))) (q (q (q (q (w 0x1fbc00584ad0282 0x2a2622e847909b2 0x228622e88a108f5 0x2284544851d1325) (w 0x2c256847b0282 0x228622e847909b2 0x22824c9c3410e39 0x19ee10f8a350cf6)) (q (w 0x1e140da8cf11a01 0x923c2c8af0e9a 0x333c3c2847b05e6 0x144446d8549099a) (w 0x22bc0f185150a2e 0x1174160867b01d2 0x960a0821f0016 0x3a6105824f03c1))) (q (q (w 0x78412a82511531 0x1c720f1c671164e 0x17ec32582a101d2 0x3a62b785810d12) (w 0x3542127c68915d1 0x3a6002874d01d2 0x2e41278dbd0d21 0x19c40f180e90922)) (q (w 0x2e452483f081d3 0x37a432586af0542 0x117407481850af2 0x2b3428e874d0ce2) (w 0x50400584a7004a 0x236c22e847b000a 0xc1c38b40e99512 0x15e42be864b0d22)))) (q (q (q (w 0x11ec1c386d50956 0x1474338875101d2 0x117446d84a71512 0x2b340a0821f0016) (w 0x13740cb40e9804a 0x87c07488331636 0x12440da875481d3 0x117400280e519de)) (q (w 0x940748acd0282 0x7820cbc00b094e 0x78e1398719035e 0x1b542bb85fb135e) (w 0x1b540f1424f8282 0x12ac12741e38282 0xc5c0f1424f8afa 0x160431f8691060e))) (q (q (w 0xd0412d41e38956 0x2dac2118421035e 0x1b5436d898f0e32 0x39c41a8a8284e7) (w 0x6142bc89af04e6 0x11741c3824f03c6 0x940748acd0282 0x65c00584a7099e)) (q (w 0x63422e847b11b6 0x39440e85e281d3 0x93438e4197800a 0xa741678185029a) (w 0x6cc25581b70922 0x65c36a80e7197a 0x14446a2874d0e8e 0x34c53c414d8a2a))))))) (q (q (q (q (q (q (w 0xd5c63586c2832f 0x208c41c86670cfa 0x236c2688549032e 0x3a4287821f19ba) (w 0x5320dbc00b0a2e 0x117423b8387070a 0x6dc01281410016 0x11741c3814c83c7)) (q (w 0x6dc01281410016 0xc8a0a6c1e3099a 0x53423d41b78466 0x743c6414d88ba) (w 0x136c67241e38026 0x65e2538141032e 0x5ec106810d0ac9 0xa9436288ef1316))) (q (q (w 0x1cf40cb420d85ca 0x2994005814d11b6 0x65e0a680e9043e 0xd9a10fc07f11cd) (w 0x86614382190dde 0x1c6c5b084011b31 0x50410c800a849f 0x940a0824f004a)) (q (w 0x236c253814d01d2 0x65e0cb800b0a3a 0x117438d838508f5 0x53407480250282) (w 0x1e3a074c00b094e 0x866009801d0032 0x1c3a127c6c50ac9 0x101c438427389b6)))) (q (q (q (w 0x236c39e80e8853b 0x5340a082730016 0x3a600588db094e 0xe1c1c28d591069) (w 0x147428d80250282 0x3a41a187350016 0x63422e847b032e 0x962e983c88017)) (q (w 0x32f2074c3a10921 0x1064587414d852e 0x65e2f68da919ca 0x9ce00e80191495) (w 0x7e40f98bc90c6d 0xd5c00641f384de 0x1af20fcc0f5001b 0x3d41ab88f70cb2))) (q (q (w 0x743b742a18cce 0xd6411242c18026 0x274659814a85e7 0x15f40ca409d81e6) (w 0xfc602184908647 0x315a211c6430569 0x16740df44ab8ba2 0xc0c187871c8aef)) (q (w 0x19ee18c87b88bc7 0x226a211c4230d25 0x32ec0a54689993a 0x198c1a886bf0e1f) (w 0x2fe238bc915044a 0xd6435f473d86b2 0x198c1ac8cf68eab 0x207630586be8f0b))))) (q (q (q (q (w 0x1f1a38bc73d0e2d 0x1e5a39ec15b02c6 0x23b241ac15b02c2 0x56c3dc48a190fa) (w 0x19f40b7883491db 0x26be06987d09317 0x6641238a9303f9 0x2424112826f0d46)) (q (w 0xcec1ac835106da 0x20d43cb80930296 0x5c079806b02de 0xba406580d7003e) (w 0x26bc33e80d30f72 0x133c25f850f0016 0x91e46d854b09a2 0xd3c1f181c905b1))) (q (q (w 0x2e240cc81a10c0e 0x33c06e87310d46 0x19f433382a5065e 0x26be1808368865f) (w 0x292e67283fd08f5 0x20ec46d84a708ba 0x30cc00f4a89848e 0xba4546c0cb01ae)) (q (w 0x38c06987b90f8e 0x2a2420e800b191e 0x309c4844a89848e 0x1a8c3c881610126) (w 0x17ac06580d70f52 0x38c0bb86350516 0x1fc444c867d191e 0x108420c841d0a1e)))) (q (q (q (w 0x1b1447787169527 0x1e0a551c7d7103e 0x2a8c1748acd9866 0x143c20e849101c6) (w 0x117406b80cb0016 0x33945498163049e 0x143c54484dd09b6 0x91c46d84a7097e)) (q (w 0x169c4494a899076 0x108416c81ad0396 0x199c6728357083a 0x129c26c82d990b2) (w 0x2a2417282a511b6 0x2a4e123800b102a 0xcbc3e384db05b1 0x129c25f8a931132))) (q (q (w 0x2a2417282a511b6 0xb66123800b102a 0x6640cf82ef1281 0x34c3dc419f8fe2) (w 0x323a549c00b065f 0x3741b88ce5083a 0x23dc08280e301fe 0xb9446d84d9094e)) (q (w 0x38c6474aa3854a 0x339447b841d15ab 0xa942538aa30f7e 0x236c26e84d905ca) (w 0x3372123ca89048e 0x12fc16c8247041a 0x2a2415f850f11b6 0x3240798792841b)))))) (q (q (q (q (q (w 0x236c26e87bb01a2 0x3443c9806b022a 0x5a400588090192 0x133c41684dd0f76) (w 0x2a0a123c20d11b6 0x2094253845d01c6 0xb6646d84cf09b2 0x1e74049897d1a1d)) (q (w 0x5dc41781f30516 0x143c67281970842 0x1e4c1c1882d104a 0x324068811308f6) (w 0x1eec0b4824705b2 0x133c26e84d9105a 0x202446d84a708ba 0x6da0cbc00b041a))) (q (q (w 0x29441b7863d067a 0x275c05541b78516 0x95c0a581330676 0x3cc0db879d0126) (w 0x324068879300d6 0x1cb42a585490a1e 0x56c4128515199e 0x2c40484d10f76)) (q (w 0x20b446d820d032e 0x1b1445041b7841a 0x91e2538ce483e7 0x6dc16cc6c517e9) (w 0x12fc2878197106e 0x32ea0dbc20d11b6 0x36740a5872d8396 0xa2c3ce815d01ea)))) (q (q (q (w 0x19f4361860b0c76 0x152441b87bb06ae 0x236c28784cf09a2 0x208c333800b1012) (w 0x4523dfc20d036e 0x344559879300d6 0x22860b482e70192 0x6dc3df819714c9)) (q (w 0x3e44974197841a 0x3240688790836f 0xd5c3dfc1b7041b 0x1f1c4de884305ce) (w 0x2c26784dd102a 0x1d5a497c19711b6 0x9c36a873505ea 0x53414b82b908f6))) (q (q (w 0xd2a17ac6f908ba 0xdbc31d82ed04b2 0x33021a5c28b14a2 0x1b5414d82b70606) (w 0x25f623d83870ade 0xd64112828f0155 0x5140a5811f0266 0x3443c680f30126)) (q (w 0xd2c3cf807d0192 0x1ccc2a585490a1e 0x202c3de815b0fbe 0x13343a882f50016) (w 0x13440a08515199e 0x2ae0cb88db094e 0x6dc15580d10f05 0x346c07a835711ee))))) (q (q (q (q (w 0xd2c3cd4a65903e 0x2ac41ab814b0126 0x1b0a1a5c8ed0ede 0xd5c47a814b0e5a) (w 0x19f433380f502b6 0x3441a5872d85ce 0x152c2a48a650192 0xbd400580ab0e66)) (q (w 0x145466784cd0ea2 0x236c26884a70282 0xd2e0cb850f125e 0x182c3e58a7b1a01) (w 0x23d436181ad0396 0x24f433e80f506ae 0x199c1a587b90fa2 0x333c3a882f50156))) (q (q (w 0x14542688549099a 0x236c253850f0016 0x2ae0a0892f032e 0x32ec31283eb19d9) (w 0x84c10b81cb0556 0x7e447a88f70d86 0x19f43f880f506ae 0x7e642182e70cce)) (q (w 0x226400588150a1e 0x292a10bc92f0156 0xbd43b0434b894e 0x129c1a583d50ece) (w 0x30e40a0834b88ba 0x24bc0558217052e 0x1cf2055c19711b6 0x173c2c842178a8e)))) (q (q (q (w 0x17ac2be8847108a 0x191c0c086910b42 0xadc15d83830c86 0x339420e842108f6) (w 0x5042a384a708ba 0xc4c46d84d90156 0x93c4264733832e 0x12fc2878733049f)) (q (w 0x1cce46d80ab042e 0x11ec369803d17c5 0x143c1ab8147023a 0x23da3b0c0e30282) (w 0xb9c3b3c2b7052a 0x107424880e30ec2 0x129c005845d19ca 0x2ac10b81410a8e))) (q (q (w 0xc4c46d84d90e66 0x30143cd4217832e 0x85c1118a648ec3 0x85e055800b0e66) (w 0xc4c399c0f50ecd 0x1d9e005893d0f7a 0x1ef43b382230fa1 0x85e0558197042e)) (q (w 0x202a3b3c1630155 0x24be005881f0446 0x24bc12782e70e65 0x85c26e87670622) (w 0x65c46d84bf0a1e 0x65c4de82178156 0x15de2bb864a849f 0x151c46d824f0695)))))))) (q (q (q (q (q (q (q (w 0x85c15f883b0156 0x15e40ca40ab832e 0x1b343b987010c96 0x4b418d87570dbe) (w 0xadc23d80270612 0x20ec05584dd1236 0x85c15f814d052e 0x129c005845d032e)) (q (w 0x68439840ab91b6 0xd4c1a68224825b 0x20c4b68114832f 0x5a4173821781a2) (w 0x226c0058821109e 0x236c26e87d3099e 0x1374433424f8156 0x20e2184c0ab11b6))) (q (q (w 0x2ac1278309137a 0xc0c1878dd4849f 0x6dc19d836906da 0x20e406880c90f12) (w 0x152c26688670fa6 0x21bc253851509a2 0x2c410884f05ce 0x226a184c8db0156)) (q (w 0xc6e055830902c6 0xc24123c86f048d 0x2ac46d886709b6 0x36741a98908869b) (w 0x169c45281ad025a 0x1074210880711d2 0x35c4b6855b115a 0x2c41082a505ce)))) (q (q (q (w 0x93c45b834d109e 0x85c3e9434d8156 0x129c67384db042f 0x2084184884f05ce) (w 0xc6c46d80ab0016 0x213c17382168613 0x2ac00588210636 0x2cf42ad88ac842f)) (q (w 0x30e436982950c8e 0x38c10b831108f6 0x20e4184841d0922 0x117442782e7069a) (w 0x2ac437800b1042 0xbd40698838842f 0x133466787d31a8a 0x236c253851509a2))) (q (q (w 0xbd610b80ab10de 0x34c3e984db048d 0x91e05582f511b6 0x107424880e30d11) (w 0x208422e82e9048e 0x91e17a80ab0016 0x20e414b8c390695 0x93c10b82f5048e)) (q (w 0x2ae46d80ab10de 0x1b7c2bc82f10c95 0x246c0138929042f 0x91e14b893308f6) (w 0xae415b8cd3042d 0x34c41b421788f6 0x34c404424f8fa2 0x72447a42f58f72))))) (q (q (q (q (w 0x208c06880c90f26 0x1cc2184c0e301a6 0x1edc4a0832d0332 0xbd418487bd0f76) (w 0xc26071893b049e 0x1b5441888b90ea1 0x11742ba83870356 0x14ec09082568637)) (q (w 0x113422980930032 0x17540b783cd0f3a 0xe0c035831b105e 0x344064847b0f26) (w 0x123402383a10282 0x39426684c108ba 0x93c17a80d30cfa 0x133c268830901c6))) (q (q (w 0x2ac45f800b11b6 0x71404d805a84af 0x55c049879c8637 0x10e40f8855500b6) (w 0x3241e583cf0f26 0x11ec1c1808301a2 0x12341d080d304ae 0x236c26882f508ba)) (q (w 0x2c05588bf01c6 0x7400c801e83e3 0x17544d242578026 0x333c36f83870f92) (w 0x16c0e687cb1172 0x7c18d80931212 0x1f406580d708f6 0x1edc174816f0f2e)))) (q (q (q (w 0x19f417a81f10f76 0x2c18480e5049e 0x11c1d080e30282 0x133c45f845d091a) (w 0x7c605588db09a2 0x72c127c543177d 0x23dc47a82a10cb2 0x273a150c66706ae)) (q (w 0x114c00c430982ae 0x14ec0998543015a 0x1dbc04989170296 0xd5c0ad80d10192) (w 0x1e6c03f880b01c6 0x13443dc88bf0612 0x91a099c00b11b6 0x133c099824781ca))) (q (q (w 0x117424688bf008e 0x50405588db03e2 0x17544be88448267 0x10e420b83cd1aa2) (w 0x12341d085550fee 0xd2e22e847b0706 0x28e3a8897d0145 0xd8c31d841f1aa2)) (q (w 0x11c0a0854f0da6 0x11ec26684cf0982 0x59c50a800c869b 0xf342ea87ab0fea) (w 0xe84041834b05ce 0x25f421c847b0706 0x155420b87f71aa2 0xd3422e8141091a)))))) (q (q (q (q (q (w 0x133426784c101c6 0x117424688bf008e 0xc2409988db03e2 0x11c26782470156) (w 0x7c422e848d117e 0xd2e0a080ab11b6 0x35442ea897d0f91 0x1fdc21c8417079a)) (q (w 0x11ec1c1834d0aaa 0x133426784c10742 0x11c268834b0106 0x7c422e848d117e) (w 0x4cc0a080ab11b6 0x236c26781f1048e 0x50445f848d008e 0x263a099c0ab08ba))) (q (q (w 0x7c61c386d516f6 0x2a4a123c0d30f8d 0x34c546434b89ba 0xd2e26e80e30696) (w 0x91c1a582e9065d 0x236c26e88bf0016 0x20244508822865f 0x34461987928697)) (q (w 0x1754417434d8192 0x11ec1c183cf03e2 0xd2c072834d0226 0xcbc404882d0f76) (w 0xe8402388db09ba 0x117445f80e3091a 0xaf20f8c1410016 0xa944a0819f065a)))) (q (q (q (w 0x34b20cfc2e90fe2 0xbba197c53b0a86 0x32020cfc19f01ae 0xe1c44881a10baa) (w 0x17ac39787510daa 0x1ac18d89090d46 0x35c23d87910706 0xe8426d84c90196)) (q (w 0x394073848d048e 0x67c42188bf01c6 0x1fc444c82e90cfa 0x504005845d102a) (w 0xa8c426419f897e 0x14d40b18716848f 0x1f5c40f86c511de 0x32c06b8acc8547))) (q (q (w 0x12fc07182a305d2 0x175467042a38016 0xbbe04183cf0796 0xd2e362853517e9) (w 0x7c40cf88bf0546 0x236c25f80ab0266 0x20b41a58836833f 0x7c446d84bf033e)) (q (w 0x24a20cfc1330156 0x7c615c8217004e 0x9c348857d1251 0xaec23d86430536) (w 0xa8e189845d056e 0x1a8a1a5c04710b2 0xc04696834d8c0a 0x7e4369853b0a86))))) (q (q (q (q (w 0x1fc4006867d10b2 0x12fc42182e701c6 0x11ec0f8847883f3 0x180419886a283e3) (w 0x11e40fc847a879b 0x1234023834b1132 0x22fc005881508ba 0x7e6055819f0266)) (q (w 0x136e187818f0569 0x7e414b80e503e1 0x22fc24680470696 0x4cc055845d10b2) (w 0xaac2ad41f9833e 0x11c0a082a28697 0x33c41a0899e8547 0xc4436945798c36))) (q (q (w 0x11c0a0873d0dab 0xb0238bc45d08f6 0x1cbe52b82c18032 0x117424682a3125d) (w 0x67c0fc80ab117e 0x1fde68d83c68ecf 0xb9c0f1c01903c5 0x159408a8a570a4e)) (q (w 0x1fdc362808319fe 0x117423c84bf01c6 0x123415187170ece 0x4cc0fc80ab117e) (w 0x3492099c19f08ba 0xadc10b8027061e 0x4cc14b80e51236 0x11c151847908f6)))) (q (q (q (w 0x67c0a088bf091a 0x4ce055800b08ba 0x18ea0cfc4d10fa5 0x134443341f98c22) (w 0x2c41082e90d12 0x4cc05588bf01c6 0xdb210bc45d08f2 0x28a151c34104ee)) (q (w 0xff4023886f0746 0x117423c84c108f6 0x156c32e885e8147 0x1fbc05146898ba6) (w 0x213c1738689115a 0x38c22e848d0742 0x2ac10b8839117e 0x28e099800b1042))) (q (q (w 0x1f4c3d9828b13b1 0xf1c0a7816902da 0x213c17380a31136 0x22fc071800b1042) (w 0x4cc05582171072 0xadc18981f08147 0x21bc051829701ca 0x22fc22e848d008e)) (q (w 0x2ac09982171072 0x1cd412881be8147 0xd242bb40ab99de 0x4ce16582cd0d52) (w 0x32220f8c2ff0449 0x3cc63e421782c6 0x20540b18bc28aef 0x1c5e00580a30a2e))))))) (q (q (q (q (q (q (w 0x1c443b3c7490755 0x95402481bf837e 0x124446882cf0b3e 0x28c1a1851d08ba) (w 0x31243b048a18016 0x236c3dc84bf0ec3 0x1c5c49d834301a6 0x143c28b881502c6)) (q (w 0xbd238bc00b0146 0xbd6051800b17ee 0x107c2cf8255037d 0x2c1a186b313ee) (w 0x22fc22e848d008e 0x85c3b741bf8146 0x24ec40580cb01ae 0x1c5c17a8815037e))) (q (q (w 0x185435742178016 0x167e0cb8d9c85eb 0x1cf43de8c89003d 0x65a38bc2e9146a) (w 0x24240db87310332 0x7342e882028e63 0x22640b187f691df 0xba400b87308fef)) (q (w 0x245e64e87908e63 0x245c0db83530e61 0x1cc617480f50fee 0x1e340b1808317a9) (w 0x35c38b87311086 0x28c28b80d30196 0xf1a38bc21705d2 0x15b464847f78e7a)))) (q (q (q (w 0x23bc2c682031126 0x239c44881a10baa 0xe0c174891700d6 0xff41ef86df070e) (w 0x32c06b88db08f6 0x1cd4071848b01ce 0x50438b83431142 0x117428b851b0a3a)) (q (w 0x210a38bc2170146 0x1fdc26e8731193a 0x1cc645f80e305d2 0x1f2c3fbc33b17b1) (w 0x1ef400f8689036e 0x35c46d873117ee 0x85c17480d30196 0x12341d088bf01c6))) (q (q (w 0x85e051845d0e2e 0x166c32580b9128d 0x107c46d84c71aa2 0xdd43388b9f13aa) (w 0x22fc22e848d008e 0x68462b40b98146 0x1cc633b8a388b37 0x85a450c3a30e36)) (q (w 0x348210bc717037e 0x1c5e3358ca7144a 0x2c404893b1ac5 0x28c28b882d1046) (w 0x10e46804917842e 0x293c1e588691a1a 0x1a244188083104a 0x20c41d188db07fa))))) (q (q (q (q (w 0xe84071893b0d12 0x123405c8383117e 0x202441180a308ba 0x245c4a282170016) (w 0x1a1c0a884e28173 0x1e74363876314a2 0xff422b85650e4a 0x236c23d8b05097e)) (q (w 0x146c28e882d02c6 0xd0c0df850f0a2e 0x117410b88250172 0xad205cc0a30d4e) (w 0x18ac1b342178462 0x27246f4862b8d5e 0x1c9633883130d22 0x1d8e0cb89d30449))) (q (q (w 0xd9a434c2e71ac5 0x37a46898917964e 0x1c9405c492f95c6 0x147433889d50e9a) (w 0x25141b980a30a36 0x8c401383229283 0xc8e18986910576 0xe2a4a3c6150c6d)) (q (w 0x190c14c8027125e 0x2e41888c390576 0xff439087370e9a 0xdcc051851b0a3a) (w 0x146c28b83fd0e36 0x1cde1b980a30a3a 0x11744a2894108f2 0x263c3818322925f)))) (q (q (q (w 0x2e7c20f847b0ce2 0x11e422e8141091a 0x2e4051800b08ba 0x156c3fc4323925e) (w 0xdcc36a494182fa 0xeaa4b6c0470dab 0x1d243b283ed07aa 0x1b4c1878de91a4e)) (q (w 0x2d1c4b6875f068a 0xdcc05c80a30016 0x1234023854707fa 0xc8c49788bf08ba) (w 0x292435943d5928a 0xc3c369496d9bd2 0xff41b9874d12da 0x1d7c19d87be92db))) (q (q (w 0x1d7e17384c10f8e 0x1efe02383a312d9 0xd7c0e585551125 0x190c19d82b705ae) (w 0x105c20f86ad0d66 0x1b543af87bf1aa2 0xb9c1fe8373168e 0x1e0a36ac04701c6)) (q (w 0x1b54246475f8192 0x2e4051845d117e 0xf544a28323125e 0x1acc1af86d28dab) (w 0x354420b841f0aaa 0x1c343a847bf8f7e 0x132409381bd837a 0x22845ec83ed0ade)))))) (q (q (q (q (q (w 0x175442388450746 0xe8402383cf0ba6 0x11742a388bf091a 0xc8c49780a30016) (w 0x25141fe83730706 0x1efa191c6d50106 0x13041fe8373168e 0x22fc2468373808e)) (q (w 0x28c22e83231086 0x1b544a2892f0172 0xf5423c432391b6 0x8bc0ca43d588ba) (w 0x2512264c2b9056e 0x22fc24680a306e6 0x11741ea8815125e 0x11e400583230172))) (q (q (w 0x16741d5432388ba 0x1c4435487490c96 0x122c09982cd0596 0x34fc36941338a3a) (w 0xafc41d847b0e6e 0x53409984910a3a 0x2e400580a3052e 0xc8c0df832308ba)) (q (w 0x30b2051c45d08f2 0x2e605185dd0bc2 0x1ab428b8d631129 0x2c40d85dd0bc2) (w 0x20cc05c884905ca 0x168c45340b98146 0x177c2ee81ad0396 0x2c40d8c990267)))) (q (q (q (w 0xa9405c88b30cce 0x28c419884905ca 0x38c09982dc837f 0x2c051881b117e) (w 0x14843b487588647 0x18d414585490892 0xf5c1ed85db15a2 0x2e446d85dd07ba)) (q (w 0x166c44f40b98146 0x229c68885d3070e 0x123423d85a30706 0x394073864b058a) (w 0xf6c2f0845d117e 0x2e443285df0bba 0x28c40d8833037e 0x358c42440b98016))) (q (q (w 0x199c64c41bf9036 0x2252162c5171166 0x206c09982c5037e 0xa5414b88490016) (w 0x2e42ef85e10c96 0x22ca099c0a308ba 0x4cc35683230cce 0xa5c42482950bba)) (q (w 0x177c22e85e10c96 0x2c4a180a30172 0x11742f0864b052e 0x2e05180b90bbe) (w 0x34ec16b826b1449 0x28e0e586890ab6 0x52205cc3fd0e35 0x6744f941339976))))) (q (q (q (q (w 0x8944e28ace8293 0x9a60918268837f 0x892162c60d14a5 0x27cc11243238c02) (w 0x174c1db8cac86e7 0x310453583728757 0x80c103825d1212 0xf56076878c86e7)) (q (w 0x1e220dfc325037d 0x101c629432580d6 0xdca1ebc8710d3a 0x251a1b9c1a11296) (w 0x17cc6b043db964e 0x12460b6879c87bb 0x166e31e841b0c6d 0x167630e866319a9))) (q (q (w 0x9ca344c4b30a0d 0x245a354c4e909f2 0x9dc4a346d3868a 0x1c6e1d0848c8dab) (w 0xf3c1e984250779 0x1da630585b08e6f 0x2af23dfc06b0eed 0x193c2c64865804e)) (q (w 0xf5607983d49143 0x76248bca4506f9 0x174434a41d984ba 0x13642638926925f) (w 0x3410982a092db 0xc4c50b42a185ce 0x1f3e3e7855092fb 0x16da4c7c35305c1)))) (q (q (q (w 0xe843b449a58cba 0x274e2668a488ed3 0x18ea4eac6a70d91 0x9c23d4a15888e) (w 0x2332494c2b91252 0x28f662f82a9147a 0x1c02522c5d514d9 0x65426081190dea)) (q (w 0x39405d830f0606 0xadc15c84790006 0x11744db82971252 0x1bd604c80b28177) (w 0xa36147828d0449 0x138c30987650bb1 0xd0468f40b98172 0xa2c5e844e3867a))) (q (q (w 0x1d9619e89928bb3 0x241a0f9c4fd03e5 0x3d415049938c02 0x6041c184aa8543) (w 0x294e31488e89497 0x78a396c50f0e59 0x2f12532c53b0a86 0x232a535c0c5023a)) (q (w 0xd0c6ab48cb830e 0x123c071808694db 0x1aec2198abe9507 0x8fc42946bb8cfa) (w 0xaec3fd87e29513 0x24244c989148ff7 0x89248acabf06b2 0x8f40d442af855e))))))))) (q (q (q (q (q (q (q (q (w 0x16243b5858c8353 0xe5c0d3858c8ed7 0x2a3602a85b29327 0x1ee2549c5cd1799) (w 0x140c1604aa38b9a 0x17344104ab189e2 0x2b362e687d6957b 0x252a567c5c71121)) (q (w 0x187c2d7494b8106 0x2b862e6880895b3 0x12aa574c5cd1031 0x1daa57fc3970346) (w 0x12fc1c186a30caa 0x2c16068847908f6 0x52c0a1852911c9 0x246c2bd894491cb))) (q (q (w 0x170444e4b078016 0x2514525891a961f 0x8940e38ad89497 0xe3c4cc4ad98cc6) (w 0x1be03783aa9333 0x2cfa1d5cad30449 0x55c0314ad38b7e 0x19fc27886a2962f)) (q (w 0x1da60d687689657 0x1ac4356833f1491 0xbce1a882f2967f 0x37825b0c4fd1221) (w 0x11340564b69829e 0x222e44586a096f7 0x15aa5bec15506dd 0x18945034b8582be)))) (q (q (q (w 0x1a745388870977f 0x2f0e21d855494e3 0x15525e2c1970f31 0x6bc4f84bc9887a) (w 0xc8e3408322979b 0xeaa197c32f165d 0xeae3518601032e 0x1a925e8c0370ed5)) (q (w 0xc8e43e86a10646 0xcca5dfc6bb177d 0xa7434e42f985f2 0x263e0e8898e853b) (w 0x2a5a5eac6ab0c75 0x9dc2f14bdd82d2 0x2f8e0aa87ba97c3 0xa4a5f3c61f1009))) (q (q (w 0x1c3c4fe42938c1e 0x104a387c35701ea 0xe3c2818453011a 0x60c15a4bef8bfe) (w 0x2e8c62c862697e7 0x19ac2d685b303a2 0x2fd61af85529747 0x11ca4c7c66b131d)) (q (w 0xbfc063c0c70976 0x2cb225dc2a9134e 0x269e0cb82bb0c02 0x33aa5fcc0d51831) (w 0x1a2c1784c078a6e 0x6de17381b685e3 0x337a1eac0f507a9 0x16fc4d1468b85ce))))) (q (q (q (q (w 0x305e1738cb89347 0x2a1a60cc5cd0319 0x17146b24c1d8b82 0x2e2e3348b8a983f) (w 0x1b8a611c66d1b21 0xa7c3ab46e38282 0x9a600a82688eaf 0x2c4a197c223065d)) (q (w 0xdd46a84b138a5e 0x27600a809c984f 0x2bb21eec5db07b9 0x17741494aed8bb6) (w 0x2ae00280aa8527 0x342a105c3750415 0x11943ab4b319662 0x30ce18f8d468eaf))) (q (q (w 0xeaa04ec3eb0139 0x1c144c643ab90fa 0x14d448a4705957e 0x2a5e0a78a96922b) (w 0x832620c08306e5 0x29aa629c15b1912 0x82c57d4a6b8242 0x1cbe5dd872e98af)) (q (w 0xf5e33f84e907ad 0x1a72397c1630e5d 0x19641704c6b8812 0x10ac3134c7f8c9a) (w 0x16c18d83d10b62 0xf4218dc3b7039a 0x1a0425d442b80da 0x32064848197044a)))) (q (q (q (w 0xa942b9898f02e6 0x8cc31b4c918b9e 0x65c53b87629933 0x1144225801294ef) (w 0x150c30e8a909937 0x32c601186e2995f 0x186a659c5c303c1 0x4840a3461b976e)) (q (w 0x8942e78be6976f 0x12ee1a785730976 0x1afa5bdc09916f5 0x7d44674cb984be) (w 0x32be1d78cae997b 0x330c40b85bd1031 0x330e2e688149983 0x1ab4359835f13bd))) (q (q (w 0x105c20f855519a3 0x105e22e8517132a 0x236c26684c1184d 0x105c22e848f008e) (w 0x105e22e8517132a 0x26544fb87690d65 0x2cac4f747698a2e 0x12ec30089f30b12)) (q (w 0x2f9c33e857310fa 0x27be22e89b68977 0x105e28b8b45082d 0xc444a289dd0575) (w 0x1daa4eec00b0b72 0x1dae2dc80d11ba6 0x2b842b989dd1546 0x2a4c2e08ae905ca)))))) (q (q (q (q (q (w 0x1c6c64b49f38016 0x6fc3c2861f0a1e 0xbac0b98acd08ba 0x1704574857313e6) (w 0x2af433e85b91526 0x173440d47858016 0x2f9e4db8aa29657 0x1e16005845d0f0a)) (q (w 0x245266ec5cd1015 0x1e1448accc30d8a 0x2ba45668abd0cc6 0x27cc1758a930b82) (w 0x14a42b247858016 0x17343974cdf89d2 0x26a2397c16319be 0x31624d4c4bf0d36))) (q (q (w 0x14a43b04c598896 0x26a42e68c590582 0x58c0698aa30e5e 0xd0c3b48cc30ec3) (w 0x27cc1758cdd0f0a 0x170457485731332 0x2c2dc845d1526 0x26a61a187688f0b)) (q (w 0x170457485730ed5 0x2c4f78aa31526 0x2a8c39381f28ed7 0x2a4c2b98acd13ba) (w 0x1b1400585c115d2 0x2c570876b1986 0xe8456a879883e7 0x74440285b304d6)))) (q (q (q (w 0x15cc00585b90cd6 0x105c3978cc28ed7 0x2b842e081f3157a 0x1dac1d5472f8016) (w 0x1e1456686010d32 0x2a8c20b8cc309fa 0x2af43978ae113ba 0x2ba4549857303e6)) (q (w 0x2c121d5c00b0b82 0xeac2c5803b047a 0x277455185b908ba 0x2b842e08ae90ae6) (w 0x24a201dc00b1526 0xd0c14b814d0e6a 0x2af40a0803b19ba 0x15d422e8ae103e6))) (q (q (w 0xdf201dc00b1526 0x187c64b81f3876e 0x11745f380cf037e 0x15cc4c98173159a) (w 0x2ba455e85b91526 0x2454005803b0b82 0x2ba45668abd0cc6 0xec0058a930b82)) (q (w 0x33740718c90819f 0x121c28b89a9091e 0x2b342dc845d08ea 0x2c54985c115d2) (w 0x32020dfc0cf0076 0x2b3423a84870ed6 0x15cc01d81730f0a 0x16e454985c115d2))))) (q (q (q (q (w 0xd0c3b043ab8016 0x6fc66183ab19ba 0x15cc4cc803b019e 0x117454985c115d2) (w 0x22b201dc00b0b72 0x224a067c8a50b7a 0xcec35941bf9226 0x16c432e860b05c2)) (q (w 0x123c1d080e30b66 0xeae28b866b132a 0x1a6641189a91059 0x1232178c2f11885) (w 0x16e44a5472f8b2a 0x7400983808ec3 0x171c58747998032 0x245632a86a09227))) (q (q (w 0x1a5410282350b3d 0x244c0e580830b72 0xec00582e70ec2 0x2c1c0a680ba8b3f) (w 0x39407440bb88ba 0x5341c18929079e 0x16e422e8945160e 0x20c54f82970016)) (q (w 0x167c55281410076 0x171c3e440e98016 0x34c23c84d10b3f 0x1d8600580e908ba) (w 0x2c724d4c0e31939 0x16e44a28c8f0706 0x2b3c4d489ef8016 0x20c07482e90ec2)))) (q (q (q (w 0x2b62074c03b0016 0xd3c62f865d0552 0x171c3fa47618396 0x27ce2e3800a9353) (w 0xb8425d826b0e2d 0x72c33582bf0bd2 0x12ee6538d4d085e 0xaa415c8ad91071)) (q (w 0x17fc26884bb052a 0x162423c81790302 0xe0c07183ab0956 0x11d42438945191e) (w 0x15cc0a481cb08ba 0x329c1d0800b0b72 0x22b225dc0e90076 0x17a600585c1082e))) (q (q (w 0x3256ac19705c1 0x1cb445f80e3079a 0x17a433e85c10f96 0x2c2dc894b01d2) (w 0x134425f803b05ce 0x20c21e6c45d08f2 0x12ec1e685e98b82 0x25043b043cd8016)) (q (w 0x1dac647871701c6 0xe842c9800b0b72 0x16e42b98149194e 0xec17380e90016) (w 0x1c5e2e088928977 0xf3600584bb079a 0x19840f184710f19 0x19f43318c0b148a))))))) (q (q (q (q (q (q (w 0xae414a8417109e 0x68c0c085931236 0x16242ff803b0956 0x16e42b989450706) (w 0xbfa20bc0e90016 0xd441948793055a 0x198c56c8a4514d6 0x1a643dd88390cfa)) (q (w 0x12ac0bc81a3082e 0x251423c838309a2 0xf3422e8475090e 0x3a401d85730292) (w 0x7217fc00b0b72 0x29143c982ad13fe 0x2b6457f89991816 0x1a6441c867d0cc6))) (q (q (w 0x5241e6845d0fb6 0x16e4074803b0ae6 0x292c42142ad8016 0x3a401d82ad05fe) (w 0x2ec38b42ad879a 0x20ec15685e91176 0xec0ed800b079a 0xf1c0b48ce28177)) (q (w 0x27bc22580e3077a 0xb9c04183d3079e 0x11d424389450706 0x12ec05d803b0b72) (w 0x1d9c6f442ad8016 0x22fc24689f5008e 0x213c05c83d90a36 0xae4180830f1222)))) (q (q (q (w 0xff425581810576 0x11e41c18849097e 0x117434389451496 0x20ec05d85470076) (w 0x15cc15689dd0b26 0x58c13440b981d2 0x38c22b8793003a 0x27bc1e983b7075e)) (q (w 0xe0c2c4808305de 0x15cc00585b9128a 0x52405c899915fe 0xec00585b90ae6) (w 0x1d9205cc0bb01d2 0xff439a838b0e7e 0x11e44948027061e 0x5344a2891b1266))) (q (q (w 0x2ee22e82970e12 0x22ea177c0e31861 0x2c05c85e90176 0xab441d80e90aea) (w 0x16e41748c408173 0x2e4074803b0016 0x2e60c487fa8077 0x20f205dcde906d9)) (q (w 0x3a657182bb0322 0x1d3465f84a90919 0x1040e042ad8e92 0x94438a870b0383) (w 0x25bc1b68303061e 0x2f444c042ff850e 0x15cc2e78393079b 0x105e227856287b3))))) (q (q (q (q (w 0x11c627684ff0581 0x2362254c0691269 0xb72255c67d10da 0x286a25dc17d02f6) (w 0x1a661b482b70676 0x15443e78463158d 0x74c1db84a88e13 0x231420f8c088953)) (q (w 0x123c249890308c6 0x107e28b8b471a32 0x1c5e2f58629112d 0x37a41b48be106d9) (w 0x1d9e1a282f48e5b 0x12ee33584bb1789 0x1b6a3b5c3d90f91 0x2640a547cf830e))) (q (q (w 0x3002436c5330ff7 0x26024a0c4e909f2 0x2ca4eec5730b9e 0x27be04c814b084e) (w 0xe662ff83990b1d 0x27fe27684ff04ad 0x286e2a1853b04e5 0x2842522c2831bd1)) (q (w 0x27ea525c5730346 0xcec30585b1119a 0xeac32088c50d5a 0x1f0a1d5c66b0a2e) (w 0x344a466c4f509fa 0xbd42c1858107fe 0x190c32382b313ea 0xe041be885e8567)))) (q (q (q (w 0xae414c82b287ff 0x178c07442b38576 0xc1418a871c8b07 0xda4522836e90bf) (w 0x118c33b84b093f7 0x14d438244b18a36 0x1c1633e86630d8a 0x1cb44fd82090bc5)) (q (w 0x82421d82ac8413 0xd8c64a42098a2e 0xa6415b43638602 0x16dc32e8c5e8e5b) (w 0x23141d0860b0676 0x19ac24784931206 0xe4c22b83d29207 0x29ae2278c00948b))) (q (q (w 0xc3c15d822906dd 0x2b8e1fa892695b3 0x1da628b88c50ed1 0x39c16680490925) (w 0x19bc5b98d6a8927 0xdba582c6550cb2 0x2d5c5824b078516 0x72c1d54b058cde)) (q (w 0x2c3e0e883228757 0x2c761ba83770919 0x140433f846913d1 0x6240c1800693d3) (w 0xdd41bb899496af 0xa1c18a80ba86eb 0xcec4d740bb93f6 0x20ec14b8b5686ef)))))) (q (q (q (q (q (w 0x96451649af857e 0xebc226843696af 0x13fc13944378132 0xbc0564b7389da) (w 0x118c247402f806a 0x2f162328d54806b 0x2f461a481af133d 0x249a5f0c28718e5)) (q (w 0x10e46cc4be789aa 0x302634e856b0bd6 0x156a472c09311c9 0xb9c15b829501ea) (w 0x297e52f848c9883 0x28a640c6430ecd 0x320c15940a385ce 0x1d0469b8189052a))) (q (q (w 0x28c3dc876b1546 0x7c3e680f903a6 0x1dae33581410fa6 0x1dbc0c483d90eed) (w 0xa2c254879a9907 0xb8419d8367050e 0xa5464180f903a6 0xc4433582bb056e)) (q (w 0x3543b583111882 0x1e6a3b5c0cd01b2 0x2764620c2870516 0xd2a641c14f02da) (w 0x1ea21a5c2e701de 0x297c3594c8f94a2 0x3643c848c5918a 0x3042db4a5f819a)))) (q (q (q (w 0x1e74313815114a2 0x58c2548c590136 0x74c1db806d00b6 0x33406c89190f26) (w 0x20b427a866b0076 0x7a04dc0f50ed6 0x2b2060c78d1876 0x174c18d4c918126)) (q (w 0x35408980c1192b 0x26c17580cd01b2 0x35442b80c0992f 0x26c64b80cd01b2) (w 0x44c64a82ea90af 0x325606680d90f26 0x1ac3ce8c41188d 0x246464a811517ae))) (q (q (w 0x33406c87930076 0x58c41c88230686 0x30242bc09b10ae 0x33406c80d501e6) (w 0x100c2148018988f 0x215c04d8c46992b 0x3cc06c8792988f 0x215e42b8c4701da)) (q (w 0x35449983110f8d 0x212c128871e988f 0x3946778735178a 0xa5c66588cb08ca) (w 0x8be48d8933045e 0xa5c11780e71601 0x20b46238842845f 0x89204dc09b10ae))))) (q (q (q (q (w 0x28bc55b4465931e 0x367242bc1891097 0x3543e3498f8396 0x28a580c311145f) (w 0xd7c1594c9781ea 0x6244d681e705fe 0xace143830f0282 0x15cc1db85cf1745)) (q (w 0xacc43b87c317f2 0x233464b88110b9a 0x21ec44082bf0622 0xec43a803b0b26) (w 0xb9c62d855a8567 0x1d0401e885285ff 0x204443d814117f2 0x2e8e01d80f505fe))) (q (q (w 0x6b40f2803f07e1 0x2a2414a864905c2 0x17345d187c3056e 0xa1c1b3833b068a) (w 0x50415982ff1022 0x20a407a866b10f6 0xace01d809b1102 0x1f0c068806f0ef1)) (q (w 0x1ac18d406f8622 0x32403785d117f2 0xc443e180e31022 0xec4408c311266) (w 0xc0c43d8141045e 0x20fc01d88811266 0xec04d88290566 0xec04d887502c6)))) (q (q (q (w 0x1964340846480df 0x8be35286a10c02 0x1fc1d785cf079d 0x3d411789ff0726) (w 0x2c3a117c7b70f2e 0x14043508b0502f6 0x2772117c517045e 0x11a424242b38302)) (q (w 0x3d447a42ff89da 0x50c25c814a8637 0x1ef21f8c09713de 0x195c24244658622) (w 0x27be5a5858e8973 0x2c1627684ff1a59 0xdfa587c29d12c1 0x8745df4ba387e6))) (q (q (w 0x2444255813705f2 0x14c42ce413789ea 0xd1e1a3871c8957 0xdb22cec4d50aad) (w 0x217c1b74bbf84e2 0xc042f5884a992f 0x19f40c486a111b2 0x154c25f80b89097)) (q (w 0x2cbc3de4cbf8b96 0x1f4c2a18cdd8fa6 0x3032670c50113fe 0x1ee20eecad303ba) (w 0x3543e44c0d81aa 0x325a675c15519cf 0xd145df4c9796d6 0x2c41218028977f)))))))) (q (q (q (q (q (q (w 0x7060e081e08163 0x229441080b91071 0x307430681dc99e3 0x116c38d83ca99e7) (w 0x102c38dcaf900fe 0x310433e88d910e2 0x155421c836f1042 0x1d343b2880a99ef)) (q (w 0x21c435e83f50cce 0x19f428785150a22 0x206c4108cf70506 0xcec1b78287101a) (w 0x20e2438c30106d2 0x194450388a510ae 0x181c31b860b15f2 0x215e18085eb048a))) (q (q (w 0xcec42b88d919e1 0xc04549828706ce 0x21c40aa8c0d01b6 0x249c19e880a90af) (w 0x20841418441165e 0x21c6126880d1036 0x143c28a8511050e 0xdbc1b485530aae)) (q (w 0x16d43e54cf18602 0x1aec35f86630c16 0x337414383670676 0x1ee43e487d30a86) (w 0x1404678815513fe 0x16d61808857097e 0x27ec3178d0d0e99 0x155468c8a4d06de)))) (q (q (q (w 0x215e28b8b4506ea 0x215c4fdc1551819 0x24644b78cea99bb 0x215c678c1550076) (w 0x16d62da830119ba 0xdb41b4827710bd 0x1104405874d0eca 0x154c2ab8b2f0a22)) (q (w 0x105411381550a86 0x140423886070f72 0x241c350840d097e 0x337640d880d0cfa) (w 0xab423180471329 0x89c20f8de9124e 0x202c6b581d1044a 0x243419d860b1032))) (q (q (w 0x1a0435886ad1472 0x245436a86590cde 0x12fc38b8a4d0d42 0x20342a985551a32) (w 0x89e5a3881b0fae 0x33744108a1d13f6 0x217a20fca93090e 0x37c3e984c50e9a)) (q (w 0x21bc12c8cbf1072 0x17ac33e8637114a 0x12fc21d86a50d42 0x30642a985551a32) (w 0x1a06143836d06de 0x20e464b80df0fa5 0x110412c80b90e9a 0x366431b88a510de))))) (q (q (q (q (w 0x1a9435085eb0cfa 0x208a437c2871832 0x2094597874d0eca 0x11045f080db1072) (w 0x306428785150a22 0x287612c8636922b 0x1afa48ac3151229 0x24543e989071586)) (q (w 0x21bc25f85010aae 0x1a0428785150a22 0xdbc1b682ed0676 0x1a0620f8a93050e) (w 0x32aa437c0d50fa5 0x366430380990872 0x10342808b6713fe 0x19f448386a10bd6))) (q (q (w 0x53c0aa815710de 0x107c54986870d02 0x2ec56e874c8c0f 0x1c4417b40bb9a32) (w 0x11c10482ad0e52 0x8262318995091e 0xd7451c80bb0fb2 0x1a8433786b1121a)) (q (w 0x155468c84bf149a 0x1a1c42b8bbf0aa6 0x2d141ba841f0076 0x2a4c3038517168e) (w 0x1ac41af8cf0855b 0xbde28b86a10cde 0x26421c807f0271 0x14045b389ff0aa2)))) (q (q (q (w 0x5540ab82f7097e 0x181c28b82ad029e 0xab634385b5083e 0x207211bc2370521) (w 0x19bc5a642f78a86 0x28e43208a82883f 0x12e625c86a08b6b 0x145c1c98553097e)) (q (w 0x1a0603f8c768c0f 0x78c21c84470f3e 0x12e425f84ff0aa2 0x53c28b839305fe) (w 0x1ca60da83ec8e23 0xad242bcb890fb5 0x2f1414b84930f9e 0x18843aa47cf8eca))) (q (q (w 0x6d469947559212 0xf2c1d882c0922b 0x1fc38d82ff0ede 0x10e41c980cd01b2) (w 0x2c2446c49958aaa 0x155c40c84bf0b82 0x1afc43886630c16 0x143c28a85110d7a)) (q (w 0x31041b4833b132a 0xab4410867d06de 0x265462048718602 0xc0428b897506de) (w 0xc04156897510e2 0x1f3c14b8bf290e3 0x281c3338a648f9f 0x17fc31b860b0d7e)))))) (q (q (q (q (q (w 0xa1c43788d90bd6 0x2b440a087cf19c2 0xa1c2e683670676 0x1e223e7c03b1232) (w 0x195407989ef073a 0x27a434e809719da 0xcc419183290192 0x201c3e987b30a02)) (q (w 0x18f430585eb0d7e 0x1f3c287854d18d2 0xd9c19d815702aa 0xca618082870b9a) (w 0x24740f08cef1961 0x1c9c3e581b5183e 0x1f4c3db822514f2 0xca406f832d064e))) (q (q (w 0x1734143815702aa 0x30746e2863a864f 0xacc3e543298c1a 0x1c7c3bf832901aa) (w 0x15d434382bb0306 0xd1428b8b4715a2 0x17341b382ad064e 0x21c40aa8c0d050e)) (q (w 0x55401d89190602 0x37c1ec42b390e2 0xa441308cb8864f 0xa440b080288523) (w 0x150c04c85570872 0x11c43cd87b902aa 0x18042ff84bf0a02 0x19f448386a102de)))) (q (q (q (w 0x1ed42a943299042 0x1a842f584bf0c6e 0x1bc21cec67d120e 0xcec1ce803b17c2) (w 0xcec1ce886f050e 0x964108439d850e 0xa1c1ce836c87b3 0x1a8433e886e873b)) (q (w 0x366421c80288e4f 0x150c2f586010522 0x2d9c3e98099120e 0x1a1c28084ff13fe) (w 0x53c0aa81570e4e 0xacc1568329073a 0x15cc60584708053 0x170433e8ae90d42))) (q (q (w 0xa42dc85cd157a 0x89a014c2b3055a 0x2a8a113c9fb0a2e 0x2ba43038155064e) (w 0x822113c2270b82 0x1c5c05d87d9183a 0x15541a184bf0876 0x2efc1b685531a32)) (q (w 0xa1c01d868712ea 0x17345a28b4706ea 0x3543e542098a2e 0x2434388822f0523) (w 0x1a84445866f0c1a 0x8240aa85170612 0x2d9c2268680845f 0x8bc193c50113fe))))) (q (q (w 0xc24104814f02aa 0xacc0148517044e 0x20b2014c687055a 0x2244425820981b6) (w 0x198c17b8cd8844f 0x89c58286bb0cce 0x224414383670676 0xc040148cc3102a)) (w 0x44f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,76473781931089843005497376),(5,6980034645),(6,77075810226505036154028182),(7,127008694263955),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,1040445876421034153),(20,9445872493554278604887),(23,7674732831760427630725),(25,71335072983970160288530573),(26,51683154124822),(29,16979255381),(55,9372085527155850346583),(56,936835043887792261),(67,55617339886213689806479454),(77,76776124638478873618284631),(78,999912927468421255),(79,67102983767830900373586054),(81,1144041311227420822),(85,10847144930335655264275),(88,515044718533180521813973803150),(92,77380587498686663618895913),(93,2576128492272010109317251980328989),(94,101165808377992),(95,896324638614970502),(96,6715317484645489082421),(98,100067639189659),(99,117661972979867),(103,1144040764491153513),(116,32040260759361126771572742),(131,14899929223),(147,468430992672546863),(150,1031427681043259561),(153,8818579617206003564698),(154,17614319690372888063741565640026431525),(155,5192928284428498097131878931136673),(156,8154397717272777048200),(160,67),(164,9335097462319832473769),(166,391858251249393671),(169,436899746758762513),(183,1139548151658323985),(184,53332018831392),(185,9335097462319832539309),(186,1153045214430617760),(187,57180980633648),(198,7181500457),(201,10773132750418941878276),(202,10773348923201055662084),(203,105015642783906),(207,9371648620262064889941),(212,851279296895164548),(213,8523422683936004055175),(219,104465886945415),(222,17614096554156082120619037040904036358),(223,1035953273654026336),(224,5963285945831363328468749115490313),(227,1040433780048076967),(234,609136625549358428175966994566),(235,1035923583082487942),(236,1035927981732978822),(238,4058770141607484596265),(241,981897982156128310),(244,69827377856572),(245,2150158270771006118244577152696359),(246,69827377815607),(247,572025878663045180),(248,619027450555899340452879679642),(249,1040440926202380420),(250,554003234286264358),(251,4685941425714160394281),(252,468430991464464431),(253,68726725238869),(260,123159597285428),(261,17614360255194815450199064448174727207),(262,123155839500384),(263,70126220825214540153864254),(264,38085074311363111413989420),(267,490925348289396781),(268,1035947774888738918),(270,103915929854108),(271,123707407384721),(273,140204712927415),(274,102266259734690),(275,5192928284427833987317028942577751),(283,103915728519336),(287,29140078370845),(291,9297839136966555172918),(295,633902378359595182180152098990),(297,30239925592079),(299,981897982155915292),(305,1107986125795221654),(308,8302021209458690121872),(313,981897982156111924),(318,68723436593188),(319,15089914065744040411177),(320,238713322386726929),(326,837766848812695697),(328,126458132217884),(329,33551491928950896100589612),(334,9445872513899271258321),(336,1153061704621695138),(337,3691372576),(343,619027450555899340452879679645),(352,981897982156013608),(353,631424986976067851716553605270),(354,572024779621326918),(362,105014636109975),(363,855785096552431766),(364,1148557008301703388),(367,9076653869361651949718),(375,83021651173429),(376,1010197156836168883433177014325),(377,140200551743650),(378,69827176153135),(380,860291444757594268),(381,981889732597473426),(382,17114259637),(383,139102919499972),(388,6510329873),(397,140200082071718),(401,77380587539282836839481501),(402,9371707178055021658238),(403,76472712510860564803846160),(405,68725651431484),(407,9445881522746182525024),(410,138551150149788),(412,262474118076966323544475885574),(419,122106193731488467680346156),(421,127005875314835),(422,9335178522163913654445),(423,1148522920622260386),(426,563009332753956893),(433,76473782453511248071335969),(434,3689691126247949647876),(437,21104030009139818081447655068085469228),(440,80273342496835),(441,76473118411300978417803400),(443,12819341344),(444,68725986992210),(445,887298196832829572),(446,896305396087570564),(447,950348591616016516),(448,124804368744580),(452,4685968447862754492454),(453,1459221259950268420),(454,1139548160517439581),(456,112713230590085),(460,9335083949870810767524),(463,572010485164728400),(468,1468220762757849094),(469,70126220757662195010773079),(476,122060220784775),(478,1035945575865442438),(480,1062975419496824969),(482,752161617890566214),(483,101166412464278),(486,626467786025566783976993357992),(490,10134519862),(491,1153060608130425051),(492,38085258972461381534007340),(493,572024230133956655),(494,37782953658532082238308398),(495,15053020595190753755202),(497,923326993851793540),(499,2535563670948496279326199804018734),(500,932334193106534532),(502,572014334193680422),(503,986377388634980484),(504,42207532655818064223487422742362464392),(505,119860593524899),(511,574474000446768720772995268740),(520,16913375373),(523,8302034753246746378385),(527,1153060607592718445),(529,563000534983155748),(533,127557309087879),(534,628941247698974383220416757902),(539,1071983719807049873),(562,819740898182479925),(569,981902380739747986),(580,9298167940976811352268),(584,1013408883009814544),(585,423386197420032007),(587,569517405619501529370367164550),(589,122060220711062),(592,17114521735),(596,1040432129304043655),(597,1148557008704381135),(598,6376087637),(600,572007736318550042),(604,9445872497405590012092),(605,1040432681274671254),(612,10773348928149529100292),(621,55528894382125),(624,2150173130585465956269840052797468),(625,262463237929061735117369688068),(644,1135030266232471708),(646,53332622876701),(657,123615875086332472095555588),(674,9408979023552627589310),(685,8523224525002509721750),(696,12147802196),(699,12349341831),(700,110621361574200783258705973),(705,122105418945721022875549702),(706,468429892825489444),(717,59380607868976),(718,436893149487693853),(719,125354795409436),(728,1071984270166769830),(730,55617339782618253926056023),(748,59380608016401),(753,1819512527668027438),(754,53330475032593),(755,53332018634781),(756,126455917649972),(766,13429788191944442740780),(772,138554371571884),(781,311994441502579288907440308268),(785,139654017630414),(786,131407076245678),(787,139654017433774),(789,572024230200721468),(828,69825297096763),(829,756690507694317608),(832,995409880751014033),(836,8265145769249046364316),(837,1044935730206638215),(842,70126220762173494038659208),(844,74355727132360018567274528),(852,9335065932723052249140),(860,68723637919785),(863,1153061708313116862),(864,113260906021007),(870,1751936540138848260),(871,9297861642867714990162),(872,1769950938648330244),(873,69827176136751),(874,69826236973103),(875,74357498236005667501957255),(876,1751958533056086060),(877,1823994134176776196),(878,3318039),(879,1842008532686258180),(880,3984965149814021595204),(881,81073589989720068),(882,3318025),(883,3350793),(884,3350797),(887,418868854299951133),(888,139646433132596),(889,3350807),(890,7674777876553801015432),(891,3318043),(892,3350811),(895,3318049),(897,3252517),(898,9408979015306290364578),(899,1135008823070654518),(900,67797240113035619478644897448785887238),(902,3252519),(903,9408965503957450809504),(905,3350823),(906,1769972931565568044),(908,1783483730447679532),(909,626462042853065778451165462615),(910,1819512527466643500),(911,1842030525603495980),(912,14352044320389790793794),(913,14499618272979467206722),(914,1819524076835520565),(916,4685941425714630156329),(917,1008875592206434356),(918,4027015221),(919,4095650118955552137298),(920,69825901346907),(921,1148519072330645557),(922,47832917008403),(923,8560325195776425787526),(924,14899929286),(925,262473514278206863475046973444),(926,10805313564),(927,3318085),(928,3557138473),(929,4021858607171692167176),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,218259904036963),(936,14610298737421724516418),(937,224307217989731),(938,633902378470167547584687022242),(939,47832447008787),(941,119989097627488584571437060),(942,3318097),(943,1134993426753814652),(944,631419546256306113692793381026),(945,549700692219197857197966205078),(946,1819512527802261548),(947,8523825199),(948,70126220505421030774784055),(949,628950013038418934335892283445),(950,3318111),(951,756685010740740136),(953,15053110685878018850874),(954,1134990128218931324),(955,1026900988382969956),(956,954843394345042004),(958,16912310325),(961,1134987379439861884),(962,1139512421825306709),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,1008886589873487968),(969,810728206269186100),(970,657604719426961424),(972,124809201172684),(976,12818284592),(977,4612176960270029594628),(983,2287666511357753499685),(991,8412476486222124974180),(992,69521167673649961752740008),(1002,490945691871838240),(1006,9261373532570748764310),(1008,631423777755100336306609701014),(1009,486445941139087401),(1011,3984965149812410720297),(1012,572025879535558743),(1015,68725987008597),(1017,8560320698774741164228),(1019,105011884122206),(1021,8191286718314249896081),(1022,31435797989182994966487072),(1024,123707407655048),(1026,8781695141208258961583),(1031,1139534415078768836),(1038,1153061707239112815),(1043,138548934582325),(1050,10804756496),(1053,1491011),(1054,262463237818372264577114095620),(1065,262463237818372264577114382342),(1067,103366442377268),(1069,8560329705973257527462),(1070,123314344747331700847657026),(1071,1819512527667970077),(1072,9445746390018014355616),(1073,1148541615004549255),(1074,382838957232398341),(1075,139650124464156),(1076,15100993705),(1078,8301967182756507205777),(1079,139652271947804),(1086,1139514621251829917),(1099,76473265944723366846775390),(1104,1112516666678870180),(1108,68726724984891),(1112,9408695262138332397718),(1114,9298203974172413624516),(1116,463924093772251215),(1117,126456051867702),(1118,69827377741886),(1119,51682885672982),(1120,105015844151461),(1121,563009333223923780),(1122,609136323133165828765366542398),(1123,140202162667727),(1124,3837386676579804168214),(1125,21103644531929143198848045331077283846),(1126,1139534415614607388),(1127,69827176489022),(1128,572017629976780822),(1129,69825297047574),(1130,51682885394454),(1131,34088551882774),(1132,1153061709319864540),(1133,6174728277),(1134,1148539965200285846),(1135,17114521810),(1136,116558367064148),(1137,123709488226454),(1138,4564012633351515192301978322608263),(1139,123707407384712),(1140,495453140528439366),(1141,12950091770787864870978),(1142,92369781587996),(1143,69823915520285844989608071),(1144,6641503475754548756532),(1145,60480052396080),(1146,1148519072331514006),(1147,1148519072331612310),(1148,1062975421309026473),(1149,1040457422433869993),(1150,9076843046387410722982),(1151,127008023134358),(1152,135255031472338),(1153,571983915489803958286568579094),(1154,123709354033357),(1155,1153061709319864508),(1156,1139514621721690274),(1157,15101255815),(1158,69827176415287),(1159,1148541614467235975),(1160,1148557008301686972),(1161,15436906601),(1162,4058752127205888040982),(1163,609126650177158998776142250116),(1164,5637570588),(1165,3691421732),(1166,468430991934283783),(1167,92364614303784),(1168,140202162569366),(1169,100061195714612),(1170,69825901232176),(1171,262470492037476332793191841836),(1172,247613700556306160653973995526),(1173,968383332164452484),(1174,9408695262688423854230),(1175,69823915520293541906776200),(1176,69825297104943),(1177,4026982453),(1178,7305658333200229924999),(1179,12818186272),(1180,98966583279668),(1181,101708449873960),(1182,833251696594714652),(1183,127557107761288),(1184,9335065932723455115348),(1185,101712006660136),(1186,5839167556),(1187,572016533283668015),(1188,1108003719122149526),(1189,127555698237603),(1190,1153060607593250925),(1191,125909182636167),(1192,9408852891972372971662),(1193,123709488152726),(1194,69825498669118),(1195,950360688727212182),(1196,1139534415481462938),(1197,13429788191944442880044),(1198,5704810547),(1199,1148557008301629628),(1200,140754602959056),(1201,77075810226508334890238102),(1202,8043748802220791185540),(1203,10134519894),(1204,7932928714643804045462),(1205,3837386668332997222436),(1206,2535563671855448907461402672087084),(1207,55529364168745),(1208,68726255484988),(1209,563017030140600349),(1210,4026867744),(1211,10805018672),(1212,69827377725500),(1213,69822679760934),(1214,8389361717),(1215,9224322400842373619866),(1216,1044961022799683748),(1217,5570527285),(1218,9445881522749001547998),(1219,32040260876468462655946756),(1220,4058752127206894788649),(1221,9408978976815262212124),(1222,77380587633858430155210914),(1223,127006345191593),(1224,32989040255012),(1225,1044961022799421573),(1227,139102919516317),(1228,1139538264443338957),(1229,9335160511064610136211),(1230,54429986775078),(1231,34088551882790),(1232,123709689569415),(1233,463926291520200745),(1234,9076870067983295602854),(1235,5132016674573406113616145903222837),(1236,15302156393),(1237,1013429776952729733),(1238,454892702644117542),(1239,17614035657403322253988199937570127876),(1240,69827377856604),(1241,69822679785510),(1242,5132058759699407531524040141357188),(1243,53332018872349),(1244,8389484597),(1245,9445881521099734106327),(1246,8389058613),(1247,1026920778988101686),(1248,51682885673030),(1249,4161085472),(1250,1148555905367113890),(1251,8389607469),(1252,68727664451629),(1253,4686036011750017957937),(1254,135254628819094),(1255,53332622442513),(1256,68727664844892),(1257,21103746035596512793178755023663218732),(1258,17248813183),(1259,11878776864),(1260,29140279623709),(1261,846777897297813668),(1262,127008962683044),(1263,8254881845),(1264,68726725247061),(1265,4612172464368527114300),(1266,563000536661000252),(1267,101167352037439),(1269,1148538865957093533),(1270,1148538865957134493),(1271,71335072983970160288563368),(1272,55528894308390),(1273,6778708053),(1274,69825297104947),(1275,572008833883758630),(1276,436900846605959197),(1278,1148555359906676919),(1279,9335047913926496059420),(1280,122602056810528),(1281,108308070047826),(1282,499952891126595616),(1284,572010484829167686),(1285,105007051751446),(1286,6715317457704702353462),(1287,30240126844950),(1288,8560320698775009263749),(1289,68727664902197),(1290,495453140125351953),(1291,68725651243061),(1292,1148536116573552735),(1293,1148540514217656372),(1294,486445938588909615),(1295,101165137272968),(1296,1108007568553975958),(1297,311992929939422362203222278210),(1298,139654017376430),(1299,32988100558865),(1300,572025878663061559),(1301,1013430876867526816),(1302,130299510718512),(1303,123159597285404),(1304,117109263745064),(1305,495453140528291910),(1306,68725315903517),(1307,9445872477612233072813),(1308,69827176489054),(1309,68725181661213),(1310,5172588922931881048809895034667170),(1311,127008694296791),(1312,135254360244371),(1313,118210789040275),(1314,8560320698225253294216),(1315,131407076245695),(1316,314470321470415540720478142508),(1317,8560329707623531487365),(1318,4685909891720273322016),(1319,1035926878865449012),(1320,4161011729),(1321,4021858639061556273222),(1322,1153045214430601376),(1323,1153060607928934560),(1324,1153045214095081632),(1325,118209849516195),(1326,68727664844860),(1327,123159597596768),(1328,101165808402565),(1329,896273507364388902),(1331,1035944471051493460),(1332,9076843046387410083975),(1333,68010121088617062100770900),(1334,572013781216305193),(1335,8781690634858913120422),(1336,77380587633862830483800224),(1337,1013430327111630998),(1338,1148541614467629206),(1339,549700692145365843807141281937),(1341,495453140528439334),(1342,1040435979809628310),(1343,1044962121102721159),(1344,1148541614467727510),(1346,8560113498003617153156),(1347,572016533284118576),(1348,262463237818372264576912957446),(1349,9408965512753543241791),(1350,74357498236005667501695111),(1351,8523726907),(1352,1071978770998018193),(1353,15302197353),(1354,3557064733),(1355,1153045214429700129),(1356,69827377872958),(1357,1135007172124975158),(1358,1135033560404377661),(1359,125356406022196),(1360,139653278580841),(1361,92369446576156),(1362,125356540239926),(1363,138553766936681),(1364,125358553505876),(1365,98966516506685),(1366,522466313918402277334697787524),(1367,9408979013657022865618),(1368,9335047910075655233576),(1369,824257697989820468),(1370,55528894308381),(1371,454896551270432809),(1372,68726255165481),(1373,69825297080375),(1375,9445881522749001416894),(1376,131398888128560),(1377,131407545172016),(1378,752191854459879465),(1379,15053020599039849799746),(1380,495453140394049613),(1381,1130538760830238870),(1382,11275624553),(1383,125359358812256),(1385,486445391383175204),(1386,74355690216365974753656982),(1387,307042076661112988414421516332),(1388,3557138464),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1392,98967321649204),(1393,507587455961990950708201242668),(1394,1148557009039925461),(1395,130307430523052),(1396,126455112343654),(1397,9408965512754617835710),(1398,32946955232168386186657838),(1399,122604070322238),(1400,1148553159339819206),(1401,3837386691973973729321),(1402,3837386693623241170985),(1403,936862535100989575),(1404,139102516822221),(1405,69825901404230),(1406,69822679752751),(1407,127008962322565),(1408,1008923420962299957),(1409,1144034165945630846),(1410,9335061429123894853728),(1411,4026794001),(1412,130299510718544),(1413,114905475432480),(1414,7181500496),(1415,77380661434362019033391324),(1416,968383331761438748),(1417,1040455223410622626),(1418,138553766772803),(1419,9740317738225044078596),(1420,69827377799228),(1421,8389484636),(1422,6308945987),(1423,118211393142934),(1424,8389361723),(1425,68725651234845),(1426,9408965508355497582782),(1427,69827176046639),(1428,3837386691975785865248),(1429,11275165801),(1430,1062975421309026341),(1432,2109620692289712716714784967737380),(1433,4685941425713019543593),(1434,549495786166698034),(1435,68725651120160),(1436,4612154448320146350157),(1437,563007134804615245),(1438,468430992672219143),(1439,314473646016437503046470615084),(1440,105007051849766),(1441,486445941273698372),(1442,8523702366),(1443,8523595835),(1444,68725986992181),(1445,98967590600869),(1447,572024229395554336),(1448,108312969494662),(1449,1026940575633997924),(1450,127008023158934),(1451,1067410290519703599),(1452,12683968544),(1453,9076766462650871070886),(1454,118207567093831),(1455,1108007568553697430),(1456,1148557008301424797),(1457,58830852235332),(1458,69826370846779),(1459,8154420226473410658320),(1460,12819111996),(1461,1819512527466668073),(1462,981902380337037398),(1463,118211594346631),(1464,463926292258414633),(1465,9335047913926496256052),(1466,67103315764164038528655398),(1467,122060219670551),(1468,1044962121573073032),(1469,932333093527847048),(1470,53330340872221),(1471,122408425186410819356295234),(1472,119688342092277903713206338),(1473,1004420928631717972),(1474,1153045214430625949),(1475,68725987065885),(1477,70126220933327874010955926),(1478,68726725247067),(1479,127008492937366),(1480,1044949476047986823),(1481,8560316187477793636484),(1482,127557309087877),(1483,8560316187478465282246),(1484,77380661434351023514378446),(1485,122060220588167),(1486,8523395679379461947524),(1487,69827377872990),(1488,6493974569610130817159),(1489,65894242622850078675615876),(1490,3837386693622704234528),(1491,631424986976103888759909777558),(1492,1468220762757849127),(1493,68726255427661),(1494,56628540227631),(1495,463901001544548359),(1496,468430992672694351),(1497,130300517253180),(1498,140202431144134),(1499,8191340761509778399382),(1500,1153045214564835488),(1501,140752589545632),(1502,572016533284118608),(1503,69822142816288),(1504,756685010942066728),(1505,53332622827552),(1506,51682885427219),(1507,631424986976103888759440015510),(1508,436900846203306001),(1509,1108007568553951415),(1510,454893802491338793),(1511,968382783885336742),(1512,571987392802971689),(1513,950348591616041092),(1514,4685941421315644186672),(1515,12349218951),(1516,69825901346878),(1517,14429511775),(1518,1153045214430208095),(1519,9335178527112722612397),(1520,53329871052829),(1521,810733701343641633),(1522,92369513922600),(1523,17614238568165740544017971682778382365),(1524,125908847091925),(1525,125908847075538),(1526,59380540940324),(1527,1139536613564719249),(1528,135254830145746),(1529,270245118056177705),(1530,436900847075975229),(1531,572010484829167645),(1532,10537189460),(1533,968375087236456583),(1534,8523224517305122979973),(1535,114362498449541),(1536,981901280825409620),(1537,123709958094993),(1538,1013431976714305681),(1539,1148538315932745878),(1540,633901773896590793771603263529),(1541,1148545463832297679),(1542,117109262975004),(1543,68725114380340),(1544,17114521813),(1545,1013431976714305617),(1546,1013430876867518624),(1547,1044935730676441223),(1548,876585),(1549,70126147096801536703266948),(1550,69826236964912),(1551,463901001410486280),(1552,1153061708312993982),(1553,8191322743814277611670),(1554,7932955736241568268438),(1555,32040297760945562395926534),(1556,34087612186641),(1557,68727664844853),(1558,69827176546359),(1559,1108007568553951367),(1560,69822679785494),(1561,68725181423645),(1562,77380661420849021262217422),(1563,1004372540053184550),(1564,3557179421),(1565,3691421725),(1566,139102651064525),(1567,139654017433777),(1568,11275468849),(1569,549493036112338997),(1570,14430101639),(1571,1008923420962250805),(1572,4160987153),(1573,1044962120297414791),(1574,9372081020260507680928),(1575,1013431976714674336),(1576,15053034108739421585474),(1577,1008907483882954848),(1578,32988570296337),(1579,172881056756119169842808993604425834897447),(1580,123709823770784),(1581,12012978229),(1582,69823015346224),(1583,8523251547150365376678),(1584,1153061706366836926),(1585,1013431976714698909),(1586,1013431975909367965),(1587,138554371571901),(1588,60480119504937),(1589,9445872513899808006341),(1590,68726725247029),(1591,127557309087889),(1592,15503909011),(1593,53329871110173),(1594,53330475188253),(1596,968387732627292295),(1597,752158315597078536),(1598,101165808402567),(1599,1130507972356915350),(1600,8523243567),(1601,1013402285940056093),(1602,1108007568822427798),(1603,6510067729),(1604,101167351988359),(1605,70126147105816983369056424),(1606,1013430876397371487),(1607,1008885487811149856),(1608,7674566190327542120583),(1609,4161241129),(1610,1076480171736342663),(1612,495453137709432877),(1613,123709689569413),(1614,123707407540374),(1615,127557309071529),(1616,2576128490155799620174094440783916),(1617,563003286044188704),(1618,727940178971584252433408524294),(1619,1040457421293019305),(1620,563003285440069692),(1622,1044960472104222856),(1623,140203236384913),(1625,463897152650002468),(1626,572025878662783005),(1627,122060220711095),(1629,16040902799),(1630,4685968447862754230310),(1632,126459139391593),(1633,123156577460320),(1634,1108003719927611575),(1635,34088820334630),(1636,121504558719036),(1637,55529028624425),(1638,1148541614467629239),(1639,123314344747336099095494722),(1640,572017632124248097),(1641,55528894382085),(1642,9408979023553500029150),(1643,4058752127206357917734),(1645,9408979012556504359090),(1647,1153060607929049248),(1649,116560313417863),(1650,311992929976338370547801489474),(1651,125358620573724),(1652,468429893161033796),(1653,1026937819740512289),(1654,67103426624814250410000526),(1655,47832447107091),(1657,572016533216993321),(1658,14315123789751604518916),(1662,57179973738535),(1664,2515291169097210980392989583048770),(1665,68727664771117),(1666,10256777048639016419346),(1667,122060220457095),(1668,122060220211335),(1670,69826371084375),(1673,2576128491667288936085707345477676),(1676,53332622811168),(1677,1135008822265348150),(1678,12876304794493026664514),(1681,6789194545579406164113),(1683,262460819745340580137078677510),(1684,572017631654699070),(1685,572017632325853246),(1690,122060220588179),(1691,55528894382121),(1694,116010960257179),(1696,572024230133956687),(1697,8560329705974398263431),(1698,119687567288493311217205314),(1699,562996686692458525),(1700,1067476821644779680),(1703,1062976521022226645),(1707,463904850171043881),(1709,53332488224785),(1710,69827377815614),(1721,549493036447842323),(1723,572024229798355023),(1725,8191336257911895941255),(1728,144297005627753958997277645950011090026500),(1730,968375087236645000),(1731,109412279885958),(1737,130857387729111),(1739,1842030525804879918),(1740,59380607877161),(1741,104465954168998),(1742,104465886945446),(1744,2150175606465360032561456914800686),(1748,68726725271643),(1749,68726724976693),(1751,572025875844210736),(1753,1107986675685277862),(1755,2150190453584401461496005454520324),(1756,123709488275639),(1760,97318457409577),(1765,2150158270771006118243477641109550),(1766,69827377815646),(1767,8389115949),(1768,495453138984509485),(1769,13221158997),(1773,9445746397716004733073),(1774,262474118076930293647676858374),(1776,12818284576),(1777,170161456337578082284215043043392762642460),(1778,563017031013433421),(1780,1819524075560099884),(1782,4685968447862754295870),(1783,34088887230481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744733 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c18089331059 0x23642ff832f1086 0x89e014889b044e 0x8dc05887a118c1) (w 0x20541438301043a 0x1ea404c85430eaa 0x13fc58287c702a2 0x2d640a782270a02)) (q (w 0x20543f8889b050e 0x107c60e42278052 0xe4c4f7422f9472 0x30742f5869d0caa) (w 0xfec11f8ad6855b 0x183460e8d0d0c76 0x36c05c882c8567 0xaca17bc8151122))) (q (q (w 0x8be343822f0a3a 0x210c117876b1125 0x1a9c42c882d18ba 0xbdc2ba8815050e) (w 0xa46618301044e 0xab444942f781b6 0x20b405c88910136 0xbdc3e380df0662)) (q (w 0xa1c11386a71986 0x2c2156c029102a 0x52c10e8427046e 0x210c19d80f501b6) (w 0x1ea404c8c5d06ce 0xc041b7814f02a2 0x2c63e38815050e 0x2c1211bc09b1125)))) (q (q (q (w 0xab428084ff0162 0x3082058c029044e 0x18dc1b3860b0676 0x330c40a82870622) (w 0x1f1c58289070bd6 0x226c33e86a10a02 0x822113c0290162 0x26a113c2270052)) (q (w 0xab611386a70052 0xc443e385010171 0xa4661881512de 0xbde01488910412) (w 0x1a9c2f58c1d046d 0x8de40a8287044e 0x224a194c0290562 0x2c1420a82ad0566))) (q (q (w 0x1a1c15883290d4a 0x89c0588cc310b2 0x15d40148815050e 0x89e014820905ee) (w 0x140406f82370d49 0x2c401482270f8e 0x2c639689268053 0x154c2aa84c50876)) (q (w 0x55440d880d1a32 0x24c51842278622 0x143c0b080f50296 0xcec61d880b044e) (w 0x27641b482770506 0x1e6c0aa88090622 0x1d92113c67d02de 0x8de1b783690506))))) (q (q (q (q (w 0x208454980db044d 0x89e2a3802913aa 0x3032156c4410b39 0x34742724227844e) (w 0x2ada194c58505ef 0x2f14291432f8532 0x23542494375963a 0x2f1458e86df06ea)) (q (w 0x183c1d188e886eb 0x107e5268554873b 0x19f43518b57124d 0xc0418a830506da) (w 0xa1c60c843b0d92 0x155425f84c512ea 0xa40aa8d190aa6 0x50411385cb0a8e))) (q (q (w 0x13965a288b288e3 0xec1b1896f1231 0x12fc2aa867d0b96 0x17ac3f145238aa2) (w 0x24644b783010d46 0x27fa2cec67d0076 0x16742808b670d02 0x172c3438447106a)) (q (w 0xa436485230872 0x11c611384710a8e 0x19f40aa85cb0011 0x1408d81308013) (w 0x7940c58063010a 0xc1442f825103c2 0x1be437386e9062a 0x2b1c4ba836d0e9a)))) (q (q (q (w 0x152414384470882 0x5543648c190012 0x89c2e585470052 0x11c428885150282) (w 0x2bb42f1832e800b 0x24646cc89f119fa 0x14540a0803b0e9a 0x11c40028c190a22)) (q (w 0x3662004c2270b96 0x89c2e580090bde 0x27c412885e28013 0xa1c4ba836d1232) (w 0x14540a0803b0e9a 0x89c0028c190a22 0x110423880090a9a 0x9ec1b740058012))) (q (q (w 0x36c4174009862a 0x89c0028be1010b 0xf32002c00519ce 0x309a08dc39301b6) (w 0x4c6246848f008e 0x2ba408dc5730235 0x1134160418b8b72 0x114c38d422788a6)) (q (w 0x14442628552865f 0x11c656b8a1c879b 0x1fc03684470f29 0x116c24683a10796) (w 0x12fc21c80d917d6 0x3341c985530aaa 0x9dc0dc825a8a47 0xc1442f87650526)))))) (q (q (q (q (q (w 0x247411b8091062a 0x173c38788191016 0x58411386eb07a6 0x1e6c3a6872300fe) (w 0x217a048c1411036 0x1d341b6831508e2 0x24460c828712ea 0x1b2433e82ad02de)) (q (w 0xbfc291850f0a2a 0xa434383cd0726 0x50400285750a8e 0x1c3c1758bd68123) (w 0x3542e78797003e 0x3645f580db1836 0x11c641a80cd0726 0x19f40b78835064e))) (q (q (w 0x148c287851710de 0x24600286870122 0x7c2a1832f0031 0x33406c847105fe) (w 0x35433e87970726 0xa4364815702aa 0xc9c00280910a8e 0x55c0aa814f0d0e)) (q (w 0x6b450543278122 0x6d467786e2865f 0x843e5891d183e 0x2741f483af0f7a) (w 0x182c4ff8a9113fa 0xa1c63480cd08e2 0x19f43dc87b70f2e 0x2742808470813b)))) (q (q (q (w 0x151c01486c90cfa 0x55c0aa814f000a 0x244193854d0a1e 0x142e0818a8123) (w 0x4bc49940058122 0x2763068d0c8123 0xf1a097c0d50f79 0x4be09782e701ea)) (q (w 0xc9e0a7818b82aa 0x1b6c059876513ad 0x1f343cb81910126 0x35448d80c10f92) (w 0x20d404180d9019a 0x24cc188830f088e 0x50400282970926 0x2f1415f85550872))) (q (q (w 0x8dc151885e88e3 0x36c41984938e9a 0x15541e681410876 0xec23889191a32) (w 0x6ac5a187ca88e3 0x18cc48c87c90562 0xcec242836d0706 0x24f40db80f9155a)) (q (w 0x35400f87bd0f6e 0x15540ed80d9019a 0x2122291c553097e 0x38c459894311ee) (w 0xa6446a86ad124e 0x18bc15b82950c86 0x27641b4824d0506 0x16760a081db0622))))) (q (q (q (q (w 0x1e745598083143d 0x24ec06d80d91246 0xf3421d84470b3a 0x155468c84710a46) (w 0x11c600281db0076 0x33f45d6854f0e11 0x1b6c4cf874b0b06 0xf4669835f06ea)) (q (w 0x1f243e682971266 0x33406a89190182 0xafc5e2815501b2 0x62c23881410076) (w 0x62e0028471029e 0xf4a1bac6c90d49 0x11c61c980830baa 0x148e00285550872))) (q (q (w 0x95a2a7c1550316 0x11c422982ff089a 0x95e06a87970726 0x142a7852302ae) (w 0x348c3ca418b8316 0x4400b817902f6 0x3641ea45238036 0xf560a78083022a)) (q (w 0x263a072c0e50eb5 0x196c4cc454f86ae 0xcf4114871e8b3b 0xda415a83df0682) (w 0xa5c4ec831109aa 0x1b4438980aa89ab 0x5342bc87810f0e 0x15fc0c886450ade)))) (q (q (q (w 0xbdc1fe84010652 0xbdc200863519ce 0xec3438b0d09aa 0x145c0a0800503b6) (w 0x155c0c585110a2a 0x13540b782568157 0x142ab80ab161a 0x62c28885150282)) (q (w 0x178c11b40ab8cfa 0x3543e642378e9a 0x50422082a3046e 0x144428a80ab1876) (w 0x2bb431e40ab8316 0xbde1b08341067a 0x39c2c18cd30db5 0x267c165873519fa))) (q (q (w 0xa5c0a08ceb05ee 0x5540ab8257161a 0x145400280ab0a9a 0x20ca055c18b0a22) (w 0xab424940e781b6 0xec073891904af 0x62c28885150282 0x55448c40e78156)) (q (w 0x2ae01d80ab01ce 0x1f4c073c15504ad 0x50405588b301aa 0x62c28885150a2e) (w 0x199c07a86988157 0xa0c05842f785ce 0x93417b8849055a 0x5044ec831106d2))))))) (q (q (q (q (q (q (w 0x5bc41a812e85ef 0x19f4288851505ee 0x4be002818b0156 0x1e4c17bc357036d) (w 0x36c06c80cd1246 0x1401d8327025e 0xcec0db412f8156 0x1bc4188878906d2)) (q (w 0xf543e980d9019a 0x4bc42782e701aa 0xec0c585170156 0x113437a40ab800a) (w 0x20ec1e68256825f 0x17541b9418b857e 0xc9e2ea898084af 0x3341c981f3079d))) (q (q (w 0x2aa0f9ca4b0106 0xfd411b43298b82 0x155410c85150a22 0x10e41e782ff084a) (w 0x20c23883930546 0x211c41888a71226 0x20ec05585b9000a 0xedc066837a846f)) (q (w 0x20c06c83d107a6 0x10e423885b91352 0xdce05580050aaa 0x171c44f818b19cd) (w 0x7ca0c5c0ab154a 0x62c0f9c9dd02f2 0x16e400283730a2a 0x62e19482370156)))) (q (q (q (w 0x62a11bc3430ed1 0x167457c418b81b6 0xf3c21283bd0032 0xe4c041847105fe) (w 0xdce2e087ca8653 0xf562dc83291225 0x16e40f985c719d5 0x14055818b07aa)) (q (w 0x4c1bf418b890e 0x1424383d489ab 0xeac55043d58156 0x1a541ff819b0ec2) (w 0xd2c06d80830356 0x62c2dc800505ce 0x7cc05589a907aa 0x1405585b907aa))) (q (q (w 0x30241808976800b 0x2ae143867d1222 0x62e40b8afb1041 0x15aa105ca8f0415) (w 0x36c14e8651026e 0x13d433e86c5155e 0xf5664082b6826f 0x1ee448f831101d2)) (q (w 0x20840c583a701aa 0x203401d8817026e 0x3a600288151036 0x1b1417087f71041) (w 0x15c02c880b0a1e 0xf2c49985630ad6 0x1ee403683111906 0x194432f837f1342))))) (q (q (q (q (w 0x33417f80d51012 0x3a41c980db17d6 0x205427a87d701b2 0x18fc51c40e9800a) (w 0xacc31d851d1762 0x191c093418b8c1a 0xadc1b38a890567 0x1f1c01e82870622)) (q (w 0x36c06a8791105a 0x1444a885901b2 0x15e607485c1019a 0x10aa2c1c46913d5) (w 0x2bec3c983a11342 0x36c37880cd07ae 0x2e4055803b01b2 0x8bc3e440ab89ea))) (q (q (w 0x4dc06a882f114a 0x170414380ab01b6 0x15e40a085d709ea 0x26841de40ab81d2) (w 0xbfc1e983cf0896 0x268c0f3838300ba 0x17bc10540b98312 0x2bec53d8d0d0be2)) (q (w 0xa1c41c8a4f183a 0x121c05c80db1832 0xa1c2bc86c50b82 0x62c67340b981d2) (w 0x2e44528085050e 0x1a1c0a080ab0d8a 0x175c2bc80e90b82 0xa1c4bb8c08810b)))) (q (q (q (w 0xe4c2e084b90602 0x21427a8beb0cae 0x214a055c0e90af2 0xf41b382b70566) (w 0x36443787890622 0x2d2a05cc7410282 0x17ac2c786a3047a 0xac460c80b9183a)) (q (w 0x2e614383930b82 0x17fc1cc81a90d45 0x26841e583b10032 0x36406d879300da) (w 0x196c32b839305fe 0x62e27a8beb08d6 0x11ac32d86570172 0xb8205cc4f517d6))) (q (q (w 0x1b1405c420b820a 0x3a42bc80850156 0x2ae06d8830810b 0x227406a87cb156a) (w 0xb8205cc0851032 0x15c02c8847134e 0x268418883cb1266 0x3541bf87cb00da)) (q (w 0xbfc3fc80d90316 0x196c32f86510726 0x2e427a8beb08d6 0x21604280051126) (w 0x18d467e85ef0379 0x1462382088173 0x62e24588d081d3 0x1442187f10541)))))) (q (q (q (q (q (w 0x20b41888b68837b 0x36c3e38d9d022a 0x29ec06a81ad0106 0x6f444d860d01ea) (w 0x214074884305ce 0x6f600281bf1122 0x210c17b800514bd 0x140de86c901d2)) (q (w 0x122c5ec41bd810a 0x30ec3e941bf95f6 0x6fc618420981aa 0x2f620dfc2090686) (w 0x20e20c5cafb0316 0x8f61a1822f81b6 0x8bc06d8a4f0315 0x6f409b81bf047a))) (q (q (w 0x18fc24585a08317 0xd0c46886af0d66 0x4dc452860d037f 0xc920c5c1bd0316) (w 0x3d45308115019a 0x4dc42782e702c6 0x4de0c581bd010a 0x2cc469382291839)) (q (w 0x29ec68683a715da 0x21243068afb073a 0xcfc1a288690ade 0x304c05c422f83b6) (w 0x29ec68683a70a1e 0x2bec5ec839d02c6 0x8bc43488490c1a 0x1efa05cc4f503b6)))) (q (q (q (w 0x3d45308115019a 0x2e442282e702c6 0x8be1418c1c8173 0x2140c580b9026d) (w 0x2e648981bd0282 0x2e424385d50651 0x85c60e40b9810a 0xa4209bc283061e)) (q (w 0x211a0c5c0b91876 0x14449818b10d2 0x2e405580b9010a 0x194c32e81d4810b) (w 0xb8414a8d368157 0x27c40d6835701ea 0x3a439588431122 0x205444d80850cc6))) (q (q (w 0x275401440b9800a 0x1a9c03740298172 0x1461d882c8173 0x3a42a7884281d3) (w 0x1444d80850052 0x21405c8005145e 0x2c3a014c0db000a 0x1404d867d0d8a)) (q (w 0x36c014808509ea 0xa60e9820a800b 0x46a04dc4b1124d 0x1404285cf03e6) (w 0x21619f8926800b 0x2e60aa81570f2d 0x3a641083431015 0x99c2d5842f0c49))))) (q (q (q (q (w 0x1afc32b8c7f0946 0x23fa08dc6670d7a 0x14b424c418b81fa 0x171c47d889e837b) (w 0x174c2d9420b9656 0x23ec40d42178766 0x229c44f820b031a 0x92105c8491112)) (q (w 0x229c58684390766 0x63440d8b630706 0x82a012c20b1112 0x16a2012c0250b8e) (w 0x133c349420b835a 0xa462e285a0847b 0x6364a185c50319 0x126c61183a10415))) (q (q (w 0x150407e85df0bba 0x21244598025031a 0x143c24e40259112 0x3f433682db0cbe) (w 0x1aba0c6c6a709ca 0x17742f0818d0676 0x63460c8942831b 0x143c359418d9092)) (q (w 0x82e16b8c230676 0x92150c98308f1 0x202a012c889031a 0xa1c5be418d850e) (w 0xbde01181e08567 0xbfe24d83b31061 0x1212192c5eb1425 0x14cc20b43999916)))) (q (q (q (w 0xe661c98398874f 0xf5e2f685c90c6d 0x1a8220bc6c51731 0x143d2828b16b2) (w 0x12e6274867f0076 0x22840bc81a707dd 0x126c1df83c3190a 0x2c1c3d3454f9216)) (q (w 0x12e414e854f0af3 0xc042b08165029e 0x494199813d0246 0x1a74122856502be) (w 0x48e33f84e90d42 0xc0409189590af1 0x53c25c867f0d42 0x48e274856502ca))) (q (q (w 0xa02092c28b0c79 0x5946ed413d82a2 0x5f40bf86608503 0x12e602c82e08667) (w 0x153e414803b1055 0x15e6002803b0ef1 0x33122cec52b1771 0xec60045a98cda)) (q (w 0x196c2db45df96da 0x18ce33484990c0f 0x48a329c66519a9 0x19940de46558a4a) (w 0x1a063268aca837b 0x184c35946958d3a 0x13bc2c146bb8a32 0x2aac41388368b07)))))))) (q (q (q (q (q (q (q (w 0x14b42a246df86de 0x19f436445458cca 0x1e72374c6a50d46 0xc745f946eb80fe) (w 0x19bc577849c8deb 0x126237cc64d0cae 0x20fa384c37d06fe 0x17f2388c8410076)) (q (w 0x2b222fec71f0efe 0x3d453e47138882 0x19d433983dc8e2f 0x1c9e18983668e37) (w 0x60432183250b21 0xc9618982bb056e 0x80c345807707fd 0xd2e1a582e70396))) (q (q (w 0xffe01d800510e9 0xaea15ac3130569 0x17ac5f5865b165a 0xe4c3498691097e) (w 0x5ec0bf85b28d23 0x1fb433483b30e6b 0x14f429b82728eab 0x20ac002854e8eb7)) (q (w 0x2b4c11681e08a9f 0x5ec537476b830a 0xb9452d477f82fe 0x1e1e1738a5a8f03) (w 0x303a3c8c4670665 0x23ac28f47958626 0x194e29686528f6b 0xcec1a18b5b0f19)))) (q (q (q (w 0x1f261a188d08f7f 0x440be801b0f7d 0xfca3dfc17b002e 0x19542b48565080a) (w 0xf5a32ac6c502da 0x174c3bb876f050e 0x5c008801b0b9e 0x10e464f87d68f9b)) (q (w 0x18dc31a8383050e 0x27743bb85ed13c6 0x1d5400587790f2a 0x5c008801b0f9a) (w 0x26f43c9475582f2 0x252c17382e90f1a 0x6c3aa85b9159a 0x1d563fc80170022))) (q (q (w 0x1e243e6c9671241 0x6c008878b0f7e 0x1f343c547bf802e 0x1f3600b801b0022) (w 0x5c008801b0af2 0x3f4468878c8f9f 0x189c219849b01c6 0xecc3df87cf100e)) (q (w 0x200c2bc878b0cd2 0x6c10d860b0eaa 0x1d563fc80170022 0x2c623bfc3b30efd) (w 0x173c00587770f2a 0x5c2bc88030b72 0x1dda3dfc0110036 0x1e544ee87cf94ba))))) (q (q (q (q (w 0x1fe40bc800b0ef2 0x5c2bc88030ce2 0x1e4a3ecc0110036 0x804174826f1b5e) (w 0x5ec0bc80831296 0x6c00b85791006 0x374c3f547e38022 0x172c3fa89dd1142)) (q (w 0x16bc3ec87e30ede 0x5fc0bd81790f7e 0x6c00b877f0fda 0x1f623dfc7f90022) (w 0x1efc3c647d98b72 0x6c3ec85af0cd6 0x5fc0bd80170022 0x1efe3fc877f0fda))) (q (q (w 0x2ae43ecc5710fb5 0x174c00587770ede 0x198c2d785b90b9e 0x15e440187bf0f12) (w 0x1fe43aa877f0fda 0x4400d817f02f6 0x1a443e74755802e 0x36c3c982b70c86)) (q (w 0x1e5400b80110036 0x200c2dc800b0ef2 0x5c008801b0af2 0x1e34173894a8eff) (w 0x6c0c482970fae 0x2a3dfc0170022 0x20c39b47cf8b82 0x25142e283830fae)))) (q (q (q (w 0x121c2c980170016 0xadc3df82ba8e6f 0x15c44c087930eee 0x1dfc39b87790f2a) (w 0x200c3aa817f02f2 0x5c008801b0af2 0x6243c387d68e6f 0x6c49982bb0f1a)) (q (w 0x1e2c3ca80170022 0x1dfe00b801b0022 0x19b43dfc9330f19 0x1f8e00b80110036) (w 0x4400d83ad1369 0x14fc1f947eb802e 0x19fc3f584990fdb 0x7c18887e30f22))) (q (q (w 0x1dfc4018c3d01aa 0x443c5877908ce 0x3023bfc0170036 0x35400d80170022) (w 0x2d6c18887a08f23 0x1e4400f82870cda 0x1fd4193876f17f2 0x5ec0bc817d0efe)) (q (w 0x6c3c5877902fe 0x5c3ec80170022 0x1dfe2e28b32864f 0x10bc69e8655013d) (w 0x1dfc3c4865311be 0x14bc0b1849b0742 0x1d543c6822101ee 0x1956008801b002e)))))) (q (q (q (q (q (w 0xcdc32a82b30fe1 0x441108215003e 0x1956180801b002e 0x1e2431f8a630f99) (w 0x137418c89790d26 0x1e4600b801b0022 0x51c2d2833b1339 0x1e2c3e685410742)) (q (w 0x1e3400b801b0022 0x5c008801b0eaa 0x199433e83331a7a 0x1e44401878b0442) (w 0x6c3aa8327003e 0x27da2d2c0170022 0x6d41a1877f16ba 0x1dfc2d287888eff))) (q (q (w 0x195442b810f0222 0x1e343c58755036a 0x34c00d80170022 0x444b345a58fb6) (w 0x26dc64e87f08cab 0x19f4199845b0caa 0x6c3c583270cca 0x148a199c0170022)) (q (w 0x31741b4826f02a2 0xcdc19988070686 0x1f5c17488570602 0x1e3411082150b4a) (w 0x5c3ed80d3003e 0x252a10ac0110036 0x16e42e287d705d2 0x1cdc3aa87db042a)))) (q (q (q (w 0x1cdc3c587db0f02 0x85600b801b0022 0x2d6c199c33b0d71 0x1dbc0be817b0cda) (w 0x6c00b80110f0e 0x148e2ff858e866f 0x5e60bf8179071e 0xeb43f5846d07e5)) (q (w 0x11b43f6417f82f2 0x5e40bf849f0936 0x5fe1d68b1e82f3 0x1acc4aa84db1491) (w 0x14bc3f889f5168e 0x143c19d87e5100e 0x5e43bb849b0f9a 0x3f43aa83371006))) (q (q (w 0x19b40be817b16b6 0x6c00b80110f16 0x201c30682908b4b 0xfd42d283a106ae) (w 0x1ddc2b787870ede 0x1d5419b880302f2 0x5ec3368b5b01fa 0x6c008878b02fa)) (q (w 0x27341f94179802e 0x3f4336817f02f2 0x5c00d80110f16 0x14dc29e83f282f3) (w 0x5fe18981ee82fb 0xe2a0f7c4fb189d 0x1cfc38f8773166a 0xc0c18780270982))))) (q (q (q (q (w 0x11ec23c85e30626 0x1fc448d8bad1266 0x237422d80e103de 0x11d43ff80110036) (w 0x1a9c1fa82970562 0x3dc3c683270eaa 0x5e4110835b0a82 0x1cdc3c5821b042a)) (q (w 0xa4600b80110036 0x6c148815b0181 0x8540bc80170022 0x107449340c18e6e) (w 0x18fc33b85a10523 0xd0c467860d17b2 0x2baa19bc7ff0fca 0xcdc3c486650cfa))) (q (q (w 0xc0c18788030c4a 0x164c10d89330626 0x17045d683f507c2 0x5c008878d052e) (w 0x8540bc80c10036 0x6c3aa87370f16 0x1f82060c0170022 0x86e3328431086a)) (q (w 0x5f43328c8507e5 0xfac10d8cec866f 0xd0c3c4817d066e 0x5c008801b0676) (w 0x86c0a5417d8442 0x8540bc87be8437 0x5c008801b0e6e 0xcde4cb83f28443)))) (q (q (q (w 0xd6e27e8169182a 0x200c18883370f6d 0x30410a82210626 0x4400d87370f16) (w 0x261c2644337802e 0x267c0dd8d050006 0x1c0c2f186dd1aae 0x1c7c3f28ccf0e32)) (q (w 0x2eb419b84150ffe 0x1fc43aa878d052e 0x200c18887b706b6 0xc0c18781790626) (w 0x1e2c06082150442 0x4400d8737064e 0x259c0be4221802e 0x5e43c680c10442))) (q (q (w 0x6c39b878b042a 0x11e2008c0170022 0x10c40a2401788c2 0x295200dc49b013e) (w 0x17b431e40c189e6 0x168c5d485a082f3 0x8562618b8c82fb 0x1592110c52d1441)) (q (w 0xcac51d432789ce 0x57c515433789ba 0xd0c4e58c5c86b7 0x115c515438b8ce2) (w 0x10d60848a7687e7 0x1e222d2c0f712a5 0x19b4332878d0686 0x1cde26386928cab))))))) (q (q (q (q (q (q (w 0x2bc239fc5f30d1d 0x44332837f06fa 0xdf407b849e8eab 0x1e3a3b9c01106fe) (w 0x143c3b9866917b2 0x126a3b9c7550f12 0x233c32182cb01c6 0x1e243b9801106fa)) (q (w 0x19a43c6878f0eaa 0x443b987090cda 0x19544b3849e8e13 0x441bf837d0e12) (w 0x99c3134655890e 0x5f2384c5b30b5a 0x1dce3a887558e8e 0x16e42e388b516a5))) (q (q (w 0xc7c4ef86908eff 0x1a463bc8bf9003e 0x2c3488ab90eed 0xfa432a8b6d0b9a) (w 0x1e0c00883ef07c6 0xfa432a8b6d0af2 0x1a4600883ef07c6 0x63c33984df0525)) (q (w 0x36ac52e86970c6a 0x1e0618f85ed17da 0x441bf837b0909 0x2db42bc84888f0f) (w 0xf8c1f483ef0caa 0x1dda244c7870022 0x10e42dc85d50f02 0x7c04183cb079e)))) (q (q (q (w 0x122440784f70f06 0xdfc1be837b06e2 0x443c386910ede 0xdc604183ce803f) (w 0xdec00f878f0ba6 0x1a443b7801106fa 0x2c2dc8370803f 0x19545b6837d06f6)) (q (w 0x441f183e907de 0x7c3bc86910ede 0x2c06d8778803f 0xdec1c085790efe) (w 0xfa41f7865516da 0x7c3c9801107c6 0xc841ed8926803f 0xc3626f84cb061a))) (q (q (w 0x30ba190c5110aa1 0x1b1409143718a4a 0xf243f988b48247 0x5dc3098b9e8703) (w 0x37a4498871c87df 0x15e63b2836c8913 0x26c46a0830d14b9 0x1e2a186c5ed0ce2)) (q (w 0x1e2a348c0cb01ae 0x1e2a3bbc0ef01f2 0x30e23bfc06b00ee 0x49c5d2478192ba) (w 0x4c00f47878ade 0x11444d0801d0f1f 0x1e860348c908f23 0x2c0a3dbc157144d))))) (q (q (q (q (w 0x22da3dfc44f08aa 0x1f6601d87cd899e 0x32ca3f0c1b5141d 0x190c52e47e3850e) (w 0x10bc219849a8fcb 0x1fae54681d48867 0x155a136c26d0c4d 0x8b41b747ed82aa)) (q (w 0x15cc42d47f38466 0x1fde14b82b48feb 0x32123fcc31918a9 0x97449a47ff8a4a) (w 0x976049842d07e2 0x142a1f8c4f70ac5 0x1162216c3e107d6 0xeb40094807884e))) (q (q (w 0x266c0e3480f92ca 0x19a40a482170f26 0x17a42b98aff1a86 0x5262dc8a9f15c2) (w 0x12cc213840504e5 0x85e26b8918838f 0x212622a844f04e5 0x1bee38a86fb02b1)) (q (w 0xcec16d865f1201 0x184c4b6484b81fa 0x21be62087f890af 0x1d1c3918b810e61) (w 0x252417047238e8a 0x168c2d081ad0742 0x1d1e23786548e63 0x1dce0b88b290ee5)))) (q (q (q (w 0x127a3aac7550e31 0x30f45108539101e 0x2f62438c10908ce 0x424411488b8686) (w 0x1acc2a5836c913b 0x22861a18822913f 0x229e08581030f25 0x2fb2467ccc90acd)) (q (w 0x23462f88c1d0452 0x20c246acd0906fd 0x23661d083b315f6 0x31520bec72302f9) (w 0x2372391c7bb1556 0x19b425148dd8eb6 0x71c39c48eb8212 0x1fb247dc4250a9e))) (q (q (w 0x13c43dd84bf0872 0x1aa4416840504e6 0x19b45e548fb91f6 0x5260a4854e920f) (w 0x20ac07b88ff0bd1 0x20b425f8439073e 0x23ec2028505096a 0x247e1d985e89223)) (q (w 0x23ec2028505176a 0x155a488c9111072 0x236c415492182ae 0x244641484bf1222) (w 0x13ac491c28b0e45 0x1e74202844b04e6 0x23ec41b891108ae 0x112c51f82729223)))))) (q (q (q (q (q (w 0xe4c2b988b4926b 0x23ec20285b9153e 0x1e72488c5e91222 0x112c226882d1242) (w 0x101425f843904e6 0x20b43f687ba927b 0x10e449e84e709de 0x12d424c44ef897e)) (q (w 0x19a449a83b30a0a 0x13bc414800b1056 0x244447d8405038e 0x17e41838a4889df) (w 0x8cc2c4882f11d2 0x193c4bc89b10bd6 0x209446e8c851072 0xf0c25a80f7094a))) (q (q (w 0xe843ed880f077e 0x13bc41881c7080a 0x23ec41b84bf1222 0x1b0a0e3c1c70e72) (w 0x24c0a241338266 0x160c2268272877f 0x24840aa879d0f76 0x20a420284390aae)) (q (w 0x24440e3882b0016 0x248c3ce43c3897e 0x20b427b84e71092 0x20a447d88370786) (w 0x24440e3882b0016 0x18ec13c8d128787 0x2c8c3ce8a390be6 0x139c3dd8849149e)))) (q (q (q (w 0x8cc1cf882d09ee 0x20e433889791362 0x20ac00588290786 0x24442778831038e) (w 0x20cc41288fb106e 0x2d0a0e3c4bf0872 0x17b409242338b76 0x2fac22b882f0f3a)) (q (w 0x4962e081c70872 0xf2a13cc60d1bd9 0x155c21c84470dd6 0x55419584770706) (w 0x9221e1c4dd0632 0x8940188037051a 0xd446a482eb013e 0x203c530835905f6))) (q (q (w 0x11b41bf8ba70e1e 0x237c07b865708de 0x1f6c332852d02c6 0xeb43438129066a) (w 0xc6005882b076a 0xc6401889791071 0x2c41585a509ba 0x1a4c3378c348063)) (q (w 0x20e41e18665075a 0x5542a989790a1e 0x1a1c018882d0d96 0xc6426e800b1056) (w 0xc41d983c28063 0x20b204fc00b1056 0xc41d9809f0b4a 0x1a5a018c00b1056))))) (q (q (q (q (w 0x55426b83190faa 0xa362878738813f 0x9ca19acb3d175d 0x293a1a8c5390a7e) (w 0x7a1e1c60b1b26 0x2e5424d80690202 0x1cc2034c54f07a2 0x18fc19d866d0212)) (q (w 0x1ca451c86b31046 0x2fa225ac1490a9e 0x11e2277c54f16e6 0x1dcc68086450a92) (w 0x2d3c356850582e2 0x17e656f87730c7e 0xb4c0558aff003d 0x301c33080550186))) (q (q (w 0x18744cc827308da 0x364c2b985cf0b66 0x19f42a786650766 0x30e084854e8157) (w 0x155c0b884c11445 0x2fa431788290aaa 0x261419d869b06da 0x20942ff875b0d86)) (q (w 0x183c33284871066 0x20e433e8653105a 0x182c6c988310786 0xddc35142d38a9e) (w 0x155c28784bf0d86 0x28021bbc67d0aaa 0xcec37486c3097e 0x18bc1b7836d0602)))) (q (q (q (w 0x19f433282d306ee 0xf0c41c8653105a 0x126a169c54f0c16 0x265c07b8bef101e) (w 0xb4c0aa87bb0a82 0x19f43ed816f0f3a 0xf0c41c8653105a 0xb4e0a4854f0c16)) (q (w 0x119c5f488c716e5 0x10ec28243778a9e 0x1eec0aa89f90aae 0x20cc41284a509e2) (w 0xb4c2ba854f090e 0x2ac41883771052 0x141625f81490d0e 0x5544fc850f17e1))) (q (q (w 0x14141398bef0f76 0x5bc3ce88290cca 0x231c0a483770cfa 0xbe4361462f8a9e) (w 0x5544fc82430a1e 0x114c35187bb0826 0x19942ff838f17de 0xddc414867d0a9e)) (q (w 0x198416888228487 0x1684323856d0596 0x1264071833b0742 0x90c3ad88dd0d86) (w 0x153c33282d30c5e 0x20c433e816f0f3a 0x2a42121c1490156 0x1f6c3ad8273101e))))))))) (q (q (q (q (q (q (q (q (w 0x52433e816f0f3a 0xb462a7824308da 0xb445f789b70f75 0x1e74414824308b6) (w 0x5241bb867d02de 0x98437580ae8487 0x1e741f0840f0c4a 0x2be0e380ab1976)) (q (w 0x203c1e5807511a9 0x11dc1c180af0eb6 0x1414317845b08de 0x153c3ed84bf038e) (w 0x19f40b7879d1052 0x1d6121814906ee 0x52433e816f0dd5 0x53c3f98ad6815f))) (q (q (w 0x2cc31b84410876 0x2024130828718d2 0x203c2ea8625094a 0x20941e583d3075a) (w 0x1e7416985750fb6 0x32ec0a4867d02de 0x153c05780ab0486 0x11e441440af8d0e)) (q (w 0xe842d0426186ee 0xb4622d86450932 0x1d43ed89ed101d 0xb4413084d10f76) (w 0x199405588310eb6 0x20a42a7814905a6 0x161c374440f86ee 0x1884057806910fa)))) (q (q (q (w 0x103c5da8273089a 0xb4413084d10f76 0x199416987db0eb6 0x1e742a388290a9e) (w 0x20c41bb867d02de 0x1d412181490156 0x189410e86a280d3 0x1a41f085ff17de)) (q (w 0x5bc3ce824300ea 0x1a60a480ab0cfa 0x16740a78a510921 0x1514362833b148e) (w 0x153c034882d0ca6 0x99c2d940698156 0x19a41d985730b9e 0x202203ac6230c4e))) (q (q (w 0x173c2ea8831096a 0xa34184879d18de 0x1a441c82d30a9e 0x18fc2a68a388157) (w 0x16842fc83610c76 0x13bc418882904f2 0x20941d083ad0766 0x5242a784871066)) (q (w 0x1a441c82d30aea 0x2c2434e40af8d0e 0x113422982730cfe 0xc2421c81c70f3a) (w 0x5242a7828d0156 0x2bc03486c905a6 0x1cc417f40ab905a 0x208c297866d0212))))) (q (q (q (q (w 0x1ab419d83430c7e 0x2d7c5ad40af8d66 0x6b4411866d0212 0x9e42d3833b0686) (w 0x8761d083b31062 0x126c07187c91139 0x2ac057850f043a 0x153c16980691072)) (q (w 0x32dc2a740698292 0x2ac3e488228157 0x2ae2a7849b01c6 0x20bc2a788d90a1e) (w 0x23642a740af80d2 0x7a10ec069105e 0xc240e9879d0722 0xd44418865f16b6))) (q (q (w 0x290c398849f105a 0xcec33685a50156 0x1acc08486ad0c7e 0x153c0578149043a) (w 0x208c1a186b28157 0x4d2055c0af0156 0x20a42bf8809070a 0x2d545988aed0ba6)) (q (w 0x38c31f86770b62 0x234c5a3890d035a 0x20bc419882513ee 0xecc30986150c16) (w 0xd0c2a780ab149e 0x2be03481491046 0x153c0558b8f149d 0x18ca10ec0af0a1e)))) (q (q (q (w 0x87407182cf035a 0x208c1a180af0a1e 0x2ac52783b30c16 0x126c06180af8a9e) (w 0x2ac52783b30a1e 0x16942a740c38a9e 0x87442e882c843b 0x6b40f081850e3e)) (q (w 0x196c40485b7050e 0x20a40c580a308b6 0x20bc419882516aa 0x19a430986150c16) (w 0xecc05780c3168e 0x1a9c2a780ab149e 0x2bc08480690292 0x3dc2a740a38a9e))) (q (q (w 0x119c61e88dc8157 0x102c63540af8a9e 0x23a2061c4950796 0x23fc24f88310742) (w 0x1994034882f0292 0x28c41c80ab0a9e 0x8760e3829c830b 0x30a121c07917a5)) (q (w 0x1a42a786b5043a 0x23a441840c38cfa 0x30c24d83a10766 0x11bc23682730486) (w 0x1f6c3058433030a 0x153c034882f0292 0x30e05188390156 0x361c3dd84d11409)))))) (q (q (q (q (q (w 0xecc1da883111d2 0x1b0c24d833b0742 0x1a441781490fb6 0x20a42a7867d0cca) (w 0x28c41c80ab015e 0x150441c40698186 0x1a62a780690146 0x238c354826b1319)) (q (w 0x20b432985450d8a 0x19f42a787db00d2 0x1a605580a31072 0x105c41680d117c5) (w 0x11bc1d683b3003e 0x150446f84a10936 0x28c41c80ab00d2 0x10cc54840698a9e))) (q (q (w 0x2ae0ae84348147 0x2be2b481c70ac9 0x19b4155810305b9 0x121c35388f08187) (w 0x20da0a4c0f708ea 0x58c057418580d2 0x246404f882d0a5e 0x1a1c0a484750d8e)) (q (w 0x876334849c8293 0x9ca0a4c1490309 0x19e41f3426189e6 0x19c43588b9f04b2) (w 0xa763418c34851b 0x1af44c6826b1309 0x5ac2b142d18cfa 0x986273826082d7)))) (q (q (q (w 0x107a169c3430bc9 0x3bc3bc42ff8a2e 0x190c37a435181f2 0x114c3d04361938e) (w 0xce019841286ef 0x197c1d083c516b5 0xf16084849d0936 0xf9e435800510a1)) (q (w 0x103e33583b70dad 0x744402826b05c1 0xc643e1426b8cd6 0x1c240e983e88827) (w 0x19ac4c989170b66 0x105e06582a50ae6 0x1e2a20fc573081d 0x32c20f87790f0a))) (q (q (w 0x15cc20b899305c6 0x10d64c9837c882f 0x16bc2d6817b03a6 0x5ee06585730cd6) (w 0xd3c063890903e1 0x105c66d867d0c3e 0x5ec152857302e6 0x162c2078b5082e7)) (q (w 0x11cc1f28609116a 0x15cc33589c50cc2 0x5ce0b980cb054a 0x163401c840f06f5) (w 0x5ee0658573034a 0x7c625f850f0501 0x107c1be83e90e11 0x5cc06585730cd6))))) (q (q (q (q (w 0x5ce2b9899302f6 0x9ac42d80570869 0xa942b9817303a2 0xdea0b9c0110196) (w 0x69c0bdc58d1422 0x16bc2d681d306fa 0x5cc00880cb0ae6 0x69c00f41d18cd6)) (q (w 0x12042c6417b82f6 0x1adc1a78661034a 0x15c13582e1144a 0x15cc0bd81d310b6) (w 0x5cc00880cb054a 0x1b5a0b9c1d10cd6 0xdea0bdc66b0776 0x69c32a41a58072))) (q (q (w 0x19ac39a81a50b1a 0x15cc0b9817b0196 0x148a0b9c1730766 0x6960d380130736) (w 0x69e0d3839b0b1d 0x1a8a0b9c5cf02e5 0x19ac01441d189fe 0x204401d88128053)) (q (w 0x20a4005882a84d7 0x19c43158a128503 0x21bc3cd439b8626 0x33406c83e88777) (w 0x139c27982c087cb 0x202418989e2882f 0x205c54980db0bda 0x205a20fc3830726)))) (q (q (q (w 0x10e42dc85cf02f2 0x310420f83cb079e 0x207c1db84a900da 0x28c45aa8813000a) (w 0xaa446041799022 0x156c16b8205083f 0x174c1a582e70106 0x24643fc879c886b)) (q (w 0xcec1708295056e 0x19ac254828706ce 0x7a220c79503a6 0x1104239c0cd01b2) (w 0x110607a847501b6 0x5e421ac1cb0869 0x4407a84750882 0x9341fd892682f3))) (q (q (w 0x2c841b783690d2e 0x190c4bd4441966e 0x886332822088ef 0x2ba2240c7ff1355) (w 0x13d44a044918b82 0x12a607e8776892b 0x21b2091c5270245 0x17540f944b582ca)) (q (w 0x13be3368b5a83e7 0xfca1b8c46d06e1 0x150c10d43f382ca 0x14162ed85fc8437) (w 0x29da291c4511269 0x7cc194452782ba 0xca62df876a83e7 0xc32082c10511c9))))))) (q (q (q (q (q (q (w 0x2d14146430d8b8e 0x110658d8440851b 0x210205dc1550175 0x207a2a6c88f18ba) (w 0x1704455455b8b9a 0x161e17a871c8adb 0x2702192cdd30649 0x5a40f783a10a1e)) (q (w 0xe0c55188b50702 0x16e422e89451476 0x12442b9803b0ab6 0xc922dfc00b1526) (w 0x15b4192c00b0b72 0xf3c1db85e91226 0x3444a2801f0706 0x2c2dc80d30192))) (q (q (w 0x17e62df80830076 0x2c1b98a350ad9 0x7a2fec5f90076 0x684065899311de) (w 0x16e43dd860985d2 0x20da310c5730106 0xec3108a350c12 0x16fc041800b0b72)) (q (w 0x18262fe85730bf2 0xaec42681810695 0x182419288271266 0xec008800b0b72) (w 0xc962fe85f90b7e 0xc945538a350b3d 0xc9601d800b0bf2 0x2e7a098c4e50261)))) (q (q (q (w 0x441a744e58e5e 0x228c2e5881e8b3f 0x48408e878e8b7f 0x45e08b84b08bf3) (w 0xc740f482311321 0xdfc2d4878c8963 0x129c349437d86fa 0xec43b44a78ce6)) (q (w 0x17f633889d08b53 0x19a42b985cf11f9 0x188604683768c13 0x30a20bac6c702e9) (w 0x1443c462582a2 0x19b442346278076 0x18be22582188c57 0x14bc327c627110d))) (q (q (w 0x265c31785628cf3 0x18be32784fd02be 0x18bc29585250431 0x57c0f745258c9e) (w 0x149629286790c5f 0x2e7a1fec3fd0e7d 0xdba33cc41b0832 0x14408467f8626)) (q (w 0x56c5db469b903e 0xc9a354c53b0d3b 0x36e442643278a52 0x1ade07b81148d5b) (w 0x1dd236bc0cb0f05 0x2e5a375c0f301ae 0x23da384c3c90812 0x170c54347298cb2))))) (q (q (q (q (w 0x17140da88c88e5f 0x1cd60f7880e8e63 0x12f609084eb0979 0x1cfe23484e717d5) (w 0x1d6e2a080f7171d 0x226400585b90755 0xd7c42943ab864a 0x34ac098834505fe)) (q (w 0x1d0430584c1099a 0xe8402385ad08f2 0x5cc41b8a09117e 0xeac40f85bf0ae6) (w 0x21ac45785930cd6 0x145c00585b908ba 0x4c61928899116e 0xcec06881b70ebd))) (q (q (w 0x2fdc2ca87d11a56 0x207c19288991412 0x4c4455800b0b8a 0x16644e04131916e) (w 0xd0c11b89f71156 0x2c2dc8131109a 0xc9444c88b70a2e 0x24a40d68cee8263)) (q (w 0x20c0c0814d0406 0x117443585c71236 0x8de14b800b0b72 0x20dc1d5c0d30d9d) (w 0x226422e884d046e 0x35c36b4237864a 0x305c11a800c8b2b 0x200c3c182470d16)))) (q (q (q (w 0xd2c2b6400d857e 0x16e4401800d006e 0x3bc15588f6801b 0x4c40058237001a) (w 0x1b346a28bc4801b 0x11e43808703099a 0x5342bd80270992 0x20dc48d8945052e)) (q (w 0x22bc0068d1b05d2 0xc9444c845d10d6 0x2c2ad81db0016 0x1a0c0908132801b) (w 0x128c47587ea806f 0x3be23686690a72 0x3c43c141318ae6 0x32c48b413381f6))) (q (q (w 0x1ec20a6c2a501ae 0x58c5eb88990612 0x126c28782e9078e 0x4cc0658783076a) (w 0x21fc006888d01ae 0x3ec63e413381b6 0x91e1528968846f 0x21fc00682371119)) (q (w 0x19a4303434b81b6 0x6d430588ab11fe 0x143c4fb86b3035a 0x1c1c1a183b50936) (w 0x3444680fb0696 0x4cc06d887f103e 0x1432099c595116e 0xeac3e8845b1432)))))) (q (q (q (q (q (w 0x21fc006888d01a6 0x4cc44c86eb01b6 0x3c42378a808697 0xd2c48785948757) (w 0x21fc006888d0266 0x1ec2099c6eb01b6 0x13446ad434b82c2 0x58444c87d10f62)) (q (w 0x4cc0a7816302b6 0x1d52099c0db10fe 0x1bcc68244a3951e 0x117c23083df1942) (w 0x85c41b43df8c92 0x2b142d7421780d2 0x156e2e7857313ba 0x15b60b18535015d))) (q (q (w 0xdc61b883b904e5 0x112431d825906cd 0x1c8413b87590e46 0x1a5c33985f30e36) (w 0x105441288330d26 0x20a409484bf04c2 0x1b7a130c82d0062 0x53c22b879d0516)) (q (w 0x1fe21dcc0af0ac2 0x300c3ce44158516 0xc1c454457b882a 0x166633889c68b2b) (w 0x16022d6cc0f0309 0x18fc3398259026a 0x106c4548a5d06ce 0x366459d828707ae)))) (q (q (q (w 0x16b409ac5c90bda 0x106e4128833030a 0x20b4296852318c5 0x11d414084bf099e) (w 0x17463d86328b5b 0xe0c1eb83cb0c16 0xa1c2f685c90dc2 0xa0429685230766)) (q (w 0xc43dd85ad08ea 0x26ea2dfc5c9030a 0x27441eb866f0c16 0x1eec2d685bf0d96) (w 0x106c23a80310502 0x20c434385c90cc6 0x20b220dc287030a 0x2cec49384c3170a))) (q (q (w 0x36644a384bf0872 0xc346a087bb0bfa 0x1b1c33885990b2a 0x2094419841b1072) (w 0x6142f686870b92 0xedc5c8441b850e 0x17b40ee83d68b2b 0xa4c0fd893883bb)) (q (w 0xc5c6cc81dd1676 0x20cc09a8aab060e 0x106c2f685c9104a 0x6c42d14135830a) (w 0x57c05741dd8c22 0xe5c03d83d2815f 0xf5e203859080f7 0x11e2062c0c50cc1))))) (q (q (q (q (w 0xed46c3441b88b6 0xd0c63a45998936 0x31606380c48b5b 0x3fc3c9819b17f9) (w 0x1b1c05787ba818f 0x20a457080310a5e 0x1a441b81db0292 0x5e441b40ff905a)) (q (w 0xc94414819b80d2 0x3fe41680ff1056 0x161a2dfcbf51179 0x17cc2df8b7f1bd2) (w 0x2c8411e88251066 0x20a426789b11a06 0x61407f88390ce2 0x1f6c21a40ff8336))) (q (q (w 0x3fe07a80ff1012 0xf020cdc1cb11ea 0x6740ff892f0476 0x72c65385d10ec2) (w 0x6ac063876083ff 0x1f6c0cd81ff0ba6 0xafc49d81cb01fe 0x4d440440c783b6)) (q (w 0x31c570419b818e 0x156c56185888357 0xa0414385cf0726 0x31c404866b0356) (w 0x66e0cd882f0ae6 0x173c2b983b30701 0x1a409a882f072e 0x1b2a063c0c71012)))) (q (q (q (w 0x31c0cd41358cfa 0x6ae03486ca818f 0x31c45387db1739 0x66c07f85410336) (w 0x9e419d83c4818f 0xe843878839149e 0x14bc0b185a50cae 0x31c41885c11202)) (q (w 0x143c48340ff8cda 0x18fc1708a390cbe 0x3d42d385a1035a 0x293c33688310b82) (w 0x37340c2419b818e 0x7fe06388310a1e 0x11d42e08cb70501 0x7fe0ff80c71062))) (q (q (w 0xe8413c833b0335 0x20c42e0828103fe 0x46a0cdc475018e 0x20e41ab85410356) (w 0x170414080ff0336 0x3d423a80c71062 0x57c092856681ff 0x5242a7883709ee)) (q (w 0x33241dc41259052 0x153c41b81251556 0x28e2092c8290292 0x19c441881250a1e) (w 0x5242a786c7106e 0x1fa2092c6a71052 0x494416419b949e 0x153c41b882b0336)))))))) (q (q (q (q (q (q (w 0x3fc06388290292 0x153c04f8836824b 0x246407f88290292 0x11042ab419b81fe) (w 0x7fe26b83190357 0x9820cdc19b1059 0xa0627b87bb1556 0x241443143818a8e)) (q (w 0x246406687930af6 0x66c092883901b2 0x20a40a4854f106e 0x31c2f4828101fe) (w 0x153c41b819b0a8e 0x49607f88290292 0x202449d80d91559 0x49423582bf0fb6))) (q (q (w 0x15ea140c0ff1052 0x143c06a87bb0702 0x20dc415845b091a 0x20a409284670a9e) (w 0xe0606385e901fe 0x76c1e583930bad 0x1e4c14089a10856 0xe8412180d91566)) (q (w 0x11ac06387db0702 0x3fc414812508d2 0xfec34740c78336 0x1b6207fc4d30aa2) (w 0x28a441541258682 0x20b403488370292 0x20da0cdc0c71046 0x208c41680691452)))) (q (q (q (w 0x31c4504281818e 0x17f41e1882e8703 0xe0454c8069106e 0x20a426782811056) (w 0x20b403488370336 0x10ec28a85508337 0x24621c0c82d0503 0x20dc5c38381099e)) (q (w 0x20b428a84870a9e 0x20b426782168703 0x85e243854f106e 0x2464349867301cd) (w 0x20dc41288330f2a 0x31c41184870a9e 0x20b410b838111b6 0x20e420d88de842f))) (q (q (w 0x1a441b84cf0336 0x20ac0a48829105a 0x2ddc167419b842e 0xd0c0da85c51666) (w 0x20dc50d857a842f 0xc9448c81c70a9e 0x66c228819b1056 0x5ae27b816a838f)) (q (w 0x29121c0c5350335 0x16e45708a9f0102 0x9842bd40818336 0x5ac3dd8aab0102) (w 0xc9441485470702 0x153c41b819b1056 0x57c1f84081838e 0x10543dd816b8a6a))))) (q (q (q (q (w 0x66c41583251052 0x1e740e3854f106e 0x20e2040c8390102 0x66a0e3c19b0ada) (w 0x66a130c0810a46 0x6742c7438188ae 0x6d420182f31012 0x196c4648273174e)) (q (w 0xe842128c850cae 0x169407b8901105e 0xa2c31e85eb0bda 0x71c2af83810f3a) (w 0x19940cd852d0fb6 0x20c421c88390102 0x31c41182610bd2 0x9861f5829c838f))) (q (q (w 0x16e4570807b153d 0x1eec67180310f26 0x20a40cd88390756 0x1e4a03dc0810292) (w 0x1ec27d837101a2 0x14b41d5816d0ac6 0x20e404086650336 0x71c1ad4149838e)) (q (w 0x1e74491819b0102 0x71c03d41498292 0x13ac40785a480f7 0x5243ed807b09f6) (w 0x1ee0c280810336 0x29d20a4c15f0335 0x1f6c0a48c850e6a 0x204332819b0a5a)))) (q (q (q (w 0x52603d80e31072 0x1a441b891f0061 0x1ec07182211052 0x1eec0cd88390102) (w 0x1ec071849b0292 0x66c41c80810a5a 0xe2c0578aaa8063 0xd0c36388bd0a1e)) (q (w 0x31c41181850d0e 0xc601886a70336 0x1f12034c28b11e5 0x2db203dc8830a1a) (w 0x1682040ca5719be 0x13e45b640af883a 0x11dc35740c789d2 0x1e9a0a4c343036a))) (q (q (w 0x1b9458b418582c2 0x2f3414b8ab70bc6 0xa1c0f081b303ce 0x34120cdc1890b92) (w 0x178c36e819b0006 0x22241a18297156e 0xd0c143836d179a 0x71e00285a88337)) (q (w 0x18820f0c7af1321 0xb1451c422182ba 0x15dc076801e84e7 0x2234006887e81db) (w 0xb1628b8ca2853b 0x12f21adc90b003d 0x2bf412d43718a52 0xd2412986190372)))))) (q (q (q (w 0x199429b8c848373 0x1014203869484a7 0xe06064801e84b7 0x35c0658237003d) (w 0xf0620c85568773 0xaac638846f0f81 0x8dc1e38a61003e 0x124400543c381fa)) (q (w 0xfc614d8d72878f 0x13602c804d0795 0x2202201c31f03d1 0x1f0a20dc88f064a) (w 0x3002215c7c5064a 0x203a21acb6d064a 0x19b40818a430ffe 0x221c19288788207))) (q (q (w 0x11ae6d589268883 0xc740f482310575 0x133c26b87c28463 0xfa601583e8897b) (w 0x21c21ffc3ff1105 0x71c44245238cda 0xdae269836a838f 0x1a9229bc53b176d)) (q (w 0xc5c38f454f89fa 0x42424085628ab7 0xec3e244818a5e 0xc0c55b455f8f86) (w 0x2ae4446456d8532 0x161e5c387bc8af7 0x169e27885031801 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16980287575),(3,1182075622925584638699248678375628351238979588),(4,24741763350557),(5,6980034645),(6,138546787311701),(7,127008694263955),(8,163),(9,119860593524869),(11,6174711827),(12,119860593524871),(13,67103315809224227145515142),(14,119860593524883),(15,9798992004),(18,7181353014),(20,1040435979809603719),(23,7674732831760427630725),(24,1474612),(25,4787215711312213236697871265726632),(26,51683154124822),(27,631423777459952433325743014045),(29,16979255381),(38,114362363994247),(52,60480052396049),(55,9372085527155850346583),(56,936835043887792261),(58,1144045712361316558),(61,8265105201110352314453),(64,77380587521265141942583382),(66,2576128490155799620174094440710188),(67,55617339886213689806479454),(72,418865005472260125),(77,172881056532977998254357296043803621556250),(78,69825901322327),(79,8389402653),(81,8191322756459667832977),(85,67103315912816914985099409),(87,4058752127208774164559),(88,2150158270771006118242927549726764),(92,85771571437601),(93,314468810091798109047516110877),(94,101165808377992),(95,896324638614970502),(96,1153045213960839328),(97,968375087236694163),(98,619044376919488645341228990619),(99,9335065932723589333078),(103,1144040764491153513),(114,14647106643980540108804),(115,32040113293504824629190685),(116,1144014372185038888),(118,101165808410756),(119,70126220951344472684806312),(127,563017030140936269),(129,8302003219251651166355),(130,557130448407167381872800047239),(131,14899929223),(139,698236568946338024480699547666),(141,77380661294731186580938902),(145,140204712927451),(146,14352044305545041469484),(147,468430992672546863),(150,1031427681043259561),(151,932341890627543176),(152,70126220964855271566917800),(153,16912916604),(154,141304358985952),(155,572013781082062893),(156,8154397717272777048200),(158,29139809837073),(160,67),(164,572017632728244265),(166,9076694401758298284194),(169,436899746758762513),(181,1148541614333493405),(183,1139548151658323985),(184,53332018831392),(185,127008962437301),(186,9372081020260373356704),(187,57180980633648),(188,127007888695421),(189,8560329705974398378119),(190,172881721430971722681351005769601171161154),(191,572025878663045173),(194,117658549403664),(197,127008023134391),(198,100066832859185),(201,10773132750418941878276),(202,10773348923201055662084),(203,105015642783906),(205,529876723935594721468997869609),(207,9371648620262064889941),(210,76473007717344430653874309),(211,8707894651364148945029),(212,851279296895164548),(213,309514329667076999896671682592),(219,104465886945415),(220,572013781216280623),(222,1148541614467727558),(223,4685968447862754435127),(224,5963285945831363328468749115490313),(227,139103523487844),(232,9335178530960543686844),(234,609136625549358428175966994566),(235,1035923583082487942),(236,1035927981732978822),(238,468430992672415785),(240,279256165937225769),(241,981897982156128310),(244,69827377856572),(245,2150158270771006118244577152696359),(246,69827377815607),(247,1013431975707672733),(248,1153045209396535389),(249,9335097462319027495081),(250,554003234286264358),(251,4685941425714160394281),(252,468430991464464431),(253,68726725238869),(255,37782510936674313208856605),(260,1144031411796631605),(261,64986552030355444596727918),(262,123155839500384),(263,70126220825214540153864254),(264,38085074311363111413989420),(266,68726725288027),(267,8191322712472826601513),(268,1035947774888738918),(269,9408807865323961450646),(270,1040453574143393942),(271,123707407384721),(272,112710479126663),(273,140204712927415),(274,102266259734690),(275,981899629007347752),(279,69826236964909),(280,69827377405997),(281,59380540940356),(283,118209849327751),(286,563017030140862524),(287,29140078370845),(289,116009349562505),(291,7932928714644005372054),(295,633902378359595182180152098990),(297,140202431144086),(299,9335083926778918805640),(301,77380587476226396823011478),(302,42207532655818064186526375102639046791),(304,9445881518899636977883),(305,1107986125795221654),(308,8302021209458690121872),(309,1139528367697362984),(310,139654017433743),(313,572014334193680454),(316,572014334193483838),(318,68723436593188),(319,15089914065744040411177),(320,53332488675407),(326,314474552378742799696000467005),(328,2150170653798176453410861072367660),(329,33551491928950896100589612),(334,138552828133500),(336,50583239622709),(337,3691372576),(342,53331481591837),(343,619027450555899340452879679645),(345,53330340814877),(346,68723033915428),(352,981897982156013608),(353,631424986976067851716553605270),(354,4686035998007800537120),(360,77380661434359819607441570),(361,572010482681323537),(362,105014636109975),(363,855785096552431766),(364,1148557008301703388),(367,9076653869361651949718),(375,83021651173429),(376,1010197156836168883433177014325),(377,140200551743650),(378,69827176153135),(379,3837138962656239099909),(380,860291444757594268),(381,981889732597473426),(382,17114259637),(383,572010484829118496),(388,6510329873),(390,4686036002956542230557),(397,140200082071718),(400,436899747497435216),(401,77380587539282836839481501),(402,15100207189),(403,1153045214363558048),(404,463926289976598566),(405,68725651431484),(407,105014568083478),(409,105011749494825),(410,3837386691972967055367),(411,68725181480989),(412,262474118076966323544475885574),(419,122106193731488467680346156),(421,138549270642704),(422,9335178522163913654445),(423,1148522920622260386),(424,954863736451006548),(426,563009332753956893),(429,123709487726724),(432,68723033874473),(433,76473782453511248071335969),(434,3689691126247949647876),(437,2576175538225075449395465035399212),(440,1126023616599310493),(441,126454307037212),(442,9372085529907583221948),(443,923325894273106055),(444,68725986992210),(445,887298196832829572),(446,7932829615108083712054),(447,950348591616016516),(448,10537189508),(452,4685968447862754492454),(453,69827377463351),(454,1139548160517439581),(456,112713230590085),(460,8560320695476474511528),(461,69827377479733),(462,468430992874070095),(463,572010485164728400),(467,1013430876330262673),(468,1468220762757849094),(469,140202833797267),(476,118209849499808),(477,756683910624378909),(478,1035945575865442438),(479,8191075029339883053191),(480,436901396831920160),(481,118209849516192),(482,609133602644351443406569668711),(483,126455112196181),(486,436899197472735261),(490,69823015329839),(491,8560320689428623818916),(492,38085258972461381534007340),(493,572024230133956655),(494,37782953658532082238308398),(495,21103644581454906052675932435790618668),(497,923326993851793540),(498,117111881220230),(499,68175560081475),(500,932334193106559110),(502,572014334193680422),(503,572025879132758064),(504,549493036447866899),(505,123709823836305),(510,68727664648261),(511,139103255052384),(513,572025879400980509),(519,1044962122311065735),(520,16913375373),(521,954848891298807869),(522,8388845585),(523,8302030245798761267240),(525,1144038014773264510),(527,860288146155643045),(529,563000534983155748),(533,1013427578130890780),(534,1135030266232430748),(537,131406069620886),(538,8302016735550037934284),(539,1071983719807049873),(544,1035951623716372582),(562,819740898182479925),(565,20771378196846996932004104412875571244),(568,125908377272489),(569,1745030),(571,69827243204646),(576,609134509523296185109586256005),(580,14905541226990418739244),(584,15436415081),(585,262470492037476332792990400541),(586,1139534415615606868),(587,569517405619501529370367164550),(589,122060220711062),(592,17114521735),(593,21103725760616665366375849148633432108),(595,68725852823612),(596,100615448461398),(597,1148557008704381135),(598,6376087637),(600,572025875844210733),(602,1013423728363749521),(604,74356280566225577106915463),(605,1040432681274671254),(606,954848891298914397),(612,10773348928149529100292),(618,65894242622850079749456006),(621,55528894382125),(624,2150173130585465956269840052797468),(625,262463237929061735117369688068),(626,38388006931717495716503634),(631,968378385771675814),(642,37480722248663321169739820),(644,1135030266232471708),(646,53332622876701),(657,1139528917520408738),(658,1139537164662710374),(659,67102135271651103778979985),(667,9408825870374608806038),(674,1148557008301646014),(678,9371909859826039488560),(679,9445872506202488275101),(685,15089999660526044921902),(687,1139528367697264668),(694,55529297059881),(696,12147802196),(699,12349341831),(700,14905446623357610328096),(701,9298122839000980299817),(705,140202431127709),(706,468429892825489444),(707,6715317473098133651510),(714,1044962121102794887),(716,999917325649158294),(717,59380607868976),(718,1153045214095073440),(719,140200551833772),(722,15101255878),(723,9335047913376740253780),(726,572010483016982557),(728,1071984270166769830),(730,55617339782618253926056023),(748,59380608016401),(751,9335034403677772824780),(753,1819512527668027438),(754,53330475032593),(755,53332018634781),(764,927853683961716870),(766,69827377799260),(772,127008962699430),(781,311994441502579288907440308268),(784,923325895078453383),(785,139654017630414),(786,34087612162065),(787,139103656788055),(789,1112515566226948150),(791,123709957972125),(793,8781690632659889864870),(807,139103657705574),(809,1148557009174143191),(810,118207298977924),(828,69827377635407),(829,756690507694317608),(831,68723033899040),(832,138003139313814),(836,8265145769249046364316),(840,117659891974230),(844,74355727132360018567274528),(845,756672912958324776),(846,999919526551462038),(852,1148538314254688406),(854,9298172441277567565878),(859,118209849327752),(860,68723637919785),(861,69825498570814),(863,1153061708313116862),(864,113260906021007),(872,1769950938648330244),(873,69827176136751),(874,69826236973103),(876,1751958533056086060),(877,1823994134176776196),(878,3318039),(880,3984965149814021595204),(881,81073589989720068),(882,3318025),(883,3350793),(884,1139540463131001020),(887,418868854299951133),(888,139646433132596),(890,562979093835259945),(891,3318043),(892,1130521714037350462),(893,262472304688200871703444946960),(895,3318049),(897,3252517),(898,9408979015306290364578),(900,8560316192426536075462),(902,3252519),(903,9408965503957450809504),(904,1139528367697477686),(905,495453140394188877),(906,1769972931565568044),(907,127006345191605),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(914,1819524076835520565),(915,68723637919792),(916,1148555906038292630),(917,1008875592206434356),(918,4027015221),(919,572016533216559145),(920,463909248217456662),(921,1148519072330645557),(923,563017029738209340),(924,14899929286),(925,262473514278206863475046973444),(926,10805313564),(927,125909182669013),(928,3557138473),(929,4021858607171692167176),(931,118211661054084),(932,3318087),(934,14942340130748496445506),(935,218259904036963),(936,14610298737421724516418),(937,224307217989731),(939,47832447008787),(941,17114652887),(942,3318097),(945,549700692219197857197966205078),(946,1819512527802261548),(947,8523825199),(948,70126220505421030774784055),(950,3318111),(951,756685010740740136),(958,16912310325),(959,963863238788849750),(960,46733808017437),(963,468430992873742368),(964,1143994578694602878),(967,981897982155833478),(968,123709689569486),(972,124809201172684),(976,936836693155217543),(977,4612176960270029594628),(986,262472306053458114634320543810),(987,53330340814865),(991,9371959419221404950654),(998,9372080965826292457557),(999,6912925781),(1004,9371513496330056687701),(1006,9261373532570748764310),(1008,463901001746030614),(1009,56627600605220),(1010,68726255222835),(1011,3984965149812410720297),(1012,572025879535558743),(1015,68725987008597),(1017,7315234848),(1018,8560329707622524969126),(1019,68723168157732),(1020,68722698199057),(1021,8191286718314249896081),(1022,31435797989182994966487072),(1023,1108009218089869462),(1024,123707407655048),(1027,1008928926104912016),(1031,981902929958592674),(1038,1153061707239112815),(1043,138548934582325),(1050,10804756496),(1053,1491011),(1054,262463237818372264577114095620),(1061,9076811512391107272767),(1065,262463237818372264577114382342),(1067,21104030009140724628202379155176013868),(1071,1819512527667970077),(1072,9445746390018014355616),(1074,382838957232398341),(1075,139650124464156),(1076,15100993705),(1086,1139514621251829917),(1093,69825901346871),(1099,76473265944723366846775390),(1103,4685968444013792444464),(1112,9408695262138332397718),(1116,463924093772251215),(1117,126456051867702),(1118,69827377741886),(1121,563009333223923780),(1122,609136323133165828765366542398),(1125,21103644531929143198848045331077283846),(1126,1139534415614607388),(1127,633893310382759229058416877628),(1128,69825901404205),(1131,34088551882774),(1135,17114521810),(1136,116558367064148),(1137,123709488226454),(1139,123707407384712),(1140,495453140528439366),(1142,92369781587996),(1145,60480052396080),(1147,1148519072331612310),(1148,1062975421309026473),(1151,127008023134358),(1153,571983915489803958286568579094),(1154,123709354033357),(1155,122060220809399),(1156,1139514621721690274),(1157,15101255815),(1158,69827176415287),(1161,15436906601),(1162,4058752127205888040982),(1164,5637570588),(1165,3691421732),(1166,468430991934283783),(1170,69825901232176),(1171,262470492037476332793191841836),(1173,968383332164452484),(1174,9408695262688423854230),(1176,69825297104943),(1177,4026982453),(1179,12818186272),(1183,127557107761288),(1187,572016533283668015),(1190,1153060607593250925),(1191,125909182636167),(1192,9408852891972372971662),(1194,69825498669118),(1195,950360688727212182),(1197,13429788191944442880044),(1198,5704810547),(1199,1148557008301629628),(1200,140754602959056),(1201,77075810226508334890238102),(1203,10134519894),(1205,3837386668332997222436),(1206,2535563671855448907461402672087084),(1207,55529364168745),(1208,68726255484988),(1209,563017030140600349),(1210,4026867744),(1211,10805018672),(1212,69827377725500),(1213,69822679760934),(1214,8389361717),(1215,9224322400842373619866),(1219,32040260876468462655946756),(1220,4058752127206894788649),(1221,9408978976815262212124),(1224,32989040255012),(1227,139102919516317),(1228,1139538264443338957),(1231,34088551882790),(1232,123709689569415),(1234,9076870067983295602854),(1238,454892702644117542),(1239,17614035657403322253988199937570127876),(1240,69827377856604),(1241,69822679785510),(1243,53332018872349),(1244,8389484597),(1246,8389058613),(1247,1026920778988101686),(1249,4161085472),(1251,8389607469),(1252,68727664451629),(1254,135254628819094),(1255,53332622442513),(1257,21103746035596512793178755023663218732),(1260,29140279623709),(1261,846777897297813668),(1263,8254881845),(1264,68726725247061),(1266,563000536661000252),(1267,101167352037439),(1269,1148538865957093533),(1272,55528894308390),(1273,6778708053),(1276,436900846605959197),(1278,1148555359906676919),(1281,108308070047826),(1286,6715317457704702353462),(1287,30240126844950),(1289,68727664902197),(1290,495453140125351953),(1291,68725651243061),(1297,311992929939422362203222278210),(1300,572025878663061559),(1301,1013430876867526816),(1302,130299510718512),(1304,117109263745064),(1305,495453140528291910),(1306,68725315903517),(1307,9445872477612233072813),(1308,69827176489054),(1310,5172588922931881048809895034667170),(1311,127008694296791),(1312,135254360244371),(1313,118210789040275),(1316,314470321470415540720478142508),(1320,4161011729),(1321,4021858639061556273222),(1324,1153045214095081632),(1326,68727664844860),(1327,123159597596768),(1328,101165808402565),(1331,1035944471051493460),(1332,9076843046387410083975),(1333,68010121088617062100770900),(1334,572013781216305193),(1336,77380587633862830483800224),(1337,1013430327111630998),(1338,1148541614467629206),(1343,1044962121102721159),(1344,1148541614467727510),(1346,8560113498003617153156),(1348,262463237818372264576912957446),(1349,9408965512753543241791),(1351,8523726907),(1353,15302197353),(1354,3557064733),(1355,1153045214429700129),(1356,69827377872958),(1357,1135007172124975158),(1358,1135033560404377661),(1362,125356540239926),(1364,125358553505876),(1367,9408979013657022865618),(1368,9335047910075655233576),(1370,55528894308381),(1372,68726255165481),(1373,69825297080375),(1375,9445881522749001416894),(1376,131398888128560),(1379,15053020599039849799746),(1383,125359358812256),(1386,74355690216365974753656982),(1387,307042076661112988414421516332),(1388,3557138464),(1389,53332421550148),(1390,572010485097168925),(1391,572010485097603104),(1393,507587455961990950708201242668),(1394,1148557009039925461),(1395,130307430523052),(1398,32946955232168386186657838),(1401,3837386691973973729321),(1402,3837386693623241170985),(1403,936862535100989575),(1404,139102516822221),(1405,69825901404230),(1408,1008923420962299957),(1411,4026794001),(1413,114905475432480),(1414,7181500496),(1416,968383331761438748),(1417,1040455223410622626),(1418,138553766772803),(1419,9740317738225044078596),(1420,69827377799228),(1423,118211393142934),(1424,8389361723),(1426,9408965508355497582782),(1427,69827176046639),(1428,3837386691975785865248),(1436,4612154448320146350157),(1439,314473646016437503046470615084),(1440,105007051849766),(1443,8523595835),(1444,68725986992181),(1450,127008023158934),(1452,12683968544),(1454,118207567093831),(1456,1148557008301424797),(1458,69826370846779),(1461,1819512527466668073),(1463,118211594346631),(1464,463926292258414633),(1466,67103315764164038528655398),(1468,1044962121573073032),(1469,932333093527847048),(1471,122408425186410819356295234),(1473,1004420928631717972),(1475,68725987065885),(1477,70126220933327874010955926),(1479,127008492937366),(1481,8560316187477793636484),(1482,127557309087877),(1483,8560316187478465282246),(1485,122060220588167),(1487,69827377872990),(1488,6493974569610130817159),(1489,65894242622850078675615876),(1491,631424986976103888759909777558),(1492,1468220762757849127),(1493,68726255427661),(1494,56628540227631),(1497,130300517253180),(1498,140202431144134),(1501,140752589545632),(1502,572016533284118608),(1503,69822142816288),(1504,756685010942066728),(1505,53332622827552),(1506,51682885427219),(1507,631424986976103888759440015510),(1508,436900846203306001),(1511,968382783885336742),(1512,571987392802971689),(1514,4685941421315644186672),(1515,12349218951),(1516,69825901346878),(1517,14429511775),(1518,1153045214430208095),(1519,9335178527112722612397),(1520,53329871052829),(1522,92369513922600),(1523,17614238568165740544017971682778382365),(1525,125908847075538),(1526,59380540940324),(1527,1139536613564719249),(1532,10537189460),(1533,968375087236456583),(1535,114362498449541),(1536,981901280825409620),(1537,123709958094993),(1538,1013431976714305681),(1541,1148545463832297679),(1542,117109262975004),(1544,17114521813),(1548,876585),(1549,70126147096801536703266948),(1550,69826236964912),(1551,463901001410486280),(1553,8191322743814277611670),(1554,7932955736241568268438),(1557,68727664844853),(1558,69827176546359),(1560,69822679785494),(1561,68725181423645),(1562,77380661420849021262217422),(1563,1004372540053184550),(1564,3557179421),(1565,3691421725),(1567,139654017433777),(1568,11275468849),(1569,549493036112338997),(1570,14430101639),(1572,4160987153),(1573,1044962120297414791),(1574,9372081020260507680928),(1576,15053034108739421585474),(1577,1008907483882954848),(1579,172881056756119169842808993604425834897447),(1580,123709823770784),(1581,12012978229),(1582,69823015346224),(1583,8523251547150365376678),(1586,1013431975909367965),(1587,138554371571901),(1588,60480119504937),(1590,68726725247029),(1591,127557309087889),(1592,15503909011),(1593,53329871110173),(1594,53330475188253),(1596,968387732627292295),(1597,752158315597078536),(1599,1130507972356915350),(1603,6510067729),(1604,101167351988359),(1606,1013430876397371487),(1607,1008885487811149856),(1609,4161241129),(1610,1076480171736342663),(1612,495453137709432877),(1613,123709689569413),(1617,563003286044188704),(1618,727940178971584252433408524294),(1620,563003285440069692),(1622,1044960472104222856),(1623,140203236384913),(1625,463897152650002468),(1626,572025878662783005),(1627,122060220711095),(1630,4685968447862754230310),(1632,126459139391593),(1635,34088820334630),(1636,121504558719036),(1637,55529028624425),(1638,1148541614467629239),(1639,123314344747336099095494722),(1640,572017632124248097),(1641,55528894382085),(1642,9408979023553500029150),(1643,4058752127206357917734),(1649,116560313417863),(1650,311992929976338370547801489474),(1651,125358620573724),(1652,468429893161033796),(1657,572016533216993321),(1658,14315123789751604518916),(1662,57179973738535),(1666,10256777048639016419346),(1667,122060220457095),(1668,122060220211335),(1670,69826371084375),(1673,2576128491667288936085707345477676),(1683,262460819745340580137078677510),(1684,572017631654699070),(1690,122060220588179),(1691,55528894382121),(1696,572024230133956687),(1699,562996686692458525),(1703,1062976521022226645),(1707,463904850171043881),(1709,53332488224785),(1710,69827377815614),(1723,572024229798355023),(1725,8191336257911895941255),(1728,144297005627753958997277645950011090026500),(1730,968375087236645000),(1737,130857387729111),(1739,1842030525804879918),(1740,59380607877161),(1741,104465954168998),(1744,2150175606465360032561456914800686),(1748,68726725271643),(1753,1107986675685277862),(1755,2150190453584401461496005454520324),(1756,123709488275639),(1760,97318457409577),(1765,2150158270771006118243477641109550),(1766,69827377815646),(1767,8389115949),(1768,495453138984509485),(1774,262474118076930293647676858374),(1776,12818284576),(1777,170161456337578082284215043043392762642460),(1778,563017031013433421),(1780,1819524075560099884),(1783,34088887230481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744733 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a601d87ef0019 0xd20ffc4a703fd 0x32541e840358a22 0x11aa2dfc3cf0b62) (w 0x6b45c5446b9392 0x172661889b301c6 0x6400e86550bbd 0x17a627c84f50026)) (q (w 0xe02303c0f7163d 0x29a453f461181a2 0x195616987a48c93 0x270a069c0d30061) (w 0x14043e246618686 0x1a2e06a87d08d07 0x2e5234ac0190f1d 0x268426a46a59936))) (q (q (w 0xf3a228c4510896 0x2e8a26ac3b714d2 0x19ec40f46cd8026 0x12c02a85be8cf7) (w 0x15618c87c48097 0x2cc0568239011d 0x2b600e8694811f 0x1542059c4210f69)) (q (w 0x1b32210c5110986 0x184c1ee45bf8032 0x1b366ee897a8d2b 0x1b3e25580c70e09) (w 0x13c627885030159 0x13b627684ff0159 0x13fe3f383f70c79 0x18dc31e83f90525)))) (q (q (q (w 0x58c06b80ec8527 0xada076c03111ce 0x63c5f646d78fca 0x14fc05146df8be2) (w 0x1f8a051c0ad101e 0xcf409246eb836a 0x1bce22b83ba824b 0x1c1601d8a350019)) (q (w 0xc2130c66504c1 0x150c16140db81b6 0x1c1e2a187fa8587 0x1542303c3ad0c0d) (w 0x26922a8c6790a32 0x19ac1db802903a6 0x19e61d68c7883a7 0x1c6e408800b1025))) (q (q (w 0x353a290c4a70a41 0x17ac2f688170ae6 0xc4c06f80308e43 0x125a06fc6870cf6) (w 0x241c611849b00b2 0x203c58f449781fa 0x1c8e3eb89cd0582 0x2c239ac53f0581)) (q (w 0xda41b7824d15b2 0x1d5626185528163 0x18ee30a8b270c75 0x21ea3accbd506d9) (w 0x29aa3afc8af000a 0x1e845fc476188aa 0x23341d380ad011a 0x14a43b081650252))))) (q (q (q (q (w 0x4a40b288cd180a 0x1d8607d8b54874f 0xc20ccc1990061 0xb7c01842bd857a) (w 0x37606e803085bf 0xc2070c2b101c1 0x35c01840cb8196 0xba6174803081af)) (q (w 0xc2171c2e30061 0xa9401842e585ca 0xa9e1538030854b 0xbaa0d0c1a10061) (w 0xcb401842eb8562 0x1dae4ed8030865b 0xc217ec2fd0061 0x24240184773946e))) (q (q (w 0x15c62b880308eeb 0x338a3bbc2b11835 0x98c01847798562 0x1e0e433803084c7) (w 0xbe2096c12d0061 0xac403742f98562 0x95e12b803080df 0x6a238bc7170061)) (q (w 0x69c01841a98562 0x6960d28030834f 0xc2019c2b10065 0x91c018417382e6) (w 0x4ce0998030848f 0xc2062c2b10189 0xee4018414d829a 0xc634880308773)))) (q (q (q (w 0x334a158c2b10731 0x11aa1c3c38712ba 0x17b46a081fb07b6 0xe662e38bab0ce2) (w 0x19c435780b31179 0xf6e43282ba8167 0x36a41768b271b95 0x2a640f48d410c6e)) (q (w 0xbb63388de5173e 0x198c36181350d7d 0x11ae2258790826b 0x7ec4b68b39124d) (w 0x28fc13041fb8bda 0x986296856908d6 0x1ce22adc3070ab5 0xb5436146918a82))) (q (q (w 0x302c30e85d30c66 0x126432d86570936 0xb7a16ac3b30cd2 0x6a42c742df85ca) (w 0x6a6242865b01b2 0x24121bec01106f9 0x29cc00c463388ce 0xdec07d83b511c6)) (q (w 0x3640668011090a 0x24ca00cc63308ce 0x404471437b904e 0x6427984e7003a) (w 0xf2c68483e8803b 0x11ac407852b0906 0x13cc2738011015a 0x203a00cc01d0032)))))) (q (q (q (q (q (w 0x7aa00ec4e909f2 0xe745a38bd91a1a 0x4062dd86df07da 0x158c515850f10e6) (w 0x21ec056846b07ea 0x299c0b18c5910a2 0x1a43d241eb8b26 0x58c2b18c030872)) (q (w 0x18d2034c59314ce 0x4042f7823307ee 0x214443d860710e6 0x4062dd859314ce) (w 0x12540f5852900d1 0x4066e6887f0202 0x30c42eb88690e21 0x23a41d0848b0e12))) (q (q (w 0x1254225860710e6 0x16ec2c98a6700d2 0x1a643b81010a1e 0x12fc2b184390c69) (w 0x1a443f85ed0bfa 0x21dc2dd81010a1e 0x1a62c98a6702c6 0x406164864715e5)) (q (w 0x21fc44c86ad1119 0x3601d800c83d7 0x2622080c1b50201 0x406080833b103a) (w 0xf8a119c1830e85 0x1f121f1c0d10192 0x1a0c44643e981aa 0x22321fbc3130622)))) (q (q (q (w 0xc4418987c50a9e 0x12fc54b44838602 0x2efc0048084890b 0x267a042c15518ea) (w 0x223212cc25504b2 0x1dfc12b80d300aa 0x5bc44142578196 0x143c03d452b91ce)) (q (w 0x584049821f0296 0x19f42e6852b0f4e 0x35c4b380db10e6 0x154446803100da) (w 0x6b4659421f81a6 0x1dac16b88870302 0x223c1a188410e2e 0x259c180833b043e))) (q (q (w 0x53c2bb421f81ae 0xa1c018821f06da 0x87c12b8812843f 0x24c4a8854c843f) (w 0xcec3d38883036e 0xd9c0a7815102aa 0x175410341b786de 0x1f144b381b704de)) (q (w 0x87c06980d70062 0x6de065877f0342 0x6dc409821f12e9 0x87e5eb8030836f) (w 0x54412bc0d30f89 0x6de0db821f0f4e 0x87e1f0844f011d 0x90c1e583b107c9))))) (q (q (q (q (w 0x14ae1c980cd0022 0x1ee42a9851503fd 0x7fe40988150cf6 0x153e1de805715a9) (w 0x53c499818d06dd 0x209c2a782eb022a 0x180c2ff83bd00ae 0x36c23f803301aa)) (q (w 0x14ac2df83bd009a 0x11c41e983cb0b9e 0x196c32f86510726 0x44121846708d2) (w 0x1014285404d819a 0x4e2128012831b 0xadc429864703b9 0x1f1c44a831f047e))) (q (q (w 0x20f211fc8151126 0x60c0c3864703ba 0x7e20eec2bb056e 0xc841ee41f984ea) (w 0x11342df43218d1a 0xa24493879707ea 0x7e4190863d0842 0xc2c18e87c51172)) (q (w 0x10e422d81dd063e 0xc7c26b8a16877b 0x1f2c1de87b88843 0x10e411f8b0d0842) (w 0x13162628be6877b 0x207c455882703b9 0x173c01e83bd115e 0xac406a837f0b72)))) (q (q (q (w 0x119c0a0847f01b2 0x11a4008804d08a2 0x10942df42b1819a 0x175447c83cf080e) (w 0x90c234865b0726 0xef602680cd0022 0xf3c3bb89990025 0x6a40e840138cb6)) (q (w 0x195c2df84ed080e 0x6a435141d188d2 0x18f20d4c65708fe 0x1440987a70512) (w 0x74422681a90bd6 0xe4c15880130b72 0x13421c824308ce 0xef406684690022))) (q (q (w 0xfdc0ee401381b6 0x10b4002864f1026 0x10e42028b0d08b2 0x1f14210888c809b) (w 0xc8431e41a99106 0xa04223828903f2 0xc2c3e587b90f2e 0x54a0e8ca170842)) (q (w 0x7443d887d1088e 0x54c11f889882a7 0xf2c1d884ed0352 0x13601e84bf009a) (w 0x13cc4d08af70159 0x1b45f583930e7e 0x4c06c80cd003e 0x6a62268af682a7))))))) (q (q (q (q (q (q (w 0x7461e580530271 0x12cc25b80f3077d 0x13b40b081d1031a 0x1b40a0804d0352) (w 0x3ce2e78c4a809b 0xf2c27684b30319 0x3ec1da86790936 0x124402640fb80da)) (q (w 0x2a4102404d81f6 0x4440a241a9822a 0x116425984b70352 0x63402b805900a6) (w 0x11c41e7842d080a 0x36c02685d503e6 0x54c07d806d01e6 0x2fac06c80cd003e))) (q (q (w 0x4e1c9801301aa 0x12e2026c4f507fd 0x3fc146405380ae 0x3ce5d9859080af) (w 0x183c1d18a330919 0x36dc15c40fb8a2a 0x7fc40f411183be 0x20543dc8155101a)) (q (w 0x151c094881f09ae 0x63614a892c828b 0x23a0d4c00d0d35 0x35406c8065012a) (w 0xf843eb83e502da 0x10543dc4065889e 0x1e6c00c88130352 0x57c0ba406580ca)))) (q (q (q (w 0x11ac2b1408f8d4e 0x23c410853102d2 0x204c002806509ee 0x1ee2032c3eb0032) (w 0x14d40b48c030776 0x204c0d48065082e 0x14d42b1408f8032 0x23e0328417011e)) (q (w 0x1c842878dcd1031 0x208436381e90ac2 0x37c20b8005011e 0x6440981a900ca) (w 0x1943798c0c80cb 0x19600c88130352 0x3032047c5151785 0x20542438005028a))) (q (q (w 0x3044409409580ca 0x1cd206fc821012a 0x32d460641458a72 0x36c032881501be) (w 0x5140838a3080cb 0x119c032881f15f2 0x34a032c0951026 0x4dc15240958626)) (q (w 0xd0c02484ef1a4e 0x944321833b01d2 0x28e43598273035a 0x206c2e083ed168e) (w 0x349a06fc60d0d4e 0xc0c39640498092 0x3406f8812826f 0x51603288111b9a))))) (q (q (q (q (w 0x15040bac0f70b31 0x204c28687b90fae 0x1944088593078e 0x1c8a0d4c1451042) (w 0x14b416841d181ee 0x1f5c13586c50cca 0x14b460141dd80ca 0x207c3dc84150f36)) (q (w 0x77c296862e83bf 0x20840d4881503ba 0x208433281d1028a 0xc944094145828a) (w 0x20440d48815028a 0xd14498414580ca 0x77611489908353 0x117419283791029))) (q (q (w 0x20440f9c813001a 0x40a0ffc06503f3 0xf243b781d5071e 0x28fc23586a50c92) (w 0x19a42e785730fae 0x290c0ea41038766 0x116200ac669002a 0x89c214802d07ae)) (q (w 0xb61cb8b95079e 0x1dbc26a8c950c91 0x173c2b98015005a 0x40c1d98d930cd2) (w 0x51440c81ff002b 0x173c0ff83b301de 0xb60a288190ae6 0x541d985cf0261)))) (q (q (q (w 0x3be0b7879a802b 0x9e419d83c501d1 0x7d2098c60d0d4e 0x516306863b19fa) (w 0x3a40eac66d0789 0x357419d850f03ff 0x206401686a70c1a 0xe840984229802a)) (q (w 0x1a8c32686570932 0x1d145d481f48263 0x8fe38a86af04f2 0x1b54117835d0832) (w 0x4c42f58c1d0c6a 0x121c287881b151e 0x8fa098c60d0602 0x92c0fa423f96ca))) (q (q (w 0x4c401641f5964e 0x8a440f80151032 0x8fc19d81fe8263 0x1a9c243850f1036) (w 0xfcc62041ff8c1a 0x7fc28c8177102a 0x10646e8817683ff 0x5f432284788497)) (q (w 0x28aa140c60d0a92 0x10e4140881512ee 0x206c2fb822d11e6 0x18341258487101a) (w 0x8b611780651022 0x2b5c25783450d5d 0x7d420c8c1d07f6 0x183411681ff028a)))))) (q (q (q (q (q (w 0x5d43dc4145901a 0x5120bac7d702aa 0x206401685750262 0x542488229002a) (w 0x23cc545836c8263 0x1e6c620881502ae 0x51621c822708d6 0xce2ff80330349)) (q (w 0xcc3658c6503bd 0x196c1d6880f186a 0x11b43eb8145072e 0x4c441086650cae) (w 0xb428780151032 0x143c1cb814517fe 0x195c4108665005a 0x5440c813108da))) (q (q (w 0x54083837e802b 0xb428787d708de 0x7cc098882111be 0x125a00ac0651022) (w 0x11446b402d85ca 0x2544bc4033933e 0x19b43918503103e 0x11607a8015097e)) (q (w 0x343f4862d073d 0x204402288130e36 0x11600a84bf00ca 0x207a04aca290019) (w 0x181c0698b491562 0x202c04a8813002a 0x1160328811008a 0x203440d80e71015)))) (q (q (q (w 0x20444fc851915ba 0xb404ac15500ca 0x27e4287849b0766 0x55413580f70bce) (w 0x204402287b90a12 0xb62a3801500ca 0x69c2c781811529 0x141c3b7840d0812)) (q (w 0x94c5cd8d350cb6 0x9ac3dc80fd120e 0x143c03280150a12 0x2044016882113f2) (w 0x1ee40aa80650a8e 0x202c25680e6808b 0x27e42ab80450832 0x203440d87b902aa))) (q (q (w 0x1944088015097e 0x32073c0d3008b 0x204440981079692 0x203a098c0e700ca) (w 0x207c129849b0a06 0x12fc3eb897d01ee 0x1140168821002a 0x116287813101ce)) (q (w 0x1142a9854102e9 0x208400a84bf0262 0xc94408402d805a 0x116016881500ca) (w 0x5427d84eb0581 0x52073c02d102a 0x35c3b741319992 0xbac09888210756))))) (q (q (q (q (w 0x207c0228813129e 0x51601688150cf6 0x1ee40a28c3305c9 0x51640f80651022) (w 0x4c4410816304c1 0x114409802d102a 0xf0a098c67b103e 0x40c00a84970ab2)) (q (w 0x114409802d102a 0x157449983b88207 0x514081880b0262 0x11440980150cf6) (w 0x2ffa081c02d102a 0x238c078876f072e 0x7416080f18896 0x543eb84f909d2))) (q (q (w 0x204c0168815129e 0x3c2081c103008a 0x13ec27580e7101e 0x114409894f0206) (w 0x1f5c00a802d102a 0xb64858be4802b 0x1a043b7862101dd 0x19a407b81d101a2)) (q (w 0x545498c710766 0x17f2022c02d102a 0x205c022881f099e 0x20440168815002a) (w 0x1a44410404580ca 0x37a022c3b3008a 0x1834389817d0a32 0x15bc243880d1036)))) (q (q (q (w 0x1146608819102e 0xb60168815002a 0x1945208bc11725 0x11bc46f40e7802a) (w 0x34407383b50ede 0x175c01688210cca 0x108a016c045002a 0xc4c6368ca90afa)) (q (w 0x23b40164045899e 0x175c5cb402d8252 0xf8400a806505aa 0x5454940e7875a) (w 0x294053836e81df 0xb4549871a814b 0x7e2016c065002a 0x1b82053c065090e))) (q (q (w 0x31bc1c183a114a6 0x204440c85d707a6 0x10e400a881700ca 0x252078c07f01de) (w 0x1d6c24d882101fa 0x143428780f10766 0x5542ab84470f36 0x1ee4032881109a2)) (q (w 0x2560538813005a 0x2bec306841d0945 0x15bc06f88d10f0e 0x204c00a88171036) (w 0x169206fc0ef014e 0x37c40c80ef8766 0x29c4098095102a 0x169400e83f281e3)))))))) (q (q (q (q (q (q (q (w 0x1f5c07881510f36 0x25440a80a71026 0x5440b830d103e 0xb43dc881b101a) (w 0x207c33d897081e3 0x560168015102e 0x29c409842901cd 0x11ac2f4856081cf)) (q (w 0x194c362812301ce 0x3c4410852d002a 0x29c4098095102a 0x39e29682d8802b) (w 0x28fc0a880df1031 0x208422b846b0f36 0x204426e881f01ce 0x12fc01687b900ca))) (q (q (w 0x204c04a8815002a 0x42407440f1814e 0x29c409879b14a2 0x20641d9849b02da) (w 0x20842b1814f01be 0x204426e881f01ce 0x12fc01687b900ca 0x204c04a8815002a)) (q (w 0x204c29780f1014e 0x5604a8815014e 0x3772016c4e90bd1 0x2b9c35040658066) (w 0xd1468940958d3e 0x35746e68de5151e 0x29e33889c70c1a 0x42c0e783531849)))) (q (q (q (w 0x3a63068cbc81bf 0x52078c3130dad 0x19cc39b4103825a 0x4c626789e0825b) (w 0xd1a0a2c3430735 0x20fa0bac3490962 0xec447417d941a 0xc9442041a59102)) (q (w 0x6f20d3c843107e 0xec3d341cf8766 0xb9442041d18f4a 0x81c00a41df836e) (w 0x102c20383ca83e7 0x6860d0801483eb 0x7e60a0855107bd 0x127a0ffc0fd04c5))) (q (q (w 0x145c45e42079256 0x8a62e6800a844f 0x52116c5c50015 0x4c422406b80d6) (w 0x80e1018014845f 0x9fa125cc71003d 0x365c1b4836f067e 0xfec2824263977e)) (q (w 0x7060e081e684d7 0x1e9213fc5f31779 0x3222140c7a7064a 0x7a144c2e5029e) (w 0xa2614480d70196 0xac63e280050855 0xd7c4d886291531 0x10e42b388cf097e))))) (q (q (q (q (w 0x1438842c1829e 0x1f7c2cc42d99082 0x8840f1432181ee 0x1f7c1f189970a7e) (w 0xc844cb853f03c6 0x78c06a871083c7 0xc8628085a683c7 0x1d7a1a3c00d07cd)) (q (w 0x16ec1ce4393801a 0xb16162800c873b 0x53216ac53d05a9 0x177430d414d85ca) (w 0x4160b28104873f 0xda0b2c6150d29 0x2eec04040378a76 0xe8e33886d28103))) (q (q (w 0x26ba1d6c66d0901 0x17042da43b1830e 0xef62f784fe8777 0x52147c28f0029) (w 0x174400a41998332 0xf0e2ea8014877f 0x521e2c5d30029 0x20c00a407d80fa)) (q (w 0x1de03b80148107 0x52039c0730029 0xb9c00a406780ce 0xb8e171801485cf) (w 0x520e1c1c30029 0x73400a41c5838a 0x72e0e58014839b 0x520cec19d0029)))) (q (q (q (w 0x72400a41a38346 0xba617480148393 0x520fec1fd0029 0x80400a4205840a) (w 0x75e0ed81d6802b 0xf3a0edc1db05d5 0x190c50942018106 0x129c0d542b5856a)) (q (w 0x7a175c5570832 0x30e17380770186 0x80a1e3c0830409 0x2d21e4c2e70106) (w 0x1ce044828f00e6 0x32da044c1c9003d 0x2d633586c30b56 0xd661ac861f0269))) (q (q (w 0x97e0e1825f05ad 0x3ac38080030329 0xc0c18786dd0db2 0x6ec15b82b90bc6) (w 0xe14b82c90596 0x138a075c1c9179d 0x11e166899f008e 0x6563a08ab50e75)) (q (w 0x223a0ddc09303ad 0xf72164c88d03d2 0x3e400f42cb8996 0x231205ec0bd022a) (w 0xb5c16e833b0cba 0x19ac0e5890301c6 0xb36035801e81f3 0xe021e7c07d0229)))))) (q (q (q (q (q (w 0xe0607e811517f6 0x10a43248b95003d 0x364c2e7857300ea 0x1d1a03ac3b30cd2) (w 0xf5e46f84a101a2 0x1caa1efcb9b03ad 0xc444ba43e18d4e 0x150438743e58f8e)) (q (w 0xf941f5c14f07cf 0xf8461988990cfa 0x2c921f0c8430f8e 0x2bcc30586471682) (w 0x36a1f2c1b51312 0x16c21f6ca5d13be 0x30e21fbc3b7039a 0xcec16d83fb852a))) (q (q (w 0x101e332840586d2 0x35c086865f040d 0x2dd2103c0cb057a 0x21c105850f035a) (w 0x72c4ab40878c1a 0x82e17380fd0316 0x1f1a204c92b01d5 0x2d7413c440d9872)) (q (w 0x31c403a441797b2 0x35a20ec8930833 0x1032210c11503b6 0x36405e440d841a) (w 0x10a6237892a884b 0x80a061c1cb0185 0x8120ecc1f303b2 0x107e16b82dd083e)))) (q (q (q (w 0xaa416b81c30449 0x33921a7c963069e 0x2164053442d87f2 0x121c1ff8899112a) (w 0x279c1cd444d8b82 0x114644981cb05ce 0xb9c33582a51b65 0x114422688930396)) (q (w 0x121c1ff8899089a 0x2c06d887488a3 0x11440b988910b96 0x114222cc44d1126) (w 0x297c43a44518452 0xe6c19d802908a2 0x2264226889308b2 0xc4c62d848707fe))) (q (q (w 0x121c1ff889908b2 0x11340a28842889b 0x114624383ff1132 0x1f1a22cc01310e9) (w 0x11441c5831901a6 0xffc44c844d1086 0x1c143e3444d890e 0x114606d80d310ea)) (q (w 0x23dc0e482950819 0xd9c19d80f505ae 0x9de18982e704ee 0x173422cc00b08b1) (w 0xd9c12889ad1122 0x24cc421827704e2 0xffc44c84510626 0x946226889b090e))))) (q (q (q (q (w 0x1cb2013c0271235 0x2ae444842718616 0x331a13bc8750026 0x9ee13d8b6b0eca) (w 0xffc44c822904ed 0x8443934277890e 0xad42fa827d0fee 0x72c1df87f484fb)) (q (w 0x9f4318845888d3 0x9442268895056a 0x94624383ff1132 0x210c17383c303e5) (w 0xa2c3d4807d04de 0x121c1ff8899137a 0x224413b82510302 0x9464de889880fb))) (q (q (w 0x1af213ec48707fe 0x84c32c81cb049e 0x3d41a7892d05ae 0x9f4421866705ce) (w 0x9dc03e87270676 0x2264226889b0fe2 0x114424383ff0d96 0xc6418386fa80fb)) (q (w 0x2c1f68874849f 0xffc44c807d0b8e 0xc4c228407d890e 0x121c1ff889900fa) (w 0x19e0338ba080fb 0x1ac13bc41f0405 0x49c148427d8392 0x292435788e9173e)))) (q (q (q (w 0x1602148c6710ade 0x335a0c7c5fb031e 0xa1460f42b5836a 0xb4601682d087db) (w 0x39c00e813f14e9 0x39e13085450022 0x6ea09fc8270541 0x14cc05641bb812e)) (q (w 0x139c2354261864e 0x922193c5690aca 0x162a124c08b051e 0x7a20fc601033a) (w 0x7ca226c06b00ee 0x632228c23b0482 0x6643b5418d8676 0x199c2a08bc68333))) (q (q (w 0x724085824688b3 0xcb40cc410b85c6 0x1f4441419985c6 0x20fc0058840865b) (w 0xd5c084811a88e3 0x19bc11e411b8a82 0x11fe19d835f0d7a 0x133c240c2eb0aa5)) (q (w 0x78c3cf448d8626 0x104c24041e38f7a 0xda2240c851097a 0x53c0b4833b104e) (w 0x3f432f8115125a 0x14b4426890705ce 0x3612248c3ab089a 0x1b5c422449785ce))))))) (q (q (q (q (q (q (w 0x1c3c07a87288933 0x1f2a251c2e70a6a 0xe942d044a78a4a 0x6de17481b6874b) (w 0x197c0a78de105b5 0xb9c07e8907092e 0x12ce499883e895f 0x14b41d5844d095e)) (q (w 0x58c25144b78cca 0xeac22684ae8947 0x2c92257c6650a5a 0x5bc0f144b98c16) (w 0x213225ec5e70cfa 0x12f642184bd1692 0x3240688409003d 0x262c3e8440985ce))) (q (q (w 0x1234008840909ab 0x20c24b814f0282 0xc4420344e38bce 0x3f4271815b0f8e) (w 0x20c24b814f05ce 0x290400f4407897a 0x16441c78397101e 0x11444898665033a)) (q (w 0x3f413e834f04a6 0x101c2dc88bb05ce 0x9f604186650022 0x2b427881f50dd1) (w 0x24ac180849b0a7a 0x324068893304a6 0x2b2087c011021e 0x114c039440787c6)))) (q (q (q (w 0xbec17980e10036 0x94c5d3880f08de 0x3dc2a0869111be 0x2d243e8867d0942) (w 0x1ce33280111876 0x30ec0398b4909a9 0x2262039c27d07ae 0x10344de8237021e)) (q (w 0x1cc61d87c702b6 0x1ce13e82970106 0x1cc61d83d706e5 0xa2c50a407384fa) (w 0x2ca46678986846f 0xa5c264856f066a 0x5a129c2bf1076 0x34142b7846105e2))) (q (q (w 0x1b14073427d8006 0x253c068837c81cf 0xc4c25787bd0932 0xeac07384911866) (w 0x24cc1eb882685e3 0x1ce03982f101ce 0xc4461c818d18e9 0xb9c07e84090f86)) (q (w 0x43c08a418d8022 0x21fa087c83f02b6 0x12cc08782f18626 0x20fc07b8c3b0f86) (w 0x43e43a8083031a 0x27f43d2860b046d 0x5763538b8302ba 0x43a0c6c6cb0235))))) (q (q (q (q (w 0xbc425b410f80e6 0x1ce039810f01ce 0x24cc42082e70e65 0x324044410f8016) (w 0xd5c07a82d701a2 0xa4c23e408985ce 0x644013850515b6 0x1c0c0a0891b04a6)) (q (w 0x5c414b8bad0e32 0x6441ae800285e3 0x2c48d825305e2 0x1c643818d970626) (w 0xc0c1878297175a 0x6441af827c8323 0x2eb42f18d970dba 0x1a9c0448471052e))) (q (q (w 0x2c44485e70f8a 0x2c4418887021e 0x193c5a488aa8113 0x1cc04485c11126) (w 0x1e040b4842a8113 0xf4c1e8838310c2 0x43e362812308d6 0x20c17380d10179)) (q (w 0x2f44998470817b 0xa74619842b02d2 0x22141e18083021e 0x2d84215410f864a) (w 0xc041898311053a 0x5a405e410f821e 0x48c2358960817b 0x3c414e81918d8a)))) (q (q (q (w 0x22422085c1021e 0xb0c056408980e6 0x2fbc07a8357006e 0x199c43f867d02ce) (w 0x68c1a8834e806f 0xdbc13781f3033a 0xdc3e181550622 0xf0c041801105ce)) (q (w 0x21fc33e816f0f4a 0x1aa438380ac806f 0x1804124410f82c2 0x84470810f05e6) (w 0x4448d84c90302 0x1c64381829710ee 0x24cc180830f0606 0x2eb443b887b17de))) (q (q (w 0x30e43e14021852e 0x20fc14b802102cf 0x21e40b787a5006e 0x8643f88770cfa) (w 0xd5c16b81c917f1 0x20fc01bc2e701ea 0xa0c39682108347 0xc4463a836f0f0e)) (q (w 0x1a9c0d187c302aa 0x4620d1c87510f6 0x1b6c0728757006a 0x1c6437b829719a6) (w 0x21ec49983030bc6 0x136c48e8bad10a2 0x68c14b8c39052e 0x21d443c802110ea)))))) (q (q (q (q (q (w 0x1f0c0aa84808043 0x4664de883e806b 0x21cc0108035006e 0x86044887500e6) (w 0x64443f84a30231 0x21e42e080210112 0x35c21440218112 0x8401bc69111be)) (q (w 0x55c6ad40738022 0x68e1c28ce88113 0x124a124c02105f9 0x34c3e2807b095a) (w 0x11c442a88891652 0x6dc442856f0346 0x95a0d1c00b1106 0x220c0d1825382aa))) (q (q (w 0x17b409841a38016 0x8412481a28263 0x68e039800b110e 0xee20a6c14d1999) (w 0x532124c2e902c6 0x68a0a6c0110cca 0xd52124c0210492 0xa742f6842b00aa)) (q (w 0x2c0db88850322 0x68c124825781a6 0x9bc5ac41a38042 0xee40f9814f040e) (w 0x19942dc808305d2 0x68c48981a10022 0xcac1bc42078042 0x17043274249899e)))) (q (q (q (w 0x27941c180f284fb 0x34c1b984dd0632 0x244c0d0827d053a 0x81c0d185b90042) (w 0x68e01080d281e7 0x20fa103c1550799 0xab4103849305fa 0x8443a815501f6)) (q (w 0x1cc439885110f6 0x68c3e188790b82 0x20c17480ed01e6 0x1640ec40218042) (w 0x22ec23840598406 0x224c3e7888280e7 0xd9430783a481e7 0x1a4c2f987a30c7e))) (q (q (w 0x133c654812d0d2e 0xb9c061827681f7 0x15cc0bd81cb01fa 0xb9c18d40c3877e) (w 0x8041cb824a825b 0x18240e683b3078a 0xb5449f80ac82f7 0xecc1e28083176a)) (q (w 0x21f415741a38042 0x14ec1ac82f30cbe 0x266427880ad13d6 0xa743e2867d083e) (w 0x15cc5a48c0b001a 0x179c01083c50022 0x184213ec1a3065a 0xf1433185b3076e))))) (q (q (q (q (w 0xabe11083e28507 0x32bc27889eb0f32 0x19f432d816f0f4e 0x38c29b840685ab) (w 0x7344cf8a0f0676 0xb546058283035a 0x2d243e2829d02b6 0xf14008800b08e2)) (q (w 0x2212141c5e70042 0xa0c2e382d58b52 0x9f60d1832d04fa 0x81411a859f1479) (w 0xf1404182e70792 0x8413e82358396 0x12c1bf427d8022 0x73c53a86a508de))) (q (q (w 0x10d2025ca3f0766 0x69a141c1231332 0xa742a38235137a 0x12c2b98c0b0506) (w 0x4401083c504fa 0x5a4235856a8507 0x1b14255802d0246 0x3c461c829d0856)) (q (w 0x69c14b8283110a 0xf140258547046a 0x9f419280110042 0x8d61e2804a8247) (w 0x16342f583831185 0x9f62b981a10b16 0x124a141c2a70579 0x20ec268850d0782)))) (q (q (q (w 0x9f2153c171057e 0x167c62f427d877e 0xa9417181cb0332 0x55425682a6857b) (w 0x34c171c7c500f6 0xa7415e82d91112 0x68c0918021001a 0x9f409882d485e3)) (q (w 0x48c01082f1099e 0x4c60d1832d0346 0xb5629686c505a1 0x198c36284ab05a1) (w 0x4411a42d18a5a 0x1b3a11ac1310042 0x4c419280210022 0x48460580ac85e3))) (q (q (w 0x1374215815f0276 0x102c633827d097e 0x6842c5858d0822 0x48c0108573077e) (w 0x48609882f1053a 0x22142e3812304ad 0x4c419282350242 0x48e5fc81668243)) (q (w 0x4b601081cb0259 0x5840a380d111c1 0x4ee5eb81228263 0xbcc112811f0261) (w 0x2fe208fc3590022 0x47c147808b00ce 0xddc091406782b6 0x19c29d80ad011a))))))))) (q (q (q (q (q (q (q (q (w 0x20fc657829702b6 0x19e0108121025a 0x81c156808f0925 0x314431c408b82aa) (w 0xc3c6cb8515073e 0xdbc2aa8557067a 0xa2c2238c870546 0x1f0c03387a502ae)) (q (w 0x1a9c096883f0116 0x214443d80210b26 0x48443a81a310e6 0x26f443f40678322) (w 0x484033812d107e 0x22c06987c280cf 0xaf441f885110f6 0x21cc010812100ce))) (q (q (w 0x23609088750346 0x48401a806701a5 0x484046887f10ea 0xba404180ec806b) (w 0xf9a01ac03500ce 0xf5c3de406782b6 0xa4c3c38ad6811b 0xc0c260843b0422)) (q (w 0xdb42a98555061e 0xec012868712ea 0x23e2e68141050e 0x1504592860b03a9) (w 0x179c046867d06ae 0x1f2a08fc0350b9a 0x19f4046811f00ce 0x128410640678bce)))) (q (q (q (w 0x19e01a806707c2 0x23c0ab82af0f4d 0xb0c28780ad07ea 0x3d40ad86a9174e) (w 0x179c3e280110d4e 0x221c039866706ae 0x220c01d80350cfa 0x23201dc03b00ce)) (q (w 0x19e36585e70236 0x1ae444381270421 0x18fc33a85cd0452 0x108c34981830bc2) (w 0x19c14e84cf0626 0x19e01d80350d4e 0x19c421811b01e5 0xa4a01dc03b0d96))) (q (q (w 0x5c3bd84c112b6 0x60c0c38047024a 0x355c37583e5067a 0x20ec14b81b51996) (w 0xa1c33e8687057e 0xf5c3e540478b9a 0x306461d8541008e 0x18a023c0350076)) (q (w 0xfc3b2816f0dca 0x1bac60f8183030e 0x11c3278d570fc2 0x19f460c82870b9a) (w 0x2e9a023c0350076 0xcec071854102b6 0x1f1c6ab87e10cca 0x19f4023889307fe))))) (q (q (q (q (w 0x11e01a803b1876 0x38c1d087dd0d79 0x355c3f081010676 0x11fc4ba40638cca) (w 0x18c45583130d72 0x1b2c01d86650a82 0x18e01a85cd008e 0x18c033cb490539)) (q (w 0xec0238251008e 0x31fc0dd86c08077 0x42422c821b0296 0x195c1d083e4808f) (w 0x18e332849d0936 0x21340b18357008d 0xec01a80e70a5a 0x22c413381d6808f))) (q (q (w 0xccc029c0530d86 0x241c07e86570cbe 0x30cc046408f999a 0xec2968665011e) (w 0x18a023c035008e 0x14b402387e101c6 0x11e01a85c50076 0x324c4558311094d)) (q (w 0x197c029833b0d72 0x333448380fd0cae 0x22aa046c52d0cca 0x1f2c292808f937a) (w 0x11c04688471876 0x120a023c03b006a 0xcec31b8c930bd6 0xa1c66a8abf0c16)))) (q (q (q (w 0x9940eb408d8d8a 0x31fc0a58d7b01cf 0x1c3c07a85370d0a 0xd44ba814f0676) (w 0xc4c35c842b0a6a 0xec111829d1866 0x11c0398035008e 0xc045b0829c80e7)) (q (w 0x8c0c1883d137a 0x307c375842b007e 0xa5c3f08bad1876 0x2154444828700e6) (w 0xec19280470882 0x17ac374403b806a 0xfe09a860b0c6e 0x13c2023c3e3021d))) (q (q (w 0xfe09a803f0c3a 0x21f44a6407386ae 0x182c30f86b50c6e 0x3dc5c7803a8203) (w 0x19d411e41098a82 0x2d4277411b8616 0x1d8c43e834c816b 0xd5c16184f106b2)) (q (w 0x266208fc67d0cc6 0xf8a090c5730b9e 0x2b408f810103a6 0xd5c35482c309e2) (w 0xec331801101ea 0x157c0ad82870cfa 0x8a444185cd0bce 0x892080c109006a)))))) (q (q (q (q (q (w 0x2f7c4f582f312fe 0x32bc09084f1015a 0x744008835910fa 0x220c01a85cd02de) (w 0x484056411f8cfa 0x31408f85430a76 0xb6466588850ae6 0x19f42f3855f0202)) (q (w 0x424441803b0cc6 0x220c03380350452 0x19e01a82290212 0x173433185350119) (w 0x10d2046c0350452 0x1a742e781ef1816 0x15cc14e8c330856 0xec046857b110a))) (q (q (w 0x3d403381630a6a 0x42401a822906ae 0x31449981a6818b 0xec046829d0626) (w 0xee08480670a8e 0xa2407e89371259 0xda033c2a505ca 0x12e201bc03b0022)) (q (w 0x6d416789150676 0x3162cd8448811b 0x16da080c4ad1445 0x195c3328b25065e) (w 0x195c0de41098cb6 0x14b4398808d0742 0x18e296806301c6 0x2a0453a865700a5)))) (q (q (q (w 0x2b2029c52d0cca 0xbf4420408d83de 0xdc01d80350452 0xee01d80d2823f) (w 0x8a4441888905c5 0xd408f80370076 0xa7c230864a823f 0xa7436280808247)) (q (w 0xdc114811f02c6 0x15419b4081806a 0xdc01d87c50102 0xfa01bc0350452) (w 0x2e0c0558ba70662 0x53c0aa833b0f86 0x1edc4ba8c930f4a 0x21d433280110d4e))) (q (q (w 0xdc2e6867d050e 0x5745d3403b806a 0x1994353833b1706 0xd42e6887f0cfa) (w 0xdc18887c301fa 0xfc1f5836c807f 0x21fc33e8035050e 0x2e0c039403f806e)) (q (w 0xc0418887c3007e 0x21d435380fd0076 0xdc2e6887f050e 0x19c01b883f006a) (w 0xdc01a8287107e 0xec343818c8077 0xb5201dc037107e 0xfe33286530866))))) (q (q (q (q (w 0x1ae419d80b500a5 0x195c32f803f10fe 0x440a680fd120e 0xd441f803b0a5a) (w 0x2e3c5d3403b806e 0x2e0c332836d0676 0x1e940b080f70d4e 0xa1c2e6867d02de)) (q (w 0x1f0a01fc037006a 0x3dc01f81550b32 0x21fc00886a71706 0xaca01fc03710ea) (w 0x34a029c7c30826 0xdc01d8053137a 0xdc43a803f006a 0xcec15a8878807f))) (q (q (w 0x194c2a282d10c16 0xdc2e6801110fe 0x14e01f80350076 0x4242f682871581) (w 0x29d42e780e310ee 0x21e41d9804b039e 0x14b42e6801100c6 0xdc01d8053007e)) (q (w 0xc0c1ec403b806a 0x8dc3db85e50fe6 0xfe2e681570bb2 0x11e0878221008d) (w 0x1e940238c730f85 0x443538287007e 0xd5c43a803510f6 0xfe01b883f01ea)))) (q (q (q (w 0x11e33e85cd02dd 0x76c023813b0f49 0xa5c15f803510ea 0x26f401b887f007e) (w 0x11e17e803f807e 0x11c41f808b1231 0x21d4439885110f6 0xfe01b803b007e)) (q (w 0x11e01b887f0322 0x1c3c63f805101cd 0x7a025c0f50296 0x15cc06885cf081e) (w 0x51c08e804b00a3 0x53c3e1853501ea 0xcec55c88770cfe 0x11c01b803f0d72))) (q (q (w 0x2fc1e84053806a 0x115c2e7807f07a6 0x12c0a3814b0126 0x10543d2853501ea) (w 0x53c43b833b00a6 0x4433f8ab90d72 0x20fc01a803f008e 0xa1c02389bd006e)) (q (w 0x18e17e8053806a 0x166c34b842d091d 0x17d432086731b32 0x19e1438317138e) (w 0x11c14387f91231 0x1ce01b8053006a 0x20607282f703c9 0x5dc2904093858e))))))) (q (q (q (q (q (q (w 0xcac25f8c028157 0x246418c80ab091e 0x1d9438c876d0126 0xa1c2a385cd10f6) (w 0xec43980470a6a 0xfc353803510a2 0xd0419e80730f4a 0xdc031883f00a6)) (q (w 0x24c1fc875080a7 0x19cc6cc859b0d2e 0xc5c4e385f500ce 0x151c2e6887b00a6) (w 0x11c031883f050e 0x214401d8873007e 0x14e3538035006e 0x6bc37e8081059d))) (q (q (w 0xd9c18c824f02b2 0x1cc0298dcf06da 0x21ec1438063107e 0x11c2a385cd10a2) (w 0xdc01d8873007e 0x44294035806a 0xc5c1448974806f 0x3f416f403b86c2)) (q (w 0x11e0928cf4807f 0x15e2029c2970de9 0x304401a406384f6 0x127c066892a80cf) (w 0x1ce23380fd01b2 0xc645c384d705d5 0x67c440408182aa 0x32406887888127)))) (q (q (q (w 0x177461680248157 0x96435940b58bc2 0x9c36840bf8692 0xcc68286ed08fa) (w 0x9e00b82970282 0xc242f286ab046d 0x152c1318cce8067 0x56c35b40e78a32)) (q (w 0x89415482da8213 0x28a087c011032e 0x28e008899717de 0x105a08fc5251125) (w 0x2b2092c34305de 0xdc2093c44f08aa 0x11ac23687ff0c9a 0x4b629780f70ac6))) (q (q (w 0x2202098c16d079d 0x185442b41358f9a 0x51e4e680ac8277 0x21f20a6c0110449) (w 0x443ba415d8022 0x59e0088a8482bf 0x65a0b7c0111625 0x4419141778022)) (q (w 0x63600885268307 0x148a0c8c0110485 0x4400e41978022 0x67e00883e2803b) (w 0x1ca0d1c0111255 0x33422640118022 0x11440ce859080e7 0x454064844c833b))))) (q (q (q (q (w 0x6f63638a588377 0x9fa0e7c3110b59 0x74e2898b7f158e 0x56c07b80870fa5) (w 0x75e6dc889083ab 0x5ae2c1846b02d5 0x15cc0e583bf0b5d 0x19c46f1897883cb)) (q (w 0x81e17380f883df 0x58c039c0730849 0xf0c0ce421185ce 0x86e0418800833b) (w 0x228a082c1050051 0x9d44a342238026 0xe8c429422595ae 0x8de2888754846b))) (q (q (w 0x3732115c22b1931 0x19ac0f241d383a6 0x90e32788aa83cb 0x93e3e880050f89) (w 0x1e92128c6690c55 0x249a12bc7c3074e 0x1242d14225844a 0x50405340498b42)) (q (w 0x22b4033888684b3 0x2104033884e84c7 0x22dc033888c84cb 0xc742fd81e884cf) (w 0x220c033889a84eb 0x222403388b284f7 0xa3e16c884c84ff 0x317212bc00504ad)))) (q (q (q (w 0x63a0eec30f03ba 0x364c3d5418f8ade 0x18f2149c7a70f5a 0x1f2a062c505018a) (w 0x1d6208fc8ab023e 0xa7e14589cf088e 0x1961a180651365 0x225a151c46b16f1)) (q (w 0x1acc180835d145a 0x229403388848553 0xabe2218556855b 0x178c4938b7f1791) (w 0x21dc234883e8567 0x6b4287820e856b 0x83e1a189b30b92 0xedc1fb826d00b5))) (q (q (w 0x9b61c9888880b7 0x32f215ec0350349 0x171430c81b1068a 0x1acc31f80ae8587) (w 0xd0c05a8c2d047e 0xea211fc60d015f 0x1d240248ca50c2e 0xb1e38a870b0e3a)) (q (w 0xe2211fc1dd047d 0x9820d8c6190362 0x1b1c060c3270182 0xb3e110801e84c3) (w 0xb463e980670f89 0x74a16ac0351101 0x3c03a41d38b82 0x210400c883e801f)))))) (q (q (q (q (q (w 0x17044dc825880eb 0x137c19f829084b3 0x25e41b4818f0996 0x8d20c7c3130b7a) (w 0xa400f42358626 0xf141d9820e8053 0x2be0ee80ae841f 0x34005845d09c9)) (q (w 0x9dc06c84a88523 0x72c33582e70106 0xd461f820485b3 0x10bc19681530106) (w 0x72c0f284690186 0xf42061c2e70cd6 0x7a0a9c3af0896 0x38c06880c900b6))) (q (q (w 0x20c4d98c31035a 0x30ec4de811e80b7 0xf141514205908e 0x19b442542a38106) (w 0x47c1888dee85bf 0x4c43d682df0736 0x98c10282e701fa 0xb7e3388c2a840b)) (q (w 0xb9c07a83fb05b9 0x90411d81fc85c7 0x196415586a3089a 0x3d425d82dd0662) (w 0x13f40e5866b05ce 0x19ac0e582e30f8a 0xcb444282df111a 0x16e0a9805a8477)))) (q (q (q (w 0x30ec3e28083078a 0xcb4353823b1082 0x434458826482a7 0x29c449982f9039a) (w 0xc0412280d508e6 0x2abc4af804d0cbe 0x223457286c50cfa 0x223c01a888501e2)) (q (w 0x136443832d02a6 0x814086ca3f0545 0x210a0e6c04d02a7 0x224c026820b041e) (w 0x366a026c1cd04f6 0x210419d82e70396 0x73644381450736 0x16a061c3bf0185))) (q (q (w 0x30ec3e286a70106 0x221c0618841077e 0x4c01a405b809a 0x54c026805b111e) (w 0xcb40bd889280b7 0x982026c05b009a 0x1f400281630d4e 0x1bc14e405b809a)) (q (w 0x134353848705be 0x1f4192805b10ee 0x3c4422405b809a 0xb52061c487051e) (w 0xdea0a9c3250422 0x58c06086c702d6 0x5ae06a837a8183 0x140a980c10185))))) (q (q (q (q (w 0x1f4192805b05aa 0x306009805b809a 0x7942178c3f078d 0x69c15a82e70396) (w 0x54e01a83bf0aea 0xd0c037839b0539 0x3040a980351102 0x121c03e832500b6)) (q (w 0x844220405b809a 0x134243805b00fa 0x1bc4de884680df 0x134243805b0486) (w 0x1be07a827680b7 0x3061e282d91081 0x1d8410083950495 0x30c06083c50766))) (q (q (w 0x3640b340c18026 0xb9c0e5866b04ee 0x3061e280830182 0x87206cc0d5049d) (w 0x1acc28780d908ce 0xadc181806504aa 0x73c0ee897b016a 0x164c02d88d701c6)) (q (w 0x5140608343052e 0x30ec06040e38182 0x54c06a82d082a7 0x1df40a0808a82a7) (w 0x14060859300b6 0x144de868b02a6 0x38c0a9c0c102a6 0xf140a983430ed2)))) (q (q (q (w 0x3062c9805b0182 0x51401a8b491101 0x9bc12a889e81c7 0x60409b801500ca) (w 0x6b4439891b004e 0xd0c0ee897b0ed2 0x38c14e826d034a 0x164c02d8083078a)) (q (w 0x5614b80c1006a 0xecc0bd80831959 0x560608015078a 0x38e0dd80d112cd) (w 0x54103817f107d 0x164c02d85170182 0x72c335806e82a7 0xd4427806f85ce))) (q (q (w 0xf1404180c1002a 0x3040a9829c82cf 0x164c14e81cd02ce 0x1c420a9c1670182) (w 0x20c1e2815300de 0x51a037c0c1002a 0x24fc060c0f70c0e 0x51e04183c50766)) (q (w 0x164c00a806f04a2 0x5aa037c08f002b 0x3c4156408f800a 0x362047c08f0026) (w 0xcb2047c08f1876 0x23c06141538422 0x134c05841678026 0x2c618981410356)))))))) (q (q (q (q (q (q (w 0x14542aa843d1069 0x20411b877d0162 0x1cc0a780050282 0x59c058c15305ce) (w 0x2764145834a82a7 0x140a780d50fa2 0xa3c173816780e6 0x6120a9c08f02a6)) (q (w 0x3543e289d90516 0x6161738073029e 0x23e04781531082 0x147428d809109c1) (w 0x22f41b485db0802 0xc4c0a081e912f2 0x1bdc08b40918686 0x5d46bb836b051a))) (q (q (w 0x12c45e289331576 0x1ac43f4814100de 0x25e2037c5170ce2 0xc4c5a3827506d6) (w 0x3fc0378847045e 0x145c4b9877d0fd2 0x19c400280150282 0x45c23a8090822f)) (q (w 0x24600980c3011e 0x244002816b051d 0xb9c0b380b10123 0x63c1f440918122) (w 0x4c0398885029e 0x5044de884105ce 0x2444438889011e 0x16f411f4073802a)))) (q (q (q (w 0x221c04782970372 0x540488013110a 0x23c0c2828e811f 0x22b2039c09100e6) (w 0x1cc01088810f9e 0x514423408f802a 0xa44037883e8123 0x25cc4dc80ff0122)) (q (w 0x1a1c03980150a2e 0x69a037c08f0ce2 0x1cc037805b03da 0x122c13c405b811e) (w 0x17041a18c3117b2 0x5402d8243051e 0x41c43c405b811e 0x130c1188b3e80df))) (q (q (w 0x1bc189897909a6 0x1cc00a81410a2e 0xcb2037c08f0ce2 0x16c173806f0436) (w 0xb9c28b83ba80df 0x54121808f00b6 0x86c1ff408f80de 0x1cc037829d011e)) (q (w 0x2ca02dc05b05ce 0x50434984d9098e 0xd0c1898b490ce2 0x54010888f1112) (w 0x1be02d807310e6 0x210461980bd0f89 0xc4c11e888300de 0x84447867110e6))))) (q (q (q (q (w 0x1be02d801500e6 0x221c14b81b9047d 0x16c00a8021111e 0x16f4001408f80e6) (w 0x221c44481b9011e 0x16c4478343052e 0xe00a80730042 0x179c2af815b01c5)) (q (w 0x1cc14e805b10e6 0x1bc001828f05ce 0x8410d88828043 0xc14782e700b6) (w 0x19c104400380de 0x86001848704ca 0x30ec06a81250f95 0x16e0018021002a))) (q (q (w 0x15bc239803d058d 0xd1419f8ad9045e 0x1ef4232815518ea 0x2d402d884701aa) (w 0x840018015090e 0x16e03a88428043 0xa5c15b80191601 0x121c010805b0006)) (q (w 0x274a00cc4750006 0x9c0dc80af026e 0x121c0a0887f1156 0xd0c4aa81dd052e) (w 0x2922010c0150006 0xc0c3038c0107ea 0x5043e182b7132e 0x9c6d0893280b7)))) (q (q (q (w 0x6e4057861700b6 0x30ec14b80b50282 0xd0c4aa81dd090e 0x2f6c05f405b8006) (w 0x4dc10c8065033e 0x16c3e58607132e 0x6461d81dd0042 0xc2438015016a)) (q (w 0x78c0ab829e8043 0x8441f884d0bce 0x7d41ba40218032 0x140c49983b50602) (w 0x181c4cb80ad0156 0x9941338c3b05a2 0x151c03384870042 0x462010c0030106))) (q (q (w 0x5c07d405b82fe 0x22b409a804507b6 0x1a1c189805b1102 0xc00a80670042) (w 0x49402640178032 0x860018487002e 0x1e7c21c828b1249 0x14bc00e8c030ac6)) (q (w 0x121c02685a502c6 0x8442680031086 0x5a40964021802e 0x9ec61d82d109fa) (w 0x5c010826504ce 0x1ef2010c003090e 0x30cc25f873d025a 0xc4c41f884312f2)))))) (q (q (q (q (q (w 0x5c00c8003137a 0x26f413240178042 0xc2438021002e 0x3240d1893e802f) (w 0x20c30380d10432 0x170445587cb132e 0x16e400180151876 0x5c00a88bb002e)) (q (w 0xd0c2cb8a988033 0x5c00a89b30122 0x5c00a88bb0032 0x642e088ac8033) (w 0xc0338015002e 0x540ea87ca802f 0x20c24b82e700ce 0x21e200cc003002e))) (q (q (w 0x3f41738015010e 0xc00b866d0022 0x241c22d89b68023 0x6400889f90a1e) (w 0x5c0418497029e 0x68c07540118006 0xafc06480d106fa 0xc44202401985ce)) (q (w 0x53c00c80110e7a 0x19b41738083092e 0x46001801701fa 0xb9c24b814f0d31) (w 0xc00b80fd0cda 0x5c00c80028043 0xaac22680208033 0x1eca010c311002e)))) (q (q (q (w 0x31d40a8827b0262 0x8416d833b06d2 0x4400c82d10622 0x19b41738067090e) (w 0x46001801701fa 0x43c060838f0339 0x20c13b81c31226 0x3f433682e7002a)) (q (w 0x442dc8003002e 0x1ef453687ca8007 0x62411740118006 0x4418889330576) (w 0x20fa00ac00301aa 0x76c08440178caa 0x73c41f40198006 0x5400c80110bce))) (q (q (w 0x30e40ad82d0802b 0x121c00a8265052e 0x5600181db022a 0x38401c8b0b0795) (w 0x76c08a814f0032 0xecc6388b550006 0x3dc00a8b8f0a1e 0x3242f38010802b)) (q (w 0x1fc00180cd002e 0x1e4036801f18e2 0xfb43d94017802a 0x31c400b88ad04ca) (w 0x1fc03c806d003e 0x19c243801500ba 0x332c44840158006 0x29b40d688930c12))))) (q (q (q (q (w 0x54421827b1366 0x11ca00ac003090e 0x5e00a846716de 0x1a8a00cc30f0565) (w 0x8643f815d0642 0x1b240ab825b0f61 0xe0c1e584390aaa 0x143c06f802108f6)) (q (w 0x7d411a865f08b6 0x2dbc5cd82210d02 0x67c0d1803d00da 0x19c0a080c901a2) (w 0x121c15f802501fa 0x1d0433680c10c0e 0x9cc43c40218006 0x179c13987ca808b))) (q (q (w 0x127c28783a1008a 0x11607e866d120e 0x1360018be10f85 0x249c31f8cd11651) (w 0x13040d88b3f1492 0x179c23c87cb01ce 0x84022845b009a 0x3041fa81370e82)) (q (w 0xafc012866d0282 0x5c0018487002a 0xf2c05c8b0a808b 0x8407080390722) (w 0x2e3c0c8850f0182 0x11463883b30316 0x5c00a80fd0cda 0x75c55c81ea802f)))) (q (q (w 0xc23a8013032e 0x1a8a010c2bf090e 0x226406f850302ba 0x1a040fa82350cbe) (w 0x44c0d1803d16de 0x314c06480d1041a 0xafc01280fd0282 0x1d0433680c1090e)) (w 0x398006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,434216),(2,16980287575),(3,1182075622925584638699248678375628351238979588),(4,24741763350557),(5,6980034645),(6,8322211925),(7,1144041314314887383),(8,8486322014809005400092),(9,1876181),(10,123159732207669),(11,8265109688767732260917),(12,1416241615948984101339295688608995961014059025),(13,67103315809224227145515142),(14,1139534415615680711),(15,9798992004),(16,968391030154723381),(18,7181353014),(19,3394588265863916740661),(20,8523251546600273756292),(22,139103322218702),(23,7674732831760427630725),(24,117656737464372),(25,572014333790593041),(26,2089172),(27,262463237818372264577114382341),(28,67707778822615980885934133),(29,100613702918185),(31,1108003718585311284),(35,262473513798528463865146286084),(36,18279035134983241956529536283118501928),(37,77077507502610099444383785),(40,1040457420286173330),(41,562980193548214313),(42,963856090553565245),(43,2576175541549400078894363407040573),(44,574473698805677192465142054952),(49,122105418738543344583229472),(51,2089175),(52,68917073707699979160289333),(53,9195020328),(56,936835043887792261),(58,1013409977488539702),(59,9195003944),(61,8265105201110352314453),(62,15033172055),(64,68725986836509),(65,1122344),(66,21103644608691097889752363335728570397),(68,6510313489),(69,3911146640623465324573),(70,8302034752147167641757),(73,9371900838335818244189),(74,9445872513899270996140),(77,172881056532977998254357296043803621556250),(78,69825901322327),(79,8389402653),(81,9335083943819738267793),(82,44534247596041),(83,38388006936221645703667778),(85,139648513917054),(86,14631420108),(89,2576175536713659888931101622157374),(90,8523702358),(93,314468810091798109047516110877),(96,16510542028),(98,457360106285294176895460118628698578845712),(99,9335065932723589333078),(101,1204276),(103,1144040764491153513),(105,1286196),(107,1089588),(108,117662039375900),(109,1744948),(110,10537181236),(112,954848892708487221),(114,14647106643980540108804),(116,572014334193418278),(118,123707407269940),(119,15503990999),(120,8389435445),(121,1035951073959608405),(124,69822255308792517060386856),(128,311992929939404347254956982338),(129,1031427681042202664),(130,69823767973362549122015367),(133,968374534258720808),(134,127008694263848),(136,2150190453584401429969158661021700),(141,563003285439995957),(143,1035896090862026780),(144,139103724937421),(145,549493036313665555),(147,123709689569425),(151,932341890627543176),(153,16912449588),(155,483381),(156,8154397717272777048200),(157,2576175538225186111841110736715820),(158,29139809837073),(159,1134992874179043381),(160,67),(163,135255434125352),(164,572017632728244265),(166,12483674284),(175,139100905914420),(178,38388006958742391747002426),(183,127008694263992),(184,53332018831392),(185,127008962437172),(187,12819292332),(188,127007888695421),(189,127008962699304),(190,7822239228153448603702),(191,572025878663045173),(193,9445872502353861918877),(198,8191178622027387027601),(200,14161166473),(201,10773132750418941878276),(202,2150123605729158892121168644644868),(204,1139511322648936488),(205,529876723935594721468997869609),(208,125905154768936),(209,118210855846020),(211,963886880704430134),(212,8523595823),(219,1031441968183803944),(222,9372081020260037820576),(223,4685968447862754435127),(224,727940178934492593807220351012),(225,100617059360808),(226,96218475716648),(227,139103523487844),(228,100616522227752),(232,1139528367697166352),(233,1010281480482142288478301069378),(236,574473698252265853157117050920),(237,101717039816745),(238,69822679785517),(239,1031441968183820340),(240,279256165937225769),(244,69827377856572),(246,69827377815607),(247,21104029996758301810114578388970078236),(248,1153045209396535389),(249,8560118009300698333224),(250,130305886830728),(251,4685941425714160394281),(252,172884213733446484913073925241146419109932),(253,20771337627079354275789099880530952236),(254,6789194543930004275240),(255,1108003718115483700),(257,8560118003803140194344),(261,127008022913064),(266,68726725288027),(267,8191322712472826601513),(271,557135585493246925617446846596),(272,112710479126663),(273,138552760303716),(274,1416266117775067917329522599869760669913284649),(275,572025878663061566),(276,5839167529),(277,60480119349293),(278,56630687997993),(279,117110202990646),(281,4021858611570007154696),(289,126458199507046),(291,7932928714642998607924),(292,68725986992188),(297,963823652343021601),(299,9335065859047584661520),(300,572025879065714741),(302,42207532655818064186526375102639046791),(303,6789226075175448133672),(305,126452293746774),(306,100064014549046),(307,138546921832534),(308,8302021209458690121872),(309,37480722248666069948809260),(312,8389091381),(317,123153758814294),(318,69823915254531130474790952),(319,8456593494),(320,1013427578130792464),(321,846779546632224820),(324,12281348129),(327,117659959001142),(329,8781298753513892528144),(334,138552828133500),(336,50583239622709),(338,12282388532),(339,32040113293508672181501981),(340,76472675230035360298549309),(342,125352782102614),(343,436899746557460497),(344,1139534415145435164),(350,139102583947390),(352,77379554490038381133307937),(353,69825900961833),(354,572010484829167648),(356,9372081014205542219836),(357,309517956481375282138479706141),(358,80273543823400),(359,923324245072814212),(360,85770363387932),(361,572010482681323537),(362,14228111444),(363,855785096552431766),(370,12416639028),(371,12416639016),(372,12415565864),(374,38388006954238243437871170),(378,69827176153135),(381,981889732597473426),(382,17114259508),(383,572010484829118496),(390,4686036002956542230557),(402,15100207189),(404,463926289976598566),(406,15034138720),(412,262474118076966323544475885574),(419,8322211907),(424,954863736451006548),(429,123709487726724),(432,68723033874473),(433,76473782453511248071335969),(448,7932928714642596012164),(451,55531041890309),(453,69827377463351),(454,1139548160517439581),(457,8322375767),(460,38388006936219995228094517),(462,56631627538511),(465,69827377463343),(468,1468220762757849094),(470,68010194889089859217137797),(472,2150150837085366486082543937691666),(476,118209849327668),(477,6789226047682825142359),(478,3837377673228705988649),(481,15638241320),(490,69823015329839),(493,46733271146501),(494,37782953658532082238308398),(495,69521425950584441463431209),(500,117662039064604),(503,572025879132758064),(504,549493036447866899),(505,123709823836305),(510,68727664648261),(513,572025879400980509),(524,139653480751319),(525,1144038014773264510),(526,9371977436918851616864),(528,6715335501243156045865),(533,1013427578130890780),(539,1071983719807049873),(544,1035951623716372582),(565,15101280465),(568,963886880704495670),(569,1745030),(571,69827243204646),(578,1153045206041075745),(580,14905541226990418739244),(582,4612122914324916641824),(585,262470492037476332792990400541),(586,1139534415615606868),(589,122060220711062),(602,1013423728363749521),(610,2150175606465101724096830399414301),(631,968378385771675814),(632,139103053660317),(642,37480722248663321169739820),(646,53332622876701),(678,9371909859826039488560),(685,1842040974185308206),(687,1139528367697264668),(694,55529297059881),(696,8993275956),(699,12349341831),(706,468429892825489444),(707,6715317473098133651510),(714,1044962121102794887),(718,1153045214095073440),(722,15101255878),(751,9335034403677772824780),(753,1819512527668027438),(755,53332018634781),(764,927853683961716870),(771,1761487),(776,1286278),(785,139654017630414),(786,34087612162065),(787,139103656788055),(816,69822679687200),(832,138003139313814),(836,8265145769249046364316),(860,68723637919785),(861,69825498570814),(864,113260906021007),(870,21103644621060826027381917074181128198),(876,1751958533056086060),(877,1823994134176776196),(881,81073589989720068),(883,3350793),(885,56628540153892),(887,418868854299951133),(888,139646433132596),(892,1130521714037350462),(895,3318049),(902,3252519),(907,127006345191476),(908,1783483730447679532),(910,1819512527466643500),(911,1842030525603495980),(914,1819524076835520565),(919,572016533216559145),(928,3557138473),(932,3318087),(934,14942340130748496445506),(935,218259904036963),(937,224307217989731),(942,3318097),(947,8523825199),(948,70126220505421030774784055),(949,846777897297674292),(953,9445872477611964604468),(956,116558702633013),(960,46733808017437),(961,139646432870428),(963,468430992873742368),(986,262472306053458114634320543810),(987,53330340814865),(991,9371959419221404950654),(999,6912925781),(1004,9371513496330056687701),(1008,463901001746030614),(1012,572025879535558743),(1022,31435797989182994966487072),(1023,1108009218089869462),(1027,1008928926104912016),(1043,138548934582325),(1050,10804756496),(1053,1491011),(1065,262463237818372264577114382342),(1071,1819512527667970077),(1093,69825901346871),(1099,76473265944723366846775390),(1118,69827377741886),(1125,21103644531929143198848045331077283846),(1128,69825901404205),(1139,123707407384712),(1145,60480052396080),(1151,127008023134358),(1155,122060220809399),(1158,69827176415287),(1164,5637570588),(1165,3691421732),(1177,4026982453),(1183,127557107761288),(1191,125909182636167),(1194,69825498669118),(1205,3837386668332997222436),(1207,55529364168745),(1210,4026867744),(1212,69827377725500),(1240,69827377856604),(1241,69822679785510),(1246,8389058613),(1247,1026920778988101686),(1249,4161085472),(1254,135254628819094),(1272,55528894308390),(1273,6778708053),(1276,436900846605959197),(1281,108308070047826),(1300,572025878663061559),(1301,1013430876867526816),(1328,101165808402565),(1331,1035944471051493460),(1334,572013781216305193),(1348,262463237818372264576912957446),(1351,8523726907),(1356,69827377872958),(1357,1135007172124975158),(1358,1135033560404377661),(1362,125356540239926),(1364,125358553505876),(1370,55528894308381),(1372,68726255165481),(1373,69825297080375),(1383,125359358812256),(1391,572010485097603104),(1393,507587455961990950708201242668),(1398,32946955232168386186657838),(1402,3837386693623241170985),(1405,69825901404230),(1411,4026794001),(1416,968383331761438748),(1418,138553766772803),(1419,9740317738225044078596),(1420,69827377799228),(1424,8389361723),(1428,3837386691975785865248),(1443,8523595835),(1464,463926292258414633),(1469,932333093527847048),(1471,122408425186410819356295234),(1475,68725987065885),(1479,127008492937366),(1485,122060220588167),(1487,69827377872990),(1503,69822142816288),(1506,51682885427219),(1512,571987392802971689),(1517,14429511775),(1518,1153045214430208095),(1527,1139536613564719249),(1537,123709958094993),(1548,876585),(1551,463901001410486280),(1558,69827176546359),(1561,68725181423645),(1563,1004372540053184550),(1564,3557179421),(1565,3691421725),(1569,549493036112338997),(1570,14430101639),(1572,4160987153),(1574,9372081020260507680928),(1579,172881056756119169842808993604425834897447),(1580,123709823770784),(1582,69823015346224),(1588,60480119504937),(1592,15503909011),(1597,752158315597078536),(1603,6510067729),(1606,1013430876397371487),(1607,1008885487811149856),(1609,4161241129),(1617,563003286044188704),(1637,55529028624425),(1651,125358620573724),(1657,572016533216993321),(1667,122060220457095),(1673,2576128491667288936085707345477676),(1684,572017631654699070),(1690,122060220588179),(1691,55528894382121),(1696,572024230133956687),(1699,562996686692458525),(1728,144297005627753958997277645950011090026500),(1739,1842030525804879918),(1740,59380607877161),(1756,123709488275639),(1760,97318457409577),(1767,8389115949),(1780,1819524075560099884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2744733 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x65409082c31125 0x2ad444c83db1122 0x1f1c61983110f02 0x8443a81370072) (w 0x9433680c107ea 0xc2438015057e 0x24c1504017802e 0xe3413340219102)) (q (w 0xdbc24685530602 0x143c3d9828502ae 0x2e6c34081f50442 0x22040d180ad0226) (w 0x3240688c450702 0x504055815b01aa 0x273403384870006 0x2a2201cc66d01fa))) (q (q (w 0xf41b4836f049a 0x94001814108e6 0x841888487057e 0xe416881550622) (w 0x19c24380171136 0xf544294015802a 0x5e00187410282 0x8629780671899)) (q (w 0x5406480d106b5 0xf609e80028073 0x11cc4268c33107d 0x239c008804f1876) (w 0x169401c81db02de 0x116001801501ee 0x12fc4bc813f10fd 0x209c0228db90042)))) (q (q (q (w 0x8600a81630072 0x2dc00086471b01 0x4dc3a08c39108e 0xc4461d801f002e) (w 0x239c5308011009e 0xe40a081db02de 0x16941d0816301ee 0x121c00180b5002a)) (q (w 0x13bc21886c08023 0x34d400d82fb0296 0x4e404c802c802f 0xac00b83ad024e) (w 0x1ffc32f877901c2 0x19b46dc8d35120e 0x169401c80210022 0x54297816301ee))) (q (q (w 0x6e49982648023 0x2640168c3304cd 0xac1d687bf0272 0x197c3bc80e1002e) (w 0x34d448387ff1102 0xc4400d866d1b72 0x58c297801105a2 0x121c01c85a501ee)) (q (w 0xc2e6801500ce 0xc66588a28023 0x5466581c6802b 0xa3c00980110006) (w 0x5e4de80158022 0x7a419f84c302c9 0x50411387e912f2 0x2ae4117401b8626))))) (q (q (q (q (w 0x5600a80170006 0x229200bc01319cd 0x133411240218026 0x255435d80270606) (w 0x7741a1819b03c2 0xcb423880030282 0xd444788731112 0x310a013c011002a)) (q (w 0x74c3a985f303f2 0xe6438e871f1362 0x14c33884cf0236 0x21cc4478bd1004e) (w 0xd400181411112 0x4400a832d08e2 0x2f141d8891a804f 0x21ec5e885171576))) (q (q (w 0xcb401382291102 0x5423880350006 0x10fc11240278022 0x19bc33b8363088a) (w 0x232c3a9812302b2 0x13f437f891b1996 0x157c1818d970bc6 0xa740d981e106da)) (q (w 0x26cc1a182871876 0x21cc4de81dd14da 0x2f442a381411112 0x11c401a80270836) (w 0xae0018011002a 0x15dc18886110abd 0xa741a181db03c2 0xd420d81630006)))) (q (q (q (w 0x1f843a740398022 0x61c00380e507e2 0x1c6414b80030282 0x14c13886711236) (w 0xac114887b0072 0xd4013841b17a2 0xc008801508e2 0xc00a84711996)) (q (w 0x4c43940078022 0x4406c40158022 0x9c55a8002804f 0x21cc4468015038e) (w 0x133415740158022 0x2b7c5df83030032 0xc0a081570f6e 0x7a00cc011065a))) (q (q (w 0x17e408e842700e2 0x25c12e818d0286 0x3d4008821306a6 0x2dec11c8dc08057) (w 0xac0c184f1025e 0x1b240018bef00fe 0x20d40e8855f0057 0x222415e80350032)) (q (w 0x44446801508ea 0xa6c15c4039800e 0x27c40f380410dc6 0xe40e38189070e) (w 0xaf444482870032 0x5423a8003111a 0x5419685e70022 0x323444b40198022)))))) (q (q (q (q (q (w 0x1cbc63485eb0872 0x5a400182870c1a 0x9a42ef403989fa 0x3d400880510242) (w 0x11627e816918b2 0x111405282330a09 0xe45478c690602 0x1104161860d0e5e)) (q (w 0x4415e8007008a 0x2842ba8003050e 0x316429485de8073 0x5a40088c0317de) (w 0xe40e8847509fa 0x223400a84750abe 0xce2022c0190022 0x34dc08886430ece))) (q (q (w 0xafc0a080610e82 0x79c02082bd0ada 0xc4f882870312 0x11d44448045038e) (w 0x1c008888d002a 0x32416785de808b 0x300c62c80d10a52 0x74427e81690022)) (q (w 0x44446855f008a 0x11600c801508ea 0x31429483f50bbd 0x440e885471806) (w 0x12d43ae80c7009b 0x74419d8de901ea 0x2ad43a08c9307aa 0x30e4188803d0532)))) (q (q (q (w 0xaf400c8287008a 0xc446801508ea 0x560088889000e 0x223a00cc01107d1) (w 0x6401a887302fe 0x4419680150022 0xa1c1f783dc808b 0x13641d180b3067e)) (q (w 0x106c1648979098e 0xc4c00c803510e6 0xc0a080450a8e 0x5434380111112) (w 0x6404f80148033 0x13e01e8018808b 0x1ed43a681370911 0xfbc2f985f50996))) (q (q (w 0x50444782c912f2 0xc7c34380111112 0xc14380150032 0x12c082847280a3) (w 0x4a400383570a6a 0x13c3d3816d0032 0x144008832d0006 0x351c4394045808a)) (q (w 0x5400c831f008a 0x3c400b40158022 0x25bc1114017804e 0xc0a083110102) (w 0xcb400a8017000a 0x2ad411140198022 0x5c00a80050006 0xfbc19f82ca804f))))) (q (q (q (q (w 0x50420189790746 0xc14386b9063e 0x14d40bc804a808b 0xcec0a780450042) (w 0x25bc00386b912ea 0x5c013831f0032 0x13142a940178006 0x5541ea800905fe)) (q (w 0x2d1c43d81410622 0xc008832d0a2e 0x2c00b80351102 0x27462b4019802a) (w 0x1044b7830f0672 0x6244f883bd03ce 0x2d1c0e8802b10ee 0xcc2af88350352))) (q (q (w 0x4419680190a2e 0xd44408007057e 0x2c00b887f10f6 0x660018287002a) (w 0x2c00b803910fd 0xac412b8019002a 0x2c00b887f0022 0x132010c019002a)) (q (w 0xb43a0871d0eba 0xcec19f80f5096a 0xc440e883d51926 0x1c0088021007a) (w 0x21fc43d80351102 0xa1c00a800b002e 0x862ba80190006 0xce43b386431a6d)))) (q (q (q (w 0xc00382bf00d2 0x21dc43d80351102 0xc3c00b80150016 0x79c020856d12de) (w 0x21dc4f882870312 0x2c00b80030042 0xcb200cc019002a 0xd444080110036)) (q (w 0x6400a800b002e 0x8607880188037 0x1b6c170805f18f5 0x1d3c32583f1052a) (w 0x564335871908c6 0x110419d833f03de 0x25d41f780370dfe 0x1c9412c83610d72))) (q (q (w 0x151c0108287008a 0xc4c1d180f50036 0x440a080190ce2 0xd44408003000e) (w 0x54005801710f6 0x85a001c0030b9a 0x217c04240078a1e 0x5600180da8023)) (q (w 0x30b200bc003036d 0xc0ef40198c1a 0x861ee8d988037 0x9e00f807703b1) (w 0x201a015c00305d1 0xa0c0a6402d8152 0x80c3b981c502be 0xde001806b03e6))))))) (q (q (q (q (q (q (w 0x32c01b80d7003d 0x24fc01640378006 0x80c02c8d0707a2 0x20c1dc802703e6) (w 0x684065817b0786 0xac2a3802d8006 0x1c45e4039802e 0x220441f88790686)) (q (w 0xf62e2896a800f 0xd0c0da8c37042d 0x11600180d28083 0x26c454c895502c9) (w 0xb42025cb210686 0x133c040804b01a6 0xd441d8419000e 0xc09980030026))) (q (q (w 0xdb40aa87ca800f 0x1eb407b82870146 0x10641a182d30082 0xdb2025c013006a) (w 0x1f4c0aa8009008e 0x1bac60f8023008a 0x30640258263050e 0x4c01a85750832)) (q (w 0x1e01c80070006 0x26c454c8b2102c9 0x94c1b64009899e 0x1c44782870686) (w 0xc00980350072 0x5545ed89f8800f 0x10843de80cb003e 0x58407b804500fe)))) (q (q (q (w 0xce019879f0006 0x20fc132801b0b9a 0x1e01c8013000e 0xe628b8a290b0d) (w 0xd0c0fb87690c4d 0xa741e18036808f 0xba40d084870026 0x34c01c40378006)) (q (w 0x22b201bc003006e 0x1f6409987cf04fa 0x121c01b82bd1102 0xde0018013006a) (w 0x173431385cf008d 0x4c514829d1116 0x20fa01cc517090e 0x8a444040478452))) (q (q (w 0x1b2401b80470072 0x4c01a80070a8e 0xde0b88492800f 0xe61a181b501d1) (w 0x35a023c0030195 0xc0c9404b8006 0x13e00182a4809b 0x1daa028c0031231)) (q (w 0xc17e40538006 0x16e001815e80b3 0x1bc202fc0030f05 0xc38b40618006) (w 0x1a6001817280cb 0x4ca036c003048d 0xc1dc406f8006 0xc6001803080e3))))) (q (q (q (q (w 0xb92039c0030ae1 0xc0d040778006 0x216001828880f3 0x40a043c00303fd) (w 0xc0cc408f8006 0x24e00180ec8123 0x37204bc0030215 0xc01f409f8006)) (q (w 0xf0c4a780268007 0x9e03c802b008e 0xfe1a186ef18b9 0x7a050c04104f5) (w 0x28e025801f808e 0x2a60b180a58aee 0x1072016c02b0059 0xb424380070142))) (q (q (w 0x1c196402d8d4e 0x3c013802d805a 0x522050c02d0d4e 0xa4a055c87914ce) (w 0x74311862507e6 0x10408f85a50c0e 0x1a9c00385750686 0xb403780a1090e)) (q (w 0x6bc23b82f48083 0x3c02040af8686 0x232020c02d0d4e 0x1b1c0078a9d0b3a) (w 0x36640b284a50a1e 0xdb4183814f0582 0x1b1c45e850f1926 0x1a9c41d85cd1532)))) (q (q (q (w 0xa1c1a18687005a 0x10433880a10032 0xac04180928033 0x1ca041c02d0083) (w 0xa02039c4570b2a 0x11421580730c4a 0xb41a180ab0b9e 0x1ce00980190106)) (q (w 0x74422b85950061 0xd0c022842b0c4a 0x221c2e78013053a 0xc9404185cd0072) (w 0x23600c802d00e6 0xf742c4845f1405 0xc1c09d868f0bd6 0x19c454c83ef1b9e))) (q (q (w 0x221c2b985cf011a 0xa1c01c80af1926 0x1cc19288890686 0x64016883b0b9a) (w 0x14cc21b40198106 0xd40078026805b 0x9ec00b8013004f 0x223a00bc019000e)) (q (w 0xc9444d4073806a 0x1c00b8083806a 0x5e009801905aa 0x7a046c07d04f5) (w 0x3dc02e81630842 0x3c4a78263183e 0xa1c0098019006a 0x1c00c808d002e)))))) (q (q (q (q (q (w 0x7e01a841a802f 0x64003808d002e 0x20c16a40178026 0x4c0038019002e) (w 0x1c0138842802f 0x6f200cc013002e 0x16940b18a2b003a 0x211c3068c690872)) (q (w 0xd413285cd001e 0x210c00c84870026 0x4c0d38007002e 0x28a003c007002e) (w 0x5e003800f812e 0xd44035825f03f9 0x1e4009804b0146 0x16c00381c305ce))) (q (q (w 0x29a00cc007011e 0x214443d82d50b82 0x1a443c801710e6 0x4c00c887f000e) (w 0xafc006801a8033 0x9e00c8017000e 0xc04034824901e5 0x9c00b8007011e)) (q (w 0x7c45cf404b8032 0x2c1c30689790f4e 0xc94220801f0d8e 0xc040348013006a) (w 0x5c0038085011e 0x12c01386870032 0x1cbc115826a802f 0x25d45df8a8f11e6)))) (q (q (q (w 0x170c14380850aea 0x663068017000e 0x2141b6833b0005 0x5c14380070cda) (w 0x1a411688ac803f 0x4c16a8017000e 0x12e15e829c804f 0x21416283250659)) (q (w 0x6a02dc007003e 0x6e00f8007057e 0x5c2e180a70031 0x21ec428887905aa) (w 0x6c00380690026 0x9a009c01b00b6 0x6c003801300b2 0x4e0b08070800f))) (q (q (w 0x14401581550cc1 0x321c3d2816100e2 0x5e00a883f0686 0x5c00cc01510e5) (w 0x5c00a8874802f 0x21e4143820a802f 0x21455480e906da 0xb740d680030676)) (q (w 0x19b4027807701fa 0x6400b8015000e 0x6602287bc802f 0x1c40a780371069) (w 0x321c35d80b50056 0x1a2200dc34312aa 0x254350869f0c0a 0x11458886f90936))))) (q (q (q (q (w 0x1bc0aa800701ee 0xe4004836d0602 0x6c2e682871926 0x20ec35386c908ea) (w 0x2600b834312aa 0x5f404480130f3d 0x2a94019802b008a 0x1c00b84750012)) (q (w 0x53c0b08c8e8013 0x4e1a1802b00e2 0x7d4186869f00dd 0x30437c87c70322) (w 0x11463883b311fe 0x1c07b86691122 0xe464988930602 0x210c56783430026))) (q (q (w 0x1b2441d80b50012 0x1ff2004c0070d4e 0xf7c0364013899a 0x19b403b8087171e) (w 0xcec4e1800e8037 0x24042866d0006 0x1f140aa82a68007 0xd0c4aa8889008a)) (q (w 0x2600180171106 0x5dc16b81c90061 0x1f14040806f0122 0x215407a8077008a) (w 0x14645bf8010803f 0x4c02287c500f6 0x215400f85cb177e 0x21456f8889110a)))) (q (q (q (w 0x2442080071106 0x157a001c0170006 0xa7443d808b008a 0x121c15f883b002a) (w 0x228a004c003001a 0x90a008c007038e 0x121c17383bb01f2 0x32404f8028802f)) (q (w 0xaa42af833b14ce 0xa1c4ba80bb06da 0xbfc2a984bf002e 0x21ec42880850b8e) (w 0x13c0088015053a 0x121c0068009051e 0x15a004c0030a2e 0x171c6a08b19042a))) (q (q (w 0x17b40a086710a2e 0x145c5c38ce6802f 0x240018017000e 0x21140428ca2803f) (w 0x1c514851710ee 0xc004801f002e 0x2403e80028013 0x45453082cc8007)) (q (w 0xac0b180f7008e 0xac05480028013 0xc03b80a8802f 0x3bc02287c4803f) (w 0xac2e68039023e 0xc2a38163014a 0x31243d640198032 0x1694077801d07e6)))))))) (q (q (q (q (q (q (w 0x184c571401d8006 0x243435980ad0cee 0x158c62c850f0a52 0x87a013c3430006) (w 0xebc04c83cb005e 0x1fc22b8027018e 0x189418a83050f4e 0x222444380af0a9a)) (q (w 0x17341438039003a 0x1a9c0b180a50056 0x64094806f0282 0x211a00cc0030686) (w 0x16941d08afb01de 0xc00c88451082 0x4343e54019800e 0x129428f401d808a))) (q (q (w 0xdb40a7856908d6 0x156c3b8801d050e 0x1854309850f0716 0x7b454c88bd0bba) (w 0x1b1c00183430a8e 0xda200ec6a70d0e 0xc45e8979090a 0x1a1c363801d0632)) (q (w 0x2f7200ec3430d4e 0x26c445e8055097e 0x7444285ed0592 0x6434386c70686) (w 0x7600380030d4e 0x184c183831703f5 0x171c17681e90c2a 0x9442289bf00ea)))) (q (q (q (w 0x50400e80070006 0x12200cc01f0032 0x15bc3c388d1151e 0x1c04026401d8c1a) (w 0x6fc00c401f8db2 0x121c008860d0b8e 0x2bb467940258032 0x741ce809d151e)) (q (w 0xe4c1a380850f0e 0xa3c30680110b8e 0x7600c8487004a 0x744013802d0929) (w 0x10ac3128315060a 0x18dc21c860b008a 0x90c1c983471b32 0x2bc1438005003a))) (q (q (w 0xc94052802b1926 0x171c001806f02c6 0xd0c00c84870022 0x643098d28804b) (w 0xc14095809a804f 0x17bc022842b007e 0x1bc01280050be2 0xa1c0578c9306da)) (q (w 0xd1c1a18027002e 0x121c00880030726 0xcec03240058032 0x90c042828706da) (w 0x121c002828f003a 0x21da002c0170032 0x640018325002a 0x4366401d800e))))) (q (q (q (q (w 0x16142bf801f0c8e 0x177430a8d1307fa 0x2a6445e8307062e 0x17b42e389b103d2) (w 0x140f686710032 0x82000c01d0686 0x324c1b683070582 0xfbc30a850f0a36)) (q (w 0x17341438a99117a 0x6400183430002 0x1a9c00286870d8e 0x7a406a8a9a8003) (w 0x455289bf08e2 0x1a1c00c84871076 0x14a000c007000a 0x1c340e0818100ee))) (q (q (w 0x2c5460c80a70e32 0xdbc1808307177e 0x5c2e682870076 0x6400082bf010a) (w 0x600380050d0e 0x2a4448808119cd 0x19c00880350056 0x20ec0008007114a)) (q (w 0x4c59481008007 0x23416881550a1a 0x9fc2de8009008a 0x34025856f1076) (w 0x400a800305aa 0x20402282d0800b 0x1600080051076 0x4002804104f5)))) (q (q (q (w 0x2600a82d4800b 0xc2de80050016 0x3c03940038002 0x2a002c001002a) (w 0x5416a8035019e 0x1c0018593000a 0x19a40a340038002 0x44478003115a)) (q (w 0x1600080608007 0x1c00089f31149 0xd2001c003000a 0x18a001c003002a) (w 0x1d2c3a486e7162e 0x2dc401180430752 0xf41948c1f15ea 0xc156827f036a))) (q (q (w 0x22002c0070002 0x143c28640098002 0x11407b82d1171e 0x994143800504c6) (w 0x2445285cb0016 0x1600380030002 0x6c287850d00bd 0x24000800501fa)) (q (w 0x2c039827b0006 0x5400488a50b96 0x1600380030002 0x3bc1d08af51159) (w 0x400188a50b4a 0x2c1328073000e 0xc00088a50b96 0x3600a8009000e)))))) (q (w 0xc07e852f0035 0x172c0058073001a 0xc0008005114a 0xd40038009002a) (w 0x2a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h56 h58 h59 h60 h64 h74 h76 h79 h100 h108 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4008,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1913 37),Z2797⟩,⟨⟨(R u100 Z186 100),Z4123,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1196 32),(R u74 Z2152 74),(R u121 Z3138 121)⟩,⟨(R u79 Z551 79),Z1500,Z2374,Z3488⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z35,Z4033,Z35,Z35⟩,(R u85 Z1069 85),(R u37 Z1972 37),Z2852⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R u57 Z1254 57),(R Z2221 u108 108),(R Z3207 u122 122)⟩,⟨(R u79 Z648 79),Z1520,(R Z2406 u15 15),Z3557⟩,⟨Z924,Z1765,(R (R Z2615 u59 59) u179 179),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4055,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u56 Z2025 56),(R u57 Z2924 57)⟩,⟨(R u74 (R u65 Z441 65) 74),Z1352,Z2330,Z3262⟩,⟨(R u79 Z760 79),(R u32 Z1558 32),(R u79 Z2427 79),Z3641⟩,⟨Z962,(R u100 Z1848 100),(R u60 (R u56 Z2652 56) 60),Z3948⟩⟩,⟨⟨⟨Z153,Z4089,Z153,Z153⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 Z510 74),Z1393,Z2351,Z3328⟩,⟨(R u79 (R u76 Z808 76) 79),(R u32 Z1614 32),(R Z2482 u108 108),Z3745⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4017,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R Z2803 u120 120)⟩,⟨⟨Z285,Z4127,Z285,Z285⟩,(R u56 Z1201 56),Z2181,Z3166⟩,⟨(R u79 Z557 79),Z1506,Z2378,Z3498⟩,⟨Z898,(R Z1734 u36 36),(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4039,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u101 Z1987 101),(R u56 Z2862 56)⟩,⟨⟨Z399,Z4149,Z399,Z399⟩,(R u121 Z1274 121),(R u37 Z2281 37),Z3227⟩,⟨Z671,Z1536,(R u79 Z2412 79),Z3602⟩,⟨Z930,(R Z1787 u36 36),(R (R Z2620 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R Z2033 u36 36),(R u57 Z2928 57)⟩,⟨(R u76 (R u74 Z486 74) 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2336,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨(R u79 Z774 79),Z1571,Z2437,Z3649⟩,⟨Z970,(R (R u100 Z1865 100) u108 108),(R u56 Z2660 56),Z3953⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4094,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1169 85),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨(R (R Z533 u12 12) u15 15),(R u76 Z1434 76),Z2358,Z3380⟩,⟨(R u76 Z816 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2486 u108 108),Z3750⟩,⟨Z1016,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R u56 Z2813 56)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4133,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R Z1230 u96 96) u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 (R u74 Z603 74) 76),(R u32 Z1512 32),Z2383,Z3505⟩,⟨Z903,(R u100 Z1751 100),(R Z2593 u122 122),Z3870⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4043,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R u56 Z2872 56)⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,Z1288,(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z693 u10 10) u142 142),Z1546,Z2416,Z3610⟩,⟨Z943,(R u100 Z1798 100),Z2643,Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u100 Z2048 100),(R u121 Z2937 121)⟩,⟨(R u76 (R u74 Z496 74) 76),Z1379,Z2342,Z3319⟩,⟨(R u32 Z791 32),(R u79 Z1595 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨Z980,(R (R u100 Z1869 100) u108 108),Z2677,Z3959⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4102,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u32 Z1187 32),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨(R u76 Z542 76),(R u21 Z1456 21),Z2365,Z3428⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,Z2511,Z3757⟩,⟨Z1024,(R u101 Z1901 101),(R u56 Z2766 56),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1960 37),Z2824⟩,⟨⟨(R u79 Z335 79),Z4139,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R Z2217 u108 108),Z3186⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1516 32),Z2390,Z3521⟩,⟨Z920,Z1755,Z2604,Z3899⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4049,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1105 85),Z2011,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3258⟩,⟨(R u74 Z715 74),(R Z1552 u96 96),(R u79 Z2421 79),Z3633⟩,⟨Z954,Z1809,Z2647,Z3943⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),(R Z2061 u120 120),(R u121 Z2941 121)⟩,⟨(R u76 (R u74 Z500 74) 76),Z1389,Z2346,Z3323⟩,⟨(R (R Z799 u12 12) u15 15),(R u79 Z1599 79),Z2465,Z3689⟩,⟨Z988,(R u37 Z1879 37),Z2700,Z3983⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4117,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u56 Z1192 56),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R u76 Z546 76),(R u85 Z1475 85),Z2369,Z3449⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),Z2551,Z3774⟩,⟨Z1033,(R u37 Z1907 37),Z2770,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u101 Z1932 101),Z2798⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4124,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u56 (R u32 Z1197 32) 56),(R u74 Z2161 74),(R u121 Z3143 121)⟩,⟨Z554,(R u32 Z1501 32),Z2375,Z3491⟩,⟨Z894,Z1712,(R (R Z2565 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u37 Z1973 37),(R Z2853 u120 120)⟩,⟨⟨Z370,Z4146,Z370,Z370⟩,Z1256,Z2222,(R Z3209 u122 122)⟩,⟨(R u79 Z657 79),Z1525,(R Z2408 u15 15),Z3559⟩,⟨Z925,Z1782,(R (R Z2616 u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4056,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2026,(R u57 Z2925 57)⟩,⟨(R u65 Z446 65),Z1353,Z2332,Z3263⟩,⟨(R u79 Z771 79),(R u32 Z1560 32),(R u79 Z2428 79),Z3642⟩,⟨Z967,(R u100 Z1850 100),(R u56 Z2654 56),Z3950⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4090,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨Z512,Z1422,Z2353,Z3351⟩,⟨(R u79 (R u76 Z810 76) 79),(R u32 Z1620 32),(R Z2483 u108 108),Z3746⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4018,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1937 101),Z2806⟩,⟨⟨Z287,Z4128,Z287,Z287⟩,(R u56 (R u32 Z1202 32) 56),Z2188,Z3168⟩,⟨Z558,Z1507,Z2379,Z3500⟩,⟨Z899,(R Z1735 u36 36),(R Z2589 u122 122),Z3865⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4040,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1078 21),(R u101 Z1988 101),(R u56 Z2863 56)⟩,⟨⟨Z400,Z4152,Z400,Z400⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3231⟩,⟨Z674,Z1543,Z2413,Z3603⟩,⟨Z934,(R Z1788 u36 36),Z2639,Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u100 Z2042 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u76 (R u74 Z488 74) 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2339,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨(R u79 Z775 79),(R Z1579 u15 15),Z2439,Z3651⟩,⟨Z971,(R (R u100 Z1866 100) u108 108),(R u60 Z2662 60),Z3954⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4099,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1442 u96 96) u124 124),Z2359,Z3384⟩,⟨Z818,(R (R (R u32 Z1630 32) u64 64) u160 160),(R Z2487 u108 108),Z3752⟩,⟨Z1020,(R u101 Z1895 101),Z2753,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),Z1957,(R u56 Z2814 56)⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1232 u96 96) u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 (R u74 Z605 74) 76),(R u32 Z1513 32),Z2385,Z3506⟩,⟨Z904,(R u100 Z1752 100),Z2594,Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4044,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u56 Z2875 56)⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,Z1293,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z702 74),(R Z1547 u96 96),(R u79 Z2417 79),Z3612⟩,⟨Z944,(R u100 Z1799 100),Z2644,Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),(R u100 Z2050 100),(R u121 Z2938 121)⟩,⟨(R u76 (R u74 Z497 74) 76),Z1381,Z2343,Z3320⟩,⟨Z792,(R u79 Z1596 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨Z982,(R (R u100 Z1870 100) u108 108),(R u100 Z2683 100),Z3960⟩⟩,⟨⟨⟨Z179,Z4114,Z179,Z179⟩,Z1188,Z2112,(R u57 Z3111 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u21 Z1458 21),Z2366,Z3430⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3765⟩,⟨Z1026,(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z2832⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1245 57),(R Z2218 u108 108),Z3198⟩,⟨(R (R Z644 u5 5) u15 15),Z1517,Z2394,Z3522⟩,⟨Z921,Z1757,Z2606,Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1106 85),(R u56 Z2019 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3259⟩,⟨Z721,Z1553,(R u79 Z2424 79),Z3635⟩,⟨Z956,Z1811,(R u56 Z2648 56),Z3944⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,(R Z1154 u151 151),Z2064,(R u121 Z2942 121)⟩,⟨(R u76 (R u74 Z501 74) 76),Z1390,Z2347,Z3325⟩,⟨(R u79 (R u76 Z804 76) 79),(R Z1601 u96 96),Z2471,Z3690⟩,⟨Z989,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3984⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4118,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 Z1193 32),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3129⟩,⟨(R u76 Z547 76),(R u85 Z1487 85),Z2370,Z3470⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2557,Z3810⟩,⟨Z1034,(R u37 Z1908 37),Z2771,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4015,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1040,(R u101 Z1933 101),Z2799⟩,⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1199 32),(R (R Z2164 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R u79 Z555 79),(R u32 Z1503 32),Z2376,Z3495⟩,⟨Z896,Z1729,(R (R Z2567 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R Z2855 u120 120)⟩,⟨⟨Z371,Z4147,Z371,Z371⟩,(R u121 Z1265 121),Z2276,(R Z3210 u122 122)⟩,⟨(R u79 Z660 79),Z1532,Z2409,Z3560⟩,⟨Z927,Z1784,(R (R Z2618 u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u56 Z2027 56),(R u57 Z2926 57)⟩,⟨(R u65 Z449 65),Z1355,Z2333,Z3293⟩,⟨(R u79 Z772 79),(R u32 Z1562 32),Z2429,Z3644⟩,⟨Z968,(R u100 Z1854 100),(R u60 Z2656 60),Z3951⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4091,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨Z528,(R u76 Z1423 76),Z2354,Z3357⟩,⟨(R u79 Z812 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2484 u108 108),Z3747⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1939 101),(R u56 Z2811 56)⟩,⟨⟨Z288,Z4131,Z288,Z288⟩,Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u76 (R u74 Z592 74) 76),Z1510,Z2381,Z3501⟩,⟨Z900,(R u100 Z1749 100),(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u56 Z2865 56)⟩,⟨⟨Z401,Z4153,Z401,Z401⟩,(R u121 Z1280 121),(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z681,Z1544,Z2414,Z3604⟩,⟨Z936,(R u100 Z1796 100),Z2641,Z3911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u100 Z2044 100),(R u121 Z2935 121)⟩,⟨(R u76 (R u74 Z489 74) 76),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2340,Z3317⟩,⟨(R u79 Z776 79),(R u79 Z1591 79),Z2444,Z3661⟩,⟨Z972,(R u100 Z1867 100),(R u60 (R u56 Z2665 56) 60),Z3955⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4100,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u21 Z1449 21),Z2361,Z3424⟩,⟨(R u76 Z821 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2488,Z3755⟩,⟨Z1021,(R u101 Z1896 101),(R u56 Z2764 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),Z1958,(R u56 Z2815 56)⟩,⟨⟨Z333,Z4135,Z333,Z333⟩,Z1235,Z2207,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R u76 Z616 76) u108 108),(R u32 Z1514 32),Z2387,Z3517⟩,⟨Z906,(R u100 Z1753 100),Z2600,Z3872⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4045,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3245⟩,⟨(R u74 Z703 74),(R Z1549 u96 96),(R u79 Z2418 79),Z3613⟩,⟨Z945,(R u100 Z1800 100),Z2645,Z3941⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2052,(R u121 Z2939 121)⟩,⟨(R u76 (R u74 Z498 74) 76),Z1384,Z2344,Z3321⟩,⟨(R u32 Z793 32),Z1597,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z983,(R u37 Z1873 37),(R u100 Z2689 100),Z3981⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4115,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u56 Z1189 56),Z2117,(R u57 Z3112 57)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u21 Z1461 21),Z2367,Z3441⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),Z2541,Z3769⟩,⟨Z1028,Z1905,(R u56 Z2768 56),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1969 37),Z2849⟩,⟨⟨(R u79 Z344 79),Z4141,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1248 57),(R Z2219 u108 108),(R Z3205 u122 122)⟩,⟨(R u79 Z645 79),Z1518,Z2399,Z3524⟩,⟨Z922,Z1758,Z2610,Z3901⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u85 Z1107 85),Z2020,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u74 (R u65 Z434 65) 74),(R Z1336 u122 122),Z2325,Z3260⟩,⟨(R u79 Z751 79),(R u32 Z1554 32),Z2425,Z3637⟩,⟨Z957,Z1817,(R u60 Z2649 60),Z3945⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨(R u74 Z502 74),Z1391,Z2348,Z3326⟩,⟨(R u79 Z805 79),(R u32 Z1608 32),Z2477,Z3694⟩,⟨Z990,(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37),Z3985⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4119,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1194,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u76 Z548 76),(R u85 Z1490 85),Z2371,Z3471⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2560,Z3816⟩,⟨Z1036,(R u37 Z1910 37),Z2778,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4016,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1041,(R u101 Z1934 101),(R Z2802 u120 120)⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,(R u56 (R u32 Z1200 32) 56),Z2170,Z3158⟩,⟨(R u79 Z556 79),(R u32 Z1504 32),Z2377,Z3496⟩,⟨Z897,Z1732,Z2579,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1986 101),(R Z2856 u120 120)⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3211⟩,⟨(R Z669 u69 69),Z1533,Z2411,Z3599⟩,⟨Z929,Z1785,(R (R Z2619 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u56 Z2031 56),(R u57 Z2927 57)⟩,⟨(R u65 Z450 65),Z1358,Z2335,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨(R u79 Z773 79),Z1566,Z2435,Z3645⟩,⟨Z969,(R u100 Z1857 100),(R u60 (R u56 Z2658 56) 60),Z3952⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,(R u85 Z1168 85),(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨Z532,(R u76 Z1428 76),Z2356,Z3359⟩,⟨(R u76 Z814 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2485,Z3749⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),(R u101 Z1940 101),(R u56 Z2812 56)⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 (R u74 Z594 74) 76),(R u32 Z1511 32),Z2382,Z3503⟩,⟨Z901,(R u100 Z1750 100),(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u101 Z1996 101),(R u56 Z2869 56)⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,Z1282,(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z687,Z1545,(R u79 Z2415 79),Z3606⟩,⟨Z941,(R u100 Z1797 100),Z2642,Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2046,(R u121 Z2936 121)⟩,⟨(R u74 Z491 74),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2341,Z3318⟩,⟨Z777,Z1592,Z2450,Z3663⟩,⟨Z979,(R (R u100 Z1868 100) u108 108),(R u100 Z2676 100),Z3956⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4101,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1182,(R u121 Z2106 121),Z3105⟩,⟨(R u76 Z541 76),(R u21 Z1452 21),Z2362,Z3427⟩,⟨Z830,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3756⟩,⟨Z1022,(R u101 Z1898 101),(R u56 Z2765 56),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1959 37),Z2823⟩,⟨⟨(R u79 Z334 79),Z4136,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1239 57),Z2211,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1515 32),Z2388,Z3519⟩,⟨Z908,(R u100 Z1754 100),Z2601,Z3896⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4048,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1104 85),Z2009,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z406,Z4167,Z406,Z406⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3252⟩,⟨(R u74 Z709 74),(R Z1550 u96 96),Z2420,Z3632⟩,⟨Z946,(R u100 Z1801 100),Z2646,Z3942⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨(R u76 (R u74 Z499 74) 76),Z1388,Z2345,Z3322⟩,⟨(R u32 Z797 32),(R u79 Z1598 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z985,(R u37 Z1876 37),(R (R Z2695 u120 120) u124 124),Z3982⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4116,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u56 (R u32 Z1191 32) 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u21 Z1462 21),Z2368,Z3447⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),Z2547,Z3773⟩,⟨Z1032,(R u37 Z1906 37),(R u56 Z2769 56),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u37 Z1970 37),Z2850⟩,⟨⟨(R Z349 u69 69),Z4142,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),(R Z2220 u108 108),(R Z3206 u122 122)⟩,⟨(R u79 Z647 79),Z1519,(R Z2404 u15 15),Z3525⟩,⟨Z923,Z1763,Z2613,Z3902⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4054,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u56 Z2021 56),(R u57 Z2923 57)⟩,⟨(R u74 (R u65 Z437 65) 74),Z1341,Z2329,Z3261⟩,⟨(R u79 Z756 79),(R u32 Z1557 32),(R u79 Z2426 79),Z3639⟩,⟨Z959,(R u100 Z1845 100),Z2651,Z3947⟩⟩,⟨⟨⟨Z147,Z4088,Z147,Z147⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨(R u74 Z504 74),Z1392,Z2349,Z3327⟩,⟨(R u79 Z807 79),(R u32 Z1609 32),Z2481,Z3742⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2719 21) 37),Z3986⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4122,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u56 Z1195 56),(R u74 Z2150 74),(R u121 Z3137 121)⟩,⟨(R u79 Z550 79),Z1496,Z2372,Z3473⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨Z1037,(R u37 Z1911 37),Z2796,Z4007⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
