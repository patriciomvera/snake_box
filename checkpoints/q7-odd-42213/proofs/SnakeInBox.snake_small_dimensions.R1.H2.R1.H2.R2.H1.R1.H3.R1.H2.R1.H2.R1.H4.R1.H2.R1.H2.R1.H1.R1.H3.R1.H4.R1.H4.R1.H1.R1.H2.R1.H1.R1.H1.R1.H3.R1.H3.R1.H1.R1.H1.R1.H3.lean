import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 68723570860085) (lf 69826572574767) (lf 141838207991812)) (node (lf 117110136283269) (lf 7315529805) (lf 8389615707) (lf 117110136283269)) (node (lf 100617059377319) (lf 9076798002144061571222) (lf 3162407) (lf 100617059377319)) (node (lf 132503030833321) (lf 130307766132901) (lf 138549740404776) (lf 132503030833321))) (node (node (lf 13221666949) (lf 4228309039) (lf 1144046262788145326) (lf 13221666949)) (node (lf 118209782145159) (lf 7449862223) (lf 68727664771132) (lf 118209782145159)) (node (lf 468400752277372936) (lf 6241869909) (lf 3211583) (lf 468400752277372936)) (node (lf 29140480991253) (lf 468430992672604198) (lf 139650191573046) (lf 29140480991253))) (node (node (lf 2751537159) (lf 507952) (lf 811059) (lf 2751537159)) (node (lf 990895282450497676) (lf 5839151123) (lf 141304358985967) (lf 990895282450497676)) (node (lf 4094009357) (lf 6376087639) (lf 3260747) (lf 4094009357)) (node (lf 34088551858214) (lf 7584161893) (lf 131955757547606) (lf 34088551858214))) (node (node (lf 14161240211) (lf 56630687883271) (lf 1728691) (lf 14161240211)) (node (lf 125906229469349) (lf 119311307415701) (lf 3195139) (lf 125906229469349)) (node (lf 12819226791) (lf 770140) (lf 3244399) (lf 12819226791)) (node (lf 12416630952) (lf 13429788191944442740780) (lf 12416630952) (lf 12416630952)))) (node (node (node (lf 9798992004) (lf 68723570810925) (lf 13503584177088541343790) (lf 9798992004)) (node (lf 3691175943) (lf 14027432133) (lf 13946306041455445753914) (lf 3691175943)) (node (lf 127005875314855) (lf 1777878) (lf 3309863) (lf 127005875314855)) (node (lf 3557187603) (lf 8707908163813707907236) (lf 116560312827956) (lf 3557187603))) (node (node (lf 4764803079) (lf 69823216672815) (lf 508967238281003056) (lf 4764803079)) (node (lf 180232) (lf 16040714383) (lf 9445872513900345131228) (lf 180232)) (node (lf 8560081976655523119240) (lf 8389369941) (lf 3178821) (lf 8560081976655523119240)) (node (lf 29140413874196) (lf 9076870068535266394310) (lf 1884262) (lf 29140413874196))) (node (node (lf 13758734477) (lf 55531042021381) (lf 2007267) (lf 13758734477)) (node (lf 1351717) (lf 14295916691) (lf 140203773386943) (lf 1351717)) (node (lf 12684992677) (lf 8523604047) (lf 3342675) (lf 12684992677)) (node (lf 105015777091751) (lf 132506789404901) (lf 138553766936676) (lf 105015777091751))) (node (node (lf 5704425491) (lf 118211393151111) (lf 16980549813) (lf 5704425491)) (node (lf 125906229436549) (lf 9003002017000365523092) (lf 3293443) (lf 125906229436549)) (node (lf 1450033) (lf 6913040483) (lf 3252619) (lf 1450033)) (node (lf 8254890043) (lf 139104396091597) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 4630585349) (lf 16980091067) (lf 132507192058031) (lf 4630585349)) (node (lf 47832446984199) (lf 13758931085) (lf 17114816731) (lf 47832446984199)) (node (lf 1035923583082487942) (lf 8255152219) (lf 3244331) (lf 1035923583082487942)) (node (lf 12282405043) (lf 1892455) (lf 139650057355316) (lf 12282405043))) (node (node (lf 10134560903) (lf 17114325179) (lf 9445818464107210014896) (lf 10134560903)) (node (lf 1532059) (lf 7583965261) (lf 9335178535360133824700) (lf 1532059)) (node (lf 1433773) (lf 139103053766869) (lf 3342661) (lf 1433773)) (node (lf 6936804533563976614036) (lf 9076870068535266164902) (lf 117661971955796) (lf 6936804533563976614036))) (node (node (lf 43981404733448) (lf 125908377247941) (lf 2023651) (lf 43981404733448)) (node (lf 55528088969221) (lf 981902380739747986) (lf 9445881521099197104318) (lf 55528088969221)) (node (lf 1433647) (lf 14967070935) (lf 3293535) (lf 1433647)) (node (lf 7010591510958326464662) (lf 1941613) (lf 139653412798566) (lf 7010591510958326464662))) (node (node (lf 46732801122309) (lf 126457663250566) (lf 17114783975) (lf 46732801122309)) (node (lf 30239321546759) (lf 47834326425623) (lf 3326223) (lf 30239321546759)) (node (lf 3288703017) (lf 59930162520133) (lf 3342715) (lf 3288703017)) (node (lf 16845873339) (lf 139104127590573) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 2508919334607006007301) (lf 16980091053) (lf 140203773452463) (lf 2508919334607006007301)) (node (lf 118209782145171) (lf 6376005711) (lf 2072701) (lf 118209782145171)) (node (lf 26940786647049) (lf 14698569883) (lf 3309875) (lf 26940786647049)) (node (lf 12282388627) (lf 56631493189671) (lf 125356540198966) (lf 12282388627))) (node (node (lf 13356032135) (lf 17114325167) (lf 1007715) (lf 13356032135)) (node (lf 14698373275) (lf 5839167571) (lf 69827176546398) (lf 14698373275)) (node (lf 3288703013) (lf 14832804045) (lf 3342663) (lf 3288703013)) (node (lf 9002857884217955877012) (lf 57731273498665) (lf 138552693194836) (lf 9002857884217955877012))) (node (node (lf 10134659219) (lf 116561924366468) (lf 2056403) (lf 10134659219)) (node (lf 10773348927599370608644) (lf 50583239802900) (lf 17249059056) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 17114587351) (lf 3260781) (lf 4228243495)) (node (lf 9076653869361651826838) (lf 68727060930637) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 117110136283283) (lf 1794255) (lf 16577781943) (lf 117110136283283)) (node (lf 56628540137479) (lf 47834259308566) (lf 3244315) (lf 56628540137479)) (node (lf 7583703081) (lf 486445941139456068) (lf 116559507521576) (lf 7583703081)) (node (lf 9224227824150620029082) (lf 1135039063399170220) (lf 9224227824150620029082) (lf 9224227824150620029082))))) (node (node (node (node (lf 1106053) (lf 4094074925) (lf 69826438291535) (lf 1106053)) (node (lf 1237015) (lf 6241755205) (lf 8389615675) (lf 1237015)) (node (lf 96218610196615) (lf 9076770979996205891734) (lf 3211559) (lf 96218610196615)) (node (lf 1466419) (lf 130307497435301) (lf 139649252048936) (lf 1466419))) (node (node (lf 13221798021) (lf 8523341879) (lf 1974385) (lf 13221798021)) (node (lf 1543675913) (lf 16040714439) (lf 68726725247036) (lf 1543675913)) (node (lf 468400752277356552) (lf 8389369947) (lf 3277119) (lf 468400752277356552)) (node (lf 33538661720085) (lf 131407277777063) (lf 1736788) (lf 33538661720085))) (node (node (lf 73733) (lf 491568) (lf 679987) (lf 73733)) (node (lf 1564827) (lf 12470404365078758055954) (lf 141304358953199) (lf 1564827)) (node (lf 7315365933) (lf 8523604059) (lf 3293515) (lf 7315365933)) (node (lf 34088551858198) (lf 62129454227497) (lf 138552827412566) (lf 34088551858198))) (node (node (lf 7748434236364146507923) (lf 1468220762757849094) (lf 9224480056518695862450) (lf 7748434236364146507923)) (node (lf 125905424130181) (lf 9003002018649834406084) (lf 3227907) (lf 125905424130181)) (node (lf 16040452263) (lf 770128) (lf 3285391) (lf 16040452263)) (node (lf 12416614568) (lf 139104396091621) (lf 12416614568) (lf 12416614568)))) (node (node (node (lf 1089541) (lf 11658900734477227950124) (lf 13503584176538181550126) (lf 1089541)) (node (lf 5838659591) (lf 14832771277) (lf 17114833147) (lf 5838659591)) (node (lf 100617059360903) (lf 1777876) (lf 3326247) (lf 100617059360903)) (node (lf 3959873587) (lf 9003056068993060733092) (lf 125356405981236) (lf 3959873587))) (node (node (lf 2617434119) (lf 11732696719070832541742) (lf 508967238012370992) (lf 2617434119)) (node (lf 163848) (lf 1712209) (lf 9445872513900345131196) (lf 163848)) (node (lf 8560118009301034123400) (lf 8389369933) (lf 3195205) (lf 8560118009301034123400)) (node (lf 32988905898004) (lf 9076870068535266394278) (lf 1966192) (lf 32988905898004))) (node (node (lf 1216014783430647814) (lf 1459221260487196741) (lf 2007251) (lf 1216014783430647814)) (node (lf 29140078370853) (lf 14698602707) (lf 9445881521099734106334) (lf 29140078370853)) (node (lf 15906218149) (lf 69825364451415) (lf 3178845) (lf 15906218149)) (node (lf 101717107859607) (lf 128108608659625) (lf 139653278580836) (lf 101717107859607))) (node (node (lf 3556941829) (lf 127007486173319) (lf 16443547861) (lf 3556941829)) (node (lf 1026919682631049348) (lf 9003002018649834291348) (lf 3318163) (lf 1026919682631049348)) (node (lf 3288719401) (lf 15504023779) (lf 3187075) (lf 3288719401)) (node (lf 4228341811) (lf 139104396091565) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 1409392645) (lf 12685058221) (lf 140203907735759) (lf 1409392645)) (node (lf 10256777044238822162438) (lf 15906611405) (lf 17114816699) (lf 10256777044238822162438)) (node (lf 1384489) (lf 6376087635) (lf 3309867) (lf 1384489)) (node (lf 12550840499) (lf 61029942616135) (lf 1490998) (lf 12550840499))) (node (node (lf 11208351879) (lf 12819292335) (lf 8892402629997261095088) (lf 11208351879)) (node (lf 1794203) (lf 663629) (lf 9445872510601273245884) (lf 1794203)) (node (lf 1532079) (lf 14832853205) (lf 3211591) (lf 1532079)) (node (lf 9002857885867424759972) (lf 9076870067985174806694) (lf 125358553464916) (lf 9002857885867424759972))) (node (node (lf 1204243) (lf 117111747289221) (lf 2023635) (lf 1204243)) (node (lf 55528894341157) (lf 1744981) (lf 9445881518900173848766) (lf 55528894341157)) (node (lf 3288719399) (lf 17114587355) (lf 3318163) (lf 3288719399)) (node (lf 9076653869361651925158) (lf 68727060930661) (lf 138554572243056) (lf 9076653869361651925158))) (node (node (lf 10182981059645083369476) (lf 181425459019852) (lf 17114783959) (lf 10182981059645083369476)) (node (lf 56628540153895) (lf 52232641372183) (lf 3178773) (lf 56628540153895)) (node (lf 401453) (lf 59930162520101) (lf 98967321215016) (lf 401453)) (node (lf 16845889723) (lf 130307497500845) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 10000343173) (lf 1564735) (lf 131407143362735) (lf 10000343173)) (node (lf 12282159239) (lf 7449747535) (lf 68727731888189) (lf 12282159239)) (node (lf 216195324652584968) (lf 16846119067) (lf 3178813) (lf 216195324652584968)) (node (lf 12550824083) (lf 61029808136231) (lf 126456051843126) (lf 12550824083))) (node (node (lf 7305658333200028598407) (lf 4228358193) (lf 1007699) (lf 7305658333200028598407)) (node (lf 1269909) (lf 6107603027) (lf 69827176546366) (lf 1269909)) (node (lf 4094042157) (lf 16980353237) (lf 3162443) (lf 4094042157)) (node (lf 9002857885867424645268) (lf 7584161895) (lf 139652204838996) (lf 9002857885867424645268))) (node (node (lf 14161191059) (lf 125358017388676) (lf 2056371) (lf 14161191059)) (node (lf 99517413531813) (lf 46734747664404) (lf 17249042672) (lf 99517413531813)) (node (lf 7449468967) (lf 17114587343) (lf 3309933) (lf 7449468967)) (node (lf 9076653868811560468630) (lf 68727060930605) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 12147925125) (lf 14631420108) (lf 16577650871) (lf 12147925125)) (node (lf 10846928735012546469894) (lf 51682885550102) (lf 3178789) (lf 10846928735012546469894)) (node (lf 7583703081) (lf 486445941139456036) (lf 117659019165736) (lf 7583703081)) (node (lf 1548349) (lf 1957999) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 8389107765) (lf 69826438291503) (lf 1204357)) (node (lf 3691175955) (lf 7315497029) (lf 8523833435) (lf 3691175955)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 3227943) (lf 127005338443943)) (node (lf 3691421747) (lf 9003074085041039229124) (lf 100067638165556) (lf 3691421747))) (node (node (lf 1543577607) (lf 8523341871) (lf 62129722499121) (lf 1543577607)) (node (lf 180244) (lf 13893165199) (lf 139105067180253) (lf 180244)) (node (lf 6789194545579406164104) (lf 68725718605909) (lf 3326271) (lf 6789194545579406164104)) (node (lf 32988906012708) (lf 128108608413863) (lf 1753174) (lf 32988906012708))) (node (node (lf 2751537157) (lf 1613893) (lf 67076786634802) (lf 2751537157)) (node (lf 1564823) (lf 14430150867) (lf 140204578824415) (lf 1564823)) (node (lf 12685025453) (lf 6376054863) (lf 3342667) (lf 12685025453)) (node (lf 30239925518358) (lf 7047258153) (lf 139652339056726) (lf 30239925518358))) (node (node (lf 1220629) (lf 1468229558850871302) (lf 16980549861) (lf 1220629)) (node (lf 99517413499013) (lf 8117540287063797563540) (lf 3252619) (lf 99517413499013)) (node (lf 16040583343) (lf 753744) (lf 3309935) (lf 16040583343)) (node (lf 4228358203) (lf 132507057823949) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1409359877) (lf 12685107381) (lf 140203907735783) (lf 1409359877)) (node (lf 5838921751) (lf 14832738501) (lf 16980599003) (lf 5838921751)) (node (lf 127005875364007) (lf 6376104027) (lf 3162411) (lf 127005875364007)) (node (lf 3691405331) (lf 9003074083391570215076) (lf 126455917625396) (lf 3691405331))) (node (node (lf 4764917767) (lf 12819325111) (lf 508966138500743216) (lf 4764917767)) (node (lf 155037179535378) (lf 7583965263) (lf 9445872513900345000124) (lf 155037179535378)) (node (lf 385069) (lf 68725718556749) (lf 3227973) (lf 385069)) (node (lf 103916265447589) (lf 8781695141208057757862) (lf 2064508) (lf 103916265447589))) (node (node (lf 11745222791) (lf 1459212463857246212) (lf 2007219) (lf 11745222791)) (node (lf 55528357437477) (lf 14430134419) (lf 9445881521099734106302) (lf 55528357437477)) (node (lf 15906349229) (lf 12913288357382577635406) (lf 3277149) (lf 15906349229)) (node (lf 100617327796375) (lf 132506789404841) (lf 131956831289446) (lf 100617327796375))) (node (node (lf 5704425477) (lf 127008023044231) (lf 16443547829) (lf 5704425477)) (node (lf 1368103) (lf 1761367) (lf 3326211) (lf 1368103)) (node (lf 401455) (lf 15436906723) (lf 3219847) (lf 401455)) (node (lf 4501284810151336230938) (lf 132507057627309) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 2483200005) (lf 139100905971885) (lf 140203907735727) (lf 2483200005)) (node (lf 12282159251) (lf 1695823) (lf 16846119099) (lf 12282159251)) (node (lf 26940786663461) (lf 8255168603) (lf 3326251) (lf 26940786663461)) (node (lf 12148170899) (lf 61029808365639) (lf 116560447045686) (lf 12148170899))) (node (node (lf 13355835527) (lf 140200551833775) (lf 9445818464107209818288) (lf 13355835527)) (node (lf 12550627475) (lf 925777) (lf 2089087) (lf 12550627475)) (node (lf 12483674284) (lf 16980353243) (lf 3227975) (lf 12483674284)) (node (lf 9002857885867424759956) (lf 1908841) (lf 126458065109076) (lf 9002857885867424759956))) (node (node (lf 1543675923) (lf 125907840311429) (lf 2023603) (lf 1543675923)) (node (lf 55528894275589) (lf 51132995510293) (lf 9408965512754617893054) (lf 55528894275589)) (node (lf 4228259887) (lf 140202699579599) (lf 3178861) (lf 4228259887)) (node (lf 9076653869361651925142) (lf 62129722662989) (lf 139654083887216) (lf 9076653869361651925142))) (node (node (lf 12147925139) (lf 1695949) (lf 17114783927) (lf 12147925139)) (node (lf 56627600613383) (lf 51682885648454) (lf 3277079) (lf 56627600613383)) (node (lf 7583703085) (lf 55531981545509) (lf 100066832859176) (lf 7583703085)) (node (lf 12550824091) (lf 139104127393965) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 11074084997) (lf 4228341815) (lf 140203773255855) (lf 11074084997)) (node (lf 14429642887) (lf 6375989319) (lf 68727664902236) (lf 14429642887)) (node (lf 468400752277372964) (lf 9224371956933029675162) (lf 3277117) (lf 468400752277372964)) (node (lf 837769598330101906) (lf 495453140528414790) (lf 131953610063926) (lf 837769598330101906))) (node (node (lf 1122313) (lf 4161241136) (lf 1007667) (lf 1122313)) (node (lf 1548443) (lf 5704933395) (lf 69827176415294) (lf 1548443)) (node (lf 7315267629) (lf 16980353229) (lf 3195211) (lf 7315267629)) (node (lf 1499191) (lf 62129454243881) (lf 125358687682646) (lf 1499191))) (node (node (lf 14161207443) (lf 1630279) (lf 1859795) (lf 14161207443)) (node (lf 125905692598437) (lf 50583239688212) (lf 3162371) (lf 125905692598437)) (node (lf 7449600047) (lf 6376104017) (lf 3342701) (lf 7449600047)) (node (lf 101717107974313) (lf 13429734148748914294828) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 14295408773) (lf 5436448837) (lf 2056315) (lf 14295408773)) (node (lf 10847144907794660253702) (lf 9076798002144061571270) (lf 3227941) (lf 10847144907794660253702)) (node (lf 925745) (lf 468429893160960036) (lf 125355600674856) (lf 925745)) (node (lf 4094124085) (lf 69826572574823) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 1204359) (lf 8389107757) (lf 13503521126143398363182) (lf 1204359)) (node (lf 5838659603) (lf 7315628109) (lf 8523833403) (lf 5838659603)) (node (lf 100616656707719) (lf 9076798001593970114710) (lf 3260711) (lf 100616656707719)) (node (lf 3959857203) (lf 9003074085041039229092) (lf 1474612) (lf 3959857203))) (node (node (lf 2617319431) (lf 69823216705591) (lf 508967238281003088) (lf 2617319431)) (node (lf 1476558856) (lf 16040845519) (lf 139105067180221) (lf 1476558856)) (node (lf 8560118009301034123428) (lf 6241820749) (lf 3350935) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 131407143297191) (lf 1867876) (lf 32988906012692))) (node (node (lf 335881) (lf 55531042086981) (lf 2056437) (lf 335881)) (node (lf 999903581216882830) (lf 14698586323) (lf 140204578824383) (lf 999903581216882830)) (node (lf 15906250925) (lf 8523604055) (lf 3277139) (lf 15906250925)) (node (lf 34088551759894) (lf 7584161833) (lf 131956697071716) (lf 34088551759894))) (node (node (lf 3556941843) (lf 127008023109831) (lf 16980549845) (lf 3556941843)) (node (lf 125906229502117) (lf 9003002018649834406036) (lf 3260675) (lf 125906229502117)) (node (lf 8781505959783715618958) (lf 1859683) (lf 3342703) (lf 8781505959783715618958)) (node (lf 4094124083) (lf 132507057823917) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 132507192058063) (lf 2483101701)) (node (lf 47832446984211) (lf 15906480325) (lf 16980598971) (lf 47832446984211)) (node (lf 127005875298439) (lf 6241869907) (lf 3195179) (lf 127005875298439)) (node (lf 11289668611578937106450) (lf 9003074085041038983332) (lf 131953475846196) (lf 11289668611578937106450))) (node (node (lf 4765048839) (lf 140200551866551) (lf 141303419363565) (lf 4765048839)) (node (lf 1269907) (lf 663631) (lf 9445872513899808129212) (lf 1269907)) (node (lf 163831125229612) (lf 12839492372788973043788) (lf 3293509) (lf 163831125229612)) (node (lf 101716973625493) (lf 9076843046387410583718) (lf 2080894) (lf 101716973625493))) (node (node (lf 5436219401) (lf 1459221259950268420) (lf 2056439) (lf 5436219401)) (node (lf 55528894308389) (lf 14698569875) (lf 9445881521099733975230) (lf 55528894308389)) (node (lf 8707709976289488437388) (lf 140202699612375) (lf 3211615) (lf 8707709976289488437388)) (node (lf 105015642742935) (lf 132506789388457) (lf 138553901154406) (lf 105015642742935))) (node (node (lf 5704687637) (lf 117661570228358) (lf 16443416757) (lf 5704687637)) (node (lf 30239724216359) (lf 52232641470535) (lf 3350935) (lf 30239724216359)) (node (lf 7583703087) (lf 1876069) (lf 3309947) (lf 7583703087)) (node (lf 12819341499) (lf 139104127590605) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 4630683653) (lf 16980091061) (lf 140203773452495) (lf 4630683653)) (node (lf 14429642899) (lf 5436465223) (lf 1144052860663316666) (lf 14429642899)) (node (lf 22542605918217) (lf 16846135515) (lf 3227955) (lf 22542605918217)) (node (lf 12550856883) (lf 61029808365607) (lf 117659958689846) (lf 12550856883))) (node (node (lf 13355901063) (lf 17114325175) (lf 9445818463007429755056) (lf 13355901063)) (node (lf 14698111123) (lf 1728595) (lf 69826438225983) (lf 14698111123)) (node (lf 1417261) (lf 139103053717709) (lf 3293511) (lf 1417261)) (node (lf 9002839869819446395028) (lf 7047274597) (lf 131955623329876) (lf 9002839869819446395028))) (node (node (lf 5570224147) (lf 125908377182341) (lf 2056419) (lf 5570224147)) (node (lf 10773348923201055662084) (lf 50583239802948) (lf 141304359002353) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 14967038159) (lf 3244397) (lf 7449485359)) (node (lf 9076626847213796245654) (lf 62129722662957) (lf 139654889193596) (lf 9076626847213796245654))) (node (node (lf 14295408787) (lf 1794253) (lf 16577781975) (lf 14295408787)) (node (lf 56628540203047) (lf 51682885648406) (lf 3293463) (lf 56628540203047)) (node (lf 401449) (lf 59930162274341) (lf 1376296) (lf 401449)) (node (lf 16845856923) (lf 1080994217999302828) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 11074183301) (lf 8523341883) (lf 1080995317645164718) (lf 11074183301)) (node (lf 14429905047) (lf 7449731143) (lf 68727664902204) (lf 14429905047)) (node (lf 468396903785332744) (lf 1810525) (lf 3326269) (lf 468396903785332744)) (node (lf 1482805) (lf 495453140528414758) (lf 138550679928886) (lf 1482805))) (node (node (lf 73735) (lf 507964) (lf 811091) (lf 73735)) (node (lf 1810587) (lf 6107619411) (lf 69826371108926) (lf 1810587)) (node (lf 4094009381) (lf 1826911) (lf 3244363) (lf 4094009381)) (node (lf 34638307581975) (lf 7047274537) (lf 126458199326806) (lf 34638307581975))) (node (node (lf 12013756563) (lf 56630687948871) (lf 1859763) (lf 12013756563)) (node (lf 99517145063557) (lf 117112149942421) (lf 3187075) (lf 99517145063557)) (node (lf 12819243183) (lf 6308986960) (lf 3211631) (lf 12819243183)) (node (lf 12416630964) (lf 13429788193594314162220) (lf 12416630964) (lf 12416630964))) (node (node (lf 14295670933) (lf 6241787981) (lf 8523849851) (lf 14295670933)) (node (lf 10847144912193109417990) (lf 8191327264458147414166) (lf 3326245) (lf 10847144912193109417990)) (node (lf 132503030849705) (lf 486445941139210276) (lf 131952670539816) (lf 132503030849705)) (node (lf 8389107771) (lf 69826572574799) (lf 8389107771) (lf 8389107771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x176612f834505e9 0x7460e8845503b1 0x6ea0ecc06f0149 0x84c0d8c1b1089a) (w 0x7520ddc07b01ca 0x11fc25e45db8322 0x177e15c82f68bbb 0x178624e843b05ad)) (q (w 0x12ba2f1c43b0979 0x69a257c4b3088e 0x17960c284b380de 0x179e148828d0181) (w 0xe261c48449071d 0xe3e22a845f0755 0xfda2f4c08d0149 0xa3c0dc80e101b6))) (q (q (w 0x70a2f5c46105be 0x110c17b45ed887a 0xbac22582e48bdf 0xbae22c82e685cb) (w 0x70a2f8c4670952 0x122c25445f3830a 0xae416c45f588ce 0x17e623983008bef)) (q (w 0xc122fdc47f0941 0x141a17fc2ff08a6 0xda41ce43058ac6 0x141e2b6853c88a7) (w 0x12b22acc5630ab1 0x8e409a45fd8916 0x18061dd842a8bff 0x180e23a823703a9)))) (q (q (q (w 0x6a2302c47f0971 0x10ec25c4607830a 0x182e23f84ba8c13 0x12f2306c48b0955) (w 0xf44258460f8446 0xf8c2574611863e 0x13ae27584f68c27 0x13de23484670b11)) (q (w 0x9cc28985530a85 0x105409a4615825e 0x1e40ca81b48c2f 0xc7c0fd84ac8c33) (w 0x4bc27785148c37 0x187623a81d48a2b 0xdf230fc2b905b5 0x11a425646218882))) (q (q (w 0x119c1734623842e 0xfa425746258676 0x88c1204627867a 0x18ae05780628c53) (w 0x85c0da462d8332 0x119c03f81910c5f 0x8be11781348c63 0x12ba319c36906f9)) (q (w 0x121425e463587a2 0x18e6246831c8c6f 0x12a2289c513025d 0x2dc18e463b889a) (w 0x60421b40b7859e 0x178c17b42cf87d6 0x18fe23d81d68c7b 0x18be0c884690c5d))))) (q (q (q (q (w 0x118a320c2230381 0x141c2af4643892a 0x894203864584e6 0x192621e860e8c8f) (w 0x138a325c48b0995 0x4288864d8ad2 0xe2c0a583f88c9f 0x85409a4651870a)) (q (w 0x193429f4653841e 0x1352326c2730002 0x6140d2465588b6 0x19662b4853e8caf) (w 0xc7232dc34705e9 0xe1a32ec0b3066a 0x6140e0465f87de 0x84410c81348cc3))) (q (q (w 0x13b627784ec8423 0xde2277c19500c5 0x4d2331c2d7087e 0x6dc0da822d0292) (w 0x118a0a4c1910bb6 0x33c08e4665832e 0x19a60cb81348ccf 0x1272335c07b0c5d)) (q (w 0x88c330466d88fe 0x19c624684628cdf 0xbea339c4930269 0xf6c24f4675811a) (w 0x19e615a83628cef 0x233dc2ab06c9 0x16aa271c4e509c6 0x2a2272c5a707a6)))) (q (q (q (w 0xb2c321467d808e 0x19fe10284a08c87 0x292340c5150acd 0x19a40ea46838106) (w 0x6440d94669821a 0x1a1e08281348d0b 0x4ba344c06f0c0d 0x10f40d3464f8c9e)) (q (w 0x19fe33f82050d17 0x1444097468d80de 0x15dc08485928a23 0x1a4621c83788d1f) (w 0x4d229fc53f04e5 0x1282349c213041a 0x1a5e16b86958876 0x12441a980b30639))) (q (q (w 0x1a661f983868167 0x67234dc06f0351 0xfc41c3405f80be 0x1a7621e84bc833b) (w 0x137626f84dd0001 0x2a226fc08305f5 0x122c266469f8112 0x1a8e0c281c48d43)) (q (w 0x1a9617c84430389 0x1272353c2570715 0x8dc26a46a987a6 0x1ab603580aa8d57) (w 0x292357c33f0601 0x1dc31546b180ce 0x1ace11884d48c57 0x7de0fb81f508c5)))))) (q (q (q (q (q (w 0xd3413985070a9d 0x153e24986b28a0f 0x10a2359c1770485 0x11041bd46b587a2) (w 0x10fc1ce46b78352 0xff425c46b985f2 0x1af620c81348d77 0x11ec04c82cd0605)) (q (w 0x1afe1b4839e8607 0x75a295c56d0a55 0x1082360c0370072 0x101430a46c38546) (w 0xdac1d544058806 0x1b1e1e9849e8d8b 0x12e2364c10d03a5 0x2c40fc46cb87f6))) (q (q (w 0x1b361df85a88163 0x1812367c3e30955 0x13b400046d187fa 0xf1c1e285c689db) (w 0x8be11a822e8da7 0x1b5623680e9036d 0x75a36bc16303a5 0x5860c885db02c2)) (q (w 0x1b66227848f026a 0x10a22edc4790bb5 0x7c423146db87fa 0x1b7e1b483a08dbb) (w 0xea20a4c1610291 0x1054339416186d6 0x14b2370c4d3099e 0x93c32cc2730cb2)))) (q (q (q (w 0x1b961e385aa8dc7 0x133a373c4570719 0x1ba633981350462 0x1346268844f09a5) (w 0x197a02fc1f500bd 0x11940ce41f588ca 0x134e23586a6833b 0x232fc4790cd1)) (q (w 0x138400044e989d2 0x6273800089c3 0x4ba273c50d025d 0x145c0c7412f8a1e) (w 0x63e28c818e8a1b 0x9ca287c53b04e5 0x150413945178a7a 0x14ee2a182728a33))) (q (q (w 0xb0a139c54504e5 0x1524161453d8a8e 0x15062b884888587 0x1402244c56f0911) (w 0x15ac27345018ad6 0x143e2b5850e89cf 0x4ba270c56d09c1 0x15b428b412f8ada)) (q (w 0x13f62b484fc8a2f 0x14b2282c5690a09 0x15a429a452d8ad2 0x14362b4850c8a6b) (w 0x1462000c5630001 0x154c29745198ac6 0x14de2a985368a5f 0x13a22a1c5530aa1))))) (q (q (q (q (w 0x154c29d44e98aa6 0x149629385248a77 0x13fa278c52709e1 0x149c28544ff8a4e) (w 0x147e293851e8a17 0x17aa293c65f03a1 0x11040d445458896 0x152606786b68a8f)) (q (w 0x154606786210349 0x193a2a9c3c50b4d 0xeba2b1c189030e 0x15ae084856988f2) (w 0xfdc2b6c14d0959 0xb94147845907ef 0x15be2f8846705ce 0x9022b8c185034d))) (q (q (w 0x37c0db45eb82fa 0x162a2f8c4690322 0x169a2c5c58f0782 0xf042db46218782) (w 0xfdc254465f8b66 0x48a1fbc2e3051e 0x33c0d24669808e 0x7e00f81b28d4f)) (q (w 0x1ade1bd84390939 0x1bae15e82bb0c99 0x1282376c2b106c9 0x122c267468b8d16) (w 0x1bc61fd84288ddf 0x82a379c0ed0239 0x138a37ac4e70a36 0xd0c31b46f7810a)))) (q (q (q (w 0xab415882728c6f 0x1bee03a80088df3 0x24a37ec0f30d7d 0x10b227ac00109ea) (w 0x8aa308c3650c22 0x2c237fc12f0a42 0x6fc09047018326 0x1bd2381c0470152)) (q (w 0x5e41214705819a 0xd44165865c8e0f 0x25c031465d891a 0x1d40578195059a) (w 0x1a401584f4815f 0x2ac054812100da 0x14ec2ad83e08e13 0x3c437582d68e17))) (q (q (w 0x48c09080d106ee 0x1a404484ec8e1b 0x1c3e05580a900da 0x1c4604280690149) (w 0x1c3c022804109d9 0x6340e147138e22 0xb5a38bc0850e2b 0xd0c1b047198642)) (q (w 0xd64377471b8642 0x1c7e23986ee8e3b 0xd94216831f0c69 0x1c8e22181c28e43) (w 0x11a424582b50c21 0xad43904725878e 0xf1c211872509b2 0x1c9619386ec8e43))))))) (q (q (q (q (q (q (w 0xde41bd80d10499 0x143c2a5832e8e4f 0x1cae19f84bc8e53 0xb9a396c33b0961) (w 0x1cbe234833b00fe 0x1c82398c2930959 0x10f40e04721842e 0x1cd618582fe8e67)) (q (w 0x1bda390c1790e41 0x1cde0e286f78112 0x1be239cc32906c9 0xd9424081e90a2a) (w 0x1ada39dc4a3093a 0x144a35bc3d30652 0x47422280ef0316 0xb5c274837706e2))) (q (q (w 0xaec18a80450082 0xd9415686f90e1a 0xdc61eb872506c2 0x9cc21582a106c5) (w 0x1964393470d8df2 0xd9232cc4390902 0xda407f473d856a 0x33408e873f86f6)) (q (w 0x82c020812d07ae 0x1c34285851f0e12 0x1c940cf873d0642 0x13441b886f087af) (w 0x175c38683590642 0xf5c11187110e26 0x904392821b03ca 0x1cea1b8c5c90486)))) (q (q (q (w 0x334214824102ba 0xf5e19486b707a6 0xdc61b883290e79 0x145439d83230e19) (w 0x7fc10382b102ba 0x90c120842d0852 0xdc42dc85b307a6 0x1c84211817909b6)) (q (w 0x1141264371878e 0x177228fc12306fe 0x16ce205851503ca 0x16cc35bc15d0481) (w 0x1c9c1b4851f019a 0x143c28b85290abe 0x1274191835d0e1a 0xab415886590d8e))) (q (q (w 0x16ce1e9842d0852 0x128232cc18b0889 0x11cc26a46f18906 0x16b42d985a68e1b) (w 0x1c841b882d302f2 0xf5c2d94371878e 0xdc42de85c302f6 0x12ea0bdc721078e)) (q (w 0x12fa1b8c15502ae 0x7821ebc15502ae 0x16ce0d881b90322 0x104054802b023d) (w 0x143c2aa83de8e27 0x1c8609e82810a1f 0xdc2287c13d0a1d 0x1c9e0aa81530e66))))) (q (q (q (q (w 0xf7a399c01706fd 0x13b4298473b827a 0x1ca39ec017049a 0x192a039c4dd09e6) (w 0x11dc20684f389ae 0x1d062ce859b0b42 0x1c7a3a1c2370ddd 0x1434288471f89ae)) (q (w 0x11041d041eb83d6 0x28404c80088a1b 0x5540a981c68e8b 0x1d2609d84a28e8f) (w 0x167a3a5c1ff0de1 0xb41d047418e82 0x55c0a986be8e9b 0x11403680aa8e9f))) (q (q (w 0x1d4e1b4837a8ea3 0xb6416e82470dd5 0xa74150839c8eab 0x1d36015874c8eaf) (w 0x175a126c27d0499 0xda41bc475986b2 0x1cce06887328eb7 0xa0e141828706fd)) (q (w 0x138c2a68069065d 0x76a3aec53f0a32 0x1d8623d875f813e 0x12b23b1c2170b65) (w 0x143a3b2c1b908b6 0x14542ae4767850e 0x121c25e473b8e76 0x1d923b5c21f0ed3)))) (q (q (q (w 0xda43a6476588d2 0x1dbe16282e88edb 0x1d062d083590e81 0x16ba3b8c48b0b5d) (w 0x135c38e477386b2 0xa6c25c471d88e6 0x8fa3bac34906c6 0x1540394777843e)) (q (w 0x1dee01180088ef3 0x223bec07b0011 0x10434f477f80f2 0x1a402b82d88d3f) (w 0x1d2609e874880af 0x14843c0c7750455 0x9040f28615025e 0x103426d47838486))) (q (q (w 0x4823c2c4cf09aa 0x1e0c3c3c159008e 0x126c12182070482 0x1e0e121832b0646) (w 0x50c08e87130e7d 0x148c0978305019a 0x79437a43058a42 0x14c2291c2410486)) (q (w 0x1d4c28f80ff0a16 0x50c08e82830e26 0x147e1218523019a 0x34606880450245) (w 0x1e0c28f87870481 0x45c0e2451f833e 0x904381851e822f 0x140c3c085168a3f)))))) (q (q (q (q (q (w 0xdec21c871301fe 0x3340a1811d0ea6 0xca40f283050dea 0x3fe0cf8321064e) (w 0x135c2e6810f0ef9 0x11a424585b3095a 0x20c0ed85af0b5a 0x6440298069014a)) (q (w 0x3243a084dd08f6 0x47435f851b0082 0x8940ac820b0e12 0x67c07f812d02ba) (w 0x86c0fd831f0226 0x344121824103ca 0x5ec0bb851f0652 0x6fc16a80a480a7))) (q (q (w 0x3340a1811d06fe 0x1a7c000851d0416 0x147c19480530e22 0x90c12081e501a2) (w 0x1de2000c177033e 0x48405480ab0056 0xb1403f82e880a7 0x5ee10d84bc81ff)) (q (w 0x67c068804700a5 0xa04331405382ee 0xddc24e41bf84fa 0x1bac29f82d7062a) (w 0x48402b802b09c6 0x1d4402380a90246 0x56438240578532 0x904091812103ca)))) (q (q (q (w 0x6fc02b80470486 0x5dc0cf836506c2 0x12f2000c0530002 0x121c25d40538692) (w 0x8541f5860c80af 0x27400441bf88d2 0xc5626b85fc860b 0x1782000c0010b4d)) (q (w 0x101a28bc27d0502 0xca41b0451b8ace 0x16942a980008a3f 0x148e0ff87768003) (w 0x198e0b581710a25 0x90235fc07f0ec5 0x4341d54705844a 0xd6c13d47098822))) (q (q (w 0x1c4e22b84d48e23 0x135c0df822f099d 0xb1418341bf8916 0x1d063b586148e7f) (w 0x4d23b1c2bb05ad 0x19240e14777845a 0x1df62b284068c93 0xee437e829f0741)) (q (w 0x98a3c0c0f306d2 0xa641b047838a72 0x1e2611c86e08f0f 0x1e2e1a483430a75) (w 0x14fe1a483430a7d 0x1c621a6c30d0699 0xd5c13d42bb8576 0x1e3615983648e33))))) (q (q (q (q (w 0x90a3c7c4810939 0x88c3244791840e 0x7e00f81b48c93 0x223c9c165083d) (w 0xcdc2fa4795859a 0x8cc364479787d2 0x1fc34981b48d93 0x1d1e3a382408f33)) (q (w 0x9023cdc07f0371 0xa3c12d474f8e9e 0x1d5e3ab83628f3b 0x156a3cfc02f04c5) (w 0xf742adc24f0a5e 0x1e1e3c383648f43 0x7023d1c03d0251 0x71207bc22101ee))) (q (q (w 0x144427486f701f2 0xa5c1ce47a58a26 0x1d5e3ab829b8536 0xbf23d3c1730485) (w 0x1b416e47a9869e 0x81424f47ab8492 0x139c2aa83dc8f5b 0x1ebe111823e8aab)) (q (w 0x12a23d8c4750d41 0xf042bf47b387c6 0x42c0e8457d8afa 0x1374294824e8f6b) (w 0xf9c07383868a53 0x1ee61b583868f6f 0x2236bc1650dad 0x1ef604a87bb8136)))) (q (q (q (w 0x90a37dc07b0df5 0xb623a4c2070e92 0xbe23dfc30d0626 0x86c30547c1811a) (w 0xdac23147c387f6 0xb8c01082e68f8b 0x6d40ca877a8f8f 0x11123e4c2e90362)) (q (w 0x105426847cb830a 0x1f3e07481b88f9b 0x132a3e8c2030485 0x19623e9c471081a) (w 0xe0c174465983d2 0x104c1ad84d08fab 0x1cb6233872c8faf 0x183a3ecc1770481))) (q (q (w 0xdc18047db88fe 0x27418342fd85fa 0x1f7e1f183868fbb 0x1e4e2658793099d) (w 0x1eca134c269060d 0xf4439647b388ca 0x1f8e1fe860a8fc3 0x10d23f2c0470155)) (q (w 0xdac1c547e782be 0x1b3e23286ce8fd3 0x19da3f5c2230479 0x88c0e14677840e) (w 0x5341fc47ed830a 0x1fc616582fc8fdf 0x6923f9c1790855 0x85c36747f5840a)))))))) (q (q (q (q (q (q (q (w 0x3241c447f78916 0x1fee11b81da8ff3 0x12a23fec47b03b5 0x119424583e309ae) (w 0x1aae23a86aa8fff 0x6da400c10903ad 0x1fea401c19108da 0x38440147fb88ea)) (q (w 0x19543fd480583ba 0xe841ce80ed07f6 0x201e102823e8cab 0x1c02404c5ef0389) (w 0x4d433986930462 0xc0413687948e03 0x10c23cac47705fe 0x12bc108841102fe))) (q (q (w 0x203623c81d29017 0x9ca407c4710751 0x1992408c287061a 0x56c07d466588f2) (w 0x15aa07dc39d0742 0xca434b481386d6 0xb2403c84ee8d2f 0x1ec611787b0902b)) (q (w 0x17be04685ef0385 0x12a40a681ef0269 0x158c0d34817895a 0x11cc16587a88ac7) (w 0x20661f9838c8f53 0xbe2409c3cb1025 0x206e04881c5005e 0x18f240ec29704c9)))) (q (q (q (w 0x18c231ec223068e 0x11e4364463183ba 0x207e11981d08d93 0x1582362c10d0d89) (w 0x182417b45618a6a 0x2086073819c8c13 0x208e20684710d41 0xc7c1e881fb0961)) (q (w 0xad41b2842d0486 0xa3c12c482582fa 0x20a622c8300904f 0x20ae23f83470971) (w 0x18d2416c2a304dd 0xcec256463583f6 0x20c622c82e8905f 0xcba417c48b105d))) (q (q (w 0xd1c1b0432f84fe 0xa5c21d865a9067 0x11e436248358eea 0x20de0cb80b08d8b) (w 0x208a36fc3b70dbd 0x7742f8482389ae 0x3fe23780fe8be3 0x1fda3b6c3b70ed9)) (q (w 0xedc3a947f789ae 0x109621287209073 0x1e620dfc475037d 0x11bc3e4472188de) (w 0x1f260ba87908f33 0x202a3c2c4710f09 0x11441d8480b879a 0xee437e43ad875a))))) (q (q (q (q (w 0x145e19685168763 0xc86190832704e5 0xdf61b480cf06f9 0x12bc3b284590fa9) (w 0x1fc10b833b095a 0xba4011879c8dfb 0x188c3b284af08b2 0x119c19d807f042e)) (q (w 0x188e36685768047 0x47a3b2c3b706f9 0x7123eac0f50082 0x21c17c483b81e6) (w 0x11d43a1483d8582 0x7940f381c08e87 0x20fe04680a683cf 0x2106245847508c5))) (q (q (w 0x2ac05480550e79 0x210e04382f680ab 0x1dfa326c25f0c99 0x6340e2477f8102) (w 0x56c205418d811e 0x211609c80d88817 0x16aa423c4fb01b1 0x130423148498c42)) (q (w 0x106426a44c18986 0x11c435e83b28987 0xc4e189853c8d7b 0xd2e242834b0971) (w 0x99229ec5ed0975 0x61c25945398a72 0xd8c13f83608967 0x13a428480fc8bdb)))) (q (q (q (w 0x16641db859a9097 0xcbc28c854c8b33 0x5ce0b986148a9b 0xdac08483cb0755) (w 0xdec14283de909b 0xdee067836906fa 0xcd619e833504f5 0x76095801d024d)) (q (w 0x109a095c45b0c75 0xdf61ff84b90532 0x101a1efc1dd0d09 0x8bc26a463b82ae) (w 0x200623c8800909f 0x21460c2808d0385 0x1f72426c4791099 0x3cc09047dd84da))) (q (q (w 0x215603780a690a7 0x14e21edc3db0c29 0x97426f453989da 0x11e41d984df83b6) (w 0x216604782f690af 0x19261a3808d0c91 0x1f0242dc69d0381 0x1452391c08d0e46)) (q (w 0x19023e0c1fd0406 0x1272286c0f30a1a 0x1022320c481064a 0x68c121485d8d02) (w 0x1a36194868c90bf 0x1012430c47f093d 0xd413844058646 0x218e03387a4806b)))))) (q (q (q (q (q (w 0xd1c33a486580d6 0x219e0c381a48ceb 0x100e1a484030971 0x1d8a434c76d09d1) (w 0x5c4091486b864a 0x254315486d819a 0x1b7a315c2c90332 0x15a07ac0f504c2)) (q (w 0x1b437146df843e 0x144407884e28dc7 0x1204186849c81e3 0xd8c19186f890df) (w 0x22c276487186c2 0x80424f4873810e 0x4ec30a48758906 0x21e601b826e90ef))) (q (q (w 0x21ee10381750479 0x23401480270d49 0x21f618486248d4b 0x109a281c12f0a05) (w 0x9fe1ec849d04fe 0x144a281c50301f9 0xe7a43fc225043e 0xc8c30a48818872)) (q (w 0x22161a086149107 0xe7a3c6c32b0f19 0x692443c15902ba 0x61411e8661022a) (w 0x10404580a6822b 0x13b413082f8814f 0xa7c302488990e6 0x223611b88229117)))) (q (q (q (w 0x294447c8730641 0x224615c82d9068a 0x127a449c47d0971 0x3a400448958906) (w 0xe661cc8444912f 0x48244cc2230975 0x2208fc11f108a 0x4429447cf8f9e)) (q (w 0x211600880aa8a53 0x224615c82db1122 0x14f629e839b038d 0x164244dc39b0ccd) (w 0x11d42e8489d8c06 0x63a44fc1d708f2 0xa5c1b1418f89d2 0x10405448a18642))) (q (q (w 0x80c06981aa9147 0x106411c86a081a7 0x36408e46a188e2 0x22560ff8894914b) (w 0x752453c10f075d 0x22a6227847d02f6 0x22ae00680150245 0x22b606582030355)) (q (w 0x12f414f848504e5 0x8cc3bb4485897e 0x1da23bbc527097b 0x11d40ed4769844e) (w 0x219e1008866915f 0x150618881e90a81 0xe12458c4e30aad 0x23c38a48b38792))))) (q (q (q (q (w 0x10b60bc842c811f 0x22ca38ac0f304c9 0x88428948b386d6 0x22de0c2881a916b) (w 0x13523e6c2390f99 0x22e622d81930c2e 0x128a3a6c74d01f5 0xa417c48bb840a)) (q (w 0x1a443980a909da 0x10f40d248bd8572 0x22f413e8272917f 0xae416b801706ca) (w 0x17de1a283410bee 0x144a3f4c3cb0fd1 0x22460c1fd0406 0x22fc25048c3812a))) (q (q (w 0x163a1bbc377118b 0x8e426148c780de 0x80c30a44c388e2 0x22f603688bc9193) (w 0x22442fb83450642 0x22460ff823e8bef 0x1fa623680e10fd1 0x35a01fc03f0151)) (q (w 0x3841ef48cb89f6 0x211416d43df88da 0x228415c88bd10e6 0xae41b085df05ea) (w 0xd4c38845f78bee 0x21160cc80088e23 0xf3420681810861 0x20060c888008863)))) (q (q (q (w 0x2286110816f0481 0x9ca45ec15901f9 0x1c6c2f68873052e 0x23361a3806d06c6) (w 0x90a467c1f90269 0x18ec11e48d18272 0xdc411e48d38976 0x235609f80d6847b)) (q (w 0x29446bc0830ff5 0x177c46682f491b3 0x3740ce45df8572 0x104620883aa833b) (w 0x962466c3f10269 0x1a44354428d851a 0xe2c41383868d23 0xe1c010882691b7))) (q (q (w 0xf641ed48278716 0xf6e10981b887b3 0x1ba246ec41d09a9 0x89411e46e98f12) (w 0x1e261fd83ac847b 0xe82360c6c10011 0xc9430a48df804e 0xdd416d4325865a)) (q (w 0x238611981da86eb 0x193a130c2610c99 0x9743c440f981f2 0x6a410180d68c9b) (w 0x9244474789834e 0x92615c82db05b2 0x1ab2447c21d1169 0x104409a48b58086))))))) (q (q (q (q (q (q (w 0x12f40ed845f032e 0x84425648e388f2 0x186e30d81a691cb 0x122c26682a70ddd) (w 0x23a60b181d091cf 0x15260d586350a91 0x15f231ac4650fbd 0x1b942bb457d8da6)) (q (w 0x1f7e20c83aa8da7 0x1a2634488d50bc9 0x10c246ac40f04f5 0x1a1c3ef443187d6) (w 0x4d2343c471026a 0x1c2425787df87d6 0x23ae2568457091e 0x4d205cc0b90639))) (q (q (w 0x10543d8431d906e 0x1d4a3d8c2110432 0x3b432647538772 0x8c611885fe8c9b) (w 0x115c24787090269 0x1ee61e487b88bff 0x230241bc8930959 0xcfc3a1489389d2)) (q (w 0x233624788cc91db 0x12c41f884bd0639 0xfbc19e84a8863b 0x23be1a9827a867b) (w 0x12ba478c1870c29 0x233610884ad119a 0x84409a83f5095d 0x238608688e091e7)))) (q (q (q (w 0x230225bc4b70855 0x106436248f582de 0x69606581a491ef 0xb42470c47911c1) (w 0x7e4030c0610632 0x15020fcc1970cca 0x77440043198936 0x150623686fc8937)) (q (w 0xcf2332c4790e11 0x4f439d433d88ca 0x1c261df88528dfb 0x1ec239dc475109d) (w 0x119446647b189ae 0x213e22a88b89003 0x22a21bdc3b906f5 0x119418e485388b6))) (q (q (w 0x1e64001879c863b 0x12c423082e90706 0x11a419d81b508b6 0x6c610b807f0362) (w 0x14a2011c5410045 0x84418e43838052 0x12bc24787de863b 0x4d2294c211095a)) (q (w 0xc7422b848f033a 0x113c22d81da8a83 0x1f7e0a184288f33 0x1832203c561080d) (w 0x8e446e45618e62 0x193425f473186b6 0x216e1a3865b10b6 0x22a62ba83c70b39))))) (q (q (q (q (w 0x16ba45cc4d70b5d 0x10c411748cd911a 0x1742218c4d71046 0x16a22e5c5cb076e) (w 0x86c25f48dd876e 0xeb422f83fb03b6 0xbdc12e8083075e 0x23e61a384790cb6)) (q (w 0x90c0b4867b086d 0xe4e1c982f4886f 0x922317c6fb0c5d 0x196c1b18383052e) (w 0xd8404383270156 0xd1c15c861f014a 0xae646e85a68493 0xe0e22b84490959))) (q (q (w 0x16a2224c8f70a81 0x16aa2a0c5ab0776 0x1dd4323461f8776 0x1522323c5e30972) (w 0x6240d44549819e 0x23de43f82408cf7 0x34c0d580d50ac5 0x207418782f481ab)) (q (w 0xbda2b1c5370a76 0x14ec2b1830f0116 0x9ea40ec2ad061f 0x16ea47dc331066e) (w 0x1752446c5b7111a 0x192c2d745d591da 0xcc419b85d511aa 0x20cc1b0833f111a)))) (q (q (q (w 0x175623c85f7063e 0xd1c3b5866311ed 0x23562fb888d09d2 0x46612181190355) (w 0x16bc47bc34710a5 0x4640fd84ad0916 0x21c2ea88d508ce 0x29445680450106)) (q (w 0x17562c380a70156 0x10a41b0815d1109 0xac415683d1063e 0x113430884ab095a) (w 0x149c0ea813708b6 0x29410d81e50106 0x5e412181fb0482 0x12ae23c85d5078e))) (q (q (w 0x89419d85fd0b41 0x7f433188c10482 0x46404384e903f6 0x29c05580a5008a) (w 0x12ac2c2859508ce 0x23b42c144ab8bee 0x17d2293c83306c2 0x15b6233848b0ada)) (q (w 0x23dc256814d0951 0x149c18f856d0b06 0x119c05280830eee 0x78c25585790aea) (w 0x13b437c44ab8bee 0x14e417a82bf0a4f 0x149a2c2c363055a 0x114043888d0682)))))) (q (q (q (q (q (w 0x294419836106ca 0x149e2fb80a70156 0x10a22eac31f0676 0x16140ae83451022) (w 0x23540b783c70482 0x13a408c88ad1182 0x29c2c4852709da 0x29404380ab008a)) (q (w 0x1f1a08cc5f70722 0x66408780090612 0x11e40ea81d108c2 0x198a293c46703c6) (w 0x8fc12084e903fa 0x86c22d88f7113a 0x8441f584b08b0b 0x161426c85f58eee))) (q (q (w 0x29c1768527046e 0x119c04380ab008a 0x4c425585d50232 0x29404181e30eee) (w 0x17dc19d8578814f 0x5bc35b84288233 0x15f41e884e90a26 0x12c400781fd0afe)) (q (w 0x6a40d385f5063a 0x4dc098818308b6 0x17d2293c7770432 0x180c2c184d911ee) (w 0x17dc2bc84670a4e 0x21c08c87770262 0x2ac05280250106 0x12ac0f180a70ae6)))) (q (q (q (w 0x17dc2d140a78b26 0x12ae08681348233 0x9020b5c16b0e09 0x21fc293c23f11ea) (w 0x15f608688008ae7 0x119c1f782510719 0x740a580ea8b0b 0x57c09a401d824e)) (q (w 0x15ac47086c281d7 0x12b41c1845b0756 0x23220a5c10908f2 0x178c0d38775044a) (w 0x17b4221843b057e 0x57e1a388f90ed6 0xcfc0c1861b06c1 0x16ec24587430ff6))) (q (q (w 0x1624052808302be 0xcec47545898bee 0x1756084858908f2 0x90c05581690f45) (w 0x4242fac1ab0192 0xb3c34188e28bfb 0x16441a383630556 0x7ec21881090bfa)) (q (w 0x1a0c3cc42cf8baa 0xeac2b586c302ca 0x11e419d84ad0706 0x4242c4882f0212) (w 0x15ae0fd85f48707 0x52a1c1c1090706 0x1644419831f0d06 0x12b414987108297))))) (q (q (q (q (w 0x52c245860d0e86 0x17560ba887e8297 0xab4121823f061e 0xd1c41983630bda) (w 0x65c46c45f58722 0x9ec19b856d026a 0x1d0c350835b06a6 0x52c0fd85f50b22)) (q (w 0x4242c483830b1e 0x57c2d7414b859e 0x191a167c4d70212 0x17b447c843b057e) (w 0x135c1678591068e 0xb3e08483910846 0x1a1c0ce865f1049 0x22343fd845f032e))) (q (q (w 0xd6e24584b50212 0x32409481470e59 0x117c0cb81a90d0e 0x1fec24581090306) (w 0xf41ad856b0212 0x42405280ab0106 0x162c41241a98bee 0x117c0cb8687033a)) (q (w 0x6a42c786830ff6 0x42416784d90916 0x137a0a5c0a70296 0x86c1fd83ad071e) (w 0x23e421d85e30972 0x16ea0cec479068e 0x13dc0af80a511ae 0x17dc0a5844d08ce)))) (q (q (q (w 0x14e20a5c0a70212 0x23cc12d415f8052 0x205c22c82e30f8e 0x11e40ed88e1045a) (w 0x11841fb812a8353 0xcec26c81a908b6 0x1f1c3ce84b08257 0x69c0fd833b05c6)) (q (w 0x122c3fd818308c2 0x119c08486830256 0xbb418485a30b0e 0x1754121412b8bee) (w 0xf340954183847e 0x29e0a580a70796 0x15cc0c1812d1181 0x52e0b682408257))) (q (q (w 0x69a053c0a70b25 0x117c4064183830e 0x9741fd821b0766 0xbdc17d86090bc6) (w 0x794281418788f2 0x15c40ac86a5027e 0x181c42881c5107e 0x18220d4c08d030a)) (q (w 0x8b633a88090c9a 0x6a203bc0770011 0x2340c28607022e 0x29c1c8883f0b0e) (w 0x80c46881aa814f 0xd1c046822c822f 0xd1c2f1885a845b 0x119c19d88e484b7))))))))) (q (q (q (q (q (q (q (q (w 0xb8e0828528859f 0xbb4184833b0add 0x11f4365885686b7 0x11f40bd845708b6) (w 0xe0e128827a82f7 0x14a219ec33d04f5 0x207409543f7821a 0x4ae41983630bda)) (q (w 0x4240ce83cb06b5 0x137e095859c8877 0x10ee1a383910876 0x720cec1090339) (w 0x14a417183e302fe 0x119c0ef833b1016 0x10ec1e6819d079a 0xd6a00ec0a700ca))) (q (q (w 0x1b2418e42e380ca 0xcec312845908c2 0x19417682e30612 0xb8e1a3839109be) (w 0x1dda095c3470255 0x61c25680830432 0x61e1a383f702f6 0xb8c233833b0b26)) (q (w 0x76053801d03c6 0x2c2171c3cd0339 0x12bc1f58135097a 0x111c22686c90422) (w 0xc7c17181e3030e 0x165409585b706c2 0xe442fb8347003a 0x182414f815e803b)))) (q (q (q (w 0x19c03580a305f6 0xb8c2c940b1868e 0x1212095c4b509b2 0x21cc0ea85ed0436) (w 0xadc32d82f70106 0xbb4184862508c2 0x11e41a3806b00ca 0x4dc46a41878b26)) (q (w 0x2a4041808b0eee 0x61c2ca85790162 0x1364211812b03c6 0x12d41c885f7003a) (w 0x161c053806700d6 0x2c604588a2803b 0x742c3808d0fd9 0x4ae42f8122803b))) (q (q (w 0x90c11f821f0cc5 0x61e00e85ae826f 0xb8e24586a1059d 0x189a05bc0b704f5) (w 0x1a94425435b8f62 0xfde05481c50442 0x21440e282211095 0x10ee0c2808d1036)) (q (w 0x20941da84491091 0x16ac19d84670916 0x121602385768893 0xbdc17c834502bd) (w 0x112424280a882bf 0x1874230887c890b 0x20c24244df846e 0xbb422481e309be))))) (q (q (q (q (w 0x61e0c380a700ca 0x10ea095c1790255 0xc242c98625056e 0x194089839105da) (w 0x21f221dc06700d6 0x2a40af8449856e 0x22a4095415f85da 0x234051859d0aea)) (q (w 0x19c035806502be 0x61c05383910876 0x7446680a38232 0xbb422488b68257) (w 0x57c33e884a82bf 0x61442881c502b2 0x1941c885a1011a 0x29c033806b003a))) (q (q (w 0x135c17140a78256 0x1652053c0a3014e 0x86c19f85ef111a 0x122c26b88230fa6) (w 0x28c21180a70b76 0x762c3801d0bee 0x2162051c2bf05ed 0xaa401d40a78582)) (q (w 0x146a01dc26b0766 0x15f40bd412b8a2a 0xd1c233833b095a 0x6ac0c4873c82bf) (w 0x61e0c2883a82f7 0xbd20d5c7cd059d 0xb1c23142a9887e 0xb8e198827a859f)))) (q (q (q (w 0xcec2a480670e79 0x1d9407a8839050a 0x17dc1db8577019e 0x3d400e85a881eb) (w 0x161a07ac5a7033e 0x3d607a83318046 0x157c1d887810811 0xa7c20382648763)) (q (w 0x70432d839b02b6 0x2442f184bf0d3a 0x2461a3863d0446 0x35437e81a11071) (w 0x11443640d58486 0x10d20c7c1eb031e 0xd8c12182ab02d2 0x16bc1a384b907f6))) (q (q (w 0x1ecc23e83e30ffe 0x3d419d861303f6 0x18540ae84288343 0x6842d541c18e16) (w 0x15fc0fd86b283d7 0x1c1c2bb41a18342 0x12b20d0c1a103f6 0x68419d84670ee2)) (q (w 0x164c0af85a8853f 0x20dc23e83fd0c1e 0xcec2338347095a 0x3d40d081eb053e) (w 0x8fc0ba888e81eb 0x22d4274415f8486 0x21c31b82251182 0x1ca20d0c2bf05ee)))))) (q (q (q (q (q (w 0x1f8441c41eb8506 0x1a9c0bd8550853f 0x114439417b819e 0x101e02286ac8737) (w 0xd8a21ac72906c1 0x126421a443b906a 0x226c2b144498bee 0xf1435988c10476)) (q (w 0x12161b18361044a 0x10b226fc3471171 0x21cc33e43d587aa 0x44458442d84e6) (w 0x17443b2837b00aa 0x67c0bd8203003a 0x19a202ac5f70932 0x1fc2d980c902ee))) (q (q (w 0x119c02a8591042e 0xda4187877c80ab 0x5ac242818f088a 0x1543b586370696) (w 0xd84188808d010e 0xbd417b802d078a 0x135c2248363057e 0x63e2bb842301ea)) (q (w 0xbec045808700a9 0xf141b18835052e 0x3d426b84230aee 0x1cca02ac5ed031e) (w 0x11406880ab0a1e 0x16420c7c3c5085a 0x119c06480cf0d7e 0xa0413e837e861f)))) (q (q (q (w 0xc3c0f5837b86ca 0xd1c1a28341031e 0x126421184d700aa 0x15dc1e280f50bee) (w 0x7ec14f85cc80ab 0x67c067817b003a 0x1bca0bdc3c50bee 0x16cc45780c902ee)) (q (w 0x163c03f82170322 0x2342ce823702f6 0xbd417b8083005a 0x17dc24c8435057e) (w 0x122c2bb83c508ce 0x5ee07a805509b2 0x14c429c824d0eb5 0x21cc1e8802d010e))) (q (q (w 0x34425882f505ee 0xc7c39481fb057e 0x12641b083630e0e 0x5ec0bc83c50bee) (w 0x1364245857708ce 0xd8a068c0f500aa 0xac41ea417b855e 0x5ec2f680d083d7)) (q (w 0x119c412818e81a3 0xf1407a84d90916 0xd042bb8055068a 0x163a068c49901a2) (w 0x119c06480cf0d7e 0x5ec141837a82f7 0xf1402a80d103d6 0x10ea02ac5a70aee))))) (q (q (q (q (w 0x68435940d1868e 0xd1c15f82f70116 0x63e1a385ae82f7 0x1264394843b0b5d) (w 0x1cb20f5c5ed0bee 0x93610b872f08b2 0xc242d7817b0b0e 0xd840f583e305da)) (q (w 0x3d42bb85ab09ae 0x22ac00c417b80aa 0x92c0a0813f008a 0x1484295812f09c2) (w 0x574043808d0456 0xbd41e8802d0852 0x79415f84b105ee 0x1c1c120854d03f6))) (q (q (w 0x12d4245857702f2 0x5ec21182ad09b2 0xd841b185ed063e 0x3d423385f70932) (w 0x16aa00cc05506de 0x3cc205402d89be 0x1594115811d0852 0x4b409f81430a4a)) (q (w 0x7940e086f90a76 0x7ec24586110562 0x5e438384d90482 0xd042bb802d0846) (w 0x126400c8347068a 0x1541b780f508ce 0xc24126801c8033 0x1541f182ed0c46)))) (q (q (q (w 0x6600c86d30032 0x16ba016c1b10b0d 0x11621187ff0122 0x10da02ac33b0ffd) (w 0x135c367831f03f6 0x21e1f1848b0ffe 0x3d624584d70355 0x3d2096c4570765)) (q (w 0xa1c3944141867e 0x19c276417b884e 0x151417241ab80d6 0xc2403f833b0e5e) (w 0xbdc15f832e8363 0xe620e0c36306c2 0x209420486b905de 0x7041a283410912))) (q (q (w 0x1374274855f0a96 0x874352884b09c2 0x71403580670442 0x23405288510152) (w 0x44c23385f70932 0x61424584b50032 0x85c0d8872c8383 0x3405380728363)) (q (w 0x3d40d8858e814f 0x29c19f848b05da 0x23405280a90d4a 0x29e2fb80190382) (w 0x161a07ac17b06c9 0xbb405384230362 0x29e0e0848b0032 0x16ba0bdc5370a11))))))) (q (q (q (q (q (q (w 0x29e05381b18c92 0xe720e0c7b10629 0x1d720f5c43f05de 0xbdc05282bf00d6) (w 0x164a115c5ed06c2 0x239c477424b814e 0x7ec11f821b0dde 0x119c26b8797062a)) (q (w 0xa4115424d88ea 0xd8c05482fb055e 0xafc3ab854c8457 0x9342d54283887e) (w 0x9361b0831f0496 0xa7e24584671049 0xf8c219424d849a 0x5a406a85a7079e))) (q (q (w 0xfec1ca8243088a 0x18dc1a581a1044a 0x22c15585af0ed6 0x8ac2a6831105e2) (w 0x17dc12f83630bda 0x16ac00c83610932 0xc4435d85ae81ab 0x176417a80d50a9a)) (q (w 0x17b42fb84990506 0x9342c3836106c6 0x1d3206ac01d0b52 0xbcc439800f0a8e) (w 0x3d20d0c0a50156 0x68207ac341068a 0x19c44441a18a16 0x3d20d0c1a100d6)))) (q (q (q (w 0x7ac0d083410df2 0x16ac0a080d481eb 0x5040c780d48283 0xcfc35585928283) (w 0x50407a83fb0916 0x6408980a701aa 0x3540c784990bee 0x29e00e85a90b0e)) (q (w 0x92a011c4d70045 0x29e00c80a70c62 0xed404383910571 0x15040534087814e) (w 0x3d642480a681ab 0xe442e580910b31 0x1142c940918776 0x2440c78361063e))) (q (q (w 0x21c053861f014e 0x1ac03383f6808b 0x2340c281a90be6 0x16aa043c59b0b1a) (w 0x7404383bb008a 0x11605380190226 0x164c02280230361 0x64c2a284628047)) (q (w 0x122c2388687041e 0x20841c3822d0b5e 0x38406a87e906d6 0xed400c846701ea) (w 0x1140118593014e 0x11615c80a68047 0x16a415f83930695 0xd841b185ed0a9a))))) (q (q (q (q (w 0x1542d7834701a2 0x11405385f70932 0xed40ce85ae808b 0x8c0228431014e) (w 0x15606a80458032 0x72022c04501e9 0xa8c13780370936 0x154022884d1026)) (q (w 0x6617680190046 0x76a011c2c70165 0x14f439140458136 0x210a02ac08d0446) (w 0x1fc2c340878582 0x116087804480ff 0x24607482570719 0xe9c053c2a3083d))) (q (q (w 0x11643cc830702c6 0x2ce23a84cf09a2 0x3c2068c40f02c1 0xa6415440d581de) (w 0xf0c21440ef8536 0x35439b40f187a6 0x3560c2806700d6 0x76a07ac0250155)) (q (w 0x220425d41418072 0x58e2fb85a482c3 0x63e1b584ab0765 0x203a011c3330045) (w 0x2920cec41704ce 0x1442006c0a9001a 0x1d520d0c7490e96 0x1eac05280ab004a)))) (q (q (q (w 0x12c424584d88363 0x8240d241eb895e 0x11f43958300834b 0x9ca104c44f08b2) (w 0x44375422b8646 0x2ac16e82d9004a 0xa41d0422d814a 0xa63b680a9004e)) (q (w 0xb340cc809900c5 0x62c013864e80c7 0x70c0e3800d0152 0x16520c5c7170e8e) (w 0xf82125c5970bee 0x9ea126c5150aba 0x14d4288425f869e 0x4f408e428384c6))) (q (q (w 0x3c2066c0cd0ea6 0xfbc1c640f182f2 0x122c26b86ce8537 0xafe15e82d88553) (w 0xe72177c22700ad 0x1e3a178c39f0f3e 0x27c3fd42f38646 0x1a403684e885eb)) (q (w 0xc3e23f86a885f7 0x99c231831b04f5 0xf243f7431186d6 0x3a404885b30716) (w 0xc561b5880504ae 0xcbe40a82c903ed 0x1ca167c491059d 0x1d3a047c08f10a2)))))) (q (q (q (q (q (w 0xd921a5c369110e 0x99c068437b8656 0xdfe1f2838481a3 0x1fd204bc0970609) (w 0xa9c17f4305830a 0xccc13d43938546 0x56c42e43958672 0x56e1b483a108a6)) (q (w 0xe660a1813d0485 0x144c274808b007d 0xfe121823f02aa 0xb9a045c3510705) (w 0x145c1b242e78666 0x25c3ca43338652 0xe7e0bb8120812f 0x34201ac2a50069))) (q (q (w 0xf9445940d188ee 0x1fc413842a58706 0x11ec18343a18f52 0x4c05543c3813e) (w 0x12b2009c04300a2 0xc1a028c4b1085e 0x13ca0e6c461039a 0xf56209835508e6)) (q (w 0x75a068c3c901a1 0x66623d81990132 0x90203bc07d00ed 0x9021ebc87f07ae) (w 0x88c0c587af0276 0x1026248879287ef 0x102e23582570edd 0x1e5a0c5c13b0315)))) (q (q (q (w 0x594325441389ae 0x135c24584cf102e 0x185c39d441f88ce 0x27604e8268885b) (w 0x10820b0c3fd02c1 0xa5c077426982ca 0x7bc0a280ea81df 0x181a0a2c12501d7)) (q (w 0xa5e356806b001e 0x6440da81cb09dd 0x5960b281da8397 0x10c623c810d0d8a) (w 0x1c1b5882d0ad1 0x7240da4435859a 0x236a0e4c19103de 0xdac0fc85db035a))) (q (q (w 0xb2422c800508da 0xeaa002c05d059a 0x16c00281c9086a 0x16236836b08f2) (w 0x76c151809904dd 0x7cc00385690756 0xdac0c8800508c6 0x209a003c46d08f2)) (q (w 0x1e402c85db035e 0x7c40f980070396 0x11e4002846303ee 0x16236819106d6) (w 0xe1c0a680750371 0xdac086813501ce 0x1e002846d0322 0x131c1c383e704d1))))) (q (q (q (q (w 0x75c2318135035e 0x16402d843103b6 0xa8c002846d0322 0xdac00383ab0ad2) (w 0x5340dc400788f2 0x16623680e7070e 0x16409a80950861 0x6441b58005000e)) (q (w 0x4d416886dc800b 0x209c1f382790372 0xc074838704de 0xa341c2400788da) (w 0x194c1f185ff00a2 0xdc13584310842 0x11e408785690756 0xdac410846d0322))) (q (q (w 0x1852028c0050012 0xd0c1a482070666 0x147c10f82250942 0x20ac2d8860b0652) (w 0x15a202dc5af08fe 0x434362841b04de 0x3a441381b90ca6 0x6441b580510006)) (q (w 0x177c124400388da 0x175c2dc85c3068e 0x4d2028c05b0006 0x1640dc83f9041e) (w 0xe2c1c3882704aa 0x43c00480e9000e 0x11e41d583a90d8a 0x14236819106d6)))) (q (q (q (w 0x18432988ce800f 0x21042458419045e 0x6441b588210006 0x962001c00708da) (w 0xfe4328838701d2 0x19cc23182d104ee 0x11b40c8836b08f2 0x1c2068003000a)) (q (w 0x39c41380588007 0x16e236819106d6 0xc00383fb00a1 0x21e42b4400380b6) (w 0xc086841b0862 0xe003819106d6 0x9ea003c46d0f6d 0x118c163838306fe))) (q (q (w 0x9bc01b81db03e6 0x4d42368191074e 0xc1b58665000e 0x225a003c40f08f2) (w 0x134c0044051821e 0x146087805100bb 0xdac0028007075e 0x172003c4790006)) (q (w 0xeaa02ec00901d2 0xc002836b00a2 0xb7c1c5405188f2 0x8bc23180e700b2) (w 0x10c40ed86c3098e 0x1740878569006e 0x14236819106d6 0x1c02884790006)))))))) (q (q (q (q (q (q (q (w 0x1402e400380a2 0x9b4453400786d6 0x103c1fc405188f2 0x6e41c3827b041e) (w 0x24010877b04aa 0xe2a02cc46d06d6 0x4d43218059112e 0xebc1d4810d00b6)) (q (w 0x14236819108f2 0xdac0018051000e 0x104425383f880b3 0xb2c09a8463021a) (w 0x9540dc827b0c86 0x3a41c58387104e 0x64423c805b0012 0x144003800508da))) (q (q (w 0xc02c826706d6 0xfbc11784968007 0x1613b81f307e6 0x16aa003c1af00c5) (w 0x19c202cc0030792 0x95414d405b8596 0x17623680e904f6 0x86c2bb81790481)) (q (w 0x17400480990ffa 0x6441b5847900b6 0xc1d283cb08da 0x18602c826704da) (w 0x8bc031c0e707b5 0x1ff423180b5092e 0x264166807509de 0x11b40c8836b08f2)))) (q (q (q (w 0x84c25e875e816b 0x3a403d814d8372 0x64423c80b50012 0x9b400183a508da) (w 0xe3205ac06104ee 0x7c01081c98fde 0x66436080e90daa 0x11b40c8836b08f2)) (q (w 0x66600183a50792 0x3a41c680210299 0x11b40c8836b08f2 0xe32010c003074a) (w 0x9641668311000e 0xdac23c80210012 0x664136846d0322 0x6e2003c061016a))) (q (q (w 0xe043f780218df6 0x11b40c880b5000e 0x18413680030792 0x6b410b81c8800f) (w 0x1c0b1406188da 0x58c2d140078b46 0x76c01b88c2816b 0x64407480e7097a)) (q (w 0x2412b8060829b 0xdc1378275012a 0xdac11981d303b6 0xe9423c80070322) (w 0x18634980030792 0x11b40c8814d0f35 0x1c23c8003074a 0x5341c6406180c2))))) (q (q (q (q (w 0xc5c149827a829b 0x666236840b0122 0xc4412880050299 0x2404c88150ffa) (w 0xb143bf84630332 0x1c030826d04ce 0x6441b58479074a 0x125a002c00308da)) (q (w 0x944174833706b2 0xc6c38c831b058a 0x26440a832f060e 0x6441628463000a) (w 0x1e236847906d6 0x6e425282930fdd 0x11b420580e90122 0xa9c262826880c3))) (q (q (w 0x43c18383b30ffa 0x1820a6c4790142 0x1e400340618102 0x118c0a680610012) (w 0x6441b58479058a 0x1400183c908da 0x39c10a81b8800f 0x4340b2406188da)) (q (w 0x64423c8135031e 0xcbc031814d800a 0x11e423680790322 0x1af20b2c09506d6) (w 0x64403141998926 0xc543dd406388da 0x5940a6849704ee 0x11e41b5819108c6)))) (q (q (q (w 0x3a43dd41c988da 0x7cc0dc81db0397 0x140cc81c903e2 0xdac0c8846302ca) (w 0x1f3a0ccc46d08f2 0xe8c087818f03e2 0x1400180630332 0xdac0c8846302ca)) (q (w 0xba2031c46d08f2 0x106c1c1827b066e 0x123c030818f026a 0x118c0028063091a) (w 0x11b423c836b0322 0xce418482e480c7 0x161413d41998fde 0x11b40d6838d0332))) (q (q (w 0x6e20ccc2c70706 0x1b5c20d81990396 0x11e40c7814d026a 0xf24236819106d6) (w 0x59400380050006 0x11e4022406380c6 0x11b40738818808b 0x10841178044831f)) (q (w 0x11e408783b30333 0x1400183c90322 0x63c031813304ea 0x6e20d6c36b04a2) (w 0x6b400480e9041a 0x594236819100c6 0x6b61b58251031e 0x6660c881330331)))))) (q (q (q (q (q (w 0xecc0cc809b0299 0x6b40408009021e 0x1400183c908f2 0x9440c7827502ca) (w 0x8bc134409b86d6 0x9ec1678268831f 0x182c2f585d28333 0x642d241ad8b5e)) (q (w 0x66420b81ad0393 0xf2423681910436 0x43c1d983fb0136 0x1c002836b08f2) (w 0x1e0c880450006 0x6e41f8820f00c5 0x2040748091062a 0xdac04d80070012))) (q (q (w 0x1e0b2846d0322 0x76a022c30b0605 0x3b401d83b3031e 0x48c08e8009007a) (w 0x11e406480e901ce 0xf241da819106d6 0x53201dc0050006 0x6e4031c20d0426)) (q (w 0x27c23681910076 0x1142fb85a502f2 0x16400380050b4a 0x14022403b8bee) (w 0x136c2664059800e 0x8bc24987fd0746 0xf240c88479029a 0x1f0c0ed40918006)))) (q (q (q (w 0x24408785830766 0x6e407480e70012 0x6441b5847900c6 0x1642c0800508da) (w 0xc2fb83cb0af6 0x17dc01d857b013e 0x1c2d180030796 0x182c3fd85ae8077)) (q (w 0xecc0ed83fb0436 0x1d403d8009021e 0xdac0c884790b5a 0x169201dc03b000a) (w 0x1662d185f7013e 0x16201dc0070076 0x11405a4059800e 0x76a022c005000e))) (q (q (w 0x2408783b304d2 0x16405a805b00ba 0xc1e48005000e 0xdac0c8846d0076) (w 0x82001c04508f2 0x43c329800901d2 0xc2c1c983b3021a 0x1c02c80b50006)) (q (w 0x644236803b000a 0xe022847906d6 0x43c1d984c903b5 0x16c1aa805d0012) (w 0x140038059016a 0xdac0c8846d0076 0x1cd4001804508f2 0x140038059016a))))) (q (q (q (q (w 0x11ac1c183848007 0x5541408614800b 0x1d2c121823f0946 0x5ec45e40078e92) (w 0xa1c322402184ca 0x11fc2fd849f11a6 0xa8423f84a1061a 0x23a01dc60b0bba)) (q (w 0x17a40e3800d005e 0x1f12022c08d0e46 0x22f40e2405988d6 0x1c9c340405b8386) (w 0x574302405d8c76 0x11bc30c40638bba 0x86017802080eb 0x19ea017c3b90199))) (q (q (w 0x8843a3408f80ce 0x26e0b681728123 0x1fe2014c3b70051 0xb5445d88c507a2) (w 0x1b82066c205048a 0x161a074c475045e 0x4362c980038006 0x43e240830d0941)) (q (w 0x16fc2fb80190b69 0x59614e888a829b 0x1b6a0b6c2110e59 0xd4c2674173877a) (w 0x64431f417b8922 0x66614b8892831f 0x18541ec832b0939 0x182c0ff805300ba)))) (q (q (q (w 0x88c31b872708fe 0x5f431d405d8276 0x14c07e850b0ace 0x1bd40f481e70dbe) (w 0x2240cc813b00ba 0x1c5c314872707ee 0x3fa02ec7af0446 0xe6c05540fd8676)) (q (w 0x5c43c84199814a 0x9cc37c837a835b 0x70e43883450682 0x1be2031c34700c5) (w 0x19020e3c3d305e6 0x72e2ae827307ba 0x1ee20edc39910c1 0x27c05941ef88d6))) (q (q (w 0xc1c1d384d48167 0x7ce24584da83e3 0xd920fbc44d0961 0x11d432a4007800e) (w 0xd7c140849c83f3 0x884273420f8656 0x1efc00b824e8493 0x145429686f90ec6)) (q (w 0xd841b287c90342 0xf6200bc8a10e4a 0x9e420442558686 0x99641185be84b3) (w 0x1e92134c29d0739 0x1244267426b810a 0x14dc131426f88e2 0x9661a7825884eb))))))) (q (q (q (q (q (q (w 0x1bda08dc1a30235 0x17dc2db4277852e 0x804378428d8032 0xa6e14287a08527) (w 0x3e2096c12d09a9 0x6142f981c502b2 0x6c63c381b081f3 0x12ca0e2c32b0809)) (q (w 0x230409b42a783fa 0x10f43d6413782d6 0xb3610385148593 0x70a164c2c9034d) (w 0x42c341998332 0x16b400e85a48003 0x103c13383ac803b 0xb463468000859f))) (q (q (w 0x6560ca80790371 0x1a42051c3410145 0x30c06042d587a6 0x2242024c3390092) (w 0xd6404b40c1843a 0x4561028114812f 0xf62163c2c705cd 0x8142b842df87fe)) (q (w 0x15c406a851085cf 0x92206ac185034a 0xd4405c4249843a 0x7c2c340b98596) (w 0xba62238830803f 0x110421f83750d35 0x76c43f430380de 0x10543f384cc83b7)))) (q (q (q (w 0xc461ac86e8861b 0xe8205dc0bb018d 0x69a13cc279069e 0x90c0aa811711e2) (w 0xc8c1b04315847e 0xc6e22386e6862f 0x5ea152c46b0549 0xdc4215417b846e)) (q (w 0x12dc120432f8802 0x1eb409c88be866f 0xd0610183990486 0x161a109c2130b0d) (w 0x36c2c340e581ca 0x6ce0d9858681b7 0x161a0dbc1b70b0d 0x6d42c341bb8376))) (q (q (w 0x6e60dc8586836b 0x161a03dc07b0b0d 0x2042c3407980f2 0x6be0d785868103) (w 0x161a1a8c4690b0d 0x11b42c3435388de 0x37e06f858686ab 0x161a0eec1dd0b0d)) (q (w 0x64c2c341918322 0x83610685868327 0x161a070c0e10b0d 0x67c0f140e781ce) (w 0x77e0cf81de83c7 0x161a10bc2170b0d 0x1a142c34215842a 0x5260a4858686bf))))) (q (q (q (q (w 0x161a1bac66b0b0d 0x67c02f437b8d26 0xdfe329858680bf 0x161a057c0af0b0d) (w 0x6fc2c343818be2 0x3fe07f8586837f 0x161a1c2c7210b0d 0x200c2c3438d8fee)) (q (w 0xe663bf85868727 0x161a1cdc6d90b0d 0x126c2c343a1909e 0xe9638085868747) (w 0x161a1d3c19f118d 0x18bc2c343a987be 0x1d603a8586875b 0x161a030c0610b0d))) (q (q (w 0x3f42c3418f831e 0x6560ca858681fb 0x1a6a00ec19f0039 0x4400782db0886) (w 0x7941b888768023 0x21841be842910de 0x11fc13f86050c16 0x13540f984d0833f)) (q (w 0x64c23141f388e2 0x91c16a427f8926 0xf4c32083250c2a 0x64c10681b8848f) (w 0x836239873e8327 0x132a166c1ff0599 0xb562398491069e 0x4a192c0030001)))) (q (q (q (w 0xf72009c04b0566 0x81425087ad050e 0xa1e079866e8097 0x48a1bec7750c29) (w 0x92446541238082 0x8140668696875f 0x502066c3290cfe 0x39c1c44037806e)) (q (w 0x1144389414187ce 0x7160e288328767 0x9ea0edc1db047d 0x3940dc42a5854a) (w 0x39c0dc40e58426 0xef616687a68773 0xc8c09e852306f9 0x1eb411e82430656))) (q (q (w 0x4f623f82050bf6 0x195a11ec343062d 0xa640e5437d8272 0x10e429982f08793) (w 0x15e02b84bb025e 0x54e1b881531101 0xbc6330802b0be5 0xb5c16c827d0dc5)) (q (w 0xb7413e822c85b3 0x22ec1bb869684fb 0x1f0216ec329040a 0x34c18a887f0296) (w 0x6e2069c71b00de 0xfbc13d414b80ca 0xbc61788502862b 0x4de20384e9026d)))))) (q (q (q (q (q (w 0x1ff20a2c14503a5 0x42e050810b0466 0x13721bbc3a90aed 0x16a1d4c0850112) (w 0xea43518855004e 0x9e34484fb0a02 0x16e2dd85f70b89 0x9a1d4c4bd0ec1)) (q (w 0x1f5409b4027830a 0xb341b8870487b3 0x8f429d827303b6 0x220edc47f0f1a) (w 0x3842bb4371815e 0x111c22d81b481c3 0xf6e1cc81b8836b 0x2264095c2a10255))) (q (q (w 0xdfc08081448543 0xd441c0801f0036 0x6e06f81dd0322 0x15dc00d87450745) (w 0x6e23d82ed064a 0x92a0a2c48b0ac1 0x12c2125c5970032 0x43c18b431b8636)) (q (w 0x1dd411e8740862f 0x6561a98194847b 0x5ea05cc4950171 0x11540e6417b88ea) (w 0x9662398258839b 0x9e204ac0950c59 0x11cc188427988e6 0x54e0ab81528623)))) (q (q (q (w 0xb220abc40105bd 0xd4c1ed42c9840a 0x7c623881f085bf 0xa2008c06d0021) (w 0x6042bb402986d2 0x36e06d85768303 0x15da1c0c3cf0aed 0xf342bb43a38796)) (q (w 0x5fe0bf85768797 0x15da06fc0df0aed 0x4042bb41dd83ba 0x40e08185768203) (w 0x15da082c1050aed 0x3742bb41098212 0x38e071857681bb 0x15da083c1070aed))) (q (q (w 0x4942bb4127824e 0x4a60948576824b 0x782088c1130221 0x44c0f141e18226) (w 0x21604286b08227 0x62e120818b047d 0xe2a0a5c0c90295 0x4da0f1c35501c2)) (q (w 0x43c00343cd8162 0x141a003c3650532 0x682087c2f30cda 0xbce014834b09c6) (w 0xf3e0c080dd0251 0x3921edc3530371 0x1ee22d844700f6 0x39611c841903e5))))) (q (q (q (q (w 0x8e617d82bf09d1 0xd941b183490641 0xd741978614857f 0xcbe23f832b0692) (w 0xf760c0817f0269 0xd6a1efc3291175 0x642d1435b89ae 0xfde00a80d687e7)) (q (w 0x91e1e98895048d 0x94619c825105c9 0x134a1fcc21b0f09 0xe8c1b580e381c6) (w 0xe4e07083928803 0x60a1e2c3c50ccd 0xa7417b42018402 0x3ac093429d85f2))) (q (q (w 0xa2c18642f783a6 0xfa40a284a906fe 0x1cd20a2c3510916 0x1042106c271041a) (w 0xe22082c3cb020a 0xf94138c38101c2 0x37434c428b8706 0x124c13d8419026a)) (q (w 0x133c13784d1088e 0xf9c0f7426f86d6 0x3741c341ef81ba 0xc3623283f105f3) (w 0x6da1afc0db06bd 0x13a4293438981be 0xa8c01b820c87cb 0xc0435582ff08c2)))) (q (q (q (w 0x83623a8359046e 0x136c04f830b0916 0x63a151c0b50b26 0x2860ee81070142) (w 0xd440ee821506bd 0xd6411b80b2831f 0x2d42c982a30167 0x764101826a842b)) (q (w 0x3dc2f282a7052e 0xf92151c1850b52 0xa8c2d142ff8e2e 0xd44412435f842a) (w 0xfa62d583e58916 0x93c43543f18a82 0x8b4283824700da 0x6843a482990a5a))) (q (q (w 0x16b4194851f0e72 0x16ac39288a107e2 0x8541af84b50bee 0x155a0d0c5a30a82) (w 0x9ea06bc0d709fa 0xd6c2c942158fae 0x91e1ea827904f6 0xd6c11b817b0429)) (q (w 0xa8c26b82470496 0x9ea0bdc30b0342 0x11cc1ea8279028a 0x5ec2d2821589ae) (w 0x5ee2fb830b0342 0x27c1ac88290419 0x45c135420d88e6 0x1b4179829a848f)))))))))) (q (q (q (q (w 0x8b4435864100d2 0xd8414c85a90a0e 0x108c199874906ca 0x1c32034c3290bee) (w 0x115c1888231085e 0xd640f182710282 0x1a42d6406d8702 0x1a60d0817b096a)) (q (w 0x122c26b83d50679 0x17dc2d282790572 0xae41da80cd0b5a 0xbdc080837a819b) (w 0xed40ee819106ee 0x6e20a0c2b901c2 0xc04230845d104e 0x7ec28a80910106))) (q (q (w 0xcfc14c80070396 0xd84199874906ca 0x164c194874b06aa 0x11cc10a85ad0282) (w 0x38446e83b50846 0x58c15c830b019a 0x1e2d181a100d2 0x223c1d7886901f1)) (q (w 0x8141a0823f043a 0x35c0254069860a 0x2cc346859e8097 0x107418a40cd89b6) (w 0x2fc05e831d03d6 0xd6435584650cba 0x9dc05240bd8916 0x2ce26d80b2817f)))) (q (q (q (w 0x15c410e817510c5 0x22840c2823f0486 0x155416440d7852e 0x12c43340f98402) (w 0x3e403586ff0906 0x90c11f81550f1a 0x16f207cc2050682 0x8142fb85ad0552)) (q (w 0x98c07d414183f6 0x5a07dc3690052 0x56a00bc3290e96 0x1e9c10e888f04ea) (w 0x1340b3417b847e 0x2420a817f0206 0x36c06f83a50462 0x1d5c014817a809b))) (q (w 0x1e0c0ad410386d2 0x40c10381ff059a 0x73c075812482b7 0x49619586ec81d7) (w 0xc642fc82b70f95 0x6c4041808909da 0x1bc25a80a5010a 0x10b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,125350097354793),(1,127008962437172),(2,71335183677961896652873934),(3,140203169316904),(6,180229),(8,46732801024005),(9,9961593122908377497605),(11,563012082539864119),(12,16980287575),(13,1139537713747648564),(14,127007955320885),(15,9002857885867223064628),(16,3763487110844574400551),(17,17114554581),(19,30831298131823994318684164),(20,6913040391),(22,139102516609076),(23,463926289976598566),(26,15436669071),(27,9076694405056833142919),(29,4686036006255144190012),(31,3210003716691894353924),(34,47834393460791),(36,7859236318339858276500),(37,2535603291679656972519812790263812),(38,9408924935821575225384),(40,8560329705974398378119),(41,69827176292414),(42,69825901289527),(43,2576138397908276654113774499119148),(44,75566940564456010818404530),(45,139652339761278),(46,69825833918504),(47,100067571884085),(48,9335083923479846879284),(49,69827377684527),(52,37782732139963465125216260),(54,77077913362518663212990504),(57,3099287203109908037636),(58,959370087072161844),(59,14295408774),(60,117107988783156),(61,138000320208948),(63,14295408692),(64,117107988668468),(66,347124904717773083282761595264480112451588),(67,6308945939),(69,8449613206687674122437),(71,3557064723),(72,3691372566),(74,115461003051155),(75,1148544913069760644),(77,405366852517576753),(78,9076798001593970188423),(80,968374534258720808),(81,6107619350),(83,1080995317645107374),(87,14429610036),(88,5838807047),(89,1148556459552465079),(90,1753300),(91,9224371956932157210771),(92,120960977658043),(93,999903580948439182),(94,77078356133923726000840859),(95,218256749535252),(96,8389091383),(102,77078319240427873275134005),(104,1085494519158989007),(105,1012757058329150047433198764085),(106,37781145733485025370161193),(107,508963386768678965),(109,95118829191208),(110,125905692565544),(111,90718635196456),(112,125905154768936),(113,8560320698775009009704),(114,1148549861878775983),(115,125905692565556),(116,9445881516150320717996),(117,472950223541218124266982146088),(119,468430991934496847),(120,563012083211083817),(122,1543667719),(123,56628540227631),(124,38085775508337383862345768),(125,6612793470969416155978833913626664),(126,1139528917520515124),(127,990910129817288756),(128,100617059360808),(129,311994743660251732515786031159),(130,9076883578784056729640),(131,100616522227752),(132,127005875298344),(133,968374537145409671),(134,127008961380404),(135,37782916787569630879793228),(136,1035923583015108649),(137,12415574057),(138,562984041973194793),(139,3557138452),(140,1736791),(141,18438074320190232779202568),(143,722988418703555085364703068164),(145,468400752277356551),(146,8389533773),(147,8560118009300832780328),(148,8560081975006121230376),(149,33854018585813373099032620),(150,631423777755140872551546732710),(151,216057927548972),(155,571986292485799942),(158,8523849781),(160,77077913294901439434825781),(162,77380661434359820882386996),(164,74357940746170611323273268),(165,9002857882560231677973),(166,139103657705574),(169,572014334193311791),(171,38388006967750691788636218),(173,171523084387474523166779855442242397650950),(175,222108932603959),(176,4685981958661636341798),(177,1753173),(178,69827377619015),(181,8523210793),(182,1139548160517644462),(185,4685981960860659482665),(191,132503030849576),(192,132503030833192),(193,32989308690452),(195,463901001746030614),(197,4161200150),(198,47832447107091),(199,1139511322648936488),(200,12282388532),(201,1098981124422664244),(202,959370085729984564),(204,563012081667088404),(206,9408884439714182652111),(207,4686036006805437251688),(210,562979093835259945),(212,3763527634444456624148),(213,224853684822022),(214,8388976681),(215,101715899752500),(217,9002857885867223318580),(218,1130506872912248884),(219,9002839868169239298100),(221,101166680678452),(223,9408979020803646873652),(224,9408979022454189686967),(225,224308761600087),(226,38388006958739093010726956),(227,1837537375028027473),(228,16980295893),(229,1010196855121254340687550840876),(230,8191322751510859112615),(232,855785096552431766),(236,5704687638),(237,8523849806),(238,101717106917416),(239,12416630837),(240,12416630825),(241,8560320698773867495464),(243,33539064520742),(245,9335151511563346346172),(247,8892371100950303449128),(248,5172633488774476053746941877870742),(249,9408920472359827914942),(250,9335097462319832735908),(251,9335178530961013309619),(252,5172564151739347282571593406758982),(256,68723436593172),(260,9261238420729274294334),(262,1148544363313946807),(263,68727664787533),(264,16980091054),(265,12684992564),(267,16980090932),(277,1837537373685661772),(279,140200551833772),(284,1824008432324231172),(286,38388007008273740371181612),(291,2089231806845364757556691225182212),(292,213859239911468),(293,139102583701558),(294,37480722248663321169739820),(296,1031443076219510932),(298,314474553079804652235866456110),(300,9445881515601102069975),(301,8560329651539981877303),(303,1148540514956067020),(304,31133160660864922755940356),(306,77078356138419077612617814),(308,4058752127208774164559),(309,255033179546539802133392449540),(311,42540468488702864658251884648648392744),(313,224306412503116),(318,414377900398723092),(319,77078097897519442973646900),(321,25994783133577488414113798),(323,572013781216305193),(325,596756317982466026143079628840),(326,139104327958615),(329,68725651234869),(331,3691421701),(333,4132561619850535206916),(334,47834259382294),(335,1148557007495503976),(336,2576168110887034289502884068704300),(338,8892371100950639321294),(339,5704736821),(340,1148557009375502524),(348,15436906601),(349,6107603012),(351,224308895588432),(353,15052948535398095282194),(355,1098998720098902164),(358,224858516987950),(359,8892375605649576943782),(360,1026889440289267753),(362,1153061708313092311),(364,30226540096645993136267342),(366,68726255427637),(367,7859159749997756465204),(369,1139532216055480524),(370,990910679573102740),(371,68723168157716),(372,1130524467044843668),(373,9261364524272049627284),(375,69826370822199),(376,2068959301668795535373010177687591),(378,1148536114761842854),(380,73753182904656193364795432),(381,222656809050118),(382,9076798002144061571207),(383,4169243414075382218756),(385,55531981676597),(386,68723168157732),(390,9335097462319832473640),(391,572025879736918108),(393,14757823148216879308818),(395,8389353532),(397,626471413061293559543624073380),(398,9335178527112722571438),(400,224306613887054),(402,1040432125008314409),(407,2576175538829575243683729397727276),(408,140754468642868),(409,8389304397),(410,16980353230),(411,4685981958661099618352),(416,8389042221),(421,57181517684783),(422,12913288357382778961998),(424,16980549684),(425,16443416628),(426,16443547700),(440,118206493655092),(442,1139511873076502580),(443,1031427681042202664),(445,12685000756),(446,270246217769164845),(447,139100905914420),(448,132506789388328),(449,1031444175731146949),(450,959367887646474292),(452,73751264200033611230380072),(454,1148557009375502388),(455,1071984270166614182),(457,8449437548705657290792),(458,14832804046),(460,117107988676660),(461,76473819184913245789143092),(463,57177356419080),(464,77077913330979720786182196),(465,128108608659496),(466,140199410892852),(467,1080925488924762133),(468,968374537145385126),(470,1139511873076510772),(471,30225470027841188217004036),(472,970583076095590595141503926313),(473,1148548762098712766),(476,73752924452052736723288116),(478,224858516865069),(481,999917328870719671),(482,454892702644117542),(484,8275532637153315603952261388664876),(485,132506789404712),(486,572004984988966930),(487,72846340952451042572828712),(490,1148557009375387855),(491,1819524074754662444),(492,38387232159431709312712722),(493,7859159749997756579892),(494,132503634845736),(495,68726725189685),(498,1148557000784543796),(500,1148557009307369524),(505,16979255380),(507,10773348923201055662101),(508,9408974522152426127423),(512,1040457422299242536),(513,69827176489039),(517,8449599695888791535749),(521,1148557009375371469),(527,77078356160951921304895701),(530,4575283472122811891761),(534,77078245457959033134047404),(553,495453140528439366),(606,12819292332),(608,77682892848727232232439986),(609,1148555359436914863),(616,1153061708313116862),(625,218254266122244),(626,131956697178221),(628,222652312633348),(629,3318039),(630,224851335888900),(632,3350799),(634,3173083187703512612868),(638,3252517),(639,3350821),(642,3252519),(643,4649007398023202455628),(646,4685941425713019543593),(648,217707194990636),(649,222105241501740),(650,224854020571180),(652,220458121805900),(655,8389378133),(657,8523849787),(662,3252549),(663,3318085),(666,3252551),(667,3318087),(669,222657145061452),(671,217711825903692),(672,16108011625),(673,3318111),(679,1148553160883421371),(681,15301681193),(682,33853944789819433645621292),(684,3285357),(685,1643868844672458756),(696,32989040254996),(750,69827377741886),(752,563009333223923780),(753,69825297276990),(754,46733271162933),(755,923346238124015764),(757,925758),(758,770125),(761,34088551882774),(763,712789),(764,9408839395470833500310),(768,508967237945262128),(773,69827377872958),(778,3320765255823988736044),(782,9408695262688423854230),(784,15301746793),(788,8523276336),(789,14295687315),(793,468430992873914404),(794,9335137996365948010660),(795,8523571262),(796,9335052421375286984858),(800,68726725238869),(811,32989040255012),(812,441397847553171511),(814,16980336855),(815,1080989269122424916),(816,34088551882790),(817,222105241526313),(822,69827377856604),(823,69822679785510),(825,140204578291884),(827,68727664943149),(828,925790),(830,335894),(837,563000534983155732),(838,8389304373),(839,127004800630824),(842,68725651431484),(843,68725181546556),(847,3691323399),(849,30240126844950),(850,47832446869511),(852,563017031214735452),(853,1148555359906676919),(855,9076770979996205498463),(857,491561),(858,1067415241476603952),(867,563017031214735420),(870,15435898921),(872,572025879736934494),(879,8523726907),(882,16106987561),(885,3136320334185749331972),(890,4575067281746565644332),(891,218256749289476),(892,224307956105297),(895,4648863265240792809516),(897,468408999554187305),(898,8523218991),(899,7583793193),(900,463901001410486280),(901,37480722248671019093557292),(902,9408965508355497582782),(903,224855832584200),(904,17114587340),(906,98530332310453589293457414),(907,4161200147),(909,8523571285),(910,1148557009375387838),(911,9408979020803647135934),(914,7583998029),(915,69822679752751),(918,1139548160517644476),(920,1148555360443424943),(924,8389304400),(925,9408965508355497320620),(928,38386863166017186210103340),(930,118209782145156),(932,8389361709),(933,8389361723),(936,5704589317),(939,57181517660239),(940,1135029716073300092),(944,968378385771675814),(947,37480832969669508069965873),(948,69825297080375),(949,8523595835),(951,9003002018100078477460),(953,14967038078),(954,8523825231),(956,3099287204209620992004),(957,108312969494662),(962,9408974522152426127550),(964,88255274419400942389723140),(965,222659628228684),(966,1024077),(972,1130507972356915350),(979,491565),(986,7010591510958125006983),(990,12282159236),(991,52232909922324),(996,8389533741),(1000,3557163053),(1002,468430988847120391),(1004,507945),(1005,69827377741879),(1006,9076838537839242788999),(1007,4169459613796068098093),(1009,572025879736934462),(1010,335892),(1013,69823015346224),(1014,69822679785494),(1015,1135039063399170237),(1017,508967238012370985),(1027,8389115957),(1030,8523251547150365376678),(1039,828762948495523990),(1042,1139548161053696104),(1045,69827377872983),(1054,5839044627),(1058,100617327526020),(1059,14315123789751604518916),(1060,16107995241),(1065,9261094287949012394078),(1073,2089231806845364757556692634476548),(1074,255033179546553315131432206357),(1075,68723436593188),(1081,224855966539780),(1082,68726724976693),(1085,68727060545581),(1087,222109872152620),(1089,37782363308677427955613740),(1090,28715198300638824630698028),(1092,15089900570890291265540),(1095,222105577119788),(1098,8389492795),(1100,69827176546359),(1103,55617340012335922936791142),(1104,7583752239),(1106,5922721126019523290836145675747332),(1109,468400752277233669),(1110,29140078370836),(1111,9408695262138332397718),(1122,563000534983155748),(1134,15435898981),(1135,3837386691973973352455),(1137,72846340961463739788607638),(1140,8818399452329718177942),(1149,139103053717710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x212005c00b012d 0x9c18185e506b2 0x1c1c8830b0016 0x17e2005c1630b26) (w 0x1dcc11b876108c2 0xc2c0038109096a 0x2c03780a50106 0x2c346801c8017)) (q (w 0x2fc288400b800e 0x4241c782f4804f 0xf4412285e0810b 0x3841aa83870716) (w 0xb5413d40bf86d6 0x59e1ea84d7028a 0x16b42d583b507c9 0x9fc072813482f7))) (q (q (w 0x7d413d834f0596 0xdac070830d033a 0xfa20d0c35108e2 0x2c0bd81a11092) (w 0x9020bdc5ad000e 0x14ec387888f009e 0x13e15982af04e6 0x43a05fc3a3017d)) (q (w 0x147c19982ad09ca 0x16ac19482ed0e72 0xca40058007017e 0x59c2d640bf82f6) (w 0x130a087c471081a 0x5ee238810508ae 0x5fc120867307f1 0xf4421981690302)))) (q (q (q (w 0xcfc14c85070c82 0x1ce41b083330556 0xca41e5840d096a 0x11c4206816705da) (w 0x1c05f800b021e 0xfda003c5a302c6 0x2254433820107a6 0xd040b784ff0a2a)) (q (w 0x2e10282430386 0x2161e5840d0109 0x1cea05fc28f0fdd 0x43e098823511d2) (w 0x187438680a70399 0x8342c940a783a2 0x43c05341678616 0x43e0b38162814f))) (q (q (w 0x1bdc45688a10a21 0x1bc15381d90ea2 0x43e003810f02cf 0x1c08783a70fc9) (w 0x29e22d80a6821f 0x112c22681f1115d 0xfec21483d103d6 0xcd20b7c48b03e6)) (q (w 0x8dc0f9816f082e 0x3941088593013e 0x5e4087835902df 0x3360668007078e) (w 0x16ac0668167000d 0xf1c1f240cd82c6 0xf82087c007019a 0x82c1a5851d0ab2))))) (q (q (q (q (w 0x10a414081430dea 0x79438683fb0c02 0xf1c38382410436 0x156c15d416782f2) (w 0xab40a1870b07c2 0x13420a1c6010852 0x86c0a183fb0eb2 0x9043a8836f0e4a)) (q (w 0x173c26d80010486 0x33425a8179021e 0x43e00383c705da 0xe940dd830b012d) (w 0x1c19281e101ca 0xd6408782ed019a 0x4740a587be812f 0x5c28386ff02b2))) (q (q (w 0x111c22d847d0d52 0x86c19f8299099e 0x9041b0836503f6 0x12d43e483330e0e) (w 0x1d2c0bc847305da 0x126426d8329078e 0x5e0668007012e 0x25e1aa82130771)) (q (w 0x5e0b180170b55 0x168a066c4990165 0x3c44524017802e 0xb34455815d02b2) (w 0x70c0cc820709fe 0xf1c0bc82410486 0x3c612782da81cb 0x16b2087c2650b59)))) (q (q (q (w 0x5641e281410e3a 0x1bc12181170dfe 0x86c00b84b5054e 0xaa42d64141800e) (w 0x5c000824303f6 0x5060a080070bee 0xb741ef80cb0535 0x1c434a82d7118a)) (q (w 0x108c10283290d16 0x1c60a08007002e 0x72c0ac84ff1149 0x81c19982990dfe) (w 0x1d4439c851f06de 0xca43a582d10486 0xcc05d80968287 0xbd40a88111074a))) (q (q (w 0x7fc37f8359013e 0x90c19282d1040e 0x12d417685930322 0x50403880070436) (w 0x12d42fb81428067 0x2ee00380170846 0x1c1df85f70b7d 0x50c2fb83248287)) (q (w 0x50401985930176 0x9a019c071000e 0x874003806f115a 0x97a013c0330442) (w 0x135c38f83d5028a 0x5c01385ad08e6 0xa142aa40278436 0xb741ef8697034a)))))) (q (q (q (q (q (w 0x211a038c205030a 0xf241b240bb8492 0x87428a833306c2 0x81c0a0c3290442) (w 0xbb4000824306de 0x874110802700e2 0x1c00b84230066 0x61c065826a804f)) (q (w 0x3c110821d030a 0x1c241df80f3023a 0x4bc1d880ba8197 0x16f205dc221043a) (w 0x32c05d802f071a 0x1c24079811d001e 0x17dc08785ad077e 0x86c00b8423096a))) (q (q (w 0x3e0138033000e 0x1c40a0836f0001 0x6b42fb821d0442 0x5c2118033001e) (w 0xcb42aa400f800e 0x902013c4a1093e 0x5dc003400f801e 0x352003c5a3001e)) (q (w 0x3e110821d040a 0x61407b82470149 0x7f414b8863005f 0x16a406b80f70406) (w 0x1a019c1850b56 0x136c038c5ab053e 0x150403840bb8a82 0xa541c180fe8197)))) (q (q (q (w 0x109c18f834d09ca 0x1c25a836506c6 0xf6a06ac5ab05da 0xc5c07081fb00fe) (w 0x3540e386f90b4e 0x19dc44785150a86 0x134422d847d07f6 0x1c10d821d099e)) (q (w 0x228425a877308e6 0x32c2f585ab0b5a 0x9642d585930066 0x2092019c5410176) (w 0x1c233848b0a82 0x114c05e85c68177 0x97401a83fb018e 0x8dc04f83c30d56))) (q (q (w 0xb1424580bb0b9a 0x2cc2a08033000e 0x107a019c3590066 0x11cc20983d505c6) (w 0x15c40fe802e806b 0x1a42d4402f852e 0x164c173829700ce 0xcc00380350b5a)) (q (w 0x2ee01a800680d3 0x16b2036c25700d9 0x2f601980bb8176 0x31e07083810251) (w 0x53c1ed80c30741 0xa3c1ee81fb0bce 0x9fc081804d0522 0xdb415c85a701fe))))) (q (q (q (q (w 0x12d413d828b0672 0x108c162847305da 0x1c011807f06a6 0xa40ad404d815e) (w 0x1b415c85a70696 0x13414a809d0012 0x11cc17684b5015e 0x164c2118007058a)) (q (w 0x1a401980bd0b52 0x11cc05381d4809b 0x11f43634069813e 0x1ac1a08785075e) (w 0x201c10282e70436 0x164c2d585ad060a 0x12036c0710066 0x17c31c827b07de))) (q (q (w 0xdac24588fb00b2 0xe1c0a38126800b 0x1640cd813501ba 0x106426381df0012) (w 0x3b418383ab04da 0x11cc2f986610106 0x1c2358401058a 0x136c137821b06d6)) (q (w 0x21241b5819d000a 0x11cc03683b50b26 0x160038033058a 0x1a8c10d80ed0259) (w 0x99c18380830be6 0x1c1628473082e 0x22bc136884480b3 0x4242398745060e)))) (q (q (q (w 0x94c011827a80bf 0x2da036c07d0ede 0x9b40b6800907ea 0x17c1838235045e) (w 0x122c16284730e8a 0x119c47d806d11f6 0x2cc00380050066 0x99c1e1405f800a)) (q (w 0x1c01982c500be 0x94c13d4005800a 0x8c1ca80ff0012 0xb1423987dd015e) (w 0x1600380050066 0x11cc13380c5060d 0xb14002841703e6 0x16b2002c0070066))) (q (q (w 0xba43c24033806a 0xce414480650436 0xfb421982e7100e 0x164c02c802304f6) (w 0x1c1e580350176 0x11cc2a7813507ba 0x134002817b081a 0x674024827a80b3)) (q (w 0xf6c03d845f0f0a 0x2bc011837b0012 0x1fc23982c50fba 0x5ec2a7813501b6) (w 0x164026840d0796 0x1c002803508e6 0x1e6407187448047 0x1054080842d0766))))))) (q (q (q (q (q (q (w 0x102a026c3810266 0xd9c1ce405980fa 0x13540cb83fb0982 0x3a40268673026a) (w 0x141628473045e 0xbe2026c00708d6 0x11ac1c0804d07ce 0x7e41b383690b92)) (q (w 0x8dc00280350b9e 0xb1404f83c304ba 0x7e42d4404d800e 0x21d400a804b06e6) (w 0x1bfc43382010906 0x90c11f81550682 0x8dc0de84b5040a 0xf0c12e80050846))) (q (q (w 0x13404f8007058a 0x8c00280850046 0x16b446e80f88097 0x1401a8423096a) (w 0x12c01181bd000e 0xecc10d8806809b 0x103408483ab0b5a 0x11cc02583b5009a)) (q (w 0x1c0118005006a 0xd4c1cc8148800b 0x240408388806b 0x77405080350132) (w 0x8c00283530322 0x16b2002c473000e 0x1400386e5053e 0x3c08a40238b56)))) (q (q (q (w 0x3e01180050b26 0x5e4120821b00d1 0x8e002800f0226 0x6f42d6817902dd) (w 0x16ac01180050dca 0xcc00780cd001e 0x814359400f800e 0x3e00780050047)) (q (w 0x16b4016c1e10059 0xce0078005000e 0x6c2d581670b51 0xcc2d6848b037e) (w 0x1f6200dc00f000a 0x1e12019c1770e06 0x7ec10d86cd036a 0x1fc35987d90066))) (q (q (w 0x3c24c800703c2 0x6e00285930036 0xbd40768047073d 0xbb419286cd0322) (w 0xd64007801b000a 0x14ec1eb8740800b 0x3c04d87d0801f 0x93a007c76b0bda)) (q (w 0x1bac29682db01a6 0xafc193853f0f16 0x16bc1a4806f06ca 0x6c1ae827c8037) (w 0x6e03785af0692 0x16bc1b182af001d 0x44012801b000a 0x1c6c03781d90156))))) (q (q (q (q (w 0x3e00285a30b5e 0xf0a008c0050b5d 0xcfc11981110072 0x116c42981d503ae) (w 0x7da00dc47b08b2 0xe8c1c3403388b6 0xe61ab808a806b 0x14403b840b0011)) (q (w 0x1f72025c3a306d6 0x22417f404d88ee 0xbaa02fc2230fda 0x11ac01a4069888e) (w 0x424471403586d6 0x8fc3d3887e80db 0x1c608381d080df 0xbc203dc32b1105))) (q (q (w 0x88c33786290e4e 0x2b437b84f8810b 0x89c0f683430be6 0x195c00a84870ed2) (w 0x560c281a700ce 0x12e2045c13b0fbd 0x173a04cc3ff0692 0xa5c02f409b829a)) (q (w 0x29e08081d280bf 0x1682056c04d0011 0x1e62059c597000a 0x8640b6827b0092) (w 0x126098809f0cba 0xe5409a80b90549 0x3441b581ef020a 0x175c00285c2816f)))) (q (q (q (w 0x2de23b80b68173 0x1c1205dc18510c9 0x7f40c140bd82a6 0x61407b826a8187) (w 0x32e125859e818b 0x1f422b80510011 0x4c4315804902da 0x12604f806d07d6)) (q (w 0x146101837d0fd5 0xc7400482330f69 0x1b6315833b00b2 0xcda03ec0f50149) (w 0x3360be8679056a 0x108c2d7829f002d 0x169200bc0cd0172 0xb3c02440b98022))) (q (q (w 0x16b400785930d1e 0x16a42d280498796 0x2e400b805d0b56 0x164c315804a802f) (w 0x52025c05f0c42 0x16aa00ac08503fa 0x3c024833b0096 0x16a400b80150b5a)) (q (w 0x562d280050b5e 0xbb400bc01d0135 0x80c3d34015802a 0xac08d4015802a) (w 0x11c05486b302ee 0x543f28067026e 0xf3200ac0050b5e 0x5a00ec347010e)))))) (q (q (q (q (q (w 0x7f40624015802a 0x88c3f68051047e 0x5e00282970b5e 0xae00a83bb0199) (w 0x1e241b4875701f5 0x141404980430312 0x1444275853709fa 0x294055807d0a26)) (q (w 0x22023c0c3022e 0xe0c2058039013a 0x68c0374049858a 0x169c014863309d2) (w 0x19743b782450092 0x164c23d833b012a 0x1ac03282c508ce 0xbb405e804700ce))) (q (q (w 0x7ec0194029802e 0xf3c0c483a9034e 0x24021810709ea 0xcec31583e300b2) (w 0xbb42c985ab0572 0x2ac012803d076a 0x1243b74025814a 0x1974315802500ca)) (q (w 0x164c15c847b0676 0x119c00b83910052 0x16bc00780150056 0x72405a4017800a) (w 0x7f405d4017802e 0x960c280f70406 0x195c09c821d0175 0xbc0128243047e)))) (q (q (q (w 0x16a012c18501ee 0x23c1ec4029800e 0x6c036402b877e 0xe442c985a7013e) (w 0x44c01580cf001e 0x3e00b8015050e 0x5c007801d0b49 0x57435a81ea801f)) (q (w 0x7ec10181fd0dfe 0x17040bc87070482 0xcec05985c50382 0xa4012801908ce) (w 0x5c00783bf0022 0x10e4134400f802a 0x88c44c8057097e 0x5e1f985a4802b))) (q (q (w 0x16b200dc0070b5d 0xcbc336400f801e 0x182c2ee863702ae 0xa609e800e803b) (w 0x1c2dd402b8172 0x874033803e805f 0x201c10281a9052e 0xa2438840338682)) (q (w 0x1e1420683cb0866 0xd4172806909ca 0x12642d483090b5e 0x19418f80c907a2) (w 0x804149886710ea 0x5540b480330dfe 0x201c12183410436 0xbb42fb802f040a))))) (q (q (q (q (w 0xa600780290056 0xd8a019c32b0455 0x2a201fc34501de 0x2224439843f11be) (w 0xc8c01982610356 0xfc033806b0656 0xfc1db80f8807f 0x80414980250016)) (q (w 0xd0401281550dfe 0x4f410288070486 0x8c00780290056 0x642d6400b801e) (w 0xb4c00b85ac801f 0x8e26c8330802f 0x115c00582170e59 0x3841f183810c6a))) (q (q (w 0x8a012c00b0b5a 0x16b4012800b000a 0x162d680190b4a 0x8e00581bd0059) (w 0xb1412b80390159 0x1401185ac804b 0xf0c01b83708047 0x11ec16282570072)) (q (w 0x3f40058191097a 0xa6005819100c2 0xb14170803905f9 0x2c03c80810012) (w 0x39c0d7839a8057 0xac19d831b0962 0x204004810b06fe 0xf8c04f802900f2)))) (q (q (q (w 0x164c0c8847b06aa 0xa600585ad0046 0x5cc158808b0499 0x1b7c3f9816b0e0e) (w 0xa42d583fd02f2 0x2e408686cd0b52 0x16b400c836f0046 0x1600b800b000a)) (q (w 0xe8c01a80bf0715 0x384002849906aa 0x100c0ed40178016 0x2dc23f85a90047) (w 0x16ac00285a50172 0x67c04c82548053 0x1b44113822908fe 0x17400287e307fa))) (q (q (w 0x654012402b8052 0x16a41b5801703c6 0xac1da83bb0b4a 0x2c014842301c2) (w 0x14c0ed40178172 0xf72012c47f0446 0x3841aa80c70326 0x63407685ab0016)) (q (w 0x19401e86a500e6 0xb4c05280a9001a 0xa60058017011a 0x70c29d82cd02bd) (w 0x1a9403982c1053a 0x228409280a9001a 0x2c04680a3014a 0xa400b82d3000a)))))))) (q (q (q (q (q (q (w 0x148c0b28282802f 0x2e42d4850d02d6 0xa634f81ad0d9a 0x5ac29182a10fb5) (w 0xe440d680b908fe 0x2e2014c0050052 0x5c01481790c52 0x20f414e87148053)) (q (w 0x14d427182c1031a 0x2c40d68511011a 0x23404880c1001a 0x164c00b8029000a) (w 0x77403f8392802f 0x11fc01140298016 0xc00285a90172 0x712011c0170016))) (q (q (w 0x1552015c82b0a46 0x1d2c1b2849d0502 0x1cc423e8069063e 0x16bc23a83a502a2) (w 0x944163827b0056 0xdbc21185a90612 0x25c176800306aa 0x140d6807f0322)) (q (w 0x2c00b80290046 0xac07285aa8057 0x5c0148023000a 0x5e2d180058016) (w 0xc8427180430e1d 0x7a43b487750a7e 0x4ec19483270dea 0x13c1b240238016)))) (q (q (q (w 0x1c9c09d80890046 0x1c6c0c5823f0e2e 0x16bc011c2230c52 0x164c0028017000e) (w 0xae00581b28053 0x6ea016c00b036d 0x2c04040358016 0xe60058352806f)) (q (w 0x64201ec00b06a9 0x2c06c403f8016 0x11e00582168087 0xdd2024c00b0291) (w 0x2c1bd404b8016 0x14600580ae809f 0x1ca02bc00b0de9 0x2c3bc40598016))) (q (q (w 0x6005800080b7 0x7a02fc00b0709 0x2c08f401f8016 0x19e00583ac80c3) (w 0xa034c00b00e9 0x2c07e40038016 0x1b600582de80d7 0x772037c00b01bd)) (q (w 0x2c06d40738016 0x1e6005837680eb 0x63a03ec00b0725 0x2c050407f8016) (w 0x7fc103812a8017 0xee01d85dd0c16 0x20615b86af0bc5 0x86c0e88101009d))))) (q (q (q (q (w 0x7ec0528083047e 0x1cc03e806500f2 0xaf4078404f8052 0xbec11c84e9064e) (w 0x10403040658a5e 0x198c288806509fa 0x5c027836f02e2 0x4fc032887e80c3)) (q (w 0x90c090811d0082 0x87c3b080ed00c2 0x5ac01f836f0436 0xefc01480170ea2) (w 0xd2416c4041809e 0x12c418f836506c2 0x8fc040820903f6 0x1c6c23d803d06de))) (q (q (w 0x1041f180170052 0x27c002830b0b56 0x15a002c5ad0052 0x142d4403d843e) (w 0xbb405c80290006 0x47409f803c800b 0x90410d876101da 0xfc1e3824302d6)) (q (w 0x1402781790052 0xcb407840058022 0xbec2748239057a 0x8ec01d403d86de) (w 0x144c01e87d50246 0x144427e80430a5a 0x11fc1b780270ea2 0x5c0b58523035a)))) (q (q (q (w 0x13c00186cd009e 0x48c01e40038052 0x10c0018179078e 0x144428984fd0a5a) (w 0x6b4291816b0ea2 0x44027801706de 0x5a001c5a5000a 0x16b2001c0030bee)) (q (w 0xc2d34005804a 0x1d9c21283648023 0x1741cb801106f2 0x1343bd806c802f) (w 0x5c1da82b9071e 0x14c076833f07f6 0x121c0f3876905de 0x1c9c31b813b00ae))) (q (q (w 0xb140008629047e 0x1ac00182450446 0x1424c8051008e 0x4c28c40058b26) (w 0xb0c18984f109da 0x19641b4805c8027 0x121c3b487750026 0x18dc044813b00ae)) (q (w 0x62c11f87170e4e 0x142d140138482 0x88c0128012800b 0x400285970b7a) (w 0x7c00440058006 0x122009c03900d2 0x4039800b00ee 0xc04f847b0072)))))) (q (q (q (q (q (w 0xb200fc5a3002f 0x9e01c803700de 0x4a002c01f0009 0x74408081070422) (w 0x1cc01f807f097a 0x1600285a48027 0xf4c43d88950039 0xff40ba8014803b)) (q (w 0x212402e88a10482 0xc00084230446 0x5c00ac0050b26 0x4240b085b4802f) (w 0x7540eb821b01da 0x197c0008073013e 0x14211847b002e 0x5e0018015007e))) (q (q (w 0x148c04c822500f5 0x11fc00e830f0cee 0x9c3de80130b86 0x16f41e0800100e6) (w 0x5401f80170b62 0x164a002c003000a 0x12f2002c0050046 0x1440ea8009006a)) (q (w 0x1cc23d803f013e 0x1400080098016 0x1c2000c5a50006 0x12c03384bd0f7a) (w 0x154000400580fe 0x88c1e5825a8017 0x2c00c80010b6a 0xa3400085f70b5a)))) (q (q (q (w 0x2e01280010b5a 0x17c0398101103d 0x1cc01f80270f7a 0x1cc00285ac8027) (w 0x400582ed0196 0x11fc3ba81da800b 0x3c0004005800a 0x8f2005c0010232)) (q (w 0x11fc1078063035a 0x2c0028001068e 0x41a38678800b 0x1605c8001800a) (w 0x2e000801b001e 0xc8c01983bd0c29 0xd843a48884801f 0xd2c3ab878d001e))) (q (q (w 0x164c1db83690182 0x2e00280110016 0x1cc01f8235014d 0x4c005400f88ea) (w 0x17dc00485c48023 0x2c008802f000e 0xfc02f40098002 0x16ba005c00f00e6)) (q (w 0xa74010400f8002 0x164160883d031a 0x2a400680450d4a 0xb4c004808d014a) (w 0x164c002800f000e 0x17440058006800b 0xc403b400b8002 0x1d4015802d01d6))))) (q (q (w 0x3c003822f0072 0x2c084889f101a 0x14039803f0012 0x22ac02d40058002) (w 0x143f2867d02ee 0xc05c85530162 0x61698001000a 0x8007001d)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h58 h59 h60 h64 h78 h79 h80 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u8 := (R (R (R Z3906 u36 36) u72 72) u100 100)
  have u12 := (R (R (R Z3928 u36 36) u76 76) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u48 := (R (R (R Z4105 u36 36) u100 100) u112 112)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1507,Z2815,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z505,(R u37 Z1908 37),(R u57 Z3111 57),Z505⟩,⟨Z967,Z2219,Z3498,Z967⟩,⟨Z1221,Z2580,Z4032,Z1221⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1558 32),(R Z2856 u117 117),(R u65 Z70 65)⟩,⟨Z558,(R u37 Z1972 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z558⟩,⟨(R (R Z1014 u28 28) u148 148),(R u48 Z2330 48),Z3608,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1296,(R (R Z2618 u59 59) u179 179),Z4064,Z1296⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2927 57),(R u12 Z149 12)⟩,⟨(R u78 Z722 78),(R u57 Z2080 57),Z3239,(R u78 Z722 78)⟩,⟨(R u21 Z1084 21),(R u48 Z2383 48),Z3666,(R u21 Z1084 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u60 Z2658 60),Z4129,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z450 65),Z1785,(R u121 Z2944 121),(R u65 Z450 65)⟩,⟨Z924,Z2158,Z3319,Z924⟩,⟨(R u85 Z1166 85),(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3821,(R u85 Z1166 85)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z2778 u53 53),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1518,(R Z2830 u53 53),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z520 12),(R u101 Z1932 101),(R Z3129 u53 53),(R u12 Z520 12)⟩,⟨Z971,(R (R (R (R Z2274 u76 76) u100 100) u112 112) u124 124),Z3505,Z971⟩,⟨(R u57 Z1245 57),Z2590,Z4039,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z92 1),Z1571,(R (R Z2881 u64 64) u184 184),(R u1 Z92 1)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3205,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1038,(R u48 Z2341 48),Z3632,Z1038⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2641,(R (R Z4107 u36 36) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u78 Z293 78),Z1732,(R u121 Z2932 121),(R u78 Z293 78)⟩,⟨Z883,(R u121 Z2100 121),Z3257,Z883⟩,⟨(R u85 Z1107 85),(R u48 Z2390 48),Z3706,(R u85 Z1107 85)⟩,⟨Z1372,Z2674,Z4146,Z1372⟩⟩,⟨⟨(R u12 Z463 12),Z1809,(R u121 Z2979 121),(R u12 Z463 12)⟩,⟨Z929,Z2168,Z3325,Z929⟩,⟨Z1182,(R u57 Z2490 57),Z3854,Z1182⟩,⟨(R u21 Z1456 21),Z2793,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u78 Z1536 78),Z2839,(R u1 Z39 1)⟩,⟨Z532,(R u101 Z1938 101),(R u121 Z3143 121),Z532⟩,⟨(R Z985 u81 81),(R u37 Z2284 37),Z3521,(R Z985 u81 81)⟩,⟨(R u121 Z1265 121),Z2594,Z4049,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z116 65),(R u79 Z1595 79),Z2907,(R u65 Z116 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u48 Z2025 48),Z3209,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1060 85),Z2361,Z3641,(R u85 Z1060 85)⟩,⟨Z1335,Z2645,Z4114,Z1335⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u136 136),Z1755,(R u121 Z2936 121),(R (R (R u8 Z375 8) u16 16) u136 136)⟩,⟨Z899,(R Z2112 u97 97),Z3261,Z899⟩,⟨Z1129,(R u79 Z2421 79),Z3755,Z1129⟩,⟨Z1388,Z2753,Z4153,Z1388⟩⟩,⟨⟨Z479,(R (R Z1814 u97 97) u100 100),(R u121 Z3036 121),Z479⟩,⟨Z944,Z2185,Z3390,Z944⟩,⟨(R u32 Z1193 32),Z2547,Z3872,(R u32 Z1193 32)⟩,⟨(R u85 Z1482 85),Z2797,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u78 Z1546 78),Z2850,(R Z61 u130 130)⟩,⟨Z554,(R u37 Z1960 37),Z3158,Z554⟩,⟨Z1001,(R u101 Z2320 101),Z3560,Z1001⟩,⟨(R u121 Z1277 121),Z2610,Z4057,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1599 79),(R u57 Z2923 57),(R u65 Z130 65)⟩,⟨(R u78 Z654 78),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z654 78)⟩,⟨(R u21 Z1077 21),(R u78 Z2373 78),Z3651,(R u21 Z1077 21)⟩,⟨Z1339,Z2651,Z4122,Z1339⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1760 u97 97) u100 100),(R u121 Z2940 121),(R u65 Z434 65)⟩,⟨(R Z908 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),(R u79 Z2427 79),Z3814,(R u21 Z1140 21)⟩,⟨Z1392,Z2767,Z1392,Z1392⟩⟩,⟨⟨Z495,(R u101 Z1895 101),(R u121 Z3040 121),Z495⟩,⟨Z956,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3445,Z956⟩,⟨(R u32 Z1200 32),(R (R Z2562 u58 58) u178 178),Z4023,(R u32 Z1200 32)⟩,⟨Z1496,(R Z2803 u117 117),Z1496,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1511 32),Z2823,(R u65 Z19 65)⟩,⟨Z512,(R u37 Z1910 37),(R u57 Z3112 57),Z512⟩,⟨Z968,Z2220,Z3500,Z968⟩,⟨Z1235,Z2586,Z4033,Z1235⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1560 32),Z2859,(R u65 Z71 65)⟩,⟨(R u12 Z567 12),(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u12 Z567 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u48 Z2332 48),Z3610,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1305,Z2627,(R (R Z4103 u36 36) u100 100),Z1305⟩⟩,⟨⟨(R u12 (R u8 Z152 8) 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2928 57),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u80 (R u79 Z753 79) 80),(R Z2086 u33 33),Z3242,(R u80 (R u79 Z753 79) 80)⟩,⟨(R u21 Z1085 21),(R u48 Z2385 48),Z3668,(R u21 Z1085 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2660,Z4131,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z455,(R (R Z1787 u33 33) u36 36),(R u121 Z2945 121),Z455⟩,⟨Z925,Z2164,Z3321,Z925⟩,⟨(R u85 Z1168 85),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3823,(R u85 Z1168 85)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z2790,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R Z1525 u14 14),(R Z2832 u53 53),Z35⟩,⟨(R u12 Z521 12),(R u101 Z1933 101),(R u121 Z3132 121),(R u12 Z521 12)⟩,⟨Z979,(R (R (R (R Z2275 u76 76) u100 100) u112 112) u124 124),Z3506,Z979⟩,⟨(R u57 Z1248 57),Z2591,Z4042,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1579 u15 15),(R (R Z2884 u64 64) u184 184),(R u1 Z102 1)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z2011,Z3206,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1040,(R u48 Z2343 48),Z3633,Z1040⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2642,(R (R Z4110 u36 36) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1733 u33 33) u36 36),(R u121 Z2933 121),(R (R Z326 u5 5) u15 15)⟩,⟨Z894,(R u121 Z2102 121),Z3258,Z894⟩,⟨(R u85 Z1109 85),Z2394,Z3742,(R u85 Z1109 85)⟩,⟨Z1375,Z2677,Z4147,Z1375⟩⟩,⟨⟨(R u12 Z473 12),Z1810,(R u121 Z2980 121),(R u12 Z473 12)⟩,⟨(R Z934 u81 81),Z2169,Z3326,(R Z934 u81 81)⟩,⟨(R u32 Z1187 32),(R u121 Z2516 121),Z3866,(R u32 Z1187 32)⟩,⟨(R u21 Z1458 21),Z2794,(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u78 Z1543 78),Z2840,(R u1 Z40 1)⟩,⟨(R Z538 u15 15),(R u101 Z1939 101),(R u121 Z3144 121),(R Z538 u15 15)⟩,⟨Z989,(R u37 Z2287 37),Z3524,Z989⟩,⟨(R u121 Z1268 121),Z2600,(R (R Z4053 u36 36) u100 100),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u79 Z1596 79),Z2908,(R u65 Z126 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u48 (R u8 Z2026 8) 48),Z3210,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1066 85),(R u78 Z2362 78),Z3644,(R u85 Z1066 85)⟩,⟨Z1336,Z2646,Z4116,Z1336⟩⟩,⟨⟨Z406,Z1756,(R u121 Z2937 121),Z406⟩,⟨Z901,Z2117,Z3262,Z901⟩,⟨(R u21 Z1130 21),(R u79 Z2424 79),Z3756,(R u21 Z1130 21)⟩,⟨Z1389,Z2764,Z4163,Z1389⟩⟩,⟨⟨(R Z484 u14 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3037 121),(R Z484 u14 14)⟩,⟨Z945,Z2188,Z3412,Z945⟩,⟨(R u32 (R u8 Z1196 8) 32),Z2548,Z4017,(R u32 (R u8 Z1196 8) 32)⟩,⟨(R u85 Z1488 85),Z2798,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1553,Z2851,(R u65 Z63 65)⟩,⟨(R u79 Z555 79),(R u37 Z1961 37),Z3168,(R u79 Z555 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z2322 101),Z3598,(R (R Z1010 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),Z2613,Z4058,(R u121 Z1280 121)⟩⟩,⟨⟨Z139,(R u32 Z1608 32),(R u57 Z2924 57),Z139⟩,⟨(R u80 (R u78 Z698 78) 80),(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u21 Z1078 21),(R u78 Z2374 78),Z3661,(R u21 Z1078 21)⟩,⟨Z1340,(R u60 Z2652 60),Z4123,Z1340⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1761 u97 97) u100 100),(R u121 Z2941 121),(R u65 Z441 65)⟩,⟨Z920,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3316 u96 96) u112 112) u124 124),Z920⟩,⟨(R u21 Z1142 21),(R u79 Z2428 79),Z3816,(R u21 Z1142 21)⟩,⟨Z1393,Z2768,Z1393,Z1393⟩⟩,⟨⟨(R u78 Z502 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3041 121),(R u78 Z502 78)⟩,⟨(R Z957 u17 17),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488,(R Z957 u17 17)⟩,⟨(R u8 Z1201 8),(R (R Z2563 u58 58) u178 178),Z4024,(R u8 Z1201 8)⟩,⟨Z1500,Z2806,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1513 32),Z2824,(R u65 Z21 65)⟩,⟨(R u12 Z515 12),(R u37 Z1911 37),(R u57 Z3117 57),(R u12 Z515 12)⟩,⟨Z969,Z2221,Z3501,Z969⟩,⟨(R u57 Z1239 57),Z2588,Z4034,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1562 32),Z2875,(R u1 Z90 1)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u101 Z1997 101),Z3192,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1036,Z2335,Z3612,Z1036⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2630,(R (R Z4104 u36 36) u100 100),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 Z155 12),Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z155 12)⟩,⟨(R u80 (R u79 Z756 79) 80),(R u121 Z2093 121),Z3251,(R u80 (R u79 Z756 79) 80)⟩,⟨(R u85 Z1104 85),(R u48 Z2387 48),Z3670,(R u85 Z1104 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u60 Z2662 60),Z4132,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z459,(R (R Z1788 u33 33) u36 36),(R u121 Z2977 121),Z459⟩,⟨Z926,Z2165,Z3322,Z926⟩,⟨(R u85 Z1170 85),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3824,(R u85 Z1170 85)⟩,⟨(R u21 Z1449 21),Z2791,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z1532 78),Z2837,(R u1 Z37 1)⟩,⟨(R u12 Z522 12),(R u101 Z1936 101),(R u121 Z3137 121),(R u12 Z522 12)⟩,⟨Z980,(R u37 Z2278 37),Z3517,Z980⟩,⟨(R u57 Z1251 57),Z2592,Z4043,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1591 79),(R (R Z2885 u64 64) u184 184),(R u1 Z103 1)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u48 Z2019 48),Z3207,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1044 21),Z2346,Z3635,(R u21 Z1044 21)⟩,⟨Z1325,Z2643,(R (R Z4112 u36 36) u100 100),Z1325⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1734 u33 33) u36 36),(R u121 Z2934 121),(R u79 Z343 79)⟩,⟨Z896,(R u121 Z2106 121),Z3259,Z896⟩,⟨(R u85 Z1111 85),(R Z2408 u15 15),Z3746,(R u85 Z1111 85)⟩,⟨Z1381,Z2680,Z4150,Z1381⟩⟩,⟨⟨(R u12 Z474 12),Z1811,(R u121 Z2981 121),(R u12 Z474 12)⟩,⟨Z936,Z2170,Z3327,Z936⟩,⟨(R u32 (R u8 Z1190 8) 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3868,(R u32 (R u8 Z1190 8) 32)⟩,⟨(R Z1470 u157 157),Z2795,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1544,Z2841,(R u1 Z43 1)⟩,⟨(R u79 Z550 79),Z1958,(R u121 Z3150 121),(R u79 Z550 79)⟩,⟨Z990,(R u37 Z2290 37),Z3525,Z990⟩,⟨(R u121 Z1271 121),Z2606,Z4054,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1597,Z2909,(R u65 Z127 65)⟩,⟨(R u78 Z650 78),(R u48 (R u8 Z2031 8) 48),Z3211,(R u78 Z650 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u78 Z2365 78),Z3645,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1337,Z2647,Z4117,Z1337⟩⟩,⟨⟨(R u1 Z408 1),Z1757,(R u121 Z2938 121),(R u1 Z408 1)⟩,⟨Z903,Z2135,Z3263,Z903⟩,⟨(R u21 Z1131 21),Z2425,Z3810,(R u21 Z1131 21)⟩,⟨Z1390,Z2765,Z4164,Z1390⟩⟩,⟨⟨(R u78 Z491 78),(R u101 Z1889 101),(R u121 Z3038 121),(R u78 Z491 78)⟩,⟨Z946,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427,Z946⟩,⟨(R u32 Z1197 32),Z2551,Z4018,(R u32 Z1197 32)⟩,⟨(R u85 Z1490 85),Z2799,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1554 32),Z2852,(R u65 Z64 65)⟩,⟨(R u79 Z556 79),(R u37 Z1969 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z556 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2325,Z3602,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1282 u81 81),(R (R Z2615 u59 59) u179 179),Z4061,(R Z1282 u81 81)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u57 Z2925 57),Z141⟩,⟨(R u80 (R u78 Z700 78) 80),(R u57 Z2074 57),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u21 Z1080 21),(R u78 Z2375 78),Z3663,(R u21 Z1080 21)⟩,⟨Z1341,Z2654,Z4125,Z1341⟩⟩,⟨⟨(R u65 Z447 65),Z1765,(R u121 Z2942 121),(R u65 Z447 65)⟩,⟨Z922,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317,Z922⟩,⟨(R u21 Z1144 21),(R u48 Z2437 48),Z3817,(R u21 Z1144 21)⟩,⟨Z1422,(R Z2776 u53 53),Z1422,Z1422⟩⟩,⟨⟨(R u78 Z503 78),(R u37 Z1906 37),Z3105,(R u78 Z503 78)⟩,⟨(R Z959 u17 17),Z2217,Z3491,(R Z959 u17 17)⟩,⟨(R u32 (R u8 Z1202 8) 32),(R (R Z2565 u58 58) u178 178),Z4026,(R u32 (R u8 Z1202 8) 32)⟩,⟨(R u32 Z1501 32),Z2811,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1515 32),(R Z2829 u53 53),(R u65 Z25 65)⟩,⟨(R u12 Z516 12),(R u37 Z1913 37),(R u57 Z3118 57),(R u12 Z516 12)⟩,⟨Z970,Z2222,Z3503,Z970⟩,⟨(R u57 Z1242 57),Z2589,(R (R Z4038 u36 36) u100 100),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z91 1),Z1566,(R (R Z2880 u64 64) u184 184),(R u1 Z91 1)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1998 101),Z3193,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1037,(R u48 Z2340 48),Z3613,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2639,(R (R Z4106 u36 36) u100 100),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z1729,(R u121 Z2931 121),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u79 Z776 79),(R u121 Z2096 121),Z3252,(R u79 Z776 79)⟩,⟨(R u85 Z1106 85),(R u48 Z2388 48),Z3703,(R u85 Z1106 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u60 Z2665 60),Z4144,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u12 Z462 12),Z1808,(R u121 Z2978 121),(R u12 Z462 12)⟩,⟨Z927,Z2166,Z3323,Z927⟩,⟨Z1180,Z2488,Z3825,Z1180⟩,⟨(R u21 Z1452 21),Z2792,(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,Z2838,(R u1 Z38 1)⟩,⟨Z528,(R u101 Z1937 101),(R u121 Z3138 121),Z528⟩,⟨Z982,(R u37 Z2281 37),Z3519,Z982⟩,⟨(R Z1256 u17 17),Z2593,Z4046,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z104 1),Z1592,Z2887,(R u1 Z104 1)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u48 (R u8 Z2020 8) 48),Z3208,(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2354 u14 14),Z3639,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1328,Z2644,(R (R Z4113 u36 36) u100 100),Z1328⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z1735 u33 33) u36 36),(R u121 Z2935 121),(R u8 Z372 8)⟩,⟨Z898,(R u121 Z2109 121),Z3260,Z898⟩,⟨Z1128,Z2420,Z3752,Z1128⟩,⟨Z1384,Z2686,Z4152,Z1384⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z1813 u97 97) u100 100),(R u121 Z2982 121),(R u12 Z475 12)⟩,⟨Z941,Z2181,Z3328,Z941⟩,⟨(R u32 Z1191 32),Z2541,Z3871,(R u32 Z1191 32)⟩,⟨(R u85 Z1475 85),Z2796,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u78 Z1545 78),Z2849,(R u1 Z44 1)⟩,⟨(R u79 Z551 79),(R u37 Z1959 37),(R Z3155 u117 117),(R u79 Z551 79)⟩,⟨Z992,(R u101 Z2310 101),Z3557,Z992⟩,⟨(R u121 Z1274 121),Z2607,Z4055,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1598 79),Z2911,(R u65 Z129 65)⟩,⟨(R u78 Z651 78),Z2064,Z3231,(R u78 Z651 78)⟩,⟨Z1076,Z2372,Z3649,Z1076⟩,⟨Z1338,(R u60 Z2649 60),Z4120,Z1338⟩⟩,⟨⟨(R u1 Z421 1),Z1758,(R u121 Z2939 121),(R u1 Z421 1)⟩,⟨(R Z906 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3292,(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),(R u79 Z2426 79),Z3813,(R u21 Z1133 21)⟩,⟨Z1391,Z2766,Z4167,Z1391⟩⟩,⟨⟨(R u78 Z492 78),(R u101 Z1891 101),(R u121 Z3039 121),(R u78 Z492 78)⟩,⟨Z954,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428,Z954⟩,⟨(R u32 (R u8 Z1199 8) 32),Z2560,(R (R Z4022 u36 36) u100 100),(R u32 (R u8 Z1199 8) 32)⟩,⟨(R u85 Z1493 85),(R Z2802 u117 117),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 Z1557 32),(R Z2855 u117 117),(R u65 Z69 65)⟩,⟨(R u79 Z557 79),(R u37 Z1970 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z557 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2329,Z3604,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,(R (R Z2616 u59 59) u179 179),Z4063,Z1288⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u57 Z2926 57),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u80 (R u78 Z701 78) 80),(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u80 (R u78 Z701 78) 80)⟩,⟨(R u21 Z1081 21),Z2382,Z3665,(R u21 Z1081 21)⟩,⟨Z1358,(R u60 Z2656 60),Z4126,Z1358⟩⟩,⟨⟨(R u65 Z449 65),Z1782,(R u121 Z2943 121),(R u65 Z449 65)⟩,⟨Z923,Z2152,Z3318,Z923⟩,⟨(R u85 Z1157 85),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3820,(R u85 Z1157 85)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z2777 u53 53),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z504 78),(R u37 Z1907 37),(R u57 Z3106 57),(R u78 Z504 78)⟩,⟨(R Z962 u17 17),Z2218,Z3496,(R Z962 u17 17)⟩,⟨Z1215,(R (R Z2567 u58 58) u178 178),Z4030,Z1215⟩,⟨(R u32 Z1504 32),Z2814,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
