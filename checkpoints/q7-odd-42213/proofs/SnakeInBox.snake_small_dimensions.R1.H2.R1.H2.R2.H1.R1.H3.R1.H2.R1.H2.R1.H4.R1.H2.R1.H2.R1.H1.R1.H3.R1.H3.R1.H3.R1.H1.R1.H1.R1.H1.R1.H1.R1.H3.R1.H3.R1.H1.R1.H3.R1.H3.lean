import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 53330676293649) (lf 2031723) (lf 53330676293649) (lf 53330676293649)) (lf 140200686117047) (lf 9298167940976408625308)) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (lf 11342766217) (lf 1035945575865442498) (lf 1892455)) (node (node (lf 83418980732527781374738436) (lf 3359103) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702673) (lf 6510223439) (lf 1941713)) (node (node (lf 972861642219094152) (lf 1376323) (lf 972861642219094152) (lf 972861642219094152)) (lf 12685107379) (lf 123709622493337) (lf 17249067257))) (node (node (node (lf 2483101701) (lf 3309873) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 1441187619047702560) (lf 140202833862871)) (node (node (lf 96216999387271) (lf 3211615) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 1679555) (lf 16711999657)) (node (node (lf 117110136348821) (lf 125353990062096) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 5839167571) (lf 137454121795762)) (node (node (lf 33537051025429) (lf 125356405981236) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311925) (lf 8255135771) (lf 9482770506747171569856))) (node (node (node (lf 7231862348606289805445) (lf 3277117) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 680003) (lf 53332689952801)) (node (node (lf 7674638247921714299016) (lf 3506533) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 5167947789) (lf 68726792429613)) (node (node (lf 10256777044238822162438) (lf 11275567132) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 2072701)) (node (node (lf 121508719763613) (lf 139650862661696) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021021) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540203047) (lf 117111747289221) (lf 9445746396616225063072)) (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 7449747535) (lf 13503516619794991923246)) (node (node (lf 118209782145159) (lf 12886237248) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036613654) (lf 122610110882003) (lf 1720444884832075870)) (node (node (lf 855771900466610318) (lf 139652204838996) (lf 855771900466610318) (lf 855771900466610318)) (lf 1564735) (lf 139103053766813) (lf 3473689)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 17047683198) (lf 12953329821) (lf 12953329821)) (lf 12819325111) (lf 53332690001999)) (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (lf 483373) (lf 5436399625) (lf 61029808136231)) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 5436448785) (lf 1153052362329948336)) (node (node (lf 50031738724379) (lf 15033761888) (lf 50031738724379) (lf 50031738724379)) (lf 12550824091) (lf 1008925627905638552) (lf 17249067201))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (lf 123708011454617) (lf 141300197744829) (lf 17114603743)) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (lf 4094009381) (lf 1794255) (lf 2039977)) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148170899) (lf 5839151123) (lf 8389615707)) (node (node (lf 51131384569877) (lf 139650057355316) (lf 51131384569877) (lf 51131384569877)) (lf 33538661785629) (lf 16846135515) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (lf 99517413531813) (lf 1728707) (lf 12986944728738600452128)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 14027432133) (lf 16980484325)) (node (node (lf 10268893319) (lf 116558702215196) (lf 10268893319) (lf 10268893319)) (lf 103915996881045) (lf 990910679573217476) (lf 1711436586065690684)) (node (node (lf 8117414157133615939732) (lf 15302418532) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557073053) (lf 68725718556749) (lf 3178773))) (node (node (node (lf 1677795333) (lf 3539273) (lf 1677795333) (lf 1677795333)) (lf 100617059377319) (lf 1630279) (lf 1876069)) (node (node (lf 46732801122323) (lf 3506547) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 100949364644900102929432590) (lf 17114718415)) (node (node (lf 10330320810210796666888) (lf 14362632278) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465887019158) (lf 999917878962176198) (lf 14093884496544365527102)) (node (node (lf 999903581619536014) (lf 16644751446) (lf 999903581619536014) (lf 999903581619536014)) (lf 69823350956087) (lf 139103322218701) (lf 3244315)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (lf 15100813465) (lf 140200551833775) (lf 69825364418639)) (node (node (lf 95118293049477) (lf 3490135) (lf 95118293049477) (lf 95118293049477)) (lf 1433773) (lf 180324605132808) (lf 1612349146650951718)) (node (node (lf 86321931657349) (lf 85771570872336) (lf 86321931657349) (lf 86321931657349)) (lf 12953460905) (lf 123709085573265) (lf 811091)) (node (node (lf 10537361555) (lf 1925288) (lf 10537361555) (lf 10537361555)) (lf 35738222026805) (lf 1794139) (lf 141304224751809))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (lf 319523) (lf 869299194305052832) (lf 140202699579599)) (node (node (lf 44531361882121) (lf 3514795) (lf 44531361882121) (lf 44531361882121)) (lf 7315234829) (lf 1053962173398220994) (lf 876643)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 14295916691) (lf 114248139091603012690067514)) (node (node (lf 85837127663781805736280076) (lf 139650191573046) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 95507501207548606221221916) (lf 53332555817045) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3473729) (lf 10134560903) (lf 10134560903)) (lf 125906229469349) (lf 6778626117) (lf 141302345474265)) (node (node (lf 1812127763) (lf 3178861) (lf 1812127763) (lf 1812127763)) (lf 3154436111) (lf 15906480325) (lf 15906480301)) (node (node (lf 118207768879239) (lf 10469859356) (lf 118207768879239) (lf 118207768879239)) (lf 846776247694688404) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 14966841505) (lf 2031811) (lf 14966841505) (lf 14966841505)) (lf 139100905971885) (lf 105180088500219139439820828) (lf 3326229))) (node (node (node (lf 92919001325703) (lf 3260747) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 5839052807) (lf 1603340847750594628)) (node (node (lf 29138736029701) (lf 3219847) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622097) (lf 14027448463) (lf 140203773255855)) (node (node (lf 1261025489527668744) (lf 1925283) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228358203) (lf 999917328870719638) (lf 1153061709118554302)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 11732417495893935570990) (lf 121510330736797) (lf 3375389)))) (node (node (node (node (lf 873787397950718084) (lf 3457327) (lf 873787397950718084) (lf 873787397950718084)) (lf 88521223381137) (lf 1581121) (lf 123710025195735)) (node (node (lf 918828892453707908) (lf 3490139) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 745549) (lf 16711999717)) (node (node (lf 117108257235077) (lf 13087408144) (lf 117108257235077) (lf 117108257235077)) (lf 3691421747) (lf 14027432081) (lf 2056403)) (node (node (lf 12550627475) (lf 12080144436) (lf 12550627475) (lf 12550627475)) (lf 68723570860085) (lf 6376087635) (lf 17249018081))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (lf 1368227) (lf 1153027620231053472) (lf 9371954918371161194702)) (node (node (lf 82208726765350394861289480) (lf 3375461) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12684992677) (lf 7315529805) (lf 1925347)) (node (node (lf 47832446984211) (lf 16644243480) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 51132995624981) (lf 17114816731)) (node (node (lf 103914386186381) (lf 123158187999296) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187741) (lf 51133398294557) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (lf 6641602578041397330052) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 14161207443) (lf 3211631) (lf 14161207443) (lf 14161207443)) (lf 91277957943850287122137102) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 118209782145171) (lf 1376291) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 1540282755446358086) (lf 1139548160517701820)) (node (node (lf 14966546575) (lf 126458065109076) (lf 14966546575) (lf 14966546575)) (lf 9298023808194401697948) (lf 139103322218715) (lf 3326231))) (node (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707362447522) (lf 98531217821735768159698950) (lf 15906676901)) (node (node (lf 46731190509573) (lf 3416479) (lf 46731190509573) (lf 46731190509573)) (lf 97318524493969) (lf 16040845519) (lf 2105583)) (node (node (lf 119307280490633) (lf 17046986878) (lf 119307280490633) (lf 119307280490633)) (lf 3959840795) (lf 136904298930391) (lf 141304359002361)) (node (node (lf 53330676293661) (lf 15435915366) (lf 53330676293661) (lf 53330676293661)) (lf 12953575611) (lf 8265136760400524181660) (lf 3522845))))) (node (node (node (node (node (lf 155655) (lf 3326245) (lf 155655) (lf 155655)) (node (lf 10625756950164750401552) (lf 2031851) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 12953575599) (lf 1826911)) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11342749833) (lf 1035941177349128326) (lf 61029808365639)) (node (node (lf 83418980840616371454885892) (lf 3383707) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751766697) (lf 5436465169) (lf 1941681)) (node (node (lf 972865490711134344) (lf 1597608) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685107355) (lf 136903762026649) (lf 141304358969569))) (node (node (node (lf 4630585349) (lf 3227955) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 11806208975238779502624) (lf 15101321431)) (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (lf 4094042157) (lf 1794253) (lf 2040037)) (node (node (lf 117110136283269) (lf 126453501706256) (lf 117110136283269) (lf 117110136283269)) (lf 92484965266054652776169490) (lf 6107603027) (lf 17181909208)) (node (node (lf 33537319477269) (lf 126455917625396) (lf 33537319477269) (lf 33537319477269)) (lf 35738221912093) (lf 104576584825608357357961242) (lf 3162371))) (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (lf 55528894275589) (lf 811075) (lf 1585320401457348688)) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 7315628109) (lf 68726792233005)) (node (node (lf 10268893331) (lf 98966515908636) (lf 10268893331) (lf 10268893331)) (lf 1387137825643986964) (lf 12544200348022960848916) (lf 68727732019293)) (node (node (lf 103914386137229) (lf 14228676692) (lf 103914386137229) (lf 103914386137229)) (lf 106115557138605) (lf 68725987057741) (lf 3211535))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (lf 56628540137479) (lf 125908377182341) (lf 6913040483)) (node (node (lf 46730922074131) (lf 3482023) (lf 46730922074131) (lf 46730922074131)) (lf 11745419407) (lf 6375989319) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 548899) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 122610110881991) (lf 1720444884832075838)) (node (node (lf 999887088542466190) (lf 123159664394326) (lf 999887088542466190) (lf 999887088542466190)) (lf 35738356244535) (lf 123709890928845) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 15100813469) (lf 139654889193596) (lf 15100813469) (lf 15100813469)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 95118293082253) (lf 3408215) (lf 95118293082253) (lf 95118293082253)) (lf 483375) (lf 5436383241) (lf 1612349146651181126)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 53331750395921) (lf 1007715)) (node (node (lf 1270046982634954770) (lf 15302197348) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 16845856923) (lf 1117012018962530456) (lf 141304358772929))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (lf 123708011454609) (lf 106115557105825) (lf 140202699612375)) (node (node (lf 13892968591) (lf 3440993) (lf 13892968591) (lf 13892968591)) (lf 3020201997) (lf 1925327) (lf 136354878750888)) (node (node (lf 7822230220957683957892) (lf 11275534360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 102157552558725185994768402) (lf 8389615675)) (node (node (lf 85835946946058649289785356) (lf 105565330604086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 68723570810925) (lf 14832853147) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (lf 95119098552453) (lf 1859779) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 14832771277) (lf 15906676941)) (node (node (lf 12282175639) (lf 117658213859356) (lf 12282175639) (lf 12282175639)) (lf 103366241173668) (lf 990910679573217428) (lf 1711436586065559612)) (node (node (lf 8117414157133615939724) (lf 15436636262) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472877) (lf 51132995575837) (lf 3227925))) (node (node (node (lf 1677860873) (lf 3162443) (lf 1677860873) (lf 1677860873)) (lf 96218610196615) (lf 5839118407) (lf 59930162520101)) (node (node (lf 15944596496389) (lf 3252619) (lf 15944596496389) (lf 15944596496389)) (lf 16040452239) (lf 14027448519) (lf 17114718383)) (node (node (lf 1261025489527685140) (lf 15033720928) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 100617260679318) (lf 999917878962176150) (lf 140204578824415)) (node (node (lf 999903581216882830) (lf 126458870415456) (lf 999903581216882830) (lf 999903581216882830)) (lf 69823350956079) (lf 123709890863261) (lf 3277083)))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (lf 12953329809) (lf 17114325175) (lf 12913153249393756520526)) (node (node (lf 112711552835717) (lf 3539287) (lf 112711552835717) (lf 112711552835717)) (lf 1532077) (lf 180325276237832) (lf 16040911047)) (node (node (lf 99516339658901) (lf 10939924496) (lf 99516339658901) (lf 99516339658901)) (lf 11879653521) (lf 14027448465) (lf 811059)) (node (node (lf 12550643867) (lf 2031784) (lf 12550643867) (lf 12550643867)) (lf 35738222026781) (lf 6376104027) (lf 17249050849))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (lf 417827) (lf 1153027620231151792) (lf 14967038159)) (node (node (lf 44533509398541) (lf 3539297) (lf 44533509398541) (lf 44533509398541)) (lf 11879686309) (lf 1679437) (lf 1007723)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 14698602707) (lf 17114833147)) (node (node (lf 85837127663781805736230924) (lf 13087801408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95509714830349899919622172) (lf 68725987057755) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (lf 99517413499013) (lf 6778691653) (lf 123709890961569)) (node (node (lf 10134659219) (lf 3244397) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 13758931085) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 16644276252) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 10403111055) (lf 16913031292) (lf 10403111055) (lf 10403111055)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 3162391))) (node (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774343) (lf 6912794631) (lf 1603340847750594596)) (node (node (lf 46730922074117) (lf 3342715) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 119307280507029) (lf 2031651) (lf 119307280507029) (lf 119307280507029)) (lf 8254890043) (lf 123709622509781) (lf 1153061709118423230)) (node (node (lf 53328528777241) (lf 15301697636) (lf 53328528777241) (lf 53328528777241)) (lf 11732696719620923932718) (lf 139103053717661) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 35738356260897) (lf 140202833862875)) (node (node (lf 1215997189231337478) (lf 3178845) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 1532067) (lf 745551) (lf 15504023721)) (node (node (lf 117110136316053) (lf 116557896908816) (lf 117110136316053) (lf 117110136316053)) (lf 3959857203) (lf 15101206673) (lf 2056371)) (node (node (lf 14698111123) (lf 13087703092) (lf 14698111123) (lf 14698111123)) (lf 68723570860061) (lf 8255168603) (lf 17249018049))) (node (node (node (lf 11074183301) (lf 3522871) (lf 11074183301) (lf 11074183301)) (lf 1466531) (lf 1153027620096835744) (lf 1843297)) (node (node (lf 82209907429036952849055752) (lf 3391845) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11611185293) (lf 5436448781) (lf 2056427)) (node (node (lf 47832446984199) (lf 138548666662936) (lf 47832446984199) (lf 47832446984199)) (lf 33538661720085) (lf 51132995510293) (lf 17114816699)) (node (node (lf 121508719730843) (lf 126456722931776) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472891) (lf 68725718605853) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (lf 8412490009117514285188) (lf 55531042021381) (lf 9445746397716005191840)) (node (node (lf 7748434236364146507923) (lf 3244399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 1695823) (lf 69826438291535)) (node (node (lf 12282159239) (lf 1376419) (lf 12282159239) (lf 12282159239)) (lf 1396149973036711974) (lf 1540282755446358038) (lf 1153060608667254972)) (node (node (lf 14966841499) (lf 15772319828) (lf 14966841499) (lf 14966841499)) (lf 9298023808194401632412) (lf 123709890977949) (lf 3375385))) (node (node (node (lf 756688309476966532) (lf 3342675) (lf 756688309476966532) (lf 756688309476966532)) (lf 8486285992611741450374) (lf 127008023109831) (lf 15369543845)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 14966972559) (lf 1958065)) (node (node (lf 720660063086346376) (lf 12080971828) (lf 720660063086346376) (lf 720660063086346376)) (lf 8254873627) (lf 123709622509721) (lf 17249067261)) (node (node (lf 35736342700049) (lf 16644882534) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 9298167940976811344028) (lf 3244321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10805813401) (lf 17046683755) (lf 10805813401) (lf 10805813401)) (lf 140200686117039) (lf 53332690034775)) (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (lf 792726454291169416) (lf 1035945575395639430) (lf 61029808365607)) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 53331750412305) (lf 2105553)) (node (node (lf 972865490711117960) (lf 14228455508) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819325083) (lf 136904298930329) (lf 141304358969537))) (node (node (node (lf 2483134469) (lf 3309875) (lf 2483134469) (lf 2483134469)) (lf 106113677861009) (lf 1441187619047604256) (lf 140202833862863)) (node (node (lf 13892722831) (lf 3342687) (lf 13892722831) (lf 13892722831)) (lf 3288702989) (lf 1925325) (lf 1876137)) (node (node (lf 6641530511650192507012) (lf 16644177936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 5704933395) (lf 2056315)) (node (node (lf 51129505521685) (lf 16644472884) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311917) (lf 14967087323) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3211583) (lf 1543577607) (lf 1543577607)) (lf 10773132750418740527108) (lf 1614019) (lf 12986944728738600452128)) (node (node (lf 7674638256168252850312) (lf 3359079) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 7315496973) (lf 13429720636300764741676)) (node (node (lf 100615582834835) (lf 105563585773596) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138589) (lf 53332555702301) (lf 3244303))) (node (node (node (lf 1140924423) (lf 3457353) (lf 1140924423) (lf 1140924423)) (lf 10846928735012479320070) (lf 954875284410613892) (lf 106993846205060452603936802)) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 7449731143) (lf 17114718439)) (node (node (lf 18143619768341) (lf 1597603) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 122610110881943) (lf 1720444884831944766)) (node (node (lf 999903581619568790) (lf 126458199326806) (lf 999903581619568790) (lf 999903581619568790)) (lf 69823350956091) (lf 139103322218709) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (lf 10805780625) (lf 17114325179) (lf 69825498701903)) (node (node (lf 112710479126669) (lf 3424599) (lf 112710479126669) (lf 112710479126669)) (lf 876603) (lf 180325276237892) (lf 1612349146651181094)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 11879686289) (lf 6510223377) (lf 1007699)) (node (node (lf 1270064574820999186) (lf 15436415078) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 9224227824150620029082) (lf 1117015867454570648) (lf 17249050873))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (lf 8265006124671490523280) (lf 141300197728433) (lf 14967070935)) (node (node (lf 927837190414786694) (lf 3473761) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315234853) (lf 1794243) (lf 893035)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 14430150867) (lf 8523833435)) (node (node (lf 85837127537679366701088780) (lf 126456051843126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570810909) (lf 9224371956933029675162) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3408193) (lf 4764917767) (lf 4764917767)) (lf 125905692598437) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 1812111379) (lf 3506535) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 15906513101) (lf 16980484301)) (node (node (lf 14429659287) (lf 123155772080156) (lf 14429659287) (lf 14429659287)) (lf 103366241173652) (lf 972894631594852500) (lf 14020088513050138345532)) (node (node (lf 8117414157133615890572) (lf 876611) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472861) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 6912860231) (lf 55531981545509)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 14966989007) (lf 16040714415)) (node (node (lf 1261021641035644936) (lf 15302156388) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465886920854) (lf 972895731106496662) (lf 140204578693311)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 139103322218653) (lf 3293467)))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (lf 15100813457) (lf 17114325167) (lf 12913288357932669026382)) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (lf 1433763) (lf 180325276221448) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 11275468816) (lf 117108525703317) (lf 117108525703317)) (lf 12953460881) (lf 15101206733) (lf 679987)) (node (node (lf 14698127515) (lf 16912810108) (lf 14698127515) (lf 14698127515)) (lf 68723839311931) (lf 8255152219) (lf 17249050817))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (lf 811043) (lf 1153027620231151776) (lf 17114587351)) (node (node (lf 26940249612297) (lf 3228003) (lf 26940249612297) (lf 26940249612297)) (lf 12685025453) (lf 5436448837) (lf 1941739)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 33538661834789) (lf 14430134419) (lf 16980599003)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (lf 95509714816837451367415836) (lf 53332555816989) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (lf 125906229502117) (lf 5704818693) (lf 141302345441441)) (node (node (lf 10403094675) (lf 3309933) (lf 10403094675) (lf 10403094675)) (lf 4228243471) (lf 15906611405) (lf 139104127393965)) (node (node (lf 12282159251) (lf 138548935098396) (lf 12282159251) (lf 12282159251)) (lf 1499191) (lf 52232641470487) (lf 1153060609606910140)) (node (node (lf 12819062935) (lf 17047249022) (lf 12819062935) (lf 12819062935)) (lf 139100905906333) (lf 105181121517887267174711324) (lf 3211543))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 92918464454789) (lf 92918464454789)) (lf 100617059360903) (lf 56630687948871) (lf 1603336999258325028)) (node (node (lf 46732801155093) (lf 3375485) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879504) (lf 16040714439) (lf 1958125)) (node (node (lf 119307280507017) (lf 2031779) (lf 119307280507017) (lf 119307280507017)) (lf 4228341811) (lf 136903762043093) (lf 1153061708313116862)) (node (node (lf 35736342732817) (lf 16644866148) (lf 35736342732817) (lf 35736342732817)) (lf 11732696719070832541742) (lf 139103053652125) (lf 3440925)))) (node (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 11806208975238779502624) (lf 15101321435)) (node (node (lf 1216014783430647814) (lf 3277149) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 2040039)) (node (node (lf 99516339626117) (lf 117657408552976) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 1008921229322190992) (lf 1859763)) (node (node (lf 981886983818403986) (lf 116560312827956) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977645) (lf 6376087579) (lf 141303956119745))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (lf 1859747) (lf 565315) (lf 53332690051153)) (node (node (lf 6493974569610265067656) (lf 3424613) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 6241755205) (lf 1941613)) (node (node (lf 10256632912558071889926) (lf 139648178307096) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 16846119099)) (node (node (lf 88521223348365) (lf 16644571200) (lf 88521223348365) (lf 88521223348365)) (lf 103916399665309) (lf 53332555767885) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 97926681115943859833552900) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 5436465223) (lf 69826438291503)) (node (node (lf 14429642887) (lf 12080930868) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711958) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 12819030159) (lf 16644735060) (lf 12819030159) (lf 12819030159)) (lf 9298010295745849426076) (lf 139103053766869) (lf 3408153))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (lf 8486322021408760414342) (lf 118211393151111) (lf 130307497435301)) (node (node (lf 46732801122309) (lf 3506557) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783057) (lf 8781650092566125265038) (lf 17248936145)) (node (node (lf 7969714099905612644488) (lf 12215189558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 94905178124558541550665754) (lf 136903762043033) (lf 141304359002337)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 9298167940976811278492) (lf 3178789))))) (node (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 10805813393) (lf 16913465468) (lf 10805813393) (lf 10805813393)) (lf 17114341567) (lf 69825498701915)) (node (node (lf 95117487743109) (lf 3539285) (lf 95117487743109) (lf 95117487743109)) (lf 385069) (lf 4765294601) (lf 56631493189671)) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 6510223437) (lf 2105521)) (node (node (lf 1269787) (lf 14362673238) (lf 1269787) (lf 1269787)) (lf 16845889723) (lf 1117015867454570708) (lf 17249067233))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (lf 123705863905425) (lf 1441187618913386528) (lf 15101321423)) (node (node (lf 11745222791) (lf 3375457) (lf 11745222791) (lf 11745222791)) (lf 7315267629) (lf 1695939) (lf 16711983273)) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 6107619411) (lf 8523849851)) (node (node (lf 51131384602653) (lf 138550545711156) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311901) (lf 14832853203) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3277119) (lf 2617319431) (lf 2617319431)) (lf 10773348923200854310916) (lf 1630403) (lf 1585320401457348640)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 100344827939109294114897932) (lf 13429788191944845393964)) (node (node (lf 118207768879251) (lf 13087506460) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 121510599237781) (lf 1711436586065690716)) (node (node (lf 8117288054694580748428) (lf 15033983072) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472885) (lf 68725987057693) (lf 3457297))) (node (node (node (lf 1677795335) (lf 3490121) (lf 1677795335) (lf 1677795335)) (lf 10847144907794593103878) (lf 1026932878448541828) (lf 8634112179769926238370)) (node (node (lf 46731190509587) (lf 3391859) (lf 46731190509587) (lf 46731190509587)) (lf 12819226767) (lf 7449862223) (lf 16040911055)) (node (node (lf 13745439023113) (lf 14228414548) (lf 13745439023113) (lf 13745439023113)) (lf 104465887019174) (lf 119311441649815) (lf 1720444884026638398)) (node (node (lf 999903581619568782) (lf 15772336214) (lf 999903581619568782) (lf 999903581619568782)) (lf 35738356211759) (lf 123709890928797) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (lf 12953329817) (lf 12819292335) (lf 69825364451415)) (node (node (lf 112711552868493) (lf 3473751) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380318609442) (lf 1477224662940811272) (lf 1612345298024710182)) (node (node (lf 117110136283283) (lf 83572547584016) (lf 117110136283283) (lf 117110136283283)) (lf 106114751733905) (lf 15101206735) (lf 1007667)) (node (node (lf 1270064576834265106) (lf 1376363) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1548349) (lf 1117015867454554264) (lf 141304224751841))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (lf 303139) (lf 141300197728417) (lf 17114587355)) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (lf 7315365933) (lf 1925339) (lf 909419)) (node (node (lf 30238247673875) (lf 13087473688) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 14698586323) (lf 8523833403)) (node (node (lf 85837127663781805736280084) (lf 16644489270) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 1810525) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (lf 99517145063557) (lf 5704884293) (lf 123709890961617)) (node (node (lf 3422724115) (lf 3539303) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 14832738501) (lf 16980484269)) (node (node (lf 100615582834823) (lf 126454307012636) (lf 100615582834823) (lf 100615582834823)) (lf 99517749035156) (lf 990909030104334484) (lf 1711436585126035516)) (node (node (lf 12819112087) (lf 2031683) (lf 12819112087) (lf 12819112087)) (lf 103915996946589) (lf 68725718491165) (lf 3293461))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 6912925767) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 16040730831) (lf 140203773452463)) (node (node (lf 1261025489527685128) (lf 15436374118) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 855784546461073558) (lf 999917878962077846) (lf 1153061709118554334)) (node (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 69823216672815) (lf 139103053717709) (lf 3326235)))) (node (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (lf 15101075617) (lf 9371810785588751548590) (lf 12913288357382577635406)) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 647245) (lf 1892581)) (node (node (lf 99516071190661) (lf 105562780467216) (lf 99516071190661) (lf 99516071190661)) (lf 1466419) (lf 123709085556881) (lf 1666398938913718322)) (node (node (lf 120407060603027) (lf 17047027838) (lf 120407060603027) (lf 120407060603027)) (lf 33539064504349) (lf 6241869851) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3473719) (lf 11074117765) (lf 11074117765)) (lf 1351843) (lf 9445602264933595480224) (lf 17114587343)) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (lf 15906250925) (lf 6241787981) (lf 1958123)) (node (node (lf 47832447000599) (lf 10201423896) (lf 47832447000599) (lf 47832447000599)) (lf 33538661834773) (lf 1744981) (lf 16980598971)) (node (node (lf 86322065875085) (lf 117660629778496) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 68725718605909) (lf 3449251))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (lf 125906229436549) (lf 6778560517) (lf 9445746397716005191888)) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 139648446742556) (lf 14429642899) (lf 14429642899)) (lf 34638307680279) (lf 52232641372183) (lf 1153060609606779068)) (node (node (lf 14966546583) (lf 123159530176596) (lf 14966546583) (lf 14966546583)) (lf 9298023808194401697964) (lf 123709890978005) (lf 3277079))) (node (node (node (lf 92919001325701) (lf 3391821) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298439) (lf 56630687883271) (lf 1603340847750348836)) (node (node (lf 29139004465157) (lf 3391869) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783081) (lf 13893165199) (lf 16040960177)) (node (node (lf 119307817394325) (lf 16912769148) (lf 119307817394325) (lf 119307817394325)) (lf 4228341787) (lf 119311441764505) (lf 1148555359906676926)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 106115691405495) (lf 9298167940976811344076) (lf 3490077)))) (node (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 1441187619047702576) (lf 123710025162959)) (node (node (lf 9731956871) (lf 3342685) (lf 9731956871) (lf 9731956871)) (lf 1417261) (lf 1695949) (lf 1892521)) (node (node (lf 117108525670533) (lf 123154966773776) (lf 117108525670533) (lf 117108525670533)) (lf 3959873587) (lf 1728595) (lf 1728691)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 6107586587) (lf 17248821441))) (node (node (node (lf 13221798021) (lf 3178813) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 581699) (lf 53332690051105)) (node (node (lf 7674566190327676371080) (lf 3457381) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 7315497029) (lf 68726792429645)) (node (node (lf 10256777027746147745798) (lf 10940022812) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1387141674136125476) (lf 1531274456545771540) (lf 9372081034554964132026)) (node (node (lf 103914654638229) (lf 138551351017536) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021045) (lf 68725987057749) (lf 3178765))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (lf 30239724199943) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 15944596496403) (lf 3309935) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 6376005711) (lf 69826438094895)) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (lf 1396146124410372118) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 14966513807) (lf 138552693194836) (lf 14966513807) (lf 14966513807)) (lf 9298023808193998979228) (lf 121510733455517) (lf 3424537))) (node (node (node (lf 15944059559941) (lf 3391829) (lf 15944059559941) (lf 15944059559941)) (lf 8486322024707295297670) (lf 127008023044231) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12953460911) (lf 1712209) (lf 2105581)) (node (node (lf 972865490711134356) (lf 12886278208) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819341499) (lf 136904298930389) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 12953575607) (lf 9298154428528259072156) (lf 3227941))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1562398c6b30e61 0x18242ac4a0d88de 0x23b44554a0f88ea 0xf3c1a94a118fbe) (w 0xda2129c11d04a6 0x93c1a94a13864a 0x1c9c3b24a15823a 0x2866290855a942f)) (q (w 0x286e15c82bb0389 0x28763a3870d0a79 0xfee1fd84050539 0x22ea50fc70d0ec9) (w 0x22242af4a2191f2 0x5bc511c7db0f7a 0x289e2698096944b 0x28a618c80f50681))) (q (q (w 0x2222515c6310ad1 0x28be42f8a2d9206 0x1f6c518c9031061 0xc640b5835d1467) (w 0x23da51bc0f5146b 0x28ee4548a3991f2 0x28fe3238a3d8e8e 0x91a520c6bf0b86)) (q (w 0x143d187a50ffa 0x291609b816a9487 0x119a523c7190edd 0x15242a586c9007a) (w 0x292629787350ea6 0x156c525ca2d0fb5 0x1d94387835c949b 0x1ee44838839149f)))) (q (q (q (w 0x294644688910f6e 0xd72529c7150ab5 0x1ccc3a94a558632 0xcbc196841694af) (w 0x2966290853e865f 0x240252dc14d0ad5 0x297e47a8a5d9206 0xe7c530c0ed0681)) (q (w 0xcac0ce4a638e2a 0x8440c14a65865a 0xfe4201829c94cf 0x29a6107818287f3) (w 0x1fca535c6630d15 0x1dfc3ab4a6d91f2 0x46c2a54a6f8e66 0x2224481887c94e3))) (q (q (w 0x27b410b89bc94e7 0x20ac47687f494eb 0xcf619e81b314ef 0x23963de88e50e2d) (w 0x23e44264a7990fa 0x26fa3f9c7f314f7 0x270253ec7850ef2 0x282e53e8a0b0f22)) (q (w 0x21b253ec6eb05d9 0x1ccc3ab4a7f91e2 0x2a0e48188a69503 0x2a1e3258a859202) (w 0x20aa544ca730a81 0x22bc3254a8b91da 0x26e2546c8530f72 0x2a3e0c1821114d2))))) (q (q (q (q (w 0x281c504877f1379 0x238c4474a0b9416 0x28c44134a919196 0x101c1ff89b09527) (w 0x2a5e209836c952b 0xda254cc7110ce9 0x23e443f4a9b8826 0xd0a54fc8a9153b)) (q (w 0x2222550c7b51052 0x22a43264a839506 0x1562551c87f0f6a 0x22c44574aa59506) (w 0x20a2554c853154f 0xdec0c74aab94f6 0x2a6c4d5437b8b42 0x1c9c3b045a19382))) (q (q (w 0x270647688809357 0x2ab60d985430fea 0x22143dc882d0685 0x2ac6311856a955f) (w 0x1d8a559c70d0ec1 0x1ccc3aa4ab58e4e 0x2ae61928a9a956f 0x1c9c55dc3e90ec9)) (q (w 0x2afe481884a957b 0x1f9a560c77d1501 0x212c21247e791e2 0x4f2561c9010f7a) (w 0x165c324413d8faa 0x28c442545978b3a 0x250c08d89488fab 0x2b1e181829c958b)))) (q (q (q (w 0xb4616a82d106b5 0x78a564c3110875 0xc641a14acb840a 0x261408d897a959b) (w 0x269408d89dc959f 0x2b4e38d875495a3 0x21ca3fbc7b90fed 0xa3c24e88151146)) (q (w 0x1adc375829c95ab 0x2b66137836a95af 0x43c56dc3290699 0x2b7e188843295bb) (w 0xda2570c24906a5 0x101c21c4ae387c2 0x1ecc40b4ae5841e 0x14b42a54817851e))) (q (q (w 0x2ba6137836c95cf 0x19d2575c26f00c1 0xf4c3ab4aed8e26 0x2bc639b829c95df) (w 0x5f252dc63514b5 0x4544ce4af3840a 0x152a4cecac50226 0xc941a64ac58be6)) (q (w 0x1f663d987d895eb 0x20a257bc2b30539 0x274400c4af991f2 0x1b343ad49d192ea) (w 0x20b257ec5f515f7 0x2c064428aff9162 0x2abe18c8aaf0a81 0x2c0e45f88e31105)))))) (q (q (q (q (q (w 0x36a582c6750a82 0xf4c1a64b078322 0x2c2e134836c9613 0x2402205c40b0539) (w 0x2b0c3b34901957e 0x2b0e5518544957f 0xda2586c8b11109 0x1af43ad4b0f87fe)) (q (w 0x2c4e10e817c9623 0x231258ac6230add 0x1cb43b248c59206 0x2c6638f836a962f) (w 0x195a58dc20f02f5 0x1c542a04b1d8bd2 0x205640a828e963f 0x197a560c5e51581))) (q (q (w 0x2bba590c2110c52 0x287c2ad4b238bda 0x2c9e2e381b2964b 0x8e411d836b12bd) (w 0x2c261928b089653 0x26c40a781450031 0xf3421d49b193aa 0x1f5421049d58436)) (q (w 0x1ef4418835e9657 0x2cb654588fa9063 0x171c1d6874b0682 0x23b447d4b2f81da) (w 0x2cce596874a9663 0x23d259ac5c70e95 0xfa43a5835b1462 0xfa41ad4b378e4e)))) (q (q (q (w 0x2cee42584209673 0x2cf64da878513c1 0x2cfe1f48b2b06b5 0x108453dca7b11ed) (w 0x2d0e06e81809683 0xd025a2c1110309 0x29fc46c4b478e2a 0x22325a4c6e1093a)) (q (w 0x2d364838b4b91da 0x22ac431c8ed10c5 0x2d463258493169f 0x20d25a9c7330edd) (w 0xd6c41ac90711da 0x23ac3d44b558eca 0x2d66002881116af 0x2d6e1df83d10539))) (q (q (w 0x12740028b5710dd 0x1ed447b874a96af 0x2d7e51d874a96bb 0xc6419f4b618c9a) (w 0x2d96192834e96c7 0x21825b3c60b0ab1 0x16b25b4c87f11f2 0x10925b5c1950bc2)) (q (w 0xc641ad4b6d87d2 0xf041ea829c96df 0x2dc654287648783 0x7a40f18385082d) (w 0x1ec63d987b0882f 0x19c23d9c32901b5 0x22ec29e8b738e22 0xa7245dc7b510fe))))) (q (q (q (q (w 0xd3c1a684090572 0x190a5bac3251426 0x23d25bbc90b154e 0x22c44484b79945a) (w 0x2b6a5bec83916f7 0x1c943b24adb8216 0x1d2c20d8a1696ff 0x229c47a89070c8e)) (q (w 0x222444687bd0f6e 0x16fc39385210ab2 0x62e066818a911b 0x14fa5c0c3e916dd) (w 0x1d2a5c1c5c101f6 0x28ec3264b858e4e 0x2e261fb8434970f 0x191c5c5caa90841))) (q (q (w 0x2a965528646971b 0x10da5c7ca9f0c8d 0x14842ac4b91871e 0x2e565a0874a9727) (w 0xd04555caab0841 0x2e665af8646972f 0xa725cdca830c8d 0x29ec3a44b9d8e76)) (q (w 0x2e7e5be835e94f7 0x7925d0c8b110cd 0x1eec3f24ba3840e 0x10e41e483f88fcb) (w 0x15125d2c2090876 0x114c29e4ba788a6 0x250e07789429753 0x14fa5d5c9c111f5)))) (q (q (q (w 0x22145d6c74b0e1a 0x20b43db87b911f6 0x1ea400247b99056 0xe3c51447a98f56) (w 0x1edc440853e8f57 0xd0447d87150f6f 0x5c2415c7b90e96 0x29cc5b348818fba)) (q (w 0x10ca442c5210a7e 0x7925d7c2e105b6 0x114c4d04bb18326 0x3d41d0882a9767) (w 0x2ede25f8746976b 0xd2a5dcc2ef0849 0xe1c3904bbb864a 0x20ee3dd883a977b))) (q (q (w 0x2b325dfc1930395 0x1eec4174acd81ea 0x20be5ac828e8f77 0x193212ac2551775) (w 0x1e044cb4b59969e 0x2f0e3dc83409783 0xe8407a8bc58e1e 0x25fc4bd8bb5976a)) (q (w 0x2f260f68430978f 0x14fa408c811051d 0x21bc24e4bcb9756 0x2f361db829c90df) (w 0xef61e783bd0539 0x14f45e7c70d0e95 0x2f463da887f11ee 0x2f4e3268b4f0919))))))) (q (q (q (q (q (q (w 0x18bc5eac1950b59 0x17045614bd78e72 0x20a447c87dc97b3 0x2f76510886097b7) (w 0xd325efc207018d 0xc403d4be18076 0x2f9615c834c97c7 0x21925f3c0f50685)) (q (w 0x2fa63f0886591c6 0x15024a1c0f51285 0x1c3c55d4beb96d2 0x2fbe427842497db) (w 0x24525f8c1930719 0x28443264bf380d6 0x25125fbc17117eb 0x1d925fcc1ff03e6))) (q (q (w 0x2a743ee4bfb8e1e 0x2ffe2de853c97fb 0x1e8e3d287a30009 0x209a3d2c3ff0861) (w 0x292c2ae4c01945a 0x292e2908137148a 0x191a601c5c10c8d 0x2e7c2ae4c0583e6)) (q (w 0x2236305888c973f 0x5aa5cec6bb1739 0x1572603c53f17fa 0x14fc43e87bd1112) (w 0x1f7e47687de8f7b 0x2e6c5b34c09909e 0x1ccc3b84c0b8c16 0x303e2908b66981b)))) (q (q (q (w 0x5c2608c3e106c1 0x1e444bf4c1380d2 0x22c10381cc982b 0x306638a855c982f) (w 0x306e39383e91729 0x30763da88f70e8d 0x5c260fc4130eed 0x6440e44c2181e2)) (q (w 0x309604580c29847 0x309e1a0870f0e95 0x1ed63da882911ee 0x2bfc1a048299152) (w 0x4b447bc16b0fc6 0x157c541864a95ff 0x30a65f4816e9507 0x265a615c30d0185))) (q (q (w 0x1c82616c9870c16 0x2c1a617c531065a 0x20b46134c31821a 0x1cc05f4c2791fa) (w 0x30d603c80c49867 0x5fa61bc1950391 0x3ec5e14c39840a 0x2aac19f4bc3875a)) (q (w 0x30ee296856a9557 0xe261c583890e41 0x228261ec5070c85 0x185c53fc49d14fe) (w 0x30ce0428c328c2f 0xad461fc38307ad 0x6440f14c41838e 0x22c442984269887))))) (q (q (q (q (w 0x1572457c64d115e 0x2f321b1c36316fa 0xae41ed4bcd8786 0x30d61898c34988b) (w 0xf661ec829307bd 0xd821efca930681 0x1962549c4250faa 0x2eac29e4c4789d6)) (q (w 0x109a624c4530e9e 0x2f0a625c3a703e2 0x240c45c4bc38b9a 0x313e0a58368989b) (w 0x173452c8bab0e95 0x1da2628c3ad01f6 0x1a2a629c68b0e16 0x2f3262ac55d0e22))) (q (q (w 0x315e21c843505fa 0x3bc62cc5cd14b1 0x31762bf872298b7 0x19e63aa86790695) (w 0x10d421d830907f5 0x31862bc872298bf 0x1d5438d82b30695 0x28c0624c63856e)) (q (w 0x319e2e6853e98cb 0x10d2634c8ed120d 0x1252635c439056a 0x1e746304b6996d2) (w 0x22f659888bc98db 0x187c2b44b318e92 0xc945f08bba98df 0x14cc30c856897c3)))) (q (q (q (w 0x31ce0ac89d098e3 0x31d650c8a730a7d 0xee61dc83c90539 0x1d2a63bc6290ee5) (w 0x31e62e68bcb9796 0x4b42d04c7b8e4e 0xc9c12d834a98fb 0x2fa40b44c7f8526)) (q (w 0x23e44634be98926 0x17402f836a9903 0x34c01d89d09907 0x3216192834d1776) (w 0x2b52643cbdd0921 0x1a3a644c6db0dba 0x28bc2484c8b8e22 0x148423787bc991b))) (q (q (w 0x614018834e8f7b 0xbfc21c4c8f822e 0x22c4466868e9923 0xee2448c8910e26) (w 0x324e21c843b07fa 0xbfc14e83b91711 0xd8a5c4cc930616 0x1d321b1c55d1122)) (q (w 0x2c0c33848919756 0x325635e87549927 0xfe2634cc691191 0x325e21a843b0616) (w 0x1ef2465c8e31195 0x320443f4c998b9a 0x3206311865e90ff 0x326e287861f0cbd)))))) (q (q (q (q (q (w 0x14f264ec5eb0cc1 0x11a434a4c9f94e6 0x974096836a9943 0x22fe47188be9947) (w 0x32960c1802f02fd 0xd3c1a6837f1889 0x329e0898352988b 0x2f341fc82db0871)) (q (w 0xc241fc4ca98786 0xbb2655c4350876 0x32a41fc82fd0146 0x32a665583c3179a) (w 0x3743ab871b0699 0x32b629e85410b5e 0x8fc38d8c950ced 0xa7264ac353069a))) (q (q (w 0x10ec1fb83fd0616 0x322c2ae4caf886a 0x32ce1fb829c9963 0x30ea65ac40106cd) (w 0xc41a94cb78ae6 0x31344444cb9805e 0x11bc229855d0cea 0x2b4c1a548898cc6)) (q (w 0x2bde16e8af6989b 0x10ec1a68353064e 0x22c443384929977 0x32f608d854c90cf) (w 0x32f265fcbab0e8d 0x13343304cbd8a5a 0x1ec63d88004899b 0x33061c783e10869)))) (q (q (q (w 0x7a213bc27706d5 0x27c0624cc38146 0x102e208840a998b 0xf6a663c5cd0e95) (w 0x95c1a74cc9852e 0x333617283669997 0x333e39984110ee2 0xc9450982e106d5)) (q (w 0x334639b829d05c3 0xd3a669c6630d19 0x2fac2484be597ca 0x215642b885497d7) (w 0x103c1b682e303d1 0x335e16d836c99ab 0x31a66cc40b1425 0x198c3474cdb8a36))) (q (q (w 0xb845ba4cdd88de 0x337e2008a1296eb 0x33861928ccf16b5 0x1c8a671cb9d0ee1) (w 0x15c05e479d8f3a 0xfe421c4ce580a6 0x1c0934ce7842e 0x16c1b34ce9801e)) (q (w 0x232647688c899d7 0xa72476c5e50a95 0x319a676c3cb0776 0xa5c1ee4cef81f6) (w 0x335c21c43dd8522 0x148463a4cd787fa 0x33c636c869498eb 0x5fa679c0330a99))))) (q (q (q (q (w 0x1bac5ce4cf58296 0x2a6a67bc7750ee6 0x33ee1928cf98296 0x33f61e1830b0875) (w 0x2e7414e840d0ee5 0x1c6c35a875499ff 0xf1c21a834d1976 0xdc15d825a9977)) (q (w 0x289e01c8a26806f 0x9f201bc237006d 0x8e413c427d8472 0xcc611d833084f3) (w 0x1bca39fc6bb0e7d 0x111c24046f38d6e 0x120e22384828903 0x1192333c44b0ccd))) (q (q (w 0x11142334465888a 0x9fe11c827e88cf 0x121213dc23904f5 0x1ad436b4485888e) (w 0x96e11b825a8daf 0x32f212cc23704b1 0x8dc57b4cbd8aee 0x1b1e35686c695ef)) (q (w 0x992362c6ad0d89 0x8c413342658462 0x8ce11983228463 0x1172133c4410a55) (w 0x10fc23c4323887a 0x916117824488bb 0x1b8223cc6af0dc5 0x1ac4332452b8d5e)))) (q (q (q (w 0x91e11782468ccb 0x30ca370c9791361 0x1e3c62e46e38432 0x26c61e88c6292f3) (w 0x31fa619c13718f9 0x84c655429b8536 0x29262568a4898c7 0x32a263ec6af1911)) (q (w 0x8bc5214c7f8426 0x1ebe3d78004845f 0x123d3c7a70009 0x203414740058f5a) (w 0x2036407828e8f5b 0xb62147c813051d 0x208c11942d99032 0x8ce4128232901f))) (q (q (w 0x12721bec83d06f9 0x21b424e481390d6 0x208e438849c9033 0x1272412c8730939) (w 0x21dc263449d90ea 0x13a643c84e8898f 0x168a133c87b04cd 0x225c2d1483d912a)) (q (w 0x168e44c85a290d7 0x1992436c8b50cc9 0x239c38b4665916e 0x1c5e474871690e3) (w 0x20f2398c8f30e61 0x23e41be483d9206 0x131e47c84c686fb 0x21c2435c8f910d5)))))))) (q (q (q (q (q (q (q (w 0x238c3e3487191f2 0xb6647182d88f8f 0x1f8a274c8e309d1 0x22c42d147e39162) (w 0x1fe642b87f88b47 0x1eb23e9c8ef0fa5 0x23bc40947ad91de 0x1e9e47887a69027)) (q (w 0x2062406c8f11019 0x23ac3e5481991e2 0x1ffe47587fe8f97 0x2162403c8eb100d) (w 0x23ac407485791d6 0x2166475886c901f 0x1242dc8dd10b5 0x2374147400591ba))) (q (q (w 0x208e46e8822851f 0x1fb23e7c8a30f9d 0x228c3d747ed9146 0x209645188248f5f) (w 0x1fba401c8491005 0x212440547ef9092 0x1f4642487d09017 0x62253c4a70031)) (q (w 0x111400c44498892 0x111e2238018888b 0x62225c44b0031 0x12b400c44a18942) (w 0x21264c18018895b 0x62436c9c90031 0x26cc00c48739386 0x21de4e9801890eb)))) (q (q (q (w 0x6243cc9c50031 0x24bc00c487b9396 0x225e4e38018912b 0x6244cc99b0031) (w 0x251c00c48a39232 0x5e00b84b08033 0x12c2458c9650961 0x4c258400d801a)) (q (w 0x12c64b888b08027 0x112a333c23d0ccd 0x8d4332444b847a 0x8d611a88588ccb) (w 0x21b2424c95b1091 0x259c439485992da 0x21ce4b0887490db 0x21e243ac97710ed))) (q (q (w 0x25bc43d487792d2 0x21ee494889490f3 0x226244ac96b112d 0x244c451489792ba) (w 0x6649f80189133 0x21ca451c4a31491 0x20ba458c14f028a 0x96a417c31d0636)) (q (w 0x22d61a78be50062 0x34009801713a1 0x5144e848b79406 0x20ec1ae48dd829e) (w 0xd9a473c90d11c7 0xb043ab48e9988a 0x2f941ed834c91d7 0xda2477c71b0e76))))) (q (q (q (q (w 0x46442448f18816 0x11bc4d148f38212 0x14a423887a891f3 0x131a481c55b0abe) (w 0x173c22880810a12 0x93c1a744c78d7e 0x195a48cc3251227 0x251e312892f8a1e)) (q (w 0x29c44b2c5310889 0x514424496d8aa2 0x294450c4971829e 0x1016202843892ef) (w 0x10d417e83091965 0xff421c49838876 0x260c67682fd1337 0x270e01d834a9367))) (q (q (w 0xa7414dc29b064e 0x10ec21a89b105ba 0x148c5ab49c59976 0x3bc2a249c78a4a) (w 0x17040778ac29393 0x274e5fe85449397 0x17040778a4382e2 0x2d5e5ac84949493)) (q (w 0x1c441a9823f0ce9 0x28842a2853d01ba 0x180c2b84b59953a 0x2a7458f83409913) (w 0xadc5784b1f95f2 0x20aa15bc75b0eae 0x15d4391482b978a 0x2f16399877295e3)))) (q (q (q (w 0x2712654c15f1425 0xaf412d49c5878e 0x1c6c1a5834d0076 0xd32655c75b0eae) (w 0xa7214dc3270536 0x1ea2184c30905fa 0xf842184cb3825e 0x2c5e3038b169977)) (q (w 0x1d62680c0d10319 0xc9c5f84d038e36 0x1b64301876e9a0b 0x18b42998b6a9a0f) (w 0x55c06d4b6b8e6a 0x42c0c883290a6a 0x280c18489249a13 0x143eb4d0b92ea))) (q (q (w 0x2a143234d0d8282 0x16c43038b171a1f 0x344e190835c9a23 0x57c5874d15825e) (w 0x345e4d78325161f 0x191a68cc5b10a79 0x34762d88d1b8c0e 0x14fa336c66d10e1)) (q (w 0x229c54e8a5d143e 0x22da68fc6471152 0x1c541ae4d218c56 0x18d42038bc49a47) (w 0x143e64d258efe 0x346e2da8d1a9a4f 0x2512694c2b304b5 0x152a48bc917040e)))))) (q (q (q (q (q (w 0x13543ab4d2b8242 0x34b6091854a89ab 0x34be319862d116d 0x1d82698c0df0f5d) (w 0x21406349099212 0x34d6387835a9a67 0x2f269bc407086d 0x34ee04f8d398116)) (q (w 0x1f6a659c1331965 0x29745274d3d94ba 0x293e45988a71076 0xec269fc5bf0c99) (w 0xa3c42343b1907e 0x119a1f9c37107e6 0x7342a784d30072 0x1acc3a3483f8242))) (q (q (w 0x350e395874a9a83 0x5744e84d458736 0x5846394d4782ae 0xb2c166876298e7) (w 0x110421e853c9a93 0xb2c16687669a97 0x353e3bf8ab69a9b 0x1b1a6a8c0dd02e1)) (q (w 0x12e46a9c81311a2 0x354a6aac6ad054e 0x34d46a44d538d5a 0x34da69ac2cb0592) (w 0x1eb440d4d378f12 0x356615386c69aaf 0x2f126adc77b16a5 0x1f6424e4d5d8826)))) (q (q (q (w 0x357e3bd8bc48fb3 0xdd61ba880f1021 0x100421983c319ed 0xb241b0480f8f12) (w 0x1ab46a04d618596 0x358e151874e9a83 0xe546a14d658d82 0x349e69381029acf)) (q (w 0x1a3a6b4c2091a6d 0xb246694d6b809a 0x11644e34d6d859a 0x352e6a5853f0a8a) (w 0x35be27184e70d15 0x35aa6b8c3c715e9 0x18d43b94d6b8096 0x207a6b9c7330826))) (q (q (w 0x198c338481f8f52 0x35de280886e9aeb 0x19da6bcc3c71775 0x1d5a6bdc4bd0986) (w 0x1d826bec3510e36 0x19c26bfc6b30d5e 0x1b943ba4d818986 0x36163318d6a9b07)) (q (w 0x1d4a6c3c52d0a9d 0x13843b04d898d7a 0x10826c5c60d0c96 0x32c6934d8d87ca) (w 0x364601f84449b1f 0x125233bc7450ced 0x1b143a34d938a1a 0x358e1538d629b2b))))) (q (q (q (q (w 0x361a6cbc6e50eed 0x84c6624d99889a 0x14b4090854e9b37 0x367e1f087649b3b) (w 0xdba6c8c2371b21 0x236c2954da182be 0x368e306876491b7 0x369635686b10ce1)) (q (w 0x17f26d3c72f0ec5 0x2ada6d4c54d099e 0x36b61e88dab8d9e 0x36be05285130185) (w 0x144c373847b09f9 0x2a0227ec633014a 0x235436246e78ef6 0x23842954db1904a))) (q (q (w 0x36361ca8d8c9b67 0x33da6dac77b1b59 0x1e24200880f0616 0x340098876901f) (w 0x10ca43bc9e7002e 0x2d3c24a49e787fa 0x211c1fa4b4f8c96 0x211e639856a87eb)) (q (w 0x361a6dbc52d0ae1 0x22cc22687e51aa2 0x14f26a8c64b169e 0x213c2104db98a46) (w 0x30240b84dbb8fbe 0x17d42f088b69b7b 0x351c697856e9b7f 0x29745f6835c9b83)))) (q (q (q (w 0xfec67b4bed9462 0x219424a4dc38f12 0x5bc2868dc58fc2 0xbfc1fd8ce29b8f) (w 0x1242671c7890616 0x29743b24dc988ae 0xc5410984369b97 0x373e1f788149b9b)) (q (w 0x119a6e8cafd116d 0x374e2a5854d099e 0x2fa004c009021e 0x29428985fd040e) (w 0x2d045c24dd58952 0x343e6878a169683 0x33fa6ebc4df0c8d 0x36b45e28b5305d2))) (q (q (w 0x2eec5f0825a9bb3 0x37763938b989bb7 0x199c509876d0e41 0x1c8c34e85610aca) (w 0x1c823b6c3250f02 0x1c8c35d86b90ac2 0x158619287810eda 0x133c35dc00d08cd)) (q (w 0x233a3b6c54b0a9a 0x105467b4ddf9076 0x378e1e783bd1bc3 0x2e562e383a71729) (w 0x209253dca7b0841 0x21ba6f2c60d0c0e 0x347a6f3c60d0c0e 0x34626f4c5c101de))))))) (q (q (q (q (q (q (w 0x15d42a54d198a46 0x24343b34deb8a5a 0x2aa655486469bdb 0x37be3c683d315f9) (w 0x2ada6f8c15f1535 0x16bc3234df38ef2 0x7740e780be9beb 0x315c1748bcc9bef)) (q (w 0x31fe1098c6318fe 0x19326fcc5bf0c8d 0x37ee2de850b8a16 0xa726fec5c70c8d) (w 0x2d3a6ffc30b05fe 0x8dc1a54e018a1a 0x36b41fd4e038476 0x381647084789b5b))) (q (q (w 0x381e0b88a110c95 0x38265cc87250ee1 0x382e5ac838f17a1 0x246a706c3c506a5) (w 0x246e4b389db18fe 0x380a707c3150875 0xd7249fc93f078a 0x2fb2708c84b1462)) (q (w 0x1f7c5f74bed87d2 0x199e35c866697df 0x191c35cca9f0a7d 0x270e4e1834c953f) (w 0x112226ac4d51be5 0x2a143b04e138a6a 0xc946f84e158c8e 0x385e04681cc9be3)))) (q (q (q (w 0x295a70cc5b30c2d 0x30a70dc6cd0bde 0x1dc270ec3010146 0x376a70fc6eb082a) (w 0xef41a64e2199c2 0x27c05e4e238242 0x1d5415e8bba9c4b 0x1de43998ce11c42)) (q (w 0xdc38f835099c3 0x1bac3018e089c43 0xe3c1e18bcd1b86 0x1ac6c94e098866) (w 0x389e244816e9b27 0x19c2714cd6d0849 0x119a715c4510d7e 0x35bc32544d189a2))) (q (q (w 0x1afc22c8a1c9c5b 0x193250eca39153a 0x355c17a4dd79bae 0xf9c130835a9aaf) (w 0x32cc131835e9c5f 0x38c640a88110f5e 0x38ce27084dd0d15 0x122c0b84e2d9c5a)) (q (w 0x236646c84789c6b 0x38de062802d0185 0xd9a71cc2f3084d 0x18ac2b44e3b84d2) (w 0x38fe15682449c7b 0x390622d80f30a89 0x1c2c3bb86d90d19 0x1d22721c74b0e4a))))) (q (q (q (q (w 0x13d42414e458742 0x1cfa349c6931c8f 0x15f43914387870e 0x180425185fa8e7f) (w 0x1806286864a8bf7 0xb404c4e4983fa 0x300a016c0c3018a 0x44c1a6409983f2)) (q (w 0x78c17380ac9807 0x1e3c39140ad83ca 0x39363c187229c97 0x393e0a181491091) (w 0x1562728c7930ea5 0x392a729ca2d0c06 0x37fc4cd4e558b0a 0x32be65783bb19da))) (q (q (w 0x393272bc0550905 0x1e143914e598b0a 0x33c667887669cb7 0x39764538a2d0ab5) (w 0x602324ca3b0c91 0x156a51dc36b00a6 0x39743234e5f8e1a 0x39860a9856a9cbb)) (q (w 0x33b421986f71a9d 0x241237bcc0d0dd6 0xeb450b872716ba 0x1c345cc4b5d8b8e) (w 0x2a7467783ad1a9f 0x398e2df86471152 0x32ba732c77f1819 0x1cc0c24caf8f2a)))) (q (q (q (w 0x39a605181e09ccf 0x2862735c7910e45 0x1cc4b84e6d945a 0x39be3c6872292e3) (w 0x39c60a98b190ad9 0x39ce2b584f30905 0x212273ac5350ada 0x39de0a1814900e6)) (q (w 0x1b410681490305 0x33f41fd84349cf3 0xfc33d825a9cf7 0x5fc02881849cfb) (w 0x2e643868e5c9cff 0x3a0e3c48ae49d03 0x96a5c3cb870e9d 0x283212dc34f17ca))) (q (q (w 0x283264fc453193e 0x11bc4464c8b9916 0x1c2c3474e85932e 0x223c51c88cb0e96) (w 0x16fc2908a0d1116 0x1cc0bd4e8788de 0xb6c05e4e898222 0xba46664e8b8146)) (q (w 0x5540ad8848999b 0x3a3e296856c9d1b 0x2122748c10b1091 0x284a749c123021e) (w 0x1bda675c32519d6 0x13fc3844e959b5a 0x2bc44c34e978d7a 0x272622989c89d33)))))) (q (q (q (q (q (w 0x9ea74dc46f0abd 0x2dc43234e9d80b6 0x1d542d787251d3f 0x3a8e3c88af09d43) (w 0x1a2a752c2ad1aa5 0x21ba753c55f1522 0x2a443474ea98ffe 0x1dd416f83b89d57)) (q (w 0x2e941048407086a 0x3ab65ac886085bf 0x1dd43b98ccd1739 0x114c5824eaf8816) (w 0x15cc5734eb18cc6 0x28b44628c549d67 0x39b673687da98ab 0x1d6a75ac2db04f5))) (q (q (w 0x218c4834eb78bca 0x31a43b14eb9892a 0x3aee649854098d3 0x8ac4d94ebd88a6) (w 0x9561e782549367 0x3a4275fc2b50179 0x149c72e4e91823a 0x3b0e2d986051d83)) (q (w 0xe946b1cd63084d 0x164c2cc853e9d8b 0x3b2609b855c9d8f 0x152a765c3190681) (w 0x2922766c549007a 0x274c0b54a4983e6 0x3bc0f985c11d9f 0x3b4e03b8b449da3)))) (q (q (q (w 0x364276ac1f30c99 0x36461a9834d0652 0x5aa76bc0ed02d5 0x36442a74ed983fe) (w 0x3b6e0778a4a9b23 0x3b7607785c10a89 0x3b7e30583e914a1 0x262770c6a91301)) (q (w 0x2c041a040998c16 0x3b9637587749dc7 0xbae3ba82eb03d1 0x1972773c58114e1) (w 0x3bae3c98ee98a36 0x7a2776c7bf0105 0x1b943b740ab8156 0x14b42bb8a5a9ddf))) (q (q (w 0x311e30f8c4694b7 0x3bc637486250ee9 0xd02590c7871641 0x14345ab4ef381f6) (w 0x3bde18889d49deb 0x5fa77cc31115c9 0x83c0c24efb841e 0x3bfe33e854e9dfb)) (q (w 0x1dd2055c6270155 0x18dc3ba4f018c52 0x1ffc1234f038dd2 0x238e47188929e0b) (w 0x2c8a783c7331c3d 0x1eec4614f098f1e 0x3c3610784349e17 0x13ce2b584f30ad9))))) (q (q (q (q (w 0x3c3e2c2822902fd 0x6ba788c5750ad5 0x5ea789c34114ee 0x2f1278ac20d00f2) (w 0x2a7476e4f178ef2 0x133c2a64f19909a 0x36a42a544cf8a96 0x3c6e3188f109b53)) (q (w 0x108278ec7810ee5 0x3c861d08f1f9c22 0x1a2a791c781148d 0xe143b94f258db2) (w 0x2194248438b8716 0x3ca6111865c9e4f 0x15aa795c2150cbd 0x15ba796c56900ba))) (q (q (w 0x3cc60ae8f2f88fa 0x3cce29685751e59 0x15b279ac15d0ae1 0x82c32d4f3780b6) (w 0x3cee31386569e73 0x3cf636486cd08cd 0x2af279fc06b02dd 0x11f42b84f418c16)) (q (w 0x15dc08a8ac49e87 0xfe42184f458a5a 0x3d2638c8f2c9e8f 0x21c2266c4cd0eb5) (w 0x7c42104f4b8632 0x3d3e0a4817a9e9b 0x36a7a8c6290cb9 0x51c08383290a6a)))) (q (q (q (w 0x3d5631086569ea7 0x1c227abc5310a95 0x5447974f5985ba 0x3d6e77185409e5f) (w 0xc647aec3e906b9 0x3caa7b0c1371ebf 0x14cc7964f2b8c52 0x3b8677089ce9ec7)) (q (w 0x1d9a6f6c83b1bd9 0x2340634f65950e 0x3c1a7b4c5191ecf 0x258c6ab4f078ef6) (w 0x1dec6ec4963939a 0x355e0fc8420939b 0x2b9a6ecc4830ad1 0x15aa573c11b0aee))) (q (q (w 0x15aa7b5c5330c5a 0xcb41b54f6d8a66 0x28ee0a78a3a9edf 0x19727b8c21d02fd) (w 0x1dec3a94f7389fe 0x1c8a364c7330d92 0x16bc6c44f758b06 0xce44384f778ce2)) (q (w 0x3dee3cc87229ef3 0x17942a44f7d8b0a 0x3e06138836a9eff 0x5fa7c1c11b069d) (w 0xf40c04f858422 0x154738403d8066 0xc5c1a04e7180a6 0x8740bd4f8786d2))))))))) (q (q (q (q (q (q (q (q (w 0x65e0cb80da9f13 0x10827c5c25116c9 0x3d45224f8d8742 0x3e46529835e9f1f) (w 0x4c006801710d9 0x1034682486d93b6 0xa745ce83bd13b7 0x384a682c30d0602)) (q (w 0x384e2b7856b08fe 0x2cfc59b863f16a9 0x2b1a7c9c3e90e4e 0x164c24e4ac785ee) (w 0xfbc56a4f958986 0x1c9c51f4f9787da 0xb4c1324f998b7e 0x38527cdc68b0d1e))) (q (q (w 0x1d6a7cec5bf0e4e 0x1ec27cfc3cd0f2a 0x2f427d0c0e901fa 0x43c3d94fa38b7e) (w 0xe140ce4fa58a62 0x3ea62058c0c9f4f 0x28c409b8a5306b9 0xdfc14e4fab945a)) (q (w 0x1d5c3a982c11f5b 0x3ec60a5836c9f5f 0xbe01d802f0509 0x38f2417c82f0681) (w 0x5245794e3d8a66 0x3e9e7d381e295e7 0x2cd639383ad1669 0x5fa7d9c3ab0e95)))) (q (q (q (w 0x15ec2b74fb58b0e 0x3c144084fb782a6 0xcfc156874e9e0b 0x3ee651c8af90756) (w 0xa5e148829707ad 0x157a444c5211111 0x3eee2378cdd1522 0x2e624acc6a912b1)) (q (w 0x5aa7dec5c7074e 0xad40174dbb9b76 0x3f061fe8e3a9f7f 0x6f606281bd0181) (w 0x19d27e1ce0b1115 0x48c4894fc588a6 0x3f1e0b08ad89227 0x3eda704c7891c11))) (q (q (w 0x25644b94fb78c42 0x146c11380c492b3 0x2ace559855a92e7 0x3eea7e4c71f069d) (w 0x1b946064fcb8c16 0x3f3e41a87629f9b 0x15e47264fd187d2 0x3f563cc8c609fa7)) (q (w 0x1d82644c4691911 0x29627ebc7270c16 0x14343264a598b7e 0x3f6e09685709fb3) (w 0x5c27a3c20f1e8d 0xfec6484fdd83de 0x324673d8cfd179a 0x39ee0a7807102f5))))) (q (q (q (q (w 0x33b27efc7190a9d 0x13b43304fe18dd6 0x3f9639688709fc7 0x2d9a7f3c4b70ba9) (w 0x3fa66c584dd0e1a 0x192a5f8c32b17e1 0x20aa7f5c60309fe 0x53461c4fed8b7e)) (q (w 0x3fbe03b81849873 0x1d6a5a1c0631685 0x17a42664ff18d9e 0x14b42b988ec899b) (w 0x8d6221823491db 0x3c42221c4430cc9 0x1dec7e646658a5a 0x251e3c389469e23))) (q (q (w 0x3e5278dc52d1e35 0x17744514f958d5a 0x23be39988ee9147 0x39d250ec5c91439) (w 0x1ccc26a4e75801e 0x25b608d896c89ab 0x32425cac1f91729 0x1e246d64c918f12)) (q (w 0x26ce3cb89b29b5b 0x37524e5c1f31395 0x7cc6f44dd5893e 0x3a563c48e949bd3) (w 0x2237bc77f0ded 0x1de426a40098a62 0x16c42de849c89ab 0x25640758d309f9b)))) (q (q (q (w 0x35f438c8efe9a63 0xf4c2f987570eb6 0xfc2684eff8242 0x35f43ad87190a9e) (w 0x17cc09083d315de 0x3fd67bc85409fe7 0xdc44088c7d0469 0x285c3b082af05ae)) (q (w 0x21ac4858d410e8e 0x222c5bd8a3910e2 0xc8409c80cd1432 0x3364ac85211dc2) (w 0xabc16b83711021 0x35043a38a170ec2 0x222c5bd8a391216 0x1e8c238813b0aba))) (q (q (w 0x256477087c90f96 0xabc1b88dce9fef 0x242c6a08747142e 0x25644458b7b1472) (w 0x1d1c15788109b9f 0x239448288f51afe 0xd5c1b883ef10e2 0x6842d14ff992b2)) (q (w 0x350419b849d01fe 0x24144858a3910e2 0x11bc2218ff90eca 0x1ec46e7855908d6) (w 0x4ec09b87a90f5e 0x6864ac8ff71dc2 0xfbc3d688d10d89 0x1d1c50b82af06e2)))))) (q (q (q (q (q (w 0x2dec51c890b1a82 0x3340d08a191116 0x113c22a84530a42 0x110c47240cd92b2) (w 0x11bc09c83570f62 0x15642ad8a1708e2 0x25647708a2d14ba 0x1d2c066853e8343)) (q (w 0x11540d088f510fa 0x36ca066c52108a6 0xdc41f782af102e 0x1d1c3a5846b08de) (w 0x156450b87611afe 0x2c345168a5d11fa 0x1484066853d10fa 0x90c1a140cd92b2))) (q (q (w 0x114c5b4853c8343 0x1df45a943378a42 0x110e3c38ee886af 0x168e01b820b0399) (w 0x2da639a85e115dd 0x1c826e7c6a912fd 0x21fc66e4ee98cce 0x28c45168f9090ff)) (q (w 0x14a4098855c9f23 0x19d27fcc46f1fef 0x196a785c3431e16 0x39b40b54ffb8b16) (w 0x22c608b88b09cdb 0x319a7fec1370f79 0x1c3c38a874b1756 0xbd44b1881e9fff)))) (q (q (q (w 0x19ec233481f92b2 0x11bc3454963807e 0x992800c6630d17 0x4c42ad4265808e) (w 0x3c003812aa007 0x206445086148257 0x4016237855c9143 0xd7a803c5330ae1)) (q (w 0x14f2190c1390642 0x28e454e85c9176e 0x1e8c3e480fe976f 0x45c73340ff92b2) (w 0x51c083817e9ccf 0x402e0968fbaa013 0x612806c6a913d9 0x3bf2807c5810452))) (q (q (w 0x2b1a808c11b00ee 0x27a2809c4391406 0x40563938b990c16 0x3f2e4a58fcb129d) (w 0x40567e585c72029 0x3f2c80a81f71249 0x38745048a0713ea 0x97434f870504fe)) (q (w 0x18dc31788b684ff 0xa1413f87771f97 0x1c0059013085a 0xf141e3838f049e) (w 0x280c1fc427f825a 0x2b1c1728284a02b 0x9fa35bc6b7179a 0x1adc38d804108c2))))) (q (q (q (q (w 0x244c1929015064e 0x2c12783530786 0x2f3417181e684ff 0x17f425785a50b56) (w 0x9fc01c854f09ae 0x1c7c809842d050a 0xf144899015064e 0x93c1a983c3078e)) (q (w 0x4034107817b0016 0x40442bb85830d4a 0x153a13fc11b00ee 0x128425684450bfa) (w 0x16c188828485c7 0x8ec38f832905c6 0x10b61e283c7069e 0xf1c0a4814305c5))) (q (q (w 0x5d42168237078a 0x11222d5c11b04fe 0x8dc2d585310292 0x5d413f811b085a) (w 0x1ad428e870882eb 0x9ac5e684a50956 0x894215842f050a 0xb8c038817b0d6e)) (q (w 0xd3c11d871f0652 0xedc1e3827f0236 0x46c58d4225878a 0x5d4112828302ea) (w 0xa6417b8f4682eb 0x5d41a982491c06 0x280c14e42258236 0xd341938e03044a)))) (q (q (q (w 0x46c0ba83530492 0x9ac14241758b06 0x9ae1418efc844b 0x1c456382250539) (w 0xca46d482e3095e 0xedc1e2823b0e3e 0xd4c1a783c3078e 0x9ac0ba827f0236)) (q (w 0x3e4a0bac11b02ea 0x196a135c3190742 0x1de45a9427f9fc6 0x4e409d80fe8533) (w 0x17ac32e42e3826e 0x15cc7bf442b8a2a 0x12961d2874a885b 0x107a255c1fb1c71))) (q (q (w 0x12be1f483191c22 0x72417382bf1f59 0xb9e0f28acb038e 0xd741ad804b027d) (w 0x183c3088ad4827f 0x1444006451d92b2 0x1df46ae45178a2e 0x192c25b86468b57)) (q (w 0x1ad64ac8c7c896f 0x1235bc9590f45 0x25643d3400592b2 0x1e9e4ac89c68f47) (w 0x1ea23d8c9590f61 0x25643d747a992b2 0x20564ac88148f5f 0x204240bc959102d))))))) (q (q (q (q (q (q (w 0x25643d6481192b2 0x20364ac880c8f5b 0x240a147c959051d 0x25646a5490392b2) (w 0x2c6e4ac8d0c938f 0xdd256ac95915a9 0x2564693437592b2 0x34364ac8d8e98fb)) (q (w 0x32ca1f9c95907e5 0x25647184cb392b2 0x352e4ac8f969a4f 0x3e82417c959105d) (w 0x25647824d8f92b2 0x36a62808ad492b3 0x384649c857713d1 0x38442ba85831265))) (q (q (w 0x38c608289d09c23 0x38e6082811113a1 0x3bf63d788090461 0x3f9c782c8231139) (w 0x3e5e3d788149f27 0x2e5a7d0c7fd048d 0x21542104fad81ea 0x1ebc4004fe3921a)) (q (w 0x86403c81829fcf 0x40364a98939124a 0x2a7a725c5791c95 0x60a808c6050b62) (w 0x3b4c46e89d100e2 0x404e09b8e6c91bb 0x1ec424e501581de 0x32c02684dd202f)))) (q (q (q (w 0x2864321802908b2 0x2a9c29f853d0ab2 0x241c4858a9d1696 0x40663058521120a) (w 0x406e280846b0919 0x10da6fec1f91bf9 0x3f3c5b7501d843e 0x3f3e13086dd07de)) (q (w 0x407e29a81590ad5 0x2f0a732cfe11cc9 0x7327f0cc510e1e 0x19c2810c2c30582) (w 0x54c61d4c87990e 0x204c44d85d09877 0x384c241856e8ba3 0xd04013822e9137))) (q (q (w 0x1e8c09e5023867e 0x1824302886e827b 0x409e166852aa04b 0x405a779c39f1de5) (w 0x48c2a75029889e 0xc6409b835ca057 0x3dce7b9848ca05b 0x8c279ac47f1e69)) (q (w 0x54c1b5502f85a6 0x1c9c30580cca063 0x40ce54e8ba8819b 0x40d60c180d30309) (w 0x376281bc7e502d9 0x1dc281ccf330a5a 0x3a741b4503b8f0a 0x4648074e9d86ce))))) (q (q (q (q (w 0x40f602787a8a01f 0x157a81fc1190309 0x1c547645041826e 0x14a4438504386be) (w 0x411e0c381e4a08b 0x156a824c11102f5 0x54c0c1504b8272 0x14f401482e2a09b)) (q (w 0x182c76f855ea09f 0x16e42e5886ea0a3 0x197207fc7a901fe 0x14b421650538bce) (w 0x17942968ecc885b 0x2c6658c856aa0ab 0xd9a82bc3e715a9 0x9c1225059864a))) (q (q (w 0x41760a6817aa0b7 0x205a82fc2d715a9 0x2832830c391073a 0x418e5168a5d143e) (w 0x319c2e68fff14f1 0x16fc5da4a79874e 0x322e2378c8aa0cb 0x32c623b813b1961)) (q (w 0x31da833c1ff0849 0x5342b750698826 0x15b472b817ca0d7 0x41b651690049caf) (w 0x322a79bc05f1e6d 0x120a645ca2d118a 0x2cac816405f80be 0x41be08d834c9657)))) (q (q (q (w 0x3b7c52988e70ecd 0x41c6305813707d2 0x41ce7cd87af1011 0x4144529868916a9) (w 0xfa4838860b1dbe 0x16cc35a5071826e 0x26463548990a0eb 0x232450687110d15)) (q (w 0x182c7eb89071696 0x41e63058642a0ef 0x123283dc0f5163d 0x109a5eec67117ba) (w 0x294c4734aa99552 0x4dc55e88e794a2 0x2eac5d44a5187d2 0x120a83ec7471757))) (q (q (w 0x114c2a0507f80b2 0x32ca841c0f52103 0x384693508580d2 0x42261ff8438a10f) (w 0x4102845c38f0681 0x4bc0b550418c16 0x19d471f8670a11b 0x183436d87609c7f)) (q (w 0x3d42298b1ea11f 0x188c2b98658a123 0x16dc6dc50938bce 0x1eb44684db988a6) (w 0xcb40aa8c30a12b 0x12f43264c318a62 0x193284bc507092a 0x426628384511b02)))))) (q (q (q (q (q (w 0x1a403387a31039 0x14a43d4509b85ea 0x4c409a87b0a13b 0x1cac1cc8748a13f) (w 0x428e0ff8f8ca143 0x1932602c5c71809 0x11c82150a58b7a 0x2012821c1370092)) (q (w 0xf8421050a7901a 0x137c271848ca153 0x42b60af8cb6a157 0x2052853d0a70461) (w 0x2eda857c3eb07ca 0xcc2a850b18a42 0x42d60368af2a167 0x354a85bc1131f69))) (q (q (w 0x1c2c34650b99a3a 0x42f603b9048a177 0x1ea2285c5c30a15 0xf8c40850bf8276) (w 0x32c61318cb0a183 0x1a3616782d70d19 0x1f5a6aacd550ce1 0xa123ebc13f000a)) (q (w 0x2a62861c25d047e 0x1c545c14a9988a6 0x114c12350c59de6 0x1eec54e90c4a18f) (w 0x432607e87a8a18b 0x16aa4c8c9911405 0x11dc2ae45ab8c52 0x2c8a501d09f0f62)))) (q (q (q (w 0x360429e4b238f26 0x13944d54d8188b2 0x174a865c6110ab2 0x18a422150cd8936) (w 0x433e29090808887 0x434620987870ee9 0x49a869c6c10e91 0x35e66b88d790076)) (q (w 0x1d8a86ad09f1f99 0x121c0b650d787d2 0x121e29085410aba 0x210286cca9b1351) (w 0x12721d9c3b3051e 0x1ebc119484188d6 0x1c9c858849c8467 0x210286dc60f0c22))) (q (q (w 0xd1a420c43f213e 0x420a86ec39d0482 0xe9486950df8a42 0xf1c3cb843aa1a7) (w 0x33464c88cd0a1c3 0x367e3928d9f06d1 0xfdc1fe82390539 0x438e4c8836906d6)) (q (w 0x1ac635986b111c9 0x1d94272872d0939 0x27c03050e58ece 0x43a626e864aa1cf) (w 0x43ae2e485b710dd 0x1cc224bc4972199 0x2721b9c59506e6 0x15c13d409d85aa))))) (q (q (q (q (w 0x1c6c37586e506de 0x104c0f487730eea 0xcd447242d58296 0x8ec11c8366866b) (w 0x35ec2c985d28b2b 0x1cc620087728ba7 0x344a1abc6ef06ad 0x69421046ef8272)) (q (w 0x26441fd41a58352 0xa764c8829c8353 0x2dd21fcc99107f1 0x26445d243fb9322) (w 0xf064c883c096eb 0x2f321dec9910779 0x26441dc4ba59322 0x2f364c88c968773))) (q (q (w 0x102a57bc99115ed 0x2644631440b9322 0x325e4c88ce698c7 0x2d6a673c99119d9) (w 0x264467f4b5b9322 0x33664c88cd899db 0x23c262bc99118ad 0x264400648f19322)) (q (w 0x27164c889c4801b 0x317a4c1c9911305 0x264415b4c5f9322 0xc264c88308856f) (w 0x5a009c9910025 0x26444e640179322 0x338e4c88ce2939b 0x370a3b6c9910ed9)))) (q (q (q (w 0x26446f14cff9322 0x1aee4c886ba9a27 0x38226bdc9911c45 0x264474a4dc39322) (w 0x1bde4c886f69bc7 0x37fa63fc99118fd 0x26446704dff9322 0x32464c88c9099c3)) (q (w 0x32ba6d6c9911b59 0x26445c44caf9322 0x38264c88eae9713 0x26ca16fc99105bd) (w 0x26447d749b39322 0x3a564c88fa89c47 0x3412563c991158d 0x264428b4d059322))) (q (q (w 0xb9e4c882e68a2f 0x3992757c9911e8d 0xc7c47249919322 0x3b84065813c9ccb) (w 0x39963958e64827b 0x20527a3c15b06d9 0x1eb41d84fa987ce 0x3ebe70189c48763)) (q (w 0x245c10982091221 0x10d41db8ac6922f 0x4336203878b0872 0x43b61e282231591) (w 0x1e7c1888cfd192d 0x43c61e181a8a1df 0x10d2879c4390876 0xbdc1818ba50352)))))))) (q (q (q (q (q (q (q (w 0x29cc80250f3a1e6 0x43de1348ba4a1eb 0x1dd46b486eb0771 0x43e620387890622) (w 0x10d421d83030351 0x2a6c38d8772a1f7 0x228287ec14b0826 0x166e385859b1ade)) (q (w 0x43fe1fc8ac70861 0x2122880cdad15bd 0x10e2881c00d002e 0xeec0d49105958e) (w 0x43ee3bf90fb0796 0xf1c701877f2201 0x441e1e38ac8a203 0x10ec21a83f7158d))) (q (q (w 0x339c563899aa213 0x33b24cdd1090776 0x10547724e1f9c3e 0xa72885cb5b2213) (w 0x3e9c0f4510d882a 0x1dda7d3c1490152 0x2b5e38d832715ae 0x1d3a7cdcd6b1f35)) (q (w 0x1c3c19f510f8742 0x408c150841ea223 0xe7440a5113867e 0xe9c4a051158722) (w 0x14f43348bb2a22f 0x4446888874a9767 0xf9c40490050461 0x44661ae835f0f5e)))) (q (q (q (w 0x446e09d84710ab9 0x447611d8237069d 0xbaa88fc6630ce9 0x3ec49642eb882a) (w 0x25324a1c943124e 0x3ed2890c2050422 0x52c06e85530a6e 0x8147da51238c76)) (q (w 0x449e1028940a24b 0x442e3bd910b0dcd 0x104420583bd15c1 0x44ae05180bca253) (w 0x2a063be83c11501 0x1ccc3b984111c45 0x53c574512d8efa 0xbec183829c95d3))) (q (q (w 0x44c60c9829ca25f 0xf040e681c90116 0x44d60a58fb4a267 0x12f44528d8f0a81) (w 0x18562c988a10c2a 0x2eea452c20f21f5 0x924871425184a2 0x103c204829ca1f7)) (q (w 0x300c38d8b22a26f 0x3f409e4c0387a6 0x42de10290b6a273 0x2d6c89786eb0e11) (w 0x1d4c3aa84cb077e 0x2eea89dc7330d9a 0x644173513d8492 0x35b66b68422a27f))))) (q (q (q (q (w 0x249c085811d10f5 0x21ae394886aa283 0xcfa09ec04d0279 0xda28a1c39d0482) (w 0x2a560968c33152a 0x30ce2f682eb1501 0x30ca1abc3571501 0xd5a619c77d0c52)) (q (w 0x4c88143578bda 0xfde1fb829ca207 0x28328a2c3251f01 0xb3c1185147945a) (w 0x1272118c3210dde 0x347425b909f09ba 0x182c0b280f30c96 0x64c87f5149887e))) (q (q (w 0x25a8a5c1c921ff 0x71421884d7061e 0x135e87f83f92296 0x420287fc797220d) (w 0x9bc7a35107953a 0xe361c6829c9e8f 0x452e5ad91371615 0x85c4cd514d87a2)) (q (w 0x1e7c876514f8f2e 0x3d3e0388f4ea1db 0xfe289fc143227d 0x3c3421d91518606) (w 0x2b1e5638c969e1b 0x3c348a9c3cb0776 0xff41fb51558f2e 0xff622a902887ef)))) (q (q (q (w 0x40a60aa815b1129 0x246457a8be52296 0x1ec28abc32512d6 0x21ea8acc0e301e6) (w 0x44dc7a38b0b02aa 0x246457a8be516b6 0x24a619289291276 0x44fa21ec43d07f9)) (q (w 0x44dc7d8493b802a 0x2a743318d809f63 0x8448aa515b9442 0x3ec890817aa2ab) (w 0xab419f515d81ba 0x1d8c813841ea2bf 0x4586287865ca04f 0x1e7c5c451638f26))) (q (q (w 0x44dc5d8829ca2cb 0x45a66a4841ea2cf 0x43aa8b5cce70869 0x14f407480fd0f52) (w 0x32342ac516d8a82 0xaa4123516f88de 0x2dbc8178768a2e3 0x44b62f6912ca05f)) (q (w 0x33bc2e683ad1121 0x45ce1de8af49123 0x33540bf8585134a 0x27d28bac21d0296) (w 0xe9c7c58b851756 0x16144a989a50b9a 0x3e160a58f84a2ef 0x3e12474c32511d1)))))) (q (q (q (q (q (w 0x2d944ae5179a2ee 0x45d48bc517b846e 0x52c1fd5175a2f6 0x45d68bd9175133e) (w 0x2f941de91371c75 0x27428bcc325069a 0x2eca8bec15b02aa 0x1a9c47d89a11382)) (q (w 0x7142d7838f170a 0x44dc0ea8091038e 0x56c0aa889706ce 0x40145488cdc8123) (w 0x268c35389a1112f 0x2ece12e82711523 0x45ec290812d0122 0x2182048c9a50416))) (q (q (w 0x427c1fe849121b6 0x2a4486dc13502ce 0x1844307852108de 0x3cc0718999134a) (w 0xdac12e917f9346 0x45d449680911f02 0x180c8bc85210c16 0x2682048c0dd22f6)) (q (w 0x222c43886630d4e 0x148435089a3200a 0x1a9e09689a50e4e 0x21c448586850ec5) (w 0x2a44802888b16f6 0x1a7447c90db1346 0x1484353836d07c2 0x266439386110c1e)))) (q (q (q (w 0x1a9e4d280f301c6 0x1a9c12e827122fd 0x45e44968091062e 0x180c305917522f6) (w 0x24e2048c52101ba 0x21e2353c95301de 0x9741388859112e 0x93c096815b02aa)) (q (w 0x3e2c5b283fb11d2 0x10648bd80911286 0x180c30591750e82 0x2532048c52101ba) (w 0x267c49a917901de 0x45ec29091750122 0x246305860301ba 0x45e4474c6a91349))) (q (q (w 0x455c4f748f9a2f6 0x3bc00c492d933e 0x313c509892902aa 0xd3c89b824f1e8e) (w 0x24a606e832517ca 0x26944a18e55134d 0x24b406e917b1252 0x374305809111f2)) (q (w 0xd9c13491728123 0x23e61928a092252 0x27dc444869d13fd 0xb841b3812d0822) (w 0xd3411f83bd04d2 0xc947c588f916ca 0xd9c0968bb29253 0x26a4209852121b2))))) (q (q (q (q (w 0x1c6c78e492d934a 0x26944d48413125a 0x24b6301917b22f2 0x26665048cfb0d4d) (w 0x1b844ab80ef1279 0x1b8606e835507f6 0x93c37087811c11 0xc944cc8b6517ca)) (q (w 0x43f24ccc60301ba 0x26944d489430f02 0x180c048892d1332 0x45e2048c0dd22f6) (w 0x250e06e892da2f6 0x19c46cf8d89140d 0x242c8bb86550ca6 0x2dec0bd81811442))) (q (q (w 0x45bc2ac80631116 0x198c192846f08a6 0x14840a5914513f6 0x2a920c0cf8b13ea) (w 0x7b42e08e5d027a 0x52c0c08fb513da 0x254c35380ef01f2 0x14842a985371286)) (q (w 0x24606e809106aa 0x4f64a680ef1269 0x24647486a90121 0x2a9c50c91490ab1) (w 0x11220c0c52116f6 0x9c4333872101b2 0x33642058ceb06ce 0x2f9412786e111de)))) (q (q (q (w 0xc947c5892916ca 0x244474841901ba 0x21ca048c0dd22f6 0x44dc0aa836721ee) (w 0xfec06cc32502b6 0x2d941a68be5049e 0x3748bd832501ba 0xabe15783b08cab)) (q (w 0x1d2c3a3837105ae 0x1c9c2df8a171356 0x1b862c48e6a8763 0x2e9232ac65511d1) (w 0x24432a49299f82 0x44dc1de913c8123 0x45f41b68655881e 0x42c08e89d104de))) (q (q (w 0x1ae24a1c975125a 0x1ae629080990b82 0x452a4ccc72714f1 0x2664503834d17ca) (w 0x45f48a289fb0cc6 0x3e2c4fa8975064a 0x26664a985211232 0x45c0838ad913a1)) (q (w 0x31e24cfc3250296 0xba4d0c727074e 0x2d6c1df8269225e 0x25d4192917d1386) (w 0xbe29089a1140e 0x44dc6688b0b0719 0x2eec093824901aa 0x14dc017914d1386))))))) (q (q (q (q (q (q (w 0x281c4cf8975064a 0x266429089531342 0xdaa017c0911286 0x4744e8826f22fa) (w 0x25d419288f90216 0x24648be40d5805e 0x390a1c6c3251536 0x2c3430188c511fa)) (q (w 0x17346338c7510fa 0x14841c78b5b140e 0x9c44fd89c312ea 0x104c1b3825d04d2) (w 0x14dc09680d3024e 0x2a6c47cc953064a 0x282406a8cfb071a 0xbe1928091005e))) (q (q (w 0xef4134865506cd 0x3ac443c40d5864a 0x44dc42c836704e2 0xc9411f852102b6) (w 0x3efc89b438d8492 0x1aa4017465586ca 0x21e464c8874805f 0x53c09348598032)) (q (w 0x311243ac0d3000e 0xfda43cc34d16b6 0x9441c649438492 0x47408580d51776) (w 0xe3649f896081ab 0x9bc5dd894310e5 0x284c170836b077a 0x42c08e838d01aa)))) (q (q (q (w 0xc94048819f125a 0x32d450440d5805e 0x2e943a582690e4e 0x2bd44ba8325071e) (w 0x17346338b0d11fa 0x43ba1c6cd71140e 0x182c4f6892d94ea 0x282450385cd18ea)) (q (w 0x274408b88f91af2 0x14dc09680d310ea 0x26f44a9838d12ea 0xfdc585438d8a42) (w 0x2eea47cc3c3174a 0xe3447cc8f921f6 0xe361928975137a 0xd345f2824f01b1))) (q (q (w 0x26fa06cc32516ca 0x9c45ad89bb1932 0x2f8432a836704d2 0x36445880d3024e) (w 0x4b41928537128a 0x2e941fb8e3a81b3 0x1956192834d17ca 0x2162458c3251251)) (q (w 0x49c0b98e6b0d42 0x34c43a88b117c2 0xe3429b80d90caa 0x5cc39140d9825a) (w 0x165470181270852 0x540058961223a 0x3661c6853701b2 0x23f43a587270b41))))) (q (q (q (q (w 0x26fc2e68c67161a 0x5ce290838f16b6 0x199c06b8bbd0539 0x2eec12888730492) (w 0x251443c817317c2 0xb84509914506aa 0xc941b5826f0472 0x3641b5823911f2)) (q (w 0x244192802f01aa 0x225c4fd402f91d2 0xbec142825d04da 0x93c50a8077077a) (w 0x25d40a1814913a2 0x16bc7e14091825a 0x1c144fd8659200a 0x35622985210d3e))) (q (q (w 0x144406bc06b1249 0x17ac27f88b7066e 0x196c32f85af0bb6 0x356528860301aa) (w 0x82c04889390b16 0x4b429085530a6e 0x5ce5d58b8481b3 0x2742128c3a70b9a)) (q (w 0xec2136c1430292 0x242c3a58abd0346 0x39744458b7b1472 0x182c2df8c751432) (w 0x254a0d1c7270a42 0x26bc290825101b2 0x285457084d681b3 0x24b44de438d878a)))) (q (q (q (w 0x4b40d189ed01b2 0x36601789af12ea 0xca41d8c283069d 0x3d3c0bd807713a2) (w 0x176c45b44298226 0x196c215850f09af 0x4dc06a45a18cbe 0x14dc21489390b16)) (q (w 0x3564d7820b0aa6 0x68c09b90b71271 0x154c29b80d513da 0x35606c802f135e) (w 0x35406cc25112a5 0x43b44f640d58a42 0x44c49c81370346 0x26bc4ba8209071a))) (q (q (w 0x68e06a89bd005e 0x9464ba821721dd 0x173412880cd13d9 0x3544de81a312a6) (w 0x168206ac02f135e 0x2442c581a38f0e 0x148429b820b0c52 0x276a128ca090aa6)) (q (w 0x94232ac29d173a 0x874214425181aa 0x82c31481a28853 0x10a429b85530b16) (w 0x2ff452241a39412 0x68a214c5210a82 0x19320d1c0d504a2 0x24e40ff82519c4e)))))) (q (q (q (q (q (w 0x26f2048c12d0122 0x2864301809121f2 0x25d4290812d0aba 0x382c454888b0fba) (w 0x3b22048c5bf08a6 0x94609b81ff04a2 0x4034350c2011fb1 0xc3c492425184a2)) (q (w 0x24e42188d930e0b 0x27b485b84070412 0x24412889bd078a 0x1f74430888b1152) (w 0x14dc2c384531c16 0x67c2a989af0a42 0x3b22048c9ed0b7e 0x68c04842519d56))) (q (q (w 0x24606a8a09005e 0x27ec237859b1725 0x1d2c3c387251dde 0x1afc44588c711fa) (w 0x2ea46248e0b161a 0x18a431d852108a6 0x254c1d385cd1412 0x26f453a90cc8347)) (q (w 0x25d4770863b0346 0x68e04880d51412 0x1a7c1f38d6d13f5 0x37f46a2860515aa) (w 0x22a446388fd2036 0x1b0435f884d10c2 0x2ea46248e0b161a 0x7e42e6852108a6)))) (q (q (q (w 0x98456a459b874e 0x68c2cd89ec90b3 0x26bc0488ee112a6 0x9b4534459b805e) (w 0x249449c80631cce 0x19040fb81f3066e 0xc446e1433783da 0x382c4458a19066e)) (q (w 0x154c29b858708a6 0x101c4f685cd12ea 0x161c534433792a6 0x41c08b89d100e2) (w 0x4dc49c820f1f6a 0x154c29b8337025a 0x2440d1859b137a 0xbc4d780d51412))) (q (q (w 0x1e4c28d86608123 0x300c2a985370b16 0x1cd43138dd081ab 0x7ec06a89248347) (w 0x7b45038c031272 0x22dc5ad8afa81ab 0x30d4313861d0146 0x25d477587930a36)) (q (w 0x7d40f889251272 0x281c0f680d512a6 0x22da06ac5af13da 0x68c7fd43378c4e) (w 0x281c1e98b230f26 0x14dc60181a38416 0x16bc4f68a070aa6 0x222486188968b37))))) (q (q (q (q (w 0xbec290869f13f6 0xca408383b08c83 0xec603b807113a2 0x19064ba8b5b0c82) (w 0x22dc439c62722c5 0x1d5c3ad87350d9a 0x16bc10887930c82 0x40f41b0464193da)) (q (w 0x21bc51883e90dde 0x138c22d87db1142 0x3b6c80a842902d6 0x16e432086a71272) (w 0x3542cd89530b96 0x8944e840d5940e 0x5ec08381170692 0x2d6c17d83b1044b))) (q (q (w 0xd26503821112ea 0x1d6c39a86cd116d 0x1e4c43983490eae 0x24e41a4c211140e) (w 0x16bc06a812d026e 0x3564f689af1dc2 0x40141d8c69f13f5 0x2ea42cdc87d145a)) (q (w 0x1bb438446418a42 0x1bb65ad875105f6 0x41c08b8fa713a1 0x189c28786ed192a) (w 0xd242ec85e9116e 0x84460189750f26 0x22fc320812d140e 0x14842298ba91106)))) (q (q (q (w 0x301a1a4c0d513da 0x24e44a986a703e2 0x19042f681a28c83 0x3541a48939026e) (w 0x26bc290853713da 0x9b206aca070aa6 0x68e1e990b7142a 0x282430189751399)) (q (w 0x17042908e5d0c16 0x154c31d81a312a6 0x68c4a981f90a6e 0xd2629b85530c76) (w 0x45c376c07113a1 0x8967da8225020e 0x24945d4850d1545 0x2d6c17d8225041a))) (q (q (w 0x7e42e089750a42 0x154c31d81a312a6 0x360487242258a6e 0x1c2c3d88a9d1442) (w 0x302c3b280f91152 0x264688860b2032 0x170429083e90d72 0x18bc70f409983f2)) (q (w 0x44ec11286e70bf2 0x4b44ba877b1b6a 0x4ec04c8a090e66 0x68c4a983490272) (w 0x26629b85530c76 0x68e3058edf1431 0x16bc2e08aef12a5 0x19543019108844b)))))))))) (q (q (q (q (q (q (w 0x8943208e5d07a6 0x25d4290877b1b6a 0x2824399893903fe 0x26449c81370346) (w 0x281c4d78ee101aa 0x148487a8ba88133 0x27b453a90fe81ab 0x242c5bf4349937a)) (q (w 0x286472e8b7b044a 0x2b2430583e103da 0xc443ca8a090866 0x8961e385212202) (w 0x26f2320c1fd1249 0x8965038349044a 0x24e410787951e19 0x26f41e38225026e))) (q (q (w 0x26bc0488a070132 0x121a017c02f12ea 0x2a743f1809196f6 0x27ea04cc8331072) (w 0x89634d855d08de 0x27421a4c6a513e9 0x1b9e7a7817b00ee 0x34ea017c02f0691)) (q (w 0xf4c653475180de 0x225e16e81e890eb 0x1d2a450c13907f9 0x52453348f99756) (w 0x1aa4017492980e2 0x3362df80cc805f 0x1ec232ac3bd0ca9 0x24b6507849d1962)))) (q (q (q (w 0x24fe08983bd06a5 0x22824a1c7a92049 0x283c802848d0c0a 0x148488d846f141a) (w 0x32545818cac9143 0x42ac00f80fe928b 0x2c345c984911752 0x22e44608a2d1742)) (q (w 0x222433a81390276 0x1484331846f1d62 0x1ac49140ff88a6 0x26668ac849c92c3) (w 0xd8a4cfd0371125 0x1d421b1c47704c6 0x410c0b74751860a 0x269e2df8c069347))) (q (q (w 0x26a64dd878513fd 0x1472017c02f11d1 0x17ac00b49bf8d82 0x324c29e49db8bb6) (w 0x2ea480d8fcc93df 0x223c3d88a9d10ca 0x28348b780211116 0x14f207fc52101fe)) (q (w 0xb4c3b149f79eee 0x2ea4539911a94cf 0x23f43a34a738a42 0x27bc586870b14f3) (w 0x2a4635f84590a7a 0x2a8e88d84711919 0x124a564cdc502dd 0x17b479c4ad990ca))))) (q (q (q (q (w 0x2bbe6f08cec95c3 0x2dec465890b18a5 0x184436d8559111e 0x16143914af588ea) (w 0x2c0e2c2879c95f7 0x2c8e3018eef13f5 0x22da26bc5eb09ad 0x28622f5c61b0c4a)) (q (w 0x21f451680d51646 0x27ba591c5211752 0x1b3c1fc49ef88a6 0x222c54e8ff496ff) (w 0x114c29090051112 0xce433a4b9d8cc6 0x2a7451088710a82 0x8fc6c78eb09757))) (q (q (w 0x38cc12e8285093a 0x123466e8d6b00c6 0x2eac43088c70922 0x198c2e485b7173a) (w 0x27ec229846f11f2 0xbc290869f0e0e 0x446c8b64707939e 0x20e43088a9d16f6)) (q (w 0xfa41ae89771066 0x90c5574bb38632 0x12743d48d8f177b 0x300e2db85c921d6) (w 0x11ac55e8b4d1725 0x4ec6018b4d8c22 0x1c9c3834c038272 0xbc1d087871412)))) (q (q (q (w 0x14845d9470793ea 0x114c2908c029767 0x302e1f591689807 0xd1c86e8243105e) (w 0x213448288870f76 0x281a61ac541163e 0x19c0b647078e0e 0x2c1419a887c98a7)) (q (w 0x11d475343358a82 0x1e643834c798c22 0x25d489f86e68e0f 0x32360fd89248dcf) (w 0x2742383c6a50e0d 0x39ec03b82811ede 0x294c1a04c9382f6 0x21bc802823494a7))) (q (q (w 0x1844307887116f6 0x25dc4198839089e 0xc64290835d1766 0x25624bbc3e90e4e) (w 0xd7419f8d6707ce 0x20ec3dd8a391f72 0xc641d088931116 0x21543dd911292b3)) (q (w 0x2e142db83fc9767 0x2ecc44388ff22da 0x25dc09d8139169a 0xc641d0852107d2) (w 0x1f8c586848687fb 0x28a4413882d145a 0x1272243c0f5026e 0x1ca46c788612036)))))) (q (q (q (q (q (w 0x114c47c8a731f46 0x29ce29085bf1522 0x3e8c19f866f221d 0x16fc1d08af91472) (w 0x13c4a14bb38632 0x222c1af855d1432 0x3a407e8bb31066 0x52c4d783191056)) (q (w 0xe844e78521025a 0x250e83289390b7e 0x9741388cdd13f5 0x3e8c4638a971767) (w 0x32664fa8c9588a6 0x32644d78a731055 0x14844fa8a911286 0x10641d087a1139e))) (q (q (w 0x27b40178a070b7e 0x14dc89247078e0e 0x250e06e89530aa6 0x2862383c6a50e0d) (w 0x2a463058b8516f2 0x1aa43834b798b7e 0x23ec89c87b68e0f 0x14844468b85009a)) (q (w 0x1d223dbc5bf0742 0x28e4438833f0cd6 0x300c47c4c9995f2 0x31a66348cd29807) (w 0x1ede1d087b716f1 0x327a35cc0fb0d71 0x11c5cf4b798a42 0x2862551c4711546)))) (q (q (q (w 0x3f34812901b145e 0x3a407e8d8f0f52 0xf8c82b4a2f8b7a 0x20ec432835d2036) (w 0x2abc44388830482 0x16f42d88a2f0a82 0x148418c84531546 0x327e5808ef2945f)) (q (w 0x2832653c3191706 0x32b629084531512 0x220c51688651141 0x7540e448a190fa) (w 0x32c63cf89bc83ab 0x40b24dcc79b1371 0x1c1c6584cd99076 0x26e44f64cb18f32))) (q (q (w 0x32ea4dcc7071962 0x32c63a58a17071e 0x222c5bd8a391216 0x397450c831103da) (w 0x26f429087270c16 0xfca65dca070b7e 0x1e2450443f3859e 0x26f44dc812d1976)) (q (w 0x23f46584cbb8e0e 0x14fc43e8b0d14ba 0x154c29b8fb501ba 0x254a658c7270a42) (w 0x32c40f6821b1cc6 0x18ec504860b0622 0x24e43c48a070b7e 0x26f401789b91976))))) (q (q (q (q (w 0xcb44e84cb18e0e 0xf841c78bc89977 0x285c188874b1bf2 0x26f450487270c16) (w 0x2a74454887d14ba 0x3d429f8b0d11fa 0x1e242908a070b7e 0x26f401789b91962)) (q (w 0x425436247078e0e 0x1c1e35487069373 0x2e0c2e081f3171d 0x27d475889fa971f) (w 0xa14352869f047e 0x2ba41378409225e 0x5ec8ae810513a2 0x27b410e90bd12ea))) (q (q (w 0x27440828c9295d3 0x87485e8ae900e2 0x52c628895313da 0xbc50387270a42) (w 0xd7464c883295d3 0x1c9c1d0852112ee 0xff24bbc3e90632 0x1c9c1d085211806)) (q (w 0x273c57489af12ee 0x19c21fec02f140e 0x114c5ce80d50e86 0x40144458a210cc6) (w 0x18a487e49778a42 0x28244f6870715d3 0x2f264de893907fa 0xd2450389770761)))) (q (q (q (w 0x33ba4bbc02f025a 0x2ec2601c319193e 0x11bc7934bb1881a 0x1a7c5d489fb1106) (w 0x457437380630b5e 0x27d42298f5b01ba 0x27b410e85210d4a 0x326628788b69927)) (q (w 0x25d4173865d032a 0x324a64fc21d0856 0x28241d089ed0c52 0x300c4a9831907fa) (w 0x281c4de8bc9135e 0x25dc49c8521005e 0x27d44ac822487fb 0x26bc00d882b14e6))) (q (w 0x1484096814b04da 0x16fc01783a1139e 0x282406687b6844b 0x256664a83488f6f) (w 0x26bc65389431055 0xbc1d0852112b2 0x1edc11285bf0c76 0x112c939005e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(4,1026939476591943827),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(22,515044718053547161499015979150),(23,761166616981053492),(27,125355601207437),(30,972885831676248197),(47,126457663250599),(72,1062255322732092060519150829588),(76,11474266673745844420628),(78,1216014784571498502),(85,8301967182757513920662),(86,67102983767830900373586054),(102,4686035998007800537143),(106,3800484193329906098198),(107,136349105725449),(108,614065412278549587094468706369),(127,79328026404332758568641842812306339843787684212523014),(149,954862087519248519),(158,8264843990133075779605),(159,767606847874518221259964350482),(185,38388006913697049289048124),(186,8265100717857529208985),(192,8701468188776658409987367395074069),(197,1270046982634954773),(203,66196437058138960729112723),(208,11363649242107861958661),(209,38386973832974677137874966),(210,11806335077677747380245),(212,1148524020670759074),(222,62870636581021727692275848),(234,66497967581805463070761108),(274,5030456043221735733269620672962584),(279,30225580658762184805892100),(280,93702598165064096694820870),(281,163425616602537183589726994436),(282,218259904036963),(290,1315079681447600132),(291,1315106069726666756),(296,255045269985471697525504524313),(297,99517413433477),(298,1031424932129906845),(300,810742502202318980),(301,8412530547011919970436),(306,1324087980348203017),(307,15052948535398095282194),(309,38388006895667805359087654),(310,136349710737540),(315,1040432131183132807),(316,1035927981531660455),(317,1035923583082487942),(318,1035927981128999046),(319,9445746396616225054880),(327,1806001728584532012),(331,1135012671898681519),(332,1148557009912447198),(333,1026924081684324520),(334,102266259734690),(343,269902967459890680502558244892),(347,77380587498732848208527522),(360,1396146124410445839),(362,77380661294713592918311065),(364,128452426897000134244352014),(367,9445881505703013925021),(368,100617462079638),(369,215421516141055859897210675204),(371,4503239674595355761083128193663124),(373,9445881505701805949078),(388,869296994543485073),(400,1396163716931960851),(401,11953940565911115702276),(407,9371810785588281720979),(408,837769598330101906),(410,2474704065155258334920596617863188),(411,1117016417613070540),(414,1866130252360779871084523250941964),(420,16644382820),(427,77078356093389130800840861),(433,31133049957874784706674695),(441,15053110685878018875453),(442,262462330902642123870004674578),(445,155039394127890),(446,126035017979635242799349786),(451,1144052860663316671),(452,124258908332187),(453,1153061707239088283),(454,58337349278957948743426196),(472,16644382822),(473,307041168638452088749129302044),(476,869298643609600157),(478,851279847053607069),(480,1139514621251829917),(492,1135012671898681500),(494,1135011022027219100),(495,1400652473018236948),(505,38085074315869460290175015),(506,14757962747159199006766),(507,869299743725289634),(508,106115691282594),(509,824258248483979412),(510,5111781296414381313884514402607128),(514,9445881489758954578080),(517,1148522920622260386),(523,628940642424331266672850813070),(532,26297272829385728552280084),(533,9445746397714998100125),(534,1139534415213011140),(542,32039855016569794759639046),(545,1148541614802862225),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(558,12027736550504854511622),(562,116561924366468),(563,125358017388676),(572,1648386740299874350),(576,126458200178887),(577,126457663250566),(578,126458200121478),(579,3210116307782828728345),(587,12839492374438441771036),(590,15053020595190753755202),(592,923326993851793540),(594,14020088513049064382509),(595,932334193106534532),(597,11806208974138261053457),(598,986377388634980484),(599,38385793119740276307787798),(600,119860593524899),(603,1585320401457225760),(611,15385147562957692182545),(614,77380587521266241387331744),(615,972894631594926228),(616,130307430326404),(618,1148557009912176828),(619,1117016417478754461),(628,128452427041132916653998094),(633,972895731106570390),(638,127008023109777),(645,12987070831176427241489),(651,1013429776952729733),(654,2576128491667288936085707345477676),(661,1648378493358686254),(688,77078208505924642261098677),(714,12752183459),(715,12986944727088527310875),(717,12581796443892073775126),(720,77380403053828803564667037),(721,564568668108900889777277214868),(725,140204712927415),(744,2150173130585465956269840052797468),(745,7221399462647764378350742264905756),(757,1148554259522642124),(765,1135030266232471708),(768,1585320401456857105),(778,3791298203677352377755461649332632496630046726),(779,311992929939422362203222278210),(800,1116971878934913049),(804,14056855885013754445856),(810,9408654724793481052317),(818,1121518367436087446),(819,15436906723),(822,126035018155287723565793317),(827,107599010086635118155767844),(828,77380587633863377756266674),(837,1612349146651181143),(838,1612345298024652847),(841,16040648838),(848,1585320401322909713),(851,1116978479696093205),(856,227056332455986),(858,314470321470415540720478142508),(859,1751936540138848260),(860,38386973832974677137858589),(861,1026940575633998021),(866,1639370194458083372),(867,1639378441399271468),(868,140204712960220),(875,1135037413527748780),(880,76473745578097981160693912),(881,7674552683927042113669),(883,5030587293580212772944754278318228),(886,9150346253019401756804),(887,1396163717401862163),(889,1144045712428351662),(891,1148557006153957538),(898,1116998822339616784),(899,9482761453908653695061),(907,1927607717301207090),(920,9445881521098123124919),(927,140754200223897),(936,6383334645811997974663),(950,68916815471344631917691028),(974,136904298922177),(977,1769950938648330244),(978,869298094457880736),(979,262468981064678267941168398340),(980,1787965337157812228),(981,11364045576467592421401),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,7748447747163028619411),(986,15385147558008749203476),(988,11400650838089163833364),(989,3547445),(990,3800443658184345960468),(995,3481873),(997,3252501),(999,3318037),(1000,3350805),(1001,3186967),(1002,2629943),(1003,51509329287318229683920247373133037572),(1004,10293760624173689438274),(1007,3449113),(1009,3514649),(1010,3547417),(1011,3219739),(1014,3318043),(1015,3350811),(1017,2629917),(1019,3514653),(1020,3547421),(1023,3252517),(1025,3350821),(1027,3252519),(1029,3350823),(1030,1769972931565568044),(1031,9408839382824302059682),(1032,1783483730447679532),(1033,14352044320389790793794),(1034,1819512527466643500),(1035,1842030525603495980),(1036,14499618272979467206722),(1039,143615855595693014157250052100),(1041,14794766178158820032578),(1042,14942340130748496445506),(1044,13023964316573926596628),(1045,4612100396326377136148),(1047,51177427936563469212387987540404125700),(1048,1860016886029533206),(1050,3137847),(1053,3547447),(1054,124826092304153396034289690),(1055,564567156693471044646867304605),(1056,262470492369517728866528059396),(1059,74961592143371466979074180),(1060,92368775725188),(1066,3547457),(1067,3252549),(1068,17614360255192095367082413535133007911),(1069,3285317),(1073,3449161),(1074,3481929),(1075,235850613440520),(1077,126035128804232467466305562),(1078,981901280825409620),(1079,14610298737421724516418),(1080,1878068121400131634),(1081,1139534415548506272),(1082,1139510222534189209),(1083,981902380337037398),(1084,475426707971995715189270085780),(1085,684627416702812184),(1087,1535784104560877606),(1088,1873515038850056200),(1090,38386973855493776128655380),(1092,3800484190580992409622),(1094,38388006895679902000398401),(1096,37783433354946641343717405),(1098,1008886589873487968),(1099,8191151602079091572878),(1100,657604719426961424),(1101,549710667369995814319500083332),(1104,6916564149266967030471194399227959),(1105,1153060607526371541),(1106,9408978994411810865305),(1111,29319845686888028388589600),(1112,7121294493398921978018),(1114,8412530547011919970441),(1115,136354073264332),(1117,15385071001765033975876),(1118,3121509),(1119,3481957),(1122,3383655),(1124,3449191),(1125,3481959),(1132,1765480330611507246),(1133,1783486482179801134),(1134,614083548232077333611588821138),(1137,1544768760739938326),(1138,1860053722890649650),(1139,115759333124481663594061846),(1140,12080980020),(1141,9445872513899875238061),(1142,1139534415213011092),(1143,9408969986663605567636),(1144,9408663734191759048854),(1145,959359089875525766),(1147,18135842874288826065534996),(1148,37783433323425292444385340),(1152,3137857),(1153,119998505593084561080893444),(1156,1909596069181636702),(1161,959366238378991749),(1163,88514981232656),(1164,824258248953725061),(1165,9445687834975312445456),(1172,1013428674756812935),(1174,32704912707004740883904877098631510030087232831492),(1175,9445746397716005191887),(1181,67103500276666613709832339),(1183,6678505071188846551193),(1186,5192923313020897940780125247914052),(1187,1148541614803321039),(1200,1035907085977722889),(1201,13691822245),(1202,7859263343234412232836),(1206,544758907138954726934582444164),(1208,6752265019837868286089),(1209,8301827550826086908040),(1212,139104932864213),(1217,77378373745326065200660625),(1224,9408978994413220372642),(1228,2150158272886700134584116373004294),(1229,77380587377132908953485472),(1230,689132662241525788),(1231,1544748417559986184),(1232,38388006841633956350369812),(1233,6937351691901245574968838457573383),(1235,309514329408786528776199782420),(1236,9482747976646218530880),(1237,1720444885033402462),(1240,1153060604975915181),(1241,9335065917328345809041),(1244,32947139744644019507281964),(1247,172884213794315999365151217887529065201710),(1248,3449173),(1249,103366241173637),(1250,633901773084789917900367741088),(1251,6896281739058667973788143892611076),(1252,12544240884268098887705),(1253,3579051200253008257049),(1254,1148557008100040866),(1256,136349240836228),(1257,1265562078530797588),(1258,9445872482559699689625),(1261,1013431426018943123),(1267,9445602263833748308143),(1271,3984951637365872042066),(1275,59157542465595771808195836590479261764),(1281,8296352310013454361379438493581316),(1285,141295700901952),(1286,1540287703718486098),(1287,12618036870511105556559),(1288,2892057),(1289,104465887043734),(1290,846776247090651269),(1291,1720444885033271358),(1292,1540282755446382614),(1293,6383316631413488566420),(1294,1878069770868924493),(1295,1720444882952806462),(1296,3416421),(1297,1265563178176659478),(1298,28412966809682178847457288),(1299,108313439240333),(1300,11363577188362450542617),(1301,9408812373322977894598),(1302,3383639),(1303,144296507045548707770158176353248772268054),(1304,3383607),(1305,2547993),(1306,18740379584583234373206036),(1307,25691961310803128658108438),(1308,3416445),(1309,7969817696441138839687),(1310,1589839396126687324),(1311,37783433354953239219109920),(1312,37783433323428041827393568),(1313,27808430103891370167140360),(1314,10330568524683647590420),(1315,1153061708313116883),(1316,3579051193653321211912),(1317,26297272838392927807021076),(1318,1265563178176757782),(1319,13023973324872827199510),(1320,38388006882169101775986713),(1321,846844077627690166491336065044),(1322,1396149973036736534),(1323,1153061709319864540),(1324,12544348973408069525524),(1325,140202162692249),(1326,3383679),(1327,3137917),(1328,11363464594523139842073),(1329,11363568183911840456729),(1330,981885336094474395),(1331,14093884496541143916583),(1332,972883632652992648),(1333,1612349146651205702),(1334,3416349),(1335,1148557007965921468),(1336,8117540287063797440665),(1338,136350247157824),(1339,2531613),(1340,1927609368179474524),(1341,37783433354935644885319712),(1342,9408695258289840373902),(1343,12950091770787864870978),(1344,77078356066364781036322973),(1345,29319919505397767626555414),(1346,3137889),(1347,1724931989905735712),(1348,1544781406935744532),(1349,3449141),(1350,1445708813008764960),(1351,7969682573058013659200),(1352,314474552489432276285918773270),(1353,19647332212727234408218646),(1354,453139856226393386541738303511),(1355,140200014823574),(1356,1603336998386032676),(1357,140200014921878),(1358,3416405),(1359,29319919527918515347783700),(1360,1878030185027371028),(1361,26297162148921287502905351),(1362,29319919527919614859722784),(1363,3514721),(1364,29319919527907518755242016),(1365,19647332235247982129479712),(1366,1866192158128120523177374324523020),(1367,25692699239113973116993556),(1368,1013428677844287638),(1369,115465033918161135642271766),(1370,1720444885033402430),(1371,1153061709319864508),(1372,140200014946454),(1373,14093884496543291547703),(1374,14093884498192558989367),(1375,38387453479834795660148768),(1376,1148557008301629628),(1377,29319845709414273399390228),(1378,9335025395928627650708),(1379,77379554359466430687420578),(1380,2951785314162053398536),(1381,8191061518541202309262),(1382,11363577185613537116185),(1383,756688860037677108),(1384,1116976830227316788),(1385,1153060608666992819),(1386,262470492037476332793191841836),(1387,77077212210584783945040034),(1388,233651590184968),(1389,103366241001619),(1390,117110606307475),(1391,1153027620231151785),(1392,9445872500154973225117),(1393,100617260548159),(1394,1153061705292841113),(1395,990910129817165977),(1396,1153061707440382105),(1397,59848580340445931772117127),(1398,1603336997244919844),(1399,1153061707238965410),(1400,140754200223957),(1401,7969700589106596216967),(1402,4685936913318104653886),(1403,105015844151461),(1404,3416373),(1405,140754200305817),(1406,1153060606586618013),(1407,45639163538459366680371220),(1408,2793781),(1409,136904298733721),(1410,30528992889958886600376340),(1411,7748434238013413949587),(1412,1139511323186667668),(1413,855784546259771542),(1414,3514709),(1415,118210453495986),(1416,1153060607593250925),(1417,68010047053911997807755400),(1418,1013428677844189334),(1419,1720444883154198590),(1420,8191327264456335212694),(1421,25994340335139282386731012),(1422,77380587521269540660576461),(1423,15384967400829514850324),(1424,1148541614534819993),(1425,5192928283521876938359723977777174),(1426,115465033918152339079282710),(1427,703187724824897537175839735820),(1428,10939973686),(1429,215421214167891416914290016281),(1430,3121461),(1431,37783433305389451108917273),(1432,1607853794636169276),(1433,1391681012522254396),(1434,14020097521897922011165),(1435,314474552304843223513463930918),(1436,11437553318590417354790),(1437,1855518784765788192),(1438,9482747966750613733440),(1439,38385793119740276106379296),(1440,38388006873149807692054560),(1441,972861642218053641),(1442,7969714102104837128325),(1443,1387154318989631508),(1444,274854729019115366590001463342),(1445,3449175),(1446,38388006850642805812371511),(1447,3579091732649654616072),(1448,3579091732649788833800),(1449,1153061709319880926),(1450,38387896201690914952200230),(1451,3579082725450399875080),(1452,126037453485803870320500804),(1453,1139514621721690274),(1454,38388006895683748747452445),(1455,1589839396126556220),(1456,37783433305410893599178784),(1457,1387141674270367780),(1458,100617461989524),(1459,12618144956902162448454),(1460,1153060607526084765),(1461,139102919516317),(1462,11806488200064608370720),(1463,1396149973036736550),(1464,1589840495638200382),(1465,1603340847750471748),(1466,1153027619291414685),(1467,1724931989905834064),(1468,3800484194429753286741),(1469,3514711),(1470,2810167),(1471,1139541010806202530),(1472,11437553318590417379366),(1473,12544222866021097578525),(1474,1711437685778513980),(1475,37782916796576829731733536),(1476,9445602261083559821469),(1477,1589806406750928928),(1478,29319919527907518889558048),(1479,29319919496391666742566937),(1480,9445602264932790042685),(1481,1540282755446382662),(1482,4612235510912603635741),(1483,19647332235247982129446932),(1484,37783433305411993916112928),(1485,1544788004811014176),(1486,36876037982436770821087254),(1487,26297162157928486757777430),(1488,3514697),(1489,8191210138978240086161),(1490,869298644079460514),(1491,1531279404817883156),(1492,1531279404817883218),(1493,1032478868728189097843257540661),(1494,114860497212360430753120276),(1495,1153027620096827559),(1496,9408839379524223475862),(1497,108208011264821522823159895),(1498,4612100396326712680473),(1499,15385147574503101579341),(1500,1441249191900200992),(1501,103366375415972),(1502,250089580634885929502739955717),(1503,8117414171977224265868),(1504,141303955652734),(1505,562996686222671901),(1506,1153061709319749822),(1507,58035080926042198874169369),(1509,37783433282889047305846804),(1510,1153027620096721056),(1511,1711436584052219964),(1512,15385147558010427047996),(1513,3579082725450534387744),(1514,9224371956933029675165),(1515,1148538865957093533),(1516,29319587432472643843104788),(1517,2531609),(1518,3984951637365066612804),(1519,7674638254518985392264),(1520,103366375415941),(1521,756695457309204614),(1522,99517749108884),(1523,11363577184513824161817),(1524,24181099080591836279111688),(1525,3136315826187538694152),(1526,15237582613718174720022),(1527,1265547233580154912),(1528,9224227824150620070045),(1529,92368640614409),(1530,1265564827779727392),(1531,29319845686869884097691656),(1532,864776896871931929),(1533,1720444882952634419),(1534,2793753),(1535,12544222866021097775172),(1536,2810165),(1538,12987070831177568067609),(1539,27808430166941764950343700),(1540,2629913),(1541,115464222261428487545389103),(1542,1153061709319880894),(1543,12618144956902162473030),(1544,1396220891536605206),(1545,1261025489527668741),(1546,1157564209166614592),(1547,8117414164280441471121),(1548,1540278906014556182),(1549,38388006873149807557795872),(1550,1878069772278399068),(1551,1148555359906676919),(1552,10330415389651463372805),(1553,8117414157133615890579),(1554,62870636653085369849487502),(1555,15790975927630359339028),(1556,1481701871268839432),(1557,7674624745369370738828),(1558,1144031964371361887),(1559,1126024165952250003),(1560,117110270566547),(1561,77078356066332894259552406),(1562,11602029736067659083385934140875356967766721724422),(1563,8117553784115428565140),(1564,972895727549358228),(1565,8191327264458348617881),(1566,1585320401457348685),(1567,9298023808193998979227),(1568,41875144472763756836151099224833032332),(1569,8191075030989150511246),(1570,76169411045732989051043988),(1571,68010194893611054185111712),(1572,37782916814591228576940092),(1573,11806479192864883712025),(1574,9445872506200005189796),(1575,104465887019161),(1576,4612235505416387600413),(1577,1261021641035644935),(1578,15237506057473788264470),(1579,77378373754332164943773841),(1580,12544348967910376710164),(1581,12544348967910376710169),(1582,140754200305877),(1583,77380661164111952100982929),(1584,140754200305879),(1585,1153027620096721041),(1586,7674638264415596716168),(1587,12544348966810663755796),(1588,38387896273771052065603622),(1589,1153027620231028896),(1590,136904298913985),(1591,8302007728900404797638),(1592,1013430327178879174),(1593,1117010917370028164),(1594,3468402264857574031380),(1595,1153061709118447806),(1596,38387453520385335926317078),(1597,38388006841633956014825492),(1598,207993875794555023565875363844),(1599,1153027619626958993),(1600,9445746394417134698656),(1601,109413689344135),(1602,9150431837907345137798),(1603,3984951637364395507720),(1604,968389378672681031),(1605,1860043277261791270),(1606,1116971876787429401),(1607,7969808689242353901701),(1608,1148524019999588512),(1611,9445746381770133438626),(1612,1117016417277452492),(1613,9445746394417134690464),(1614,77379554463061318959366301),(1615,5192910944804581875716704366149780),(1616,1071983720075149383),(1617,100617259638807),(1618,972865490711134341),(1619,29319587441478195374104605),(1620,118210252169397),(1621,77380587534779238151790760),(1622,3800484194429417725972),(1623,1139516820879065248),(1625,14647012062339038109700),(1626,1148524020133937318),(1627,1013431976379195542),(1628,103366240837765),(1629,1116993324915409028),(1630,968391031027835033),(1631,1535796200598241372),(1632,1153027618216861757),(1633,8191210148874247389329),(1634,7674638256168252801159),(1635,14020088513048594579485),(1636,9298023808193663434908),(1637,1031423832416747653),(1638,131403921899695),(1639,9445881522744773197999),(1640,76473819180408546650243222),(1641,1612349146651205670),(1642,999899734335553686),(1643,9445602261084432236694),(1644,15975272215088604815385),(1645,8301827554674377588872),(1646,1612345298226176038),(1647,1148524020133961878),(1648,631425893781140035533712720034),(1649,1148548759816642722),(1650,6494006103054195196039),(1651,1139516821281816738),(1652,954848893111279751),(1653,104465887043719),(1654,9445881505701738938530),(1655,12544348966810663952413),(1656,945856013818933400168695578686),(1657,7969952822021810364549),(1658,972878135564640404),(1659,9445881505702812680354),(1660,140200014921881),(1661,140200014946457),(1662,1153027619627049120),(1663,1148539963723579554),(1664,1270064574820999191),(1665,1139540462862303411),(1666,9408654726442077364369),(1667,1153061709117513823),(1668,118209647976595),(1669,1116998822943662096),(1670,207993875794555024665588318212),(1671,38388006895683750760792096),(1672,4685909893919564873760),(1673,77380661294716892325626013),(1674,1396149973036507155),(1675,1117010918041362486),(1676,1531277205727518788),(1677,12987079838376621506589),(1678,12987079838376621940768),(1679,314466089898014508338383159316),(1680,9408956492909435797708),(1681,1396161518378606614),(1682,140204712845505),(1683,3456759802610970293228846808983953707041439748),(1684,1026918033095172228),(1685,8117540287063797440669),(1686,8117540287063797440645),(1687,136354408882380),(1688,14942159953224739758086),(1689,62870636594536924620849285),(1690,14094708658021262041135),(1691,1148524020469465248),(1692,53199119357155448965939336),(1694,3137817),(1695,12987070831176964505632),(1696,208915598762076),(1697,1711436584052031547),(1698,1711436584052023325),(1699,136353871487108),(1700,1720444884831576111),(1701,2576128490155799620174094440783916),(1702,1720444882952527919),(1703,37782510954696409440813088),(1704,4462662491399139192998252698083336),(1705,37480722203628425615786028),(1706,59153161081313119090358125309091921969),(1707,11806353092076257116189),(1708,1639378441399271473),(1709,140204713033950),(1710,1153061709319749815),(1711,140204712902846),(1712,1396146124343336982),(1713,940931148534558564588571697184),(1714,14020088501504192159789),(1715,1711436584052072507),(1716,1148524020469465245),(1719,1612345298024915023),(1721,1153061709319692471),(1722,1603340847884836932),(1723,119687567288490562035482690),(1725,7859128224801036189853),(1726,77380587498732848476881044),(1727,210015244607582),(1728,107606942186589563183054925),(1729,1153061707843354814),(1730,1612345298225651719),(1731,990910129817288852),(1733,115465402853049207104331808),(1734,11806488233050628382752),(1735,15089819494550180372486),(1736,66498779337639292866560134),(1737,1477234008655077393),(1738,940944446718709452741915803692),(1739,1148555359436914878),(1740,990910129816895557),(1741,7674714826158011121799),(1742,8117535783463230546077),(1744,968378385771675814),(1745,14093884496543492988990),(1746,195720251220036),(1747,1720444884026376251),(1748,2150175605558518084890695901233196),(1749,1153061709319471277),(1750,9408978994413287415970),(1751,932341890627543180),(1752,269902968788186869195566759980),(1753,1837529677708247086),(1754,140204712566957),(1755,999917329072046230),(1756,1531292599561445461),(1757,19647332235236435579551764),(1758,1445673074249859080),(1759,1139547059999326365),(1760,9150557956290641444996),(1763,29318960026977715433381896),(1764,1477236207812411397),(1765,1860056473280430142),(1766,1153027620231151761),(1767,16711680064),(1769,8412688192243149996164),(1770,76170591772475986719899784),(1771,1585320401323024416),(1772,69521425955105635693084806),(1773,8412562074958963245224),(1774,38388006895683750760775712),(1775,2941239),(1777,1148557006153883810),(1778,122408425186410819356295234),(1779,119688342092277903713206338),(1780,38386973864499874327928857),(1781,1121517267924459668),(1782,1400689310483333182),(1783,1139547608681193629),(1784,140202162446517),(1785,1148557009912430780),(1786,1585388571379613728),(1787,7674705805214861066376),(1788,12987070831177568526368),(1789,12986944723789791100945),(1790,12987070831177568362525),(1791,106115355779234),(1792,3579091726050168807432),(1793,12617949347),(1794,1837537924649435182),(1795,29319919473846178935898120),(1798,869294244891959444),(1799,1153027620096704657),(1800,119311306506264),(1801,69823657410009289765077124),(1802,38387896273767753061204000),(1803,66498484090639526938181777),(1804,20937876497285489741964483696322510914),(1805,1153061709319676109),(1806,936844940499099788),(1807,9445881521098122952866),(1808,68916557090809215412502669),(1809,77380587633858430155210914),(1810,6493974569610130817159),(1812,886461785994385625646570528800),(1813,1603350193599430733),(1814,108211847827261846859669536),(1815,11437445232199360462895),(1816,9150292209824074612868),(1817,1612345298024800335),(1818,10330541510782464761876),(1819,7674638256168252850309),(1820,1116979029519540358),(1822,1148538315999994054),(1823,107605171299158485925003268),(1824,12544240884268098854917),(1826,14020088513050138124341),(1827,131407076188294),(1828,1585320401456799761),(1829,139104932864215),(1830,140204444491992),(1831,92369245626500),(1832,1139548160517742812),(1833,1860109247489654854),(1834,139104932864153),(1835,4665489063924366846413394807013524),(1836,140204444491929),(1837,140204444418241),(1838,29319919527919614859411478),(1839,1540298698834763798),(1840,8191327264458147291289),(1841,37782510954692559136620573),(1842,15237573608719084118071),(1843,7969808679346279424133),(1844,7010550965915685666961),(1845,139104932790465),(1846,28412966877236173258014740),(1847,16980582616),(1848,7969961814377993674887),(1849,69521204589670402033369222),(1850,1035946675980648595),(1851,756688860172394633),(1852,118757524643975),(1853,6752269527285920596103),(1854,108313439436965),(1855,972865490711117959),(1856,309514329740872988338164072470),(1857,140200685994137),(1858,628924319453546936595252944961),(1859,309516143240291881925116133414),(1860,5903665252851260727429),(1861,6457112614906776092808),(1862,100616589467780),(1863,972895731307823254),(1864,815243902068105350),(1865,959366237707739270),(1866,77380661434355418943291554),(1867,1153052358302605393),(1868,1153058408100069462),(1869,1540287703718486038),(1870,8486358058452854882472),(1871,38387896215219308503482400),(1872,42540427899121530436320064797925687328),(1873,1139547609352544449),(1874,37480722203628425615786021),(1875,33249260510085932839911446),(1876,10810269458237556883522),(1878,99441085454282028476964932),(1879,7121289985950399873177),(1880,3800484189481279455252),(1881,1013430876867567764),(1882,1035925232349929606),(1883,9445872506202488479932),(1884,210561845985288),(1885,32644723813297375276466196),(1886,3984951637365402255380),(1887,57128128270896396512624776),(1888,29319919527921814218211350),(1889,4612122917624860639254),(1890,114859759342597481028755488),(1891,1531276106215890964),(1892,12617964804669589348377),(1893,1387141674270367764),(1894,990910679573217413),(1895,27808430103891370167156756),(1896,3579051193653321211926),(1897,7969754636151019479173),(1898,12986944727638283100185),(1899,10330415389651731947542),(1900,10330613566177009647636),(1901,26297272838392927807053849),(1902,12544222866020157857817),(1903,103670074941846170930438166),(1904,67),(1905,1535760461839351828),(1906,1153061707239112879),(1907,8302025742199402438809),(1908,1126026365982359730),(1909,9335065933273747423377),(1910,14315015698960621871108),(1911,1153061709118496990),(1912,1153061707440578750),(1913,11363577191111095369757),(1914,3579082718850914066440),(1915,9445872482559229927577),(1916,1153061705292783769),(1917,972883632652992660),(1918,30830043577577798159613956),(1919,9445872502353392214173),(1920,1153061708313141438),(1921,140754602811582),(1922,12876304794493026664514),(1923,17114833071),(1924,9335178538108174377117),(1925,30528992813381748808515604),(1926,77378373745318368619266201),(1927,9187491964736656031892),(1928,140204712976574),(1929,227799103071384259407772860436),(1930,761192459732680849),(1931,1148557009912316094),(1932,11843246591219194896409),(1933,9408960992110882447510),(1934,1148555360644874430),(1935,19647332235249081641074710),(1936,309504657153557798708773650454),(1937,1148554810150863059),(1938,1612420065151172678),(1939,233650919079944),(1940,77379554490089513994952861),(1941,9445881507353825247377),(1942,999917878962176135),(1943,8191327264457945718919),(1944,999917878962151559),(1945,1121518367436087431),(1946,1040453574143393927),(1947,972895731106242695),(1948,9445746397716005191837),(1949,9445746396616225063119),(1950,139104127328388),(1951,1261025489527685137),(1952,115457101809195093984813111),(1953,8191322758109539254407),(1954,1139528917520195737),(1955,104465886945415),(1956,1130525566757953671),(1957,15385134050509878386741),(1958,11806208975238779346969),(1960,9445881507354093682848),(1961,968373436022988947),(1962,77380661308244735987212496),(1963,990910679572709523),(1964,9445804952206936891567),(1965,25692699239116721896177684),(1966,11437553318590417354774),(1967,11437553318590417379350),(1968,93696436884977388666396697),(1969,999919528296767623),(1970,38387453493361538668937248),(1971,62871706577752443885592712),(1972,7563957791726800871560),(1973,120411020517526),(1974,999919528296767638),(1975,100616455241875),(1976,8302007697010741919892),(1977,812166045325699549844598210628),(1978,140754200207513),(1980,126035018141776923609833493),(1981,16711950552),(1982,16711950489),(1983,9335065929974743187652),(1984,1040432131183288470),(1985,959366238378950809),(1986,1013428675696337044),(1987,93094298697315655289839636),(1988,8301741982433502462088),(1990,11806479192865823432736),(1991,84628017489329076144701465),(1992,15237433991081509568534),(1993,20605184100368234344513846969725632540),(1994,15053034108739421585474),(1995,262463237744553761983627837444),(1996,38388006945224996063715360),(1997,108209708004949294739537943),(1998,38388006954232195318456352),(1999,1139540462862344349),(2000,1747451633954234372),(2001,15385147560759206117436),(2002,959366236768223379),(2003,549711271537550547573542109319),(2004,122105418783589787358388268),(2005,15237433991081979469849),(2006,210469454010749894714980565017),(2007,633901773084789921749530902688),(2008,824253300950188185),(2009,14020088513049064284205),(2010,614085967227608350223638904980),(2011,9408852905718818726041),(2012,15385147558008279416877),(2013,3800484194429417340950),(2014,37783433305411992103944221),(2018,1603336999258464292),(2019,968374537145360519),(2020,116010624778388),(2021,140204377366732),(2022,123314344747336099095494722),(2023,4686022490505305563183),(2024,11474446838077608960055),(2025,140204444491991),(2026,16711950551),(2027,14093884498193632993367),(2029,999917328870719511),(2030,10330307299411780313096),(2031,1130524467044843668),(2032,562997787881807901),(2033,1724914395572043808),(2034,15385156568508619440178),(2035,1319590975911280644),(2036,7748752081750438496603893685411872),(2037,1585389678407458848),(2038,4612122914324513988628),(2039,7969754636150751002757),(2040,1153060607593250989),(2041,9445872501803636400285),(2043,1540278906014343187),(2044,1540287703248216083),(2045,5192910944804581875748044407046296),(2046,31133234447846164322787348),(2047,37782326446705681365180436),(2048,1612349146651205719),(2049,12617996332616565071891),(2050,1540287703248683030),(2051,999919528229519510),(2052,7969961813278951940243),(2053,5571380636553549897766),(2054,74961370570737653635022864),(2055,8301994206003068993669),(2056,29319808824936074953621524),(2057,28412966877248818111520788),(2059,262470492037476332790507159556),(2061,1477234009930588228),(2062,77378373754336014173970577),(2063,999917878961954963),(2064,8744747577974843482260),(2065,6247229765882061438279230744051718),(2066,119687567288493311217205314),(2067,63478060952964682481413056266532012092),(2068,1008906931979452512),(2069,8117526774614708363397),(2070,11437373172956055117849),(2071,520002970203373534781682071319324047876102),(2072,968374537145335961),(2073,1878056576125411410),(2074,972865490711109768),(2076,75264118773202451481403598),(2077,9408965514403885097150),(2079,7969952794534355206277),(2080,103367843486942513972305945),(2082,15385134050510213890067),(2083,999903581619535899),(2084,5903665252851260653701),(2085,12617996332616565317651),(2086,7969961814378463568008),(2087,462799306899207946952516221462738133770261),(2088,38386973832966430800666646),(2089,77379554490085665703985309),(2090,9335065929974877429893),(2091,17614096554156082120668585983862038572),(2092,104465887043750),(2093,1315079681447600149),(2094,968361891083747464),(2095,2251609936497372893390938420232236),(2096,15089914069593136472110),(2097,15237582618667923464254),(2098,4612122914324849532953),(2099,11806353092076257017881),(2100,1153061709118447799),(2101,999917878962077849),(2102,1860043276791988246),(2103,959370086871089305),(2104,314473646016451012195346997273),(2105,7261357683376656222105742725922820),(2106,21104030009139818081447655068085469228),(2107,4686036005155699957847),(2108,12987079838376689066064),(2109,15384967400829514850329),(2110,37783433354955438108090450),(2111,126457663250575),(2112,1531279404348096532),(2113,12544240880419607060505),(2114,14647012062339038109705),(2115,28317776302989068642130713966038496449290116964356),(2116,1153027619761291424),(2117,1387212592636117012),(2118,10330424396850718212115),(2119,14093884496543895789647),(2120,15385039467769401614361),(2121,8302003224201131196573),(2123,12987985061900783452168),(2124,107607384908447333017559072),(2125,163422896224259102404061036553),(2126,14647106653327127003140),(2127,15089828501747556081668),(2128,1711436585125765173),(2129,96718677692073663508422681),(2130,12986944723789992796192),(2131,32040297616812779986280454),(2132,1441256888481579040),(2134,1013431976379195575),(2135,14905541226988472623148),(2136,15385147574503235821645),(2137,8117540287059636330629),(2138,7969700589106596290695),(2140,479138676634403133196872564140243677446176),(2141,1612356293946564646),(2142,6235720159176139391109),(2143,119989097627488584571437060),(2144,119687567144360528807575596),(2146,130881604994736979389620253),(2147,10773281382950808887300),(2148,119989023840511190087385094),(2149,115465033918169381509677135),(2151,1531279404482338836),(2152,1148548761964495031),(2153,14020088513049668362285),(2154,17614238568164834107961725334996574212),(2155,14093884496544365289527),(2158,11363649248705133256724),(2159,12544240881519320014873),(2160,9335065917328211706016),(2161,869295345343234198),(2162,8276168942867201469388755357417534),(2163,7305658333200229924999),(2164,12986944728737727963168),(2165,119688268305299409180672066),(2168,9408708777335999340706),(2169,77380661164108104280064160),(2170,1535784103621312534),(2172,9408839382823362379933),(2174,1153061707239055513),(2177,119860593524904),(2178,77378373754334914192621728),(2179,1878056575655624724),(2180,140754602934447),(2181,9408979010358152175778),(2182,1148522920823586978),(2183,14020088505352482988085),(2184,114859316620739711664037924),(2186,14905446628856040955950),(2187,756690507694350397),(2188,3813849393540736296073494223545724861287546884),(2189,1540278906819895303),(2190,12148039828),(2191,1603338098971279396),(2192,88520954478620),(2193,614073573745443193296905740309),(2195,92369782513692),(2197,6494042131851214160008),(2198,77078356066365881151930525),(2200,783720904035377307),(2201,626464157218677832465591206033),(2202,614085967227608362868492411028),(2203,105015642783906),(2208,6678405983748827086872),(2209,11363649248705133297709),(2211,1860043277261791314),(2215,9335065917328345866402),(2216,869299743322611874),(2217,77380587521253595929714850),(2218,9335065917327406284953),(2220,15089819494548301324294),(2221,15385048483766427336781),(2222,46246947236024010383204373),(2223,11363685274753373192237),(2224,9445746397716005118112),(2225,9335065933273747808416),(2226,8301904128513567621277),(2227,549700692219197857197966205078),(2229,77380587377136757579727008),(2231,3800452665383399751688),(2232,1315106070867517444),(2237,100616253898804),(2238,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ede5c28a5f1e81 0x281c4de822507f9 0x187428a88b6844b 0x162c330865b04fe) (w 0x17344a9820b02c6 0x14dc4f68bb50b5e 0x89450387070aa6 0x894832802f137a)) (q (w 0x896503802f137a 0x42221fecb7512a5 0xff24a1c939041e 0x250c4d783191786) (w 0x281c112831112ea 0x19821fec02f0e0e 0x22dc26b89438a2a 0x16862d0861d0c4e))) (q (q (w 0x254c67783ad1dc5 0x42244d783190b42 0x3d42908311042e 0x14dc0b185530b16) (w 0x190c36c8e9692b3 0x1c9c3058fd70e8e 0x34dc3d589ae92ef 0x124a3d5c3112112)) (q (w 0x1fc2cb81691082 0x6bc035850d0102 0x254c49283ad0366 0x1eac0f682090426) (w 0x221c3fc87bb0fca 0x25dc504888310ca 0x2a744548b0d11fa 0x3d429f887d14ba)))) (q (q (q (w 0x25644f685bf0a42 0x281c383802f0622 0x26ba03fc3fd044a 0x36f421040818296) (w 0x1fe354807e844b 0x301a1fec4531eb5 0x18a479c4707826e 0x21060ca81c68f57)) (q (w 0x10a4443841b19b1 0x148422984870a82 0xeac1f9442981ea 0x3740318bea92b3) (w 0x16141148f0f0306 0x86c1dc843a92ef 0x29ce403902494bf 0x2f2623b8475202d))) (q (q (w 0x300e85e8cbb1f01 0x324e03f879313d9 0x14846568b4322dd 0x52c1d8860b08a6) (w 0x2d0e3bd8a088763 0x154c31d85870762 0x24e4649807f0a6e 0x32561008e008763)) (q (w 0x8140c1900d00c6 0x1ae44a981a3025a 0x26f2658c60b1272 0x114c6588cbb8f2a) (w 0x3ed40388e309963 0x814769826d0306 0x32c45058ca712a6 0x26bc649863b0b0e))))) (q (q (q (q (w 0x14842a985370762 0x24e403f8741005e 0x282e01084908763 0x124a1d8c3b10691) (w 0x2940624ca7808e 0x1e464a89249963 0x21946534c9580c6 0x446c238888f173e)) (q (w 0x1ec422d8bbc994f 0x238c50c4bbd9b1e 0x1c3c19a8c3491c7 0x116c86a43358e26) (w 0x30d629085410a7e 0x1fc649860b1685 0x2864883888a9687 0x114c19a4cd98a42))) (q (q (w 0x68486a86469a6f 0x221c54e87bb1152 0x30d60ff80f5186a 0x34ee01790df0761) (w 0x28b445490e9181d 0x30d469d887d153a 0x1dec7368a09139e 0x324c0ff8b4300fe)) (q (w 0x34dc01783b101ea 0x1dec5048e6d026a 0x7fc4e7807f0a42 0xec407a8b431926) (w 0x32b44fd43b1805e 0x1fc1d88cba9687 0x52c37343b18692 0x1b9e10e85ed0c06)))) (q (q (q (w 0x14845d484970c29 0x43d403f8741005e 0x1484504835713f6 0x180c4ba89cf00fe) (w 0x409a24bc95313da 0x36042e9870b0676 0x456c425890d1752 0x28c441d8a9d1442)) (q (w 0xfa424e835d1066 0x238424b86110c1e 0xc646538d8f113e 0x197427f86e7135e) (w 0x3ec4a985ed043a 0x1d04017852101ba 0x24e41d889cf00fe 0x150224bc9ed0c06))) (q (q (w 0x166e29084530b36 0x174e58287130689 0xff224bc4970b35 0x22da1fec953073e) (w 0x26f22cdc5d90bd2 0x24e44ba8615a2aa 0x254c2f68c9e8dcf 0x4b430180dd01f6)) (q (w 0x24941828fb0960b 0xa14177842303ea 0x254c1cf85d3047e 0x18c1f0865d0bda) (w 0x1234248836d09fe 0x1eec46288651766 0x221c43e888310aa 0x25d429084530a82)))))) (q (q (q (q (q (w 0x2c142ab812d0c06 0x174e49c89ed0dce 0x21944a985ed1ee5 0x15047ad8883073e) (w 0x26bc18c845313da 0x155c58282110ba6 0x14844f686e7092e 0x24e41d8807f005e)) (q (w 0x28bc59144978c06 0x35744d78733139e 0xec403f860b1412 0x2e7a2e9c02f0c06) (w 0x26f2373c26308ee 0x229649c8975114a 0x27ec5358e2f08f1 0x20ec4628a091dde))) (q (q (w 0x116429e888710fa 0x273c4708fcd093a 0x4ec09c8bbd0632 0x26bc45285d30aae) (w 0x181450487331aba 0x180c24b860b0c12 0x273c03f802f0a42 0x52c8ae44978762)) (q (w 0x18c7af89af0ba7 0x223c41d8865092a 0x125c5048a191126 0x17b4229865d09fe) (w 0x3ec4a9821d00fe 0xec44f68939005e 0x1ea412090c0914b 0xc64551888911c6)))) (q (q (q (w 0xd5c4d782c713f6 0x114c452912d1502 0x125c4ba89cf0a42 0x1fc2f680fd01d2) (w 0x27b401780fb12a6 0x300c8b789fa86af 0x174c0a588a580c6 0x87406e8e7b0a42)) (q (w 0x114c4f680fb12a6 0x224c41d8f5f135e 0x18a40178a091432 0x27b424b893906ae) (w 0x254a1abc49719b2 0x18522e9c0fb1dee 0x24e44ba807f06ae 0x22940bd435793da))) (q (q (w 0x3f9444548a59cf6 0x11bc57a8b93093a 0x12cc34f89fb0cc6 0x21cc64f861d116e) (w 0xc641f4813b1b1e 0x148450488a5135e 0x37424b83b1139e 0x254c10e807f0bda)) (q (w 0xd5c096845301f6 0x2296017893913da 0x87409689751865 0x22942e989bc91c3) (w 0xbc07d895311c2 0x27b449c83b100fe 0x1c7467845d386ae 0xdb44fd83e11f02))))) (q (q (q (q (w 0x15645d9846908de 0x21f451688c514ba 0x282429084530a82 0x1c2c81748a5825a) (w 0x201435e8e2f1d76 0x1e8c3d7875b102a 0xe3c1c8883b14ba 0x221c43e82410486)) (q (w 0xc642a08aaf1eb6 0x273c2f6845307d2 0x43945c9480593da 0x116c5168a5d0f62) (w 0x3bcc7ad882708b2 0x4e44028953073e 0x26bc18c83e90276 0xbc2908a09114a))) (q (q (w 0x125c1d889cf00fe 0x27b2402c5d306ae 0x229603f88050b56 0x26bc18c88e107f9) (w 0xbc2908805114a 0xd5c4f6893900fe 0x1fc4f686150ba6 0x44d21abc93912ea)) (q (w 0xff631d85530a6e 0x1ae42e9c20512a5 0x161c46e46159412 0x26bc30a83fd020a) (w 0x224c4a9883b1ebe 0x14dc5048a190d72 0xff631d802f0aa6 0x448c01780fb0ba5)))) (q (q (q (w 0x3c444fd45d399b2 0x3a407e87af0dce 0x185618c89cf0a42 0xd0c2a083730cd9) (w 0x205c30a8c750682 0x1eec54e9143102a 0x222c1f083e307ce 0xc6450c88e31126)) (q (w 0xff43ae85d3135e 0x1fc3a0802f0a42 0x86c1e68f0c86e7 0x222c54e8b8312a6) (w 0x26f44ba85211432 0xec403f802f06e6 0xdce1ab84971272 0x161c2298c9502f9))) (q (q (w 0x3ea21fec63b0a6e 0x4b41fe45d387c6 0x254c102855301ba 0x2d0a1fec02f01f6) (w 0x44121fec3fd0d3e 0x3c341e583bb07f2 0xff44de8615841e 0x1fc24b835706e6)) (q (w 0xd2449c83b112ea 0xdce3698ab686af 0x14dc301858b15c1 0x162c2d043fd8aa6) (w 0xec42a985370416 0x125e4f6835702c6 0x22dc28a858b0cc1 0x16867fd88730c3a))))))) (q (q (q (q (q (q (w 0x189c287858b0cbd 0x16842ec85e9116e 0x22022d0c5530a6e 0x3d4229907b00d6) (w 0x85449281f1073e 0x58c1d8807f0b42 0x125c4a9802f13da 0x219480d449786ae)) (q (w 0x150419a8883186a 0x39b409a852108a6 0x273c07a81ff0c16 0xcd61ab8497005e) (w 0x3f2c2fa86cd14ad 0x1fc19a8a091aba 0x2e3a19ac9af0762 0x1ae45048d5d0c06))) (q (q (w 0x1fc290833512a6 0x26bc24b802f0762 0x282219ac34906ae 0xd26301860b1aba) (w 0xff64f6816307f9 0x106c44987bb1451 0x3d48098a1911c6 0x3e3a20dc1370632)) (q (w 0xc640f88ef317b6 0x254c1fe841a892f 0xe7451443fd892e 0xf8c1f38af9102e) (w 0x28dc60387dd1f9a 0xff40ff8ed90c12 0x148419a81370836 0x3d41d889cf00fe)))) (q (q (q (w 0x1fa19ac02f06ae 0xcd44de8975229e 0x154c29b8ffa87fb 0x27b410b860302c6) (w 0x125e1f08b908837 0x24948168a29061e 0x221c0f7883b0f76 0x17b4603853f12a6)) (q (w 0x148410b841b0b5e 0x106e09b89ed01ea 0x69c1b882a90765 0xd7c5148acd059e) (w 0x238c449883b0f76 0x106c8098a1918ea 0xff44d78319026e 0xec403f874113da))) (q (q (w 0x26f4017835701ea 0x143432241a7866a 0x2e0c2e08a9d1152 0x84c104892512a6) (w 0x25d44cd81ed0a42 0x7cc60342a98692 0x43e450443498b82 0xece4ba86030c16)) (q (w 0x7f41f08705086d 0xecc80988e303da 0x4dc1a48953079a 0x69c15489af0632) (w 0xd5c07a8335137a 0x69e01785210762 0x1434249407f80fe 0xd26354807e8553))))) (q (q (q (q (w 0x27da1abc5850cbd 0x222c3928a9d1442 0x114c2909005173a 0x1c944fb43b18cc6) (w 0xece54e8a211756 0x1ebc46388091f35 0x90c1d98131026a 0x3ac422986630762)) (q (w 0xff623780f50a42 0x400430186d90531 0xecc44588c71726 0x11bc290866308a6) (w 0x198c22983b28837 0x3e6c2838a728767 0x222c463848d141a 0x10d22d0c3b310c2))) (q (q (w 0x85c8a9843b22a2 0x1ae609d86e68cdb 0xecc369c6a31315 0x11bc2908b671116) (w 0x114c09689768dcf 0x1b4c23785210762 0xada382c92b1312 0x1b9c38242b785ba)) (q (w 0x1a744c646e78d52 0x1b9e37386a90e0b 0x25fa402cb0d1705 0x24aa373c6a90dce) (w 0x1bec67148098d52 0x1c0e38189d48df7 0x17e42d286f50edd 0x1ccc55b84d514de)))) (q (q (q (w 0x135672a8ab70e06 0x2e0c5e28e5310f9 0x256c4c489410352 0x11bc26a83cb079a) (w 0x14dc72a89970e0a 0x1b9c40486a90a42 0x25ea26ac6a912fe 0x114c4a245f9878e)) (q (w 0x1a8c290897b1316 0x194c65546e78bf2 0xfe2329c3c7138a 0x438421a86f59362) (w 0x20267d7897a8e07 0xa7439b83270cf1 0x202233cce031362 0x39ac0bb85f90d46))) (q (q (w 0x135435486e71256 0x1aa460a86a912fe 0x154c29b86e089ab 0x17e631d84d502c6) (w 0xdaa370c309086d 0x4012373c27b01a6 0xf843704809933e 0x7b481689150e6e)) (q (w 0xe3c04c806b0eae 0x121c40485af1496 0x25f409b8ffd08de 0x1e44290898d12b6) (w 0xc2204cc69d01ea 0x84c4c184390776 0x16548b543bb87fe 0x4b41ff821719ae)))))) (q (q (q (q (q (w 0x26cc48a806b1012 0x2644c6895b1312 0x1e4429080f50d3a 0x10d420186788133) (w 0x194c1e3821721c2 0x25ec4ad89890e46 0x1aa42fc80990f22 0x2ebc74e409989aa)) (q (w 0xdcc676448786ce 0xdce5e2841516b6 0x266354809912fd 0x10ca26acbdb02d9) (w 0xa722fcc75516fe 0x17044a940a7814e 0x10d437a843a8ca7 0x1b861e583f88cf3))) (q (q (w 0x1fe04c8a0100fd 0x1bd656691711451 0xffc2ca48098ffa 0x22965ed83469103) (w 0x1fe04c807f1325 0xa7204cc6cf0539 0xc0463248dd881a 0xf543758e9491c3)) (q (w 0x24045fd48e38782 0x25de7e58d5c928b 0x1d943b083e50d69 0x266e206910c9307) (w 0x16824cfd13703d1 0x263423783b10cc6 0x263c3c685210d3a 0xec61aa84531302)))) (q (q (q (w 0x395449583fd0e09 0x1e341aa83b11312 0x2d9c4cb43b19302 0x11bc1d9841b1116) (w 0xff63c687050a42 0x84427f860306ad 0x2184445848d0ab2 0x1a744c6846f0766)) (q (w 0x10a449583fd1312 0x148422983b112fa 0x1b4c4bd878d00fe 0x52c0c143579326) (w 0xece1638ad48763 0x404a1fec62f2205 0xc6c56a441b83fe 0xa7436a875a8853))) (q (q (w 0xc6477945a18782 0xa741958c4e8dab 0x23426c49b1a26e 0x25164a28b969367) (w 0x244a4e2c62b200d 0x15dc61d4913864a 0x29be2b99054945f 0x424a221c2150885)) (q (w 0x11043d34a818416 0x273631a89cc8f4f 0x4592551c5752071 0x1dec4714aaf8446) (w 0xfee88e83fa91c7 0x3e9a566c5cd1ffd 0x10fc5e44ae1801e 0xd8e09d8362887f))))) (q (q (q (q (w 0x4042173c20505cd 0xd5454a4af58a4e 0x21e688e8878952b 0x1342118c0030461) (w 0x153c33e8d91000e 0xd3438d87590e3e 0xf4c09083530be6 0x1d6677f8ff28cfb)) (q (w 0x2b5a3a8c2070ea1 0x12a45704ad78476 0x24ee082893a95c3 0x19b21c6c2090719) (w 0x1e2416f466d8f2e 0x2a563ae8a9485bf 0x1de466784131d39 0xd5c4cb8b05864a))) (q (q (w 0x28c46084b238d3a 0x3b6430187db178a 0x2d0e09b807f0836 0x3604377845b1259) (w 0x23141f0898b13ee 0x2a745108a31145a 0x1f743ed8bc506e6 0x180c3028a4b0d0e)) (q (w 0x106c0ff8b431db2 0x263c399807f0a42 0x42021b9c13712b6 0x250220dc52110fe) (w 0x292c4c481f11e12 0x1de4399807f06e6 0x18142838d5286e7 0x228475e82ad0c12)))) (q (q (q (w 0x42043318eb1195a 0x39644c486d30a42 0x25f423783731256 0x3b844cb898f131a) (w 0xd5c3a0869d1646 0xf4c2f68caa86e7 0xa4400786e68d0f 0x2f841a68ddb024e)) (q (w 0xc946274127864a 0x1a8c840898a8dcf 0x182c506888b153a 0x44dc1b3487f8a42) (w 0x106c093825d07a2 0x256c29b898b0d0e 0x39543c7898d064a 0x263443f89890d46))) (q (q (w 0x912093c97d0d3a 0x20ec15686ef1fce 0x2fac44380211d7a 0x114c8408eb10cc6) (w 0x1b4c290836308de 0x49c1f4869d131a 0xd5c19983731302 0x1cdc04c412780fe)) (q (w 0xf0404cc7570eb6 0x7ec035817086c7 0x49e354812686e7 0xcda20dc71b06dd) (w 0x28040d343378c3a 0x44241b141a7824e 0x49c0d389928d0f 0x44dc6619166824f)))))))) (q (q (q (q (q (q (q (w 0x27d43528992834f 0x280419a899290ff 0x377c347433580fe 0x235e46b86c69143) (w 0x5aa496c6292215 0x20c43ed49f783e2 0x292e0ca81e49063 0x25024a2c9450841)) (q (w 0x3745848b2381de 0x182c2e08e5c9687 0x14845a1893d124e 0x249a49ec0dd1612) (w 0x24f4493c1f903fe 0x265a09ec12d027a 0x1c4c5cf493d8346 0x24f2128c13704a2))) (q (q (w 0x24ac03f897d026e 0x2c2409e83fa927b 0x262449e807f01ba 0xfea09ec12706ae) (w 0x49c06e83570296 0x114c07f493d827a 0x26344be898b0276 0x58c77080cb131e)) (q (w 0x1a8c34e860b0666 0x3fc0d1897c81ff 0x24f44c4899700fe 0x264c093813d06ae) (w 0x1bac2588cec80ff 0x3fe3bc8b530dd2 0xd4a09ec3bf0535 0x2d6c14e8ab7057a)))) (q (q (q (w 0x1a8c09e8f07223a 0xd5c09380dd0ef2 0x1cc0be407f80fe 0x1fe03f89928537) (w 0x17b41e985a31af9 0x2c8c49542bd8f1e 0x37415e8e55077f 0x1fe1ab807f024e)) (q (w 0x1fa093c5110cb9 0x225c20b407f8d46 0x82c19b865c857b 0x1fe03f899286af) (w 0x28c451687df1345 0x38ba20bc84b109e 0x14461f486dd1bda 0x1fe19a86a900fd))) (q (q (w 0x264a19ac3e912f9 0x29340b545a38f1a 0x2c1a3c7c5290262 0x288c0b548978a62) (w 0xd1c121882e927b 0x42bc210482fa1ba 0x4342988ac49347 0x2846508816a9447)) (q (w 0x264a526c03b0aa1 0x23ac52b4ac58d3a 0x28c67348eb8e66 0x8e41b54a5783d2) (w 0x3fa432542398476 0x2c26272905e960f 0x2c8e042811f0399 0x6540e98517017d))))) (q (q (q (q (w 0x145e05281e883a7 0x2d0e2ec85e910d9 0x10ea5bfca6503c1 0xfd215bc435056e) (w 0x1a7c56243f5851e 0x17742f788b6958b 0xb7616e829c971f 0x1f825c8c0631b79)) (q (w 0xe47ef4ad995b2 0x21410581d29727 0xe4c1d1881483a7 0xe5c1d48814973b) (w 0x2bb622b8aec9757 0x419a5d7c4c908cd 0xc6c1a04bb385e2 0x1a5438e8366977b))) (q (q (w 0x287c23486d907c2 0x29742ad855f1566 0x32842ac4695945a 0x2f163b38a1f0db2) (w 0x308a5e4c5291df9 0xfbc5e44be1821a 0x28b47d58f910ab6 0x109a5e4c1371dc2)) (q (w 0x2fae1ce83470542 0x2fee41d890d0ec9 0x13b4176913103cd 0x85477544ef89de) (w 0x303e1108eea9807 0x12c400980170889 0x153a608c46308be 0x3435d80170892)))) (q (q (q (w 0x236a35dc4b10026 0x157c559890309ca 0x19c2388a2491b7 0x287a60ac1351207) (w 0x236c559855b05ae 0x1cd42978bd491b7 0x32641ab4a1f8be6 0x2f2402790409847)) (q (w 0x182c09b8a2d1f22 0x3b7c41a8b24809f 0x20d630583e91ebe 0x236e5168a5d11b5) (w 0x2bf2592c1fb1e7d 0x3b44a94bc991c6 0xa6631b82989867 0x30d601c8033017d))) (q (q (w 0x30ee30785270ab5 0x3b8435b87c90201 0x3196294904a8f93 0x35da649c2072265) (w 0x325625b864b1a36 0x1bb264fc09f017d 0x11147bf46ed80ee 0x3400b84b10892)) (q (w 0x9fc45185150026 0x1e4c2c085e50cc2 0x36ca330c21104ff 0x3dc0d04ca1902e) (w 0x17742978548994f 0x5ac5ed8eca995b 0x29f60518a7c9987 0x4dc0f980ed11ed)))))) (q (q (q (q (q (w 0x28b45294ccf8632 0x5ac3ee87db15f2 0x17cc10482b694a7 0x338e286892299b3) (w 0xfe438d82490695 0xf1c1888adf0bf2 0x33c62c18e6a95bf 0x26461e581a91321)) (q (w 0x12c469bc52f0e41 0x37ca11dc23b047a 0x8f64c881a90d9e 0x24aa1c0c3810e41) (w 0xe024c8c941199e 0x34009829d0892 0x18bc33384b1002e 0x1ccc78b8f111e06))) (q (q (w 0x18dc07f43819e0e 0xe04711823b0952 0x1ccc36488eb0eae 0x440a07fcf071c36) (w 0x3fc2ee8e1b1e06 0xa6637482988477 0xcc620684130661 0x1c8419886a90475)) (q (w 0x4c22584b10892 0xa6400b8733001a 0x5e70d80ff0bba 0x402a07fc71516cd) (w 0x8ee1b3836904ba 0x6841678d27009d 0x2be45188f911f56 0x1e3c0b587dd0fb6)))) (q (q (q (w 0x7cc1d48397026e 0x262c495899101da 0x265c616898f1282 0x13e77083190aa6) (w 0x8241e6895b056d 0x5c2027c04f0be6 0x1ac286846f15b2 0xeec34e8915131a)) (q (w 0x25f449580ed03e6 0xa66027895b1282 0xf3415b888112bd 0x13c14c85f30412) (w 0x5c2027c6a319e2 0xf8c8434299914a 0x1eec8168ed92286 0x224c034883b0fca))) (q (q (w 0x7fc18c855f144a 0x124a15bc46f026e 0x1c4445043319852 0x24aa1c0cb9f06be) (w 0x380c6f143bb9eea 0x34dc881440d878e 0x11e41ae84db062e 0x20ec60688df07c2)) (q (w 0x224c36c82d31a62 0x157c753893d1f76 0x3b8409b87331206 0x198c340866708de) (w 0x180c70f44799316 0x1a8c23c46c992b6 0x386c39989410d92 0x10343ac8bf91b6a))))) (q (q (q (q (w 0x1a744b7440d8776 0x1036206870488f3 0x1b263408b0512f9 0x1b2423c8ce112f9) (w 0xe02206c6a3081a 0x265a128c2510e2a 0x1c6c2fc4381881a 0x32ac6ff8547069a)) (q (w 0xf1c7018723027a 0x3bba09ecdcf0d46 0x18dc884440d8c36 0x266673809888f3) (w 0x33722a3c3cd19b1 0x28b4462855f1946 0x149c50645f988de 0x1b262038f028c37))) (q (q (w 0x3e5a440c1371985 0x4dc12848a1863e 0x2296069812484a3 0xd721efc3df2059) (w 0x143c79d48eb9a96 0x143c313865e9207 0x264617f8ce692bf 0x11e6781847911b9)) (q (w 0x19321fec63707f9 0xb246ec5070b8a 0xf1c6554ad9814a 0x30c15f802c960b) (w 0x191c1f08b70805b 0x2dc6180829c96cf 0x25725fcc1f31489 0x38840e64c0d9c06)))) (q (q (q (w 0x3c142ea4c29907e 0x333e036817a9947 0x2c1e52e8a2d160d 0xd0266cc08508cd) (w 0x3e6c2af4ce19756 0x33c6506846f0e22 0x1f2269bc41312f9 0x423c4374d3b804e)) (q (w 0x33c43868527100e 0x35fc4628a2d141a 0x4e485f4cf194ba 0x35ae02387a89abb) (w 0x27e6357900113f1 0x337440c82d311b1 0xc8a46cc9f92002 0xc8e249848d0046))) (q (q (w 0x1ec26b6c1371dad 0x1a1a6b8c0f101c2 0x1e5456f46878ef6 0x35de3d78b9c95bf) (w 0x19726bcc21712fd 0x34c45ce465d842a 0x2f5e2978bd69aff 0x21ea691cd232009)) (q (w 0x1a46e44d898246 0x367e29490029b23 0x36ce2378ff920e5 0x28b462a875f0abd) (w 0x34c460987ae8ebf 0x36f613890589827 0x32ea6e1c0cb0f91 0x1e347ba4cbb8f1a))))))) (q (q (q (q (q (q (w 0x8f437b46ab8d56 0x256c4bf804f047b 0x25ec65d89891326 0x5e00b8992809f) (w 0x30b44cb8511056d 0x26344c7898b1256 0x262418c8ee10aa6 0x1aac0278017056f)) (q (w 0x264c3bc82b68def 0x25ec355804f0dee 0x28b44628db2856f 0x19c03488a70def) (w 0x1de62378b510c96 0x36ce17a87ad1035 0x109c12083e507d6 0x1af41c786730842))) (q (q (w 0x186a6e2c7530eae 0xe7c4838ca31696 0x8ec1f084210eca 0x16bc6e2871b0e4a) (w 0x212c45388b90c8e 0x1404283850d19e2 0x265c33181ff0ef2 0x2604495897d185a)) (q (w 0x1d044c6898f1316 0x5c4c4807f0aa6 0x168c15b86ab009e 0x149c2da8aa4802f) (w 0x13e075909f093a 0x264a00bc01712f5 0x25e449c42b792f2 0x5e15b80168c37)))) (q (q (q (w 0x2cea1ddc3bb1325 0x1aae11d85f907c2 0x32aa678c13720a1 0x1aac1c788a71bea) (w 0x33c44be83250bf2 0x262c0ff83810c16 0x264c09e846f1312 0x26342d180170776)) (q (w 0x41c476f8e5e802f 0x5a09ec60b026e 0x5e4c9869d056e 0xade0fc82011221) (w 0x1d9219ac335132d 0xdb21c0c72f07da 0x1aa44c743bb80be 0x15cc2b445a39402))) (q (q (w 0x333438445f98a5a 0x1d962298da48d57 0x15c2488c79f1e51 0x57c1b44cab8906) (w 0x149458d4cf187c2 0x37165a3853e9b4b 0x2e626e4c0f502d5 0x7cc6e8c5c7075a)) (q (w 0x43ac2dd87c89bbf 0x16ee77087a910de 0x1b12262c4c50105 0x18cc24147c9897e) (w 0x9846344de18ada 0xedc6ff4c6987de 0x33f45e68c971bc7 0x1f8c5868090992f))))) (q (q (q (q (w 0x3ec7718cee8123 0x176438087529bdb 0x1c062ec86570e6a 0x1d6a6f9c04502e1) (w 0x24c21e5c6cf0796 0x114c6ba4df592f2 0x382627a87089c07 0x2dca705c07f130d)) (q (w 0x28843ad85410d7a 0x10646bc4b73953a 0x382e70589849c43 0x259e4b4807f12cd) (w 0x21b643b807f10d9 0x120a43bc07f13d1 0x264a4b4c4eb0026 0x1852713c7970e7e))) (q (q (w 0xa567138797052a 0x339a380c6190e01 0x1cfc2bd84cd12ea 0x1852266c2290f2e) (w 0x1c0414a84cd0962 0xa562bd8e270f2e 0x187c32f84eb20d5 0x1e5c2bd8229052a)) (q (w 0x5c40118544852b 0x2a7445987e501e6 0x177c5eb44b19152 0x12162b38484899b) (w 0x159e0b7801f02d5 0x1856131847704a1 0x14761d283950a39 0x229c0b780b70c95)))) (q (q (q (w 0x2de09b8fab0fb6 0xd842b38d6b02dd 0x22cc41d87e51a2a 0x2dc304849d0a16) (w 0xe541788811102e 0x3b0c2108425074a 0x11c80b40b7826e 0x18242b3816f0a16)) (q (w 0x1f7c5538d1506c2 0x213c4298a311f56 0x4dc76180b71096 0x5c402289c6808f) (w 0x133a05bce4102d6 0x6641ed450b8e3e 0x271e2d9849c87b7 0x14fc02280230f4d))) (q (q (w 0x2f5e0b581710a8a 0x15a26b5c1211d65 0xd32713c4470892 0xccc1c783a7133a) (w 0x372e6e5884a9c63 0x37fa71dc6a91309 0x3a7421c8dff8656 0x394e2868b509c87)) (q (w 0x28b462a8d070abd 0x341e3c1906898ab 0x38ac802859911b1 0x137c5108a2d118a) (w 0x5bc19887dd0fb6 0x11bc3318681144a 0x23345d08d908b33 0xc641ef4e5f9f36)))))) (q (q (q (q (q (w 0x28b4531900487bf 0x27dc3ee87db15f2 0x392c4b34e6b81da 0x1aa4424496792f2) (w 0x25d4008800b002a 0x5626185d08023 0x28ba2e8ca7f0c25 0x15dc29681531bc2)) (q (w 0x38cc236848c8c27 0x3a407e87d694ff 0x138c56a4de18632 0x38ce07490c889c7) (w 0x78a736c50715a9 0x2b62b780ad09ee 0x32aa433c8671199 0x1dcc3ba87190dd2))) (q (q (w 0x3a5627584829cf7 0x25764ae83c71819 0x42ba606c3150871 0x42140b84e979bca) (w 0x369a759c16b1d57 0x30047644da787da 0x3aee2f385509803 0x196a65bc621196d)) (q (w 0x175c32d4ebd8996 0x35ae2f38d6a9da7 0x1e2e3c582171ea1 0x69a588cb110ce1) (w 0x15e42b44ed782be 0x15ec0a68b149dbf 0x3b8e2db874a962b 0x1eba775c3191e41)))) (q (q (q (w 0x1532777c0e301e6 0x31b44e84ef78aea 0x3bf605183b898db 0x9ea76fc6211dbd) (w 0x15fc7264cd599aa 0x155409b87789c9b 0x160475d45558e22 0x189c1088ae09d77)) (q (w 0x186630c8f2c95c3 0x27ba77fc70d0ab9 0x32d24f7c70d0e16 0x32d61928cdf00b6) (w 0x1e8a782c1131f11 0x40b463e47a381c2 0x38a2784cee10dde 0x28a2714c6630d1a))) (q (q (w 0x1532600c5211802 0xd4c4b1c4cf12c6 0x1c3c38a8bca9e1b 0x44423dcc7b9068a) (w 0x37b25e5caf91472 0x29cc6324ded875a 0x2a6429e4a738462 0x2b5254cca9d1442)) (q (w 0x19c37b4f0f8b9e 0x1c945ca46f780d2 0x141c2e1864c9e23 0xfe01f8a4c9e43) (w 0x87c06384f10179 0x3ca65e588a8949b 0x174a555c3a11555 0x14045414f3985e6))))) (q (q (q (q (w 0x20c40b74f3b8c12 0x3bda418c06704c6 0xcac14e4ef78a5a 0x178c4b44f4fa1c6) (w 0x25a632d865f0bae 0x13e627a84f90add 0x3d46033804b02dd 0x3d6e2f885df0019)) (q (w 0x250a637c47b18dd 0xb2c1fa49438bc6 0x24ee102893a87eb 0x30fe0e38c3f0399) (w 0x15041c787111621 0x2c4654e8a2120f6 0x3dce28787990cad 0x152a7bbc62d1821))) (q (q (w 0x45475d4f7f8bbe 0x3e062c1817e9d77 0x3e26298810f0a95 0x3e2e45990c51151) (w 0xc640f880ed172d 0x2af427387629f1f 0x3940258a5d0b76 0x3c7c2e7884b004e)) (q (w 0x306c2108aab172e 0x3e3c3938319167e 0x226a55ec3a707d2 0x286c12c4f8f8c46) (w 0x152c019896484b3 0x179c75d8e7f030a 0x205c46b4965843a 0x286e3058ddc91af)))) (q (q (q (w 0x38726eecaa71181 0x2fd41b94e1d8a32 0x55c7134bf58a1a 0x492713ce1302ba) (w 0x22946e94f91800e 0x383e10f8e0e9f37 0x1c647a486931dbd 0x3b7e23984908d27)) (q (w 0xc547d3c2130871 0x40927d4c4010f0a 0x182c63a4fab9aba 0x16fc2908a9e98eb) (w 0x2d7e5af86429f5f 0x18d416f4fb18b7e 0x37fe6ff84329f6b 0x101610d840514bd))) (q (q (w 0x79a473c8e7142d 0xbfc1dc4a5f832a 0x2dd41048fbf979a 0x23a6474897a9f83) (w 0x239e305813711cd 0x120a4bdca110c99 0x15c271ece3d1ec6 0x19c3d44f6382be)) (q (w 0x3bf40f34fc380d2 0x5347b64efd8862 0x3f7e04f81e29fb3 0x3f62023c1ff008d) (w 0x14b42b44fd98afa 0x283c56a4fe58aea 0x13ac7f285f69fcf 0xb2265c4cb0952))))))))) (q (q (q (q (q (q (q (q (w 0x3fa617e82130146 0x2627f9c3152039 0x18c46ad40998f2a 0x113c5ff4d5b8dd2) (w 0x3fd60368c9e97ff 0x190a76bc2071dad 0x14f27fdc60d0a02 0xdaa7ffc0f30f4e)) (q (w 0x21ba801c32d02b2 0x182c36d8a0d213a 0x33ce08c8cf2a00f 0x2162805c1192165) (w 0x38ac6b3868f0d82 0x288451c88c51aea 0x216633188a9114e 0x1b5a589c1151625))) (q (q (w 0x34c22342c38586 0x34e7f28f330cca 0x1742223c79f1285 0x177c5ea500d8b26) (w 0x3e460078f9097ab 0x2102808ccb310dd 0x7f479f48418bbe 0x404e6f38c949e7f)) (q (w 0x3e4a80ac09f0185 0x3e4e41283a5173a 0xbf418483b9177d 0xc262318d8685fb) (w 0x386a5dfc7891b05 0xba45a94d838ef6 0xba639987731c46 0x15d476680d31bd5)))) (q (q (q (w 0x1dec1744b538a5a 0x388e0ae8f429c37 0x37427a1cfc310dd 0x2d1c5c14dd18e4e) (w 0x22cc3dd80fb168f 0x152a80cc8a9153a 0x3c43d1501b9c22 0xee01d81288f47)) (q (w 0xb72094c60b160d 0x236216ec37f056a 0x7e47de48d98d02 0x149c6c29006960f) (w 0x19d4506855f08ae 0x28845a588c91c56 0x198c3058905120e 0x282a6c2d07708de))) (q (q (w 0x12c293900708ae 0x2834800855f1c56 0x182c2378d8519ba 0x218c5a589051442) (w 0x115e33189071192 0x2324770868113f2 0x22426c49f9920e 0x1c447854a0b88c2)) (q (w 0x264a6c2c5410e2a 0x24ca34cc69b0d32 0x2b3234dc93100fe 0x37b2566cbc301f6) (w 0x2f0c4a94ded8a42 0x26964ee89a5140e 0x21aa43bc87713b9 0x3622435c5230b6e))))) (q (q (q (q (w 0x4644e84bc3821e 0x12e456a4d898212 0x109c210874f0596 0xaba785cec51ace) (w 0x1e5c38142af86e2 0x3f72381c217078e 0x128c31c4fbd81da 0x5246674639893e)) (q (w 0x192c2d98da8999f 0x15126d4c4b70c8e 0x3c943bb4fdd9ffe 0x1d22792c7250e16) (w 0x3ffe1d2841f054e 0xb5e50b82d71355 0xec610885850761 0x40762eb85e3116d))) (q (q (w 0x1b22813c19303cd 0x17945a146c98f12 0x131615884c49687 0x42b2242c05d0909) (w 0x18b47ec502f8c46 0x2f0e08d8bc29fb3 0x36aa607c5ed181d 0x14cc30c4dab8ef6)) (q (w 0x2c4e2c08b128c33 0x16825eac52f17a9 0x1e542a345a18bea 0x132e27684ca8a8f) (w 0xaba566c3ad1599 0x1abc65042af8d5a 0x31e636d8c789943 0x325a0d3c207034d)))) (q (q (q (w 0x11ac79d4c978f3e 0x2a662298a989e77 0x2fd217ec21f05f9 0x13cc72b4bf583fa) (w 0x13be27884ee9caf 0x20c2278c1211851 0x3b846f048318266 0x110622085549853)) (q (w 0x13a2aac0f51621 0x3504785404f83e6 0x1e1c39c840c9623 0x35062058cf6881b) (w 0x1272255c3a50955 0x4dc84f82330d62 0xa3472281350262 0x427c24e86ad0d66))) (q (q (w 0xa361488cc88467 0x164e39485930e95 0x16fc3938fff1b29 0x241451c890d10aa) (w 0x5bc09991588d67 0x141c8524cc982e2 0x1ec48ac908c9b2b 0x3326664806900ce)) (q (w 0xc647dc85d31719 0xa417187af0742 0x4ec09c8a9d0a7a 0x37e454f8e5d1152) (w 0x19ca171c5bf0a42 0x5646554de18542 0xeb45304cab801e 0xee404581ca94c3)))))) (q (q (q (q (q (w 0x3cb20e5c40307f2 0x1e4c75b4f0b8c42 0xfa47f190d6a06f 0x4347ab4fe383e2) (w 0x188c75e8c809eaf 0x60c02a8f8e9903 0x2c542bd8211194a 0x188c6074ebd829a)) (q (w 0x3e3e7e18810981f 0x3b4a525c2051495 0x3f0c76f4ed38c3a 0x149453f886f0f4e) (w 0x2a248024edf8a46 0x1aa44ca4a898a42 0x6542ed85aca073 0x176e81c8a068b5b))) (q (q (w 0x1dca81cc3ff189d 0x236281ec7390c5e 0x410651688c5141e 0x323e679871f191d) (w 0x46c67980311f91 0x410e1068cce99e7 0x14fc29185250879 0xc941b5504b8a8a)) (q (w 0x36762f98d9ca0a3 0x198c2398e2b1331 0x415630582d69333 0x34fa82cc725183d) (w 0x172483e505f83fe 0xc7c78f50698d7e 0x4dc20b506b872a 0x28b460c835c882f)))) (q (q (q (w 0x11842a84c199462 0x41ce6668e9ca0e3 0x32725b8c30d16e1 0x188c32b4c9d8416) (w 0x42167778814a0fb 0x374a843c5cd1835 0x2a7a846c52d01a6 0x1fb4291886b0316)) (q (w 0xe541d290af0d6a 0x2c1c74f8f9d1152 0x62e39386471732 0x17da435c6bf0d69) (w 0x4a22fbc49f0952 0x4a64258853154e 0x7e41d385c7115d 0x424e4548d94915f))) (q (q (w 0x332424e4bb7976e 0x28e425290aea12b 0x235439389050d66 0x14042358b50894b) (w 0x1ace50e909288d7 0x2f4e280846d17a5 0x456452184891585 0x231446c447388e6)) (q (w 0x18142938aa4a127 0x427631e83308a4f 0x22a40338a9d1fb9 0x417e0ff905f16ae) (w 0x1b0486988bd1ae9 0x1c9c30584571306 0x30ae0458c2a9307 0x192a76ac5c71da9))))) (q (q (q (q (w 0x44414d50a58a02 0x18061008600a157 0x19321ddc4f30775 0x42b62e383a71622) (w 0x1a4616482cd0d21 0x42ce2af8567087d 0x170c32184b90e8d 0x42de1f387ac8973)) (q (w 0x1ec4294900514e5 0x7e48564a739aba 0x314e0998c52a17b 0xd3283fc4f720fd) (w 0x10e285fc329020e 0x378e3cd84351bc6 0x23a24b6cc8f12d9 0x18948b04c8f9922))) (q (q (w 0x2e965d288e88c4b 0xdf2861c3c711d1 0x1cbe397831f07da 0x43424efc5c113bd) (w 0x1e4c58e46e58dca 0x1bbc1f390c0963b 0x20043ff87cf0202 0x44aa377c027048e)) (q (w 0x30da3e7c3b905fa 0x39a41dc4c378bbe 0xb12734c2070372 0x139c6d850c1847e) (w 0x23fc50b87631c8a 0x431641387bb14ba 0x1362864c4030771 0x348226cc5190d9a)))) (q (q (q (w 0x7c45f74d218c62 0x178c8384bef93ee 0x433647788e88bc7 0x245a868c3251f05) (w 0x5c424980ed0a1a 0x217c7d481ed17e6 0xb946458e430fb6 0x1e142ca841904ba)) (q (w 0x41cc19288e908de 0x2482172c4010d02 0x1f6c79f86a31f52 0x4b47538c550cc6) (w 0x1c1423782e506da 0x1dac36c86030802 0x1c345b042e58f0a 0x22a454e83ad1706))) (q (q (w 0x2dd2382c5bf0c9a 0x27e450b476b9f7e 0x19e61e38678922f 0x315667e83f91bc5) (w 0x3fb2721c5bf0a7d 0x1ac41f94ea781ea 0x40b41d58c7506be 0x16fc18c8ecb026e)) (q (w 0x221c3dd883b0a42 0xfce07a8a5910fa 0x1ac65308bdb1f79 0x2a827dfccb31bcd) (w 0x37244d387dd0e2a 0x182c7d74aa181ea 0x435620384329fdb 0x15863518561101d))))))) (q (q (q (q (q (q (w 0xb622d6c61d0b59 0xb4436e82611a6a 0x179c32d42d187de 0x18ac7b642d98446) (w 0x203e6eb80b68cb7 0x375e13d8eb52255 0x3ad60f284fb03c1 0x121a7b6c31d2089)) (q (w 0x1441b64dff9bfe 0x284176504580a6 0xcb40cb40a184ea 0x16fc2e38948832f) (w 0x41d62e1907484eb 0xcfa86bc05d03d1 0x241c3dd8b4b01fe 0x191a07fcfd7121a))) (q (q (w 0x1c3c7224b4b9e52 0x3f5e03f89e29e53 0x157a86ccb2d1c89 0x16bc5b94b9b9736) (w 0x2dce0b88a430fba 0x25c67c089710309 0x1e72794cf290681 0x1fc4a5479d8afe)) (q (w 0x2c1c63e4f819292 0x159c0b58a190e1a 0x367c45987e51cba 0x7fc32388a7145a) (w 0x31f61de834c9433 0x59c7e18f3b10dd 0x18cc2b850db81c2 0x7dc6e850dd88f6)))) (q (q (q (w 0x37463e83bea1bf 0x2d041f08ca898fb 0x24064808a16a1c3 0xfca871c60b2146) (w 0x29642ed43f3a0ca 0x164c85650e580fe 0x1b5e16086d6a1d3 0x43b6194810f06a1)) (q (w 0x1122877c37715a9 0x43d60be90ab00da 0x3afe61f80a51d7d 0x43de2c18fc90a95) (w 0x152629685750a91 0x383647481211c19 0x27da87cc7bb14c1 0x25641a050fb826e))) (q (q (w 0x20e4416902d06be 0x41c24acc319026e 0x3b2a006c00d1eb6 0x214c6b150718742) (w 0xe943ee87e31472 0x12ac6048b249ac7 0x41ae1f1906a9813 0x11c609d84710abd)) (q (w 0x3c7c5cb80271ab9 0xe8418c8ee11556 0x4ec01387ae9557 0xcfc1a091430ba6) (w 0x1eec5b7835f0642 0xc8618c8ee11076 0x30a287fce332049 0x2e041a1804b8096))))) (q (q (q (q (w 0xfa441d87bb1ebe 0x413c52c4c298632 0x24141d08a9d0346 0x14847708f410f6e) (w 0x12c7af41a38b7e 0x9ac5c288ff1076 0xd6a135c3a107d2 0x12e18c835d0096)) (q (w 0x3f5c4eb435b9076 0x317c8788c569faf 0x2c163c88b0498af 0x3fd262fc52f1efd) (w 0xd344744f7f841a 0x413e08a89409feb 0x16fc5ac838f1f45 0x43c6229898496b3))) (q (q (w 0x79a5ecc1f917b1 0x1952880c0a3082a 0x440688081c50116 0x3f22882d1171329) (w 0xfe6968123007e 0x11a696c6370edd 0x41ac79d8ec320ae 0x263c4bf8995122a)) (q (w 0x25fa7e4c1371dc2 0x258c1a85057a20a 0x258e3b78a470e36 0x26da523c5011ec9) (w 0x3b024dbc9b500fe 0x42a2760c6050b6a 0x215483350a990aa 0x7cc2e0880ea0cf)))) (q (q (q (w 0x30845ed81a0a20f 0x1b7c7b2510b80d2 0x3c4885510d8a02 0x44461c88b96a217) (w 0x3d7a889d0a71701 0x261a7e8c7271fa2 0x1daa600c9851802 0x34fa3b5c2090f36)) (q (w 0x256c3b54a119422 0x213447f8ffe9a7f 0x16dc57c87bb218a 0xe847708a290b92) (w 0x3b2a862c3e90e4e 0x5ba596c749165a 0xb3c85351179f86 0x5ac3ed8a3106be))) (q (q (w 0xc6400180e1146a 0x3b426a8a608007 0x3b41d68b2c859f 0xeac8af8748965b) (w 0x1dcc3498774a23b 0x1a4e31085790f06 0x195c32f821d0bfd 0x3d5a2ffc4a9093e)) (q (w 0x55c2b546578bce 0xfa477551238a6a 0xc641f48b96a24b 0x14842df853ca253) (w 0x42de1f190b6a25b 0x316603f8c590bb5 0x44be3ba871b20e5 0x1e0c20986291a0e)))))) (q (q (q (q (q (w 0x375c1b34d078d3a 0x3a3489b8be3010a 0x2d941fd8be502b6 0x81c192869d12b6) (w 0x335c6358f4e97c7 0x1ef44be812d07fe 0x31ae4ad80f51ffa 0x38da66bc14d1255)) (q (w 0x2fcc1544dd796e2 0x273447442a9922a 0x2adc1c78a29139b 0x359c7c74ab792b6) (w 0x3b640b8812f1c52 0x101c7d34ed983fe 0x265476c897f0df6 0x245435e82ad156e))) (q (q (w 0x23f46c98d751f8a 0x1eec4628865117e 0x220c58688550fca 0x26042a2888710fa) (w 0x2634331895b131e 0x1a8c4c584530d3a 0x25047688988956f 0xb7c349898521e2)) (q (w 0x18d436484071546 0x1a8c4c5869d12b6 0x24545f98dc69db3 0x3e3e3cd8fa69b8f) (w 0x34541ae829f1141 0xaa47c783e10352 0x364472d857f1312 0x224c447883b10ca)))) (q (q (q (w 0x11bc30a82610abe 0x260476c89871f76 0x2634351898b131e 0x180c4ad86fb0d3a) (w 0xb9438d903a8553 0x26242ba89870476 0x25f43ce87230802 0x1a744c686030552)) (q (w 0xaa6351898b0f36 0x40ec301871b0475 0x250211dc4010eea 0xee446788e921f2) (w 0x1bac3458317064a 0x198c11d86d920e6 0x1a742008dff131a 0x256c11e89950f36))) (q (q (w 0x3d45f98a428477 0x23a47d489890b7e 0x15847e9898521e2 0x7b411d898715e2) (w 0x100411e8439132a 0x1bec351898b0f36 0xf1447442e592b6 0x2adc07a83bf078b)) (q (w 0x1a4c21989890b7e 0x8f44ca81630df6 0x1e6c578898512b6 0x20b43d688088ac3) (w 0x24413090f108aa 0xe641d58b9f1512 0x300429085db01ea 0xc644c789851c16))))) (q (q (q (q (w 0x1a2e4c3846f026e 0x256c2af860305bd 0x3fcc53e83b88f3b 0x40b41af83e104ba) (w 0xc5409b879b0632 0x228662b88e89013 0x3cfc48a821f1012 0x1e74449883b0fca)) (q (w 0x2634237879b12b6 0x26244c381370d3a 0x33fc1e190d48f3b 0x1e6c4ad86fb0552) (w 0x7cc76d8985026e 0x1bee34e898d08de 0xf8478b89591329 0x24f451a87e30c06))) (q (q (w 0x1bec47480ed1ada 0x26243ce894103e6 0x11bc3ae8419131e 0x261c09b869d131a) (w 0x263462e868a8df7 0x1e7637d879b0d3a 0x31740f68edb1309 0x256c3ce88e91922)) (q (w 0x26344c3846f0f36 0xb623cec6fb0d3a 0x23a4345857f0552 0x1e744a082231922) (w 0x26344ad81370df6 0xaa64c3879b0d3a 0x25f4351823b1315 0x236211dc9870552)))) (q (q (q (w 0x22fc30486051c56 0x21f44418b79118a 0x43c44c4912d0b7e 0x26144c58afb0cc6) (w 0x8f47ba86a3132a 0x26044c3823b1256 0x1e6c34e898d12b6 0x101c2b0423b8eba)) (q (w 0x1cfc49582e512fa 0x265211dc79b0476 0x318c59a84390dc2 0x2fcc47e83150426) (w 0x17044e48a49161a 0x1e6c4ad876b1282 0x265211ec23b132e 0x16bc35e87450eb6))) (q (q (w 0x42442a28e03071e 0xaa607a8a9d1442 0x250416381890f59 0x181c396883d11a2) (w 0x354c3638f9f0132 0x256c4c78981132a 0x62635e823b132e 0x1c9c47c838f18c5)) (q (w 0x22fc7e282ad0312 0x3b7c7ee887d1106 0x1e6c4ad898f1302 0x26145f9806700d2) (w 0x231c33190f114fe 0x1a744c6823b132e 0x3b34092418990c2 0x261c2ba8deb1cea)))))))) (q (q (q (q (q (q (q (w 0x5ac0c4812d002e 0x58c34e87dd02e2 0x7cc3a987191316 0x1a8c58288e901da) (w 0x1af47cf89410f36 0xac41bc88d68313 0x2be40d981af0682 0x23a4076818914da)) (q (w 0x2c14163838f03e6 0x1a8c04c875b1282 0x256c4c789951f3e 0x121a0c4c6bd0f36) (w 0xc5c18c897d07fe 0x250216cc69d0f36 0x1c9c16c8b2f1a7e 0x30b216cc23b132e))) (q (q (w 0x2e644c2860316a6 0x265c393895b1d4e 0xb941c782d885cb 0xea16cc23b0312) (w 0x261c0e682c516a6 0x239c045819103b6 0x3fcc1f083f90396 0xc540b1823b132e)) (q (w 0x1e6c4ad8b8912fa 0x349c1f68a548077 0x3840788165055a 0x20ec3dd8341067e) (w 0xec1c7874b11fe 0x2e244be83191f9e 0x7cc0fe8941122a 0x260447482d903da)))) (q (q (q (w 0x26343cd895b131e 0x62439386bd0d3a 0x315201dc23b132e 0x72e3cd895b03da) (w 0x261c616846f009d 0x423c077898515e2 0x1f9452e81711e7e 0x143432688b3114e)) (q (w 0x1dac48a8bf31282 0x256c4c7898118fe 0x263411d89970f36 0x1c9c01d81cb0d3a) (w 0xee11d89970312 0x262c58286bf1329 0x5c74c404f8d46 0x1afc11e8995130a))) (q (q (w 0x12fc3cd86a31316 0xee01d804f11d2 0x44b4495873f130d 0x171c3cd90f11392) (w 0x303448a404f930a 0x1ad20c4c1ed03ee 0x290429386c10736 0xf840c48a3f1732)) (q (w 0x11bc83b8457142e 0x263c4c08987185a 0x8ec4cb87270f36 0x62634e898d0b8e) (w 0x72e3cd8af10da6 0x22fc495803b1c05 0x13c0c488830e7e 0x26142fd86a31316))))) (q (q (q (q (w 0x26343a085c70396 0x25044c4879b0d3a 0x23a41e38c4c8077 0x1af411f879b047a) (w 0x220c45f8e031f8a 0x261487885c11392 0x24ac34e898d0cc6 0x5c7518986809f)) (q (w 0x3ab20c4c669132a 0x24545828d930b5e 0xf3411e8e0f11d2 0x1cfc495804f1282) (w 0x6244c28e0b21e2 0x26544c4879b0cd2 0x34fc01d404f8da6 0x16c13e403b809e))) (q (q (w 0x16e64d9102809f 0x3b4c223895f2205 0x1e6c2bf84191af2 0x388401d41898076) (w 0x736581803a8397 0x382c4ca85cd18d5 0x7344958c61130e 0x1dac64b894111d2)) (q (w 0x1a744c6895b0396 0x6244c2803b0f36 0x1a744b48fe48077 0x20ec5b741898af2) (w 0x2b3c5fc892a8397 0x53477d41cd81ba 0x87c18a8f6683b7 0x8f688e8ad48477)))) (q (q (q (w 0x145a16cc9c311d1 0x1c642a643798c6e 0x111e01d8992878f 0x115e13082632109) (w 0x121e21c89910869 0x30dc42083c9012d 0x1ea04bc4a30412 0x3a5225fc0c51c6e)) (q (w 0x22c61280bd00aa 0x3a5425f454da0fe 0x2f844244561a0fe 0x3fac0f445fb9646) (w 0x27c02a805d018a 0x118442086ba80bb 0x3d45eb468b8612 0x2143458d868d77))) (q (q (w 0x2c42345c2071eb6 0x38d432646fb8b26 0x58c2e083bf1dba 0xe5421347539282) (w 0x15823b5cda905ea 0xf84177820700ba 0x1dac7c98421084e 0xec4bf81ff02c6)) (q (w 0x171c4a085bf0d3a 0x2094410850d122a 0x263c2e189810a02 0x1a8c161405d8b66) (w 0xb0e5b887090182 0x25fc4a09057210d 0x413c49545618e82 0x1e766b588e88ed7)))))) (q (q (q (q (q (w 0xe84404c12111d1 0x20f64bf874120ae 0x440a46bc61f1ee5 0x145458e49599b5e) (w 0x1bac7ac877092bf 0x25a671788108ee3 0x264624e872911f1 0x41944e1c73f1255)) (q (w 0x29264c2803b12fe 0x231c6648edf1321 0x198c7d187dd10c2 0x334a4c8c5bf17a6) (w 0x231c7148cc91c0a 0x38fa53ec84d0fba 0x28846dc8e411d52 0x43047e24af1953a))) (q (q (w 0x220c47c88bf071e 0x148c047830d0da2 0x44246768d190e52 0x22a46fc86030c2e) (w 0x417c286891515e2 0x2604878866317a6 0x1a744c6895b131e 0x7fc2df875d0aa6)) (q (w 0x2614524873f1256 0xec4bf87810966 0x23e631a8aee861b 0x2a8a186c30d0da5) (w 0x127c34e830d0c6a 0x434c22f898a861b 0x1d842d790750a92 0x260447f890d170a)))) (q (q (q (w 0xf94393869d131a 0x57c3328603128a 0x3741d0912912fa 0x25fc2ba852d099e) (w 0x17c1b745498076 0x15243dd8341062e 0x1994301894507c2 0x44a44be815f1d1e)) (q (w 0x265c1d0849f0d3a 0xec4bf8995061a 0x15d429684cf01ba 0x7e40ff876a8a93) (w 0x15d429684cf0a92 0x21222a4c03b12fe 0x14640468f7f1cea 0x8044a089152156))) (q (q (w 0x25fc34e81ed03f2 0x1d860a6857d0076 0x1c7c1b6805f0ad9 0x2d041f08335189e) (w 0x24ac2be814d0ec2 0x15244c285bf20ca 0xec4bf869d0742 0x26541868997093e)) (q (w 0x245473c84828a93 0x22a430186a10ade 0x43c42df8b590316 0x26344c78981130a) (w 0x127c01d897f0d3a 0x15b60a6857d0966 0x127c296811b0ed9 0x1d842b6476b8946))))) (q (q (q (q (w 0x15f4351898b0ed6 0x9922b6c30d132e 0x12443478cc91c52 0x21343ee8861118e) (w 0x198c8788af108e6 0x263c4c086a31316 0x25fc0ff869d131a 0x201c4c285bf0076)) (q (w 0x181c6f3860d093a 0x26044c285bf0316 0x7fc34e898d131e 0xcd2132c03b12fe) (w 0x171c74f83e11426 0x484749894102ba 0x14b455184cf0c06 0x1a74259849f04ca))) (q (q (w 0x7fc18689970e4e 0x25fc474856d1256 0x266440742658076 0x28844648aa714d6) (w 0x242c25287e5153a 0x1d8c4868905120e 0x2d041d283950d6a 0x11ce2df81ff0e4e)) (q (w 0x11cc1f08ca90669 0x62c303860d1bca 0x9942ba89850b7e 0x23a42b6892b03fe) (w 0x260418689970a92 0x1a744c68995131e 0x996259803b12fe 0x30b2186cec70c2d)))) (q (q (q (w 0x12964be812d1572 0x2a9c5fc816b180a 0x261c42788530fbe 0x22cc3048c048a93) (w 0x3b043f28d6315aa 0x25f409b83e3039a 0x109c1f082cb19d6 0x249c2e385490842)) (q (w 0x484749892b1282 0x260406e883d159e 0x261c01d897f131e 0x2f7a0e6c8e90a6e) (w 0x265c51280631a0a 0x26344ad8137027a 0x25fc0ff88e90d3a 0x25f22b6c9410076))) (q (q (w 0x2454046856d17c6 0x250427f846f1c92 0x1a744c68c050c96 0x58c25981cd11d2) (w 0x261c01d897f03fe 0x4dc1fd897c8adb 0x367c8594761825a 0x22cc45387e5145a)) (q (w 0x1d84761898f0ada 0x263447484b3039a 0xec4bf81ff0d3a 0xf8478e456d930e) (w 0x25fc82b88ef0842 0x81c5f9476b8076 0x344c4c584f10b32 0x1dac2f887810d46))))))) (q (q (q (q (q (w 0x1d844c0860b12b6 0x25fc0ff869d131a 0x15b43018c2d0076 0x23a44ca84b3039a) (w 0xcd2278c265130e 0xa346ab8e9d0f02 0x15442f88941188a 0x3e0c5f28e311cfa)) (q (w 0x160c7ba850b20de 0x25fc34e84f11256 0x73447485370076 0x13c64ca84b304ca) (w 0x3a744be8f411781 0x15442f88c45051a 0x41bc7c18be51cfa 0x24ac2c18f750a16))) (q (q (w 0x261c01d897f0d3a 0x12cc13281cd11d2 0x13c44258a5d132a 0x3cec7fc8f428adb) (w 0x7fc3b08ec302de 0x213c51687df0ada 0x23a40e684f11096 0x25fc4ca898f1302)) (q (w 0x9944c384b30076 0x4272278c69d131a 0x3bfc437874b1f86 0x263c4c08f3b0abe) (w 0x15b67fc846f0966 0xa643f0802b1e4d 0x427c7e180f11842 0x263c4c0849d10de)))) (q (q (q (w 0x1102407c3a10966 0x15b44078a0f0a02 0xec4bf81ff0742 0x1a744c68ff908de) (w 0x149e2d985268883 0x21bc84f8fc31841 0x1824852456d893a 0x21bc2b6911691df)) (q (w 0x23f43f28aa711de 0x26047fc844111fe 0x11bc29384b3131e 0x263401d897f03fe) (w 0x436c0b744418d3a 0x4c4407456d82d6 0x1f9445388ef0ada 0x149c2208893145a))) (q (q (w 0x12cc4c7898108de 0x25fc0ff869d131a 0x743d444418076 0x2c9c09a8131204a) (w 0x1fdc0b58171180a 0x1ed461387dd1152 0x8ca2b6c5c701da 0x16cc38a8021141e)) (q (w 0x28e43da8341068e 0x212c4268a2d15f2 0xb2c7f342338742 0x428c21387150636) (w 0x214c1a08beb0b66 0x1f8c57c87b5145a 0x7fc1d087dd0fb6 0x182415290ee901f))))) (q (q (w 0x2c9c0d782cb0c0a 0x1fdc21084271bfa 0x1ed4613884d1152 0x21224ccc3a10b8e) (w 0x347ab8a4995e6 0x26644a081150be2 0x12cc24f898f1302 0x160c01d897f0946)) (w 0x55cc4411256 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17614339893547377029035546998477078547),(2,1805979735667294212),(4,1026939476591943827),(6,65894427121817113412665477),(8,163),(9,119860593524871),(10,2211045119104011747347490360803356),(11,1139536064345866327),(12,702641815212294172),(22,515044718533180521813973803150),(23,761166616981053492),(27,125355601207437),(29,16711688360),(30,972885831676248197),(31,990910679572979845),(35,20771337609743961784390301034488209425),(37,767548819398283230912360677397),(39,1035927981128999063),(45,633893310235221335507496927392),(46,3925366757747306458445788472871453867762892825),(47,126457663250599),(63,16979255381),(64,136349710737462),(72,15827698275141298602004),(75,66196547806157397262729348),(76,1139531664957227170),(78,1216014784571498502),(80,71938096854073946101915783),(83,837764099563708551),(85,8301967182757513920662),(86,549710667369788644338594611334),(91,56497869158021764166160151371535556628),(102,4686035998007800537143),(105,75263823593770421912248452),(106,3800484193329906098198),(107,136349105725449),(108,614065412278549587094468706369),(127,2576175537922622588514282166984740),(147,77379554490089513927573649),(148,11843381705806361255968),(149,954862087519248519),(158,38387195238940657437827097),(159,767606847874518221259964350482),(185,38388006913697049289048124),(186,8265100717857529208985),(192,8701468188776658409987367395074069),(196,77380439947316950917095584),(197,1416267478904515311247342008354471388123766816),(203,66196437080656958865965203),(208,11363649242107861958661),(209,314474552489409757186928074780),(210,11806335077677747380245),(211,67102135271651103778979985),(212,1148524020670759074),(222,62870636581021727692275848),(229,1950092727203307558),(230,5050849894027578749913362822955060),(233,68007870329103000978653317),(234,66497967581805463070761108),(237,972895729965277332),(274,19647332235236435579535368),(279,30225580658762184805892100),(280,11438305440071300866067),(281,29322770535738601786041134343972809287620515495945),(282,218259904036963),(284,12282257558),(285,7674768878700193783944),(286,34714098371530974360864533747380914579881737994286),(290,1315079681447600132),(291,1315106069726666756),(296,3800421130838347137049),(297,99517413433477),(298,1031424932129906845),(300,445709195115306919975552450692),(301,8412530547011919970436),(306,9298280527668087947361),(307,15052948535398095282194),(309,172884213550892417266390324625393731174421),(310,136349710737540),(314,954848891298914397),(315,1040432131183132807),(316,1035927981531660455),(317,1035923583082487942),(318,1035927981128999046),(319,1139534415078359193),(326,1135012671898640540),(327,1806001728584532012),(330,1139534415212847257),(331,1135012671898681519),(332,18135842811238431282331656),(333,65287897906426778783719557),(334,102266259734690),(340,8458398680801545589490657815601177),(343,32945590051500394952376348),(347,702640713217089569),(350,628940642424331268322118254734),(353,348491019459817525076127573807638479224968),(359,37780887443024900887068680),(360,1052364497245899770231578312751),(362,77380661294713592918311065),(363,1720444885033271343),(364,103366039478324),(366,105016045478050),(367,1148539963723497629),(368,100617462079638),(369,170158797699039872445873782158025629630492),(370,345768261475588382824411058857805103759385),(371,549711874340239876355876110484),(372,9445881522747390787746),(373,9445881505701805949078),(382,66498041319243261519470732),(388,8449599695888791535749),(390,56494745666940988198824512669513957396),(400,8782545832198088765692615363829798),(401,99143871148965503710101574),(407,9371810785588281720979),(408,2951794321361308139528),(410,1144014372185055295),(411,136354543165644),(414,1866130252360779871084523250941964),(420,92915846799445),(427,77380403053827703516528797),(429,1072082069062486778537545236501),(433,9445872497402972487837),(441,1261043631469527057),(442,262462330902642123870004674578),(444,9408771827179080302737),(445,155039394127890),(446,126035017979635242799349786),(448,1720444882952609847),(451,1144052860663316671),(452,124258908332187),(453,1153061707239088283),(454,7121258456904046452884),(472,1121520014555553928),(473,433311053604868139712348897324),(476,869298643609600157),(477,569517707998579933460045422742),(478,851279847053607069),(479,756690509506453525),(480,1139514621251829917),(482,106115556941876),(483,1130522268021588116),(485,1153060607593291949),(492,1135012671898681500),(493,76169411036720840517574803),(494,1135011022027219100),(495,26296424243129542303227924),(505,37782510923167361879416857),(506,38085074311363111414013996),(507,869299743725289634),(508,106115691282594),(509,100617461874836),(510,140202699489448),(514,77380661164105355031191705),(517,1148522920622260386),(518,140203236532443),(523,11843201538727830822919),(525,1130507972356915350),(532,2150158270771006118239079124811820),(533,9445746397714998100125),(534,1139534415213011140),(542,32039855016569794759639046),(543,262474421489161483201370275844),(544,616556103211043638696951062553),(545,140202833838225),(546,887298196832829572),(547,1581224),(548,950348591616016516),(549,124804368744580),(555,17614360242809067532637432951517421589),(558,12027736550504854511622),(562,116561924366468),(563,125358017388676),(565,3579091736498683510792),(568,1540282755446136839),(569,302320292741809792614025528597793957157617012365049881),(572,1153061706232332450),(576,126458200178887),(577,126457663250566),(578,126458401448087),(579,9445872482560639254688),(587,9445602257235134111805),(590,15053020595190753755202),(592,923326993851793540),(594,64684209827395413792440343),(595,932334193106534532),(597,11806479192864682352657),(598,986377388634980484),(599,38385793119740276307787798),(600,13023815693936053395461),(603,1585320401457225760),(604,114860939934234693262360653),(607,515036255277607906321127030918),(610,1207024624592855044),(611,15385147562957692182545),(613,76171514123198172359172303),(614,140202431127709),(615,972894631594926228),(616,130307430326404),(618,1391626030229389320),(619,1117016417478754461),(620,9335043405928150999180),(625,2150170653798176453410861072367660),(628,128452427041132916653998094),(631,4239536171769933726358021562695837),(632,76171514073649777210040372),(633,972895731106570390),(636,1076479072627450006),(638,127008023109777),(645,972894631259168916),(648,38387195225417763256680495),(651,8191286718314249896081),(654,21104029996757999467943174895263260718),(659,4612122917624860950560),(661,1648378493358686254),(675,1139527816666431645),(676,53339614214710004575590342129719910420),(678,69520577224711166858862737),(682,8458398706495535794414775813185561),(688,475419755725966016861838958624),(691,1261025489527685125),(694,170158797699022537960076779590949470969881),(713,1711436584253612092),(714,12752183459),(715,12986944727088527310875),(716,20937876489859058136802284616439480328),(717,1139547060267884750),(720,77380587431177754084917405),(721,107),(725,140204712927415),(726,1126023616599310493),(733,20771337599837721755763337266649415684),(744,262472306053458114634320543810),(745,14905446628856175190060),(749,2064508),(753,8302007727800557142149),(757,1148554259522642124),(763,1135030266232471759),(764,1013431976379195590),(765,544757999522194264382824915078),(767,5192920848324896140774745310879897),(768,1585320401457127441),(777,8486470664936548933766),(778,463918594066161671),(779,311992929939422362203222278210),(780,1013430327178879111),(781,1139534415078293528),(786,9445881507354093674656),(796,1144037465621446861),(800,1116971878934913049),(804,14056855885013754445856),(809,1116978476005171285),(810,9408654724793481052317),(811,1013428677709635731),(813,1148538315999994006),(814,9445746397716005126289),(816,139103322153113),(818,1121518367436087446),(819,15436906723),(822,1139534413736255650),(827,107599010086635118155767844),(828,9445872482560035274912),(830,139102516584605),(835,9408979010358152020125),(837,64987622045089563243847813),(838,1612345298024652847),(840,1612345296145489967),(841,1148554809278390462),(842,1022608294668062850242652594198),(844,1892581),(845,1139528367697231896),(848,1585320401322909713),(851,1116978479696093205),(853,77379960255388397843382447),(856,37780887443024900887027720),(857,4612140935321771155488),(858,314470321470415540720478142508),(859,1751936540138848260),(860,3800421137435417001991),(861,56497869158019043824780075128464867353),(866,1639370194458083372),(867,1639378441399271468),(868,17114456257),(873,16711483492),(874,11363577191111229612061),(875,1135037413527748797),(880,1139516821416157346),(881,7674552683927042113669),(882,1148544913673797815),(883,104465887043737),(886,1116985626589282441),(887,3456759802112935789787084583571169509155995669),(889,1144045712428351662),(890,762659319474357768217977626628),(891,1022569605905532871670086443017),(893,517282369375194297971451155817807286337568),(896,9445872500154771898583),(897,1139534413736353954),(898,37782510914157413711216669),(899,227807264501402406704774324244),(907,1927607717301207090),(919,15385156547615750807578),(920,9445881521098123124919),(927,140754200223897),(936,779215654804922503),(937,7140250064343108229464046384185369),(940,1153060607123431581),(943,124826276812123779587629078),(944,6678478040789955059735),(946,195720251220053),(949,53174292469842609715382670804617691168),(950,68916815471344631917691028),(952,9445881521099062771887),(956,17115798362060730315556572930930638873),(965,1148541614803255489),(967,3468379716618840866835),(974,1013428127953821748),(977,14499438108649850052614),(978,869298094457880736),(979,32039670540121858879045636),(980,1787965337157812228),(981,9445881507354093748381),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,7748447747163028619411),(986,15385147558008749203476),(987,314474552489432276284576596023),(988,37782326446705681499455508),(989,3547445),(990,3800443658184345960468),(995,3481873),(996,1639370194458026028),(997,3252501),(999,4462608014786254092587878518456456),(1000,3350805),(1001,3186967),(1002,2629943),(1003,51509329287318229683920247373133037572),(1004,10293760624173689438274),(1007,3449113),(1009,3514649),(1010,3547417),(1011,3219739),(1014,3318043),(1015,3350811),(1017,2629917),(1019,3514653),(1020,3547421),(1023,3252517),(1025,3350821),(1026,15827743311141397766173),(1027,3252519),(1028,117108525670452),(1029,3350823),(1030,1769972931565568044),(1031,3133424859191373293143476104782684823216136212),(1032,1783483730447679532),(1033,14352044320389790793794),(1034,1819512527466643500),(1035,1842030525603495980),(1036,14499618272979467206722),(1039,143615855595693014157250052100),(1041,14794766178158820032578),(1042,14942340130748496445506),(1044,13023964316573926596628),(1045,4612100396326377136148),(1047,51177428023221085793878941840464576518),(1048,3800277004653611393031),(1050,38386973832963681350492182),(1053,3547447),(1054,7859177758897701101629),(1055,564567156693471044646867304605),(1056,8080633258976881049740),(1059,74961592143371466979074180),(1060,92368775725188),(1066,3547457),(1067,3252549),(1068,32245773814484793230489960044285676193994647281719),(1069,3285317),(1073,3449161),(1074,3481929),(1075,197367706468360),(1077,21104030009141631691574042389962506284),(1078,9335034403677772824780),(1079,14610298737421724516418),(1080,1878068121400131634),(1081,1139534415548506272),(1082,1139510222534189209),(1083,139104865665236),(1084,58035486812987758201766036),(1085,684627416702812184),(1087,2031716),(1088,26296350433634148407255060),(1090,38386973855493776128655380),(1092,3800484190580992409622),(1094,38388006895679902000398401),(1096,37783433354946641343717405),(1098,1008886589873487968),(1099,7859114702455671259283),(1100,657604719426961424),(1101,549710667369995814319500083332),(1104,77380661164097658315481140),(1105,1153060607526371541),(1106,6641530511650326749316),(1111,4612122911576070422557),(1112,7121294493398921978018),(1114,8412530547011919970441),(1115,136354073264332),(1117,15385071001765033975876),(1118,3121509),(1119,3481957),(1122,3383655),(1124,3449191),(1125,3481959),(1131,9187491979584291397839),(1132,7261414630130764430353781572075586),(1133,1022576859608056048777880059908),(1134,1585320400316006429),(1136,936844940499099784),(1137,9408978992213727133853),(1138,1860053722890649650),(1139,38388006895679900456771609),(1140,1474612),(1141,421971238626555051005072979392653101989910),(1142,1139534415213011092),(1143,1585320400987480096),(1144,9408663734191759048854),(1145,959359089875525766),(1147,18135842874288826065534996),(1148,1153061706769203362),(1152,1445725307763671102),(1153,1153045214430691535),(1156,1909596069181636702),(1160,8302034753246813757597),(1161,959367338091946117),(1163,314474552710833743065242067006),(1164,824258248953725061),(1165,9445687834975312445456),(1171,702645111263600673),(1172,1013428674756812935),(1174,9408979012007419617442),(1175,9445746397716005191887),(1181,999920074092650643),(1182,28412966809682178847457300),(1183,6678505071188846551193),(1185,9445746394417000456352),(1186,314465182133603519358027694100),(1187,1148541614803321039),(1196,65893984233305267651092620),(1198,139101174259764),(1199,1139534415682797773),(1200,1035907085977722889),(1201,5192928279894140766804487936843924),(1202,68010047306118525212631188),(1203,139104932864163),(1204,8032601757910752965486271571312684),(1206,4462664967282317123051948948398214),(1208,5050854845788289379344311838212241),(1209,8301827550826086908040),(1211,9445881522749135487159),(1212,139104932864213),(1213,29319845686869884097708052),(1217,1416267478904515321151768943224255463748550721),(1224,93545788386150971916045721530043049512188504134852612),(1228,170158797699022537960076802108947607822356),(1229,140200551743650),(1230,689132662241525788),(1231,67102135271651103980306574),(1232,38388006841633956350369812),(1233,1000352270494106844473351045152),(1234,9298276022417515315250),(1235,309514329408786528776199782420),(1236,9482747976646218530880),(1237,1720444885033402462),(1240,824254400864469145),(1241,71334740861516989099909265),(1243,1139528367697559616),(1244,32947139744644019507281964),(1247,172884213794315999365151217887529065201710),(1248,3449173),(1249,1153058408234287128),(1250,1148538315932745878),(1251,1010196854899879905402200621122),(1252,12544240884268098887705),(1253,3579051200253008257049),(1254,1148557007630123060),(1256,136349240836228),(1257,1265562078530797588),(1258,9445872482559699689625),(1261,1013431426018943123),(1263,9298113844446847803421),(1267,9445602263833748308143),(1271,554002134573219925),(1275,10330469431197724491796),(1276,115759333264102050753159255),(1281,8296352310013454361379438493581316),(1285,71334740884036637108084869),(1286,1540287703718486098),(1287,12618036870511105556559),(1288,309514329408777521576945041428),(1289,104465887043734),(1290,846776247090651269),(1291,1720444885033271358),(1292,170157302256692433843703631796592034627590),(1293,38388006895682650913603616),(1294,1878069770868924493),(1295,1139532766214004893),(1296,3416421),(1297,1139529467276009619),(1298,28412966809682178847457288),(1299,108313439240333),(1300,11363577188362450542617),(1301,9408812373322977894598),(1302,3383639),(1303,999917329071923353),(1304,3383607),(1305,2547993),(1306,18740379584583234373206036),(1307,25691961310803128658108438),(1308,3416445),(1309,7969817696441138839687),(1310,1589839396126687324),(1311,37783433354953239219109920),(1312,37783433323428041827393568),(1313,27808430103891370167140360),(1314,10330568524683647590420),(1315,38387453493361538601828384),(1316,534840877648674864443205681284),(1317,8191340761509577040022),(1318,62569032400989367489888392),(1319,13023973324872827199510),(1320,38388006882169101775986713),(1321,232759023736076107084845989908),(1322,1396149973036736534),(1323,5131999333438996736523977849225361),(1324,12544348973408069525524),(1325,140202162692249),(1326,3383679),(1327,8191340761509778399374),(1328,11363757328498918924313),(1329,11363568183911840456729),(1330,981885336094474395),(1331,14093884496541143916583),(1332,972883632652992648),(1333,1612349146651205702),(1334,3416349),(1335,1139534415213011077),(1336,8117540287063797440665),(1337,4561042818328967511978927799804418771594035204),(1338,136350247157824),(1339,2531613),(1340,1927609368179474524),(1341,37783433354935644885319712),(1342,4638726520723156945999158791122453324229771289),(1343,13209345994085242626116),(1344,1013428127954239645),(1345,29319919505397767626555414),(1346,3137889),(1347,1724931989905735712),(1348,3800421139085556629524),(1349,3449141),(1350,1445708813008764960),(1351,7969682573058013659200),(1352,314474552489432276285918773270),(1353,19647332212727234408218646),(1354,77075773310452154306338839),(1355,140200014823574),(1356,1878056576125411364),(1357,140200014921878),(1358,3416405),(1359,29319919527918515347783700),(1360,309514329408655926586499080214),(1361,9187514498681872752846),(1362,29319919527919614859722784),(1363,3514721),(1364,29319919527907518755242016),(1365,982962173334481132321407148064),(1366,1866192158128120523177374324523020),(1367,1013416031312691357),(1368,1013428677844287638),(1369,115465033918161135642271766),(1370,1720444885033402430),(1371,348491517920258987084566562483872922279956),(1372,338956632306952440704519487359389217849364),(1373,14093884496543291547703),(1374,314474552821352054828417941533),(1375,38387453479834795660148768),(1376,1148557008301629628),(1377,29319845709414273399390228),(1378,231),(1379,77379554359466430687420578),(1380,2951785314162053398536),(1381,8191061518541202309262),(1382,68725181423645),(1383,756688860037677108),(1384,1116976830227316788),(1385,1153060608666992819),(1386,262470492037476332793191841836),(1387,9408839381174900383916),(1388,515045625780947561594479673489),(1389,103366241001619),(1390,117110606307475),(1391,1139516820744904866),(1392,1013423726082072711),(1393,100617260548159),(1394,1153061705292841113),(1395,990910129817165977),(1396,1153061707440382105),(1397,59848580340445931772117127),(1398,1603336996103946245),(1402,3579078225700204052500),(1403,105015844151461),(1404,3416373),(1405,140754200305817),(1406,1153060606586618013),(1407,45639163538459366680371220),(1408,2793781),(1411,4612235510914549817373),(1412,2251609936497299083896645445173292),(1413,855784546259771542),(1414,3514709),(1415,118210453495986),(1417,8301994186211859808392),(1418,123709488152729),(1419,1720444883154198590),(1420,8191327264456335212694),(1421,25994340335139282386731012),(1423,15384967400829514850324),(1424,1148541614534819993),(1425,66498779238544706290983045),(1426,1261043631469543441),(1428,10939973686),(1429,215421214167891416914290016281),(1430,37783433354930146722947097),(1431,37783433305389451108917273),(1432,1607853794636169276),(1433,1391681012522254396),(1434,14020097521897922011165),(1435,314474552304843223513463930918),(1436,11437553318590417354790),(1437,1855518784765788192),(1438,9482747966750613733440),(1439,38385793119740276106379296),(1440,38388006873149807692054560),(1441,1139534415615606868),(1442,7969714102104837128325),(1443,841892317581220102634742194196),(1444,274854729019115366590001463342),(1445,309514329740872973494287368224),(1446,38388006850642805812371511),(1447,3579091732649654616072),(1448,3579091732649788833800),(1449,9187478468785342161058),(1450,38387896201690914952200230),(1451,3579082725450399875080),(1452,126037194979185259589574724),(1453,1139514621721690274),(1454,38388006895683748747452445),(1455,37783433305411993916276796),(1456,37783433305410893599178784),(1457,1387141674270367780),(1458,100617461989524),(1459,57730893909085752480464928),(1460,1153060607526084765),(1461,139102919516317),(1462,11806488200064608370720),(1463,1396149973036736550),(1465,42540427780243015090040092231427325960),(1466,1153027619291414685),(1467,1724931989905834064),(1468,3800484194429753286741),(1469,3514711),(1470,2810167),(1471,539799287857172058024212349070),(1472,11437553318590417379366),(1473,12544222866021097578525),(1474,1711437685778513980),(1475,37782916796576829731733536),(1477,1589806406750928928),(1478,29319919527907518889558048),(1479,1139547059999383758),(1480,1445730799080120340),(1481,9261256434028138045573),(1482,4612235510912603635741),(1483,19647332235247982129446932),(1484,37783433305411993916112928),(1485,29319919527919614054105110),(1486,14905446628856040898589),(1488,3514697),(1489,8191210138978240086161),(1490,869298643609600052),(1491,1531279404817883156),(1492,1531279404817883218),(1493,14905446626656480772125),(1494,114860497212360430753120276),(1495,125358352932996),(1496,9408839379524223475862),(1497,96717644530288697423372305),(1498,4612100396326712680473),(1499,37783433305407045442838560),(1500,1441249191900200992),(1501,103366375415972),(1502,1387141674538803220),(1503,1148544913472233662),(1505,959366236432547864),(1506,7748727289405614060789395989651518),(1507,58035080926042198874169369),(1508,77380661434337277001351325),(1509,15385147558008749203492),(1510,1153027620096721056),(1511,1711436584052219964),(1512,15385147558010427047996),(1513,3800466178930859606048),(1514,1126021967331893405),(1515,56497869158019043824780075127055523860),(1516,29319587432472646057697300),(1517,2531609),(1518,3984951637365066612804),(1520,8117526762517664342163),(1521,616549454598844791926627139729),(1522,99517749108884),(1523,11363577184513824161817),(1524,24181099080591836279111688),(1525,96725429056282854917668884),(1526,15237582613718174720022),(1527,19647332181191590783664148),(1528,9224227824150620070045),(1529,92368640614409),(1530,3579082717201176887313),(1531,29319845686869884097691656),(1533,1400689311288639550),(1534,2793753),(1535,1531277205324841037),(1537,1139534415682830481),(1538,12987070831177568067609),(1539,27808430166941764950343700),(1540,4611978777143856513041),(1541,115464222261428487545389103),(1543,1139534415212552337),(1544,1031444175731146949),(1545,1002816059063645395572853194758),(1546,423386195876323335),(1547,8117414164280441471121),(1548,15237402456538739040278),(1549,38388006873149807557795872),(1550,1878069772278399068),(1551,1148555359906676919),(1552,10330415389651463372805),(1553,77380403053827704187617437),(1554,62870636653085369849487502),(1555,15790975927630359339028),(1556,8782597821146193141130257970266136),(1557,7674624745370176069774),(1558,1144031964371361887),(1559,1126024165952250003),(1560,117110270566547),(1561,1116978473051824149),(1562,7674732831760427630725),(1563,8080633274370245238932),(1564,972895727549358228),(1565,1540300897656692758),(1566,1585320401457348685),(1567,5111711971772587458231506138464396),(1568,41875144472763756836151099224833032332),(1569,8191075030989150511246),(1570,76169411045732989051043988),(1571,68010194893611054185111712),(1572,37782916814591228576940092),(1573,11806479192864883712025),(1576,4612235505416387600413),(1577,1261038133911388167),(1580,1531271707766267924),(1581,12544348967910376710169),(1582,140754200305877),(1583,986407079945412756),(1584,140754200305879),(1585,1153027620096721041),(1586,1540282755446136851),(1587,12544348966810663755796),(1588,38387896273771052065546287),(1590,8302003213201853956228),(1591,8523409190731657134287),(1592,1013430327178879174),(1593,1117010917370028164),(1594,38386973855493776128262164),(1595,1153061709118447806),(1596,4685936919365754150934),(1597,38388006841633956014825492),(1598,448188097840504141970722693141),(1600,9445746394417134674080),(1601,109413689344135),(1602,9150431837907345137798),(1603,3984951637364395507720),(1604,968389378672681031),(1605,1860043277261791270),(1606,1116971876787429401),(1607,1148524018724503604),(1609,76472675441733133644497041),(1610,8032705751221024315005588545470493),(1611,1013416031178473632),(1612,1117016417277452492),(1613,9445746394417134690464),(1614,9445746394416664912029),(1615,7674566190327542120583),(1616,4095636594410358423596),(1617,2515281262251981731506388558430236),(1618,972865490711134341),(1619,11363649242107862032389),(1621,69521425950599287018021011),(1622,1139531116745236676),(1623,1139516820879065248),(1624,7674777876553801015432),(1625,14647012062339038109700),(1626,1148524020133961863),(1627,1148541614467752086),(1628,103366240837765),(1629,17249050688),(1630,968391031027835033),(1631,1535796200598241372),(1632,1153027618216861757),(1633,18135916674775919785852948),(1634,7674638256168252801159),(1635,14020088513048594579485),(1636,123622995615119366364069913),(1637,1031423832416747653),(1638,131403921899695),(1639,720660062952104071),(1640,76473819180408546650243222),(1641,1612349146651205670),(1642,569519520206528565907847037062),(1643,118208775512088),(1644,8412634140247971733645),(1645,8301827554674377588872),(1646,1612345298226176038),(1647,1148524020133961878),(1648,1000348642941646050462498267156),(1649,1035907085978312785),(1650,6494006103054195196039),(1651,1139516821281816738),(1652,954848893111279751),(1653,104465887043719),(1655,12544348966810663952413),(1656,118209782366271),(1657,7969952806079227306117),(1658,972878135564640404),(1659,9445881505702812680354),(1660,140200014921881),(1661,140200014946457),(1662,1153027619627049120),(1663,1148539963723579554),(1664,1270064574820999191),(1665,1139540462862303411),(1666,9408654726442077364369),(1667,1148554809278128296),(1668,118209647976595),(1669,1116998822943662096),(1670,207993875794555024665588318212),(1671,38388006895683750760792096),(1672,4685909893919564873760),(1673,77380661294716892325626013),(1674,1396149973036507155),(1675,1117010918041362486),(1676,1531277205727518788),(1677,12987079838376621506589),(1678,12987079838376621940768),(1679,314466089898014508338383159316),(1680,1148554259388358860),(1681,103374595022295088895549462),(1682,140204712845505),(1683,3456759802610970293228846808983953707041439748),(1684,1026918033095172228),(1685,8117540287063797440669),(1686,1153061709118554319),(1687,136354408882380),(1688,14942159953224739758086),(1689,62870636594536924620849285),(1690,14094708658021262041135),(1691,140200551710774),(1692,53199119357155448965939336),(1693,25388807397082652290990086),(1694,3137817),(1696,9445881505702342918306),(1697,1711436584052031547),(1698,1711436584052023325),(1699,136353871487108),(1700,1720444884831576111),(1701,2576128490155799620174094440783916),(1702,1720444882952527919),(1703,37782510954696409440813088),(1704,4462662491399139192998252698083336),(1705,37480722203628425615786028),(1706,59153161081313119090358125309091921969),(1707,11806353092076257116189),(1708,1639378441399271473),(1709,140204712845519),(1710,14647106643980540108804),(1711,140204712902846),(1712,1396146124343336982),(1713,10367633169960086642720),(1714,14020088501504192159789),(1715,1711436584052072507),(1716,1148524020469465245),(1719,1612345298024915023),(1720,15089733919008555704326),(1721,1153061709319692471),(1722,1603340847884836932),(1723,2150098845719558013830938960642052),(1725,7859128224801036189853),(1726,77380587498732848476881044),(1727,2150098845719558013830939430526982),(1728,107606942186589563183054925),(1729,140204712829133),(1730,102762421292389724458352660),(1731,990910129817288852),(1732,1117009815845118086),(1733,115465402853049207104331808),(1734,11806488233050628382752),(1735,15089819494550180372486),(1737,1477234008655077393),(1738,1585320400853245984),(1739,1148555359436914878),(1740,990910129816895557),(1741,7674714826158011121799),(1742,9335020892328060952733),(1744,968378385771675814),(1745,14093884496543492988990),(1746,212951379493209001652161396740),(1747,1720444884026351671),(1748,58488567378209363114481932416573603872),(1749,140204712624301),(1750,9408978994413287415970),(1751,932341890627543180),(1752,269902968788186869195566759980),(1753,3910970979345934680080),(1754,140204712566957),(1755,999917329072046230),(1756,1531292599561445461),(1757,19647332235236435579551764),(1758,1040435979809628329),(1759,1139547059999326365),(1760,9150557956290641444996),(1761,25388475337674377253666820),(1762,102770058275970783923052564),(1763,50780197522994203086495766),(1764,10330559516384881221654),(1765,1445725307562344510),(1766,1153027620231151761),(1767,16711680064),(1768,38388006895683748143300637),(1769,8412688192243149996164),(1770,76170591772475986719899784),(1771,62871005538427247334113413),(1772,69521425955105635693084806),(1773,8412562074958963245224),(1774,2924897),(1775,37783433305411991298613273),(1776,13134568224772871036973),(1777,9187347847901191880864),(1778,122408425186410819356295234),(1779,119688342092277903713206338),(1780,38386973864499874327928857),(1781,1121517267924459668),(1782,4612077878327770497053),(1783,1139547608681193629),(1784,140202162446517),(1785,10330320810210863775751),(1786,9335174021309507731480),(1787,7674705805214861066376),(1788,12987070831177568526368),(1789,12986944723789791100945),(1790,12987070831177568362525),(1792,3579091726050168807432),(1793,1603340847884836949),(1795,29319919473846178935898120),(1796,9445795929614452318384),(1797,139102583947432),(1798,959372834509135924),(1800,119311306506264),(1801,69823657410009289765077124),(1802,38387896273767753061204000),(1803,66498484090639526938181777),(1804,20937876497285489741964483696322510914),(1805,1148557008100360354),(1806,923334141616988300),(1807,9445881521098122952866),(1809,999917328870793351),(1810,6493974569610130817159),(1811,8523395679932774629508),(1813,1603350193599430733),(1814,108211847827261846859669536),(1815,11437445232199360462895),(1817,14647097636781151133702),(1818,10330541510782464761876),(1819,7674638256168252850309),(1820,1116979029519540358),(1821,16711843924),(1822,77077507502626044578029774),(1823,107605171299158485925003268),(1824,12544240884268098854917),(1825,12544348973407935283220),(1826,14020088513050138124341),(1827,131407076188294),(1828,1585320401456799761),(1829,139104932864215),(1830,140204444491989),(1831,92369245626500),(1832,1139548160517742812),(1833,3579091727149680435208),(1834,139104932864153),(1835,569517707998579912017085382804),(1836,140204444491929),(1837,140204444418241),(1838,29319919527919614859411478),(1839,5963283469650676715366617238921221),(1840,8191327264458147291289),(1841,37782510954692559136620573),(1842,15237573608719084118071),(1843,7969808679346279424133),(1844,477902286114187410320435323021),(1845,31133049881308641494245398),(1846,2150175605558518093897895155974188),(1847,16980582616),(1848,7969961814377993674887),(1849,69521204589670402033369222),(1850,1035946675980648595),(1851,756688860172394633),(1852,118757524643975),(1853,633902377621617324592161013894),(1855,972865490711117959),(1856,309514329740872988338164072470),(1857,140200685994137),(1858,628924319453546936595252944961),(1859,309516143240291881925116133414),(1860,5903665252851260727429),(1861,6457112614906776092808),(1862,100616589467780),(1863,972895731307823254),(1864,815243902068105350),(1865,959366237707739270),(1866,126457864577158),(1867,2576128492272046993798201755557932),(1869,1540287703718486038),(1870,8486358058452854882472),(1871,38387896215219308503482400),(1872,42540427899121530436320064797925687328),(1874,37480722203628425615786021),(1877,983009018435182895615164211220),(1879,7121289985950399873177),(1880,3800484189481279455252),(1881,119996218070701037062397972),(1882,932349587209011350),(1883,9445872506202488479932),(1884,210561845985288),(1885,1013427027301343385),(1886,1013428127484100761),(1887,2810193377895418023255690019537291389657251976),(1888,3579078225696647258134),(1889,4612122917624860639254),(1890,114859759342597481028755488),(1892,12617964804669589348377),(1893,1387141674270367764),(1894,990910679573217413),(1895,27808430103891370167156756),(1896,3579051193653321211926),(1897,9445746396066469290144),(1898,12987070831176628543513),(1899,67103315912816914985099409),(1902,12544222866020157857817),(1903,3992279858616742088600209392421289250542264324),(1904,67),(1905,14020088513048997437500),(1906,1153061707239112879),(1907,8302025742199402438809),(1908,1126026365982359730),(1909,37781330218940160975044630),(1910,14315015698960621871108),(1911,14942245541958624911366),(1912,1153061707440578750),(1913,11363577191111095369757),(1914,3579082718850914066440),(1915,1121514519011033236),(1916,1153061705292783769),(1918,4503172834296305406182343509754001),(1920,1153061708313141438),(1921,140754602811582),(1922,8301850071023783952520),(1923,17114833071),(1924,51509349614293674749765282574907785220),(1925,9408852906269715611783),(1926,7969952822024495079572),(1927,20771337599841348607198328976205774877),(1928,9260828528286292754461),(1929,227799103071384259407772860436),(1930,761192459732680849),(1931,1148557009912316094),(1932,11843246591219194896409),(1933,9408960992110882447510),(1935,19647332235249081641074710),(1936,1585335794821341216),(1937,1148554810150863059),(1938,108208269694890482143649862),(1939,233650919079944),(1940,940927521757171778295085572116),(1941,9445881507353825247377),(1942,999917878962176135),(1943,8191327264457945718919),(1944,999917878962151559),(1945,1121518367436087431),(1946,1040453574143393927),(1947,972895731106242695),(1948,122105418783589787157012497),(1949,436896997912608790),(1950,139104127328388),(1951,1261061223655587857),(1952,115457101809195093984813111),(1954,1139528917520195737),(1955,104465886945415),(1956,1130525566757953671),(1957,15385134050509878386741),(1958,11806208975238779346969),(1959,7121267466852751392918),(1960,1261029338288168967),(1961,968373436022988947),(1962,77380661308244735987212496),(1963,990910679572783251),(1966,11437553318590417354774),(1967,11437553318590417379350),(1968,93696436884977388666396697),(1969,999917328870719671),(1970,38387453493361538668937248),(1972,7563957791726800871560),(1973,120411020517526),(1974,15385134050510213914643),(1975,100616455241875),(1976,8302007697010741919892),(1978,140754200207513),(1979,8449613206687674122437),(1980,126035018141776923609833493),(1981,16711950552),(1982,16711950489),(1983,936832844864520327),(1984,1139528367697264668),(1986,1013428675696337044),(1987,93094298697315655289839636),(1988,990910679572979859),(1989,13023838211936405069853),(1990,11806479192865823432736),(1992,810733705035423879),(1994,15053034108739421585474),(1995,262463237744553761983627837444),(1996,38388006945224996063715360),(1997,4624924244112600478662396315099268),(1998,38388006954232195318456352),(2000,1747451633954234372),(2001,15385147560759206117436),(2002,959366236768223379),(2005,2150175607069896720337866682720260),(2006,210469454010749894714980565017),(2007,37782510954693660795731988),(2008,37783433305411993446514748),(2009,14020088513049064284205),(2010,1148536115432800413),(2011,9408852905718818726041),(2012,15385147558008279416877),(2014,10330415388002196004872),(2015,21103644608692608973194863281422131204),(2016,140750441693341),(2017,1787965337627672585),(2018,1603336999258464292),(2019,968374537145360519),(2020,343036530736006178616487317830372400824345),(2021,140204377366732),(2022,123314344747336099095494722),(2023,4686022490505305563183),(2024,38388006954214600514904086),(2026,16711950551),(2027,1139533865390080096),(2028,136903896260761),(2029,999917328870719511),(2031,8191075029339883053191),(2032,562997787881807901),(2033,314473646274561299195126587417),(2034,1121518367436087494),(2036,62871669760841434258440337),(2038,38388006895679902000087060),(2039,7969754636150751002757),(2040,1153060607593250989),(2042,103366039601204),(2043,1540278906014343187),(2044,1540287703248216083),(2045,1585336894333091919),(2047,114859759342613973703311405),(2048,1612349146651205719),(2049,118209782268051),(2050,1540287703248683030),(2051,3813600310836321025920709897248486133677998084),(2052,7969961813278951940243),(2053,8117540287059971874949),(2054,262472306053471625433202655298),(2055,8301994206003068993669),(2056,2150158270771006118240176891420676),(2057,8032705751221024314995692940820509),(2058,7674638256168252833927),(2059,262470492037476332790507159556),(2060,13023838211936069525533),(2061,8117526774611486359576),(2062,1117016417478811854),(2063,999917878961954963),(2064,8744747577974843482260),(2065,6247229765882061438279230744051718),(2066,119687567288493311217205314),(2067,8191210155471317213326),(2068,1008906931979452512),(2069,8117526774614708363397),(2070,11437373172956055117849),(2071,123709488275639),(2072,968374537145335961),(2073,1878056576125411410),(2074,972865490711109768),(2075,1139540463198052540),(2076,106115154460825),(2078,140754602909886),(2079,7969952794534355206277),(2080,68623951121052519097939784956891463746),(2081,84122572824711),(2082,104465886683271),(2083,999903581619535899),(2084,5903665252851260653701),(2085,102762605791365006471888902),(2086,7969961814378463568008),(2088,100617462005910),(2089,77379554490085665703985309),(2090,14093884498192760496175),(2091,1135012670489198653),(2092,1148548761762848891),(2093,1315079681447600149),(2094,968361891083747464),(2096,15089914069593136472110),(2097,15237582618667923464254),(2098,4612122914324849532953),(2099,15975317252734615683097),(2100,4612235513112969232461),(2101,4611978784842451255318),(2102,1860043276791988246),(2103,959370086871089305),(2104,11363757335096324431892),(2105,8818579599613347905704),(2106,2576175538225075449395465035399212),(2108,12987079838376689066064),(2109,15384967400829514850329),(2110,9445746396616225120464),(2111,15436669071),(2112,1531279404348096532),(2113,12544240880419607060505),(2115,314474552046588806481530060829),(2116,1153027619761291424),(2117,1387212592636117012),(2118,616563056527164675221070561412),(2119,14093884496543895789647),(2120,15385039467769401614361),(2121,8376947158331606303670880392806466),(2122,46525130010744942251767831228198420505),(2123,12987985061900783452168),(2124,107607384908447333017559072),(2125,163422896224259102404061036553),(2127,15089828501747556081668),(2128,1711436585125765173),(2129,96718677692073663508422681),(2130,1585320401457242144),(2131,32040297616812779986280454),(2132,1950163646374445088),(2134,517287690242321588260864942443869596024861),(2135,14905541226988472623148),(2136,15385147574503235821645),(2138,7969700589106596290695),(2139,14352044306644888641580),(2140,479138676634403133196872564140243677446176),(2141,1612356293946564646),(2142,63145470000283397004500115044417675293),(2143,103366240968851),(2145,139101174472756),(2146,21104029996759510846619153912465629209),(2147,10773281382950808887300),(2148,869299744127860893),(2149,115465033918169381509677135),(2150,9408969986661927780404),(2151,1531279404482338836),(2152,959367338091905177),(2153,14020088513049668362285),(2155,8191250689517230866567),(2156,11400650854583381794869),(2157,144295842289559089480941568138818778996745),(2158,1040449725517127830),(2159,38388006895683748143276049),(2160,4361171205548066963886499806281760),(2161,314474552489409746191610454041),(2162,1531277205459083284),(2163,7305658333200229924999),(2164,4237620758465098451034516765774698018983116829),(2165,119688268305299409180672066),(2166,959370086870974611),(2168,116559507660869),(2169,77380661164108104280064160),(2170,35893435875760034625076810092987433105),(2171,75263749797769335767507092),(2173,84628017399257081986621460),(2174,1153061707239055513),(2175,17614238573116594265094239237217361926),(2176,42373645526096368761749253812720402577),(2177,119860593524904),(2178,1134999475543613501),(2179,58492928527080002236423593118786592788),(2180,140754602934447),(2181,3726481021159518445573),(2182,38386973864496575793192992),(2183,14020088505352482988085),(2184,19647332230744382502076436),(2185,421971238626584757636342782444356638179334),(2186,14905446628856040955950),(2187,119996218070688392208891922),(2188,3813849393540736296073494223545724861287546884),(2189,1540278906819895303),(2190,114859316620756203868667949),(2191,1603338098971279396),(2192,88520954478620),(2193,122060287959187),(2194,38388006751547119590703126),(2195,92369782513692),(2196,38385793119740276307656724),(2197,6494042131851214160008),(2198,12544348973408069525572),(2199,633902378396416608333272113320),(2203,105015642783906),(2208,6678405983748827086872),(2209,11363649248705133297709),(2211,1860043277261791314),(2222,46246947236024010383204373),(2225,9335065933273747808416),(2227,549700692219197857197966205078),(2232,1315106070867517444),(2237,100616253898804),(2238,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128c24f800d1491 0x160c06e84cf0a62 0x11bc5524a499256 0x2bc63d4902515df) (w 0x215451c88a72179 0x1824449888b145a 0x1142938aa50aba 0x171c0728af108ee)) (q (w 0x133c28f8a491282 0x18c55c80dd003e 0xec4bf898f1302 0x160c34e898d0966) (w 0x1ae2524c4411256 0x1ea467c897d0632 0x263c4c08aa5204a 0x286c4cb869d131a))) (q (q (w 0x2bc601d897f0742 0x10fc3948605160d 0x171c07280f715e2 0x25fc34e898d131e) (w 0x410442f4af18076 0x262c29389830922 0x1544226845f08de 0x147c57889410be2)) (q (w 0x260406e850b099e 0x12cc01d897f131e 0x24ac2c1869d131a 0x424a285ca490882) (w 0x12445a7885f0c12 0x245429389830a1a 0x117c036846f1316 0x3d5c2a88849089a)))) (q (q (q (w 0x250408a85f1001a 0x292428589991572 0xec4bf898f1302 0x263425184b3093e) (w 0x110449585830d3a 0x393c87a406d930e 0x17c400684cf1eae 0x8044a08915022a)) (q (w 0x160c03681ed03f2 0x256c27884411256 0x127c01d897f132a 0x1b613289870946) (w 0x408c35c8a9712f9 0x2ea43a78339055a 0x2be454e8a391796 0x20ac07485211302))) (q (q (w 0x22344cb85bf0742 0x25fc34e898d08de 0x357469b43398076 0x4014301902503ca) (w 0x9ec19c888b141a 0x21240c881c5052e 0x1484259898f1302 0x80448a808d03da)) (q (w 0x3f419981f91282 0x265c2df83a11056 0x1a744c6846f111a 0x261c4ca806d130a) (w 0x333c01d897f04ca 0x80448a81ed1c9e 0x3a2214bc03b12fe 0x24540fc894103da))))) (q (q (q (q (w 0xce601d897f0402 0x4b4220c0d50da5 0x1a744c682970672 0x26142df8265130e) (w 0x10214bc99500da 0x2fc4c584c904ae 0x195409680a301aa 0x256c03982531d12)) (q (w 0x1a8c45a4257811a 0x393c424817b0652 0x11bc446899704ae 0xec4bf869d131a) (w 0x23a412bd0430b7e 0x8044a08915052e 0x25fc4ca81ed03f2 0x261413289870076))) (q (q (w 0x1ae4719429780da 0x39744be90250632 0x263c4c0812d0296 0x1ae487f43398a42) (w 0x128e290831905c6 0x25f40218cd5152d 0x449c25183391c66 0x26041d08acd1056)) (q (w 0x25fc34e898d131e 0x29ca19cc5bf0076 0x28b435c84a388aa 0x229c387883b1f46) (w 0x1a845b088b31152 0x182424e90250a1a 0x149c29085bf154a 0x446c25144c988de)))) (q (q (q (w 0x21345188a2d1f46 0x83412b876b1096 0x182424e84c9122a 0x23a467d897d0a4e) (w 0x263c4c090250672 0x22344cb84b30c06 0x11bc552803b12fe 0x26542df869d131a)) (q (w 0x1b44c28521052e 0x1a82251c265130e 0x38bc48a8839154e 0x81456a831704ae) (w 0x415c1d28395069a 0x33ec4be84a3071e 0x1824812833911d2 0x149c55289970c06))) (q (q (w 0x260414b846f111a 0x12cc01d897f131e 0x16fc290869d131a 0x261c0368985132a) (w 0x1f9488b425784ca 0x10fc812855d1126 0x3b0c72e80f301c6 0x7fc5e38761180e)) (q (w 0x263c4c082571256 0x2634259803b12fe 0x26542df85210d3a 0x9944c3806d130a) (w 0x29142528df884af 0x1f940ff8bc702d6 0x439454e88a9110e 0x261c2df803b12fe)))))) (q (q (q (q (q (w 0xd3608988e8852f 0x180c61689410672 0x2bd454f90ad10de 0x221c42a898f1302) (w 0x28b45078b0d11fa 0x1a744c6852110fa 0x25fc8728a9d1152 0x24ac4c385bf0076)) (q (w 0x20aa251c0dd052e 0x44c47484a58742 0x24ac25181f91282 0x16fc12b80dd052e) (w 0x12cc132806d130a 0x1b601d897f132a 0x415c0fc90e91bf9 0x129447481131282))) (q (q (w 0x28b445488fd141e 0x21f454e8b0d10aa 0x14842df90e5110e 0x1a744c689951302) (w 0x95e06e803b12fe 0x1fdc32684bb0365 0x9963da8c271152 0x25042e381f91332)) (q (w 0x2614567883d022a 0x26544c7898104ae 0x95e06e803b12fe 0x128e279862d2205) (w 0x14b44798f2d02a2 0x15844be44c9930a 0x7e42df90e109e3 0x142e01d897f1282)))) (q (q (q (w 0x196c88186311e5d 0x21240a8850b132e 0x45c089810720ae 0x13242df84a511d2) (w 0x265412b89870afa 0x374036803b12fe 0x13e479184f28227 0x95e32d91030c62)) (q (w 0x22cc32384df0619 0x1f743f284b5153a 0x4b4767816b1422 0x263c4c0875d04ae) (w 0x154c01d897f03fe 0x3a4427842578b7e 0x142a186c15d02be 0x15bc23e8e9120ae))) (q (q (w 0xc347b591030c66 0x41944748257132e 0x7fc06e806d132a 0xec4bf81131256) (w 0x14b4251866484af 0x25f489288e8861b 0x4b40ae815f1d26 0xec4bf81ff061a)) (q (w 0xf844638f24861b 0xc6478f87b5165e 0x47c4be88e91282 0x57c2d78e9308d2) (w 0x3ccc7f280d3025a 0x256c31a866516a6 0x7fc06e869d131a 0xec41e897f1256))))) (q (q (q (q (w 0x1b4495830d132e 0x26540898257130a 0x95e50988e881a7 0xf84186c7812079) (w 0x7fc47485490842 0x250401d883d12fe 0x37414b8985099a 0x996132856c88fb)) (q (w 0x13344a085c708fa 0x25fc0ff898f1302 0xa5c4c2883d130e 0x99223ec03b01ba) (w 0x7a2132c1ff0b8e 0x25f20dac1eb036a 0x6d41f084131656 0x47c08688490152))) (q (q (w 0x263c4c082651282 0x128e31b81ff01ba 0x7ac0ce87810715 0x2a42a4842107c2) (w 0x484749810f1282 0x440c31b84a311d2 0x261c4bf81ff08fa 0x37414b8985107a)) (q (w 0x12ec0e640a98076 0x171c13281b30c9a 0x25fc0ff898f1302 0xa5c4c2883d130e) (w 0x1f74536803b01ba 0x1ed2132c7e51166 0xe2e3ee880f0b86 0x23a409082651281)))) (q (q (q (w 0x26344c789810716 0x20f44c3897f0d3a 0xec06e8297130a 0x284c2e18b668243) (w 0x73639388e9039a 0x99615390d917d5 0x1ebc23a802101fd 0x9948578ad520ea)) (q (w 0x16cc2e18233084e 0x438c50d83e507d6 0x265c6168727039a 0x4d409880a912fa) (w 0x5ac0b8812d026e 0xa5c4c2883d0242 0x26344c78981130e 0x25fc0ff80dd0d3a))) (q (q (w 0x12c46d240a98076 0x16fc0ff8df9153e 0x21545dc81bc81ff 0x390c88188870a26) (w 0x180c2b8851f0a66 0x320c029805701fe 0xb8413d804319d2 0x284c19283e120a2)) (q (w 0x37434e898106aa 0x2a42a9897f03fe 0xec4c285bf178e 0x256202bc12d1256) (w 0x27c0f18195036e 0x39ea07fce91040e 0x355c4cb83e10f02 0x250482b8ce90ac2))))))) (q (q (q (q (q (q (w 0x25f409681ff0d3a 0x16fc5fa891500ae 0x37401d897f130a 0x24ac05480d30aea) (w 0x4864ca806d0226 0x3fc04f8d050579 0x3fe4ad8e91040e 0x2a743ef8aa70ea5)) (q (w 0x484426884f10a6 0x4b45e381ff01fe 0x16fc5fa891500ae 0x37401d897f130a) (w 0x24ac05480d30aea 0x15e4ca806d0226 0x180c31a818b132d 0x26344c7898100ae))) (q (q (w 0x26142df81ff0d3a 0x34c2ba803b12fe 0x1b4089892b0152 0x36c460e4057932a) (w 0x43c428087dd1ac6 0x28440b5870d0a46 0x260402b89a71d9e 0x25fc0ff80dd131e)) (q (w 0x15d44c285bf0076 0x44c49580a901a6 0x2b0a02bc99500da 0x16fc02b844f0a0e) (w 0x2a40698575130a 0x374089892b03fe 0x1b401d897f132a 0x265435986d280af)))) (q (q (q (w 0x39d487a8e568153 0x2454495814d0afa 0x7e410081ff1282 0x25fc34e895b03da) (w 0x83414d40d38076 0x2e1c3948db081ff 0x5fc102905716c2 0x2a7451c8ba91d8a)) (q (w 0x1a8445988a910aa 0x212407f89150a1a 0x18cc2798f2f0a3e 0x5348818e7509b6) (w 0x1a744c789811fb2 0x26542df803b12fe 0x1b402b80d30152 0x350207fc9850afa))) (q (q (w 0x44e3c0832517ca 0x440a090c15f07f5 0x11ca0dbcf03207a 0x34440c5860d1bca) (w 0x16fc4c08997066a 0x25fc4c7869d131a 0xe5422b41bd8076 0x3cc4c88bd314fa)) (q (w 0x262c55b90f116b2 0x1e0447c86a3053e 0x4844be81bd0eba 0x260407f892b178e) (w 0x1a744c6895b131e 0x26542df803b12fe 0x261402b80d30152 0x12a43158e3c8153))))) (q (q (q (q (w 0x256c351908c81ff 0x1cec3b741218aea 0x256c6e387810586 0x4b431d84cb01a6) (w 0x48401984f709ea 0x3c6c318852d1456 0x11346f580ff2206 0x15c05485751dee)) (q (w 0x3c6c66b869d00da 0x1b434e80ff2206 0x3c32090c0a90aea 0x449460d88e9071e) (w 0x1994730812d12fa 0x14b42ba803b12fe 0x440a0decdeb0b5e 0x6f40e6c5a50c66))) (q (q (w 0x37ac03680d3132a 0x4844cb80570152 0xe46ea8dc68243 0x4b40ab88490066) (w 0x7343328f331546 0x18ec34e81211256 0x3bdc226806d01a6 0xce02b80a91bd6)) (q (w 0x3a344958a5112f9 0x180c4c389971c9e 0x34e50d89968153 0x2a92090c32911d1) (w 0x1edc4be41bd9a9e 0xe8431b8c31132e 0x64472787b2839b 0x3c3214dc1ff1256)))) (q (q (q (w 0x6f4495838f0b06 0x2a945cd851f0ec2 0x23a434e898d08de 0x2454821892a857b) (w 0x25fc15e820103fe 0x160c85a42c38076 0x8040ff89151256 0x25fc16183a1037a)) (q (w 0x1a744c6846f0076 0x2454371892a8587 0x6f4424820103fe 0x13ec30183a1039a) (w 0x2a40bf41cd89da 0x24ac31b85830dc6 0x7b410081ff122a 0x11bc16181cd057a))) (q (q (w 0x440c2fe84fb09da 0x25fc4ca85af0b4a 0x15c036863b0076 0x1a744c68033130e) (w 0x25b40c241cd8c06 0x7fc49585831cfe 0xec4bf895b03da 0x19ec12d42c391d2)) (q (w 0xfc53885510e3e 0x96e474858321ee 0x1740eb81d900c1 0xef471781c90bf6) (w 0x2f8c470897d04f2 0x1a744c6895b040e 0x24ac301803b12fe 0x229c27f85c71282)))))) (q (q (q (q (q (w 0x28b406788551076 0x18c7e18bf31126 0x28942af893d10de 0x11bc79d85c31506) (w 0x24ac3b08ec3057a 0x260447482c304b6 0x180c34e898d131e 0x294c86d8a2480bb)) (q (w 0x7fc407817080c3 0x1ec4235849c819f 0x4c460a80cf01e2 0x149c0de85c300c2) (w 0x75e1d0846f03fe 0x18bc5169007132d 0x440c45388ad09d2 0x136c28088ef0136))) (q (q (w 0x109c3e2886f0596 0x8cc0358fc32146 0x4c40eb806902ce 0x6f460a85c300c2) (w 0x24ac23781ff0a4e 0x26344c789810b06 0x25fc1d086030d3a 0x994213409b8076)) (q (w 0x427c07880cf0466 0x16cc2e18ad5093a 0x1c9c87183e507d6 0x260431b899705ca) (w 0xe8434e898d131e 0xec4bf81ff09b6 0x170c21f806082cf 0x294c72e80e101e2)))) (q (q (q (w 0x26040ff81671d86 0x180c34e898d131e 0x59e01d897f0742 0x91c39586631ed9) (w 0xc7419f82a115aa 0x12743e888030202 0x2d8c51d897c8467 0x8cc00d80271092)) (q (w 0x1a744c6898f1302 0x24ac01d897f0742 0x2fac21483408467 0x109c165823304cb) (w 0x222c42a87bb0842 0x156c2e385c31126 0x263c4c08ec31cba 0x8ce01d897f0742))) (q (q (w 0x108421382cb04c9 0x9948a3882684cb 0x1a744c6898f1302 0x180c4c3803b12fe) (w 0x212a132c54b0a3e 0x147c34e898d228e 0x16cc5cc42798a96 0x9e413243298e52)) (q (w 0x25fc1d08329130e 0x12da132c6030076 0x180c13285c31052 0x99601d897f0742) (w 0x1a744c685c315dd 0x2aac31b833484f3 0x6c4248a3b12fa 0x21bc57887d10202))))) (q (q (q (q (w 0x9940658279093a 0x263c4c082330652 0x25fc1d085370c06 0x24ac26d871f0076) (w 0x152c28f853102ce 0x2a487a4233930e 0x250448a8637186a 0x8cc0f681f90402)) (q (w 0x13ec27681671256 0x147c29785312206 0x17404d85510a96 0x25fc4ca895b039a) (w 0x261c02b806d0076 0xff4742405d8066 0x1a744c6803b12fe 0x1b44ca805d130a))) (q (q (w 0x286202ec033130e 0x25f204dcb9b08ee 0x1dd41f084131556 0x136c43787810dd2) (w 0x263c4c084cd2206 0x170c2d9803b12fe 0x171c4a085bf130a 0x59e8318b3a8153)) (q (w 0x28e450687152239 0x212c4268a2d15f2 0x69c71b8e8c839b 0x245410380a50a26) (w 0x73421382ef05e6 0x136c41290af053e 0x16cc4ad898f1302 0x1c9c2e389410b86)))) (q (q (q (w 0x263401d897f02ce 0x4b45d141cd8d3a 0x24ac0eb806117e6 0x440c62f81950b06) (w 0x59c1f08335039a 0x26040548997185a 0x16cc01d897f131e 0x26142e389410b86)) (q (w 0x1a744c6846f0b7e 0x2f8c5f94061930e 0x30b45288a2512fa 0x11bc01d897f132e) (w 0x24ac4c3869d131a 0x81c6828cb08153 0x2a0c0318bf309fe 0x59e237895b144a))) (q (q (w 0x22c2778e8d009d 0xde405e80c5010a 0x108421383e105de 0x3f0c7fc889310aa) (w 0x26344ad898100c6 0x29401d897f0d3a 0x1a744c6846f0662 0x3f24089897c809f)) (q (w 0x26544ad89151812 0x17402b803b12fe 0x13a0e6c033130e 0x59c31e81cd040e) (w 0x21bc05484cd2206 0x96c49587611e76 0x263c4c0806111d2 0x174036869d131a)))))))) (q (q (q (q (q (q (q (w 0x16bc02b8033130e 0x171c4a085c30b66 0x13e4ca85bf130a 0xb1c32a8c170399) (w 0x1d840548f3b15aa 0xe54474825b1256 0x13c1c783a1074a 0x25fc4ad898f1302)) (q (w 0x15c01989870076 0x25042e185b30b5e 0x26542df89850b8e 0x18662080bc809f) (w 0x440c80580391d7d 0x154462f88490bf6 0xccc2c1893b216a 0x7fc16189151256))) (q (q (w 0x250402781ed0402 0x16bc2df85c7130a 0x174036803b12fe 0x182027c99500ae) (w 0xccc424900b0072 0xb0c49d85510bf6 0x1742c190b503da 0x7fc49581f91282)) (q (w 0xec4bf8201122a 0x39dc05e406180ae 0x22c0dd82b51596 0x21240398dd48153) (w 0x22c05481c50322 0x7e44a090b50c76 0x160c02e80a500c2 0x7b40ff892b00ae)))) (q (q (q (w 0xec4bf8201122a 0x1bc418082ec80c3 0x1844cd9027053a 0x256c1d087b7132e) (w 0x9f44be80a5009e 0xcc4c3805d216a 0x25c40fc8941132a 0x7fc49580570b06)) (q (w 0x25fc100891503da 0x393a030c69d0076 0x184474817f1cce 0x24540f680570b06) (w 0x25fc0ff892b0402 0x410c42440618076 0x80448a81ff1256 0x1b8a054c03b12fe))) (q (q (w 0x17dc49d80a90a26 0x17431d80a500c2 0x24540fc894100ae 0x25fc0ff892b0402) (w 0xb7405e40618076 0xc344cb40a983ce 0xa744be837f0346 0xec4bf895b1362)) (q (w 0x1ddc37e903c817b 0x1ae4717881e82cf 0xf84209841f12fa 0x1d2c616870f02ce) (w 0x22a447e86431ace 0x2f44586884d1066 0x31c22684ff225a 0xa7c15c82b50082))))) (q (q (q (q (w 0x23a425280e9017a 0xe3c05480a3077a 0x2140e381c50b52 0x26344ad801b00e6) (w 0x245401d897f0d3a 0x261c2908941032a 0x312435f90248153 0x119433f898b16f2)) (q (w 0x38cc04581c50582 0x1ae41d084a51336 0x96418b871d065e 0xa6c06d897d11d2) (w 0x28c2d38849032e 0x292c0f182e7013e 0x261429080a91c9e 0x26344ad898f1302))) (q (q (w 0x80448a81ed0d3a 0x440c0ca81ff1256 0xec4bf81f91282 0x160c62f40a9930e) (w 0x18488180a9017b 0x7e40ff89411256 0x1b401d897f132a 0x13c02e803300ae)) (q (w 0x262c878885880c3 0x1824351846f0d42 0x25fc4c7898105c6 0x164434e898d0076) (w 0xa47d540a9930a 0x44b452c8bff200a 0x22a44538a9d145a 0xf3c88040db8a42)))) (q (q (q (w 0xce43c088e91c3e 0x1a846ca8915204a 0x449c4ad898f1302 0x265c2908aa5033e) (w 0x1a744c6846f111a 0x292a0b3c03b12fe 0x36c4be84130296 0x2a944cb873902ce)) (q (w 0x263c4c0846f111a 0x1a744c6803b12fe 0x2f44c28521032a 0x81c88040bd930e) (w 0x2a43c089151a26 0x265c2668985178e 0xec4bf895b027a 0x6540cf869d131a))) (q (q (w 0x2a64c380bd1256 0x333461687390eed 0x1d8463e8e5d081e 0x148414b8bc7064a) (w 0x261c495803b12b6 0x59c62f898482cf 0x2a605e80a912fa 0x30b415e83a105c9)) (q (w 0xec4bf84cd0bbe 0x24ac0548589130e 0x2a631d9103017a 0x24ac5e387610881) (w 0x261c34e898d0076 0x23a46828708817b 0x1a8419c84ff122a 0x2edc06d90250c9a)))))) (q (q (q (q (q (w 0x25f4392902105c6 0x3c0c16a876f1336 0x263c4c086e90f02 0x263401d897f12b6) (w 0x67c89385210d3a 0x191c85888a881b7 0x265c61687270316 0x14dc2fb80bd01b6)) (q (w 0x1a744c6898f1302 0x261c31d803b12fe 0x17402780610152 0x265403680570066) (w 0x11bc1d081bc817b 0x263401d897f057a 0x393a06dc9850d3a 0x23a40c2817f19e6))) (q (q (w 0x3b1435f86ee82cf 0x28e43da8bcb221e 0x22cc45488551076 0x263c283818b8c9a) (w 0xe8467a897d02c6 0x160c0b3803b12fe 0x3c0a0cbc985224e 0x7361f081bd8f02)) (q (w 0x30b40cb90251556 0x25fc4c7898101b6 0x33d44be89870076 0x2614893858302ce) (w 0x73459540db833e 0x25fc1d08a1b132e 0x2f406d892b0076 0x15c02e806d0152)))) (q (q (q (w 0x26540278033130e 0x104c0de416780c2 0x286c4cb816712fa 0x2a401d897f0742) (w 0x174027806100da 0xcc4c3899500ae 0xaec1038dae82cf 0x11c1a889150566)) (q (w 0xf844cd897d0e36 0x6f4089876f1a26 0x263c4c086e90f02 0x11e01d897f12b6) (w 0x1d840238c2d0135 0x36c495816711d2 0x25fc4c080a9017a 0x1a744c6806d0076))) (q (q (w 0x15c019898700ba 0x11e030804f132a 0x6f43b783e11e21 0x3a0461686e90f02) (w 0x26e4c3803b12fe 0x11bc6ab8c191095 0x44c3b9897d07c2 0x26344ad87390f02)) (q (w 0x34c01d897f0d3a 0x261c3b0809b2206 0xf8437383348137 0x355a054c03b12fe) (w 0x265c61680a91202 0x2362054c03b12fe 0x2f4c5e888c70a4e 0x261423790f10d66))))) (q (q (q (q (w 0x1e043518f751316 0x26c49580a90eba 0x1a744c6898111d2 0x28c44b4409b930e) (w 0x212c387872b1556 0x355c5ca897d053e 0x6dc1f084131336 0x26344ad898f0f02)) (q (w 0x34c01d897f0d3a 0x415c4a089870136 0x1740278061008e 0x265403680570066) (w 0x1c3c5cb40478076 0x13e1cf8b9503f2 0x15e2c081190bc5 0xf2a02ec4132079))) (q (q (w 0x3b45f540618f2a 0x23fc5d6406d83e2 0x1fe40d9409b910e 0x23a2054c5cd0136) (w 0x92447440bd879e 0x36e1a588e881a7 0x23a2089c34f11d1 0xedc474416784a6)) (q (w 0x6de1e188e8832f 0x23a208dc11b11d1 0xd4c47441bd86a2 0x75e50a88e8839b) (w 0x23a2092c3330249 0x42c474411d823a 0x41e08388e88217 0x23a2087c10f11d1)))) (q (q (q (w 0x48c4744117822e 0x79e12788e88247 0x23a2119c32511d1 0xccc1ec4249864e) (w 0x94e19983d6849f 0x23a212cc3d311d1 0x2eec474425b87a2 0x9e61fd88e884cb)) (q (w 0x23a213ec3bd11d1 0x33f4474429796ca 0xace66f88e88537 0x23a215accb911d1) (w 0x32f447442b999f6 0xaf65f288e88577 0x23a2160cc4511d1 0x321447442c396b6))) (q (q (w 0xb8617088e885ab 0xf72171cccb11d1 0x345c47442e58666 0xc0668488e885db) (w 0x23a2186cdb511d1 0x20fc47443259bb6 0xcbe6f788e8864f 0x23a2004c00911d1)) (q (w 0x35ec47443319afa 0xd2e48d88e88673 0x23a21a7cceb11d1 0x37c447443519b5a) (w 0x95612a88e886a7 0x23a21bfcee711d1 0x3e9447443b79ea6 0xf0e57388e8877b))))))) (q (q (q (q (q (q (w 0x23a21e5cb6911d1 0x4024474417582ea 0xf463ac88e8879f 0x23a2095c3330255) (w 0x40ac47443d39226 0xf6666888e887af 0x23a21eecad711d1 0x450447443fb9162)) (q (w 0x10fe32a88e88853 0x23a2220c87911d1 0x43cc474444f95b6 0xe361c688e888af) (w 0x23a2232c93f11d1 0x19f4474446b90ea 0x11de49688e888e7 0x23a223ecdbd11d1))) (q (q (w 0x325c47444a395be 0x132619988a4896f 0x23a2265cf0511d1 0x3e2447444e9a0de) (w 0x13be1998c3e89db 0x3e6a278cadd11d1 0x32d447444f78666 0x13ee19989a489f3)) (q (w 0x23a2285c70311d1 0xccc7c845499786 0x156e82888e88667 0x23a22b0cd9d11d1) (w 0x33cc474456d9232 0x162686888e88b07 0x23a22d2c67911d1 0x43b447445a79bc6)))) (q (q (q (w 0x178e85f88e88b53 0x23a22fbcb5911d1 0x258c474403f807e 0x18c669588e88bf7) (w 0x842a0871517cd 0x146406346378046 0x277434e89d88cab 0x4ae0958e7e8cb7)) (q (w 0x1d8c50b84e70ba1 0x1ac7de44e78e4e 0x19963938b2e8ba3 0x196e32d807f13c9) (w 0x92639d82490e41 0x259233ccfe91749 0x192459a467b8b02 0x37c3c746498b8e))) (q (q (w 0x19fe3868b068cfb 0x1b4e57c8a391e51 0x10841f0878718ed 0x7c407686d3109a) (w 0x27b43938a090e4a 0x1eec47f874f0b8e 0x1b8e1cf870f14c2 0x10aa373c5cf2019)) (q (w 0xa9c6f0442b8416 0x29bc79e842c8ddf 0x1fc2ed442da06e 0x1bf61d68cc68de3) (w 0xa4c4928d0b1a71 0x12fe28d84be8e07 0x1cee57c8a9d1b89 0x6140a8811713a1))))) (q (q (q (q (w 0x1bb61e786ed0306 0x114c51086771531 0x44408284a08cef 0x3c7c3878fe28e9f) (w 0x130c362470f87d2 0x1b161d0874b1c8a 0x2b523a9cde51b51 0x1b845e647599b16)) (q (w 0x261a243c795090e 0x42ea370c9e90d52 0x9ac25247619196 0x1dae35489e884d7) (w 0x3e82135c5bf04d5 0x22fc88f476fa16e 0x1d863b088368f1f 0x420a090c121112d))) (q (q (w 0x85c25b47b38f4e 0xeb42e387b4896f 0x6ac01283468f6f 0x2aca0d5ca6d15f2) (w 0x1f1652e8a2d0c16 0x26243e8c0471325 0x3c5c6c183fc9007 0xff62098e0b1326)) (q (w 0x1b943c3912f0ee5 0x1f444c486290826 0x1e1c77843fd87fa 0x12602487b08dcb) (w 0x1932407cd27214d 0x17c470b48298a0e 0x264c2ba8e6e907b 0x1a4c0e78188907f)))) (q (q (q (w 0x265c3108783196e 0x264c41f80331312 0x306c817897c8313 0x6244ca897f03e2) (w 0x179c82b89410b5e 0xcc4c4895b16a6 0x335c41f89930076 0x264c2ba852d0ad6)) (q (w 0x20fc01989890c46 0x15fc7bd40339326 0x1a8c00b41899326 0xcc4c98047130e) (w 0x264a019c1891312 0x146c32e41898d46 0x15d6223897e8ad7 0xba63be862105d1))) (q (q (w 0x16b22bfc0f506e5 0x12a299c7390a66 0x1864241404b81ea 0x18662bc85ad98e2) (w 0x186232ecfe10de1 0x44a230cc69d0952 0x10c8254693873e 0x14d40ac85708efb)) (q (w 0xfbc12f8b6e907f 0x21661f08d5e9093 0x191c42686031aae 0x3ec1cf8f8b0e76) (w 0x25fc019898503f2 0xfa46ab4447888e 0x2f5a43ccf1910eb 0x1bc225ac545096a)))))) (q (q (q (q (q (w 0xe8437d41a38346 0x19bc5e546fb89be 0x16fc1d0910f1f46 0x1dc41e0466f9472) (w 0x23e41e08daa8ee3 0x256c3c080471e0e 0x365476f47819326 0x7fc7208ba9112f)) (q (w 0x1cfc3ad892b0b5e 0x43c44c0898f04b2 0x1f443c68033130a 0x2634331803b12fe) (w 0x6244c589930d3a 0x2a9c58688b9118a 0x3d44e148a59182 0x19d44608b0d1b0a))) (q (q (w 0x262c34e898d0cc6 0x22c601989850312 0xc946ca909512f9 0x229449586cf03fe) (w 0x346445882590e7e 0x23145868aa714fe 0x230c45c88c10fca 0x43c44c0898f0cea)) (q (w 0x1f443c68033130a 0x262c331803b12fe 0x264c34e898d0312 0x33246ca849c864b) (w 0x230c46087e5154e 0x6f406e8ac28ceb 0x354c2d7871b0a0e 0x1af4156875b0eaa)))) (q (q (q (w 0x7fc68886751c06 0x24ac26d897d066a 0x1cfc1e5910304ca 0x26044c7832f04b2) (w 0x1d04019898521e2 0xec4bf87d10f1a 0x1a744c681891316 0x8fc3c089971326)) (q (w 0x34746ca8d52837b 0x7fc45488c71c5a 0xcc4c289810552 0x270c0c4898b0cc6) (w 0xec4bf878d0e82 0xcbe4cb869d131a 0x3d40ff88970a81 0x2c34553873f1256))) (q (q (w 0x380c45c88c1118a 0x6f41218241065e 0x43c44c0898f064a 0x1f443c68033130a) (w 0x262c331803b12fe 0x264c34e898d0312 0xaa44e142438f02 0x2184510911f037a)) (q (w 0x1a743c6898d0486 0x43c44c287d11326 0x6f60c4898b0066 0x188c105842b00b5) (w 0x26242bc86190f32 0x151202dc993037a 0x3f0c87541bd8e8a 0x14f42488a7f01c6))))) (q (q (q (q (w 0x2a7443288cb219e 0x1484378888b111e 0x280a121c46f0cc6 0x41a424e880b1cbe) (w 0x265c393860f0c22 0x40147fb897d1a0e 0x24ac1218ec90ab2 0x263c8788f7d08de)) (q (w 0x198c29086f11302 0x26144c9869d131a 0x262c02d89870066 0x16c70588030312) (w 0x7c4383405b8066 0x1bc42e6852101de 0x39640b989968487 0x6244c582431256))) (q (q (w 0x200c4c991050a42 0x261437885cd00fe 0x5ce02d89410066 0xcc4c28f7d077d) (w 0xff44cb424380b6 0x5cc4be824318f6 0x154c88288031326 0x2614378852100fe)) (q (w 0x15d402d89410066 0x5cc630898682e7 0x1cfc1df42438f32 0x261c02d8033130a) (w 0x111c4e642a982e6 0xab46a98d1b132e 0x22fc4548e031f8a 0x2b0c4418a9d0a0e)))) (q (q (q (w 0x1e345e982a9174e 0x11c2e081f90e82 0x256c87882431312 0x250401989851302) (w 0x25fc0b9898700b6 0x1a744c686630076 0xce4c981891316 0x1794439403b85ee)) (q (w 0x189c0934047842e 0x49e74d89e880b7 0x259c0b9c66d0065 0x5ca023c04710ee) (w 0x626725817392ea 0x17ac7724047808e 0x25d43cb81a91b06 0xd043af88268353))) (q (q (w 0x10dc619838f07be 0x282453a83f90a8e 0x27ec04c846f0352 0x4dc354887712ea) (w 0xc643cb84190c76 0x2d0c03080330622 0x1b84562804700fe 0x11c6fa8938808f)) (q (w 0x21da023c6e100fe 0x11c11486a904fe 0x27ca023c1890066 0x257428541a98eca) (w 0x79c0e64047808e 0x90e3548876842f 0x1d5c38c837f1271 0x9fe35482430bca))))))))) (q (q (q (q (q (q (q (q (w 0x36ec0218d611aed 0xf5c06e89d117de 0xac22683310b52 0x1c4c3398671047e) (w 0x1c647708d1506ba 0x254c0f88a010eae 0x19c6bf402b87a2 0x5bc7a68b6d1a92)) (q (w 0x1f8c425890d21f6 0x3b8441c8a311076 0xaa60f883e9026e 0x43ec7a88d351afd) (w 0x1f9452e8f4d16da 0x3b8446188b910aa 0x4dc1f4836103e2 0x254c1f482a90056))) (q (q (w 0x28044de89f51412 0x1d5c39283d1026e 0x3adc56086bd13d2 0x9fc35480470bca) (w 0xae3c986a910ee 0x25e44ba84771411 0x3d341f482430bca 0xaa630d869a84ff)) (q (w 0xbde4ba85e508ed 0x1c3c69186110a55 0xbdc50483e917da 0x25e44ba82c3058e) (w 0x28c40f88137071e 0x34c446f8243145a 0x213c20b87df21f6 0x3b840f8827f1096)))) (q (q (q (w 0x25e47c0427f871e 0x9fc15442f792a6 0xae015825905ee 0x26d413fc9791379) (w 0xae023807f0056 0x420403485cb1dbd 0x2e8458681711392 0x22e446087e5118a)) (q (w 0x3bc22986631186 0xae015876a80ff 0xfc27689290891 0xfe2f2858106fe) (w 0x4401f8e5510ed 0x9fc4db402b8056 0x4dc7358952807f 0x22dc49c8515193a))) (q (q (w 0x2b144fd89030cc2 0x9fe2f287931146 0x1e4c6c185eb2211 0x2494301856a8553) (w 0x1f6c5bd8b250abe 0xfa47b08c191072 0x1e4c1b182a91412 0x4dc735846f12a6)) (q (w 0x1604562893913f6 0x17944bc897504fe 0x11c01f802b0ed6 0x1c22015c0330486) (w 0x3c54019403f8d9a 0x5a13fc9250487 0x1e3c441401780f2 0x2dba154cba708a6))))) (q (q (q (q (w 0xfbc5188a5d14ce 0xc9606686f085ef 0xcc03a806f13a1 0xcc608f868a865f) (w 0xca19ac47d0065 0x1aa4019424d849a 0xefe352803286ff 0xca1e5c7291dc5)) (q (w 0x7c024427184e2 0x1ada00fc495091a 0x2552024c12f0266 0x19321e8c27513be) (w 0x8a47f743d783ee 0x1e401943fd8af6 0x16ec35c823480f3 0x2e141e5886f0cd6))) (q (q (w 0x42c47a58b631c8a 0xe843938af91472 0x3a407e83190a42 0x142405a848e846b) (w 0x1fec437843d0406 0x2aec6ae860f0aae 0x108420f8f5f2236 0x20cc430888b120a)) (q (w 0x3f40748235109a 0x1c9c62885210742 0x1f2205acb4d019a 0x42042a08e451ffe) (w 0x2c3442688ff11a2 0x20b457c87bb1026 0x129476585b70b92 0xe843938b4d016a)))) (q (q (q (w 0x1c5460340b58a42 0x8d60268b1a8407 0x23740348cb32025 0x1f8c553817102d6) (w 0x116422d8fbe8797 0x3d447b44179b76 0x116e1068516888f 0xca23bc11703b5)) (q (w 0x1e1439f41e783ce 0x85e10b803288fb 0x1b8423b857d13d9 0x11dc1fe803288ef) (w 0x31b21fec6e1022e 0x11de2bd8229079e 0xf3a276c0d30065 0x15f439f85e3085e))) (q (q (w 0xff423b889513da 0x1c401943fd8dc2 0x544217c18300e3 0x14262be8477841e) (w 0x27b2139c2730065 0x14261fe86e10a12 0x1424114857b085d 0xff637083fd02a2)) (q (w 0x1692284c20f20b9 0xd341c6450b8f2a 0x3514435438d8022 0x27ec6698b171c06) (w 0x231452e88bf11fa 0x220c586869f04ba 0x5e45d3828510fa 0xa7c06981cd01ba)))))) (q (q (q (q (q (w 0x3b842188eaf07c2 0x5d44ee85c112ea 0x14341eb41798c76 0x2e9c06e8f15124a) (w 0x1d2c45488fb1382 0x114c0bc838f17a2 0x5d44ee87270b82 0x53410786ed0c76)) (q (w 0x25d425185da82f3 0x254c35289f502f2 0xc443548a09071a 0xb820bcc3fd0dc2) (w 0x1434561438d82a6 0x5444e843fd88a6 0x5e40194151828e 0xa16142803282f3))) (q (q (w 0x85a251c20f191d 0x25d42514217822e 0x5e6370817908fa 0x375c31c826d03d1) (w 0xf140bc85530cf2 0x25d45d280a3032e 0x7dc50d447d841e 0x171c504838f02f2)) (q (w 0x430c50383c512a6 0x11f427f8b5e8a2f 0x1c9c2e38517124a 0x6dc503895307f2) (w 0x25d41c790c3078a 0x28240bc860b0c76 0x34c1888eae88fb 0x145e01981cd046e)))) (q (q (q (w 0x65c0db8975158d 0x145c019879f15f6 0x2e9417f8ae48a83 0xbfe1bf851712ea) (w 0x169a23ec47d13d9 0x6dc23e801107f2 0x83c17f85410a2e 0x1d743cd847c85ff)) (q (w 0x11f628b82ff0a82 0x278228bca01005d 0x5d43c48a05005e 0xcc17f854102f2) (w 0xfec019417588fa 0xfee22b803285ff 0x142a22bc011096d 0x2b440ba447d841e))) (q (q (w 0x11f6008847c896f 0x7dc2d383e11a1d 0x176c1e8834b041e 0xd34305879b08fa) (w 0x115c4eb899d0022 0x5d408d84b702f2 0x396c0bb83fa83ef 0x12dc0fb89e1167a)) (q (w 0x440ba811b0832 0x1bc413a888483ef 0x169c14d83f884eb 0xa6e3cd8011041e) (w 0x282213ac46f04e9 0xd3406e82750946 0x7dc00881750236 0xa6c4f6829b02f2))))) (q (q (q (q (w 0x145c019429b88ae 0x40e20fbc1f702f2 0x276406689ad0466 0x154c08d865b0bb6) (w 0x115c4f5817902ea 0x3360fb869d0536 0x228467183d71245 0x26a44ff872302ee)) (q (w 0x22a422b89eb019a 0x176c2e68c59153a 0x4432d89d9129e 0x46c14d81f70d3a) (w 0x154c0ba80dd069a 0xca066c41902f2 0x447e041759df2 0x5e608a867a82ef))) (q (q (w 0x4a0fbccbb1145 0x992009c5ef0bba 0xc2c16240d381a6 0x171c0f98b608537) (w 0xd2e0138dc28617 0x9f21e8cbfb14a9 0x8cc2ca836704d2 0xfee52e84e687af)) (q (w 0x10fc04280311d15 0x55414b82bd10f6 0xd3c12b83670852 0x243c49384130466) (w 0x7b40fc82010572 0xf4c019434f8022 0x3c041a4907287a7 0x24dc11989390f06)))) (q (q (q (w 0xa3474e447d8826 0x24e2146c23305b2 0x24cc23e89311c9a 0x95c1a7893502be) (w 0x2a6a1a7c2b90826 0xf5c0eb447d8466 0x253481484131312 0x9a4069843e83af)) (q (w 0x8cc1eb859506ce 0xa32069c0330826 0x254420c89490692 0x55400c83d31296) (w 0x104c2d5815f02b6 0x7c423e81d701a6 0xcd2069c34f03fe 0x62069c0d30826))) (q (q (w 0xdaa00cc89503f2 0x75e0a5823300a6 0xca146c5211341 0x249419ac09f15d6) (w 0x75c1d8895303ea 0x2b8413b8ebd0902 0x75e0a580110466 0x129c2568f7d116d)) (q (w 0x4408b81070942 0x254c0fa827e8693 0x75c1a48f850b0a 0x52c13c41d78296) (w 0x25320ebc1d7069a 0x119415b891f03ea 0x5ec039803105c2 0x75c00881ed022e))))))) (q (q (q (q (q (q (w 0xd3413c40738296 0x7d4121891e84ff 0x75c0a5827f129a 0x278c14685da8487) (w 0xca146c9d71fae 0x6414683499f8e 0x90c06e811b020e 0x8cc4f8827f129a)) (q (w 0x1cc0a581d701a6 0x15f413a894a8487 0x9dc73c894f12a6 0x267415b89570032) (w 0x3741a6811b020e 0x52c0eb80d30466 0x90c13c81f900e6 0x1e40bd40198296))) (q (q (w 0x75e119834880e7 0x712121cb0b0065 0x71604282b503a6 0x247a029c053193d) (w 0x24d20e9c90f03fe 0x339213ac1fb0402 0x22c44a826515ee 0x102408e810b04fa)) (q (w 0x9e41b582e1226e 0x9de119896b04ae 0x1d446728d2904c9 0x10a413e82550116) (w 0xdac1709137023a 0x7fc008825704f2 0x67c0f6823304ee 0x95600c827503a6)))) (q (q (q (w 0x9f40188e8b06cd 0x3fd40898085226e 0x10a443d8031857a 0x9de0cf82330022) (w 0x25ac814811d0061 0x56c0aa827703fe 0x8cc13a81d304aa 0x12fa018c01903da)) (q (w 0x28c0ad826905b6 0x74e119840f06ce 0x3a720e2c11d0389 0x1aa4390886d070e) (w 0x1284253844b0d3a 0x7148be84ad0892 0x57c119833904fa 0x37da0e2c15502b6))) (q (q (w 0x70c3548e9d00f6 0x45ec28d869d04ca 0x714005823712ea 0x7b4119815b03a6) (w 0x1ee018801901a6 0x10a443d856d0065 0x67c00c815b02aa 0x31744448e3a81a7)) (q (w 0xa5c490823f0f32 0x2264491811d05c6 0x56c0aa869d123a 0x34c0fd892502be) (w 0xc4119812d00f6 0x34e137803280f7 0xdac08e810b1132 0x1ec11981fb04f2))))) (q (q (q (q (w 0xdac06984288387 0x6411981c304f2 0x14a0e1c07b033e 0x1aa4351827b006e) (w 0xb8413e82650a36 0x8cc34e823906d6 0x70c03d803103da 0xcdc0468c9e806f)) (q (w 0x30ac89b81a7208a 0x14e28d8975013e 0x9f40b3844f13a1 0x14c12b840f226e) (w 0x1ec0e1803712ea 0x24e2018c1ed0062 0xdaa01bc95303e2 0x3d1c019405381a6))) (q (q (w 0x70e276826480f7 0x64018837f006d 0xc610c8e888033 0x27420e2c7871ea9) (w 0x4422241d386fe 0x8de2c9832883e3 0x38b432686071945 0x17442868e492132)) (q (w 0x22da12ac66303fa 0x18cc798426f86fe 0x9de62d86f084eb 0x189213dc88d0de1) (w 0x3fb4378427f8f0e 0x3608f800c851b 0x16a11dc5190475 0x3144378405b842a)))) (q (q (q (w 0xad66fc86f0852f 0x32aa15bcfaf0de1 0x8e47a742db8a6a 0x2e0058dd68473) (w 0x31a2170c6ad1371 0x1abc5a442e38dba 0xd263568db08653 0x1bc21a7d0c91cd1)) (q (w 0xe843694387969a 0x6ae07b81aa8763 0x6021e9ce870de1 0x1c9c60541818c16) (w 0x10a610987ce87af 0x18da222c2131df9 0x1484402444981e6 0x1bc439386fd11fa))) (q (q (w 0x380c3a18f788897 0xcc017866301aa 0x447c54486690352 0x1484802888b1442) (w 0xca017c4530de2 0xc1401940d58606 0xc0e18380328353 0xca125c24b0065)) (q (w 0xc440194305861e 0xc3e1898032860f 0xca17dc2fb0065 0x1dc01942f985f2) (w 0x1d603a803280ef 0xca037c06f0065 0x9a401942818502 0xce141803284d3)))))) (q (q (q (q (q (w 0xa141c0ef220d 0xe841c54003825e 0xc4e11984e88623 0x114c70181bd2121) (w 0x6f65108a9d01ea 0xdb21c5c3a11835 0xc5c587447d84e2 0x10c413483b88903)) (q (w 0x57c1ff8b2906da 0xc1c21c44a186aa 0x7ec25589a28947 0x170c3618b86894f) (w 0x1ebc24e85d30a0e 0x3844188f3b0f62 0x88466d44ad81e2 0xd0a25bc085061e))) (q (q (w 0x12fe078816d0042 0x21c0d48075018d 0x142e06981d289d3 0x330a28bc30f0ca9) (w 0x24e44a9803701da 0x122c2cb45418742 0x11400287eb031e 0x38d476e400581a2)) (q (w 0x21344278a9d0fbe 0x1fac0c783770842 0x167426f84bb1046 0x170407786470c9a) (w 0xa940228f968917 0x109c0b883770596 0x12c442a87e50842 0x1704077848b1166)))) (q (q (q (w 0x273c50089bd01a2 0x19142828082854b 0x1e9c0028de70512 0x2c3476e8b830982) (w 0x1ea451487bf105a 0x5c40228b1b0d6e 0x3d480c873b0fba 0x29dc514400581a2)) (q (w 0x1140028b1b0366 0x3d439d87dd02e2 0x1c54556400581a2 0x84011801d067a) (w 0x27045458b46803b 0x7400281af0fea 0x3d439d87dd02e2 0x2dc3068768800b))) (q (q (w 0x2a2c5b786f505a6 0x1fd45188a5d1382 0x761f780f50fe2 0xea44e089c9045d) (w 0x379c36f87688047 0x2de76e84c10d76 0x984165cac513f5 0x2dc443883b16de)) (q (w 0xfbc3d48023120e 0x2da011c7af1756 0x209c4168a5d161a 0xcf40118342867b) (w 0x1ea43d78bab07de 0x243405b402381ea 0x2de419883b153a 0x25bc3c88c6312c1))))) (q (q (q (q (w 0x8c34e89fd1376 0xe3c05b8b6f04c2 0xfbc18c83ad073e 0x5c41cb83a91022) (w 0xb4c3b4402381ea 0x21f441d8a5d16de 0x12642ce86bb110e 0x8c0d6818f0936)) (q (w 0xfbc3f480f5003a 0x761cb83a91022 0x379c04180b10c89 0x12ec32640238f82) (w 0x1fe445481ad0046 0xdec29f8887153a 0x3d40b8801d0e1a 0x1da200ec7e90752))) (q (q (w 0x116438682d31bce 0x3b745c18b6f045e 0x2a745188a5d0686 0x743ee87db15f2) (w 0x12440887fd07de 0x4bc09983191966 0x761d4839701ea 0x3902011c59f031d)) (q (w 0x2c618c8ca71602 0x160f9801d0009 0x1c3452e88b31b15 0x1f6c3f283a91a96) (w 0x111c51b8c0708b2 0x2c40028ecf1b92 0x760f980ef0632 0x1934325860d1f99)))) (q (q (q (w 0x6b636d8a6a816f 0x8be18182fb0539 0x1c41408f6f03a5 0x1dec5e4428180ee) (w 0x1fac158828e867b 0x1c3429280230e9a 0xe9c63381af0366 0xf9c1f189cd140e)) (q (w 0x80c7ae8a0906ba 0x28e45368a0112ea 0x2be436a87db1462 0x1f7454e827713d2) (w 0x58c353803702d6 0x15e446b402392a6 0xa3e17e90148407 0x74a158c077201d))) (q (q (w 0xbf681a8183029e 0x2f121aec07103a5 0xdb41b583e10e3a 0x28b41388695025a) (w 0x4140e9437794ba 0x34c0b0836c86f7 0x14b41dd8e8e82c3 0xeee03c81828753)) (q (w 0x60c0bf8e7106f5 0x74a1bdcca502a6 0xc741a1448b8212 0x100421c449981c2) (w 0x53c0a281d28873 0x5240a181d2829f 0x17c422f85508287 0xea60a983a88293)))))))) (q (q (q (q (q (q (w 0x3a3a22fc1e70b11 0x3b34264449b9ce6 0x13260388a8e8983 0xbf226fc3a7210d) (w 0xc3c7b442fda07e 0x126e296849a8a0b 0xcac1b682690539 0x142a29fc8f10816)) (q (w 0x155e54d8a97065a 0x2d61f480b50de1 0x6440c980a703a5 0x27b2053c1e503d2) (w 0xe645de456b86fe 0xb8626182e08adb 0x22c2bac06f1c49 0x30c40d381d30352))) (q (q (w 0x1b7455a457d840e 0x13541a3458587d6 0x16267fc8fc289ab 0x29ac4d5868d09c5) (w 0x1c9c33186b50ec6 0x1b04120867289c7 0x164e1d586c11662 0x2752275c4eb1c11)) (q (w 0x163c2b74595860e 0x3a922cbc4831b6e 0x198c701911f14fe 0x169620081608b3f) (w 0x169e2f485d904dd 0x35022d4c61f125d 0x8bc38445bb9fe2 0x178e131904a8bb3)))) (q (q (q (w 0x17fa2f4c4eb0ad1 0x3c2c6ec45ff8a1e 0x1dd427a861b8c42 0x188429685730bf2) (w 0x10ee114843a8c4b 0x1bca31bc50f04dd 0xb9621b870905ca 0x32047698c9b04dd)) (q (w 0x8ae11590888c73 0x74a31cc5730c71 0x70a322c07100ee 0x37403941c384b6) (w 0x96e830849c80e7 0x7e074853b003d 0x15a2232c4ed08c9 0x1dd438c8f491c8e))) (q (q (w 0x1ffc46945698ee6 0xf5447c4247848e 0x91c362465595fa 0x196e3c38ae8848f) (w 0x1e1c372903d04dd 0x19c6052826e8cdb 0x634395831f06f9 0xbd440e87e7101a)) (q (w 0xdf6069841a831b 0x412220dc465087d 0x11960a981d30c8a 0x15d4214807503a5) (w 0x10c422281bb0372 0x2d120ddc21f060a 0x17842dd421f8436 0xcf4471826f0c56))))) (q (q (q (q (w 0x390a19ec77b1ab6 0x16fc54e8a39179e 0xd9416e8284888b 0x15ec0a98b1885bb) (w 0x16ee10d843086cb 0x81c04581a9018d 0x1e410c905c8353 0x1bc0ae90e68bc3)) (q (w 0xd92139c47f04e6 0x86470b43658c42 0x18ae0a9825688ff 0x426a33ac3991a85) (w 0x15dc1d4467980d6 0x17762ee826e8753 0x19ee6c18d5b1c36 0x1d40e3819103a5))) (q (q (w 0x3da42f8808d00de 0x2342ba468b861e 0x1a36198826f03a6 0x435c2414695840e) (w 0x3c0ce469ba0fe 0x41fc242848303d6 0xa241a490a0801f 0xa263c48438833b)) (q (w 0x18e465b81cf0c49 0x3a0e7cac50f0e 0x33fc1498f631f6a 0x2efc2b487310e72) (w 0x1e2420087750dd2 0x4640e9400f8022 0x54c23e83a88873 0x11f66088d868753)))) (q (q (q (w 0x14b42bb811b099d 0x124c234883e890b 0x1262267c0630c8a 0x1ecc3ff8fc322e2) (w 0x19c224860d1bce 0x12661ff81608893 0x5ea2b4c7950b29 0x19c4062459582a6)) (q (w 0xc3c312c2071ed2 0x83c243467180f2 0x144c137469d8022 0x1a7e1878f690c4a) (w 0x5841b4832d08c9 0x7240c8864482c3 0x119626785948393 0x8e2267c64502f5))) (q (q (w 0x35606a803b02be 0x121a11cc5911031 0x9a467344878022 0xe7489b8f868d47) (w 0x10c2352c011053e 0x387413746a9860e 0x3b5c0f086330372 0xf041ea840f0146)) (q (w 0x445b5820702be 0x30ac319899e8373 0x81c0af8513014a 0x3dfc3a741e18022) (w 0x9bc046851908fe 0x445b581e10372 0x6e42fa826e8373 0x44420dccb6b03c2)))))) (q (q (w 0x1a9456a431b8636 0x122434843d595f2 0x2b543f288c902e2 0x1d9c280890d120e) (w 0xe7435a8f65157e 0x11fe0ff831b128a 0x214045899b014d 0x28cc71740a78022)) (w 0x37947e691151992 0x7fc23f91290c1a 0xc642de85b101ea 0x48987d2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150187975286545047489690795712531),(2,11601851317854410268041595779109263598808813723652),(4,1026939476591665204),(5,7674683292164526555269),(6,8043753310768690602117),(7,9408839394920742002871),(8,163),(9,1139532216055480455),(10,2211045119104011747347490360803356),(11,76472970765273749857050711),(12,100609676443681),(14,11601851323299759027980819834982659822221411983385),(15,1012734087484126712123007344661),(17,614065410987097338156482240534),(21,1139536065151549495),(22,515044718533180521813973803150),(23,463926292795531286),(24,707149264204210309),(25,1351817),(27,1116978479695929377),(29,12953460911),(30,972885831676248197),(31,9445872507300859191472),(35,139103321989175),(36,14351864157159685283844),(37,93694924242954495960981525),(39,37782510824075525559132180),(41,100617260548231),(43,1013427027905290373),(45,1153045214430617745),(46,140754602909879),(47,126457663250599),(48,139102986444973),(54,96725429056282854917644313),(55,9731907719),(56,10268778631),(57,720660063086321685),(58,9731907717),(59,10268778629),(60,10268844169),(61,12752183431),(63,7241082702925541322189292259483673),(64,136349710737462),(72,15827698275141298602004),(75,66196547806157397262729348),(76,1139531664957227170),(77,15938549880221713530900),(78,1216014784571498502),(80,71938096854073946101915783),(83,77077212075463599038013581),(84,37782068079683264107937804),(85,8301967182757513920662),(86,549710667369788644338594611334),(88,250091696365692171649774985221),(90,2576128489249363464843607927070744),(91,8276094666464844360088008698380320),(94,103915459944500),(102,12953264180),(103,1393940871747516479141375800033539079272562696),(105,12282290311),(106,118210453495985),(107,136349105725449),(108,614065412278549587094468706369),(109,103366039732276),(127,1148544363515281623),(131,84122639949876),(133,86321663205428),(135,117107988783156),(137,97867541938228),(139,84122639835188),(141,117108257234996),(142,86321663090740),(144,7859020123015071555636),(145,117107988668468),(146,5756068780064155664437),(147,12618689956779578343446),(148,11843381705806361255968),(149,65289816399338940839026741),(158,38387195238940657437827097),(159,767606847874518221259964350482),(161,10268893316),(164,8449581680390233628820),(167,100615582834820),(168,1117010915356762244),(176,64986773391281031046439062),(179,95118292983860),(185,139104865755329),(186,140754602696857),(187,17181450397),(188,1013427025019642009),(192,1062190941012775680964485652501),(196,139103322169537),(197,766327097911185280972303819458503318666281551346935234584),(198,38091780363806244116718335602756987830740898168848),(203,106115557187636),(206,7707625164623922361790234163109941),(208,11363649242107861958661),(209,38386973832974677137874972),(210,11806335077677747380245),(211,67102135271651103778979985),(212,936843840786145416),(213,126032730542822310992363525),(214,13208440770560342483014),(218,8191210138977971642510),(219,106115557072948),(220,9335020875832769061009),(221,67102504287597371262648465),(222,126035128844769811512074265),(225,139100503253044),(226,9408852908468806017232),(228,66497856775238581711175817),(229,1950092727203307558),(230,103365100077108),(231,140202833797333),(233,9798992004),(234,66497967581805463070761108),(235,118209782014004),(237,972895729965277332),(240,968387731620339857),(243,11074052148),(248,108311694327940),(251,1139531116745236544),(257,1121520017039089871),(267,103364361756724),(271,7969862720892540354693),(274,19647332235236435579535368),(277,9445746381770603233425),(279,12483698850),(280,11438305440071300866067),(281,12282388532),(282,25994524856640257776566276),(283,14020088499305101885472),(284,14500127188533453094978),(285,923344037020311688),(286,34714098371530974360864533747380914579881737994286),(289,104465886994582),(290,1315079681447600132),(291,7707625171273383245992727798915076),(292,1148542163887808564),(293,11611185285),(294,15369347237),(295,1135012671898484789),(296,3800421130838347137049),(297,9298023808194401632309),(298,2194800037502550721997565832603822733147145170297651666961),(299,104465886789684),(300,139100905775156),(301,2150158270771006118245676865724462),(306,103366375276596),(307,15052948535398095282194),(308,12282355879),(309,2576175533993207837387167369699352),(310,136349710737540),(311,14631420108),(312,15503646887),(313,127008022601863),(314,118761685901447),(315,1531271707766267929),(316,100615381483572),(317,4685909891720541683777),(318,851275997957562420),(319,1148541614803247264),(320,100615582826633),(321,7140250064340820585500926894383129),(322,96768164659336),(324,1148524020133920928),(326,4685909891720541372436),(327,4462645154196358473610754666889351),(330,1139534415212847257),(331,549486988999696413),(332,18135842811238431282331656),(333,8707732500884695056524),(334,102266259734690),(338,337592011425073993232575864170766330421261),(340,3800484193329771479060),(343,32945590051500394952376348),(344,1013427027099984005),(345,1148524020133707828),(346,12986944728738264948768),(347,3579091736499086163988),(348,140200014716980),(349,968391031027605556),(350,97868145918004),(352,76169411045731338307141684),(353,1139514621251829812),(357,2031718),(359,37780887443024900887068680),(360,1052364497245899770231578312751),(362,9150431837905331732532),(363,1720444885033271343),(364,103366039478324),(365,8486502191234995904659),(366,57733181580107307937882248),(367,1148539963723497629),(368,4021840619162602684460),(369,4686022490508392587311),(370,23386858734978502828048812712041346104683985600565),(371,549711874340239876355876110484),(372,9408979012007419895970),(373,9445881505701805949078),(374,1117010918040322100),(379,15237582629110666403887),(380,11879702673),(381,1450159),(382,7969952807179208827016),(383,869298644213579828),(384,118208037281844),(385,1450157),(386,12953460881),(387,1581233),(388,8449599695888791535749),(389,37783433305404295186980889),(390,140204712501300),(391,1450129),(392,382498151756759435198178190410558245904404),(393,959370087005102132),(397,2398355985198288732180),(400,8782545832198088765692615363829798),(401,99143871148965503710101574),(402,572010484829167671),(403,564567156693471044645457993780),(404,33551455035463848864268334),(407,136349240926345),(408,7933059331675972051077),(409,702645114753835061),(410,7305734894393895223431),(411,136354543165644),(412,7859114711802325475380),(414,9408979006507378294941),(420,32946918338680239438708780),(421,25388807397082652425232390),(422,86321931657268),(423,58337644395335181254402189),(424,9408978994413287260212),(425,140202162446388),(427,77380403053827703516528797),(429,1072082069062486778537545236501),(430,84122438541444),(433,9445872497402972487837),(434,9408852905717811953817),(441,1261043631469527057),(442,262462330902642123870004674578),(443,15238051037011849756759),(444,9408771827179080302737),(445,65289927183388373817696406),(446,1130507972356784263),(447,249),(448,1720444882952609847),(451,4685864854624353656887),(452,124258908332187),(453,38388006873149807222235168),(454,968374536943902772),(468,968391030625198233),(472,15385147566805177770004),(473,433311053604868139712348897324),(475,968358592548855860),(476,869298643609600157),(477,972865490711134353),(478,959351393092788276),(479,229),(480,1139514621251829917),(481,990910129816936500),(482,106115556941876),(483,1130522268021588116),(485,71282427402458384661454701247846359060),(487,7969961801733610037300),(488,38387896201690914952224790),(489,31133418946813200335077414),(490,38092427145309357106818220631035506567156213334036),(491,115464222261430136812830767),(492,76473819180403598176731188),(493,76169411036720840517574803),(494,9408839381174766108724),(495,26296424243129542303227924),(505,37782510923167361879416857),(506,38085074311363111414013996),(507,869299743725289634),(508,106115691282594),(509,68623971457932995598547970588594946110),(510,30528956027997583424258065),(514,77380661164105355031191705),(517,1148522920622260386),(518,140203236532443),(523,778587062603543563924094323620244463963240719766211731476),(525,9408623192998012985396),(532,544751954929962656136533475464),(533,1153045214564819101),(534,1139534415213011132),(535,972865490711134343),(540,959350843269857414),(541,9445746381770938777753),(542,32039855016569794759639046),(543,9408623198495906701364),(544,58035486799474759088373812),(545,140202833838225),(546,15385147560759206051860),(547,25691887514817985297719318),(548,31060344280923317362201954624699400590549544280073),(549,4685909891720541544477),(551,103364630306868),(555,15101075508),(557,8191286718313780134033),(558,12027736550504854511622),(559,959367336212602932),(562,812155769087122270651136770128),(563,125358017388676),(565,1139500876215558196),(568,1540282755446136839),(569,139102516387892),(571,972895729965277319),(572,1153061706232332450),(574,69219120722232883017269396),(575,11601851326022018003913143726977467718444823814164),(576,118210453495859),(577,126457663250566),(578,968391031631585332),(579,16980123808),(580,172881056756109267229115243264756440014873),(581,959350843269759108),(587,9445602257235134111805),(588,118210453495943),(589,8486475169637701173382),(590,15053020595190753755202),(592,7932969247040316113053),(593,140750441922720),(594,4612100396326712680468),(595,8194885799888424430850827299790865),(597,11806479192864682352657),(598,51427341030020051798610013558327845907555998756549082650408828949),(599,38385793119740276307787798),(600,13023815693936053395461),(602,56497869158019043824793587025449263124),(603,1013396237553041541),(604,114860939934234693262360653),(607,93097618525725993520513029),(608,4462664967283387007182228157538357),(610,1207024624592855044),(611,15385147562957692182545),(612,7969682573057946550336),(613,8301741982433502363700),(614,140202431127709),(615,720660063086346386),(616,130307430326404),(618,18135842811234582790307848),(619,1117016417478754461),(620,9335043405928150999180),(623,38388006841624609830469661),(625,4259929638372809800673419578667973449609592876),(627,63473212974266446591045718230008610878),(628,936843840987472005),(629,1153051260872089776),(630,11611185204),(631,5111711971772292256281481385705525),(632,117110606028852),(633,972895731106570390),(635,4624924244112600370573806167687221),(636,1148524020133584948),(637,9298276022415903858738),(638,127008023109777),(642,923325895078453384),(644,968380033025605768),(645,100616522317956),(648,38387195225417763256680495),(651,923325894273106056),(654,21104029996757999467943174895263260718),(659,4612122917624860950560),(661,1648378493358686254),(665,1148541614736203933),(671,1148518521837469846),(672,614065413200886770986723483670),(675,1139527816666431645),(676,959348643239198744),(678,69520577224711166858862737),(682,8458398706495535794414775813185561),(683,140200014692484),(685,100616455241780),(688,9335020892328060756020),(691,1261025489527685125),(692,139101174210713),(693,1835104),(694,1387177408666705940),(698,792721505079361671),(702,549709759494841321497824469124),(703,10330559522983360274449),(705,7969952790684990742580),(706,14093884498193162969135),(708,119998505633616957727252489),(713,4612235513113841410093),(714,7932924198398115086472),(715,5030607101831722761240512524632198),(716,20937876489859058136802284616439480328),(717,1139547060267884750),(719,487343506729533698696953833369639345225794),(720,77380587431177754084917405),(721,107),(722,1148536115432972423),(723,139103322218702),(724,9445746396616225120463),(725,140204712927415),(726,8486515704233572622542),(733,7121298999746992775321),(744,1261037034668236817),(745,14905446628856175190060),(748,9445804952206936850594),(749,2064508),(750,1139532216055480524),(752,968360241816305809),(753,6896281739663130883595460829044756),(756,633896634928799228327806754992),(757,1148554259522642124),(763,126035128835760413234200628),(764,1013431976379195590),(765,5192928279894140766804487936573492),(767,633901470742785173434417143961),(768,1585320401457127441),(777,8486470664936548933766),(778,463918594066161671),(779,311992929939422362203222278210),(780,136904298946775),(781,77077507516135194125549774),(786,8043717261627418091656),(789,968378385771470900),(792,8117540287063797243956),(795,123709689569484),(796,1153045214095122592),(800,1116971878934913049),(802,10268852361),(804,314474552489441279634735104029),(809,1116978476005171285),(810,77380661434342776035885213),(811,1013428677709635731),(813,140202833535129),(814,47834460495901),(816,139103322153113),(818,38388006895661207953580057),(819,15436906723),(822,140202833707198),(823,126035128835760413234176053),(824,981899078513402001),(826,1711436584052023349),(827,15385147562958229315620),(828,19949084011750378711433225),(829,9408979010357816893602),(830,3468379716619109343251),(831,4612122919273859915805),(835,9408979010358152020125),(837,7859236301295347466385),(838,4422097672195857611697585176854673),(841,38385793097221177249865748),(842,539806844750470899865226461329),(844,1892581),(845,8486502186286723874976),(846,16980123801),(847,981872690234269832),(848,1585320401322909713),(849,9334921799941246738594),(851,1116978479696093205),(852,106115624304800),(853,77379960255388397843382447),(856,37780887443024900887027720),(857,4612140935321771155488),(858,314470321470415540720478142508),(867,1639378441399271468),(868,17114456257),(874,11363577191111229612061),(875,1135037413527748797),(880,1753174),(881,614056042955797040141665804313),(882,140202833731774),(883,2535563672762512274618839613325341),(887,1603336999258169389),(888,8322211925),(889,1144045712428351662),(891,1022569605905532871670086443017),(893,63144820480370397701593152072028954656),(896,9445872500154771898583),(897,614076596539639133972722679824),(898,37782510914157413711216669),(907,1927607717301207090),(919,15385156547615750807578),(937,4516380041379105864276142906638129327247818784),(940,34897276695313963834733950632306899248481648869408),(944,1400687111460151334),(950,68916815471344631917691028),(951,262473513872351470606270898180),(952,5192928284428645698096718912176285),(956,17115798362060730315556572930930638873),(958,102763675765575525170003988),(965,1148541614803255489),(974,1013428127953821748),(977,14499438108649850052614),(978,869298094457880736),(980,1787965337157812228),(981,9445881507354093748381),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(986,15385147558008749203476),(987,15385147560757058314260),(988,37782326446705681499455508),(989,3547445),(990,3800443658184345960468),(994,15237582622516415488022),(995,3481873),(996,1639370194458026028),(997,3252501),(1001,3186967),(1002,2629943),(1003,51509329287318229683920247373133037572),(1004,10293760624173689438274),(1007,3449113),(1009,3514649),(1010,3547417),(1014,3318043),(1015,3350811),(1017,2629917),(1019,3514653),(1020,3547421),(1023,3252517),(1027,3252519),(1028,117108525670452),(1030,1769972931565568044),(1031,28317776252625949048976426130396708877608603926532),(1032,1783483730447679532),(1033,14352044320389790793794),(1034,1819512527466643500),(1035,1842030525603495980),(1036,14499618272979467206722),(1039,143615855595693014157250052100),(1041,14794766178158820032578),(1042,14942340130748496445506),(1044,1585320401323008032),(1045,4612100396326377136148),(1047,51177428023221085793878941840464576518),(1048,3800277004653611393031),(1050,38386973832963681350492182),(1053,3547447),(1054,64382863906313925882445969),(1056,8080633258976881049740),(1059,74961592143371466979074180),(1060,11437553313092724973575),(1066,3547457),(1067,3252549),(1068,140204712902719),(1069,3285317),(1073,3449161),(1074,3481929),(1075,197367706468360),(1079,14610298737421724516418),(1080,1878068121400131634),(1082,96718751479049958212427805),(1083,139104865665236),(1084,2576106205723566224386490624090137),(1087,2031716),(1088,26296350433634148407255060),(1096,37783433354946641343717405),(1101,549710667369995814319500083332),(1111,4612122911576070422557),(1115,136354073264332),(1117,15385071001765033975876),(1118,3121509),(1119,3481957),(1122,3383655),(1125,3481959),(1132,7261414630130764430353781572075586),(1133,1022576859608056048777880059908),(1134,1585320400316006429),(1136,936844940499099784),(1138,1860053722890649650),(1139,38388006895679900456771609),(1141,421971238626555051005072979392653101989910),(1142,1139534415213011092),(1147,18135842874288826065534996),(1148,1153061706769203362),(1156,1909596069181636702),(1160,8302034753246813757597),(1163,314474552710833743065242067006),(1181,999920074092650643),(1182,28412966809682178847457300),(1185,9445746394417000456352),(1186,314465182133603519358027694100),(1187,1148541614803321039),(1199,1139534415682797773),(1209,8301827550826086908040),(1211,9445881522749135487159),(1213,29319845686869884097708052),(1229,140200551743650),(1231,67102135271651103980306574),(1232,38388006841633956350369812),(1237,1720444885033402462),(1241,71334740861516989099909265),(1247,172884213794315999365151217887529065201710),(1248,3449173),(1250,1148538315932745878),(1251,1010196854899879905402200621122),(1252,12544240884268098887705),(1253,3579051200253008257049),(1254,1148557007630123060),(1256,136349240836228),(1257,1265562078530797588),(1261,1013431426018943123),(1267,9445602263833748308143),(1271,554002134573219925),(1275,10330469431197724491796),(1276,115759333264102050753159255),(1285,71334740884036637108084869),(1286,1540287703718486098),(1291,1720444885033271358),(1293,38388006895682650913603616),(1294,1878069770868924493),(1295,1139532766214004893),(1296,3416421),(1297,1139529467276009619),(1298,28412966809682178847457288),(1299,108313439240333),(1300,11363577188362450542617),(1302,3383639),(1303,999917329071923353),(1304,3383607),(1306,18740379584583234373206036),(1307,25691961310803128658108438),(1308,3416445),(1310,1589839396126687324),(1311,37783433354953239219109920),(1312,37783433323428041827393568),(1313,27808430103891370167140360),(1315,38387453493361538601828384),(1318,62569032400989367489888392),(1319,13023973324872827199510),(1320,38388006882169101775986713),(1321,232759023736076107084845989908),(1323,5131999333438996736523977849225361),(1325,140202162692249),(1326,3383679),(1327,8191340761509778399374),(1328,11363757328498918924313),(1329,11363568183911840456729),(1330,981885336094474395),(1332,972883632652992648),(1335,1139534415213011077),(1338,136350247157824),(1340,1927609368179474524),(1341,37783433354935644885319712),(1344,1013428127954239645),(1345,29319919505397767626555414),(1346,3137889),(1347,1724931989905735712),(1350,1445708813008764960),(1352,314474552489432276285918773270),(1353,19647332212727234408218646),(1354,77075773310452154306338839),(1355,140200014823574),(1356,1878056576125411364),(1358,3416405),(1360,309514329408655926586499080214),(1362,29319919527919614859722784),(1363,3514721),(1364,29319919527907518755242016),(1367,1013416031312691357),(1368,1013428677844287638),(1370,1720444885033402430),(1374,314474552821352054828417941533),(1375,38387453479834795660148768),(1377,29319845709414273399390228),(1378,231),(1380,2951785314162053398536),(1381,8191061518541202309262),(1385,1153060608666992819),(1386,262470492037476332793191841836),(1388,515045625780947561594479673489),(1393,100617260548159),(1394,1153061705292841113),(1398,1603336996103946245),(1404,3416373),(1406,1153060606586618013),(1407,45639163538459366680371220),(1408,2793781),(1411,4612235510914549817373),(1412,2251609936497299083896645445173292),(1414,3514709),(1415,118210453495986),(1417,8301994186211859808392),(1418,123709488152729),(1419,1720444883154198590),(1421,25994340335139282386731012),(1423,15384967400829514850324),(1424,1148541614534819993),(1425,66498779238544706290983045),(1426,1261043631469543441),(1430,37783433354930146722947097),(1433,1391681012522254396),(1434,14020097521897922011165),(1435,314474552304843223513463930918),(1436,11437553318590417354790),(1437,1855518784765788192),(1439,38385793119740276106379296),(1440,38388006873149807692054560),(1445,309514329740872973494287368224),(1448,3579091732649788833800),(1450,38387896201690914952200230),(1451,3579082725450399875080),(1454,38388006895683748747452445),(1455,37783433305411993916276796),(1456,37783433305410893599178784),(1457,1387141674270367780),(1461,139102919516317),(1462,11806488200064608370720),(1465,42540427780243015090040092231427325960),(1466,1153027619291414685),(1467,1724931989905834064),(1469,3514711),(1470,2810167),(1471,539799287857172058024212349070),(1472,11437553318590417379366),(1474,1711437685778513980),(1475,37782916796576829731733536),(1477,1589806406750928928),(1478,29319919527907518889558048),(1479,1139547059999383758),(1480,1445730799080120340),(1481,9261256434028138045573),(1482,4612235510912603635741),(1483,19647332235247982129446932),(1484,37783433305411993916112928),(1485,29319919527919614054105110),(1486,14905446628856040898589),(1488,3514697),(1490,869298643609600052),(1491,1531279404817883156),(1492,1531279404817883218),(1493,14905446626656480772125),(1495,125358352932996),(1496,9408839379524223475862),(1497,96717644530288697423372305),(1498,4612100396326712680473),(1509,15385147558008749203492),(1513,3800466178930859606048),(1514,1126021967331893405),(1516,29319587432472646057697300),(1517,2531609),(1518,3984951637365066612804),(1520,8117526762517664342163),(1524,24181099080591836279111688),(1525,96725429056282854917668884),(1528,9224227824150620070045),(1530,3579082717201176887313),(1531,29319845686869884097691656),(1534,2793753),(1537,1139534415682830481),(1538,12987070831177568067609),(1539,27808430166941764950343700),(1543,1139534415212552337),(1545,1002816059063645395572853194758),(1546,423386195876323335),(1548,15237402456538739040278),(1549,38388006873149807557795872),(1551,1148555359906676919),(1552,10330415389651463372805),(1553,77380403053827704187617437),(1554,62870636653085369849487502),(1555,15790975927630359339028),(1556,8782597821146193141130257970266136),(1557,7674624745370176069774),(1559,1126024165952250003),(1560,117110270566547),(1563,8080633274370245238932),(1564,972895727549358228),(1565,1540300897656692758),(1566,1585320401457348685),(1569,8191075030989150511246),(1571,68010194893611054185111712),(1573,11806479192864883712025),(1577,1261038133911388167),(1583,986407079945412756),(1586,1540282755446136851),(1591,8523409190731657134287),(1593,1117010917370028164),(1594,38386973855493776128262164),(1596,4685936919365754150934),(1603,3984951637364395507720),(1604,968389378672681031),(1605,1860043277261791270),(1606,1116971876787429401),(1607,1148524018724503604),(1609,76472675441733133644497041),(1610,8032705751221024315005588545470493),(1612,1117016417277452492),(1613,9445746394417134690464),(1616,4095636594410358423596),(1617,2515281262251981731506388558430236),(1618,972865490711134341),(1622,1139531116745236676),(1623,1139516820879065248),(1625,14647012062339038109700),(1629,17249050688),(1631,1535796200598241372),(1632,1153027618216861757),(1633,18135916674775919785852948),(1634,7674638256168252801159),(1636,123622995615119366364069913),(1644,8412634140247971733645),(1646,1612345298226176038),(1648,1000348642941646050462498267156),(1651,1139516821281816738),(1655,12544348966810663952413),(1656,118209782366271),(1659,9445881505702812680354),(1664,1270064574820999191),(1665,1139540462862303411),(1670,207993875794555024665588318212),(1671,38388006895683750760792096),(1672,4685909893919564873760),(1674,1396149973036507155),(1677,12987079838376621506589),(1678,12987079838376621940768),(1679,314466089898014508338383159316),(1680,1148554259388358860),(1682,140204712845505),(1683,3456759802610970293228846808983953707041439748),(1686,1153061709118554319),(1687,136354408882380),(1688,14942159953224739758086),(1689,62870636594536924620849285),(1690,14094708658021262041135),(1693,25388807397082652290990086),(1694,3137817),(1696,9445881505702342918306),(1698,1711436584052023325),(1699,136353871487108),(1700,1720444884831576111),(1701,2576128490155799620174094440783916),(1702,1720444882952527919),(1704,4462662491399139192998252698083336),(1705,37480722203628425615786028),(1706,59153161081313119090358125309091921969),(1707,11806353092076257116189),(1708,1639378441399271473),(1709,140204712845519),(1710,14647106643980540108804),(1712,1396146124343336982),(1713,10367633169960086642720),(1714,14020088501504192159789),(1716,1148524020469465245),(1719,1612345298024915023),(1720,15089733919008555704326),(1721,1153061709319692471),(1722,1603340847884836932),(1727,2150098845719558013830939430526982),(1728,107606942186589563183054925),(1729,140204712829133),(1731,990910129817288852),(1732,1117009815845118086),(1734,11806488233050628382752),(1735,15089819494550180372486),(1737,1477234008655077393),(1738,1585320400853245984),(1739,1148555359436914878),(1740,990910129816895557),(1741,7674714826158011121799),(1744,968378385771675814),(1745,14093884496543492988990),(1747,1720444884026351671),(1749,140204712624301),(1751,932341890627543180),(1753,3910970979345934680080),(1756,1531292599561445461),(1757,19647332235236435579551764),(1759,1139547059999326365),(1760,9150557956290641444996),(1765,1445725307562344510),(1766,1153027620231151761),(1767,16711680064),(1768,38388006895683748143300637),(1769,8412688192243149996164),(1774,2924897),(1775,37783433305411991298613273),(1778,122408425186410819356295234),(1779,119688342092277903713206338),(1780,38386973864499874327928857),(1782,4612077878327770497053),(1785,10330320810210863775751),(1788,12987070831177568526368),(1789,12986944723789791100945),(1790,12987070831177568362525),(1792,3579091726050168807432),(1793,1603340847884836949),(1795,29319919473846178935898120),(1798,959372834509135924),(1800,119311306506264),(1801,69823657410009289765077124),(1802,38387896273767753061204000),(1804,20937876497285489741964483696322510914),(1805,1148557008100360354),(1809,999917328870793351),(1811,8523395679932774629508),(1813,1603350193599430733),(1814,108211847827261846859669536),(1815,11437445232199360462895),(1817,14647097636781151133702),(1819,7674638256168252850309),(1820,1116979029519540358),(1823,107605171299158485925003268),(1828,1585320401456799761),(1829,139104932864215),(1832,1139548160517742812),(1833,3579091727149680435208),(1838,29319919527919614859411478),(1841,37782510954692559136620573),(1842,15237573608719084118071),(1845,31133049881308641494245398),(1846,2150175605558518093897895155974188),(1853,633902377621617324592161013894),(1856,309514329740872988338164072470),(1857,140200685994137),(1863,972895731307823254),(1866,126457864577158),(1867,2576128492272046993798201755557932),(1871,38387896215219308503482400),(1872,42540427899121530436320064797925687328),(1877,983009018435182895615164211220),(1880,3800484189481279455252),(1881,119996218070701037062397972),(1882,932349587209011350),(1884,210561845985288),(1885,1013427027301343385),(1886,1013428127484100761),(1888,3579078225696647258134),(1889,4612122917624860639254),(1890,114859759342597481028755488),(1893,1387141674270367764),(1894,990910679573217413),(1895,27808430103891370167156756),(1896,3579051193653321211926),(1897,9445746396066469290144),(1898,12987070831176628543513),(1899,67103315912816914985099409),(1902,12544222866020157857817),(1904,67),(1908,1126026365982359730),(1909,37781330218940160975044630),(1910,14315015698960621871108),(1911,14942245541958624911366),(1913,11363577191111095369757),(1914,3579082718850914066440),(1920,1153061708313141438),(1921,140754602811582),(1923,17114833071),(1924,51509349614293674749765282574907785220),(1925,9408852906269715611783),(1927,20771337599841348607198328976205774877),(1929,227799103071384259407772860436),(1935,19647332235249081641074710),(1936,1585335794821341216),(1939,233650919079944),(1941,9445881507353825247377),(1946,1040453574143393927),(1947,972895731106242695),(1948,122105418783589787157012497),(1949,436896997912608790),(1951,1261061223655587857),(1952,115457101809195093984813111),(1954,1139528917520195737),(1957,15385134050509878386741),(1960,1261029338288168967),(1966,11437553318590417354774),(1967,11437553318590417379350),(1968,93696436884977388666396697),(1969,999917328870719671),(1970,38387453493361538668937248),(1972,7563957791726800871560),(1973,120411020517526),(1974,15385134050510213914643),(1976,8302007697010741919892),(1979,8449613206687674122437),(1986,1013428675696337044),(1990,11806479192865823432736),(1994,15053034108739421585474),(1996,38388006945224996063715360),(1998,38388006954232195318456352),(2006,210469454010749894714980565017),(2008,37783433305411993446514748),(2009,14020088513049064284205),(2010,1148536115432800413),(2011,9408852905718818726041),(2012,15385147558008279416877),(2014,10330415388002196004872),(2015,21103644608692608973194863281422131204),(2017,1787965337627672585),(2018,1603336999258464292),(2021,140204377366732),(2022,123314344747336099095494722),(2023,4686022490505305563183),(2024,38388006954214600514904086),(2026,16711950551),(2029,999917328870719511),(2031,8191075029339883053191),(2033,314473646274561299195126587417),(2042,103366039601204),(2045,1585336894333091919),(2048,1612349146651205719),(2049,118209782268051),(2050,1540287703248683030),(2056,2150158270771006118240176891420676),(2057,8032705751221024314995692940820509),(2059,262470492037476332790507159556),(2060,13023838211936069525533),(2061,8117526774611486359576),(2062,1117016417478811854),(2063,999917878961954963),(2065,6247229765882061438279230744051718),(2066,119687567288493311217205314),(2070,11437373172956055117849),(2071,123709488275639),(2072,968374537145335961),(2073,1878056576125411410),(2081,84122572824711),(2083,999903581619535899),(2086,7969961814378463568008),(2089,77379554490085665703985309),(2090,14093884498192760496175),(2092,1148548761762848891),(2093,1315079681447600149),(2096,15089914069593136472110),(2097,15237582618667923464254),(2098,4612122914324849532953),(2099,15975317252734615683097),(2100,4612235513112969232461),(2101,4611978784842451255318),(2102,1860043276791988246),(2104,11363757335096324431892),(2108,12987079838376689066064),(2109,15384967400829514850329),(2110,9445746396616225120464),(2111,15436669071),(2112,1531279404348096532),(2117,1387212592636117012),(2119,14093884496543895789647),(2120,15385039467769401614361),(2122,46525130010744942251767831228198420505),(2123,12987985061900783452168),(2127,15089828501747556081668),(2129,96718677692073663508422681),(2130,1585320401457242144),(2131,32040297616812779986280454),(2132,1950163646374445088),(2135,14905541226988472623148),(2140,479138676634403133196872564140243677446176),(2142,63145470000283397004500115044417675293),(2145,139101174472756),(2146,21104029996759510846619153912465629209),(2147,10773281382950808887300),(2148,869299744127860893),(2149,115465033918169381509677135),(2150,9408969986661927780404),(2151,1531279404482338836),(2153,14020088513049668362285),(2158,1040449725517127830),(2159,38388006895683748143276049),(2165,119688268305299409180672066),(2173,84628017399257081986621460),(2174,1153061707239055513),(2180,140754602934447),(2181,3726481021159518445573),(2182,38386973864496575793192992),(2185,421971238626584757636342782444356638179334),(2186,14905446628856040955950),(2188,3813849393540736296073494223545724861287546884),(2189,1540278906819895303),(2190,114859316620756203868667949),(2192,88520954478620),(2193,122060287959187),(2194,38388006751547119590703126),(2196,38385793119740276307656724),(2197,6494042131851214160008),(2203,105015642783906),(2209,11363649248705133297709),(2222,46246947236024010383204373),(2225,9335065933273747808416),(2227,549700692219197857197966205078),(2238,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d642a87bb17d5 0x18c348c2070d3d 0x10843ea804a8d4b 0x3f0c70346ad87d2) (w 0x2b544088de50a02 0x1abe1ce81ff222a 0x3f0c3f0845d1e4d 0x21bc21e8cc910ba)) (q (w 0x16f42d88fcd1032 0x10f4306910c887b 0x16f42d884890d5e 0x3d418d83191f5a) (w 0xfa451b8133025e 0xb240e5443d83fe 0x1b7c3b38abf121a 0x10f20e5c3e90c1a))) (q (q (w 0xdfc4e78a010aa6 0x20ec0229112887b 0x13944598a4f16a2 0x14047b280b70d6a) (w 0x418488a8ad51bca 0x44a41ce83e90636 0x9843b08fce88bb 0x122618c86b51c5e)) (q (w 0x1140268f27106d 0x1224165404d9092 0x44a418d839d08ba 0x16f41bf89cf1402) (w 0x2da22ec3e90b62 0x2b5461485011166 0x12261c8839d20c2 0x243400f863d1a99)))) (q (q (q (w 0x20dc41d8a9310ca 0x363c424825f009a 0xcec24481cb1f9a 0x154c22e853b0d5a) (w 0x16f41bf89cf1402 0x13621e83e90b62 0x249403c8b6b0d3d 0x13412fc1ed0402)) (q (w 0x1361bf843d1272 0x356c5b58655116d 0x26bc0268a090ef6 0x2492026c01106fe) (w 0xcee1b981710d4a 0x2da1b9d09110fd 0x2fac56a88170a02 0x1f9457c88531166))) (q (q (w 0x2dac19d87dd0fc6 0x3d44e78a0107ca 0x10841b9884c816f 0x22cc17a9066887b) (w 0x2074703864b00d6 0x2b544068de50a02 0xc6c21e839d222a 0x3d44e78a01016e)) (q (w 0x21942248492816f 0x1f842348af9153a 0x57c19d856f0fba 0x28042de86030c7a) (w 0xb2a224c0f5139e 0x10f407a844908fe 0xcf450480b707d6 0xdfc50089cf009a))))) (q (q (q (q (w 0x2dac00885b10b7a 0x14dc31d81630b1e 0x8140b040b786fe 0xf52224c15307c2) (w 0x10844a2884d0c1a 0xf5618d89cf1402 0x14047b286b50595 0xe7488a8ad51bca)) (q (w 0x54c4e78a0107aa 0x380c43f431b8636 0x21345108ac513f6 0x6e449282f1084a) (w 0x1d041eacd530892 0x112418d8287139e 0xdfc026833d1412 0x117600885b10b7a))) (q (q (w 0x1b7422e860d148d 0xcf450484490636 0xdfc0268ac513f6 0xc6e00885b10b7a) (w 0x218c492850d003d 0x4184210884f0372 0x3d9200fc9cf1402 0x6e630685010db6)) (q (w 0xc6c00f828707a9 0x27ec0dc8fcd0e82 0xcf45048449158a 0xdfc4e78a01009a) (w 0x7e00885b10b7a 0x34c71c81c90b29 0xf043678d032062 0x8140b0840f226e)))) (q (q (q (w 0x24e2026c01102a6 0x7e1bf80b7003e 0x2de0ff825f1271 0x213c0a087df1be5) (w 0x2e5c2108dbb063a 0xdfc05b801e8283 0x14343388924803f 0x1f640a0416189fe)) (q (w 0x34820a0c5a30372 0x7260088e1b1b06 0xe4412fc0f1103d 0x1094300833b073a) (w 0x21543f28aa70842 0xf44486890b025e 0x181c3968b170a22 0xc6441883e90b22))) (q (q (w 0x19e484b428783fe 0x10947178d152286 0x20ec3dd8ba1154e 0x35d446188c110aa) (w 0x2b2218dc31903fe 0x21fa1eac0d71fb6 0x328c25e84c30636 0x1d044fd81b9050e)) (q (w 0x7fc4e78a01033e 0x28241f48f451272 0x16bc00f89dd0392 0x192c8308b8a850f) (w 0x183428081cb113e 0x72e1f48ca30baa 0xe741c882c904bd 0x1084212833b0c02)))))) (q (q (q (q (q (w 0x4cc42a87e5154e 0x2d54486890b025e 0x181c3968b1707a2 0xfa418c81ff0b22) (w 0x13f423d83d484bf 0xc6e5b58d2f116e 0x72c25984bd0a0e 0x67c3a0828704be)) (q (w 0x7fc29689cf1402 0x24e42d781c91412 0x72e00f89dd1e8a 0xb2c23681ad0645) (w 0x229c45588c510c6 0x140444e864b10b6 0x280465185d50c1a 0x78434a41ad939e))) (q (q (w 0x354212fcc31061e 0xa1e49280d70a1a 0x164430383d584be 0x24e40e48a0903fe) (w 0x27d222ec9dd1e8a 0x2314456830904aa 0x219408f87e51442 0x74c434886110be)) (q (w 0x22dc4928e231b26 0x2dac618825f1a5e 0x14b44e78a010e82 0x7245048f451272) (w 0xb34650411f93ba 0x47c18d89fa84ab 0x6b425984bd0a0e 0x1d040e589af08ba)))) (q (q (q (w 0x24e40ff852d033e 0x27740e48a091e8a 0x7e1bf85af003e 0x7e443a83cb10a5) (w 0x28245718944823f 0x1bc19a41ad865a 0x254c1cf81ac8397 0x146450581cb03a6)) (q (w 0x158c2b282870d9a 0x26bc0fc86031a5e 0x154c70880ed023e 0x273c1cf81c91412) (w 0xdba0d6c9531402 0x29941c4829d04d2 0xf8485781eb053e 0xe7c2a986670282))) (q (q (w 0x26bc0af80ed03f2 0x209425489fb12a6 0x4450089cf09b6 0xc0c116899e8397) (w 0x72a184c011061e 0x3d8c83f8483077e 0x8b434d41cb935e 0x134c0a080c107c2)) (q (w 0x18ec20c8baf08ce 0x3b40fc839f139e 0xefc83f89fb12a6 0xccc71180551b0e) (w 0x41fc18481cb000e 0x3d8c0af863b0aa6 0x1064076811f135e 0x14b450089cf073e))))) (q (q (q (q (w 0x1564a981c91412 0xf840e9832d1b41 0xa1c4a285191416 0x6b456280548183) (w 0x1562a98e110aee 0x26bc1d481d12099 0x44a44d741ada252 0x42432281ad108e)) (q (w 0x37429681f9073e 0x9c436680c0835b 0x407c24d86031a5e 0xccc092811f135e) (w 0x351c06e81ad1272 0x280402a8ecd0a96 0x14b40fc839f139e 0x27744a981c91412))) (q (q (w 0x254c2e085c50b6a 0x7e1bf801f0b5e 0x1564ee8a5b1271 0x3068388bdb0675) (w 0x12343a1887110c1 0x11f44fa866317ba 0x113426d850108da 0x1ec46c3886f04ce)) (q (w 0x38406e80f10f52 0xc6441884cd0182 0x273c5008553135e 0x254c4ee85b30b86) (w 0x171c02a89fb03fe 0x16bc00f8a070b7e 0x10c26d8596824b 0x39240708b1b0c2e)))) (q (q (q (w 0x22b419d8f3f1842 0x123c43488650fca 0x35c2868d87089a 0x7a40da8207124a) (w 0x57c7b1846920fe 0x154c26686350826 0x14b44e78a010c76 0xd540ff81631412)) (q (w 0x254c2d985c3024a 0x171c504805513ba 0x16bc00f8a070b7e 0x4542a54055958a) (w 0x14b42a989391c22 0x6e40789010824b 0xe841f49129224a 0x18b41ea41cb83fe))) (q (q (w 0x74609281ff0c06 0x1ea43318f510d1d 0x21bc1a488c50fbe 0x3c4070884b109e) (w 0x428c0dc8a7b053e 0xe841f091370282 0x440e581ff0e4e 0x13ac0218482845b)) (q (w 0x38443786bd0f52 0x5040dc8a7b01e2 0x72c0ff87270742 0x22b425587588283) (w 0x217c432885514ba 0x361c226848f10d2 0x14340a083e507d6 0x81c117892501ae))))))) (q (q (q (q (q (q (w 0x7ac0f481b50326 0x15c4234907f045a 0x72c4d7815f03a2 0x154c4fd812503fe) (w 0x1c9c29689cf1402 0x1e84092cac50022 0x10642d780550eba 0x254c2d985c30c76)) (q (w 0x281c2df89dd0b8e 0x442c659401f803e 0x7e1bf801e80ab 0x74a0a0c6331eed) (w 0x91a018d0430062 0x214c5f581b588aa 0x7465c884208397 0x41c20f5cdcb0841))) (q (q (w 0x24143dd8f4b0a72 0x6fc31c422d921a 0x6fe476842d0f26 0x145428785ad116d) (w 0x27742b986811502 0x91e1bf801f13da 0x27ec3118ecd1c4d 0x15cc29685af048e)) (q (w 0xdfc00f89ed13ba 0x73c50442478022 0x10ac8b1826e84cf 0xc263c986230416) (w 0x24e42bf8c0f1249 0xc6c2aa87dc8637 0x1e4c1df89f508a6 0x7c4f685af1272)))) (q (q (q (w 0x74a19ac37f048e 0xb6c0d484e900de 0xb6e00881e11dae 0xfa4331822d09cd) (w 0x1c9c2e485b7218a 0x188c28d82da845b 0x42440e542db8416 0x1f8c57c8a3920f6)) (q (w 0x7ec2bf82990fba 0xe8407a892501ae 0xb6c11689ae8397 0x273c500855313f6) (w 0x1c9c00f89ed0396 0x24e41238335140e 0x9ba0e5cac506fe 0x82c13f87870856))) (q (q (w 0x91e3108533045b 0x27b40e58a090b5e 0x3af20e5c01f06fe 0x8742bd8b15188e) (w 0x1e4282427f8022 0xb6e0a9837a8533 0x27b42d7827f0395 0x26ba0e5c01f06fe)) (q (w 0x2af44ee8335a05e 0x280400f89ed0b9a 0xd261bf81cb12a6 0x257c38085a904dd) (w 0xdc1a4436f8f26 0x73c504837f0396 0xdbc50385cd13ba 0x27b40e5862312a6))))) (q (q (q (q (w 0xd262d7837f003e 0x1f742bf8c031249 0x27742e68a0706e6 0x24e41cf83490ae6) (w 0x27b40e5862312a6 0xd262d7837f003e 0xdba1b9c4c10a95 0xeea1bdc57b0c46)) (q (w 0x16bc1bd4227844e 0x7c1bf89ed0692 0x7c31189ec8713 0x146c49243a986fe) (w 0x2af40f681f50cb2 0x16bc1d48a2f135e 0x27b41a4857b1402 0x281c2e689dd003e))) (q (q (w 0xdfc0e589530712 0x9bc20680fe8713 0x7160e289470a2a 0x2772174c01105d1) (w 0xba450385cd14b6 0x254c1a483891412 0x7c1bf89ed0396 0x6f43ee401f8b5e)) (q (w 0x3a5405f41bd82e2 0xbe489540bfa0fe 0x15b41d58ad48397 0xec4f342e99d96) (w 0x824201843685f3 0xe2600885468693 0x381a1d4c01f137a 0x2b546f280d70a02)))) (q (q (q (w 0xe3c1cb8bab1b9a 0x20b41a183410482 0x7cc4e78a010796 0x33821a1c31901da) (w 0x136c3ee882515f2 0x249406b88b71f7a 0x1d6c6e687350d9a 0x3b44e78a010eae)) (q (w 0x1841fc8099058e 0x146469742c78022 0x84c05188e103d2 0x17440b8892500c6) (w 0x23dc416812d0fc6 0xfe4163838f0682 0x26403080ed03e6 0x26f42d783190022))) (q (q (w 0x7c65d85b50b8a 0xdb418b8afe858f 0xbe4134838f06ce 0x7cc16389af07ee) (w 0xea44a980ed13da 0x2640308cbb1272 0x7c1bf89bd0b5e 0xd2404c40618022)) (q (w 0x32ec1838011079a 0x27742e089530b5e 0xdfc4de89ed00c2 0x34945044061803e) (w 0x2f8486481e4858f 0x4410481570322 0x20b43f18eb282af 0x20c47e78d7105d2)))))) (q (q (q (q (q (w 0x1274393869913f6 0xd2618c8a01139e 0x330c51a83ab1a95 0x28c488e88ea872f) (w 0x1f743ed8af91472 0xe5c0708fc302de 0xc64393910b1966 0x26bc1a489f50753)) (q (w 0x18346f382090942 0x280400f89bd0c7e 0x254c2d985c3139e 0x2a1c84743498b8e) (w 0x3aac1cb43bb8a02 0x35c4174882d0fc6 0x3f3c1dd849d10de 0xba618c87271062))) (q (q (w 0x55c50b83e10375 0x67411e41bb8022 0x243448287bb1472 0x1c9c4e78a010376) (w 0x6547ef419d8632 0xcc43468d4703a6 0xc1c0ab819d09b6 0x27ec7e786690412)) (q (w 0x26ca0abc7270d2e 0x34bc0a086cb0a32 0xba40fe892502ae 0x273c500869713f6) (w 0x55e1d4886e8283 0x6767e18cb302dd 0x44741c080031022 0x1eec51c8a5d05ee)))) (q (q (q (w 0x22cc45488a70fca 0xba40ab85010c96 0xe18c87272216 0x2c8c04280750851) (w 0x71a0abc0110412 0x4340c88be1069e 0x297a086c0110412 0x8ec34f83f91a5e)) (q (w 0x74c04f806f0e06 0x24940ab8d47021a 0x5044fa800303fa 0x444e78a010412) (w 0x50610484a08007 0x6ee49280d71ca5 0x27740018141135d 0xd241838a0713da))) (q (q (w 0x7c4de85af060e 0x171c4a985b30b86 0xe4f68a070b7e 0x82428c808d051d) (w 0xc49c423d8022 0x35a001c37f00c2 0x254a147c0630476 0x18450385c71f6a)) (q (w 0x26f40018a0913da 0xe008837f003e 0x15bc44d8a75188d 0x3b342a583730666) (w 0x15cc296863b0b5e 0x281c4a985cd13ba 0xc00f89bd02e6 0x18600186230022))))) (q (q (q (q (w 0x182174c011155d 0xc1c001879f16ea 0x186008801f137a 0x1864137851520f9) (w 0x1842bc82030f32 0x122a001c5af0006 0x384480d8ecd08ee 0x58c2a989dd0a5a)) (q (w 0x281c2d785690ca6 0x27b400f89bd0006 0x5fc0a3864480c3 0x86c101c003030a) (w 0x27744a98e11022a 0x27b403085bf0b8e 0x26f400181630aa6 0xac42454061803e))) (q (q (w 0x10ba198c57b08ee 0x254c0888e3902a2 0x80c19889dd0b9a 0xa5450382290af6) (w 0x7c4de800300c2 0x148c603400386fe 0x7cc058801d000a 0x1d4526400581da)) (q (w 0x2940f48d47010a 0x50200ec3050412 0x74a00fc9af01aa 0x1860ab8d47021a) (w 0x22cc68d834310fd 0x25ec3f283ef0a0e 0x32ec0f9816b146a 0x2c64a980ed0832)))) (q (q (q (w 0x2eac1099047035d 0xb442e88c13124a 0x22cc45687e50ff2 0x20c407689cf1402) (w 0x84c52b40d58632 0x193428689251b9a 0x20e420c8cbb01aa 0x7cc50083cb1216)) (q (w 0x35600880ed139e 0x2e3c366908b0eb5 0x106465d86331a5e 0x4b409780d4821b) (w 0x15c2058c9530162 0x1b3c0968b8f09d6 0x100c1fc8a350132 0x20b408680b107c2))) (q (q (w 0x273c50080030796 0x32ec18c81f3060e 0x14b44a980ed0832 0x1443f40b18022) (w 0x154c0018a01139e 0xb1c4a980b113ba 0x79410980d6800b 0x6bc31a8407030e)) (q (w 0x4b43f187f702e2 0x298447b8a09105a 0x1450383ad0cca 0x254c07681f30006) (w 0x1a8c21940058632 0x57c1ff80b186da 0x4405840d58022 0x106465d80d48163)))))))) (q (q (q (q (q (q (q (w 0x3bb40d940d5860e 0x1fe4283850d1026 0x23fc5b086070c1a 0xeb459a87271ba2) (w 0x282431a800e821b 0x273c5008003021a 0x74c14e801b053e 0x1c7c196832b04d2)) (q (w 0x12641ff8b0f06da 0x281c0f9801102be 0x27ec00289af01aa 0x24e44a980ed13da) (w 0x8242434005958a 0x2ccc765400f800a 0xc6402a8a3481ab 0x17c42ef826e80ab))) (q (q (w 0x32cc2588f208223 0x204468f8a371bca 0x3541cc83ab102a 0x77438141418e4e) (w 0x34bc6e0856f00ea 0x4449283f90412 0x35c2868bf683bb 0x27c0304203924a)) (q (w 0x741378a5f0bbe 0x18214ac2091a5e 0x21fa163c5f1047a 0xb1c14a83e100aa) (w 0x1564e780030406 0x18613785df00c1 0xfe40458daf0aea 0x7f449282c7052a)))) (q (q (q (w 0x44104830700aa 0x2a848638ece80ab 0x15bc6e0812d0036 0xc697801d0d36) (w 0x1f2451f401d8412 0xa3c6f28a43037a 0x80c1f0801d0966 0x1ffc40a89cf0282)) (q (w 0x1544ee87ad11a2 0x27ec7e783ab1022 0xc39380d50732 0x447da8a091402) (w 0x50610486a8803b 0x8ec36880330589 0xfe42a6808b03ba 0x740fe89250282))) (q (q (w 0x82418380550b1e 0x3f3c1d58811071e 0x1c9c06a839913f6 0x27b40028fb51412) (w 0x3c50380031272 0xa5200ec0111402 0xb1c0304033858e 0x76562801c80ab)) (q (w 0x1861cc83ab1021 0x2e645b085071bcd 0x3f3c41887a900c2 0x1820a0c7270632) (w 0x1f9417b8f3f1966 0x2d8432688b3114e 0x1520dec7270a1a 0x6f449284fd04e6))))) (q (q (q (q (w 0x2804001814113f6 0x447da8a09139e 0x22c6d788b680ab 0xcc86483f9186e) (w 0x1540fe8925058e 0x3d407880e113ba 0x27b449c801d01ba 0x8240078a07060e)) (q (w 0x1400f8011000a 0x312c15385d2800b 0x21343ee86e31826 0x1edc06a8133025e) (w 0x19ec5038541009e 0xc08f8a090c6a 0xe7c0ff89cf1402 0x24e44a980ed137a))) (q (q (w 0x2e3c0e4400f8022 0xa940d9401d9ab6 0x1b5441687f7035e 0xc00789dd0046) (w 0x3b44de839f03fe 0x3a5a007c93912a6 0x1b46ab864711ba 0x1f9457c88531166)) (q (w 0xe7c0ff87dd0fc6 0xc740688f12803f 0x5c402280691636 0xe7c0ff801f13ee) (w 0x180c33d401f81da 0x1edc4598a070c8e 0x4400187dd0fca 0x281c3fb8c268047)))) (q (q (q (w 0x18d4068867b035e 0x273c00185531636 0x5c402280690022 0x7c504802313ee) (w 0x273c50080030aa6 0x26f4076839f03fe 0x282430188588047 0x154c00f8647087a)) (q (w 0x7fc4e78a010006 0x4194503839f2032 0x254c007802313ba 0x27b449c8005137a) (w 0xb24283825a801f 0x10845b6864d1ff6 0x214c4598b81162e 0x1f8c3f28a3114ba))) (q (q (w 0x7e1f481ff0fb6 0x214c6f38aa71051 0x3c7c2108b8d1966 0x324a011c3e903fe) (w 0x249430385070766 0x1a84323864d1ff6 0xce00889cf1402 0x2e0469a8133101d)) (q (w 0x20ec52e8b6d1ebe 0xcc45988a710aa 0x384011839d0722 0x2dac19d80dd01e2) (w 0x7c1c58a070be6 0x7fc4e78a010006 0x17cc0e440238632 0x1f74266833a8067)))))) (q (q (q (q (q (w 0x1932022c3a10f6a 0x214c45986470df6 0x1f743f187e51472 0x351c0538dae80ab) (w 0x1894345807504de 0x13fc18784cd040e 0x191c32689250c06 0x7fc045c0030d42)) (q (w 0x18d46cb89fa81a3 0xf841f387251a4e 0x3ee485186750e96 0x22a442a883b1472) (w 0x3c407080d11166 0x281c1d0804501ba 0xc0118a090066 0x26f40ff89cf1402))) (q (q (w 0xcea011c31913da 0x2804001801f16d6 0x281c07a81ff139e 0x14643b8401fa0ca) (w 0x2dac45b86cd15fa 0x28243bd8d5b0e66 0x41941018a07003e 0xc01189dd01ea)) (q (w 0x444f689bd03fe 0x8e5b5825e803f 0x17d4303860d1cd9 0x2e645b083eb07ca) (w 0x2e143938b4111fe 0x80c0118a070742 0x7fc4e78a010006 0x3cfc11a848e8067)))) (q (q (q (w 0x22cc45587e510c6 0x249406b86a10a1a 0x26bc4e785530046 0x97a011c5f31b32) (w 0x143409289250bbe 0x2e645b086070a0e 0x281c3d083a10e4e 0x37407880e10046)) (q (w 0x7fc001875d0066 0x7c4d789ed137a 0x13fc0d48ed68047 0x18c323864d0c06) (w 0x80c3da81711152 0x273c0ff80550742 0xfd2019c0110006 0x428c21386751d8a))) (q (q (w 0x22cc45488551472 0x7fc50080030116 0x282419e8a070742 0xcc06e8011135e) (w 0x8c504833d140e 0x7c4d789ed137a 0x113426c40238022 0x22dc031808d1486)) (q (w 0x81c0f0869f1b7e 0x80c503815f1ed6 0x27742c780f520ca 0x26f40ff80030046) (w 0x3c00f89af13da 0xa72002c939000a 0x441fc400f8022 0x8e00883c0803f))))) (q (q (q (q (w 0x2e92019c01104f9 0x441dc40458022 0x22e008840a80ab 0xb0a068c01119cd) (w 0x4467b411f8022 0x50600889cc824b 0x323a0dec0110671 0x441a841c98022)) (q (w 0x7860088cae83bb 0xb9a101c0111c25 0x441ec42358022 0x96e00882de8477) (w 0x44da12fc01107ed 0x4421f42738022 0xa56008916684fb 0xd8a14ec0110b41))) (q (q (w 0x440d342a58022 0x2660088098834f 0x389a161c0111925 0x444cd42c78022) (w 0xb460088e1a8593 0x3af216fc0111a81 0x441a742e78022 0xcae00888f8860b)) (q (w 0x1a1a0bcc01102f1 0x4423c432d8022 0xcce008857c8663 0x106a19cc0111f69) (w 0x44202433b8022 0xb7600882dc867b 0x1762117c011045d 0x4417f43438022)))) (q (q (q (w 0x46008853e85ff 0x1c9c50481cf09f5 0x254c07683ad01aa 0x26f40b98a070006) (w 0xd2649c8319000a 0x314c0d087a900c1 0x1f943dd82f71a2a 0x1514443887d1076)) (q (w 0x3d4415831908a6 0x273c500887f0e4e 0x2822030c3e113ba 0xe3c21b80610672) (w 0x18e44ee80f51056 0x281c00183490446 0xc1c002879f02e6 0xd02030c939137a))) (q (q (w 0x1eec49c80ed0902 0xc393874b11fe 0x26f40b98a07075a 0x26bc1748953000a) (w 0x68600289bd00c2 0x2722111c79f0455 0x4b44fa816917fa 0x73c73d89dd077e)) (q (w 0x188456285a50802 0x35c0f781a11412 0x254c0768223124a 0xc03089af05d2) (w 0xc1c002879f1272 0x13dc5584061937a 0x2774296857314de 0x2ed44ee41a1800a))))))) (q (q (q (q (q (q (w 0x280455e8334839f 0x1844a98037000a 0x35d2115c00504ce 0x2b143e089fb098a) (w 0x3bcc0d9831d1f86 0x1fe445f806900d6 0x221c4418a430f76 0x3b44e789c908a6)) (q (w 0x281a17bc39f1272 0xbdc4ee81a10456 0x254c01b83bf13ea 0xc6a0d0c0610006) (w 0x277407a845313a6 0x1449c8003037e 0x5941c541bf80c2 0x40bc4d790711ebe))) (q (q (w 0x2e1447f883b0f76 0x15cc2f381c51412 0xe8449c80050006 0x6fc50381cf00c2) (w 0xc0d083bf13ea 0x1912002c93900c2 0x29a40ed80618212 0x58c2a98e11029a)) (q (w 0x68652d8a0882cb 0x6fe002869d1379 0x26f4002816513b9 0x7165d3887e82cb) (w 0x281c59a88fb1382 0x254c07d8003037e 0x120b2c16513da 0x28244de878902ea)))) (q (q (q (w 0x326c173416582ca 0x5943cf857b0452 0x1a4a0b2c9bd000a 0x3dc3eb417583f2) (w 0x5d4072c31901ca 0x2cfc42582631462 0x7450483e910ea 0x140b189cf0aa6)) (q (w 0x254c0fc8319073e 0x280455e81a082eb 0x281a0dfc1f9000a 0x5d64a981bf02ea) (w 0x1b544168b0d0389 0x5d44ee80fb0006 0xdea0bac95302ca 0x41c20dfc0050bca))) (q (q (w 0x98c41d87bb01ca 0xfa45c28b3711fe 0x99c072c319073e 0xc2a981bf140e) (w 0x254c0028163139e 0x166c1088c9a837f 0x7162bd879306f6 0x114c43f41db800a)) (q (w 0x17fc30d851f0a86 0x39450486210f0e 0x20b458681db140e 0x6fc4ee80fb0daa) (w 0x58c4e780030aa6 0x27b42bd816512a6 0x39600289fb02ea 0x4c50481ad2035))))) (q (q (q (q (w 0x14b44a98165003a 0x154c00281631c22 0x8345bf4013800e 0x3dac1f089251b42) (w 0x7e43248b5d0a1a 0x16479b816512a6 0x4c50386031d1e 0x154c0b18e1109e6)) (q (w 0x184c51781530a5a 0x68407289af000a 0x35d2009c9ed000a 0x22fc45485072172) (w 0x220c54e8ac317a6 0xaa45d384530482 0x273c3a083bf13ea 0x7650489dd13f6))) (q (q (w 0x1ee415580250219 0x282400e8a070152 0x7e41cf89cf1402 0x35ca02cc9dd01f6) (w 0x1674409410d8ef6 0x1fe404181af0f7e 0x141c280850d004a 0x2a43dc8e630136)) (q (w 0xa7c0868a070e0a 0xe7c4e78a010022 0x1644ee80fb03f2 0x26bc0a989ed0026) (w 0x144a9816501ca 0x140e280138006 0x84409580ac804b 0x1fe40d781870c46)))) (q (q (q (w 0xe7c0018b8511fe 0x24940fa80050af6 0x1664a989dd01f6 0x3edc1b285ff00bd) (w 0x16450486210f0e 0x89c0128a07205e 0x3944d7815302ca 0x2b1400280130af6)) (q (w 0x15c483f8aca8027 0x960a685350322 0x280406e877d1c71 0x5fc082864480b3) (w 0x191410f405f8306 0x20e02f814702a2 0x3ecc35a86bf10fd 0x2ad458b86750e8e))) (q (q (w 0x21f45868a5d11fa 0x3fea04dc727139e 0x285a056d08f150a 0x2494301850d16ee) (w 0x14243228079004a 0x15dc4ee809b00b2 0x15a45038727015a 0xc4fd80050026)) (q (w 0x180c2868fb08137 0x191403c8025124a 0x23ec4e080590a12 0xf84218838f0e96) (w 0x2774183821b0136 0x281c39380ad0aee 0x27ec00280130ad2 0x86c041409b8006)))))) (q (q (q (q (q (w 0xcf2041c0050026 0x26c50480e58f12 0x4c00283070106 0x12c2f14083937a) (w 0x12e1f48b810372 0x36fc06e863308c9 0x12c4d7804d003a 0x22ac41d8a9d10c6)) (q (w 0x58432688b31152 0xc2a980b716d6 0x20c50489fb1402 0x4c102857713ba) (w 0x94322401d800a 0x285c02c86030b2a 0x23ec2248a5d1382 0x2e1405689af11ea))) (q (q (w 0x281c1d0872704d6 0xc2a98205003a 0x2824041801302c6 0x142bb89dd13f6) (w 0x1408a8c38803b 0x2a74025404d8026 0x193445988a91076 0x281c05b8b6b02c2)) (q (w 0x81416d89af04d6 0xc2a9804d13ba 0x4c00281631402 0x20c4fd8a09003a) (w 0x3c1c14e88b6803b 0x12e6ad877b16d6 0x3ee45e5866f0edd 0xe8445988a906b6)))) (q (q (q (w 0x13625280fd0632 0x29c4e28575017d 0x18d45d8822f0d3e 0x3742ca89ae80b3) (w 0x1a844548445009a 0x281c1d08059124a 0x2ec401286450096 0x154c102814d0c6a)) (q (w 0x4c0b18a010006 0x15dc4ee801d0106 0x3742524025800a 0x12c3228a0702fa) (w 0x296c5d8912313ba 0xc102814d0c6a 0x740418013000a 0x38e2001c9ed004a))) (q (q (w 0x53426b817d04ea 0x4c10e857b04fe 0x310c322401d800a 0x188c58a801d20fe) (w 0xc009821d029a 0x21d2001cac5000a 0xdfc0014005873e 0x35c0f781688007)) (q (w 0x64c0074013924a 0x24940fe81ba803b 0x12746b88a52804b 0x5aa025cc151e76) (w 0x35c4067404d8622 0x1824812849d1f86 0x16623781ff0a4e 0x20e3ed871520d9))))) (q (q (q (q (w 0x26e001893d13d1 0x28243648d83116d 0x3b40f9809b0c16 0x27b42c6895303ee) (w 0xc4f481730712 0x349a04dc9bd1272 0x447425f86851eda 0x1c9c18c835f0702)) (q (w 0x2112053c9ab1472 0x18c1f8869f0472 0x72056c16d0ada 0x45f44e88eb50142) (w 0x144c0528c2b1c6e 0x45f41828840803b 0x1a2c0ab8431116e 0x2b406e801d0222))) (q (q (w 0xc5405389af1862 0x423c49286d907c2 0x392482a89ab142e 0x229c48582090972) (w 0x20ec3f287bb1472 0x222c5168b7b12a6 0x182c0938ddf1126 0x24e44de8a01139e)) (q (w 0x11bc04d8a070e4e 0x7600189e913f6 0x16bc28d805b05c9 0x35435e80d707c2) (w 0xeb459682cf07be 0x2824393895301da 0xc1c18c879f140e 0x28600189e91272)))) (q (q (q (w 0x2be460c84971d95 0x29e0b687dd0fb6 0x2b624f850f06ad 0x198c41d85931a4d) (w 0xf444fa889307da 0x244430183bf024e 0x3f3c18c8a01139e 0x38407880030e4e)) (q (w 0x2e4c5ea40b79272 0xcdc45b80971082 0x29c06e80b70a2a 0x24e4183846f01ae) (w 0x179c056800313d2 0xa3c05340978f3e 0x25c28d8357016e 0x24e418380a10bce))) (q (q (w 0xc4f489fb08de 0x25e3cf8a09140e 0x35c0098083059d 0x20e076800313d2) (w 0x24e404183150445 0x28417489528143 0x27b453a8097135e 0x26c50389bd003a)) (q (w 0xc4f489fb08de 0x4074221401d9412 0x20c44081f313da 0xc4f480ed075a) (w 0x1a2c32040839272 0x180c06e89ed144a 0x1bac88480a71e02 0x35a445b8055051e))))))))) (q (q (q (q (q (q (q (w 0x20c4a98209099a 0x27a42378939060e 0x101c36487890006 0x35c2868be88107) (w 0x7cc4f4846f124a 0xc541098288812f 0x24e40768003012e 0x407428a878a812f)) (q (w 0x8f432040a18d92 0x3430189d1144a 0x30c4088825b051e 0x27b42c6809712a6) (w 0x26bc02e88b70142 0x743c486c90106 0x27ec237809b140e 0x24e400189bd13d2))) (q (q (w 0x1e7c660400d958a 0x27b453a902d1452 0x2441f98839105a 0x24e407a89bd135e) (w 0x7600189e90de2 0x3d42df87bd0595 0xc4f486f11272 0x29d43cf84a280bb)) (q (w 0xffc02e808393da 0x26f400689dd003a 0xc1c65d80b0801b 0x82402a8430803b) (w 0x249406b86b080ab 0xa2454a8213062e 0x171c0f98a1b1412 0x281c02a8953075a)))) (q (q (q (w 0xc1c1b68269003a 0x4dc4d783ff025a 0x27a44de8939001a 0x26bc1ff80830006) (w 0x27a449c800d026e 0x2832006c9bd0006 0x1f6c57c8a2d14c6 0x42bc831401d8fba)) (q (w 0x325445988a70bea 0x740b88c131f86 0x4d407681ff0c16 0x25da00ece6b0262) (w 0x74504877b1b06 0x26bc50089cf10ee 0x24e40068e6b026e 0x409200ec00313d2))) (q (q (w 0x22a47e18c051e42 0x281c18887b702e2 0x3b47358131003a 0xc4f48a01139e) (w 0x7649c800d03fe 0x32b202ec40f0485 0x18940638f6919b2 0x1de410384ff065e)) (q (w 0xefc4fa8663004a 0x288c4f4846f139e 0x10245f8408390ee 0xbec11780230e6e) (w 0x4f430589af0106 0xcb2011c1ff13d2 0x2824041cd831f96 0x281c43b85f30046))))) (q (q (q (q (w 0x1a41888c208047 0x1274025909f1ae2 0x286c1dd8c150b86 0xe840ff87270c16) (w 0x4dc2568eea8097 0x13341d083190182 0x11bc293804b1412 0x280400189e903fe)) (q (w 0x3483289dd139e 0x27ec00e89531272 0x1360ff804c8123 0x118c0f8917d06f9) (w 0x22dc3748c1f078e 0x30c420984cd0292 0x18c34880d6812f 0x27d430180968137))) (q (q (w 0x1342cc8a2501ba 0x11bc0ff8a01139e 0x2824266809b13d2 0x1634011906513ba) (w 0x744a9800d0006 0x4162026c93913da 0x141c45b8b610dd2 0x180c02c84b30b86)) (q (w 0xc4f48a01139e 0x277426683a103fe 0x254c49c800d20ca 0xcbc3484059803a) (w 0x4c402c8025012f 0x26bc618804d026a 0x12c50484cd0122 0x8c83289dd0a4e)))) (q (q (q (w 0x28044e7801d12a6 0x344f681ff0b1a 0x27a44fd846f1272 0x6aa00ecac50006) (w 0xf943f687af031e 0x1b450490af0c1e 0x26bc57c88530b56 0x4d409887dd0fc6)) (q (w 0x39ac2e88225026e 0x28044e7839f01da 0x35c4f48ac513f6 0x180c601892503f6) (w 0x7400188770bca 0x308a011c00d1272 0x8c4a98a1f0856 0x1e4c00188770bca))) (q (q (w 0x8e5038603003a 0x2be45168a630ab1 0xcda012c7dd0fb6 0x300c47086f3007e) (w 0x85428d805b061e 0x17440b8892500c6 0x4dc4d785ab004a 0x254c01b80ed1cd6)) (q (w 0x21dc2f28939001a 0x27ec237801d0f26 0xc4f48a07158a 0x287c45b40258046) (w 0x232c484403f866e 0x27d46c190011412 0x1c241df87250db2 0xfc36685151ca2)))))) (q (q (q (q (q (w 0x9415280ad05f6 0x743c988770bca 0x27a45038ac513f6 0x3c3a011c0230006) (w 0x18445c283d700da 0x297451c83a10c1e 0x15b43f188530fb6 0x963ee8af901da)) (q (w 0x1b641df900113e9 0x1e1c20989fb0eea 0x23140128a09158a 0x7450089cf0fb6) (w 0x3b444089af0c06 0xc01b89e912a6 0x3401183a11272 0x309c3fb81b2804b))) (q (q (w 0x183c308886f0b9e 0x23c336403f8742 0x28243c382df0826 0x3f0c063807d007e) (w 0x18c10a851b061e 0x5ac0b889250262 0x28044e780250ba2 0x22044d78603003a)) (q (w 0xdc4f4895301da 0x8c1d089390006 0x13341164025801a 0x2774504803f8bce) (w 0xc6409b8447224a 0x24e400189e9135e 0x3401183a1003a 0x3e5415388168097)))) (q (q (q (w 0xafc129404d884e 0x2f544208c370e7a 0x16e20780aa80b3 0x42bc5a08f9514f5) (w 0x22dc02d8295053e 0x1ebc24e84b300b2 0x4b409a909f13ba 0x308406e80f501c2)) (q (w 0x28044e7817102de 0xe843a089390832 0x180c025801d0416 0x183c011800d0e4e) (w 0x16e00189e90c22 0x1d246c683d70099 0x28e452e8853170a 0x16c3ee87db0fc6))) (q (q (w 0x28044e787270c22 0x8c1d0800313d2 0x10ac336404d801a 0xa5202dc7870826) (w 0x1b60d488e122fa 0x18c06b84b70a36 0x12c02d8a09009a 0x9410586031272)) (q (w 0x44740c6404d803a 0xb3457c8a3901c2 0x12bc7e8883307be 0xc6409b8f6107d2) (w 0x25a048c7270742 0x3d44ee8c3100b2 0x3420c893901ba 0xab41eb881680b3))))) (q (q (q (q (w 0x2974429856d1f2a 0x1f8c57c87b50762 0x5b426a87dd0fb6 0x162c32c40a18742) (w 0xcbc052833313b6 0x69c0d48c2509d2 0x164050812d014f 0x183c3088091135e)) (q (w 0xc4f48a01139e 0x67c30180230e82 0x7428d80250416 0x1340fd8925061e) (w 0x162a050c00d1272 0x1e1c79580aba0a6 0x1b2056c51b0416 0x24403189af096e))) (q (q (w 0x2b4504860f0142 0x1340fd89250a36 0xc4f48a010416 0x8c00e800d1272) (w 0x96012819f0c06 0x1d22026c0ab0cbd 0x563938b85002a 0x16c0568c8d0095)) (q (w 0x298c50682ca8097 0x1f743ed8af9145a 0x254c01b80ed02e2 0x3449c800313d2) (w 0x20bc170405b804a 0x1ed41d8885317d6 0x5c43ee87e315f2 0x138404e406d8742)))) (q (q (q (w 0x1f1c4d580b90176 0xbcc425885114ba 0xf941f58815094e 0xcda048c72703d6) (w 0x24449280590d16 0x205414f84ef00fa 0x27743d787c30bce 0x3d407880e10f46)) (q (w 0xfac1f2806d01ba 0x28044e78c1503d6 0x82c1d087410832 0x26bc393801d00b6) (w 0x24e4011802514a2 0x16600189e9001a 0x5548be832f096d 0x24610580a680db))) (q (q (w 0x42441a382ad0369 0x2be451c83b1163e 0xca44d5409d8742 0x24141eb8a0d2196) (w 0x272050c84d1116 0x14842db80a101ba 0x30c40e389dd039e 0x3da4061832f03b2)) (q (w 0xcdc26b84b3011a 0xc3c03680910c4e 0x1640fd89250a36 0x273c3938a51135e) (w 0xe8449c800313d2 0x82c012800d0046 0x12a02cc01d00b6 0xc02c8a090c52))))))) (q (q (q (q (q (q (w 0x16c00e800d1272 0x23fc869887e8097 0x7ac3d790af0bea 0x254c01b80ed0cfa) (w 0x941d08a01139e 0x24e4025806900ce 0x34393800313d2 0x18740d340598046)) (q (w 0x16434881a900da 0xc4f48a51135e 0x18c012800d0046 0x24e402580d70a36) (w 0x40742c54059803a 0x110c795841306f2 0x294c4d7812d042a 0x254c01b80ed1102))) (q (q (w 0x8c1d0800313d2 0x35c28d8025001a 0x28243c389390096 0x132006c01d00b2) (w 0x341108f690bd6 0xc3c02c8a090f0e 0x12c03180d70a36 0x3649c8003003a)) (q (w 0x10d200ec5f30105 0x83c203803b01a2 0x32011c77f15ca 0x281c012c9bd0d3a) (w 0x12e0ab826c8077 0xb5c2728c3d0651 0x2a9c093855f1876 0x23f45168a5d0f8a)))) (q (q (q (w 0x273c2e38b3511ea 0xc4f48a090c16 0x1b0442b8322809b 0x285c8478d4b10de) (w 0x28e4432890b0e92 0x49c445888f16f6 0x182c50089cf08de 0xb2c393800313d2)) (q (w 0x170c02589250a1a 0x14dc50485af0b66 0x4540bd814b135e 0xc1c741804d12a6) (w 0x236a025c00d041e 0x1d2c47a8a2d024e 0x5ec136801b0096 0x27a4305820f139e))) (q (q (w 0x45450487270006 0xc1c741804d12a6 0xf24513404b801a 0x14c45f0854f038e) (w 0x16bc5af40598322 0x1e4492850d00b2 0x83c08a804b0c8a 0x1c9c00189e90c16)) (q (w 0x3a0c02689531412 0x17a025c00d060e 0x27742c383250102 0x282402689530096) (w 0xc4f4820f1d06 0x12e183863b001a 0x26f2026c30701c9 0x2822025c03b0096))))) (q (q (q (q (w 0x281a02dc5bf1522 0x36240bd40238046 0x191403c805880bf 0x27744a9811502f6) (w 0x83c2d785bf0b8e 0x1cc4924059801a 0x2a9c321850d0682 0x1d2c47f88fd0f76)) (q (w 0x3a0c504860b0e4e 0xc4f48319060e 0x3401d8059041e 0x19e4de804b025a) (w 0x2774492807900bd 0x254c305844b21be 0xc1c74180551412 0xffc1b680d304d2))) (q (q (w 0x26f41078067135e 0x27a4006804b025a 0x16201dc03b0006 0x58483c85af03aa) (w 0xeb44a98115186e 0x285c4858aa713ba 0x34107843107c2 0xec1c789bd060e)) (q (w 0xc940128a070c16 0x9600189e91412 0x97c04c86cf1d41 0x10cc17c81ed07c2) (w 0x182c5038cbb03c2 0x16ea025c9bd060e 0x12c1d6895307fe 0x3401289af060e)))) (q (q (q (w 0x282401d838f137a 0x32012c00313d2 0x8e01289bd0046 0x8c1d6804d12a5) (w 0xec4de800d004a 0x7e454680048047 0x3dc3969016804b 0x1a4c0f581290a0e)) (q (w 0x7e41cf8005004a 0x4ec09c83e90c16 0x2e2c3004005906a 0xefc23340258402) (w 0x1a44042852f0a9e 0xb0c14c80790396 0xfa43058025124a 0x281c43b81150be6))) (q (q (w 0x28040028953040a 0x8c00189e9139e 0x429a012c00d1412 0x418c2128b8105e2) (w 0x22cc45388551076 0x1a4449282010c02 0xe445f08c370c8a 0x182c012838f073a)) (q (w 0x17cc41a813b07d2 0x8145038877022a 0x273c500800512a6 0x2824011800313d2) (w 0x4ec1a54005801a 0x1eec41a9071067e 0x3d045ae890d0346 0xc641f480050742)))))) (q (q (q (q (q (w 0x182c011800d02c6 0x1600189e91412 0x27c012c1090871 0x1e4062817b0077) (w 0xbbc49284ff041a 0x229c21186010c96 0x282430590631096 0xdb412e8c8a8097)) (q (w 0x940bd404d8296 0x1804492820d00f2 0xdb4069804d114e 0x2b144fd804b07c2) (w 0xe7c22589dd0296 0x2824305802303f2 0x144d7800313d2 0x30c4267404b801a))) (q (q (w 0x13608a814b040a 0x8c237827b13ba 0x26bc00189e91412 0x12c4a9800d000a) (w 0x42a445940058596 0x16bc5c786a11e06 0x7e4002877b05a2 0x12e3018023073e)) (q (w 0x131c7c680f70edd 0x2b5442a87b51796 0xbc445988a90e56 0x22bc3508b6105e6) (w 0x273c0258a070b8e 0x26bc1cf81f91402 0x27a430486050046 0x36aa025c50d0006)))) (q (q (q (w 0xcc428980a5005a 0x1dec6c182d1171e 0x180c0cf8005061e 0x27740258925041a) (w 0x3400189e90cba 0x1560448516805b 0x13fc16286bd170d 0x16627480870496)) (q (w 0x1dda02fc51315b1 0x22dc39c81250df2 0x15402c82c900be 0x171c03c820d033e) (w 0x108202ac30f140e 0xf840c381b10fe6 0x15d40f481e300fa 0x23c28b4059813e))) (q (q (w 0x6640cd800f116e 0x116c0f481e50146 0x408a02fc079041a 0x2be451090251c56) (w 0x4ec42680f70f52 0x1084027829f0e16 0xf841648b951e3e 0x1640e980c900be)) (q (w 0x171c187805504da 0x8340168a07049e 0x273c301804b124a 0x1420c800d1402) (w 0xc641cf81f9033e 0x8c4d7865d13ba 0x3c0a016c00313d2 0x16bc5c78b8d07c2))))) (q (q (q (q (w 0x1dec6c18fcb05a2 0x1eec19090228097 0x4e409d83590542 0x2e345548b4b1166) (w 0x281c2e38dfd1d02 0x28044e7802d0096 0xc641cf81f9000a 0x8c4d7865d13ba)) (q (w 0x307a016c00313d2 0xda438d90fd0df2 0x102025c14b0826 0x24c4ee811908c2) (w 0x12c3018fcb07a6 0x9c403b824b13f6 0x2a5c2ab801104ba 0x3401680118296))) (q (q (w 0xe7c00189e9000a 0x19fc552402d8046 0x21da020c1f90b8e 0x3ce4213401d803a) (w 0x8c2025c3a11f1a 0x35740808529200a 0x2be48388b63004e 0x212c4268a31145a)) (q (w 0x20943e588070096 0x182430283a1204a 0xe842e1818a804f 0x13e03c86908097) (w 0x2d8c63284711a75 0x229c3dd8a2d20e2 0x2494013864b1166 0x13340b0804b009e)))) (q (q (q (w 0x58c50089cf0a6e 0xb44a98005001a 0x8c00189e90742 0x8c337887e804f) (w 0x38cc81282b48097 0x222c454911b1e42 0x14842df84a50096 0x28044e7802713ba)) (q (w 0x281c011800313d2 0xb44a98005003a 0x446200ec9af0006 0x222c0bf911b025a) (w 0x12c06e80e91066 0x1bc42df84a501fa 0x13344ee85870a42 0x1400689cf009e))) (q (w 0xb44a9863b13d2 0x7b44d783190006 0x8c00e8201124a 0xb44a9804d003b) (w 0x27801a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1761333),(2,139654620520501),(4,1026939476591665204),(5,7674683292164526555269),(6,16644243509),(7,12483674284),(8,77078171409736020783718460),(9,84633957606618893104889876),(10,517250301749823222766139517874676651491356),(11,76472970765273749857050711),(12,100609676443681),(14,136351656452149),(15,12953575596),(17,136345951928373),(18,117108257235078),(19,136353736826933),(21,1139536065151549495),(23,463926292795531286),(24,5792966772361092284561),(25,103915527053364),(27,1116978479695929377),(29,959350843269849231),(30,972885831676248197),(31,1148541614937514141),(32,37782510954693659789369373),(34,106115557081140),(35,139103321989175),(36,14351864157159685283844),(39,119857304772753),(41,100617260548231),(43,1013427027905290373),(45,628948497969912202083290284054),(46,12282355862),(48,117108257235081),(55,9731907719),(56,10268778631),(58,9731907717),(59,10268778629),(60,10268844169),(61,12752183431),(63,7241082702925541322189292259483673),(69,140200551833772),(75,1117012564892598417),(77,1117012564891607049),(84,37782068079683264107937804),(90,2576128489249363464843607927070744),(94,103915459944500),(102,12953264180),(105,12282290311),(107,136349105725449),(108,614065412278549587094468706369),(109,103366039732276),(127,1148544363515281623),(131,84122639949876),(133,86321663205428),(135,117107988783156),(137,97867541938228),(139,84122639835188),(141,117108257234996),(142,86321663090740),(143,139100905914420),(144,7859020123015071555636),(145,117107988668468),(158,38387195238940657437827097),(159,767606847874518221259964350482),(160,140204712845364),(161,10268893316),(167,100615582834820),(168,1117010915356762244),(176,9150566931600635600977),(179,95118292983860),(185,139104865755329),(187,17181450397),(188,123709353599129),(192,1062190941012775680964485652501),(196,139103322169537),(203,106115557187636),(206,983009018435182895615164170244),(210,11806335077677747380245),(219,106115557072948),(220,4685936918815461326880),(222,959364588843016244),(225,139100503253044),(228,140200685862964),(230,103365100077108),(232,41408107677786795868889108),(233,9798992004),(235,118209782014004),(238,1148557006153965620),(243,11074052148),(245,38387896201692564689485856),(257,8523395679932774531204),(267,103364361756724),(278,9408852909568586104989),(279,1523889),(281,12282388532),(282,67103500263154165560295572),(283,14020088499305101885472),(285,9335183005420361007156),(290,1315079681447600132),(291,1148541614803312797),(292,1148542163887808564),(294,15369347237),(296,3800421130838347137049),(298,4095636594410358448172),(299,104465886789684),(300,139100905775156),(306,103366375276596),(308,12282355879),(310,136349710737540),(311,14631420108),(312,15503646887),(313,12819292332),(314,118761685901447),(315,1531271707766267929),(316,100615381483572),(317,4685909891720541683777),(318,1148513574035103796),(320,100615582826633),(321,7140250064340820585500926894383129),(322,96768164659336),(323,5030582340310521598293271306829849),(326,4685909891720541372436),(331,549486988999696413),(333,8707732500884695056524),(343,32945590051500394952376348),(344,1013427027099984005),(345,1148524020133707828),(346,12986944728738264948768),(347,3579091736499086163988),(348,140200014716980),(349,968391031027605556),(350,97868145918004),(352,76169411045731338307141684),(355,1040453574210543748),(357,2031718),(360,140204712902876),(362,9150431837905331732532),(364,103366039478324),(366,7047507517102942773384),(369,4686022490508392587311),(373,9445881505701805949078),(374,1117010918040322100),(381,1450159),(382,7969952807179208827016),(383,106115557154868),(384,118208037281844),(385,1450157),(387,1581233),(388,9335065932174102028445),(389,37783433305404295186980889),(390,140204712501300),(391,1450129),(393,959370087005102132),(403,564567156693471044645457993780),(405,140754602877100),(407,136349240926345),(408,140754602811564),(411,136354543165644),(413,1148513573028438068),(417,1153052362329948346),(422,86321931657268),(425,140202162446388),(430,84122438541444),(439,9335065933273747882199),(442,262462330902642123870004674578),(443,15238051037011849756759),(447,249),(448,1720444882952609847),(451,4685864854624353656887),(454,968374536943902772),(475,968358592548855860),(478,959351393092788276),(479,229),(481,990910129816936500),(482,106115556941876),(485,71282427402458384661454701247846359060),(487,7969961801733610037300),(493,76169411036720840517574803),(494,9408839381174766108724),(509,68623971457932995598547970588594946110),(510,30528956027997583424258065),(523,778587062603543563924094323620244463963240719766211731476),(533,1153045214564819101),(541,9445746381770938777753),(544,58035486799474759088373812),(545,140202833838225),(546,15385147560759206051860),(551,103364630306868),(555,15101075508),(559,959367336212602932),(563,125358017388676),(565,1139500876215558196),(569,139102516387892),(578,968391031631585332),(590,15053020595190753755202),(595,8194885799888424430850827299790865),(597,11806479192864682352657),(600,13023815693936053395461),(602,56497869158019043824793587025449263124),(603,1013396237553041541),(612,7969682573057946550336),(613,8301741982433502363700),(614,140202431127709),(615,720660063086346386),(616,130307430326404),(619,1117016417478754461),(623,38388006841624609830469661),(625,4259929638372809800673419578667973449609592876),(627,63473212974266446591045718230008610878),(628,936843840987472005),(630,11611185204),(632,117110606028852),(636,1148524020133584948),(645,100616522317956),(654,21104029996757999467943174895263260718),(661,1648378493358686254),(665,1148541614736203933),(676,959348643239198744),(683,140200014692484),(685,100616455241780),(688,9335020892328060756020),(691,1261025489527685125),(693,1835104),(705,7969952790684990742580),(706,14093884498193162969135),(708,119998505633616957727252489),(716,20937876489859058136802284616439480328),(719,487343506729533698696953833369639345225794),(721,107),(723,139103322218702),(749,2064508),(750,1139532216055480524),(752,968360241816305809),(756,633896634928799228327806754992),(763,126035128835760413234200628),(764,1013431976379195590),(765,5192928279894140766804487936573492),(767,633901470742785173434417143961),(768,1585320401457127441),(778,463918594066161671),(779,311992929939422362203222278210),(781,77077507516135194125549774),(789,968378385771470900),(792,8117540287063797243956),(795,123709689569484),(802,10268852361),(811,1013428677709635731),(813,140202833535129),(816,139103322153113),(819,15436906723),(827,15385147562958229315620),(828,19949084011750378711433225),(840,119857304707208),(848,1585320401322909713),(851,1116978479696093205),(853,77379960255388397843382447),(857,4612140935321771155488),(858,314470321470415540720478142508),(867,1639378441399271468),(875,1135037413527748797),(880,1753174),(882,140202833731774),(883,2535563672762512274618839613325341),(887,1603336999258169389),(888,8322211925),(891,1022569605905532871670086443017),(907,1927607717301207090),(919,15385156547615750807578),(937,4516380041379105864276142906638129327247818784),(950,68916815471344631917691028),(974,1013428127953821748),(978,869298094457880736),(981,9445881507354093748381),(982,1751958533056086060),(983,1823994134176776196),(989,3547445),(1001,3186967),(1007,3449113),(1009,3514649),(1010,3547417),(1015,3350811),(1028,117108525670452),(1032,1783483730447679532),(1033,14352044320389790793794),(1034,1819512527466643500),(1035,1842030525603495980),(1041,14794766178158820032578),(1042,14942340130748496445506),(1053,3547447),(1054,64382863906313925882445969),(1056,8080633258976881049740),(1066,3547457),(1073,3449161),(1074,3481929),(1075,197367706468360),(1079,14610298737421724516418),(1080,1878068121400131634),(1083,139104865665236),(1084,2576106205723566224386490624090137),(1087,2031716),(1096,37783433354946641343717405),(1117,15385071001765033975876),(1118,3121509),(1119,3481957),(1122,3383655),(1132,7261414630130764430353781572075586),(1134,1585320400316006429),(1136,936844940499099784),(1138,1860053722890649650),(1139,38388006895679900456771609),(1163,314474552710833743065242067006),(1181,999920074092650643),(1185,9445746394417000456352),(1209,8301827550826086908040),(1232,38388006841633956350369812),(1247,172884213794315999365151217887529065201710),(1251,1010196854899879905402200621122),(1252,12544240884268098887705),(1253,3579051200253008257049),(1271,554002134573219925),(1275,10330469431197724491796),(1276,115759333264102050753159255),(1291,1720444885033271358),(1293,38388006895682650913603616),(1294,1878069770868924493),(1296,3416421),(1302,3383639),(1304,3383607),(1308,3416445),(1310,1589839396126687324),(1311,37783433354953239219109920),(1312,37783433323428041827393568),(1313,27808430103891370167140360),(1320,38388006882169101775986713),(1326,3383679),(1340,1927609368179474524),(1341,37783433354935644885319712),(1345,29319919505397767626555414),(1356,1878056576125411364),(1358,3416405),(1363,3514721),(1370,1720444885033402430),(1374,314474552821352054828417941533),(1378,231),(1380,2951785314162053398536),(1385,1153060608666992819),(1386,262470492037476332793191841836),(1398,1603336996103946245),(1408,2793781),(1411,4612235510914549817373),(1412,2251609936497299083896645445173292),(1414,3514709),(1417,8301994186211859808392),(1419,1720444883154198590),(1424,1148541614534819993),(1426,1261043631469543441),(1436,11437553318590417354790),(1437,1855518784765788192),(1440,38388006873149807692054560),(1451,3579082725450399875080),(1456,37783433305410893599178784),(1461,139102919516317),(1462,11806488200064608370720),(1465,42540427780243015090040092231427325960),(1470,2810167),(1482,4612235510912603635741),(1484,37783433305411993916112928),(1485,29319919527919614054105110),(1486,14905446628856040898589),(1492,1531279404817883218),(1495,125358352932996),(1496,9408839379524223475862),(1497,96717644530288697423372305),(1516,29319587432472646057697300),(1530,3579082717201176887313),(1537,1139534415682830481),(1538,12987070831177568067609),(1545,1002816059063645395572853194758),(1548,15237402456538739040278),(1549,38388006873149807557795872),(1559,1126024165952250003),(1560,117110270566547),(1563,8080633274370245238932),(1573,11806479192864883712025),(1583,986407079945412756),(1591,8523409190731657134287),(1593,1117010917370028164),(1594,38386973855493776128262164),(1596,4685936919365754150934),(1603,3984951637364395507720),(1604,968389378672681031),(1612,1117016417277452492),(1617,2515281262251981731506388558430236),(1618,972865490711134341),(1625,14647012062339038109700),(1631,1535796200598241372),(1634,7674638256168252801159),(1636,123622995615119366364069913),(1646,1612345298226176038),(1655,12544348966810663952413),(1656,118209782366271),(1664,1270064574820999191),(1670,207993875794555024665588318212),(1671,38388006895683750760792096),(1672,4685909893919564873760),(1674,1396149973036507155),(1677,12987079838376621506589),(1678,12987079838376621940768),(1686,1153061709118554319),(1688,14942159953224739758086),(1689,62870636594536924620849285),(1690,14094708658021262041135),(1694,3137817),(1698,1711436584052023325),(1699,136353871487108),(1700,1720444884831576111),(1701,2576128490155799620174094440783916),(1706,59153161081313119090358125309091921969),(1707,11806353092076257116189),(1708,1639378441399271473),(1712,1396146124343336982),(1713,10367633169960086642720),(1714,14020088501504192159789),(1719,1612345298024915023),(1727,2150098845719558013830939430526982),(1728,107606942186589563183054925),(1729,140204712829133),(1734,11806488233050628382752),(1737,1477234008655077393),(1738,1585320400853245984),(1741,7674714826158011121799),(1745,14093884496543492988990),(1747,1720444884026351671),(1753,3910970979345934680080),(1756,1531292599561445461),(1767,16711680064),(1769,8412688192243149996164),(1774,2924897),(1778,122408425186410819356295234),(1780,38386973864499874327928857),(1782,4612077878327770497053),(1788,12987070831177568526368),(1789,12986944723789791100945),(1790,12987070831177568362525),(1792,3579091726050168807432),(1793,1603340847884836949),(1798,959372834509135924),(1800,119311306506264),(1802,38387896273767753061204000),(1804,20937876497285489741964483696322510914),(1813,1603350193599430733),(1814,108211847827261846859669536),(1820,1116979029519540358),(1823,107605171299158485925003268),(1829,139104932864215),(1838,29319919527919614859411478),(1842,15237573608719084118071),(1856,309514329740872988338164072470),(1857,140200685994137),(1871,38387896215219308503482400),(1880,3800484189481279455252),(1884,210561845985288),(1885,1013427027301343385),(1888,3579078225696647258134),(1889,4612122917624860639254),(1894,990910679573217413),(1895,27808430103891370167156756),(1896,3579051193653321211926),(1897,9445746396066469290144),(1898,12987070831176628543513),(1902,12544222866020157857817),(1904,67),(1908,1126026365982359730),(1911,14942245541958624911366),(1914,3579082718850914066440),(1924,51509349614293674749765282574907785220),(1925,9408852906269715611783),(1936,1585335794821341216),(1946,1040453574143393927),(1949,436896997912608790),(1951,1261061223655587857),(1952,115457101809195093984813111),(1966,11437553318590417354774),(1973,120411020517526),(1976,8302007697010741919892),(1986,1013428675696337044),(1996,38388006945224996063715360),(1998,38388006954232195318456352),(2015,21103644608692608973194863281422131204),(2017,1787965337627672585),(2018,1603336999258464292),(2022,123314344747336099095494722),(2026,16711950551),(2033,314473646274561299195126587417),(2042,103366039601204),(2049,118209782268051),(2057,8032705751221024314995692940820509),(2062,1117016417478811854),(2071,123709488275639),(2073,1878056576125411410),(2081,84122572824711),(2093,1315079681447600149),(2097,15237582618667923464254),(2100,4612235513112969232461),(2101,4611978784842451255318),(2104,11363757335096324431892),(2112,1531279404348096532),(2122,46525130010744942251767831228198420505),(2130,1585320401457242144),(2142,63145470000283397004500115044417675293),(2145,139101174472756),(2150,9408969986661927780404),(2151,1531279404482338836),(2153,14020088513049668362285),(2158,1040449725517127830),(2165,119688268305299409180672066),(2173,84628017399257081986621460),(2180,140754602934447),(2192,88520954478620),(2222,46246947236024010383204373),(2238,136351724003460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7400280110019 0x9c4ee86f10742 0x16011800313d2 0x9b4264802502fd) (w 0x27b415885810452 0x19ac43f4011937a 0x21f43dd88e5068a 0x3ec4488cef110e)) (q (w 0x1c9c00889dd0a42 0xc6400189e91412 0x254c1c78a07135e 0x1e7c183843b02e6) (w 0x26f400289ed001a 0x26f400683071d06 0x27b44de879f02ee 0x1dc1364011800a))) (q (q (w 0xec0bf401d82fe 0x1604187807912e6 0x3b4c64c40238422 0x16043c38b211286) (w 0x407432c40258422 0x25cc01181df014a 0x249428d830f00f2 0x945048abd03ea)) (q (w 0x28041088661140e 0x27b42c08011135e 0x1962011c00d000a 0xe419b88411932) (w 0x179c10e858100ae 0x1912012c1151d76 0x941368b130cae 0x3400289ed0b02)))) (q (q (q (w 0x433a011c02312a6 0x9637890711602 0x18a411681950469 0x1af44f788e4804f) (w 0x2ea4374834310fa 0x9c2d784d70c9e 0x27d4331802501ba 0x44842908bb1077e)) (q (w 0x1e1c3148ac513f6 0x340b180b51412 0x144f68a01139e 0xc640088ded12a6) (w 0x8c4ee86f1135e 0x21fa012c00313d2 0x27ec012812d005e 0x277400189e9158a))) (q (q (w 0x17fc26b40258046 0x1e1c31480250f56 0x2d46f68a0912a6 0x8c4ee88770de2) (w 0x58c4f48a01139e 0xc00289ed001a 0x464d780110632 0x8447c2806105f9)) (q (w 0x4400289ed0b02 0x3ac44fa4023801a 0xc0c142823f049a 0x38e4069836d04e6) (w 0x44848ae895302f6 0x14840028727052e 0x27ec01189dd0de2 0x27a40068011158a))))) (q (q (q (q (w 0x196c50440038006 0x4400289ed0006 0x34008814b001a 0x19140a282808007) (w 0xe00680110006 0x74a002c15b03a5 0x155c0ad855702aa 0x46096802e801b)) (q (w 0x1a42011c6f70921 0x9603a80851082 0x74a001c37f0005 0x7cc1e54025804a) (w 0x9a41b340279dc2 0xe65b58308805b 0xee2b985e506dd 0x2092025c5150c6d))) (q (q (w 0x237468d8de5214a 0x187c2f4404d83f2 0x177202ac26f0dae 0x170c4e340578bde) (w 0xfe314803e80b3 0x169a027c4cd009d 0x20f4137405f814a 0xc22b4061986e)) (q (w 0x1b6001812080cf 0x1b9a039c0031c19 0x16bc6b1407d8db6 0x3c8428f8ad50c62) (w 0x3064459855d07ce 0x5bc3ed87e5145a 0x254c4048c5f0136 0x154c2c68a011dc2)))) (q (q (q (w 0x3cec761906b02c6 0xc4f6813703fe 0x20e60c8b3a8103 0x20447848b7d0b11) (w 0xe940b7856702d6 0x3b8460c80830fb6 0x216237813720d6 0x4252043c82105e9)) (q (w 0x60453c40899a3a 0x16c63a83ef055e 0x1d74500813711ce 0x34b202dc0030e4e) (w 0xdd438b408d8dd2 0x6041d2868307d6 0x9ec6878f9d01c6 0x1c9c305828d1436))) (q (q (w 0x23e001852103fe 0x1f7c5538d950111 0x2260ff884f10a6 0x36a048c0030179) (w 0xc08940938006 0x27600181668133 0x3fd2050c00304ad 0xc0cb40a58006)) (q (w 0x2ae00181b6814f 0x2022056c0030399 0xc08340b18006 0x2de001810e816b) (w 0x48a05cc003022d 0xc08140bb8006 0x2fe00183b4817b 0x8ca060c0030489)))))) (q (q (q (q (q (w 0xc86140c38006 0x33e00182588193 0x9e2068c00304c9 0xc01940d58006) (w 0x11600180448067 0xae206dc0030565 0xc15d40e18006 0x39600182bc81c7)) (q (w 0x47a074c0030581 0xc16a40ed8006 0x3d600182ec81e3 0x433207bc0030601) (w 0xc18640fb8006 0x406001814081fb 0x22081c003064d 0xc1ba40098006))) (q (q (w 0x41e0018d0c820b 0x722084c0030379 0xc16c410d8006 0x44600181dc821f) (w 0xeda089c00306a5 0xc1de41158006 0x46600183c2822f 0x8ea08fc003079d)) (q (w 0xc1ee41218006 0x496001827c8247 0x113a093c0030881 0xc23541298006) (w 0x4c6001879c8257 0x132a09ac00308e5 0xc27841398006 0x50600184f88277)))) (q (q (q (w 0x15220a2c0031c7d 0xc2ad41478006 0x52e00185608293 0x42a0aac0030b05) (w 0xc2fb410b8006 0x56e00185fa82af 0x46a0b2c0030699 0xc1e2411b8006)) (q (w 0x476001811c82cf 0x3320b4c0030491 0xc0f340cd8006 0x66001801882d7) (w 0xe320b6c00309d9 0xc18941738006 0x5f6001821682eb 0x70a0c0c0030675))) (q (q (w 0xc82d41878006 0x63600181d68317 0x117a0c7c00305fd 0xc24241918006) (w 0xe001862a8327 0x65e4a9803709bd 0x49208ec11d03a5 0x1d425b4125a212)) (q (w 0x6660b380a480eb 0x1cbc3f78d011eb9 0x2b5424e831f072a 0x68605a81d28337) (w 0x21f445384b50c99 0x26844a941a38fb6 0x7040c241a78d4e 0x14b46e9815502fa))))) (q (q (q (q (w 0xefc08c85770236 0x78c0ca869082ab 0x81c0ae809f00de 0x53401e8dd280df) (w 0x14b408d80e30aee 0xd740bd403d877e 0x3dc0b2820502d6 0x24e2071c14d0256)) (q (w 0xf637089dd007a 0x2d5a095cda304a9 0x3794286806b08a2 0x16440d8e9f05ea) (w 0xb8c40b87ad102a 0x2ad20aec7270372 0x2052095c7270256 0x1820cacf210ea6))) (q (q (w 0x4b449290dd040e 0x2a9c0ca8d6105e2 0x4ac486890b1076 0xa8c1c7815d13f6) (w 0x7fc5b684211b1a 0x254c0588a010a5a 0x1c9c1f489f5172a 0x2bb405e4061877e)) (q (w 0xb4c0b88b390316 0x66c3e687fd1f86 0x3c84411881310de 0x2c5c55a8da321a6) (w 0x28e43ef8aa71a2a 0x214c5188a5d1442 0x184425884d109e 0x27d45ca8a0103fe)))) (q (q (q (w 0x1861df872707d2 0x5c4233801b020d 0x328c09987e50966 0x18345ab8ac910d2) (w 0xa1c2868d930c0e 0x26c2268207124a 0x17cc5b5814b0206 0x281c500852d033e)) (q (w 0x4659401b877e 0x19e44088c1302de 0x1f9468a8d35173a 0xe4c5b682a31076) (w 0x19ca000c3e90842 0x1c2c41c80270316 0x2e743638d491a6a 0x13446e880111aa))) (q (q (w 0xa8c00088b31186 0xfa40ff842116da 0x191c7df8d608003 0x237407581a5173a) (w 0x20ec5538027009a 0x254c000890d1216 0x1844fa8a010036 0x7fc210838f16da)) (q (w 0x404a000c3bf07d2 0x9c46e80eb033a 0x3224247401b954e 0x2494096850d0c02) (w 0x26c226820702de 0x33c5b5814b0206 0x345400d89530be6 0x28c443187df154e))))))) (q (q (q (q (q (q (w 0x4425884f10a6 0x28041f48061140e 0x7fc770852d135e 0x27a44ee83bf007a) (w 0x9c06f801a8003 0x600089bc8037 0x3dc058806f0049 0x600089ec804b)) (q (w 0x9e09d810f03a5 0xf605b80bb03a5 0x1360af818d01aa 0x2ec030c16b0131) (w 0x74c05b80d48133 0x27740c6809918e6 0x9a000c0010186 0xdb413480d301da))) (q (q (w 0x9e061818704e6 0x1ff2000c00113d1 0xab40c5813f0fa6 0x22ec54c87150a4a) (w 0x114c54e853d0a8a 0x36e450e84e6816f 0x20040a240bd953a 0x18c2df8ef481ab)) (q (w 0xc40bd85db124a 0x3dc0b2820501c6 0x24e40a689f508a6 0x20ec05b40df877e) (w 0x68205bc8b31152 0x31c0bd809f006a 0xc3c1068079018a 0x193435084ff124a)))) (q (q (q (w 0x37c4a985c1016e 0xefc49c814d13ea 0x3dc0b28030806b 0x7e41008953124a) (w 0x26bc1f4814d006a 0x1c3481940319272 0xd674f86471152 0x27e10085e11249)) (q (w 0xc64f680310001 0x35204fc165013d 0x2a6445d87af0cd6 0x3e407380651442) (w 0x1a841fe8b571152 0x114c0fc85c10a1a 0x74c27f8cc480cb 0x37405a80b917b2))) (q (q (w 0xc3c03c820d02f6 0x114c0ff8e00816f 0x25e04b89248173 0x3dc5b5809b0172) (w 0x14aa05cc3bf13ea 0x29741458da71c06 0x1f743ed80bf1442 0x10846648d590546)) (q (w 0x210c46a88df084a 0x18346f280891f9a 0x16fc2de8a070172 0x7fc1f489f51402) (w 0x352205cc3bf033e 0x127456a8cc91a7a 0xa8c39386b31b1a 0xfa40448421084a))))) (q (q (q (q (w 0x7fc77a408983fe 0x281c5b5809b012e 0xd430680f70112 0x34445008ee10172) (w 0x114c4d783e903fe 0xd64f683bf13ea 0x2b543d784b11bf5 0x17040ff8393173a)) (q (w 0x7fc20b88788113 0x3b4205cc3e91bd2 0x22456a813308b2 0xa0a044c3a30726) (w 0x214c54e87df154e 0xbd205fc84d109e 0x34d43d680891036 0xe4c1d180bf084a))) (q (q (w 0x28c452e8d150172 0x17046f4860d0346 0x344401a89530d4e 0xfa4018816303fe) (w 0x26bc50089f513da 0x26f41df8ee10002 0xe140b6800e8063 0x74c05a8115015a)) (q (w 0x274139403582fa 0x57c07b836903a6 0x2492044c18d0186 0x114c4a98065016e) (w 0x26f40c680350066 0xc0a989f5139e 0xe1df893902e6 0x21a01ac0c319e1)))) (q (q (q (w 0x108c2c28de50166 0x2d8442689050976 0x1c9c1d384450152 0xa7c0c389fb140e) (w 0xda40a4827304e2 0x170401a8de902be 0x58c04489530d4e 0x273c4f680190006)) (q (w 0xc406185a3137a 0x10c2000c9e90002 0xe0b38209003e 0x32418387950865) (w 0x21e0b580ac8063 0x2a609d814703a6 0xa00dc7e50035 0x21a059c16d060e))) (q (q (w 0x1ca043c1d30176 0x2c40cc40b38166 0x21e09d8086816b 0x5b43678ad30125) (w 0x3243ca8031003e 0x2e6085811c8127 0x1bfc13780950535 0x74c6a382751ed6)) (q (w 0x3dc2c7816d013a 0x59c059800302ee 0x4a001c307019a 0x84c6098d31025e) (w 0x1b043f28431102a 0x28fc45983e107de 0x273c6028a170702 0x7cc4fa87271402)))))) (q (q (q (q (q (w 0xefc2e380cd1272 0x38ac6ee8f208027 0xebc1cd8816812b 0x23fc00d88fc8167) (w 0x25424e80b30e96 0x3cd44fd866305c6 0x4c30186070c1a 0x27d43938a01139e)) (q (w 0x171c066893903e6 0x3c82009c3bf0086 0x4a00dc6bf147a 0x24e460288a714ba) (w 0xcbc6cd4013819a 0x10e27f850d124a 0x181c79a84e313f5 0x28044e780130c06))) (q (q (w 0x24e40f985c70036 0xefc4fa8727019a 0xebc1cd88c514ba 0x10c76a830b114e) (w 0x24e4393813b010e 0x7a2009c52d019a 0x84c051800b1a8e 0x13fc2868603124a)) (q (w 0x29c1858b990806 0x1c9c009838f008a 0x33449c81f3060e 0x27b400189530b8e) (w 0x32fc76e400b940e 0x4e2e384590d7e 0x13a44fd8d470405 0x10c455a801f0d6a)))) (q (q (q (w 0x180c360838f1a96 0x346c6a287470e96 0x297445488fd180a 0x2c3427f85010426) (w 0x272c492887d153a 0x163c22983fd1392 0x2c4ee86a70026 0xc4a981f30b8e)) (q (w 0x24e450089cf060e 0x281c4fa8727019a 0x27a407a83bf13da 0x24c00040038002) (w 0x21942cf40018006 0xdfc0004003918a 0x2e52e80bc8003 0x410c47080ed0151))) (q (q (w 0x13fc4928017041a 0x418c453864b0c02 0x254c4de81f907d2 0x4305811b026a) (w 0x1bc44ee8939077e 0x3d02009c0010bb6 0x4c4de800113f2 0x4f44de401390fe)) (q (w 0x4e16580010026 0x26bc0c8814f004d 0x176c378893913ba 0x245a00bc0130002) (w 0x182c134836d07c2 0xdb408b850a8037 0x3c08481270706 0x5d4072814f0036))))) (q (q (q (q (w 0x3e061811b0322 0x1b74360810510e1 0x343c72e80cb1152 0xa3415a8f9d1f32) (w 0x3c4ee85210b7e 0x2804393860b0cc6 0x26bc00c89f51272 0x5c16583bf137a)) (q (w 0x21da007c0130002 0x45f40008553004e 0x154c43b80c30132 0x4c50389af0002) (w 0x13445d786aa802f 0x286c2d7858d0aa2 0x42405282fb071e 0x42a980990162))) (q (q (w 0x27ea00dc3bf0186 0x37e404788a706ee 0x254c00d89dd0b7e 0x26f44d781ff160e) (w 0x1d0439387a11402 0x4c0078163002e 0xdfc000860b0eba 0x3c0498a06801f)) (q (w 0x5e06689388027 0x2e6c1b883af1611 0x3a045208d0f1c2a 0x182c0f985c71d82) (w 0x1c7c6e9401b8e4e 0x2d40b5858d003f 0x6c4a980730162 0x5c09b8a0113ea)))) (q (q (q (w 0x406685531dc2 0x10e1df800f0026 0x2c405a816b003d 0x1ea00fc3bf00e6) (w 0x26468781d307c2 0x254c06181f30b8e 0x1634004801f135e 0x182c2a98043002e)) (q (w 0x4c000800f019a 0x16fc02d4009877e 0x28044fa89dd0036 0x6e1df81371dc2) (w 0x254c35381f3056d 0x82418387a4803f 0x26bc4ee801f02ce 0x2400980170036))) (q (q (w 0x33420c80010c16 0x43ea000c37f001e 0x18543ed82611afe 0x11bc60c82510106) (w 0x42b54009826e 0x3e2e789be8003 0x5fc0c280770285 0x42c082110027)) (q (w 0x1402e401b8236 0x30c04c81091862 0xefc1bf89f4800b 0x60c652835c803f) (w 0x15ec108814d023e 0xe2022c0010087 0x22f470140398bda 0x5947b8405b8e8e)))))))) (q (q (q (q (q (q (q (w 0x1147ea893880e7 0x2022c0010dc2 0x1bc0e9408380ce 0x9c4774406f80ea) (w 0x14d40ac90030242 0x6340c3810f03a6 0x1db203ac3bf0186 0x31bc01e8ecd0bae)) (q (w 0x14b43118f35058e 0x312047c3bf0ae6 0xc3c10a8c0300be 0x392c03180d70a36) (w 0x13746aa405f8c46 0x420424a84910e22 0x28844328853083a 0x1f8c1c785b9153a))) (q (q (w 0x2dcc52187dd0fc2 0x3bc229805f02e2 0xec4a9803713ba 0x58c72586230072) (w 0xfa477085db0f26 0xe60008045003e 0xe401dcdcf1379 0xe600085db008e)) (q (w 0x16e42e5807f0005 0x3b3c4fd87db0fc2 0x114c0968ac513ee 0x277402e89530d4e) (w 0x1d402680ed019e 0x392c4e789af0032 0x42ed8163003e 0xc0c4803a8007)))) (q (q (q (w 0x176c02280390b46 0x1f6a001c6e10002 0x5c42db85c907f6 0x3b84000863b1486) (w 0x140c75c403987d2 0x16dc2e490eb09ce 0xfa477080010c76 0x205469a8b6c8077)) (q (w 0x20cc482884d072a 0x306c1d280c10cee 0x3bbc65988010076 0x249406b803901e6) (w 0x27742298a011dc2 0x188c03740398266 0x2c3ed403b81ee 0x7ec01c8b250fba))) (q (q (w 0x4c44ee803b124a 0x280477080010c76 0x1f44fd400b87d2 0x23c60d8fe303d6) (w 0x254c01b89dd074e 0x431d800b032e 0x2804770872702c6 0xfa4001801f008a)) (q (w 0x2c04189bc8017 0xe62298a428017 0x2e0008fd50015 0x277435385cd0071) (w 0x26ba01cc95302c6 0xd45a0403b8112 0xec4a983a70b9a 0x40bc4de89dd0032))))) (q (q (q (q (w 0x3f5400089af01ea 0x1b8400180010016 0x160408d80128007 0x6c49c400b8422) (w 0x2a746dc819a8027 0x21a443086c11076 0x4e40318491190e 0xb8c237802f025a)) (q (w 0x114c0cf80010cc6 0x7c290872720d2 0x6e00183870de2 0x9b409c812906b9) (w 0x1744d7403582fa 0x27ec017801b025a 0x401a8033158a 0x26f45008ee1003e))) (q (q (w 0x4c4ee8939019a 0x3344de80d90006 0x277429086f11272 0x4e00f80030026) (w 0x306c53d800f03d5 0x254c01b83a720d6 0xfa44e78a010006 0x1472007c01f0e4e)) (q (w 0x23d445c80151c56 0x31e4237860f1832 0xb8c007819f14a2 0x58c000863b0cc6) (w 0xc09b89cf1402 0x14dc00f872707d2 0xd843448ab4801f 0x565188a5d1832)))) (q (q (q (w 0x107c41084a705e9 0x434c6c0851d104a 0x212c47a887d1172 0x7c33182e3002a) (w 0x148439383e9026e 0xc528860f0c22 0x2648be8026802b 0x21dc01589af0186)) (q (w 0xefc2a980010bb6 0x6c00782ca8037 0x254a007c0030026 0xe3c1d380a50162) (w 0x3941ed8116803f 0x264043803d03a6 0x3740e88284804f 0x9cc074816d0606))) (q (q (w 0x9c069807b07c2 0x26400f800522fa 0x3c4d780c30032 0x4c00d84190e82) (w 0x5416540058006 0x277400d89cf1402 0x3e0098003000a 0x2b4050816b22f9)) (q (w 0x45f200ac07b0172 0x2e4019805d00c2 0x56061807b002a 0x2b48be80530171) (w 0x9cc0b68091013a 0x3c4d780c3002a 0x144ee8521034e 0xc009801b02c6)))))) (q (q (q (q (q (w 0xc03389bc8007 0x612000c37f0002 0x5c4de4003803a 0x1eb43fe80c0800b) (w 0x9bc31782d0801f 0x1dec07e833100ae 0x4044f440139b06 0x560008a071412)) (q (w 0x542a9801310ed 0x4e0008a09140e 0x1a843008e2d1c31 0x17f200ac0010402) (w 0x64c0aa811901fe 0x34cc0a840179c22 0x864326817b09fe 0x2da00cc09f02ca))) (q (q (w 0x1e400c8953029a 0x22a43508925061e 0x27742df845302ae 0x1d04340863b002e) (w 0x24e4504887f0026 0x27b200bc00113d2 0x24e44f480170086 0xe541f18420802f)) (q (w 0x6e1f38bb28033 0xa1c23688671add 0x7650085af00b2 0xa43f28cb31e7d) (w 0x1a845fa8b571166 0x6c40b8811003a 0x2804057850d0956 0x9200dc1ff0032)))) (q (q (q (w 0x6c00ec925040e 0x3b8426686350136 0x26bc50480130cc6 0x400b887f13d2) (w 0x5431a801c803f 0x212c42988c5154e 0x28245008ee1003e 0x21fc331809513d2)) (q (w 0x400b81ff0026 0x2d5c2868096802b 0x16fc07f80f70136 0x544ee858f08a6) (w 0x27a450481630d02 0x4c0ff863b10fe 0x6a00ac001002e 0x22f46b2401b80d6))) (q (q (w 0x6c1f38db30dde 0x3b846ab8c4b0032 0x27a44d78a010cc6 0x5c43f83a703fe) (w 0x4c00a89530b8e 0x37f471686168037 0x231451c8aa7046e 0xe9c425884d10a6)) (q (w 0x1bbc6d9401d8002 0xf9c4ee806500fe 0x355c62580190036 0x544a983a7003a) (w 0x198c77081ff012a 0x26bc50080170026 0x1540ad401590fe 0x13d424f8787045e))))) (q (q (q (q (w 0x3c2c01e86210bf2 0x3fc1df85730a5a 0x14b42b981690c36 0x4c3a086810cce) (w 0x28244f4801513da 0x16a00cc3bf0002 0x2341a187250d7a 0x9bc14985af0dd2)) (q (w 0x10ac09282470096 0x1e1c310887f0a66 0x644ee89e90026 0x400a89ed1412) (w 0x51402487fc802b 0x1fc2e680691d9e 0x254c01b80390d4e 0x644ee8453002a))) (q (q (w 0x5c0b18a01135e 0x21fc00986631dc2 0x1cc00889dc802b 0x102008c93902f2) (w 0x133a00bc60908ea 0x66102816500da 0x80454186030245 0xa440278161124a)) (q (w 0x28242668181082a 0x4b413680990002 0xc2c389390032 0x11bc2a9863b040a) (w 0xe49c8165002a 0x74c17586511275 0x1dc03886290302 0x2774017812d0272)))) (q (q (q (w 0x27b40bc821d0022 0x282400a887f0006 0x42f2001c0011272 0x233442a8a39154e) (w 0x25446c88cf118e 0x1040fc80170c0a 0x46000846f0cc6 0x444f6800b1271)) (q (w 0x4c00a800312a6 0x3a005cee110fe 0x380c13080210d82 0x22fc66e84911f8a) (w 0x220c4628e6510ca 0x114c2e6853d10fa 0x254c00589dd0a42 0x4c331846f0006))) (q (q (w 0x26bc500801510fe 0xbc00480848007 0x9441308615026e 0x1ac2cc400988de) (w 0x202005c00103f6 0x67c009846f0c76 0x4dc43f802f13ba 0x3e00a89af0006)) (q (w 0x3c00bc03f13d9 0x4dc01789dd1412 0x21fc00a8003135e 0x1b9480e400f8002) (w 0x27b40008a090886 0xf8400789530022 0xbc4ee8a010012 0x26bc09b800b124a))))))) (q (q (q (q (w 0x21fc00980150006 0x5c01b40099dc2 0x40b18a0903fe 0x4dc01789dd0012) (w 0x21fc00a89af0006 0x74c07d8c2e8007 0x30c208802c8013 0x2601e80088017)) (q (w 0x22c0b682dd01a1 0x34c1b5836700a2 0x30c04c81090012 0xcc05640098016) (w 0x44c4f4400f8172 0x4600080031412 0x24e400080e11411 0x3450440138006))) (q (q (w 0x8a006c0010006 0x220c432846f08a6 0x3c4a9827710fa 0x4c006800702d6) (w 0x2c00489dd0022 0x273c4fa8a090cc6 0x1a04333800306aa 0xb2c1df80010832)) (q (w 0x4504400386fe 0xcac0558432800f 0x1c1838789080e 0xc2004c003137a) (w 0x35c2cc400b8222 0xefc00089f5026e 0x281c16581ed0426 0x43400489e90016)))) (q (w 0xc00289bd135e 0x3c2000cee1000e 0x406d8141031e 0xdfc0018007137a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h79 h92 h100 h116 h120 h122 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z797,(R Z4156 u60 60),Z797,Z797⟩,Z1586,Z2381⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,(R u116 Z1025 116),(R Z1812 u100 100),Z2594⟩,⟨⟨Z481,Z3880,Z481,Z481⟩,(R u120 Z1218 120),(R u36 Z2016 36),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R Z615 u92 92),(R Z4020 u20 20),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u85 Z1478 85),Z2262,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,(R (R Z1629 u28 28) u64 64),Z2414⟩,⟨⟨Z332,Z3752,Z332,Z332⟩,(R u21 Z1077 21),(R u101 Z1890 101),(R u116 Z2682 116)⟩,⟨⟨Z504,Z3910,Z504,Z504⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z677,Z4042,Z677,Z677⟩,Z1513,(R u37 Z2296 37),Z3313⟩⟩,⟨⟨⟨Z87,Z3602,Z87,Z87⟩,Z901,(R u37 (R u1 Z1677 1) 37),Z2444⟩,⟨⟨Z402,Z3782,Z402,Z402⟩,(R u85 Z1111 85),(R u37 Z1912 37),Z2771⟩,⟨⟨(R Z538 u15 15),(R Z3943 u20 20),(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3158⟩,⟨⟨Z713,Z4078,Z713,Z713⟩,Z1536,Z2342,Z3375⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,Z954,Z1756,Z2487⟩,⟨⟨Z462,Z3825,Z462,Z462⟩,(R u85 Z1166 85),(R u37 Z1961 37),(R Z2829 u56 56)⟩,⟨⟨Z558,Z3988,Z558,Z558⟩,(R (R Z1366 u28 28) u59 59),Z2197,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z771 79),Z4123,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1553,Z2365,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z806 79),(R Z4166 u60 60),(R u79 Z806 79),(R u79 Z806 79)⟩,(R u79 Z1591 79),Z2387⟩,⟨⟨Z286,Z3716,Z286,Z286⟩,(R u21 Z1046 21),(R u36 Z1825 36),Z2613⟩,⟨⟨Z489,Z3884,Z489,Z489⟩,Z1222,(R u36 Z2024 36),(R u120 Z2909 120)⟩,⟨⟨Z628,(R Z4025 u20 20),Z628,Z628⟩,(R u85 Z1490 85),(R Z2271 u100 100),(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,Z822,Z1636,(R u79 Z2418 79)⟩,⟨⟨(R u79 Z344 79),Z3759,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1081 21),(R u101 Z1895 101),(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z509,Z3921,Z509,Z509⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z690,Z4049,Z690,Z690⟩,Z1517,(R u101 Z2310 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,Z920,(R u101 (R u65 Z1703 65) 101),(R Z2459 u64 64)⟩,⟨⟨Z406,Z3787,Z406,Z406⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u120 Z2790 120)⟩,⟨⟨(R u79 Z543 79),Z3950,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1331,(R Z2164 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z720,Z4088,Z720,Z720⟩,Z1540,Z2346,Z3412⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3660,(R u36 Z156 36),(R u36 Z156 36)⟩,Z967,Z1765,Z2541⟩,⟨⟨Z469,Z3840,Z469,Z469⟩,(R u85 Z1170 85),Z1983,(R u120 Z2840 120)⟩,⟨⟨(R Z587 u44 44),Z3998,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1390 u92 92) u123 123),(R Z2217 u123 123),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z775 79),(R Z4130 u60 60),(R u79 Z775 79),(R u79 Z775 79)⟩,Z1560,Z2369,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u79 Z810 79),Z1597,Z2399⟩,⟨⟨Z290,Z3722,Z290,Z290⟩,(R u85 Z1060 85),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z496,Z3896,Z496,Z496⟩,(R u120 Z1226 120),Z2046,(R u57 Z2926 57)⟩,⟨⟨(R u79 Z645 79),(R Z4029 u20 20),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1501,Z2276,Z3303⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R u1 Z842 1) 21),(R Z1653 u92 92),Z2425⟩,⟨⟨Z366,Z3763,Z366,Z366⟩,(R u21 Z1086 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,Z1282,(R u121 Z2100 121),Z3129⟩,⟨⟨Z695,Z4064,Z695,Z695⟩,Z1521,Z2330,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R u65 Z116 65),(R u65 Z116 65)⟩,Z924,(R u36 Z1724 36),Z2473⟩,⟨⟨(R u1 Z417 1),Z3810,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1141 21),(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨Z547,Z3955,Z547,Z547⟩,(R Z1339 u122 122),(R Z2169 u122 122),Z3204⟩,⟨⟨(R u79 Z760 79),(R Z4098 u60 60),(R u79 Z760 79),(R u79 Z760 79)⟩,Z1544,Z2351,Z3420⟩⟩,⟨⟨⟨Z175,Z3666,Z175,Z175⟩,Z971,(R u36 Z1774 36),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z473,Z3868,Z473,Z473⟩,Z1190,(R u101 Z1988 101),Z2852⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4008,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1449 21),(R Z2222 u123 123),(R Z3259 u123 123)⟩,⟨⟨Z789,Z4140,Z789,Z789⟩,(R Z1574 u15 15),Z2373,Z3451⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3540,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z814,Z1606,Z2409⟩,⟨⟨(R Z298 u69 69),Z3739,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R u116 Z2675 116)⟩,⟨⟨Z500,Z3905,Z500,Z500⟩,(R u57 Z1239 57),(R u120 Z2053 120),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z656 79),Z4036,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1507,(R u37 Z2287 37),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R u65 Z868 65) 85),(R Z1657 u92 92),Z2429⟩,⟨⟨Z374,Z3775,Z374,Z374⟩,(R u85 Z1107 85),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z528,(R Z3937 u60 60),Z528,Z528⟩,Z1296,Z2124,(R u121 Z3143 121)⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,Z1529,Z2336,Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,Z930,Z1729,Z2483⟩,⟨⟨(R u65 Z447 65),Z3820,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1154,Z1957,Z2806⟩,⟨⟨Z554,(R Z3981 u20 20),Z554,Z554⟩,Z1358,(R (R Z2191 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u79 Z765 79),Z4117,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1549,Z2358,Z3430⟩⟩,⟨⟨⟨Z184,Z3684,Z184,Z184⟩,Z984,Z1791,(R u116 Z2580 116)⟩,⟨⟨Z477,Z3875,Z477,Z477⟩,Z1214,(R u101 Z1998 101),(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨Z606,Z4016,Z606,Z606⟩,(R u21 Z1464 21),Z2255,Z3291⟩,⟨⟨Z793,Z4148,Z793,Z793⟩,(R u79 Z1582 79),Z2377,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3496,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z799 u15 15),(R Z4157 u60 60),(R Z799 u15 15),(R Z799 u15 15)⟩,(R u79 Z1587 79),Z2382⟩,⟨⟨(R Z270 u5 5),Z3712,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u116 Z1031 116),(R Z1814 u100 100),Z2606⟩,⟨⟨Z484,Z3881,Z484,Z484⟩,Z1219,(R u36 Z2018 36),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R Z616 u92 92),(R Z4021 u20 20),(R Z616 u92 92),(R Z616 u92 92)⟩,(R u85 Z1481 85),Z2265,Z3296⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,(R Z1630 u64 64),(R u79 Z2415 79)⟩,⟨⟨(R u79 Z334 79),Z3756,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1078 21),(R u101 Z1891 101),(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z505,Z3911,Z505,Z505⟩,Z1256,(R u57 Z2070 57),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z683,Z4043,Z683,Z683⟩,Z1514,Z2299,Z3317⟩⟩,⟨⟨⟨Z88,Z3603,Z88,Z88⟩,Z903,(R u37 (R u1 Z1678 1) 37),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z403,Z3783,Z403,Z403⟩,(R u85 Z1112 85),(R u37 Z1913 37),Z2773⟩,⟨⟨(R u79 Z539 79),Z3944,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1312 u28 28) u58 58),(R Z2142 u58 58),Z3166⟩,⟨⟨Z714,Z4082,Z714,Z714⟩,Z1537,Z2343,Z3384⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,Z956,Z1758,(R u57 Z2490 57)⟩,⟨⟨Z463,Z3830,Z463,Z463⟩,(R u85 Z1167 85),(R u37 Z1969 37),(R Z2830 u56 56)⟩,⟨⟨Z565,Z3989,Z565,Z565⟩,(R Z1367 u59 59),Z2201,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z772 79),Z4124,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1554,Z2366,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z807 79),Z4167,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1592,Z2388⟩,⟨⟨Z287,Z3718,Z287,Z287⟩,(R u21 Z1050 21),(R u36 Z1831 36),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,(R u120 Z1223 120),Z2026,(R u57 Z2923 57)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4026 u20 20),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u85 Z1493 85),(R Z2273 u100 100),Z3300⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,Z823,Z1646,Z2420⟩,⟨⟨(R u79 Z346 79),Z3760,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u21 Z1082 21),(R u101 Z1896 101),(R u116 (R Z2697 u100 100) 116)⟩,⟨⟨Z510,(R Z3922 u20 20),Z510,Z510⟩,(R u121 Z1274 121),Z2086,(R u57 Z3112 57)⟩,⟨⟨Z692,Z4050,Z692,Z692⟩,Z1518,(R u101 Z2311 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,Z921,(R u101 (R u65 Z1704 65) 101),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3789,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u120 Z2791 120)⟩,⟨⟨(R u79 Z544 79),Z3951,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1336 u92 92) u122 122),(R Z2166 u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z721,Z4090,Z721,Z721⟩,Z1541,Z2347,Z3415⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3661,(R u36 Z159 36),(R u36 Z159 36)⟩,Z968,(R u36 Z1770 36),Z2548⟩,⟨⟨Z470,Z3854,Z470,Z470⟩,(R u85 Z1171 85),(R u101 Z1985 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4000,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1391 u92 92) u123 123),(R Z2219 u123 123),Z3251⟩,⟨⟨(R u79 Z776 79),Z4134,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1562,Z2370,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u79 Z811 79),(R u79 Z1598 79),(R Z2404 u15 15)⟩,⟨⟨Z292,Z3724,Z292,Z292⟩,(R u85 Z1062 85),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u116 Z2626 116)⟩,⟨⟨Z497,Z3899,Z497,Z497⟩,(R u120 Z1227 120),(R u120 Z2047 120),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z647 79),(R (R Z4031 u20 20) u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1503,(R u37 Z2278 37),(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 (R u1 Z847 1) 21),(R Z1654 u92 92),(R u79 Z2426 79)⟩,⟨⟨Z369,Z3764,Z369,Z369⟩,(R u85 Z1103 85),Z1905,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,Z1288,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨Z697,Z4066,Z697,Z697⟩,Z1524,Z2332,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,(R u36 Z1726 36),Z2474⟩,⟨⟨(R u65 Z434 65),Z3813,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R u101 Z1938 101),Z2797⟩,⟨⟨Z548,(R Z3958 u60 60),Z548,Z548⟩,(R (R Z1340 u92 92) u122 122),Z2170,(R Z3205 u122 122)⟩,⟨⟨(R u79 Z761 79),Z4100,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1545,Z2353,Z3422⟩⟩,⟨⟨⟨Z178,Z3668,Z178,Z178⟩,Z972,(R u36 Z1775 36),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z474,Z3872,Z474,Z474⟩,Z1196,(R u101 Z1995 101),Z2858⟩,⟨⟨Z595,(R Z4011 u60 60),Z595,Z595⟩,(R u21 Z1456 21),Z2250,(R Z3260 u123 123)⟩,⟨⟨Z790,Z4142,Z790,Z790⟩,(R Z1577 u15 15),Z2374,Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,Z815,Z1609,Z2411⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3742,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u116 Z2677 116)⟩,⟨⟨Z501,Z3907,Z501,Z501⟩,(R u57 Z1242 57),(R u120 Z2057 120),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z657 79),Z4037,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1510,(R u37 Z2290 37),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1658 u92 92),Z2435⟩,⟨⟨Z379,Z3776,Z379,Z379⟩,(R u85 Z1108 85),(R u37 Z1909 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z532,Z3938,Z532,Z532⟩,Z1305,Z2135,(R u121 Z3144 121)⟩,⟨⟨Z707,Z4072,Z707,Z707⟩,Z1530,Z2339,Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,Z932,Z1732,Z2484⟩,⟨⟨Z455,Z3821,Z455,Z455⟩,(R u85 Z1156 85),Z1958,Z2823⟩,⟨⟨(R u79 Z555 79),(R Z3982 u20 20),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u79 Z766 79),Z4119,(R u79 Z766 79),(R u79 Z766 79)⟩,Z1550,Z2359,Z3432⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3706,(R Z191 u100 100),(R Z191 u100 100)⟩,Z985,Z1808,(R u116 Z2583 116)⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,(R u120 Z1215 120),(R u101 Z1999 101),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R Z612 u92 92),(R Z4017 u20 20),(R Z612 u92 92),(R Z612 u92 92)⟩,(R u21 Z1467 21),Z2256,(R u120 Z3292 120)⟩,⟨⟨Z794,(R Z4151 u60 60),Z794,Z794⟩,Z1583,Z2378,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3500,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u79 Z804 79),Z4160,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1588,Z2383⟩,⟨⟨Z284,Z3713,Z284,Z284⟩,(R Z1036 u92 92),(R Z1815 u100 100),Z2607⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,Z1220,Z2020,(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨(R Z617 u92 92),(R Z4023 u20 20),(R Z617 u92 92),(R Z617 u92 92)⟩,(R u85 Z1487 85),Z2268,Z3297⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3560,(R u1 Z41 1),(R u1 Z41 1)⟩,Z820,(R (R Z1631 u28 28) u64 64),Z2416⟩,⟨⟨(R u79 Z335 79),Z3757,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1079 21),(R u101 Z1892 101),(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z506,(R Z3915 u60 60),Z506,Z506⟩,(R u121 Z1265 121),(R u57 Z2074 57),Z3105⟩,⟨⟨Z684,(R Z4047 u60 60),Z684,Z684⟩,Z1515,(R u101 Z2304 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3608,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z904 u20 20),(R u101 (R u65 Z1692 65) 101),(R Z2457 u44 44)⟩,⟨⟨Z404,Z3784,Z404,Z404⟩,Z1128,(R u37 Z1915 37),(R Z2776 u56 56)⟩,⟨⟨Z541,Z3946,Z541,Z541⟩,(R Z1313 u58 58),(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,Z1538,Z2344,Z3385⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3656,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z957 u20 20),(R Z1760 u100 100),Z2511⟩,⟨⟨Z465,Z3833,Z465,Z465⟩,(R u85 Z1168 85),(R u37 Z1970 37),(R u120 Z2837 120)⟩,⟨⟨Z566,Z3992,Z566,Z566⟩,Z1384,Z2203,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z773 79),Z4126,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1557,Z2367,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z808 79),(R u79 Z1595 79),Z2390⟩,⟨⟨Z288,Z3719,Z288,Z288⟩,(R u21 Z1057 21),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z492,Z3886,Z492,Z492⟩,(R u120 Z1224 120),(R u36 Z2029 36),(R u57 Z2924 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4027 u20 20),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1496,(R Z2274 u100 100),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,Z829,Z1647,(R u79 Z2421 79)⟩,⟨⟨(R Z349 u69 69),Z3761,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z512,Z3923,Z512,Z512⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨⟨Z693,Z4058,Z693,Z693⟩,Z1519,Z2325,Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1712,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z411 1),Z3791,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z545 79),Z3952,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1337 u92 92) u122 122),(R Z2167 u122 122),(R Z3183 u58 58)⟩,⟨⟨Z723,Z4091,Z723,Z723⟩,Z1542,Z2348,Z3417⟩⟩,⟨⟨⟨Z172,Z3663,Z172,Z172⟩,Z969,(R u36 Z1771 36),Z2551⟩,⟨⟨Z471,Z3861,Z471,Z471⟩,Z1180,(R u101 Z1986 101),(R u120 Z2842 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4002,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1392 u92 92) u123 123),(R Z2220 u123 123),Z3253⟩,⟨⟨Z777,(R Z4138 u60 60),Z777,Z777⟩,Z1566,Z2371,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u79 Z812 79),(R u79 Z1599 79),(R Z2406 u15 15)⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,(R u85 Z1065 85),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2646 u123 123)⟩,⟨⟨Z498,(R Z3900 u20 20),Z498,Z498⟩,(R u120 Z1228 120),(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z648 79),(R Z4032 u20 20),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1504,(R u37 Z2284 37),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R u1 Z849 1) 21),(R Z1655 u92 92),(R u79 Z2427 79)⟩,⟨⟨Z370,Z3769,Z370,Z370⟩,(R u85 Z1104 85),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,Z1293,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z698,Z4068,Z698,Z698⟩,Z1525,Z2333,Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,Z927,(R u36 Z1727 36),Z2480⟩,⟨⟨(R u65 Z437 65),Z3816,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1143 21),(R u101 Z1939 101),Z2799⟩,⟨⟨(R u79 Z550 79),Z3959,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1341,Z2183,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z762 79),Z4102,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1546,Z2354,Z3424⟩⟩,⟨⟨⟨Z179,Z3670,Z179,Z179⟩,Z979,Z1782,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z475,Z3873,Z475,Z475⟩,(R (R Z1205 u20 20) u56 56),(R u101 Z1996 101),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z600,(R Z4012 u60 60),Z600,Z600⟩,(R u21 Z1458 21),Z2252,(R Z3262 u123 123)⟩,⟨⟨Z791,(R Z4145 u60 60),Z791,Z791⟩,(R Z1579 u15 15),Z2375,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,(R Z1627 u28 28),(R u79 Z2412 79)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3746,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z502,Z3908,Z502,Z502⟩,(R u57 Z1245 57),(R Z2059 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R Z669 u69 69),Z4039,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1511,(R u37 Z2291 37),Z3309⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1666 1) 37),Z2437⟩,⟨⟨Z400,Z3778,Z400,Z400⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2753⟩,⟨⟨(R Z533 u15 15),Z3939,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1309 u28 28),(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121)⟩,⟨⟨Z708,(R Z4076 u60 60),Z708,Z708⟩,Z1532,Z2340,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,Z1737,Z2485⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R u85 Z1157 85),(R u37 Z1959 37),Z2824⟩,⟨⟨(R u79 Z556 79),Z3984,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1364 u28 28) u59 59),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨(R u79 Z767 79),(R Z4121 u60 60),(R u79 Z767 79),(R u79 Z767 79)⟩,Z1551,Z2361,Z3433⟩⟩,⟨⟨⟨Z247,Z3707,Z247,Z247⟩,Z986,Z1809,Z2586⟩,⟨⟨Z479,Z3878,Z479,Z479⟩,Z1216,Z2009,(R u120 Z2893 120)⟩,⟨⟨Z613,(R Z4018 u20 20),Z613,Z613⟩,Z1470,Z2259,Z3293⟩,⟨⟨Z795,Z4152,Z795,Z795⟩,Z1584,Z2379,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z805 79),(R Z4165 u60 60),(R u79 Z805 79),(R u79 Z805 79)⟩,(R u79 Z1589 79),Z2385⟩,⟨⟨Z285,Z3715,Z285,Z285⟩,(R u21 Z1044 21),(R u36 Z1822 36),Z2610⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,(R u120 Z1221 120),(R u36 Z2022 36),(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨Z618,(R Z4024 u20 20),Z618,Z618⟩,(R u85 Z1488 85),(R Z2270 u100 100),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,Z821,(R (R Z1632 u28 28) u64 64),(R u79 Z2417 79)⟩,⟨⟨(R u79 Z343 79),Z3758,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1080 21),(R u101 Z1894 101),(R u116 Z2688 116)⟩,⟨⟨Z507,Z3918,Z507,Z507⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨⟨Z687,Z4048,Z687,Z687⟩,Z1516,(R u101 Z2307 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3610,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z906 u20 20),(R u101 (R u65 Z1698 65) 101),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z405,Z3786,Z405,Z405⟩,Z1129,Z1931,(R Z2777 u56 56)⟩,⟨⟨Z542,Z3948,Z542,Z542⟩,(R (R Z1314 u28 28) u58 58),Z2156,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z719,Z4086,Z719,Z719⟩,Z1539,Z2345,Z3395⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3658,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z959 u20 20),(R Z1761 u100 100),Z2537⟩,⟨⟨Z466,Z3835,Z466,Z466⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u120 Z2838 120)⟩,⟨⟨Z567,Z3996,Z567,Z567⟩,(R (R Z1389 u92 92) u123 123),Z2205,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z774 79),Z4128,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1558,Z2368,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u79 Z809 79),(R u79 Z1596 79),Z2394⟩,⟨⟨Z289,Z3721,Z289,Z289⟩,(R u21 (R Z1059 u5 5) 21),(R (R u36 Z1840 36) u44 44),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z495,Z3895,Z495,Z495⟩,Z1225,(R u120 Z2045 120),(R u57 Z2925 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4028 u20 20),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1500,(R Z2275 u100 100),Z3302⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 (R u1 Z836 1) 21),Z1648,(R u79 Z2424 79)⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,(R u21 Z1085 21),(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z515,Z3927,Z515,Z515⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨Z694,(R Z4062 u60 60),Z694,Z694⟩,Z1520,Z2329,Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,Z923,(R u36 Z1723 36),Z2472⟩,⟨⟨(R u1 Z414 1),Z3792,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,(R (R Z1338 u92 92) u122 122),(R Z2168 u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z756 79),(R Z4097 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1543,Z2349,Z3418⟩⟩,⟨⟨⟨Z173,Z3665,Z173,Z173⟩,Z970,(R u36 Z1773 36),Z2560⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,Z1182,(R u101 Z1987 101),Z2850⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4004,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1393 u123 123),(R Z2221 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,Z1571,Z2372,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u79 Z813 79),Z1601,(R Z2408 u15 15)⟩,⟨⟨(R Z296 u69 69),Z3735,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1873 37),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨Z499,Z3903,Z499,Z499⟩,Z1235,Z2052,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z651,(R Z4033 u20 20),Z651,Z651⟩,Z1506,(R u37 Z2285 37),Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3577,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z862 65) 85),Z1656,(R u79 Z2428 79)⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,(R u85 Z1106 85),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z522,Z3934,Z522,Z522⟩,Z1294,Z2117,(R u121 Z3138 121)⟩,⟨⟨Z702,Z4069,Z702,Z702⟩,Z1527,Z2335,Z3333⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,Z929,(R u36 Z1728 36),Z2482⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z2804⟩,⟨⟨(R u79 Z551 79),Z3960,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1353,Z2188,(R Z3207 u122 122)⟩,⟨⟨(R u79 Z763 79),Z4115,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1548,Z2356,Z3427⟩⟩,⟨⟨⟨Z181,Z3672,Z181,Z181⟩,Z982,Z1785,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z476,Z3874,Z476,Z476⟩,Z1213,(R u101 Z1997 101),(R u120 Z2889 120)⟩,⟨⟨Z604,Z4014,Z604,Z604⟩,(R u21 Z1461 21),Z2253,(R Z3263 u123 123)⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,Z1580,Z2376,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,(R (R Z1628 u28 28) u64 64),Z2413⟩,⟨⟨(R u79 Z331 79),Z3749,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1076,(R u101 Z1889 101),(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z503,Z3909,Z503,Z503⟩,(R u57 Z1248 57),Z2064,(R u121 Z2944 121)⟩,⟨⟨Z671,Z4041,Z671,Z671⟩,Z1512,(R u37 Z2294 37),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,(R u65 Z71 65),(R u65 Z71 65)⟩,Z883,(R u37 (R u1 Z1672 1) 37),Z2439⟩,⟨⟨Z401,Z3780,Z401,Z401⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2770⟩,⟨⟨(R Z534 u15 15),Z3942,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2140 u44 44) u58 58),Z3155⟩,⟨⟨Z709,Z4077,Z709,Z709⟩,Z1533,Z2341,Z3372⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,Z953,Z1755,Z2486⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,(R u85 Z1159 85),(R u37 Z1960 37),Z2826⟩,⟨⟨(R u79 Z557 79),Z3986,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨(R u79 Z768 79),Z4122,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1552,Z2362,Z3434⟩⟩,⟨⟨⟨Z258,Z3708,Z258,Z258⟩,Z988,Z1811,(R Z2592 u122 122)⟩,⟨⟨Z480,Z3879,Z480,Z480⟩,(R u120 Z1217 120),Z2011,(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨(R Z614 u92 92),(R Z4019 u20 20),(R Z614 u92 92),(R Z614 u92 92)⟩,(R u85 Z1475 85),Z2261,Z3294⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,(R u79 Z1585 79),Z2380,Z3491⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
