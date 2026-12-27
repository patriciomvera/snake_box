import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2722154 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 122060220711062) (lf 3227955)) (node (lf 13892722831) (lf 4501284810151336230938) (lf 140202699579599) (lf 116558433779736)) (node (lf 118209782145171) (lf 35738154827808) (lf 130307497500845) (lf 138553901154406)) (node (lf 10805780625) (lf 14832738445) (lf 1153061708313116862) (lf 10805780625))) (node (node (lf 10000343173) (lf 16040452239) (lf 6241869907) (lf 3162443)) (node (lf 3422724115) (lf 12953559227) (lf 9445746397716005191840) (lf 1474612)) (node (lf 119307817394313) (lf 6778560517) (lf 1007715) (lf 119307817394313)) (node (lf 15369347237) (lf 14966972615) (lf 3195139) (lf 15369347237))) (node (node (lf 11208302727) (lf 3959873587) (lf 12839492372788973043788) (lf 3318163)) (node (lf 12147925139) (lf 69823350956091) (lf 1892455) (lf 125357211287616)) (node (lf 14832328845) (lf 127008023109831) (lf 1745077) (lf 14832328845)) (node (lf 12282290311) (lf 114912791199888) (lf 3162391) (lf 12282290311))) (node (node (lf 10268778631) (lf 34638307581975) (lf 69825498701903) (lf 3252619)) (node (lf 47832446984211) (lf 140200686117039) (lf 130857387475110) (lf 1753174)) (node (lf 35736342700049) (lf 745549) (lf 68727664771132) (lf 35736342700049)) (node (lf 1417261) (lf 990910679573102740) (lf 3326245) (lf 1417261)))) (node (node (node (lf 1106053) (lf 4228243471) (lf 123709622509721) (lf 3309885)) (node (lf 13892968591) (lf 104466222637210) (lf 1843297) (lf 126454038577176)) (node (lf 118209782145159) (lf 869299194305052832) (lf 1957999) (lf 2080894)) (node (lf 15100813457) (lf 6376005711) (lf 141304359002305) (lf 15100813457))) (node (node (lf 11074183301) (lf 1369121227842879504) (lf 4501428942933745877018) (lf 3293515)) (node (lf 1220629) (lf 106115557138605) (lf 6913040483) (lf 116560447045686)) (node (lf 972861642219094152) (lf 117111747289221) (lf 811059) (lf 972861642219094152)) (node (lf 99517413499013) (lf 14966972559) (lf 3293443) (lf 99517413499013))) (node (node (lf 13355901063) (lf 1482805) (lf 123709890928845) (lf 3342691)) (node (lf 14295441557) (lf 69823216705591) (lf 61029808136231) (lf 138551351017536)) (node (lf 990895282853200012) (lf 126457663250566) (lf 8523849851) (lf 990895282853200012)) (node (lf 127005875298439) (lf 6107603027) (lf 3293463) (lf 127005875298439))) (node (node (lf 10268844169) (lf 34088551759894) (lf 12913288357932669026382) (lf 3342715)) (node (lf 10256777044238822162438) (lf 17114325179) (lf 8121032807) (lf 125359358771296)) (node (lf 1297089473536073752) (lf 1794255) (lf 69827243663455) (lf 1297089473536073752)) (node (lf 4094009381) (lf 52232641372183) (lf 3260711) (lf 4094009381)))) (node (node (node (lf 1409359877) (lf 12819243183) (lf 136903762026649) (lf 3277119)) (node (lf 2951695242168969052172) (lf 68723570860085) (lf 53332555735073) (lf 139648178307096)) (node (lf 18143619768329) (lf 1153027620231053472) (lf 1648378493358686254) (lf 18143619768329)) (node (lf 1351717) (lf 5302181903) (lf 141304224751841) (lf 1351717))) (node (node (lf 2617319431) (lf 12953460909) (lf 68725987057755) (lf 3244381)) (node (lf 29138736029701) (lf 139101174472877) (lf 59930162520101) (lf 126456051843126)) (node (lf 155037179535378) (lf 5839118407) (lf 2040037) (lf 155037179535378)) (node (lf 56628003266567) (lf 6510223439) (lf 3178761) (lf 56628003266567))) (node (node (lf 13745036271623) (lf 32988906012708) (lf 14832804045) (lf 3309933)) (node (lf 14295408773) (lf 11732696719070832541742) (lf 495453140528185382) (lf 126458065109076)) (node (lf 14966841499) (lf 5436383241) (lf 8523833403) (lf 14966841499)) (node (lf 127555161342116) (lf 12470404365078758055954) (lf 3326235) (lf 127555161342116))) (node (node (lf 13758505101) (lf 12282282134) (lf 123710025162959) (lf 117657408552976)) (node (lf 10268893319) (lf 17114325167) (lf 16712016101) (lf 138553498501216)) (node (lf 1581217) (lf 6241787981) (lf 69827176546366) (lf 1581217)) (node (lf 12684992677) (lf 51682885550102) (lf 3195179) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 11745419407) (lf 1117012018962530456) (lf 3178821)) (node (lf 7674638256168252850312) (lf 68723570810925) (lf 53332488618016) (lf 117659824472116)) (node (lf 17593863946248) (lf 6778626117) (lf 131407143362735) (lf 17593863946248)) (node (lf 1315079681447600132) (lf 4058707078566841466894) (lf 1157564759124410560) (lf 1315079681447600132))) (node (node (lf 4764917767) (lf 864788446912544912) (lf 68725987057741) (lf 3211615)) (node (lf 10182836929063844724740) (lf 16980091053) (lf 486445941139456036) (lf 139650191573046)) (node (lf 1794203) (lf 6912794631) (lf 2072789) (lf 1794203)) (node (lf 1324114369164140550) (lf 53331750395921) (lf 3195157) (lf 1324114369164140550))) (node (node (lf 1677860873) (lf 103366241058964) (lf 53332690034775) (lf 3260783)) (node (lf 47830433718291) (lf 106115691372719) (lf 130857454854342) (lf 139652204838996)) (node (lf 999903581619568782) (lf 57179302821896) (lf 68727731888189) (lf 999903581619568782)) (node (lf 483375) (lf 50583239802948) (lf 3178789) (lf 483375))) (node (node (lf 9731956871) (lf 8254890043) (lf 17114603743) (lf 138548129792016)) (node (lf 118207768879239) (lf 35738221944865) (lf 68726792429613) (lf 138553766936676)) (node (lf 15100813465) (lf 7315628109) (lf 141304358887615) (lf 15100813465)) (node (lf 8707709976289488437388) (lf 122060287959238) (lf 3326251) (lf 8707709976289488437388))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 123709622509781) (lf 3309875)) (node (lf 113811198713999) (lf 12819341499) (lf 14967038159) (lf 117657945423896)) (node (lf 12282159239) (lf 106115691421873) (lf 139104127393965) (lf 139653412798566)) (node (lf 12953329817) (lf 15906480269) (lf 140203706269886) (lf 12953329817))) (node (node (lf 11074084997) (lf 8781505959783715618958) (lf 8255152219) (lf 3195211)) (node (lf 1812127763) (lf 139101174472891) (lf 9445746397716005126304) (lf 138550545711156)) (node (lf 720660063086346376) (lf 55531042086981) (lf 1007699) (lf 720660063086346376)) (node (lf 12148056197) (lf 16040714439) (lf 3227907) (lf 12148056197))) (node (node (lf 13355786375) (lf 3691405331) (lf 15101305051) (lf 3342687)) (node (lf 14295408787) (lf 35738356211759) (lf 61029808365639) (lf 126456722931776)) (node (lf 846764701211852940) (lf 118211393151111) (lf 2039929) (lf 846764701211852940)) (node (lf 15503646887) (lf 123159329751184) (lf 3211543) (lf 15503646887))) (node (node (lf 84122371432581) (lf 34088551858214) (lf 69825364451415) (lf 3187075)) (node (lf 47832446984199) (lf 17114341567) (lf 1908841) (lf 136353804124246)) (node (lf 53328528744465) (lf 745551) (lf 68726725247036) (lf 53328528744465)) (node (lf 3288703013) (lf 1761367) (lf 3162407) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 7449600047) (lf 136903762043033) (lf 3326269)) (node (lf 927837190414786694) (lf 1548349) (lf 53332690051153) (lf 1245208)) (node (lf 1253401) (lf 1153027620231151792) (lf 69826438291535) (lf 139654620758136)) (node (lf 15101075617) (lf 7449747535) (lf 141304358969569) (lf 15101075617))) (node (node (lf 7231862348606289805445) (lf 12953460911) (lf 122060556427418) (lf 3342667)) (node (lf 29138736029715) (lf 12953559221) (lf 194620404039779) (lf 117659958689846)) (node (lf 972865490711134344) (lf 116561924366468) (lf 679987) (lf 972865490711134344)) (node (lf 1026919682631049348) (lf 16040714383) (lf 3318163) (lf 1026919682631049348))) (node (node (lf 13356032135) (lf 33538661834773) (lf 15101305045) (lf 3178861)) (node (lf 99516071190661) (lf 69823216672815) (lf 495453140528414790) (lf 139650862661696)) (node (lf 990895282853150860) (lf 5436399685) (lf 8389615707) (lf 990895282853150860)) (node (lf 1035927981531652230) (lf 5704933395) (lf 3326231) (lf 1035927981531652230))) (node (node (lf 9731940485) (lf 104465886920854) (lf 123710025195735) (lf 100065222246416)) (node (lf 10268893331) (lf 12819292335) (lf 8121032805) (lf 126458870415456)) (node (lf 1297089473536073744) (lf 14631420108) (lf 69827243532351) (lf 1297089473536073744)) (node (lf 7315234853) (lf 51682885648454) (lf 3309863) (lf 7315234853)))) (node (node (node (lf 2483101701) (lf 11879702671) (lf 136904298930329) (lf 3309887)) (node (lf 6493974569610265067656) (lf 35738221977645) (lf 53332622934096) (lf 100067638165556)) (node (lf 18143619751945) (lf 1153027620096835744) (lf 1648386740299874350) (lf 18143619751945)) (node (lf 29140078338053) (lf 7449862223) (lf 141304224555201) (lf 29140078338053))) (node (node (lf 4764803079) (lf 11879686289) (lf 68725718605909) (lf 3277149)) (node (lf 46730922074117) (lf 16980123837) (lf 55531981545509) (lf 1490998)) (node (lf 155037179789339) (lf 6912860231) (lf 2040021) (lf 155037179789339)) (node (lf 56628540137479) (lf 53331750412305) (lf 3211529) (lf 56628540137479))) (node (node (lf 1677795335) (lf 32988906012692) (lf 16980353237) (lf 3342701)) (node (lf 14295670933) (lf 106115691405495) (lf 131407277777095) (lf 1736788)) (node (lf 855771900466610318) (lf 7046995977) (lf 13946306041455445753914) (lf 855771900466610318)) (node (lf 127554490237064) (lf 1744981) (lf 3244321) (lf 127554490237064))) (node (node (lf 13758472325) (lf 104465886920854) (lf 140202833862871) (lf 126453501706256)) (node (lf 12282175639) (lf 9371810785588751548590) (lf 136355080093924) (lf 139653010145376)) (node (lf 1843361) (lf 7315529805) (lf 69827176415294) (lf 1843361)) (node (lf 12684992653) (lf 122610110881991) (lf 3244331) (lf 12684992653)))) (node (node (node (lf 4630683653) (lf 16040452263) (lf 1117015867454554264) (lf 3227973)) (node (lf 7674638256168252833928) (lf 11658900736126696767532) (lf 141302345441489) (lf 123157382692916)) (node (lf 17593863929864) (lf 5167947781) (lf 139654017630382) (lf 17593863929864)) (node (lf 1315106069726666756) (lf 14027448519) (lf 1157563659344150720) (lf 1315106069726666756))) (node (node (lf 4765048839) (lf 3691421747) (lf 68725718556749) (lf 3244383)) (node (lf 10182981044251920580612) (lf 9298023808194401697964) (lf 468429893160960036) (lf 116561118134336)) (node (lf 12550627475) (lf 56630687948871) (lf 2072757) (lf 12550627475)) (node (lf 12282355879) (lf 6510223377) (lf 3227925) (lf 12282355879))) (node (node (lf 9739988966106397196292) (lf 1499191) (lf 69825498701915) (lf 3285391)) (node (lf 30238247673863) (lf 12953575607) (lf 130857454854310) (lf 123159664394326)) (node (lf 999903581619536014) (lf 57179973926920) (lf 68726792364093) (lf 999903581619536014)) (node (lf 163831125229612) (lf 50583239802900) (lf 3195173) (lf 163831125229612))) (node (node (lf 96216999387271) (lf 4228341811) (lf 140202699612375) (lf 98966247473176)) (node (lf 118209782161559) (lf 35738289143856) (lf 1639370194458083372) (lf 139653278580836)) (node (lf 12953329809) (lf 6241755149) (lf 140754603065566) (lf 12953329809)) (node (lf 1433647) (lf 999917878962077846) (lf 3211569) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 3154436111) (lf 119311441764505) (lf 3178813)) (node (lf 11745222791) (lf 12685107355) (lf 17114587351) (lf 123155503644696)) (node (lf 14429642887) (lf 141300197744829) (lf 130307430383788) (lf 2031736)) (node (lf 15100813465) (lf 1695823) (lf 141304359002361) (lf 15100813465))) (node (node (lf 11074117765) (lf 1450033) (lf 6376087635) (lf 3244363)) (node (lf 3025491222364862709779) (lf 12685107381) (lf 9445746397715736690848) (lf 139650057355316)) (node (lf 7969714099905612644488) (lf 55531042021381) (lf 1007667) (lf 7969714099905612644488)) (node (lf 15369412773) (lf 13893165199) (lf 3252619) (lf 15369412773))) (node (node (lf 11208351879) (lf 3959840787) (lf 14832853205) (lf 3228003)) (node (lf 10268876933) (lf 69823350956087) (lf 61029808365607) (lf 1572928)) (node (lf 990879889287708812) (lf 127008023044231) (lf 17249018073) (lf 990879889287708812)) (node (lf 15503515783) (lf 123159329734800) (lf 3227927) (lf 15503515783))) (node (node (lf 9731907717) (lf 34088551858198) (lf 69825364418639) (lf 3219847)) (node (lf 10256632912558071889926) (lf 12819325111) (lf 66527500755045) (lf 138552827412566)) (node (lf 53330676293657) (lf 181425459019852) (lf 1153060608667254972) (lf 53330676293657)) (node (lf 4094042157) (lf 52232641470487) (lf 3211559) (lf 4094042157)))) (node (node (node (lf 9798992004) (lf 4058562945784431820814) (lf 136904298930389) (lf 3211583)) (node (lf 44533509398537) (lf 35738222026805) (lf 53332690051105) (lf 136349643374616)) (node (lf 18143619768341) (lf 1153027620231151776) (lf 69826438291503) (lf 139654889193596)) (node (lf 106113677861009) (lf 6375989319) (lf 141304358969537) (lf 106113677861009))) (node (node (lf 1105927) (lf 11879702673) (lf 1810525) (lf 3227987)) (node (lf 46730922074131) (lf 139101174472885) (lf 1876069) (lf 123157516910646)) (node (lf 972865490711117960) (lf 125358017388676) (lf 67076786634802) (lf 972865490711117960)) (node (lf 1368103) (lf 8781650092566125265038) (lf 3326211) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 29140480991253) (lf 15101305037) (lf 3244397)) (node (lf 117108257235077) (lf 11732417495893935570990) (lf 495453140528414758) (lf 117661971955796)) (node (lf 10805797015) (lf 7047012421) (lf 8389615675) (lf 10805797015)) (node (lf 11879637129) (lf 6107619411) (lf 3244315) (lf 11879637129))) (node (node (lf 95117487743109) (lf 12752183462) (lf 140202833862875) (lf 105562780467216)) (node (lf 100615582834835) (lf 140200551833775) (lf 15638257893) (lf 1835104)) (node (lf 1319065) (lf 1679437) (lf 69826438225983) (lf 1319065)) (node (lf 7315365933) (lf 51682885648406) (lf 3326247) (lf 7315365933)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 1117015867454570708) (lf 3326271)) (node (lf 7674566190327676371080) (lf 68723839311925) (lf 53332622934048) (lf 105565196386356)) (node (lf 17593863946260) (lf 1613893) (lf 140203773452495) (lf 17593863946260)) (node (lf 55528894341157) (lf 6375989263) (lf 141303956119745) (lf 55528894341157))) (node (node (lf 4764852231) (lf 106114751766673) (lf 53332555767885) (lf 3293533)) (node (lf 46732801155093) (lf 12685058221) (lf 59930162274341) (lf 136351656640566)) (node (lf 1269907) (lf 6912925767) (lf 2039989) (lf 1269907)) (node (lf 1324087980348203014) (lf 6510223437) (lf 3244303) (lf 1324087980348203014))) (node (node (lf 13745036271621) (lf 29140413874196) (lf 16980353229) (lf 3211631)) (node (lf 1237015) (lf 12953575611) (lf 128108608413863) (lf 136353669906516)) (node (lf 999887088542466190) (lf 57179973926980) (lf 2072701) (lf 999887088542466190)) (node (lf 127555161342088) (lf 51132995625029) (lf 3293473) (lf 127555161342088))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 15101321431) (lf 1179664)) (node (lf 14429659287) (lf 1581121) (lf 1941613) (lf 126459138850916)) (node (lf 10805780625) (lf 6241755205) (lf 69826371108926) (lf 10805780625)) (node (lf 15906349229) (lf 119311441649815) (lf 3260715) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 12819226767) (lf 1794139) (lf 3211591)) (node (lf 1204243) (lf 11658900734477227950124) (lf 9445746397716005191888) (lf 125356405981236)) (node (lf 119307280507017) (lf 6778691653) (lf 131407076245678) (lf 119307280507017)) (node (lf 12148121765) (lf 14966989007) (lf 3162371) (lf 12148121765))) (node (node (lf 9597689991) (lf 3959857203) (lf 12839366271999406669900) (lf 3277151)) (node (lf 10268876947) (lf 1564735) (lf 486445941139210276) (lf 117660629778496)) (node (lf 10403094669) (lf 56630687883271) (lf 1876181) (lf 10403094669)) (node (lf 11745419399) (lf 123709085573265) (lf 3293461) (lf 11745419399))) (node (node (lf 84122371432583) (lf 34638307680295) (lf 53332690001999) (lf 3309935)) (node (lf 47830433718279) (lf 140200686117047) (lf 1071984270166769830) (lf 125358687682646)) (node (lf 999903581216882830) (lf 57179973910536) (lf 68727664902236) (lf 999903581216882830)) (node (lf 1433773) (lf 46734747664404) (lf 3227941) (lf 1433773))) (node (node (lf 113809185431687) (lf 4228341787) (lf 14967070935) (lf 100065759117336)) (node (lf 12282159251) (lf 35738289143840) (lf 1639378441399271468) (lf 1884262)) (node (lf 15100813457) (lf 14832738501) (lf 140754603065534) (lf 15100813457)) (node (lf 3288719399) (lf 122060287959190) (lf 3309873) (lf 3288719399))))) (node (node (node (node (lf 141838207991812) (lf 7449468967) (lf 136904298930391) (lf 3277117)) (node (lf 13892706439) (lf 12819325083) (lf 17114587343) (lf 125354526933016)) (node (lf 14429905047) (lf 141300197728433) (lf 138554371571884) (lf 2064508)) (node (lf 12953329809) (lf 5436465223) (lf 141304359002337) (lf 12953329809))) (node (node (lf 13221601413) (lf 35737416605713) (lf 8255168603) (lf 3260747)) (node (lf 84672462880915) (lf 16980091067) (lf 9445746396616225063072) (lf 105565330604086)) (node (lf 972865490711134356) (lf 11953940565911115702276) (lf 811091) (lf 972865490711134356)) (node (lf 15369281669) (lf 16040845519) (lf 3260675) (lf 15369281669))) (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 16980353243) (lf 3309923)) (node (lf 12147957909) (lf 69823350956079) (lf 56631493189671) (lf 136352327729216)) (node (lf 990895282853200020) (lf 117661570228358) (lf 140754200363224) (lf 990895282853200020)) (node (lf 127005875364007) (lf 5839167571) (lf 3277079) (lf 127005875364007))) (node (node (lf 10268778629) (lf 30239925518358) (lf 12913153249393756520526) (lf 3309947)) (node (lf 10256777027746147745798) (lf 140200551866551) (lf 7047274597) (lf 139652339056726)) (node (lf 53330676293649) (lf 1695949) (lf 2089087) (lf 53330676293649)) (node (lf 7315267629) (lf 47834326425623) (lf 3227943) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 11879702695) (lf 123709622493337) (lf 3244351)) (node (lf 2951695233922430500872) (lf 68723839311931) (lf 53332689952801) (lf 138548666662936)) (node (lf 13745439023113) (lf 9445602264933595480224) (lf 1648386740300070990) (lf 13745439023113)) (node (lf 123708011454617) (lf 7449731143) (lf 141304358772929) (lf 123708011454617))) (node (node (lf 1543577607) (lf 106114751783057) (lf 53332555817045) (lf 3178845)) (node (lf 46732801122323) (lf 12953559213) (lf 59930162520133) (lf 125356540198966)) (node (lf 155035032051730) (lf 1630279) (lf 2072825) (lf 155035032051730)) (node (lf 56628540203047) (lf 1712209) (lf 3350935) (lf 56628540203047))) (node (node (lf 1122313) (lf 33538661720085) (lf 16980386013) (lf 3260781)) (node (lf 12147925125) (lf 11732696719620923932718) (lf 468430992672604198) (lf 123159530176596)) (node (lf 10403111055) (lf 4765294601) (lf 8523833435) (lf 10403111055)) (node (lf 96768164659336) (lf 5839151123) (lf 3293467) (lf 96768164659336))) (node (node (lf 11611021453) (lf 12752183446) (lf 15101321435) (lf 116557896908816)) (node (lf 118207768879251) (lf 17114325175) (lf 16712016103) (lf 136354475212896)) (node (lf 1319057) (lf 5436448837) (lf 69827176546398) (lf 1319057)) (node (lf 12685025453) (lf 47834259308566) (lf 3162411) (lf 12685025453)))) (node (node (node (lf 4630618117) (lf 12819226791) (lf 1008925627905638552) (lf 3350935)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 53332622835744) (lf 116560312827956)) (node (lf 13745371906056) (lf 5704884293) (lf 140203773452463) (lf 13745371906056)) (node (lf 55528894275589) (lf 7449731087) (lf 1157564759124410592) (lf 55528894275589))) (node (node (lf 2617434119) (lf 12953460881) (lf 68725987057749) (lf 3342685)) (node (lf 46732801122309) (lf 16980091061) (lf 486445941139456068) (lf 138550679928886)) (node (lf 1532059) (lf 5839052807) (lf 2072805) (lf 1532059)) (node (lf 1324114368627269638) (lf 5436448785) (lf 3178773) (lf 1324114368627269638))) (node (node (lf 1677795333) (lf 32988905898004) (lf 1826911) (lf 3244399)) (node (lf 30238247673875) (lf 140200686117051) (lf 131407143297191) (lf 138552693194836)) (node (lf 999903581619568790) (lf 43985163288584) (lf 68727732019293) (lf 999903581619568790)) (node (lf 127555161325704) (lf 51132995510293) (lf 3326241) (lf 127555161325704))) (node (node (lf 1216014783430647814) (lf 4094124083) (lf 15101321423) (lf 136349106503696)) (node (lf 100615582834823) (lf 35738356260897) (lf 68726792429645) (lf 1867876)) (node (lf 12953329817) (lf 7315497029) (lf 141304358887647) (lf 12953329817)) (node (lf 15906218125) (lf 122609976533143) (lf 3309867) (lf 15906218125)))) (node (node (node (lf 9463472261) (lf 16040583343) (lf 6376104027) (lf 3227975)) (node (lf 1543675923) (lf 106115557187765) (lf 8302034753247350751392) (lf 126455917625396)) (node (lf 119307280490633) (lf 5704818693) (lf 139654017433774) (lf 119307280490633)) (node (lf 11611185285) (lf 14027448463) (lf 3187075) (lf 11611185285))) (node (node (lf 10134560903) (lf 3557187603) (lf 12839492374438441861196) (lf 3293535)) (node (lf 117108257235091) (lf 35738356244535) (lf 1062977070777794724) (lf 123158187999296)) (node (lf 12684845197) (lf 12027736550504854511622) (lf 1876149) (lf 12684845197)) (node (lf 15503581351) (lf 123709085556881) (lf 3326229) (lf 15503581351))) (node (node (lf 9731907719) (lf 34638307680279) (lf 69825498701911) (lf 3342703)) (node (lf 47832447000599) (lf 12953575599) (lf 127558852591782) (lf 126458199326806)) (node (lf 1318945) (lf 647245) (lf 68727664902204) (lf 1318945)) (node (lf 12483674284) (lf 50583239688212) (lf 3309861) (lf 12483674284))) (node (node (lf 11745239183) (lf 8254906427) (lf 17114587355) (lf 105563317338136)) (node (lf 14429642899) (lf 35738289045536) (lf 139104127590573) (lf 136354877866086)) (node (lf 15101075617) (lf 13758931085) (lf 140754602934462) (lf 15101075617)) (node (lf 4228259887) (lf 118761685827734) (lf 3195187) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x452387c33507d5 0xad412c4711816a 0x9620d4c0cf0352 0x15ca389c0cf0346) (w 0xf1c1f647158a92 0x157429183d88e2f 0xb5c17081de8e33 0x1c6e291857285af)) (q (w 0x8ec38ec0b504a5 0x120624083f88e3f 0x167c390c5d90335 0xc22391c0070b3a) (w 0x16408c4725839a 0x1ca629282648e4f 0x11be23b846f06d5 0x32395c52b07d9))) (q (q (w 0x8ec132472d8186 0x1cc61e383da8e5f 0x32399c0f507f9 0x17a239ac0eb01e2) (w 0x5e409545e98cb6 0xb5416f81de8e6f 0x1ce60bb812a85bf 0x188a39dc4a90995)) (q (w 0x196c327473d8cca 0xf1c1f5464f8c66 0x1d0629383ea8e7f 0x1d0e17182db0d71) (w 0x12ea3a2c2ef04d5 0xbbc13747478a4e 0x1d2e2a4856e8e93 0x15ba3a6c47507f9)))) (q (q (q (w 0x1d461f5874f8a46 0x15c23a9c3c707b9 0x6740ef47558a92 0x1d6616285728eaf) (w 0x714026475b8a92 0x1d7e0b681528ebb 0x77a3b0c16d0245 0x8ec12a47638462)) (q (w 0x82410282628ecb 0x1d9e0b68154840b 0x18a22d5c5ab0b91 0x76c1b285f70c82) (w 0x1da60e082708b93 0xe461c883970ea1 0x17e21cbc19d04b1 0x9aa2fcc1db0b5e))) (q (q (w 0x1dae16d87518382 0x1cca3b6c5290975 0x19842e24733890a 0x1114228836a8b8b) (w 0x172e2d785ca8edf 0x4d4006477181ca 0x1dd609a80a68ee7 0x77a3bbc1bb04d5)) (q (w 0x60c35f42e785ce 0xb1417f4779830a 0x1df6223836a8ef7 0x76a3bfc52b07b9) (w 0x11e425245f78bee 0x4e40aa44a582f2 0x1e0e077800c8f03 0x3b4006478581f2))))) (q (q (q (q (w 0xacc189478781ee 0x1ac04947898306 0x1e362a485608f17 0x1b4a3c7c2c504c5) (w 0x2f40064791886e 0x1e323cac0c50f27 0x3140964797852a 0x1e6e09e80928f33)) (q (w 0x1e761b2873d0ca9 0x14943ac479f8a22 0x168a3acc45f0f1e 0x1c2f987a18cc2) (w 0x1c3d086248f47 0xa542af47a186ca 0x1e9e11d82508f4b 0xf623d4c45f07d5))) (q (q (w 0x111c21547ab863a 0x4e421544478272 0x1eb629482628857 0x77a3d7c23b04c5) (w 0x1df2153c2a70572 0xa1c179477d88aa 0x16b2179c15b02aa 0x149c25b45ad8b5e)) (q (w 0x15723d8c3d90b5f 0xb143d747b38a92 0x1ede14a85608f6b 0x1b023dcc4850af5) (w 0xe841a347bb863a 0x15ec02584850f7b 0xfcc2bd47bf89ae 0x1ef42bd47c18a8e)))) (q (q (q (w 0x1f1614a83008f87 0x1f1e22f80df07e1 0x6b40e187b50d51 0xc4415782de8f93) (w 0xc323e5c1710626 0x8c40ef82df0542 0x1f3e0b887cb0f9b 0x1a5c3e486bb037e)) (q (w 0x14cc36c85330a6a 0xc741ef47c98f7e 0x1f360b887cc8fa3 0x1c7a3e9c5350d41) (w 0x10dc3db47d5852a 0x1f4435747d78a92 0x10dc05a87d08fb3 0x1f3e3e786c08fb7))) (q (q (w 0x168e2d285a3000d 0x1f5c0df87db0f9d 0x169629887d30e12 0x1f3e12a852b07b5) (w 0x1a2c3df85a50f91 0x1f2609b81568b4b 0x197a3edc31d0d39 0xc7435747dd8bf2)) (q (w 0x1f861bb855c8fbf 0x5223f1c1bf03bd 0x2d43b247e5826e 0xb2c23085728fcf) (w 0x17bc31081db06ca 0x17640cd87ce8fd3 0xc7418b87e90b3e 0xf7c1ed83c9063e)))))) (q (q (q (q (q (w 0x15242b082910532 0x76a3f4c437016a 0x1eec1ef47a38f46 0x2d43f487d88fd7) (w 0x70c29886a1086e 0xeec24c47d98d16 0x1fb629282528fd3 0x1fbe3db8295016a)) (q (w 0x1faa3f8c7d10df5 0x1fbc3ec87f10b1a 0x10dc3458249016a 0x76a2d2c5310b4a) (w 0x1f4437b45f38be6 0x1fae29084b68fb3 0x77a312c62506c9 0xa940ef429f853e))) (q (q (w 0x148c2b042a5856a 0x1f4a3f9c3d90fe3 0x11fc21545a58b4a 0x11fe05a82548857) (w 0xa223fac06b0295 0x14942b947f7826e 0x167c2ce80068ff3 0x167e09a81568b3b)) (q (w 0x16943fdc52f0e0d 0x1ff606f83ee8b4b 0x10dc3ffc0b50e61 0x200e22f873e9003) (w 0xc22402c4370929 0x4e41b5480782f6 0x202e11d82669013 0x99a406c7b50d55)))) (q (q (q (w 0xbbc2c1480f8a56 0x204e058811a9023 0x25a2d2c5a50da5 0x14942b0481580de) (w 0x117c24a481784a6 0x30e06187749033 0x169240dc1c30d4d 0x200c35445a58a66)) (q (w 0x207e0318094903b 0xcbc0d687591039 0x1ed23acc1ad101a 0x5b4093480d835a) (w 0x1cd2410c795103b 0x2096096882380ce 0x1e540b688219042 0x209e2a285a50096))) (q (q (w 0x1ef2414c04f06b5 0x1cf431c47bd87ee 0x1ac40f473d86ca 0xaee14282ba903f) (w 0x4d4415c0670019 0x22a417c123105b 0x10dc24c48318432 0x20be3ca882e9067)) (q (w 0x20ba41ac5330da5 0xa7a417c76702da 0x1634362429f8552 0x200c3ac86988553) (w 0x1af234cc709065e 0xcbc34c86cb1006 0x1aec3ac86d88d33 0x77a34bc6990d2e))))) (q (q (q (q (w 0xc4a34cc2a1055e 0x1a5c34c81830f9a 0x102c1a383a10af6 0x12c29a85330a8e) (w 0x209c2d284d709aa 0x151a2d2c1c3037e 0x1f0a34bc6f30826 0x1a5e02586970f82)) (q (w 0x1b643acc3c70ff9 0x151c203840d0dce 0x1a4437986b9065e 0x135c2d286970f7e) (w 0x2022206c1c309aa 0x11bc0ad8157074a 0x14cc38f86d888df 0x1b2c14a81c30d72))) (q (q (w 0x1bcc2c8870d0b2a 0xfba26ac40d0b4a 0x1e143738697878e 0x4b4093806701aa) (w 0x8ec12980a9030a 0x14cc36c81c30d72 0xa5426a86910826 0x1c342ca86cb065e)) (q (w 0x10342d286f30b22 0x135429a86a489ab 0xfbc06a882e89ab 0xd1c1d083a5078e) (w 0x12c19787330db6 0x162c29986cf0a8a 0x15162d2840d09aa 0xa542a2871f0d09)))) (q (q (q (w 0x14cc29a86cf0d36 0x1bc435f81c30d5a 0x13542c2858b0b1a 0x105a206c5a5081a) (w 0x149c26544178682 0x2240ac44d587de 0x161603f80988a8b 0xfe22c8c06f0295)) (q (w 0x11ac1fc447188e2 0x1efe3dd83dc8f0b 0x9c23e0c4a90999 0x147a025c0490096) (w 0x14342e447c38746 0x149c26747cd8a16 0xc4c16c8698904f 0x1f6c1ee482f8622))) (q (q (w 0x840934837878e 0x10b41f048398256 0x20f606382589077 0xfba0e3c1c704d9) (w 0xcd41f8483f904e 0x210e16e826c9083 0x962422c40307f9 0x1b82010c0210046)) (q (w 0xcd41f74847866a 0x212e10a857c9093 0x1a426c2d70622 0xaf418645ad8b5a) (w 0x1fc0ad484f8516 0xb9e17682e690a3 0x85e137821704e1 0x56a429c47307f9))))))) (q (q (q (q (q (q (w 0x2156175826b0432 0xcd442bc4a9099d 0x5fc16f831090b3 0x217619a869690b7) (w 0x217e15882a303bd 0xb6c135484b9096 0x218e079874890c3 0x21960ef82e90afd)) (q (w 0x20c2433c31d0df1 0x40c3b54045808a 0x207e0c0881e8ed7 0x11ba418c4e710b1) (w 0x11941c8446f82e6 0xc1e183884a8723 0x1a2d4c5a9000d 0x169c00345a18b42))) (q (q (w 0x169e2f781da800f 0x76a2f7c5f103b5 0x180412341db8bea 0x17d62ff82468be3) (w 0xd92123c603048d 0x188c1b245ff8c42 0x180e31383648c03 0xd92310c62906c9)) (q (w 0x18b41e843658c56 0x188e32284aa87a3 0x12aa313c6490955 0x19a42a944ab8c8e) (w 0x154e33385528c53 0x178a2e0c6630b81 0x198c2d345e38cc6 0x17fe33185fe8b4f)))) (q (q (q (w 0x176a2dcc6650b71 0x19942d045db8cca 0x17be33285ee8b43 0x18022fac6650be9) (w 0x19842dd46018cca 0x177633085dc8b77 0x186a2f3c6610bcd 0x198430f461b8cc2)) (q (w 0x17c633085f08c3f 0x188a1e8c66107a1 0x196c32c46238cc2 0x1e32d80068c57) (w 0x180a0edc65b03b5 0x19042de46038cb6 0x173e32085ce8b7b 0x18d22eac6410ba9))) (q (q (w 0x190431f462d8c82 0x16a632085a88c6b 0x1852310c6410c41 0x185c2f046158c2e) (w 0x174630b85d08bc3 0x16fa2f6c6170bd9 0x185c30545bf8c2e 0x175e30b85d68c17)) (q (w 0x952181c303060d 0x8f43d143078a52 0x70c26f4617847e 0x190611d82528c7f) (w 0x168a322c2e704dd 0xfc41e78647866e 0xc7437d464987da 0x196e171857e8cb3))))) (q (q (q (q (w 0xb841884661890a 0xc42181c85f0606 0xc0c186466385b2 0x84410e80928ccb) (w 0xf2c1e487a08ccf 0x9640c884ba8cd3 0xf7c1ec80a90a4e 0x21663bf82529097)) (q (w 0x8d611a822f03bd 0x32434c0d70b45 0x28c098486b8182 0x111e23e84468147) (w 0x30409a80ff014d 0x21b600385c688fb 0x90c13240e981d2 0x14b2438c0d710df))) (q (q (w 0x10bc1ec4873895e 0x10bc22d849490eb 0x21e6242857e90ef 0x99243dc01d07bd) (w 0x76c303487d8a56 0x198214ec29d0c0f 0x5bc336487f8b12 0x220629282628cdb)) (q (w 0x24a441c5890afd 0x21a2442c07900de 0x76c308488781b6 0x222e13a8889859e) (w 0xcb61bf80270659 0x1582446c2410a59 0x414006488f8a9a 0x8042b8489181fe)))) (q (q (q (w 0x192c27e489383fe 0xcbc1ad48958bfe 0x7f44408892912f 0xbbc2bf488183fe) (w 0x7fc0fe82689133 0x22760f285629137 0x227e27b83230f61 0x1572450c28f111d)) (q (w 0x1fae27b836f0fd6 0x133a451c4850d95 0x7f43e048a58072 0x12a425c47c18402) (w 0xe341c984ca914f 0x229601b88a49153 0x1c3243cc2ef10f1 0x12a425b48ab890a))) (q (q (w 0xdd41bc84bc915b 0x18cc0568440915f 0x22c631286030b46 0x15ca459c5f90ca5) (w 0x1b1245ac2c10aa2 0x22de38387090b12 0x229245cc379096d 0xe2c2b748bb8952)) (q (w 0xbf245ec461092e 0x12c429648bf8582 0xddc1b244b18aae 0x22760f3889c9183) (w 0x9ca461c2bd0ae5 0x15442b848c5820e 0xdbc1b98718918f 0x188432884fa9193)))))) (q (q (q (q (q (w 0x233632f85109197 0x22fa467c2970f45 0x184416848bf851e 0x18461e483d885a3) (w 0xd62468c32106b1 0x116c31048d3862a 0x116c31248d588c2 0xf2443a48d788c2)) (q (w 0x2366083874890eb 0x125a46dc3b90931 0xcbc20048dd8776 0xa2c3f948df81aa) (w 0x87c28e484b9096 0x71a470c57f0af6 0x1e404941c785d6 0xd541c6849691c7))) (q (q (w 0x14c08c48e58762 0x1f063e082fe91cf 0x23a618c84f7096d 0x125a475c4a91151) (w 0xccc1aa48ed9152 0x13dc191871891df 0xb0c0d782628e33 0x23ce0d9826691e3)) (q (w 0x17dc2f985a9110e 0xe2c1c384ca91eb 0x32476c8ed11ef 0x144a47cc05f00ca) (w 0xc7442548fb8caa 0x89e11383009097 0x158247ec1bb04d9 0x7ac0cc48ff8a96)))) (q (q (q (w 0xc9405983de9203 0x136420684da9207 0x1243de49058ace 0x1c2e380e48f7b) (w 0x199616e8664920f 0x1d32484c31d06b1 0xff23a6c40901ea 0x1624332490b81f6)) (q (w 0x15f62c4857c8ccb 0x2136157884d0d31 0xffc1fe83a10691 0x2436078812a8743) (w 0x243e093803f0259 0x49a3dec7bd09c1 0xabc184491181ea 0x209e413870e855f))) (q (q (w 0xaf406a826b035a 0x13a438a89139082 0x169426d4915866a 0x13ac42545a589b2) (w 0x31403181229097 0x245e0d6883080c7 0x246606c80dd0b59 0x192631283650c92)) (q (w 0x18921c8c3910731 0xc7425d43998bba 0x24762c6857e9237 0xffa48fc31d07b9) (w 0x116424a43ff8212 0x227418049218862 0x10941ed489d852e 0x19c3cc4923883e))))) (q (q (q (q (w 0x249e0b28114924b 0x24a62c0822102b5 0x1cca495c1a504b1 0x13c1ac4733880a) (w 0x11e42c0492d824a 0x24be2ee819a8b03 0x3140a5801f0249 0x24ce16282fa9263)) (q (w 0xc3249ac0590235 0x1a4091493782ee 0xb1417e493982ea 0x24f614a82fc9277) (w 0xff249fc5090995 0x10024a0c3f90092 0x117c3ad4943820a 0x251e1a18400928b))) (q (q (w 0x24aa4a4c0f10245 0x7dc283494b8556 0x253616282648a0f 0xa54128494f8476) (w 0x254e0c884be92a3 0xfe24aac0f50249 0x10dc1ec49578692 0x256e0e181d292b3)) (q (w 0x144a4aec185024d 0x230c135495f840e 0x25860e182709187 0x48a39bc0fb0e6d) (w 0x1f0c26f496381e6 0x1cac133496589b6 0x25a617487f692cf 0x1d761a280790eb9)))) (q (q (q (w 0x1e8a4b5c0c50019 0x23c413382bf013e 0x85428f496d84c6 0x1d8e1158762842b) (w 0x25be1bc841f06c9 0x25c616482cb0b91 0x132c26782070369 0x2bc05b85ac92e7)) (q (w 0x1fce21b87f292eb 0x9924bbc4e90df9 0x77a4bcc0df0e56 0x3cc13542838506) (w 0x9400f81ce92f7 0x9630b8252803f 0x49a0e7c2990ac1 0xd2c2494617882a))) (q (q (w 0x74483497d87d6 0x94c12b823b047e 0x13b431f497f87ae 0x24be49785f29303) (w 0x14724c1c1eb0ac5 0x9424c2c2210756 0xc324c1c2991306 0x261e16e858f109a)) (q (w 0x38c133803b07dd 0x262e209895c9313 0x1da24c6c2d911f9 0xbac13547698212) (w 0x1d3e3a783ec931f 0xd523aec05f0eb9 0x117c2b7499186ee 0x10dc39849938a92)))))))) (q (q (q (q (q (q (q (w 0x265e27d855e932b 0xd1a4ccc79d0a25 0x48a4cdc4db0746 0x18fa4cec0f700c2) (w 0x7dc282499f9336 0x15940a585370706 0x268605a83da8a0b 0x129a2c2c22d0b09)) (q (w 0x153c296439d873a 0x26960b283009347 0x4b240ec0f51039 0x14f419649a780ce) (w 0x141a196c14b07c2 0x139442b43838706 0x215e27288ba8a0f 0x229a3aec1050eb9))) (q (q (w 0x10ec38c48a789ca 0x2e00583a08e33 0xf0a1d0c183130d 0x227a1b3c3c506ce) (w 0xdc43f543c38876 0x1fae21d88c8878b 0xd9244fc45f0e1d 0x1a9a45dc42f086a)) (q (w 0x189c29648c9820e 0x38412f85ad130f 0xfb438a8337066a 0xf1c18e831f07d6) (w 0x95212fc3c707b2 0xf1c3d549a9832e 0x26b62c3857a9357 0x22ea4d7c0df0e2d)))) (q (q (q (w 0x26c63d583dd12ea 0xcd41e780d907dd 0x26d620c84a09367 0x26de13a827704c5) (w 0x8040ff87ad0999 0x26e619a84ca8f5b 0x37c08b49bb8952 0x26fe29383da937b)) (q (w 0x1a3c35b88630e19 0x270e06c83ec9383 0x271603081c103a5 0x11a24e3c33b0f41) (w 0x99a4e4c6010c72 0xf624e5c0e10486 0x233a4e6c43b0fc2 0xf6c1ec85610036))) (q (q (w 0x16742db80b8919f 0x1cfc1c4835a939f 0x63c09649d18662 0x13ac37b49d3881e) (w 0x275e1dd867493ab 0x324ecc5170b05 0x7ac27e49db81d6 0x277629384bb096e)) (q (w 0x273a1cec39d0941 0x277e06f80e101c6 0x1582421c1c31085 0x58411349e1852e) (w 0x1516178854493c7 0x51c10e81f30505 0x7ce0ab8767028a 0x994131803701cd))))) (q (q (q (q (w 0xfc02183fa843b 0x153c231856e807f 0x279639485708507 0x279e23184650b91) (w 0x1c724f4c4eb06a9 0xef41b5471d847a 0x161c44c49eb877e 0x125c1b8849493db)) (q (w 0x27c61d885c893df 0x27ce2d485eb036d 0x136a4fac6030c65 0xd924fbc1c309da) (w 0x18409549f992ea 0x8c0e849fb801a 0x7d40a541d583aa 0xfc09241f583ee))) (q (q (w 0x18bc21e403f81f2 0x6439141f78bfe 0x12f24fec25104a6 0xc7427583dd049e) (w 0x6c428684d093ff 0x18944ba8623066e 0xfaa0d8c5c906ca 0x189a500c4650662)) (q (w 0x280e19a833712ea 0x137a502c19504a1 0x273a503c1c5068a 0x11643124a09813e) (w 0x8042884a0b88ba 0x283e18b87a0941b 0x284611d80df04c9 0x250a509c45f0e29)))) (q (q (q (w 0x81c0db4943868a 0x285e1a384e0942b 0x97a50cc0fb04e1 0x45a12fc54908be) (w 0x3344e94a1b816a 0x28761488640819b 0x1ff250fc0df12cd 0xfb2510c2670a56)) (q (w 0x3ec0954a2381c2 0x1fe63fc8262944b 0x289e06f887d0ff9 0x28a62f281e90bdd) (w 0x12e2515c0190331 0x48a25cc1e903da 0xbbc4bd4a2d81ea 0xa3414985f8945f))) (q (q (w 0x28ce38d870e9463 0x209a51ac4370fdd 0x38c41f4827866a 0x10cc2ae4a37867a) (w 0x15242af4a398a96 0x28f605a891e9477 0x28fe4b985a90bd5 0x26e2520c31d096d)) (q (w 0x2312521c70f0a4e 0x2d442c4a4585b6 0x29260648126948f 0x452525c0470691) (w 0x10dc4254a4d81ae 0x245622f8914949f 0x294625d8901096d 0x2162529c23d04a1)))))) (q (q (q (q (q (w 0x127a52ac0b5063a 0x127e22584750806 0x184618e84330c21 0xcd41e6846307d5) (w 0x296611f80e894af 0x215c1f480df12e5 0x3f40614a5b8952 0x297619e85068187)) (q (w 0xed41ae83750931 0x14c2d085fa94bf 0x1572530c22900ae 0x1cc2531c54b083e) (w 0x157a532c717021a 0x942533c54d0522 0x442d14a69896a 0x29b618a875294d7))) (q (q (w 0x10fa537c1651279 0x239a301c6030c66 0x10d424c48e781ba 0x24c0a0815494e3) (w 0xcc0188a208283 0x9f40994a2181be 0x9f62f785e48267 0x29ce1c4838d06a9)) (q (w 0x41c4224a75862a 0x9f613e81b694ef 0xb0616382c10bed 0x94253cc3c71399) (w 0x31c30b4a7b83c6 0x29fe29084cc94fb 0x236a540c4590b91 0x38c2d148db8872)))) (q (q (q (w 0x2a1615f85f29507 0x28da543c4150255 0x82c2664a378366 0x21b410e4a898406) (w 0x234e02788d290db 0x1d1a545c1831491 0x93c25d4747863a 0x2a363d587d10a4e)) (q (w 0x2822435c0cf10d5 0x11e44f64a098072 0x2a3e2c3857e93db 0x24642d6833d07dd) (w 0x2a4e211852c9523 0xfac54ac38f0e95 0x18dc21f4a9788ca 0xfbc1f589191246))) (q (q (w 0xf1c1ed83dd06ea 0x2a6e1b1843e9533 0xd9247fc43311fd 0x157a54ec5ad0c22) (w 0xe342ff4a9f89f2 0x248c21f8a990c5e 0xf1c1ed83dd06ea 0x45448c88ba9533)) (q (w 0xf1c1ed848d08ba 0x164c22789b49543 0xb8c4414aa38316 0x2a96317843e9107) (w 0x1724325854d132d 0x157a325c4330bfe 0x192c55249978a9a 0xb142b8464b8bfe))))) (q (q (q (q (w 0x2a9e2a9852c954b 0x2aa61f7834f022d 0x1234555c0150235 0xf1c1ee83db1542) (w 0x2ab609b81529543 0xf1c554caa907b9 0xd9419b85ac955f 0x2ace2ad82569563)) (q (w 0xd92303c6070535 0xb3255ac4330662 0x1d2c38a82750416 0x16a41234ab78f1a) (w 0x152453c8364848f 0x126255cc46308ca 0x65412b4abb82ca 0x18541664abd8526))) (q (q (w 0x2a7a55fc20b06ca 0x14ec3474a9f852e 0x19f2561c67b1583 0x11b41b54ac593da) (w 0x2b1e43186ac88db 0x10cc2e4828f0c95 0x2b2614789968c97 0x1e8618f83310f41)) (q (w 0x14b2565c8630d65 0x72426f4acd84f2 0xb4c16c81de959f 0xd92568c26f05b3) (w 0x153c1b24ad3862e 0x15d42b9838f15ab 0x153c1c7860295af 0x268a56cc5730aea)))) (q (q (q (w 0xc7418b87a11406 0x15ca56dc0af078e 0x17fa56ec55104ea 0xdd421f862f0662) (w 0x2b8631084aa95bf 0x14b4571c331066a 0xdd456f855915cb 0x2b8c3108aa695cf)) (q (w 0xacc3534ae98662 0x10ec219862495d7 0x2bbe22786e895db 0x1b02578c44f0d7d) (w 0x1abc37486870742 0x294e1488a5295e7 0x18a254dc35f1535 0x1da211c42304f2))) (q (q (w 0x2b3412940778412 0x2b8c3d0823f15d2 0x22ec4ba83dd078e 0xcc41e3842f086a) (w 0xfac00d8a088413 0x28261e3871707b2 0x1e82566c02f06b5 0x26d2571c317066e)) (q (w 0x164c37949b582e6 0x2bce57986fa95d3 0x2bd62c485870d7d 0x2ba657a8ae90d95) (w 0xfba052c0e10149 0x9fc3144af581c2 0x1ebc26886270a5a 0xb742bf427f8476))))))) (q (q (q (q (q (q (w 0xe3407283ee8c53 0x25d400383650b8e 0x2bde05780b7078e 0x1a52563cac70d09) (w 0x162435286930c52 0x26b2314c6a50d2a 0x3844374af98a2e 0x2bee008835c90df)) (q (w 0x2bf634889630d71 0x223257fc09f120d 0x27c05c488d8a9a 0x6c1b285bf1092) (w 0x20a641481229603 0x21ca581c2c30bed 0xaac18645578aae 0x2c164b889c890e7))) (q (q (w 0x1a42314c6290d45 0x5c43624ac5958a 0x19b60b8866c960f 0x5cc2c782e310e5) (w 0x2c26177826c90e7 0x91c2f581d90369 0x1cec266833d0b52 0x297412341b58952)) (q (w 0x6d428981d9040e 0xf6c0508a910cbe 0x12a41e3852d1206 0x133643986f0836b) (w 0x1b22439c58f0dd9 0x26244fc44cd899a 0x25644ca823b0646 0x240e1e3868f0cf6)))) (q (q (q (w 0x27e634a89a10cfd 0x297635289a10d21 0x2622585c22b0d31 0x2c364ba89898476) (w 0xf6c054894b0ded 0x1a824a5c9ab078e 0x2c463458b0f816a 0x8c416b494b9296)) (q (w 0x1cc2589c30d0626 0x14fc37b494b9296 0x2c5e06a8126962b 0x2564571841507de) (w 0xf8c1e9848908b2 0x60c3838543078e 0x2564439865a92b3 0x2a422b86a1015e))) (q (q (w 0x25664c189fc8cb7 0x26ac4a58b150cb5 0xfbc06a88288cb7 0x20a64e4838d0712) (w 0x252e1c48acd07dd 0x196e398865b0e11 0x2b364c4897515a5 0x11a232dc65b0d89)) (q (w 0xfba58ac35f06c2 0x2a8c34d4b1995c6 0x115c4414aa387a6 0x1d8c18448838cb6) (w 0x220c29d8a5c9637 0x2c4a58ec65b078e 0x25ea181c5890606 0x1ae43a18afd0e4a))))) (q (q (q (q (w 0xf6456681770216 0x11741e380a90566 0x1cc429d86a508b2 0x51c14387628e4b) (w 0xacc2278789061a 0x1bcc0c78ae90152 0xc341698762850f 0x1d8c33142d38626)) (q (w 0x198e16982a310be 0x220c392828707b5 0xa1e32d83c7163a 0x1b1232dc2f103bd) (w 0x2d433e4287850e 0x53414447258d26 0x2a420a6c64503be 0xf1c33d869f015a))) (q (q (w 0x1e261e38b0c8513 0x221c08c8a210b45 0x1c943c4867b015a 0x168c071889a90bf) (w 0x220e161886f05fe 0x1a1a566c89d0bed 0x217c1b24ae98f56 0x11741b7848f1416)) (q (w 0x256242fc01b08b2 0xa544c480af0476 0x2aec34789030cf6 0x116422e872510be) (w 0x217e1e383d90e62 0x12242a182f50b35 0x25664508acc9207 0x22944b94acd9106)))) (q (q (q (w 0xb0c58081b695fb 0x2e4002886f1396 0x117450585bb0bce 0xa1a580c01b08b2) (w 0x12d40cd49039206 0xc040ff82fc961b 0x1a4c35b829512b2 0x220c4ac86a2963b)) (q (w 0xf6400d8b1d0f12 0x18844318731078e 0xdbc2478a0b06ca 0xf1c1ec845908ba) (w 0x1a420a812c9107 0x256605483d30cd6 0xd944ac87891601 0x1174244854307c6))) (q (q (w 0x42c1e383d908b2 0x158a4acc16702be 0x1a4c35b8b1d852a 0x158c17b8728963f) (w 0x1a8c4ef872994f2 0xf1c1ec83770036 0x16b401983ee9643 0x59405689190232)) (q (w 0x2c0433e4b23878e 0x116422e83651646 0x2c961e383d90036 0xdbc55d853f0d0d) (w 0x22645924b278646 0xf1c1ec8457164e 0x92448182870e62 0xf6458086b2964b)))))) (q (q (q (q (q (w 0x9241438731078e 0x1aba593cb250216 0xddc3944b298a7e 0x2c9a394c3c707b2) (w 0x218c1e383d9062e 0x14941284b25964a 0x24e406a8b18964f 0x2c840578b1d0cf2)) (q (w 0x59c4ac8377163e 0x116442f88830932 0xf643988b250152 0x115c44c8287078e) (w 0x1edc33d46799206 0xdbc1b247b78d1e 0xf6400d8abb1646 0x1bea42fc731078e))) (q (q (w 0x92458083230a7e 0x2c72441c3c707b2 0x220c35287891182 0x1cc433c870d0d72) (w 0x116442f83c707b2 0x185a441c28708ba 0x2306079889982da 0xf8c1e986790d22)) (q (w 0x1cc405484890a86 0xa1c22e845910be 0xc7459446799106 0x277c441c3c707b2) (w 0x6c4e4838d07de 0xf1c33c824907b2 0xf1c57449038e62 0xfbc1a783d89273)))) (q (q (q (w 0x25a40ef434f878e 0xec46781fb12b3 0xd3c08c82f704d2 0x277c1f78939015a) (w 0x9640d2819d0d66 0xa1c45085610516 0xf6400d80a90492 0x240c2138731078e)) (q (w 0xf6425688669207 0x14fc37c4939878e 0x240e481893912d3 0x2746091804f13a1) (w 0x2aee1c689df07dd 0xf1c1ec801b0492 0xb0c1344b018e62 0x273c2db803b0b4e))) (q (q (w 0x17e431349cf8172 0x14b416184af098e 0x273c050886f1396 0x298c4f089df07de) (w 0x2c044e7c9c9084e 0x19e414388a11106 0xf1c1ec801b0492 0x219a441c10b0e62)) (q (w 0x240c4418b018a7e 0x2b32481c3c707b2 0x11a4394863b0c6a 0xd841af801b13be) (w 0xf621afc3c707b2 0x2a7231dc3c7062e 0x69413486fb0076 0xa2c08c825905ee))))) (q (q (q (q (w 0xe344e488ff069e 0x1a4405687fd01be 0x240c38686b91106 0x2a433c82870c76) (w 0x1cc41e383d90036 0xfbc087835a8c77 0x2aea394c38d0712 0x1cc41e383d90036)) (q (w 0x193454e84fa9107 0xbdc134803b0b46 0x23fc4f0834f0232 0xd3e4e4842714c6) (w 0x12fc26584ed0d61 0x2724357838d0726 0x14841288191096a 0x13d42b088ff0a4a))) (q (q (w 0x19e43498b1f052a 0xa1c31d83d9062a 0x12d44fe464d878e 0x2c7414a898304a2) (w 0xf6c05789890476 0xd3a481c3c707b2 0x220c05687fd01be 0xf6c1ec801b0cf6)) (q (w 0x2aea1a7c287078e 0xd3c08589cf078e 0x6c33c864d1206 0x22841e383db07b2) (w 0xd7a1a7c2870c76 0xd3c1bb8b1f163a 0x18ec1ec83db0cf2 0xbea1a7c3c7050e)))) (q (q (q (w 0xd7e12889fd03c6 0x17cc29681af0955 0xd7c14682930aa6 0x219c256827f04c2) (w 0x27241c6839307de 0x2c542d485a3078e 0x6da13fc6430476 0x99c1618553898e)) (q (w 0x1342326c3e904ca 0x8ec1af82610a26 0xa3414985f69107 0x12ac47888831207) (w 0x19341f78867095a 0x9fc1b184270a5a 0x8ec32f85a90bd6 0x1a8c05787891312))) (q (q (w 0x6c33c834f0d6e 0xa1c31d83db07b2 0x14fc574427f878e 0x17ae39489c8869f) (w 0x18ee39883c70cf2 0xd3c31d83230ded 0xc8e1e383d90a7e 0x14fc4d588630df5)) (q (w 0x832191c32304fe 0xd408c82f705f2 0xfbc287803b0066 0x17c406e86570be6) (w 0x6d4257852d048e 0xf1c1ec801b1142 0x2b44f085610492 0x3f400640358e62))))))))) (q (q (q (q (q (q (q (q (w 0x143e3a481b58206 0xd3c0d180350df6 0x14fc12c825b078e 0x1cc405485610516) (w 0xd44318658806b 0xd8c2138a630a7e 0xa1c1ec827f0646 0x2d434d4035878e)) (q (w 0xa5453443238d0a 0x1edc33d8525163a 0xa1c39883d9161e 0x1a221a7c3c7006a) (w 0x64426584bf09da 0x13d4128838d0726 0x148458e82951392 0x1edc33d86870a4a))) (q (q (w 0xa1c1ec83150cf2 0x17ac1a78035078e 0x17ae39883c70cf2 0xa2431dc6431629) (w 0x18ea144c32f1302 0x1a7414483ef1232 0x17ac1bb8b1d0cf6 0x6c13f8679069e)) (q (w 0xa1c39883c707b2 0x212434f4289806a 0xf1c19783e91302 0x194c27d45eb8d3a) (w 0xd3c2f583ef1232 0x298c3db89e1016a 0x9fc1448361084e 0x1cc41e383d90036)))) (q (q (q (w 0x1582144c035050e 0xe344a5434f964e 0xddc47f8af71392 0x1a92213cb1d052a) (w 0x9fc144803510c6 0xf64144810b084e 0x19e414383c70e62 0x1c4a01ac27f04b6)) (q (w 0xa260dd800d054a 0x1d24136810301fa 0xd449c442785de 0x1a3a2f5c03512d2) (w 0x1a8c1ed80b510c6 0x9fc01a870d0bd6 0x116442f4035878e 0x14ec01a427f88ba))) (q (q (w 0x193415f8aa68bd7 0x14050886f07de 0xfba31dc0b913be 0x24aa326c0e3066e) (w 0x12ea32cc6f7056e 0x26140ad46798952 0x1a7e17889288d3b 0x2b4a352c8490de9)) (q (w 0x116413f867b0f12 0xf6c39283d908ba 0x161c4da427f878e 0x150c1f183d3089e) (w 0x1a1a394c32308ae 0x9fc39447b7816a 0xa1c2f583db14ba 0x276213fc035078e))))) (q (q (q (q (w 0x1e2431d472985e2 0x18841b285bb0bce 0x116422e83c71416 0xf6400d8555062e) (w 0x1acc08583c707b6 0xa1e143803504fe 0x1a9242fc0e31091 0xa9c34f872901aa)) (q (w 0x1ba457785870a0a 0x2a422b816d1356 0xd413f83c707b6 0x1c2401a8537050e) (w 0x218c588873084ff 0x2302143c27f0bd6 0x20b40f946a58912 0x113c4ce80f30246))) (q (q (w 0x2a435286f3030a 0x9fc1438a5d07b6 0xf8c1e980350bd6 0xd622b8543078e) (w 0x2cc08c8a211161 0x9fe35b868f01be 0x9fa143c0b31645 0x123421b841f0a76)) (q (w 0x9fe01a845d086a 0x1c4c155863b0d91 0x3ac078800d001e 0xf8c35b816d0c2e) (w 0x14ec08580a90a86 0x12241e383d304fe 0x10d420f8621086e 0xd445d85bf0bda)))) (q (q (q (w 0x2a84345427f88ba 0x84c022801e8bd7 0x1ac178854502b2 0x1c4c01582a5027e) (w 0x3c400680670346 0x31c0b6861701d6 0x9fc1ee83150bd6 0x150c1e383e307a6)) (q (w 0x7e213848908ae 0xe3435987fd0d15 0x10ec20f83c71392 0x7c29d8707006a) (w 0x31c21d88288057 0x107c1e3853b1382 0x42c5638179006a 0x1332022c01f0056))) (q (q (w 0x2bec31d413f8a76 0x16e42f4813f07ba 0xdd431c863d0c6a 0x2724234843b06e2) (w 0x42c01a841f078e 0x7e015801f008a 0x3540b680c713a1 0xac00f838d0d2e)) (q (w 0xae14782fc803f 0xbb417382a5072d 0x9b40768288808b 0x2674063804504de) (w 0x7a022c0c7030a 0x10ec4e4401f884e 0xe3401a841f086e 0x213458940ed8eb2)))))) (q (q (q (q (q (w 0x7c350413f8b1e 0x84e1168092803f 0x141213fc07f0125 0x20da144c587054e) (w 0x2612173c0a90a6e 0x14408c43978386 0xd421b86ec80a3 0x3de07b8750899b)) (q (w 0x168c43781330149 0x1e2412a83dd003a 0x17441e389890476 0x4ce05a868a814b) (w 0x2aba282c01f0bd6 0x14dc374454581be 0xf743788a99064a 0x14143428323078e))) (q (q (w 0x1416266801f0492 0x1bc2dcc13703bd 0x17a6153814b028e 0x10d431280a50d65) (w 0xd420f845d1176 0x1dac00645eb803e 0x160a31dc6c90c6b 0xbbc3a2815b072e)) (q (w 0x17aa1cbc0f302da 0x1ab22f5c50510c6 0x17ac2828457072e 0x190c4ba83dc872f) (w 0x107c4e4846906ea 0x18dc05286308a0b 0x262420f85051536 0x17ac1cb863d878e)))) (q (q (q (w 0xe5e00f8035099a 0x1b12266c173027d 0x17ae1cb8173027e 0x167425a81eb0e41) (w 0x95c292801d0abe 0x37406c8a4704a6 0xa5434b868b016a 0x107c4e4838d0bd6)) (q (w 0x10ec1cb8489003e 0x79414d45eb806a 0x175c0b5823d011e 0x46c12a82570c16) (w 0x5400e80170c6e 0xf741c483951536 0x2d454c80010a0a 0x122400f8035078e))) (q (q (w 0x2b143474017872e 0x169c0dc820c811f 0xbe417b82930bc6 0xe4c317823d0996) (w 0xc1c12b838d072a 0x180c21f811b04aa 0xdd400a801d0002 0x2d41ee80171532)) (q (w 0x107c1e385eb011e 0xe5c244801f006a 0x1de409f86a6802f 0x2604361408f8912) (w 0xcbc3dd83350373 0xd54019850485ef 0x5a17cca7306ba 0xc0c35b40179596))))) (q (q (q (q (w 0x2bc4fe43078d4e 0x167414c8720872b 0xc7418f897f0eca 0x27241c482f907ae) (w 0xfbc070843b083e 0x122420f89c9071a 0x3b421d83c71312 0xe5c01a801f002e)) (q (w 0xbe62a9852c81db 0x122401a80ed0c79 0x5e00f8017072e 0x7e17582e503bd) (w 0x1c2201ac4a912e5 0x62c3314017802e 0xb9609b8b1a81db 0x2f40068061150d))) (q (q (w 0x109c35b4397818a 0x141606a8716884f 0x6c01c8a65120d 0x27c1ec83eb092a) (w 0x154e1e387170e62 0x109e21b853b084d 0xe9c11588430a39 0x1624159857d0616)) (q (w 0x1a4c34a86a305ba 0x154c21b84270c52 0x246455583dc884f 0x22ea143c3c7050e) (w 0xa1e1438497070e 0x1c5c1f58ac302ca 0xf1c2a98437084e 0x8c41574427802e)))) (q (q (q (w 0x57c06a82dd0c8a 0x265440287170e4a 0x8c40a642af8492 0x53616e830b0456) (w 0x53415885050c89 0xc0c33e868f0b12 0x27e415789a10d1e 0x532157c249078e)) (q (w 0x1a3c33285890566 0x1e820a6c67d0cfe 0x3641e383eb01ba 0x53405a871707ba) (w 0x10d421b842f078e 0x53600b8427055e 0x28d4157c0b715fd 0xf1c1f58039132a))) (q (q (w 0xabc39843038e2e 0x1c5c1e383eb0072 0x141618e82088617 0xe418582af0ea6) (w 0xc0c38b83c707d6 0xc0e00b8427029a 0xc0c0b282871341 0x109c0a6871707d6)) (q (w 0xf6a0a6c017078e 0x26bc34542879412 0x53600b814d0607 0x185a185c3a30af5) (w 0x25f41ec442782be 0x108c296451d878e 0x26c2211c5ad0966 0x82610483310a0a))))))) (q (q (q (q (q (q (w 0x822282c16d14f9 0x108a104c437078e 0xf7412a82531352 0x12242a185048847) (w 0x5c38b80d50d42 0x5361e983e3029a 0x1360de80850099 0x6f61f58039055d)) (q (w 0xe428e82090299 0x5c1e3871707d6 0x1a6c29f86e8829b 0x154e03087728413) (w 0x1aca2bdc13503e5 0x5c38b80d50e92 0x162606c8ae28afb 0x15f22ebc7a107b9))) (q (q (w 0xa1a2f5c0170606 0x1412143c3c70216 0x14162a183e307a6 0x15ea022c0450d65) (w 0x19c06a800d08f2 0x10b406a812300c2 0x182c05485d68c17 0x10cc21d8039078e)) (q (w 0x1414022816d01c2 0x1c5c1e383eb01aa 0x19c2a94045850e 0x11602286a0850f) (w 0x141638b80d50a09 0x2c022a9c5870e0d 0xf1c1ec85d78a76 0x18a600b85eb008a)))) (q (q (q (w 0xf1c1ec85370fb5 0x17ac02286290d46 0xcbc1f54629802e 0x31c0bc860a8c5f) (w 0x5c2f585050e2e 0xb9c14445058c52 0x35423c81790d3e 0x1a6c35185870e2e)) (q (w 0x114314842d0a0a 0x1160a680170bd6 0xb9e37589810dd1 0xfac1978335063a) (w 0xc8c4d786ad07ba 0x92400b83c70d0a 0x2b9a282c14d008a 0x1564219852d0966))) (q (q (w 0x94c1ed83dd07d6 0x8fc571460b8eca 0x23fc1e3825307ba 0xf4c1cb86168c53) (w 0x28121cbc54307c6 0x5b41cb463d8526 0x5c282871701aa 0xe405a82ae872f)) (q (w 0xa22282c3eb055f 0x1b0a321c44f0d3e 0x1eac57989810742 0xcc419b85a315da) (w 0x42c1e3832f066a 0x5c1e3808f07d6 0x11405b80af029a 0x14b21d0c3970bd6))))) (q (q (q (q (w 0x1eac5718a030a96 0xfac1988aed07b2 0xe8411d89890b46 0x2dc0578017078e) (w 0x2be414443a1808a 0x1b24361847915e2 0xfac19a8185027e 0x5c1e380a90742)) (q (w 0xa262f58397029a 0xf1c1ee82f707d5 0x23e0c2808f027e 0x163c16e82310621) (w 0xe5c00b808e827f 0x182a047c2890bd6 0x5c1e3808f0476 0x23e1448045029a))) (q (q (w 0x4fc36485370f7d 0xc1c38b80d50c8a 0x1c8a09fc3c702f2 0xf7400e81e90846) (w 0x3843b2825307b6 0x4fc11d89890e2e 0x5c1e38289011e 0x23e2f58397008a)) (q (w 0xcc45718aed07b1 0x2bc05b85a3078e 0xe414a88ff0c52 0x161c23c8642827f) (w 0x2a406a813f0e0e 0xe5c1e383eb02da 0x11400b808f0e2e 0xa4c391414d8bd6)))) (q (q (q (w 0x94c2118289803a 0x15f411d80e10eca 0x4fc0a683db07ba 0x23c38b83eb0072) (w 0x1c2400b83c7008a 0x11610181b6802f 0xd92047c9cb10de 0x21dc4f78919070e)) (q (w 0x117c08680b3092e 0x1ea422f87170d16 0x1b2209fc3c7002e 0x1924560414d8a76) (w 0x265422f8a01063e 0xf6c21783dd06ea 0xbde00b83c7027e 0x1c5c17b85890cf5))) (q (q (w 0x10bc1ee87a908be 0x5c1e3813f07b6 0xbde0708ae2827f 0x29e423284631561) (w 0x152434580b3015a 0x246455c4307802e 0x2cc18383ef072f 0xc1e00b83c70d16)) (q (w 0x6741d0c2df05c9 0x10b41558259028e 0x108e0b883c707b6 0x30406786350d65) (w 0x1a2a211c3070846 0x108e18384230a8a 0x77c0068103042d 0x51c0ce8137026a)))))) (q (q (q (q (q (w 0x2a422bec2590e26 0x13e44f386c3048a 0x157c0fd81c70aae 0xc942be828b054a) (w 0x15241e3853f0d82 0x40c13841c7885a 0x304067800d0382 0x5cc35381c7048b)) (q (w 0x108c35f867f0a8a 0xc1c1ee83db1572 0x152453c813f078e 0xe840a341c7802e) (w 0x71e0e386a0860f 0xc241c0823700e9 0xe8416f83070286 0x1d612c819d0346))) (q (q (w 0x2a4183c2ab02e2 0x3f431d4381829a 0x68c29d86b715a2 0x1ada1d0c259033a) (w 0xe84156829f131a 0xab629d86b6853f 0xf1c29d891f0df1 0x71c1c083a18a7e)) (q (w 0x1a5455186a28703 0x4fc2a183e30702 0xbe20e3c1c708ae 0x994133856b0596) (w 0x183c5768ab685f3 0x27c34580b30b46 0x15bc1c787170072 0xf1c00b83eb0a92)))) (q (q (q (w 0x2a414f43038606 0xa7c4d78ac0853f 0x12aa14fc1c70606 0x9ec2ab852d0986) (w 0x15242b78add132e 0x15bc1c78abe84f7 0x9ec17b83c707d6 0xfac2b7838f0c42)) (q (w 0x1c5c21d843307ba 0xf1c2a487150e62 0xa7c1d082f7802e 0x354137429f838e) (w 0x53438a8717057a 0xa7c33f89af0d4e 0x2ada0a6c1c7002e 0x168c1f5860f156a))) (q (q (w 0x1c5c06e891914f2 0xa7e4d783c70a92 0x1a8c076c59301d9 0x2b4059829f0607) (w 0x19ec4d786930d2a 0xa7c17b8302853f 0x1a5433d89af0d26 0x4fc0e3814d0d36)) (q (w 0x5dc03a413f802e 0x1d609f80c70556 0x15ea09fc0611291 0x1d4362414d81d6) (w 0x8c416f40758d42 0xa7e49b8313038f 0xac4151876310b5 0xa7e2c9829f0547))))) (q (q (q (q (w 0x279413484c91429 0x17b446642b1858a 0x81c01d82f7836e 0xfbc4f282690992) (w 0x441ac4303878e 0x532189c31f07ba 0x283a1c0c179089e 0xdc430143a1863e)) (q (w 0xbda211c3d906aa 0x1fe41c784c9040e 0xfac01c82c50aea 0xbde00b8717078e) (w 0x6a4152801f11f9 0x40c00644c38e26 0x258419a86ea8aaf 0x5c22f84c3036a))) (q (q (w 0x3544b086ea8af7 0x15ec2f683ef14b6 0x82429d86f11572 0x15ee00b845f078e) (w 0xec2d085e50561 0x1d6443882690166 0x1ab416280df0a8a 0x117c03a86850af6)) (q (w 0x2cc2d642b1802e 0xcdc5548545815a 0xf1c1f78ab90cfa 0x130c006457b802e) (w 0x15ec08180fd0987 0x12dc00c89008afb 0x1a1c34484a90976 0x1bd42a2891e8977)))) (q (q (q (w 0x258442483370d12 0x2ae42be857b0a7e 0x15ee00b83c707de 0x25842bec53b0e01) (w 0x17ae29d86f88b13 0x7a4305c1e30601 0x22bc1ae81990226 0xf641b285d906e2)) (q (w 0x2b8c2f585450b3a 0xf1c05680b3066e 0x2b0429f846508c6 0x2b045578075002e) (w 0x44e1e383ef0af6 0x12ea0ccc3a107b9 0x1a1c55c831d0bc2 0x2cc1cb457b802e))) (q (q (w 0x258429f80170af6 0x15ee359811301aa 0x51c12c81370ead 0x18ee0b98855054a) (w 0x115c2bd8731085a 0x1acc08980d50562 0xbf413b85f48563 0x17942b685690a5a)) (q (w 0x15f452d873b0952 0xfa41e3810d0bd6 0x36406e819901b2 0x14fc4b082b11582) (w 0xf1c08980d50d66 0x5c232846300ea 0xb1423283028227 0x283449942b1802e)))))))) (q (q (q (q (q (q (q (w 0x12ec25e84c10ab6 0x143432543038d0e 0xf6429f83028977 0x37c1e3801b0032) (w 0x2ae42d685e10eaa 0xac407182c510de 0x152453c86210cba 0x1d4089846508c6)) (q (w 0x118c1e38199002e 0x5c162886f08ca 0x44c03a82b101c6 0xc0e1b883548333) (w 0x117c1e383a10845 0xb14437846508c6 0x66400b80e307d2 0x44e08980750562))) (q (q (w 0xe820ccc2450cf9 0x66455780d901ba 0x2a41ee846508c6 0x1a1a0ccc017078e) (w 0xe82122c6891302 0xb14158886f01c6 0x44c05483dd0332 0x11942318075078e)) (q (w 0xc7427d4113802e 0x19441eb89e10f66 0x6662a48a790c42 0x32211c09d0985) (w 0x108c05c800f029a 0x42c22b86b3133a 0x6641ec842d02da 0x16fc2328463078e)))) (q (q (q (w 0x5c03a81131572 0x824079863a8173 0xf74216831d0d66 0x115c1e380b90e62) (w 0x2e6089801708be 0x13c09180f30559 0x5b4301837106ba 0xfbc01783588333)) (q (w 0xf5c0cc4423866e 0x5c232846308be 0x2c02261c0b90226 0xf6405c831d0cb2) (w 0xf72261c3c70986 0xf1c05c84c30bae 0xf7205cc113018e 0xf1c1d0831313be))) (q (q (w 0x1d400b82c510de 0x2e415883e901c6 0x5c03a846308ca 0x171457688ce8173) (w 0x152438a80e5058e 0xf1c1f58039116a 0x1442089c0170e2e 0xa0c56b82b18416)) (q (w 0xf640cc862b06c2 0x39418f85c70b96 0xfac19a8039120e 0x280438b809f0226) (w 0x2e40858017078e 0x1dc445d40e580ea 0xe404f80e50a3a 0x42c05c871707d6))))) (q (q (q (q (w 0x39600b83c71402 0xf1c2a4843315c9 0x48c09f882a8333 0x241c04e817906c3) (w 0xe4104810b01aa 0x122421384968413 0xc7c18e834b0412 0xf8c1e980e507ba)) (q (w 0x3541e383eb0a86 0x39606380b90e2e 0x10cc1b280b31231 0xf642a48a790226) (w 0x1c5c1e383dd013e 0x16241564113802e 0x2584344420981aa 0x44c10442ad8cfa))) (q (q (w 0x28041f58717066a 0x268a089c017078e 0x246412382098c4e 0x36418f831d15c6) (w 0x22d419a82ad0226 0xf1c1f5803901aa 0x5c03a80b90e2e 0x1d405c82f701ca)) (q (w 0x1f0c4fb40758d42 0x13c4b140b99302 0x2bdc0b6837106ba 0xf1c21183dd0152) (w 0x42c00b846300ea 0x1b0c076870081cb 0xf1c09983dc81db 0xa7c353411380ea)))) (q (q (q (w 0x44c07286b2848f 0x1d82072c3c707b2 0x7ac12841138152 0x15c450682fa853f) (w 0x157c0f5819a855b 0x77a1a5c29504ae 0x55a213c01f0f92 0xb6c261c69905ca)) (q (w 0xb9228ec8550d8a 0xd2c28e42e58d32 0xf5c03a80170a92 0xc7418f817901e6) (w 0xd942f0845f0c06 0x5c232846306ea 0xbea28ec45701ca 0x12bc0d845699126))) (q (q (w 0x14b453c87b30363 0x1cc412582990522 0x5c1e385490f1a 0xe0400644af80ea) (w 0x19c0bc899d0e0e 0x3cc39880a90226 0x39428e84af08ae 0x44e00b846308ca)) (q (w 0x78431480350975 0x7c14a8571055a 0x1dac07b86bf057a 0x2a43ca8731005a) (w 0x17b40b686550c2e 0x152453c8ab90c02 0x1d42a183e307a6 0x44c079846508c6)))))) (q (q (q (q (q (w 0x180a01ac01708be 0x117c232846306ea 0x2a444c40f7802e 0x3cc01a80f70e62) (w 0x150c1f183d30226 0x8fc0cc403581ca 0x1aca089c31d15c6 0x6c42964035806a)) (q (w 0x1ecc0e7824b0522 0x91a0ccc78d0e62 0x215426141b182f2 0x19fc0b982db048f) (w 0xd2c1f780d5072e 0x115c18f831d0226 0xf1c2a48a7908c6 0x92e1eb8ab90bc2))) (q (q (w 0x95c0f5801d1619 0x92a1a5c2950abe 0x5c03a80e5006a 0x2abc06a82468497) (w 0x1afc34282db02e2 0x115c1eb834b0496 0x1d42a4803508be 0x39400b8ab90bc2)) (q (w 0x39423284630332 0x1d400b854914f2 0x3dc0724199878e 0x4cc39840e58332) (w 0x1acc01a807501ca 0x2dc2d18aec806b 0x3961ee83d9015e 0x183413d834b0599)))) (q (q (q (w 0x2bb430086210bba 0x152453c83d70866 0x1d2c1c780e50416 0x3de1e383eb0072) (w 0x2b7405780b70f45 0x3dc3c683db039e 0xfac3a580390416 0xf1c2a487150e2e)) (q (w 0x3de01a8075002e 0xf72076c1c301d9 0x1d41e387170a0a 0x17e44c34199806a) (w 0x25fc4838293047e 0x2b6456f82c70a9e 0x22d401c8375078e 0x91e19a831d063e))) (q (q (w 0x2b7c076854f1185 0x233414140ed8912 0x91c56f82c71232 0xcd418f837515b2) (w 0xf1c1f580171402 0x91e03a80350e2e 0x6e43df424b8912 0x35419a80ec8373)) (q (w 0x1c5c12583c707d6 0x66407b8035002e 0x7540d581d081db 0x8fc0cd82548357) (w 0x25fc48385e10526 0xf5c03a82471176 0xc7418f87170072 0xf1c1f580171402))))) (q (q (q (q (w 0x1840064247806a 0x27441c89fa84f7 0x354085890702ee 0xcd420a82470372) (w 0x150c1f183d3063e 0x3b40cc83d701ee 0xfac01c832f0216 0xe601a8717078e)) (q (w 0xb9c21786490489 0xfac500832f066a 0xdd418f831d078e 0xd40cc80ed0072) (w 0x91c0d84039802e 0xe435b81990216 0x24c44fd40ed81ee 0x2b8c575809d0306))) (q (q (w 0x1ab420a842f07d6 0x91c07680d50d4e 0xf1c1f183d30e2e 0x66421680350a86) (w 0x42c07b80390d6e 0x82c11e82cc813b 0x2b5c313860f0a5a 0x24642d1854f0506)) (q (w 0xc7c18e8ae3066a 0x92c06e80d9078e 0x3dc0cc8375002e 0x27433e83eb0e2e) (w 0xd41e380750072 0x1ab42178ae281db 0x1c5c06c83eb01da 0x66401c809d0cfa)))) (q (q (q (w 0x1c5a01cc035078e 0xf6c4d08035037a 0xd603a8039078e 0x29e407284330225) (w 0xe61e38a010a92 0x281204ec1e90335 0x25bc296862713fe 0x80c2b582c90bde)) (q (w 0x99c13285e50bda 0xf1c1f4833505f2 0xd9206cc4650476 0x3842d683a10606) (w 0x262406c83ef0626 0x118c03a8035078e 0x144206cc01708ca 0x180c56b82830596))) (q (q (w 0x28542ba40e58cbe 0x79453d40ed8f5e 0xb2403b85f30122 0xd7402d80ed0596) (w 0x5a4072837106f6 0x16d42e985b10bca 0x1e242d1859d0b42 0xbdc11d83dd016e)) (q (w 0x5c01c83351402 0x3841e389890e7e 0xe601a80750e2e 0xc741d085ad0411) (w 0x280419a8039063e 0xf1c4c4823b002e 0x1d438b80e10e7e 0x2943124039806a))))))) (q (q (q (q (q (q (w 0xe445d8435085e 0x26bc00b83c71402 0xe606c803500ea 0x5c23184650741) (w 0xf6c057898907b2 0x1d401a83c70072 0x1dc56d873e80ef 0x8ec01c83d907b6)) (q (w 0x1d400b83c71312 0x3541384017806a 0xb4c585882e806b 0x1d6079895c8073) (w 0x137a03bc01f04dd 0x2062048c4ef1336 0x59c3f440a5886e 0x396060877481b3))) (q (q (w 0x2212076c37306a9 0xadc41e40f780be 0x5a6108815a8227 0x4fe4c5813f13b5) (w 0x97a0ccc85d0df9 0x145c48241b1886e 0xa944ac41b989de 0x826033827a837b)) (q (w 0x962108c92513b5 0x32122c0c7054a 0x8cc07b4247805a 0x92e171891c81ef) (w 0x1c9a12fc21f054d 0x62c01c42b782c2 0xb4e16385688073 0xb9e14a87ed0f49)))) (q (q (q (w 0x2f400680611219 0x104c0b68925027e 0xbde0298116827f 0xbe6345871f0d65) (w 0xd1a189c50909b9 0x26142c1434b8a2a 0x70c048437b82b6 0x84607882108123)) (q (w 0x27ea1c0c01d10b1 0x19021cbc0bd018a 0xc743f943e9852a 0x12c006442f852a) (w 0x74c10781ca8097 0x1a6418441cb83ae 0x1de03b87770462 0x75e21d84330b91))) (q (q (w 0x1da107c4b307b9 0x80c445407785b6 0x22cc27d44af84ce 0x1de0b880768967) (w 0x2e225dc2e90f91 0x24205cc1c3131e 0x4fc34540918206 0x130e2778546827f)) (q (w 0x1d8c16f82a10fed 0x2c4a150c7cb0462 0xc4226ec1830d32 0x60c26e82e10456) (w 0xcf619e89c68623 0x2372189c32f0625 0x8b40ef44dd82ce 0xa2423f45058466))))) (q (q (q (q (w 0x2c0a144c0b504a6 0x7a43034511857e 0xeee1dd835a8a3b 0xc322b4c1a11389) (w 0x5fc15187cb038e 0x71e51481b682ff 0x1c7a151c51709b5 0x9b22b5c7e7013a)) (q (w 0x15f616d857b8386 0xa8a2c4c52f0e09 0x1b0a151c1df0fc6 0xba432d45b189d2) (w 0x16fe1d984968b6b 0xa9c0ef85030ac9 0x171e25d81de8a07 0xbbc079869d1021))) (q (q (w 0x174e06287f48b97 0x2240428221142d 0x226202890a810b 0x212110c173093d) (w 0x5b40f940858432 0x8660d787ac83e7 0x23a172c17105c9 0x139c4dd408f800a)) (q (w 0x3de0b780f6893f 0x5fa0a6c0bd0299 0x604096417f8b26 0x175e0b089348b27) (w 0x1bda1a9c35307b9 0x214421345eb8a6e 0xef425145f5803e 0x5a60b482f2877b)))) (q (q (q (w 0xbce37d84e50e05 0x1a220f9c0a903e5 0x5a301c68709ca 0x183629b858913aa) (w 0x95230bc977002d 0x65c0124627847e 0xfb2314cabd04ae 0xb0417e462b81ba)) (q (w 0x1ac068814a8c77 0x53c4f580948c87 0x2040ad40958272 0x76e0ed82d0829f) (w 0x256a168c1c3133d 0x3f4006801f033e 0x14e436946498206 0x25232cc60d0c97))) (q (q (w 0x10a204ac06b02e6 0x10a623183cd0a9e 0x65c4d483210ed9 0x196e11e82528643) (w 0x1d3c197850909c1 0x14c0e344e187e2 0x26f432082750406 0x8ec3b2826504ce)) (q (w 0xf3c4f9465d81be 0x25e44b383ed0596 0x182c12b466381be 0xec1f8460b8526) (w 0x19ee07182670ccb 0xc9a349c39b06d5 0xdbc1ac46198c32 0x259c33286628d2b)))))) (q (q (q (q (q (w 0xbc4111466381be 0x145c0df822d00fe 0x1a6e1e683ec8ccb 0x1a762ce85b70175) (w 0x1a8e34e801904a1 0x17a2352c3cf1445 0xf3c1f645e982de 0x2182392c69d15fe)) (q (w 0x2332398c0f30386 0x70c4bd473f8bf2 0x8ec35186408ea3 0x1d5e48b826c8d47) (w 0x1c3a1ddc0590775 0xb242fb4759879a 0x1c3c130871a8ec3 0x1a723b1c8271082))) (q (q (w 0x724136476b8d4a 0x11064fa84408edb 0xfc2158c2b10add 0x1c3c19a852715fa) (w 0x14ee29d86a08ee3 0x2a0a3bbc53f0d41 0xafc13e477981c2 0x1e2639782670586)) (q (w 0x20c4300820711f5 0x54193449f893e 0x282a3d0c35b06aa 0x203a3d0c7a10c36) (w 0x2bd2326c64d0062 0x16c2d985a1079e 0x28dc1aa835b002a 0x13a4381405b866a)))) (q (q (q (w 0x1c0e43e88488b67 0x17cc2d4877911e5 0x9ea3d4c2bf0a22 0x1d441c812b017e) (w 0x1d6207817901e6 0x15c46840bf8d66 0x1eee1e789c28f5b 0x1efe19a89b3147d)) (q (w 0x13423e4c1610ce9 0x13523e5c4d504c2 0x37c51388410ada 0xc6c02b83588fb7) (w 0x11a44e486390b42 0x13541f883cd0726 0xcd406f8a370ffa 0x8dc40344699366))) (q (q (w 0x1f8e04f869c8c73 0x1fa62a882c90ae5 0x65c2f7828d04a1 0x18f40db89f30bca) (w 0x1ebc437826501c6 0x100c1fc47ed8476 0x1fde27a87a48feb 0x1a762d18aed0d39)) (q (w 0x1d021bbc37709f5 0x22a3a0c8f70712 0x55c3af83a9007a 0x161c470403d823a) (w 0xc7427388ac8117 0xea64a08348823b 0x139e08c88df06b5 0xbc02b823b14b1))))) (q (q (q (q (w 0x1d7e08a811b04a6 0x15941ee84f50b5d 0x10aa2d7ca470516 0xc4c1f5442b888a) (w 0x4408a43138e96 0x22842f947f98232 0x11cc5474807913a 0x1c963b58724901f)) (q (w 0x19a23b5c43106c9 0xf7c1ed802f002a 0x133a40cc1150236 0x215c08c80310066) (w 0x209e44d82fe899f 0x46412080310f45 0x209c13282690ff2 0x183435447a390e2))) (q (q (w 0xb6c3ab48278d56 0x14943fb84be8eaf 0xa5412b82530322 0xf3420f83ea8fef) (w 0xc0e1ba83029053 0x119a415c37903ed 0x1cf630884678e7a 0x23ba416c4731359)) (q (w 0x2dc436483191ee 0x172241bc23b015e 0xeac2c1483d871a 0xf2c1ed484d82b6) (w 0xe6c1a44851815e 0x14942ac825290ab 0x156623988448a4b 0x16a41e684630c55)))) (q (q (q (w 0x2c405a80ab087a 0x41c2fa462b8c5a 0x211620383f88c5b 0x16a242bc4850801) (w 0x147a056c0ad0166 0x86e26f84d90436 0x50a125c4850495 0x2a441d485b80de)) (q (w 0x11ae23589409077 0x16821f7c52307dd 0x2a243e0485d8156 0x10dc38647c18952) (w 0x1d1e3a383d890c3 0x1efe02b80530f7d 0x219e1da84390931 0xe7e04d839f0125))) (q (q (w 0x11741f8486d830e 0x220e34c863890fb 0x221626c83a707f1 0x226602980370231) (w 0x1144222886d06d5 0x11461a08470888b 0xc02238c1c31489 0x462436c1ed03ce)) (q (w 0x1cba44dc05301b6 0x8ec4a848a1857a 0x3740288228915f 0x17dc2f785a90bf6) (w 0x37618082fd03fe 0x52a0a6c16d0299 0x99215dc1450576 0x165c18644af895e)))))))))) (w 0x1163 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1035946675980648595),(11,66527433515093),(15,12819292332),(16,103366240837765),(18,18135842856281024290144260),(21,562985691710447648),(26,12282282007),(28,140752589430967),(30,537323407446474332455985873033),(31,67103352950413652806238343),(34,1324114369768120326),(37,109413689081988),(38,891808943554232455),(40,144128933447737351),(45,31435871731116694447521808),(49,720660063086321797),(58,123709353812121),(59,12953510038),(66,127007955738767),(68,999917329071923353),(69,9408979014756534567118),(71,1324114371378864147),(72,1121523315171057815),(74,8301732974134400450693),(78,1315106070867517444),(81,155037179535383),(82,4686035998007800537120),(86,1824004580007124998),(92,1144041314314543254),(95,123709353566262),(97,14295687315),(102,8301994206003068993669),(108,53332488495121),(110,1764730585858829741027113144827908),(114,12147933331),(116,3173083187703512612868),(118,490949539155984452),(123,11611021447),(137,139100368961689),(142,59380540940373),(153,83568588398613),(159,16711950360),(160,549712177088217122676359151752),(166,122060555886739),(167,8191286718314249896081),(180,628940642424331268322118254734),(191,16980385985),(204,126449676361750),(212,12148121733),(213,8560316169884131492006),(216,4686035998007800537143),(218,12282159236),(220,140204444541103),(222,140199880671404),(227,30829859164184106292781062),(229,8560325178182092259462),(231,563017029805056045),(234,127555161342085),(235,37782363340203724858834988),(237,4648863265240792809516),(249,8191345245317726650389),(250,1067474069577007252),(251,3542193746401240399948),(258,30239925592079),(260,10268852361),(263,3726688205987186515988),(264,118757994471575),(265,6457081081462845964424),(266,139654017433777),(267,12282355862),(268,468430989786751023),(269,1144041864204763334),(270,84023517582450822507331602),(272,123709488275664),(275,292766964148076561),(282,106115355779217),(290,99517480599705),(291,9798975495),(293,140204444410049),(303,139104261497021),(317,84122438541444),(318,3763397025106856566790),(319,6494042131851214160008),(321,69826371084375),(323,10403127433),(324,2028451431028214260841663204311046),(334,4575067281746565644332),(335,490925348289396781),(336,2097345),(337,1148545463831969964),(338,12685058222),(339,16980091054),(340,141304358969408),(342,906210496653136089734894305340),(343,3136266277794537988117),(344,110621398517228527652814911),(347,35735805804561),(349,623988277804270929959900577932),(352,1819524072808636460),(360,1044962121505759366),(361,572024227247915055),(363,140200686117036),(364,106115691372716),(367,12953575596),(370,106115624190107),(371,563009331411722260),(377,9371981942711529709673),(379,13745371906055),(380,819738700769886261),(385,57180846399558),(387,12953493652),(389,1153061707239252167),(392,140754602696857),(393,574473999819390250738065793106),(400,468429890140667909),(401,8264952076524132671509),(406,8117540287062320873620),(414,31133160660864922755940356),(421,9408915964910768808070),(423,563000534983155748),(425,472924695621173257),(431,247607655189311302961954177030),(432,720660063086346386),(434,224306412503116),(435,15034097808),(443,1639370194458026028),(445,9408875427564709216406),(448,3136216737647807332357),(449,16913375373),(456,38387453479846891496267846),(458,247613699744590872965927837702),(459,972865490711134357),(460,161084493905996),(462,9445746396616225054880),(463,7637744768020833730696),(464,3320796782121629925382),(468,8486502191785355886791),(477,468427692258304017),(478,77379554490089513927573649),(481,563007134804648013),(482,563007134804615245),(488,14647120165776485146642),(500,562985691240636436),(503,67625804152854),(511,972895730301067399),(518,1121523314164293758),(523,69823731201487537983512728),(529,468422195505823751),(531,8191178623127905370262),(532,572007736318550042),(533,17114554581),(535,4612140935321771057205),(544,4575211414528975290444),(546,66801010715975157009186952),(547,16980336855),(552,1040455223477985487),(563,3542202753600629358668),(564,38085000704551694606196761),(565,1013430327178879111),(566,1148541615004565708),(567,1013422079700615318),(568,127008022995127),(574,14429888659),(575,382835108740366361),(576,1148536666665377990),(591,38084963802053049397657676),(594,9445881507353825247385),(597,222108194734179),(599,38083524775852071021019158),(600,37782953708079925550268453),(601,4021840609816753848364),(604,468429893160902701),(605,1148539963320828054),(609,140754200355032),(614,17114603713),(615,299612925378856203508879925255),(618,4058752127208035762198),(622,53332622712849),(624,8523143429417253658646),(627,67103315556981958162718728),(641,9445872497405053059246),(642,12483698833),(643,544992186539229222),(647,17114259588),(648,1819489987813892140),(654,4575080794195117850661),(658,563017579627978772),(669,2072628),(674,1842018978516606982),(681,141304358772860),(683,100615448576132),(684,1148541614467752086),(692,8560320675132824821895),(693,88255274563518880117104644),(701,15503704247),(702,15503728823),(704,1153061708313141438),(706,936844940499099784),(708,2072696),(712,8117414164280642797713),(713,972861642084851848),(718,213856219611140),(719,999903581619536019),(720,216055242866692),(721,218254266122244),(722,1121527164670107745),(723,213858904293420),(724,222652312633348),(725,3318039),(726,224851335888900),(727,42540427859472084889041532142311645204),(728,1035933475532513344),(729,1144040757646008425),(730,17114325164),(732,11678351515),(733,3252501),(734,3318037),(735,436900846203306001),(736,3186967),(738,3252503),(739,9408839372378203226262),(740,3320765255823988736044),(741,9408875427564239454361),(743,3318043),(744,3350811),(745,8117414157133347430533),(746,3318049),(747,35735805788177),(749,3219749),(750,3252517),(752,3350821),(753,3186983),(755,3252519),(756,1139531663681945745),(757,2072676),(758,3350823),(759,216057927548972),(760,14646976032994075500562),(761,217707194990636),(762,8191178622027588354193),(763,222105241501740),(764,224854020571180),(767,213861052039244),(768,216060075294796),(769,8486529178192438960152),(771,4575080794195117850668),(773,292763115857379348),(774,16979255381),(776,68726255476821),(778,3350847),(779,126451958079573),(780,14315123807345938309124),(781,3252549),(783,3252551),(784,222657145061452),(785,218259904036963),(786,217709342736460),(787,29139474219027),(788,30527775292244086690578438),(789,8214690355266556165292223898001429),(790,8191322743263783551121),(791,109407715909714),(794,106115154198660),(796,106115624304785),(797,14905541204448148553760),(798,454899300049502253),(799,127558852591799),(800,32989040254996),(801,8117526762517664243845),(802,140200014872726),(803,1787976885586771972),(804,8560329686730797146248),(805,2072660),(806,391843405627465735),(807,2990429),(812,2072663),(813,32989308690452),(814,3763527634444456501268),(816,140754602877121),(817,38387158331941710465277956),(818,140203236122769),(819,7047444454062500708488),(820,3136320334185749331972),(822,10805051408),(828,468430992873914404),(829,423386197420032007),(841,119860794851527),(842,468418896635412488),(843,47834460635158),(844,12953559214),(845,51683154124822),(846,309513120224451282288920018948),(847,9445881505701805949078),(849,25389656068923175989297158),(850,51682885427219),(897,463918594536169494),(903,56631157776466),(904,382835107532316694),(905,12617949317),(906,69827377741886),(907,51682885672982),(908,68726255427661),(909,69825297276990),(910,382838957635182617),(911,382838957366747161),(912,1747451633954234372),(913,3689546993467687747588),(914,28412966872728175315566596),(915,17593863946257),(916,140203236507823),(917,51682885394454),(918,117107988676740),(919,34088551882774),(920,127006546518169),(921,140202162692249),(922,10268893316),(923,8302007728898592415880),(924,972883632652992648),(925,495453140528439366),(926,309515538740493089512981381196),(927,4095636594410358423596),(928,3837386685927398170694),(929,106115690905654),(930,140200014823574),(931,3837377681477190844452),(932,17114259606),(933,69827377872990),(934,15101255833),(935,572017632124526614),(936,127006345191577),(937,47834460618772),(938,69827377872958),(939,869295340309487703),(940,56631157809239),(941,572025878461554743),(942,127008022601863),(943,3173110225794890932244),(944,14905541203348301398060),(945,4685941425714630418487),(946,30240126828564),(947,999883789940473998),(948,14429905031),(949,15053106167432971141196),(950,127006345191559),(951,14832804046),(952,10847153946333620658230),(953,10402971780),(954,10067542163),(955,1876020),(956,1787976884513071108),(957,571992890495336480),(958,16980353230),(959,46733808001044),(960,999919524538138766),(961,968358042658717828),(962,1013430327178879174),(963,100615582834820),(964,252559415088166880182555295750),(965,6493974569610265034885),(966,69827377725500),(967,571992890495352870),(968,116556621946973),(969,84122639843460),(970,10268876934),(971,572025878327337013),(972,972865490711019653),(973,53198639719287136334233736),(974,201766424133708),(975,4095636601008770613294),(976,2109618216107587199033608698953798),(977,19647332212725034982252566),(978,563017030878896181),(979,32989040255012),(980,17115575176317557277088818839498670084),(981,55531511914578),(982,468429891281559557),(983,34088551882790),(984,3984965149814021595204),(985,69827377856604),(986,571992890495377446),(987,8412399899736201928725),(988,140754603065559),(989,51682885181459),(990,1071983719873822871),(991,31435871780660138572193801),(992,3837386693622905561120),(993,139654017376430),(994,562985691106377760),(995,4685909891719534927897),(996,79169199546393),(997,33249297426088228964261943),(998,38387490413869084560539692),(999,414377898519330836),(1000,55531511914516),(1001,2039860),(1002,4612068860133533720601),(1003,4686035998007666155573),(1004,125350500278292),(1005,38387232159450402956697625),(1006,201764276387884),(1007,1026920776303419446),(1008,563017029805252677),(1009,3099161103420054618116),(1010,990895284665188492),(1011,382836208453320729),(1012,69825297080375),(1013,68725181653069),(1014,252570296601189082355875618862),(1015,4612100396326712680473),(1016,68725651431484),(1017,563003285440069692),(1018,1013431976379195590),(1019,70126147029208501911461908),(1020,17593863946245),(1021,2039932),(1022,391858252256043033),(1023,414379000178581529),(1024,4612122915425703338009),(1025,572010484829167686),(1026,563003286044188704),(1027,14610384306913283522592),(1028,13826097307),(1029,30240126844950),(1030,752170961121763381),(1031,1148557008301646014),(1032,140203706269879),(1033,238708374114467845),(1034,7674638263316085088398),(1035,563000534983155732),(1036,27808430148951556166459412),(1037,1040437078246555702),(1038,118761685459092),(1039,936832844864536709),(1040,972865490711117958),(1041,10268893321),(1042,972865490711142548),(1043,1139528367697477686),(1044,51133398310982),(1045,4021822604766240997454),(1046,1148557009174143191),(1047,1153027619761291424),(1048,468430992672677956),(1049,563003285440167968),(1050,2039892),(1051,212951378718396210410770571270),(1052,972865490711134341),(1053,972894630654484501),(1054,28715308972093318854197292),(1055,3837386685926659637270),(1056,56631157776406),(1057,140203236270263),(1058,1121520017173307590),(1059,14362140743),(1060,56630687973398),(1061,6678284371163511226453),(1062,9408839390521353044118),(1063,1153027618216861757),(1064,50583239565331),(1065,1148541614534877334),(1066,126457864577158),(1067,140202162569366),(1068,382843355748802580),(1069,6936754982421592703121),(1070,14499379546461262888964),(1071,463918595878346759),(1072,9372080965826292457557),(1073,17114259609),(1074,1153061707238981804),(1075,68725986926624),(1076,14646962506250328260612),(1077,12147925126),(1078,59927746158624),(1079,47832917008403),(1080,34088551653395),(1081,141304358510688),(1082,53332421550148),(1083,572010485097603104),(1084,140754602877111),(1085,414377897445457925),(1086,436896997912920086),(1087,140204712845505),(1088,69822679752751),(1089,106115624190097),(1090,8560329700476840435910),(1091,1787959290313760772),(1092,4648867771589467684908),(1093,4648867771589669011500),(1094,563003834994483255),(1095,68725651243067),(1096,14429642884),(1097,69827176046639),(1098,4575283472122610548780),(1099,109408386940936),(1100,21442624430087),(1101,30238717452295),(1102,563000535318634528),(1103,572013784035156050),(1104,105007051874326),(1105,1004420927289540672),(1106,468430992672219143),(1107,544994935452770340),(1108,468430992672809039),(1109,1135029716073300092),(1110,486445941273698372),(1111,562985691240636452),(1112,628949711434202874278854492320),(1114,69825297129531),(1115,141295700901952),(1116,3837377684776262672452),(1117,1837521980522930254),(1118,572024229395554336),(1119,572025876515348512),(1122,118210252169382),(1123,69826370846779),(1124,968379483134885942),(1125,4021840617514677665836),(1129,108311090102342),(1130,1824027674583752780),(1131,1783495277937418316),(1132,17114521783),(1133,563003284902903825),(1136,1153061707776245966),(1137,6493974569610130817159),(1138,468427692862636064),(1139,47830903496711),(1140,563007134804754509),(1141,468430992874135631),(1142,3837386691975785865248),(1144,463906499438460975),(1145,463901001544548359),(1146,2089231806845254059076751080964100),(1148,9799082121),(1150,12752183471),(1153,1819489987679658030),(1154,1148554810150944999),(1156,468429892288561160),(1159,972865490711117959),(1160,972895727750684820),(1161,55312193634059060834254911),(1162,55313042283380487756718167),(1164,1842020078028251140),(1165,468429893161099300),(1167,55531042127892),(1168,563003285842878496),(1169,52232909922324),(1171,436884899660742676),(1174,534838459649448171793478631492),(1175,3689610048812018343940),(1177,571992890830938160),(1181,571992890830938144),(1182,562985691710398496),(1183,1076417492459208774),(1184,122060287959175),(1185,127008492937351),(1186,4686035998007800373303),(1187,999917328668999815),(1190,571992890495352854),(1191,571992890495377430),(1192,562985691106394148),(1193,1062977070777794597),(1194,7969961801733610045576),(1195,8486502191785355886726),(1199,1648386740299874343),(1200,15503646870),(1202,1144041864204501158),(1203,423386197419933718),(1205,84122639941766),(1206,2089249138005804045390101610545156),(1208,38386715538020300621275180),(1210,1842018980395655174),(1211,15436030057),(1216,127008962560183),(1217,563000534513369133),(1220,391858251249393671),(1224,490949539357368390),(1225,572025879535558743),(1226,563003285574426644),(1227,68726724984891),(1228,4649079455616703496238),(1234,436884902009765913),(1235,972865490711117957),(1236,454892702778163205),(1238,1148557009174143198),(1239,423386199433338905),(1241,56630687506451),(1243,33539064520742),(1244,495453140528414807),(1247,54432000286740),(1252,4649011904371877331020),(1253,47832447107091),(1254,563017029335531597),(1257,8301994206003069091976),(1258,15301812329),(1259,9664471121),(1262,110016824845891427021455428),(1265,292766964148019217),(1267,38386900045993434027507756),(1268,544991085618315332),(1269,123709689569425),(1270,140204712927415),(1271,53332622811168),(1272,29319771904421380357472300),(1273,3763342978061292322820),(1275,130857387729079),(1283,127558852731015),(1285,1783478785128718412),(1288,391847256133115929),(1289,572025878663061566),(1292,118209782268057),(1293,382835107062530056),(1294,562982392705753108),(1295,423386197419933721),(1298,7969961814378463568008),(1299,391851654649405465),(1301,1315079681447600149),(1302,968361891083747464),(1303,140200014823577),(1304,1842007985816510510),(1305,572013783833829438),(1306,4612122914324849532953),(1307,468430991934283783),(1308,68726725238869),(1309,69827377856572),(1310,454910297111961625),(1312,486445941139456085),(1313,495453140528382039),(1315,382843355748802585),(1316,972894628239057046),(1317,126457663250575),(1318,247715573369307155),(1319,6678284371163511267413),(1320,88255422209552704338296836),(1321,68723436593188),(1322,454910295635566617),(1323,69825901322327),(1327,468427692728123400),(1328,14811038588906117376638985),(1331,68726724976693),(1333,1787940598146211846),(1334,108307734503444),(1335,4612122903329531928601),(1336,436895898468458528),(1337,57180980633668),(1338,108308875436111),(1339,1013431976379195575),(1340,563017029469773901),(1343,554003234286264358),(1344,240189082819664412155060797484),(1346,14610114074992051601452),(1348,468430992672546863),(1349,972894630453649558),(1350,31435797966661147397955637),(1352,123616465476733266517180420),(1353,441403896880578610),(1354,572025878461669447),(1355,572025877991931983),(1359,563017030409134125),(1362,572024230267854903),(1366,855786744276238478),(1367,391859898503315476),(1369,4612176961917619044372),(1374,454899300049461268),(1380,68726725025851),(1381,17114013750),(1383,1044962120432017543),(1386,1837538475210555468),(1390,69825297096763),(1392,3763586205431351590988),(1398,1783494178157273166),(1410,237713202851774116047855476780),(1411,1318976),(1412,17114259622),(1416,98966247743509),(1419,972865490711117847),(1422,563009333223759925),(1427,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722154,get4 s2722154 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722154 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1602193c36f064d 0x22441fe45818a12 0xffe1a283fe9123 0x10020d5c1dd0355) (w 0x14c2d148b3820e 0xe6c24048c180ae 0x20ce0b288328903 0x22a452c8a511e5)) (q (w 0xac42b9408b88e6 0x15bc1c783548563 0xcfa2b7c4610762 0x230e1aa835d0066) (w 0x124a316c16f0c59 0x233e23088cd8762 0x2346059866907b1 0x9c246ec1651275))) (q (q (w 0x34439648df8202 0x1342dc81548e5b 0x5bc082807901ee 0x1c9e0b18726809b) (w 0x25a282c1370a09 0x1a643f2409780f2 0x1e8a117c22f046a 0x4144a347a383ca)) (q (w 0xfce1f985828fcb 0xcaa28fc21f0a3d 0x2172013c02706fe 0x3d439c432b8162) (w 0xe1e1c3874086ff 0x204c05880130ec9 0x8d416a8aac8e73 0x82c3ee423582de)))) (q (q (q (w 0xa0c38a82b115ba 0x2b3a141c54908c6 0x15a432242d5868a 0x124138434589da) (w 0x1e7a0e4c1c90ad3 0x15c41008393083e 0x1e941bc82fb0ae6 0x1d0614a878d0a92)) (q (w 0x157c15683790f39 0x158420f85490f1a 0x1d5438a83930a92 0x141c4af873a855b) (w 0x125c21889f08a0f 0x99a3cec9ef092a 0xf7a022c265008a 0x24fc2c147dd91a2))) (q (q (w 0xc6c076485d8a42 0x17dc18185a90f66 0x157a076c50d0f9a 0xc6e14b82fb03ce) (w 0x90444684c504c5 0x1c0c23180ed07ca 0x28dc19a871510de 0x1c3c1e680ec87cb)) (q (w 0xf94164856d0d4a 0x2642076c335146e 0xc0e18187b306e6 0xf9638a820b0e95) (w 0x174a2b6c47514ed 0x41c03b45d38302 0x115622a850280ef 0x2132281c4eb1211))))) (q (q (q (q (w 0xd044424487890e 0x17d60b785f48d4b 0x1d1a198c33110f9 0x61c1174703863a) (w 0x8be0558626830f 0x16ba267c4e5099d 0x13a438045af816a 0x138c53687f68c4f)) (q (w 0x13d44a94747802e 0xc541eb8b1d069e 0x7d415d434f852a 0xa5c4f141f58706) (w 0x12740bc84188707 0x72416844a38946 0xb5c2bf41c99302 0x254436282d790e6))) (q (q (w 0x213625f81910342 0x2a4588818503e9 0x140416b86c50e8e 0x11343838489109a) (w 0x138c0e486b30476 0x27544bb853f0d42 0x7d61f180170c1a 0x1a8411d89890729)) (q (w 0xa1415181e1056a 0x5cc0a2814b0516 0x138c1e387530152 0x1acc4bb89d5095a) (w 0xc54013837d002e 0x25dc0e483d303ea 0xf8c00b84e313aa 0x18bc4c0402788f2)))) (q (q (q (w 0x110c0f987528393 0x1a2c1b5834d0272 0x136428a8479004e 0x5c4bb84e3065e) (w 0x26bc1f5871701aa 0x27544bb81c90d66 0xf0209cc017078e 0x15e425084a30312)) (q (w 0xdac20c844304e6 0xb4402483a3068a 0x7264c081c313ee 0xd1c1b580470f01) (w 0x7ce3d78776808f 0x11c28a84db035a 0x3540b9846f057a 0x724359832f0d2e))) (q (q (w 0x25dc013813908ae 0xf8c1e984e313aa 0x7ca023c0170a86 0x27544048157057a) (w 0x275411d877683e7 0x5cc06a81f283eb 0x6b428a81f504ce 0x1acc02384df09b2)) (q (w 0x9c09c84570392 0xf4c1f189d512ee 0x9e00b84e30a86 0x1884576812f0851) (w 0xb2425586230b9e 0x272c0fa82630a5a 0x130425683c7035a 0xf8c16886b30a92)))))) (q (q (q (q (q (w 0x1c1c4bb89d509c6 0x14b2023c0170c1a 0x118c0fa812f95c2 0xb4435980470626) (w 0x275425684e307c6 0x152453c89770982 0x5c3068707152e 0x40c05c4047878e)) (q (w 0x1a84097823b0d66 0x71418984630a7e 0x152453c8a97008e 0x1c1c38484ad0982) (w 0xf1c30689d512ee 0x9e013801709c6 0x197c1b284630561 0x7ac3d3404795aa))) (q (q (w 0x158205cc2991476 0x1512097c54b083e 0x4e608d811901b6 0x29320e2c3b514e1) (w 0x15c02985ad0a8a 0x9c35e41c98272 0x320f9c6c70d76 0x9d413241f581f2)) (q (w 0x11cc4a0427384ee 0x183429c86d084ef 0xa8e4918466850b 0x56c1d6821f0a35) (w 0x2a5210fc1050686 0xe243a542b1871a 0x82c26842d18716 0xc9c1ac42d78406)))) (q (q (q (w 0xea41fc431386b6 0xd0e264874e864f 0x19321a2c8f10f51 0x244c519434d805e) (w 0xe821bec33508be 0xf7c1ed83c90796 0x102407788528717 0xe5627288ac871b)) (q (w 0xf7c48f83790cd1 0x12e451d43a1863a 0x117c1f243a989f2 0x230434a835a875b) (w 0x144c32a86570c02 0xfae1a4878487cb 0xc6618c83c506b9 0x17da194c32907c1))) (q (q (w 0x75c2ae43c5815a 0xd9427d8a3883af 0xec424b44298ca6 0x124c1b9855c889b) (w 0xb0c2d343738872 0x11be2dc814888c7 0x238217bc0db05ed 0x5e44aa44a386d2)) (q (w 0x12e633483dc8957 0x1f821d2c3a51495 0x14e438344d186ea 0x144e06b88f48a03) (w 0x154412082c90501 0x21bc1618a848a37 0x177c2ee85bd0176 0x1c9229fc0190336))))) (q (q (q (q (w 0x61c13f45458cf6 0x112419441878d32 0x112626487c684ff 0x25c223dc47b0945) (w 0x152405c871506e6 0x6bc10c820c8947 0x152e16582050a1a 0xb3a2aec739110d)) (q (w 0xcf430980b1143a 0xf3419d83730c42 0xfb43dd83f10a46 0x37c13381af1422) (w 0xa44447433d8476 0x9cc101851c8b73 0x1c1a2dec26704ca 0x282c2df45cf8cb2))) (q (q (w 0x2d43e745bf86ca 0x28ec0f582568c27 0xa1436f462f8532 0x1936024815a850b) (w 0x1b4a32ac28d0e39 0x1f1232bc707146a 0x195c345467b82ca 0x1a5621b8b1c8caf)) (q (w 0x147c1fa85790a8d 0x136c4b083a30122 0x70c277826d0c7e 0x7bc0f881d08123) (w 0x24604886b283df 0x17e20f8c3bf094d 0x120c20043bf852e 0x1834400870687eb)))) (q (q (q (w 0x147e05a8aae894f 0x1c1a2bcc5950985 0x15e234bc60d132a 0x116434d4579880e) (w 0xdac3b783288d37 0xae15f802a8653 0x10dc1e387ab0ded 0x243c410471d8a62)) (q (w 0x5b43a3c0a90e4b 0x1c7638e88348ea7 0xcde071833707e1 0x1fb23c0c08f0175) (w 0x1214448478583fa 0x1c7409f86ec8f53 0x1834370413f8dc2 0x1eee01b88368e3b))) (q (q (w 0xb144a787b504aa 0x1c7438347c58476 0x4fe41a813f0e3b 0x8ec13287bb04c5) (w 0xa42c982388f77 0x19c0ea81d3033e 0xff420680ef001a 0x24140dc857707f2)) (q (w 0x102c2a382f50e12 0x6aa014c4ef140e 0x67e3e1821509ae 0x86c0cf880d09b5) (w 0x159c27785310d42 0x102c35280290122 0x4fc27785350d16 0x67e0cf821a8053))))))) (q (q (q (q (q (q (w 0x151c29a85a50552 0x102c35280290a62 0x6ae09f84ef0d16 0x6ac014874d0d7d) (w 0x2442014c13f0d16 0x281c01481830f2a 0x13bc09f868b0816 0x4fe0fa83fc8053)) (q (w 0x4fe09f80ef07f9 0x56603f82f102b1 0x5640de82a510b5 0x6f2060c0c1026a) (w 0x6ae0ac814300de 0xf020dcc18903e1 0x74e404814500d6 0x16ba0eac2a50d41))) (q (q (w 0x7ec4b241f1889e 0x7d626081ad04fa 0x1b1210dc6a5033d 0x1fec3e98029146a) (w 0x163410d4239906a 0x92427784c30b4a 0xb940ae421b8fa6 0x99c3d780d5057a)) (q (w 0xeac28c84df035a 0x42c0cf8417074e 0x244244823b0492 0x86c29987d30052) (w 0x92c27785a509de 0x46c02c866c82bb 0x5720cfc2f502be 0x1bb20aec2390a62)))) (q (q (q (w 0x1f54369421b8af2 0x1c1c01480910d8a 0x14cc10d87d30a5e 0x18620aec6e102ba) (w 0xe74236421b8bfe 0x157a0dcc1b90942 0x1b4a11cc299053e 0x57406f85330a3e)) (q (w 0xa63e980910052 0x2461fc830b064d 0x118a0aec3150fed 0xaac350424b857e) (w 0x121407f859e853f 0x45a07fc17105c6 0xf1202bc0570162 0x11fa152c1af0366))) (q (q (w 0x2d42948527041e 0x24c0218854841f 0x10e1d2806f102a 0x1a82154c5410d41) (w 0x117422640d381a6 0x31e06386a08557 0x1252172c295102d 0x26cc46042f18862)) (q (w 0xcd427487da8617 0x1e940f18b26873b 0xe9e149886d0602 0x1a8215ac2b50d41) (w 0x6a4350419d833a 0x96612c86a08353 0x1a821d5c7130d41 0x32c35040cf819e))))) (q (q (q (q (w 0x68e0d186a08197 0x1a820d2c1a50d41 0x11f435040218042 0xf1642586a08783) (w 0xc8a1fcca4f0d41 0x21ac35043238492 0x6f60de86a0881b 0x1a82072c0e50d41)) (q (w 0x9143504307860e 0x44e08986a0848b 0x1a82124c2490575 0x6ac35040c18182) (w 0xc943bf89a88357 0xf74295847e8577 0x119a192c0150026 0x15242b887150726))) (q (q (w 0x11364438116882f 0xe0605b838104ad 0x6f2231c0810f15 0xefa236c1d50b22) (w 0x5640ea43bf851e 0x7bc01041598356 0x40c00f8649001a 0x70c4b0857b01fa)) (q (w 0x7be4b887548357 0x13ea23ec60d0e0d 0xa542b087a506f2 0x135e45e85c88987) (w 0x1e9c277c24b0e41 0x1f4228fc0b70f76 0xd3c3f945298152 0xd3e21b82e5052a)))) (q (q (q (w 0x82e103820b0f5d 0x198a29ac6691479 0x37c50f87c70686 0x1506058834388be) (w 0xb322a3c45f0e9d 0xf3430a83ed01be 0x16b2023c79f008e 0xefc11340338066)) (q (w 0x79c45f84d6844f 0xb4c18084390862 0xa543c687a502ca 0x82c2b841e78a92) (w 0xb4e05a85d6859b 0xa5405a815d148d 0xfb6460811a82bb 0x184a26bc1e30f4d))) (q (q (w 0x48a2bcc0b51566 0x1eea2bdc05d01f2 0x90c2964591816a 0xce453542438796) (w 0x1fac18183cb06ba 0xddc27d83df07b2 0x29fa19cc4e90f66 0x56a27dc89303fa)) (q (w 0x4042004593874a 0xf2418b83988203 0xf6c1ef801d0336 0x1cba18bc0b50c26) (w 0x147a1ccc7af006e 0xa54172823b1306 0xf7c1b788188a3f 0x15be2b7862486df)))))) (q (q (q (q (q (w 0x20b4407825f0ac9 0xaea12fc44f0b0e 0x64433c40b7816e 0xaee53988cc8323) (w 0x4009833f0a05 0x18042f0861d14a2 0x149c48d83c906ca 0x140e2ad83de867f)) (q (w 0x14d21dec4770779 0x83c0cb8a8d1172 0x29543f38831063a 0x8ec25488a5063a) (w 0x15961cc827c88ef 0x8ec002809f0f11 0xf3e1e78848813f 0xb32130c34504c2))) (q (q (w 0x6c423e42cd8596 0xeac47e81d48363 0x1c1a0dac26f036a 0x1b1434586ed0cf6) (w 0x5c1548680868b 0xeac27181aa8757 0x142c23283908357 0x1ddc301439185a2)) (q (w 0x6ac1548681002e 0xe4c27b873c8357 0x1a1401387550f66 0x1a0c08389608757) (w 0xaf438a83ab08be 0x17c405083da8757 0x17cc3e684250a5a 0x13dc27c8295051e)))) (q (q (q (w 0x1d543d9878d0a1a 0xeac34484a90e2a 0xb6c33f825b057a 0x9c20b40a18a92) (w 0x10dc21d84330d0a 0x1dda050c2bd0142 0x75a1d5c4c10e82 0x194c19c41d79592)) (q (w 0xa3c2ad83bf0be6 0x4bc21d88ca8673 0x14340eb83390f1a 0xc6c2b985710a16) (w 0x1a1c1d586890a92 0xb6c33f82bd0142 0x75e18188d48143 0x158419cc2950551))) (q (q (w 0x1a042a482db0cfe 0xce433f43ab8142 0xde424681f68673 0x107c19c82fd1476) (w 0x1c543aa850b0756 0x1a0416d867f057a 0x1d0415443398142 0x28434083390cfe)) (q (w 0x1a42050c2db057a 0xca050c0a105de 0x461ae83550022 0x1672019c2c50e81) (w 0x11219cc0d701b6 0xce44058a1b0062 0xc62b585d90bc6 0xeae16580b90ec1))))) (q (q (q (q (w 0xd2e26d834b09bd 0x1ab435480270d55 0xc611d8030877f 0x53a03fc07f0425) (w 0xc740c8414f82ea 0x48c07d86b28323 0x28b20c6c9d7031a 0x199c0ef421382ee)) (q (w 0x1bec3d586d887b7 0xc1a212c78d0fe2 0x20e413d4307818e 0x1bec0d886ae8a17) (w 0x16cc00b450d8dd2 0x1634188455b8e16 0x1c2444f86fc8623 0xc4618883c70052))) (q (q (w 0xa8418885950dd9 0xdfc005850a8623 0x102c014817701ea 0xa4077800a86ff) (w 0xdfc370400b8816 0x32188c6d30622 0x324412437f934e 0x5dc18884111516)) (q (w 0x10463c287ae8623 0x1cfa13ac275118d 0x643f1450b8726 0x167639783990b1b) (w 0x19ba2cfc40d0295 0x16963388677004e 0x912020c04104e1 0x32c0918023042e)))) (q (q (q (w 0x32011c0f302be 0x31c09180410eea 0x8e01180f302be 0x7a020c1ab0d05) (w 0x2540a140cb81ee 0x1b82010c06b0042 0xaa43698143804e 0x6a402588b28357)) (q (w 0x11d41e0826f003e 0x32025c1ab020e 0x9bc00f81a90ed2 0x1bb20d5c1070782) (w 0x8c0d5804102ca 0x1f4c37740418096 0x6ae3e9868c8097 0x8c020804b02ca))) (q (q (w 0x85e17581b48097 0x75400680cf0041 0x57c10b80fd0206 0x8c0d540218096) (w 0x84011c7c90082 0x6a4072800c8043 0x9ba020c1b5003e 0x8401180410196)) (q (w 0x13dc26883948043 0x10629c88268047 0xa9c3ca805d0ccd 0x6040a88149028a) (w 0x14140a9404b80e2 0x60402e80790126 0xdac025807101ea 0x18a025c4470906)))))))) (q (q (q (q (q (q (q (w 0x1dcc07a80638302 0x6040258795028a 0x111c241836b00e2 0x4dc09e83da8097) (w 0x12c3b3815b01ee 0x3c40c080c9104e 0x1a4a03cc07900ba 0x13403f858500e2)) (q (w 0x1740c084470096 0x13602080790bd2 0x314035807f0bd1 0x12c0a6800d00d2) (w 0x12e0c0804d0082 0x1363dd83990715 0x47202ec12f05e1 0x93c1ee40798742))) (q (q (w 0x144425e89dd05fa 0x239431088950ca2 0x18f418e8875038a 0x3d442b407f8476) (w 0x32e07e87748127 0xca2052c0a508f9 0x5f41de40cf81a2 0x3de035844481cb)) (q (w 0x13ea07ec1890371 0x48401e41038402 0x4862728506807b 0x56209bc17b030d) (w 0x5bc236413d82de 0x52619d8390828b 0xc62076c4e901d9 0x21c10f415189d6)))) (q (q (q (w 0x566059832482a7 0xa0a0adc4a9099d 0x1e8c17e417b86c6 0x93c3e8418785fe) (w 0xc7421b87030fe6 0x4742818a548357 0x291a0dac0b5063a 0x2d42bc84b50a06)) (q (w 0x1a620dcc20f1482 0xb6c13583090376 0xe0c31d41bb820e 0x10e42df420182c2) (w 0x16b42fd88070452 0x2c4055832b0b46 0x59414a805d0c52 0x201a10bca6f03fe))) (q (q (w 0x56e0ad87c10b46 0x4841e68a910cbd 0x4864d98335093e 0xdcc3f4838f008d) (w 0x284c1d689930f8e 0x11e2a4845f128a 0xec19a805713e5 0x6ee11b81ba8077)) (q (w 0x26a10fc3390b79 0x1b6036823300ca 0x66a127c1c30e89 0x169c07385d90006) (w 0x240c14682930b56 0x9940d9825304aa 0xe11d82630b22 0x5b407a848506f5))))) (q (q (q (q (w 0xd1c024826e8367 0x202a024c63f05b2 0x149c06f87fd098e 0x33603380cc8507) (w 0xd60e1803509c1 0x94c16cc0190335 0x17bc148823d14a6 0x69c0e842eb8bb6)) (q (w 0x704084826a83a3 0x29e09d80a68213 0x84409dc397024d 0x23c4208835e8423) (w 0x8ec1cc82fb10de 0x6c3b2426b8586 0xa4432d401b803a 0x97612e8260803b))) (q (q (w 0x238a130ca751391 0x2ac01242f180be 0x2a2441e4005800a 0x1f342b8873b0e96) (w 0xc3a012c5490952 0xc7c3914319846e 0x4fe202813e864b 0x1abc33e87df0b5d)) (q (w 0xf7443882888653 0x1cec29387b70d0e 0x354200832f0996 0xca411d872f0732) (w 0xcae0bf86ba8513 0x9de239827712ad 0x1eb41ad83870241 0x13a419a87bf11d2)))) (q (q (q (w 0x11dc37c41218952 0x1c0436b868f0d6e 0xd7e23583ea8677 0x7e21b1c4850b95) (w 0x7e60d0806f0466 0xd8e0b683630d65 0x166c1b188630081 0x12141fe43638a86)) (q (w 0x1acc08385430836 0x1964370436386c6 0x150c2cd8363071f 0xe4600b86e086c7) (w 0xd8e359836310f1 0x35419a81ad107d 0x1d2436886cd04da 0xd8c4bb839105de))) (q (q (w 0xaf400141ad8d66 0x23c403f83638366 0x25dc1f1823b0216 0x20c403c43958dfa) (w 0xc254831d016e 0xe2c8823b11e2 0xdec15e83990dfa 0x3d4242839502be)) (q (w 0x15544bb83e30216 0xf5c00840798da6 0x1e43624011815e 0x10dc28f4079835a) (w 0x42c38380af885e 0xaf40d940b787c6 0x1b5c45783e90b3a 0x1e4362810b016e)))))) (q (q (q (q (q (w 0xe640014079835a 0xf8c08581b3057a 0x1b3c35f89770dd6 0xe4203cc1ad00f2) (w 0x1e436980b792ee 0x16d40ce811280f3 0x9121cac7070366 0x1a7c1224397833a)) (q (w 0x3d424281a502ea 0x166c06c86f70cea 0xe542aa843707f2 0x25dc00b86e10a86) (w 0x1bb436280790da6 0x182c43485f280f3 0x226c39c871111e2 0x1a2c37e81330caa))) (q (q (w 0x59434541758476 0x17620bac6d302ea 0x1b120d2c56b043e 0x1bb40d6807902ea) (w 0x87e29d870682eb 0xc74214417582ea 0x71444e83890fba 0x72444d88051066)) (q (w 0x5d421b868b02ca 0x1b1436981ad00f2 0x1df402540798dda 0x182c28941758cd6) (w 0x7262108a92835b 0x1722122c23b0882 0xafc277879d11d6 0x24f41d3886700ba)))) (q (q (q (w 0x6411d88f1052a 0xe2627483e9115e 0x32e104811f0195 0x82420487370d6d) (w 0x1204252411f871a 0x47c045c5870116 0x27b4383411f8812 0x1e4244811f077e)) (q (w 0x9c2568362823f 0xd8e11d88f10216 0xa045c4090115 0x12a445281b3057a) (w 0x25dc1b1808b0df2 0xd8e11d810b004e 0xd8c1c7c38f0e0d 0x1b2208fc079023e))) (q (q (w 0x150c08f81f30116 0x1aca045c6fd00f2 0x8242048185144a 0x2a4255411f871a) (w 0x1024104811f07d2 0x1e401386e1071a 0xca2045c6c50116 0x1adc2c3844f0a6e)) (q (w 0xca629b8706823f 0x97c27a811d0ded 0x47603c83290e0e 0x47c08e89ed0e01) (w 0x4764bb808b00f2 0x113c15e85090511 0xcec2c3880f105a 0x25dc12d84730652))))) (q (q (q (q (w 0x22c03c811d0dfa 0x161c22780fc823b 0x1a0c38382d30b4a 0x9c2a1811d0832) (w 0x130a07ec08b00f2 0x4760cd85e10ca6 0xb9c292825703d6 0xe0434580b50fde)) (q (w 0x6d4345411f852a 0x22c07e86fd023e 0x3f610f808b8d8a 0x31c0c2803f06fd) (w 0x11cc045838d0812 0x1f41b5403f80f2 0x1f604b809900e2 0x11cc1bd411f93d6))) (q (q (w 0x1bc03d81de8337 0xd7c24d80970132 0x17c08f836908f6 0x4f4032809480bf) (w 0xf042398105001a 0x256082819a80f7 0x66a04bc40d02e6 0x1ec33a411f80f6)) (q (w 0x25406a840d056e 0x1b203dc1730336 0x167c006844313d6 0x19d4037805f00db) (w 0xbec15a8161044a 0xaf42da82e905fa 0x1a2c0b983c100f6 0x5cc04b811e812b)))) (q (q (q (w 0x1b6037806c812f 0xba4036823300bd 0x5cc1e080970b6a 0x1bdc0c8825880bf) (w 0x1acc3b48777081a 0x1b614589770dfa 0x17dc2f980ad07d9 0x4341528268812f)) (q (w 0xbfc10c8096823f 0x19d204bc8711136 0xaf404b816100be 0xa3c03686fd00f6) (w 0x1a2c04a828b052e 0x22c4bb8079007e 0x1e401386e101fa 0x6f201fc6d30d8a))) (q (q (w 0x16043e5405f872e 0xb8c0d9406d857a 0x21fc3474079807e 0x22e03b86b280f7) (w 0xb8c2c94095807e 0x21fc2b388ab07f6 0xbd42de819f01aa 0x8ec38f87e7016a)) (q (w 0x8c411581bc812f 0xa7c17181710612 0x25403d809701fb 0x150c03c841b007e) (w 0xec4454849280f7 0x1a2c05a8317137e 0x8ec21b81ab1306 0x25437e80fd0dda))))))) (q (q (q (q (q (q (w 0xfc4bb807900f6 0x1c7c11d81a480f3 0x163c330407b8fce 0x1b4c01f8079012b) (w 0x1e60c18798807f 0xfe369803f016d 0x21e204bc55d0229 0x12cc17340b78b36)) (q (w 0x474529413d803a 0x4f405881db0a9a 0xbac2fd822911b6 0xe9c4d282fd03fe) (w 0x11f209ec29502ca 0x64637686e1069e 0x260a0cdc4ff03f1 0x2c720cfc3a7091a))) (q (q (w 0x67c2a241a589ee 0x22bc00c823b0a7e 0xa64497419f87d2 0x6ce3208765003a) (w 0x1bc09182f10f25 0x76e0b6806900c6 0x1bdc33a816700fd 0x77c0ed807f8d8a)) (q (w 0x1214394816d0976 0x150c2cd855501ea 0x13b427181db8dda 0x1ee4269809283f3) (w 0x171a0fcc1f90127 0x155403f81810466 0x3d4242859b0e52 0x1a2c0fc85430126)))) (q (q (q (w 0x1acc37684e309da 0x1b141a783288127 0x1152049c03f0126 0x12ec223836b03b6) (w 0x275434580f502da 0x1bc1cf84850e52 0x12ec03481df0466 0x2bc0b6870700fe)) (q (w 0x3d424287290d8a 0xf8c04989d50d16 0x1fe376803f0d66 0x2d449380d507f9) (w 0x150c085841b090a 0x1fe03f86c50dda 0x1fc01f84ed0321 0x2be4ea83908127))) (q (q (w 0x1fe362807f0126 0x1d12049c1c31431 0xfc0e1868b01f6 0x14dc32b419180fe) (w 0x57437841db8216 0xfc276853703b6 0xc74472853483b7 0x56401786f7038a)) (q (w 0x2d40b2811b022a 0x76e37681db13aa 0x76c45188c907f9 0x150c0c8810b0836) (w 0x64603f825b0ace 0x13b426f85690695 0x28bc34141db8386 0x70c0ed89d5002e))))) (q (q (q (q (w 0x1bb451a871c83b7 0x1fc0c886c503b6 0x1d34345407f807e 0x574194419180fe) (w 0x7c438341db89da 0x1bdc3ea831d0aa6 0x6440ed89d50d66 0x1b84362807f007e)) (q (w 0x93a0c8c07f004e 0x1b840c8803f020e 0x231203fc07f004e 0x4aa0c8c2dd0386) (w 0x7342c183f307ee 0x13640df86990612 0x1aca0e6c18309b6 0x64603f803f0322))) (q (q (w 0x76e03f887f0e0d 0x15dc0ef80f50975 0x1a64184830d0462 0xb8c0c181cd0a2e) (w 0xc20f8c4ed039b 0x1a2c099847f10f6 0x6ac37b81f103f3 0x7c621b823b0982)) (q (w 0x138c27581cd03f1 0x1fc01f84c103e2 0x76c21b81910476 0x73638e81918dda) (w 0xfc0edc8430d65 0x5dc3a341f180fe 0x150c20a86e10d2e 0x200434541f98dda)))) (q (q (q (w 0x197436d42318dc2 0x7e411886850646 0x13040c881cd03e2 0x50a0c8c07f007e) (w 0x1fc0c88095812a 0xbfa0a1c21f00ff 0x188409c8511011a 0x2360b283b306ca)) (q (w 0x5bc03782330135 0x2361dc808c82df 0x1eac18e82bb067d 0xf8c4ea86f70786) (w 0xfc2608777086e 0x50e376814300fe 0x2c22057c777015d 0x1fc05741918386))) (q (q (w 0x1ca40de40af8286 0x19d20a1c259033a 0x2a420685d70eba 0x50c39481d4833b) (w 0x11cc362868b033a 0x2bc03f803f0e9a 0x25405780270dc2 0x92c2db407f815e)) (q (w 0x27c00c80bb0b3a 0x27e0cf8195012b 0x23e2f3808f0b45 0x27e457809f07d1) (w 0x158a03fc07f0da5 0x2be21b87f306ee 0x16a405680d7124d 0x50e22685f28177)))))) (q (q (q (q (q (w 0x15fc1fe80d51141 0x6f62ce88ae833b 0x249a0e6c73300fd 0x59411d88f1035a) (w 0x7c629c807e835b 0x29820fcc2a900fd 0x6f41f4423180b2 0x92e0e6868a837b)) (q (w 0x5940f883890e0d 0x7e435986fd0496 0x17aa125c6c50dda 0x204419785090e76) (w 0x25dc12586fd1166 0x12141258543016e 0x540028230816f 0x161d888e509ce))) (q (q (w 0x1ce4320828d0359 0xaf42c1401582ca 0x35435981ad8e5e 0x1fc3fa83a30ab2) (w 0x1a3c05085828463 0xe8c4d682310112 0x100c13b807f0fea 0x22605b81f900fe)) (q (w 0x101409f806700f1 0x82403c800c8143 0x1a2c050807e80f3 0xe6c11040898112) (w 0x2dc20182770fea 0x19341a440a180fe 0x4dc32140b7874a 0x3433a807300ca)))) (q (q (q (w 0x100406a81050e4e 0x10ac07f80b706d6 0x1bb43b782e302e2 0x2de04480a100fe) (w 0x19d411b88f908c5 0x121c00680d50e4e 0x5c407f82e30fca 0x28405b80890dda)) (q (w 0x15fc0ce87428113 0x159c04484030b1e 0x28407e80a100fe 0x21940f080948113) (w 0x22bc14a86410e52 0xf4c347867d0cfe 0x150c2cd84c100fe 0xafc00285c8812b))) (q (q (w 0x7fc0f1805d10ce 0x5944578a6f052a 0x1acc3628707068a 0x7c40e68089012a) (w 0x14f403f40058dda 0x6b2002c00513aa 0x14541a0840101aa 0x52c394869880bb)) (q (w 0xdac00680d100e6 0x2c1c3b7842b01fe 0xbd4359805d1286 0x1603f8089000a) (w 0x1fc3d4842b019d 0x14044840308a2 0x1fc15488d900fe 0x176443880a800b))))) (q (q (q (q (w 0x1c1a002c4850009 0x73c4654073888e 0x10dc2a488cf0f66 0x219c36987090356) (w 0x1ce20e800500e6 0x8241ad832f0201 0x1e6c0aa404f809e 0x54c0438367046a)) (q (w 0x21e10980c5001a 0xbf417f81031461 0x1b12044c60b0582 0x5341048089010e) (w 0x122424c8011085a 0x21dc0e283650c42 0x5b422b86fd070a 0x21e002870901ea))) (q (q (w 0xb7c2fa81690131 0x1a40a7816f0102 0x3d404383af13ae 0x21e002845702da) (w 0x54c040881f0019 0x6040028483029a 0x3bc05e80a6812b 0xebc04a89d68143)) (q (w 0x21c24a8497085a 0x247c18f809c810f 0x4446187650c82 0x3d420040958932) (w 0xfd2053c34108ae 0x14384894f01aa 0x2840ef40b78682 0x174c041806f001a)))) (q (q (q (w 0xacc03e80990136 0x60405b86c5046e 0xebc4eb870700d2 0x125424b84a3085a) (w 0x21c04986b3014e 0x1b4c345870910ee 0x1cc1b58385000a 0x1ce002870880df)) (q (w 0x1774460809d045d 0x56423088d70a6a 0xd4425c407d80a6 0x14c03e84970762) (w 0x1f608d875f02b2 0x1cc3698133038a 0x1be037810b07c6 0x90a041c2db0211))) (q (q (w 0x39c2a889b7098a 0x16f40f4829b04ea 0x1acc11d87650c82 0x84c3ca802d0106) (w 0x1a2c1f180890d8a 0xb630480050e12 0xf5404a80930d65 0x82401686fd1186)) (q (w 0x10b421b8011029a 0x115c34583e30932 0x21dc230836511aa 0x235c30f85dd0b8a) (w 0x461b680050e12 0x18b4362877b0d65 0x26c0b78225046e 0xebc4eb806900e2))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c22b816d0022 0x11ba008c0050e12 0x1c1c1168233054e 0x1a403881810136) (w 0xebc4eb842d086e 0x1a2c0088497092a 0x1f2008c06f0da6 0x42c36987090266)) (q (w 0xdb400283e30022 0x3ec091401180de 0x1be162804c805b 0x1c63b2851d0c81) (w 0x12e35b804b0cd5 0xb203ec1c11431 0x19d403480630f26 0x12c07a815f00fa))) (q (q (w 0x18e0b387d7085a 0xc10581c70c81 0xb1401b85750b22 0x8ec4a687c50f6a) (w 0xf8c2468063116a 0x2040b481408007 0x19ac0ba804b00d2 0x91c1c540378d6e)) (q (w 0x12e05480bd018a 0x1adc0ba8483006d 0x32c093403781ea 0x3d40258037005a) (w 0x57c00283e300de 0xc467816705ea 0x44039868b0fae 0x84c14381468007)))) (q (q (q (w 0x9bc16d86c4806f 0x18e00180f50d66 0x1c4165820b0ae9 0x1b1415980370152) (w 0x57c03187e90e0e 0x123421b842d0006 0xb201bc01100e6 0x1dd4104404f809e)) (q (w 0x13c353821301ea 0x13e0af8457091e 0x275c36280690319 0x233c025804f0926) (w 0xa1c0ab404f80e6 0xaf436280f50426 0x57c1f18457009a 0x1e0a026c8cf0096))) (q (q (w 0x26c091857b00d6 0x275c3628069046e 0x57c0268493075e 0x1cc467804b009e) (w 0x1a2c0018011006e 0xf7c00d85a08007 0xe6410e85910b86 0x1b1201bc8510476)) (q (w 0x6ec359404b82ca 0x57c00181630cea 0xc008804b0022 0xc7c18e807a8097) (w 0x10dc2de811106ba 0x1c7c11d81650922 0x1f44192404d8fce 0x7a4026885107be))))) (q (q (q (q (w 0x12c38f87e705ee 0x1b4c00180b50022 0xb40e087948007 0x1e543ba401184e2) (w 0x1acc00880610412 0x46345816d01ea 0x56407483cb06a5 0x59408a811b005e)) (q (w 0x4405a83e30006 0x1b1423889768023 0x4600180110d66 0x138c00281f512ed) (w 0x1f1432081e9051a 0xb143da83990b22 0x4400183e300e6 0x177c275856a805b))) (q (q (w 0x249c39c80db0176 0xc01680b502ca 0xbe362802d8022 0x10dc3c6884f006d) (w 0x60c29b87070b2e 0xf8c2a1868b13aa 0x1cc0178489000a 0x181a017c0110006)) (q (w 0x10dc29187e9059a 0x1ce41ef83dd091a 0x11fc0f480b50036 0xc201bc71f0476) (w 0x1c2401b84eb09d2 0xc002802d005e 0x1e42001c6d30022 0x162438387050a66)))) (q (q (q (w 0xb608383fc8023 0x1bb2017c2b90335 0xc7c08e40118022 0x101c23a802c8063) (w 0xb414a82f8805b 0x4b407c896a805b 0x61400582090256 0x1c1c0088407005a)) (q (w 0xb638288350a5e 0x5bc021810111f1 0x1c1a01bc62d0466 0x218436c40438f22) (w 0x1ac03281368097 0x742026c1710c86 0x136c1a0800d042a 0x70c31f82d511be))) (q (q (w 0xe6c193404f89da 0x101c0148845093a 0x44382859508ea 0x4601686c5085a) (w 0xb614882990be5 0x2222030c4750c59 0x2d43ec40638b72 0x1c142988011106a)) (q (w 0x14cc38240658d16 0x1be3cb86c480d3 0x1bdc07a85290251 0x102c00885390da6) (w 0x19400582090a62 0x1f5c362400b8e0a 0x14cc38387090da6 0x1c1403283110016)))))) (q (q (q (q (q (w 0x10bc37b400b8dda 0x1ccc38386d30d8a 0x1bb429785310622 0x2e03287050016) (w 0x1c1c188806f0e11 0x162c048406f8a5e 0x44005806f08e6 0x194382840b0052)) (q (w 0x77428c80488017 0x13b40e1896509b6 0x1262c7857e8023 0x19616e86651105) (w 0x2602037c30b06b5 0x142038c76d068e 0x20ac2af405182c6 0xc203dc5490f1a))) (q (q (w 0x216452a825703d6 0x1d2a018c29505ce 0x165c150407d8f3e 0x5b406183608103) (w 0x17a2041c0c901e6 0x208c093408788a6 0x246188868a8113 0x5b439240958d8a)) (q (w 0x26e3fd87048133 0x18d204cc0c90131 0x23e407b409d8186 0x30c04e8237009a) (w 0x1b6425386f2809b 0x1c143ff8094813b 0x10c369800b0dc2 0x1a404d85550dda)))) (q (q (q (w 0x10bc4c180ae812b 0x8ec42f89750ca6 0x1912050c295078e 0x12fc0d381a10f0e) (w 0x13d43d586f709e2 0x1acc3f98695062a 0x200c38482e50142 0x10c01486fd108e)) (q (w 0x2c37086d3078e 0x25432b8705052a 0x1a404d85550dda 0x14c40da86f6812b) (w 0x1a436980290dfa 0x66204dc7050136 0x104c09d80d50052 0x1b4c04d868b030a))) (q (q (w 0x2c03480950dc2 0x11244b3400b8e0a 0xc2034c45f0a8e 0x122c3d04031816a) (w 0x116422e849e812b 0x28629e86f68137 0x12c425a83d10add 0x28ec2a484390862)) (q (w 0x1c243d3823b0f1a 0x94c05583d30a02 0x29e00589d50476 0x6405383430e11) (w 0x28429e823b04a6 0x29e34586ed0f4e 0x26da057c5410cb9 0xa6c2f281d9036e))))) (q (q (q (q (w 0xce406b86050b42 0x17205bc1e90b7a 0xb34016805d84fa 0x7a405b85490522) (w 0x8ec17b82551352 0xaf418c8674816f 0x168c443839900a2 0x1c1c2a482cd005a)) (q (w 0x1b1458385390b2e 0x150c05b80b10156 0x1c2400580a10516 0x17602e85f280a3) (w 0x29c34580510dd9 0xc05786e080a3 0x27437340a78016 0x1440058003014e))) (q (q (w 0x172028c68b0dda 0x78c0ff82bf1136 0x1ce418087a705fa 0x1dec4408564813b) (w 0x1c240b282c50f6a 0x59404e8293051a 0x146028868b0dda 0x1cbc09888870b99)) (q (w 0x1fa4164828108b6 0x2ac3d380190aa2 0x1b4a04ec23b04a6 0x23d40ca86f70a7a) (w 0x94c00c80ab013a 0x13a42a5871f0f4e 0x75a04ec00b0476 0x1ebc38a87550992)))) (q (q (q (w 0x19d411b830f057a 0x25c2aa81630b2e 0x150c2f985f70a3a 0x1b1404e828b0a96) (w 0x8ec12a84e9160e 0xa4428040a78016 0x235a053c09d014e 0x43c086888714be)) (q (w 0x2ac47a827315ba 0x13a42a580a70162 0x29e04e800b0476 0x7a40f688a70141) (w 0x276005809d014e 0xe7404e80030dc1 0x1c2204ec7090016 0x226c2d4890311ba))) (q (q (w 0x23c40b280b10156 0x1bb411d809d002a 0x1c0200ac68b00a2 0x196422f86b7006a) (w 0x150c2aa808080a3 0x11c4370409d8016 0x1b14359809d00a2 0x42028c0150dfa)) (q (w 0x1acc3628011809e 0xa027c97713aa 0x1c1c32c86e10a72 0x144005809d83ce) (w 0x1dc37040518e12 0x13a436286b306fa 0x1c24005809d0016 0x1a2c376801500a2))))))) (q (q (q (q (q (q (w 0x59411c8062802b 0xcdc44c83ef091a 0x2ac10189f30076 0x37c50882670162) (w 0x85a028c23b0cba 0xd141d3813d11ce 0x1b842b388430d8a 0x2c3838015000a)) (q (w 0x19433a40638d66 0x18c0b281630d8a 0x196438380510d66 0x142b386fd0dc2) (w 0x1c02028c00b002a 0x20ec2dc4063850a 0x140403f4065803a 0xc4a03bc00b002a))) (q (q (w 0x127c30d830b1026 0x219c15589210c4a 0x27619a800b09d2 0x1354544845d07c9) (w 0x284419e82830d36 0x1b1402686b301be 0xeec33a809d02ca 0x1dc37083351366)) (q (w 0x1fc1e980050ace 0x2c02884e9002a 0x74a00ac68b0dda 0xc14136404d84fe) (w 0x1de276815c80a3 0x1b5a04ec01d0285 0xebc44b40a78656 0x11d4201822107f6)))) (q (q (q (w 0x18943238358815f 0xa340fa40b78436 0x1e3c32082f70526 0x1aca05dc4ed0476) (w 0xbe01780bb00c2 0x5fc36285d70cea 0x18600580050e12 0x2ee52a856d0da5)) (q (w 0xde421f864f09f9 0x83c1e483df096e 0x14e4369891f063a 0x122403086f7157a) (w 0x1c1c0bf86c50dfa 0x2d43254061802a 0x19d401789d4817b 0x1b1405e85d700c2))) (q (q (w 0x1bf400a870702fe 0xbe00580050e12 0x55c09a89430019 0x15c3d780d5057a) (w 0x17413e8475001e 0x1c2437e82f7059a 0xcb2007c00b000a 0x112c1ff872d00a2)) (q (w 0x1b4a028c18b0806 0xe437b80510372 0x1acc02781c30022 0x4617a800b000a) (w 0x62c2a4801d001d 0x1c2437e80110172 0x2242007c00b000a 0x112c1108451009a))))) (q (q (q (q (w 0x2a405a86d30806 0x1bf40c58475001e 0x1bdc03b86d2801f 0xcc35980bb0ada) (w 0xbc00786c5052a 0x1438486fd002a 0x15f4359400f8016 0xbe37e865d0023)) (q (w 0x13440b583b706ad 0xeac16489e70baa 0x115c11c80490e12 0xfc41f780531132) (w 0xaf4101803b13e6 0x8ec06f8a111016 0xbd432c87070912 0x4401780ab0162))) (q (q (w 0x4bc39540118dfa 0x9c431980d5087a 0xc8425a8423000e 0x70c29e89d50dee) (w 0x1acc1bc852b047e 0xb94173825304ae 0xa5436986fd0cba 0x1e00586590e0e)) (q (w 0x275437b84b506b1 0xfbc029853d0f4a 0x202c135803b13e6 0x1c1c14a80df115e) (w 0x2ac05886d30cb2 0x9c00886c5000e 0x122400786e10016 0x394038402f802a)))) (q (q (q (w 0x80427c86750dee 0xaf41bc862b0582 0x1d043c68a3b0b32 0x1bf424485430ace) (w 0x112c32c8707052a 0x1b8401386d30d8a 0xf3421e40398016 0x299c2dc86370962)) (q (w 0x54448c823d14a6 0x58402c82b701ba 0x155a01dc2950016 0x5bc124842700d6) (w 0x5cc33288f913d6 0xe0c01d404988f2 0x30c21580490cea 0x1acc01c87090142))) (q (q (w 0x2a405880ab005e 0x44362844b000e 0x196438386fd0912 0x1b8400a80270da6) (w 0x10a2003c00b001e 0xd7436983330fd6 0x6c4d480af06b2 0x16408b809d01aa)) (q (w 0x17e404b85d502d6 0x8ec2a585f30bee 0x7417a84e90912 0x1c240bf87070c5e) (w 0x3e045800b000a 0x20c412681c903ed 0x1bdc1bc84a90cf2 0xa2c29e878d1476)))))) (q (q (q (q (q (w 0x112c1f0832d062a 0x2d436984030316 0x5fc383800f0152 0x1438484e90912) (w 0xa8c38d400f8016 0xf741ef833306e2 0x6c369835906ba 0x17cc47a82211182)) (q (w 0xa4c146887113d6 0x23c432082c5088e 0x1c2427484890476 0x2f42eb8675000a) (w 0x1c36280150dc2 0x111c4f540118016 0x1acc0c48475006e 0x2f42eb86750022))) (q (q (w 0x1b8400786c50982 0x1b4a008c007002a 0x5cc25084030062 0xa543c6842d08ea) (w 0x4438385990a92 0x14384800f0d8a 0x1c00a85430dc2 0xb5c3aa400f8016)) (q (w 0xc0c31787cd0b92 0xcd4274814914ae 0x92008c00b003a 0x2dc29585b91306) (w 0x2c41858a9103ee 0xc0c008862506ca 0xcd4274814914ae 0x1ba008c00b1366)))) (q (q (q (w 0x10f40fb8631070e 0x1e942b083791052 0x1acc177847910ba 0x13343628469052a) (w 0xcd438380110e12 0x12240078659004e 0x2c00384e9002a 0x1141f38358800f)) (q (w 0x400d80130a5a 0x1d9411d81b30c46 0x6320802d0bce 0x1ae2003c0070d15) (w 0x98a007c6ab000a 0x1af2008c88b04fa 0x1ada009c6cb000a 0x7a43b240158082))) (q (q (w 0x135c499402f8c82 0x117c58240318526 0xcdc1cc815108ca 0x17cc0bd808f069a) (w 0x743208001032e 0x2c2a482cd0eca 0x52407681ee8003 0x13a452b83350606)) (q (w 0xe4c387401d8016 0x1484291869d1372 0x3844c182390326 0x8ec51b802f0f4e) (w 0xbe14c800b09d2 0x25b412e886f0d45 0x28dc1f488af0032 0x2c27480170476))))) (q (q (q (q (w 0x295c03d4037852a 0x2c27480170292 0xfbc11c4039852a 0xbe19a823b005e) (w 0xee3d382d90c81 0x1ed2020c0a70d9d 0x1b82022c2c50aca 0x1fc36c404980e6)) (q (w 0x13e21c876a809b 0x1b84376874d000d 0x3bc07c807880a3 0xb444f440578276) (w 0x24c00340598562 0x1aac15e875080bb 0x1b7c00380330e82 0x15e02b800680c3))) (q (q (w 0x1b4c00380bf0dd9 0x2c02886ed004e 0x2a404489d280d7 0x1b1427580b90002) (w 0x1bdc38381790066 0x1443768539081e 0x1b4c005806b000e 0x2c02886ed004e)) (q (w 0x1ae20780988003 0x132037c0c9000d 0x1bb4005802700d6 0x60288001000e) (w 0x1c639a8a49000d 0x9c369853d0001 0x600580510dda 0x1a038c0cd00e1)))) (q (q (q (w 0x27a039c6b30106 0x1de00080070216 0xf4c26085390e0e 0x124005407980e6) (w 0x1634129407980f2 0x1ee003810b04a2 0x1c33880c9010d 0x22620283fc810f)) (q (w 0x115c04480870dc9 0x81c17f857502ce 0xa3402281fb03fa 0xc43c7839900f6) (w 0x4003872f01aa 0xb1411d83d30982 0x13043a0807900e6 0xc60398079058a))) (q (q (w 0xc429c89450e0d 0x1cc260800100f2 0x1b8420280568063 0xc400980070306) (w 0x179c3c040458016 0x38c03d40578b76 0x42c2a240798476 0x94c1288019000e)) (q (w 0x10e42dc407b8476 0x80c03d8a0b059e 0x183c03c872f1016 0x944129801900ae) (w 0x411d80070216 0x15e01886c48033 0xf2043c177000d 0x18e410481fb026a)))))))) (q (q (q (q (q (q (w 0xb8c04c81230022 0x8ec25780d501c6 0x1c06487090516 0xa4414c800702ee) (w 0xf4c01880450032 0x4602b85010982 0x1b2c40d8a2f0d4d 0x6600380310022)) (q (w 0x1d0c18681db0b2d 0x4244800b0a86 0x4400381830982 0x88a01ec0190a72) (w 0x8ac0df82e1010a 0x20ba022c3e30a2e 0x8ac02286b90b2e 0x150c0c1803d0d32))) (q (q (w 0x4426080010912 0x640058539000e 0x210c02e86e68033 0x4400c800f0026) (w 0x22c2007c0310016 0x1ec0bb82bd0516 0x159c24485430e2a 0x46003800b08be)) (q (w 0x159c24485430101 0x4007800b0a72 0x1aaa007c0570982 0x6c435d40138e62) (w 0x1eac2864019928a 0x12c36583c7069e 0x1fc24480190db2 0x662aa800b04b6)))) (q (q (q (w 0x1b9c018c0610d79 0x1304000807f0032 0x109200cc00b001e 0xcc14a84ed0096) (w 0x403f85550032 0x2c00786c50982 0x13040008003071e 0x1a5a00cc00b001e)) (q (w 0x1fc36c86e70ea6 0x2c2a18415000e 0x3c26080010912 0x60c10880068067) (w 0x1c00c8543082a 0x3c26080010912 0x130400080030016 0x1c2200cc00b001e))) (q (q (w 0x1aa201ec00b00fe 0xd435380458fae 0x422f800f0032 0xc4007803d0982) (w 0xc6260800f007a 0x540e180f304e1 0xc600c80070062 0x117c00c80350d65)) (q (w 0xce26080010066 0x117c34b82af0e2d 0xcc009403d9006 0xc00c80070062) (w 0x2c2608001001e 0x3c03b86c2801f 0x188402781a48027 0x144422e84590bf2))))) (q (q (q (q (w 0xa540de807b057e 0x42c478819f0c7a 0x4c362823b000e 0x78c01d401387a6) (w 0x177451887a70602 0xed404d8a0b06ca 0x117411d88f1091e 0x12a4122401988b2)) (q (w 0xd5406c8375012a 0x42c22e801900b6 0x266200cc335000e 0xf3402d8387076a) (w 0x643878a4309ba 0x189c03186c911e2 0x3c003810b0026 0x2c29c823b07a6))) (q (q (w 0x82c16b820c8027 0x8ec0d782050432 0x35400d892c8033 0x17dc132886f0b52) (w 0xc611d80071112 0x194097837904c1 0xc414889970b72 0x1bc003840f02f2)) (q (w 0x1c085802f146e 0x192019c3350032 0x5e4018812511a6 0x64019884101aa) (w 0x1bc51b802f066a 0x1c207810b0b62 0xbc01b40318016 0x3c01880070216)))) (q (q (q (w 0x2c5c13240318002 0x1b2019c23b000e 0xcd40bc80330aa6 0xc4313870d00de) (w 0x40058539001e 0x4c3768007081e 0xc600786fc8027 0x8dc00d89d706a9)) (q (w 0xb425783090ef2 0x21c17a823b0516 0x1e41e786a28037 0x13a451b80070216) (w 0xb8c00d402d8016 0x64017802d0e12 0x1c08584e9066a 0x6600583d30062))) (q (q (w 0xbd414588b70619 0xb8c0038177005a 0xf4c01880190e1a 0x1c200cc0130a72) (w 0x1bb40c7801b881e 0x1c0098019005b 0x1ac2009c00b0092 0x6600780070106)) (q (w 0x1bb2009c01300e5 0x2e4076403180ea 0x2c4c986c30d4e 0xdc4a286b2806f) (w 0x7201dc013001e 0x1c08586a7005e 0xec0008039005f 0x5e4019403b8026)))))) (q (q (q (q (q (w 0x28cc22f86ed081e 0x54364806f058a 0x3c003803b00c6 0x1aca019c5390026) (w 0xf4c01680118022 0x1c01985390026 0xee22f8762805b 0x5dc01d801b0dd9)) (q (w 0xb43138063002a 0x4c00780070066 0x6200ac00b0a72 0x2a00cc01504b6) (w 0x4c00c8031122a 0xc200cc007002a 0x1c00a801306fa 0x14e400c862700c6))) (q (q (w 0x4e370800b001e 0x11200ac55b0db1 0x1e200cc037128a 0xbc013894f052a) (w 0x6400086ed077e 0x4c2a1803f002a 0x4200cc00b001e 0x1554007800b0c2e)) (q (w 0xefc05c801c8023 0x173c00c80110002 0x4c01f8543002a 0x52008c00b001e) (w 0x3c009803f0a86 0xf436840158016 0x4c005800f122a 0x6600a801104b6)))) (q (q (q (w 0x4376803903e5 0x4c00585430032 0x13a41be4001802a 0x600085ce8037) (w 0x6437680270da5 0x10200cc0130016 0x64031847d0036 0x4400a800105ea)) (q (w 0x1b84005800f0026 0x1014037881c8003 0x2003c001000e 0x144003800b0006) (w 0xf92000c00107c6 0xb0c3e589b30d36 0xcc42748335144e 0x43bb400381be))) (q (q (w 0x2e000821e800f 0x1b12007c0010a75 0x41544011928a 0x51447c85848027) (w 0x11e4069844b0182 0x11a00ac00102fa 0x189200cc0df00d2 0x4643fc8053011e)) (q (w 0xc0b288670556 0x11a200dc0df0d36 0x27ac00a401d89d2 0x1e7c2748770802b) (w 0xeb402784310bda 0x264c1b984950556 0x1f4a016c54908be 0x19c0e5402f8002))))) (q (q (q (q (w 0x4c3694031801a 0x4e402a82288067 0x235445d85a30bfa 0x9e43f488bd11ae) (w 0x79421b8435053a 0x17f411440378002 0x11841b7808d015a 0x36c01b84950932)) (q (w 0xbf4438888103ca 0xb143bd8877030e 0x40d4403782ca 0xee00082588073) (w 0x75201ec00101a5 0x41e0403f8002 0x11600083c48083 0x1032023c00107f1))) (q (q (w 0x4089404b8002 0x14e00080c680a3 0xc1a02ac0010289 0x40d140578002) (w 0x86000802080bb 0x17a030c00101f9 0x4515405f8002 0xa3c14b850a8003)) (q (w 0x19615687150eaa 0x19e2a7841f0ae5 0x10ec219846700f9 0x1744051894c80d3) (w 0xd94120828f0a36 0x13436a406d8b92 0x17413d8122809b 0x144020805302da)))) (q (q (w 0x10c022405181ea 0xf4c37b80510e0e 0x10e34580070066 0x410e85c10bb1) (w 0x1c0c29583cb03d6 0xc741ec83df0f62 0x1be38c84168003 0x403380510e0e)) (q (w 0x1a1416286e909d6 0x18440374001800e 0x10c00086ac80a3 0xdc35940018066) (w 0x1c1401980010dda 0xde023800a8003 0x1b1c00386c10d7e 0xc0010066))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74961665925831515926683734),(1,311997463706425347988255072281),(2,17114521721),(3,229),(5,124),(7,253),(8,7084121750183130882103),(9,213),(10,1148541614669078673),(11,66527433515093),(12,4686035998007800291353),(13,311998673296327749270973636633),(14,38085627893850200730951705),(15,12819292332),(16,12281454625),(17,4612235524109293625421),(18,2576175536109455283082613892792364),(19,123703179010133),(20,2040039),(21,562985691509088288),(22,38388007003771790749515808),(23,249),(24,70126183859667700930461830),(25,84),(26,1040432127760121943),(27,66527232270421),(28,1417349),(29,12617810068),(30,1745045),(31,1548462),(32,1761427),(34,563016480653541461),(35,563016480653582421),(36,8456708182),(37,1220742),(38,136353669955668),(39,1837537373954220110),(40,38388006913699248379437118),(41,1253525),(42,1148538862936686737),(43,1581209),(44,4686036011202879545412),(45,31435871731116694447521808),(46,1351813),(47,17114185881),(48,2089153),(49,126458199507046),(50,4686036000755103023150),(51,69825230233662),(52,2576175535504734082827271933640750),(53,15101239449),(54,2576175531877292464623990314745900),(63,17114497145),(64,1144052860462039233),(69,14429986870),(72,16711688216),(77,38084963802056898225299532),(82,572010484829167648),(143,2089298657723290842374773225496597),(144,311998673296354778566795640857),(173,170161290143531123540902925155333061099524),(191,16980385985),(200,17114652855),(275,123617277034373528068292625),(337,29017724939481407440912404),(347,35735805804561),(377,9371981942711529709673),(397,563017027993190445),(432,720660063086346386),(468,4686036001857030864941),(523,38388006891177951707627582),(533,17114554581),(591,38084963802053049397657676),(647,17114259588),(694,123709488275639),(702,15503728823),(740,3320765255823988736044),(743,1015895),(776,68726255476821),(818,140203236122769),(906,69827377741886),(908,68726255427661),(916,140203236507823),(922,10268893316),(934,15101255833),(938,69827377872958),(939,869295340309487703),(940,56631157809239),(941,572025878461554743),(948,14429905031),(954,10067542163),(967,571992890495352870),(990,1071983719873822871),(992,3837386693622905561120),(995,4685909891719534927897),(1059,14362140743),(1080,34088551653395),(1088,69822679752751),(1094,563003834994483255),(1102,563000535318634528),(1119,572025876515348512),(1133,563003284902903825),(1140,563007134804754509),(1142,3837386691975785865248),(1150,12752183471),(1162,55313042283380487756718167),(1254,563017029335531597),(1258,15301812329),(1344,240189082819664412155060797484),(1359,563017030409134125),(1362,572024230267854903),(1381,17114013750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722154 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x9bc0068039003d 0x363b481070082 0xdc36e40018002 0x1b8c01986db000e) (w 0x3c04040018002 0x1a2a000c0010ace 0x1c37b400f80ae 0x60178000803f)) (q (w 0x400880378b9e 0x1acc010802c8023 0x245401a86c2805b 0xb622f802d0d4e) (w 0x8400980a50da9 0x2c01686c70d6a 0x4601780110002 0xb6003857d0de9))) (q (q (w 0xb402380350da1 0x1c14359891508be 0x4c01b800f0032 0x1f1a007c0110002) (w 0xa41f186fd108e 0x4008800f0122 0x1acc3ab86fc8033 0x6400380290dee)) (q (w 0x1bb40008011001e 0x14ac4e682a28003 0xbfc3c78269021a 0x42448881040e) (w 0x2a943ad8393058a 0x1d34000400f8a92 0x56a008c6e10d16 0x12a4059888d023e)))) (q (q (q (w 0x19415183c900ce 0x1224007871900da 0x1d5438a83930002 0x7c43885490636) (w 0x3e01982c50022 0x4616380590b91 0x122420b82c90049 0xea42a480230002)) (q (w 0x1c6400840198952 0x1b4c0288611063a 0x1acc010856d117e 0x2c2a4800f153e) (w 0x275437080010912 0x1a2007c007003e 0x114165801900b2 0x1b4c0288611063a))) (q (q (w 0x1c1c00f84890026 0x400786c502fe 0x1b14045800713aa 0x1c12007c6e1001e) (w 0xca007c00f005e 0x3c0008705004e 0x3e0248001805e 0x89c2e440118e0a)) (q (w 0x2a0200cc431009e 0x236c00c8495113a 0x12a401587c111da 0x1d6200cc16709ca) (w 0x16c1d8849f0136 0x139425488e90032 0x1ac34540198002 0x13400580190dda))))) (q (q (q (q (w 0x7c2728011002e 0x2b2c35c40198002 0x6600c867d0002 0x400e80010005) (w 0x2c00c80010242 0xd82001c011003e 0x2e0b680530eea 0x23f2001c0030e09)) (q (w 0x34373401185da 0x13403f82f3002e 0x400184c10026 0xfc01d400d800e) (w 0x143c38540178096 0x660008003001a 0x64004805d002d 0xc006870b0022))) (q (q (w 0x438440038002 0x36000801a8013 0x3ac02e84f30061 0x1c005873501e2) (w 0x6fc3de8728800f 0x1c02f800b0a2e 0x199402a40078012 0x1e003868a8017)) (q (w 0xadc37580150ce5 0x14031842b001a 0x1c1a002c0df00fe 0x2c33a400d801a) (w 0x37c01e844b056e 0x34376807f000a 0x2403f85390006 0x1c143598007001e)))) (w 0x24009807e800b 0x1c2c0c886fe800f 0x40018005000e 0x2403086c5005e)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h56 h58 h59 h64 h78 h79 h92 h100 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u84 := (R (R (R Z4030 u20 20) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722154 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),(R (R Z2222 u105 105) u123 123),Z3557⟩,⟨(R u79 Z335 79),(R Z1470 u157 157),Z2425,Z3929⟩,⟨Z554,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2798,Z4152⟩,⟨(R u78 Z814 78),(R u101 Z1940 101),(R Z3261 u125 125),(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1171 85),(R u37 Z2281 37),Z3661⟩,⟨(R u1 Z414 1),(R u78 Z1529 78),Z2484,(R (R Z4046 u56 56) u120 120)⟩,⟨Z609,(R u36 Z1728 36),(R u57 Z2923 57),Z609⟩,⟨(R u84 Z922 84),(R u101 Z1995 101),Z3319,(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),(R Z2354 u14 14),Z3756⟩,⟨(R u78 Z491 78),Z1557,Z2594,Z4071⟩,⟨(R u78 Z706 78),Z1808,(R u122 (R u121 Z2982 121) 122),(R u78 Z706 78)⟩,⟨(R u84 Z970 84),(R (R Z2060 u100 100) u120 120),Z3422,(R u84 Z970 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1358,Z2390,Z3854⟩,⟨Z528,Z1588,(R (R Z2646 u113 113) u123 123),(R (R Z4129 u56 56) u120 120)⟩,⟨Z794,(R u37 Z1875 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z794⟩,⟨Z1076,(R Z2165 u105 105),Z3496,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1143 21),Z2256,Z3603⟩,⟨(R u79 Z346 79),(R (R Z1496 u89 89) u125 125),Z2435,Z3933⟩,⟨Z558,(R Z1653 u92 92),Z2806,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u78 Z818 78),(R u37 Z1960 37),Z3294,(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1205 u20 20) u56 56),(R Z2299 u173 173),Z3668⟩,⟨Z459,Z1537,(R u57 Z2490 57),Z4054⟩,⟨(R Z615 u92 92),Z1756,(R u57 Z2927 57),(R Z615 u92 92)⟩,⟨Z926,(R u101 Z1999 101),Z3325,Z926⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2366,Z3774⟩,⟨(R u78 Z498 78),Z1566,Z2613,Z4077⟩,⟨(R u78 Z721 78),(R (R Z1814 u97 97) u100 100),(R u57 Z3106 57),(R u78 Z721 78)⟩,⟨Z982,(R u57 Z2070 57),Z3428,Z982⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3872⟩,⟨(R Z538 u15 15),(R u79 Z1595 79),(R u36 Z2655 36),Z4133⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1895 101),Z3225,(R (R Z800 u14 14) u15 15)⟩,⟨(R u21 Z1081 21),Z2188,Z3503,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1157 85),Z2265,Z3610⟩,⟨(R Z377 u136 136),Z1507,Z2450,Z3939⟩,⟨Z570,(R Z1657 u92 92),(R (R Z2829 u53 53) u56 56),Z570⟩,⟨Z883,(R u37 Z1971 37),Z3302,Z883⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1219 84),Z2332,Z3745⟩,⟨Z473,Z1541,Z2548,Z4058⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1770 36),(R u122 (R u121 Z2974 121) 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z955,(R u36 Z2016 36),Z3351,Z955⟩⟩,⟨⟨Z146,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3816⟩,⟨(R u78 Z503 78),(R Z1579 u15 15),(R (R Z2619 u59 59) u179 179),Z4117⟩,⟨(R u79 Z766 79),(R u36 Z1831 36),(R u57 Z3118 57),(R u79 Z766 79)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2086 u33 33),Z3449,(R (R u84 Z1037 84) u92 92)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2413,Z3908⟩,⟨(R u79 Z543 79),(R u79 Z1599 79),(R u84 Z2688 84),Z4139⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3519,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1167 85),(R Z2273 u100 100),Z3632⟩,⟨Z404,Z1518,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4040⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1724 36),Z2851,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R (R Z904 u17 17) u20 20),(R Z1983 u167 167),(R Z3312 u120 120),(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1232 u120 120),Z2343,Z3752⟩,⟨(R Z480 u14 14),(R u78 Z1546 78),(R (R Z2563 u58 58) u178 178),Z4064⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1775 36),(R u122 (R u121 Z2978 121) 122),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z960 u17 17) u20 20),Z2026,Z3413,(R (R Z960 u17 17) u20 20)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1335 u89 89) u92 92),Z2383,Z3822⟩,⟨Z516,Z1584,(R (R Z2641 u113 113) u123 123),Z4123⟩,⟨(R u79 Z774 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3168,(R u79 Z774 79)⟩,⟨(R u21 Z1050 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3488,(R u21 Z1050 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1456 21),(R u79 Z2418 79),Z3916⟩,⟨Z547,Z1620,Z2771,Z4146⟩,⟨(R u79 Z810 79),(R u37 Z1913 37),Z3246,(R u79 Z810 79)⟩,⟨Z1128,(R (R Z2217 u105 105) u123 123),Z3525,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),Z2250,Z3560⟩,⟨Z336,(R u85 Z1475 85),(R u79 Z2426 79),Z3930⟩,⟨(R u79 Z555 79),Z1634,Z2799,Z4153⟩,⟨(R u78 Z815 78),(R u101 Z1941 101),(R (R Z3263 u123 123) u125 125),(R u78 Z815 78)⟩⟩,⟨⟨(R u65 Z64 65),Z1180,(R u37 Z2284 37),Z3663⟩,⟨(R u1 Z417 1),Z1530,Z2485,Z4048⟩,⟨(R Z612 u92 92),Z1729,(R u57 Z2924 57),(R Z612 u92 92)⟩,⟨(R u84 Z923 84),(R u101 Z1996 101),Z3321,(R u84 Z923 84)⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),(R u78 Z2359 78),Z3757⟩,⟨(R u78 Z492 78),Z1558,Z2606,Z4072⟩,⟨(R u78 Z718 78),Z1809,Z3052,(R u78 Z718 78)⟩,⟨(R u84 Z971 84),(R (R Z2062 u100 100) u120 120),Z3424,(R u84 Z971 84)⟩⟩,⟨⟨Z178,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3866⟩,⟨Z532,(R u79 Z1589 79),Z2647,Z4130⟩,⟨Z795,(R u37 Z1879 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z795⟩,⟨(R u21 Z1077 21),Z2170,Z3498,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1144 21),Z2259,Z3604⟩,⟨(R Z349 u69 69),Z1500,Z2437,(R (R Z3936 u56 56) u120 120)⟩,⟨Z565,(R Z1654 u92 92),Z2823,Z4166⟩,⟨(R u78 Z819 78),(R u37 Z1961 37),Z3296,(R u78 Z819 78)⟩⟩,⟨⟨Z87,(R u84 Z1213 84),(R (R Z2325 u105 105) u125 125),Z3670⟩,⟨Z462,(R u78 Z1538 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4055⟩,⟨(R Z616 u92 92),(R (R Z1760 u97 97) u100 100),(R u57 Z2928 57),(R Z616 u92 92)⟩,⟨(R Z934 u81 81),(R u101 Z2000 101),Z3326,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1294,(R u78 Z2368 78),Z3810⟩,⟨Z499,Z1571,(R (R Z2615 u59 59) u179 179),Z4078⟩,⟨(R u78 Z723 78),(R u36 Z1819 36),(R u57 Z3111 57),(R u78 Z723 78)⟩,⟨(R Z988 u81 81),(R u57 Z2074 57),Z3430,(R Z988 u81 81)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1388 u89 89) u92 92),Z2409,Z3902⟩,⟨(R u79 Z539 79),(R u79 Z1596 79),(R u36 Z2661 36),Z4134⟩,⟨(R (R Z801 u14 14) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,(R (R Z801 u14 14) u15 15)⟩,⟨(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1158 85),Z2268,Z3611⟩,⟨Z400,Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4034⟩,⟨Z576,(R Z1658 u92 92),(R (R Z2830 u53 53) u56 56),Z576⟩,⟨Z900,(R u37 Z1972 37),Z3306,Z900⟩⟩,⟨⟨(R u1 Z92 1),(R u84 Z1220 84),Z2335,Z3746⟩,⟨Z474,(R u78 Z1542 78),Z2551,(R (R Z4061 u56 56) u120 120)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1771 36),(R u122 (R u121 Z2975 121) 122),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z956,Z2020,Z3352,Z956⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2374 78),Z3817⟩,⟨(R u78 Z504 78),Z1580,Z2626,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u79 Z771 79),(R u36 Z1834 36),(R Z3129 u53 53),(R u79 Z771 79)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2117,Z3471,(R (R u84 Z1039 84) u92 92)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z1393 u89 89) u123 123),Z2414,Z3911⟩,⟨(R u79 Z544 79),Z1601,(R (R Z2694 u100 100) u120 120),Z4140⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1908 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1110 85),Z2201,Z3521,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1168 85),(R Z2275 u100 100),Z3635⟩,⟨Z405,(R Z1524 u14 14),Z2478,Z4041⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1725 36),(R (R Z2854 u117 117) u120 120),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1985 101),(R Z3316 u120 120),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2346,Z3753⟩,⟨(R Z481 u14 14),Z1548,(R (R Z2565 u58 58) u178 178),Z4068⟩,⟨(R u78 Z650 78),Z1782,(R u122 (R u121 Z2979 121) 122),(R u78 Z650 78)⟩,⟨(R u84 Z967 84),(R u36 Z2029 36),Z3415,(R u84 Z967 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1341,Z2385,Z3823⟩,⟨Z520,(R u79 Z1585 79),(R (R Z2642 u113 113) u123 123),Z4124⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z3178,(R u79 Z775 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3489,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z332,(R u21 Z1458 21),Z2420,Z3923⟩,⟨Z548,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2776 u53 53) u56 56),Z4147⟩,⟨(R u79 Z811 79),(R u37 Z1914 37),(R (R Z3258 u123 123) u125 125),(R u79 Z811 79)⟩,⟨Z1129,(R Z2218 u105 105),Z3546,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1141 21),Z2253,Z3598⟩,⟨(R u79 Z343 79),(R u85 Z1481 85),(R u79 Z2427 79),Z3931⟩,⟨(R u79 Z556 79),Z1636,(R (R Z2802 u117 117) u120 120),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u78 Z816 78),Z1958,Z3291,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R u37 Z2287 37),Z3665⟩,⟨(R Z429 u137 137),(R u78 Z1532 78),Z2486,Z4049⟩,⟨Z613,Z1732,(R u57 Z2925 57),Z613⟩,⟨(R u84 Z924 84),(R u101 Z1997 101),Z3322,(R u84 Z924 84)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1254 57),(R u78 Z2362 78),Z3769⟩,⟨(R u78 Z496 78),Z1560,Z2607,(R (R Z4075 u56 56) u120 120)⟩,⟨(R u78 Z719 78),Z1811,(R u122 Z3090 122),(R u78 Z719 78)⟩,⟨(R u84 Z972 84),(R (R Z2063 u100 100) u120 120),Z3425,(R u84 Z972 84)⟩⟩,⟨⟨(R u84 Z179 84),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3868⟩,⟨(R Z533 u15 15),(R u79 Z1591 79),Z2649,Z4131⟩,⟨Z796,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3208 u125 125),Z796⟩,⟨(R u21 Z1078 21),Z2183,Z3500,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1154 u151 151),Z2261,Z3608⟩,⟨Z372,Z1501,Z2439,Z3937⟩,⟨Z566,(R Z1655 u92 92),Z2824,Z4167⟩,⟨Z820,(R u37 Z1969 37),Z3297,Z820⟩⟩,⟨⟨Z88,(R u84 Z1214 84),Z2329,Z3701⟩,⟨Z463,Z1539,Z2541,Z4056⟩,⟨(R Z617 u92 92),(R (R Z1761 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z617 u92 92)⟩,⟨Z936,Z2009,Z3327,Z936⟩⟩,⟨⟨Z139,Z1296,(R u78 Z2370 78),Z3813⟩,⟨Z500,(R Z1574 u15 15),(R (R Z2616 u59 59) u179 179),Z4114⟩,⟨(R u79 Z751 79),(R u36 Z1821 36),(R u57 Z3112 57),(R u79 Z751 79)⟩,⟨(R u84 Z1021 84),(R u57 Z2076 57),Z3445,(R u84 Z1021 84)⟩⟩,⟨⟨Z285,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2411,Z3903⟩,⟨Z541,Z1597,(R u84 Z2677 84),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1905,Z3231,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3506,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R Z2270 u100 100),Z3612⟩,⟨Z401,Z1513,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4035⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1712,Z2849,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z901,(R u37 Z1973 37),Z3309,Z901⟩⟩,⟨⟨(R u1 Z101 1),Z1222,Z2340,Z3747⟩,⟨Z475,(R u78 Z1543 78),Z2560,Z4062⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1773 36),(R u122 (R u121 Z2976 121) 122),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z957 u17 17) u20 20),(R u36 Z2022 36),Z3385,(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨Z152,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3820⟩,⟨Z512,(R u79 Z1582 79),Z2630,Z4121⟩,⟨(R u79 Z772 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3158,(R u79 Z772 79)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2122,Z3473,(R (R u84 Z1040 84) u92 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),(R u79 Z2415 79),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u79 Z545 79),Z1606,Z2753,Z4141⟩,⟨(R u79 Z808 79),(R u37 Z1910 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z808 79)⟩,⟨(R u85 Z1111 85),Z2205,Z3522,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1169 85),Z2276,Z3644⟩,⟨Z406,(R Z1525 u14 14),Z2482,Z4042⟩,⟨Z600,(R u36 Z1726 36),(R (R Z2855 u117 117) u120 120),Z600⟩,⟨(R u84 Z920 84),(R u101 Z1986 101),Z3317,(R u84 Z920 84)⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),(R Z2351 u14 14),Z3754⟩,⟨(R u78 Z486 78),Z1553,(R (R Z2567 u58 58) u178 178),Z4069⟩,⟨(R u78 Z702 78),Z1785,(R u122 (R u121 Z2980 121) 122),(R u78 Z702 78)⟩,⟨(R u84 Z968 84),Z2046,Z3418,(R u84 Z968 84)⟩⟩,⟨⟨Z172,Z1352,Z2387,Z3824⟩,⟨Z521,Z1586,(R Z2643 u113 113),Z4125⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z776 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3491,(R u85 Z1060 85)⟩⟩,⟨⟨Z333,(R u21 Z1461 21),(R u79 Z2421 79),Z3924⟩,⟨(R u79 Z550 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2777 u53 53) u56 56),(R (R Z4150 u56 56) u120 120)⟩,⟨(R u79 Z812 79),(R u101 Z1936 101),(R (R Z3259 u123 123) u125 125),(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),(R (R Z2219 u105 105) u123 123),Z3550,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1142 21),Z2255,Z3602⟩,⟨(R u79 Z344 79),(R u85 Z1487 85),(R u79 Z2428 79),Z3932⟩,⟨(R u79 Z557 79),Z1647,(R (R Z2803 u117 117) u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u78 Z817 78),(R u37 Z1959 37),Z3293,(R u78 Z817 78)⟩⟩,⟨⟨(R u65 Z68 65),Z1196,(R u37 Z2290 37),Z3666⟩,⟨(R (R Z455 u89 89) u105 105),(R u78 Z1536 78),Z2487,Z4050⟩,⟨(R Z614 u92 92),(R Z1737 u33 33),(R u57 Z2926 57),(R Z614 u92 92)⟩,⟨(R u84 Z925 84),(R u101 Z1998 101),Z3323,(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1256 u17 17),(R u78 Z2365 78),Z3773⟩,⟨(R u78 Z497 78),Z1562,Z2610,Z4076⟩,⟨(R u78 Z720 78),(R (R Z1813 u97 97) u100 100),(R (R Z3103 u92 92) u123 123),(R u78 Z720 78)⟩,⟨Z980,(R u57 Z2067 57),Z3427,Z980⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3871⟩,⟨(R Z534 u15 15),Z1592,(R u36 Z2650 36),Z4132⟩,⟨Z797,(R u101 Z1889 101),Z3211,Z797⟩,⟨(R u21 Z1080 21),Z2185,Z3501,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1156 85),Z2262,Z3609⟩,⟨(R Z376 u136 136),Z1504,Z2444,Z3938⟩,⟨Z567,Z1656,(R (R Z2827 u53 53) u56 56),Z567⟩,⟨Z822,(R u37 Z1970 37),Z3300,Z822⟩⟩,⟨⟨(R u1 Z90 1),Z1216,Z2330,Z3742⟩,⟨Z469,(R u78 Z1540 78),Z2547,Z4057⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1765,(R u122 (R u121 Z2973 121) 122),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨Z954,Z2011,Z3328,Z954⟩⟩,⟨⟨Z141,Z1305,(R u78 Z2371 78),Z3814⟩,⟨(R u78 Z502 78),(R Z1577 u15 15),(R (R Z2618 u59 59) u179 179),Z4115⟩,⟨(R u79 Z761 79),(R u36 Z1822 36),(R u57 Z3117 57),(R u79 Z761 79)⟩,⟨(R (R u84 Z1036 84) u92 92),(R u57 Z2080 57),Z3447,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u79 Z2412 79),Z3907⟩,⟨Z542,(R u79 Z1598 79),(R u84 Z2682 84),Z4138⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1104 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3517,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1166 85),(R Z2271 u100 100),Z3613⟩,⟨Z403,Z1515,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4039⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1723 36),Z2850,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z903,(R u37 Z1974 37),(R Z3311 u120 120),Z903⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1225 84),Z2341,Z3749⟩,⟨Z479,(R u78 Z1545 78),(R (R Z2562 u58 58) u178 178),Z4063⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1774 36),(R u122 (R u121 Z2977 121) 122),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z959 u17 17) u20 20),(R u36 Z2024 36),Z3412,(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3821⟩,⟨Z515,Z1583,Z2639,Z4122⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3166,(R u79 Z773 79)⟩,⟨(R (R u84 Z1041 84) u92 92),Z2135,Z3475,(R (R u84 Z1041 84) u92 92)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u21 Z1452 21),(R u79 Z2417 79),Z3915⟩,⟨Z546,Z1609,Z2770,(R (R Z4144 u56 56) u120 120)⟩,⟨(R u79 Z809 79),(R u37 Z1911 37),Z3245,(R u79 Z809 79)⟩,⟨(R u85 Z1112 85),Z2214,Z3524,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1170 85),(R u37 Z2278 37),Z3645⟩,⟨(R u1 Z408 1),Z1527,Z2483,Z4043⟩,⟨Z606,(R u36 Z1727 36),(R (R Z2856 u117 117) u120 120),Z606⟩,⟨(R u84 Z921 84),(R u101 Z1988 101),Z3318,(R u84 Z921 84)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R Z2353 u14 14),Z3755⟩,⟨Z489,Z1554,(R Z2590 u113 113),Z4070⟩,⟨(R u78 Z705 78),(R Z1791 u33 33),(R u122 (R u121 Z2981 121) 122),(R u78 Z705 78)⟩,⟨(R u84 Z969 84),Z2052,Z3420,(R u84 Z969 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1353,Z2388,Z3825⟩,⟨Z522,(R u79 Z1587 79),(R (R Z2644 u113 113) u123 123),Z4126⟩,⟨Z777,(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3495,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1462 21),(R u79 Z2424 79),Z3925⟩,⟨(R u79 Z551 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2797,Z4151⟩,⟨(R u79 Z813 79),(R u101 Z1938 101),(R (R Z3260 u123 123) u125 125),(R u79 Z813 79)⟩,⟨(R u21 Z1131 21),(R (R Z2220 u105 105) u123 123),Z3555,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
