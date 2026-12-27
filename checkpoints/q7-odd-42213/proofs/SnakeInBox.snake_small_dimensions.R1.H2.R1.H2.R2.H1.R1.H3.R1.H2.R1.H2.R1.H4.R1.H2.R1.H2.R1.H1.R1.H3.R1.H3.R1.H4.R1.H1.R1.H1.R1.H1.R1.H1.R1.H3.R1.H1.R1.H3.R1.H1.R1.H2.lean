import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2735175 : Store4 := (node (node (node (node (node (lf 57349) (lf 127005338427527) (lf 53331750412305) (lf 3227975)) (node (lf 110512261177481) (lf 16040583343) (lf 140752589668560) (lf 98965710602256)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 1144045712696787118) (lf 12215148598)) (node (lf 2214830105) (lf 1876169) (lf 3293453) (lf 16643981379))) (node (node (lf 11074117765) (lf 792726454291169416) (lf 188022797295686) (lf 3277149)) (node (lf 87420906365063) (lf 97318457409680) (lf 130857387475110) (lf 100065759117336)) (node (lf 1269787) (lf 68723570810925) (lf 8389615707) (lf 16644333688)) (node (lf 123705863938201) (lf 113812943986823) (lf 3293467) (lf 1925206))) (node (node (lf 10134610055) (lf 1417261) (lf 1826911) (lf 3482023)) (node (lf 7674638256168252833928) (lf 12617949348) (lf 8120999977) (lf 98966515908636)) (node (lf 846764701413228684) (lf 4228309023) (lf 1720444884831944766) (lf 138549740404776)) (node (lf 55528894341157) (lf 1679437) (lf 3457321) (lf 139653278580836))) (node (node (lf 40134926082057) (lf 8707709976289488437388) (lf 105785658228184424664121374) (lf 3416479)) (node (lf 47830836387863) (lf 101717107974297) (lf 68726792429645) (lf 100066161770526)) (node (lf 87421577519247) (lf 1144019321196298414) (lf 3162371) (lf 12214517814)) (node (lf 1368103) (lf 7449731143) (lf 3424567) (lf 1368103)))) (node (node (node (lf 1335429) (lf 8486322024707295297670) (lf 53331750363153) (lf 3162443)) (node (lf 86321394720901) (lf 3288719401) (lf 1153045214564843680) (lf 123154966773776)) (node (lf 1261025489527685140) (lf 104466222637210) (lf 663601) (lf 704547)) (node (lf 6509830173) (lf 1679493) (lf 3178773) (lf 123158724870216))) (node (node (lf 1543577607) (lf 385069) (lf 1540282755446259734) (lf 3318163)) (node (lf 96217938911367) (lf 3959873587) (lf 6913040457) (lf 123155503644696)) (node (lf 12483526811) (lf 139100906021021) (lf 2072701) (lf 17046986878)) (node (lf 1008894837821505680) (lf 1646665) (lf 3359007) (lf 125359358771296))) (node (node (lf 13355901063) (lf 4094009381) (lf 69825498701911) (lf 3539315)) (node (lf 29138736029715) (lf 1396149973036711958) (lf 598057) (lf 10469687324)) (node (lf 103364831715468) (lf 8523341855) (lf 140754603065534) (lf 109963242962996)) (node (lf 95119098552453) (lf 12249124504285802504204) (lf 3244331) (lf 138553901154406))) (node (node (lf 110510650499207) (lf 7449485359) (lf 140202699514015) (lf 3359103)) (node (lf 30238650327059) (lf 136901614297241) (lf 1067481769849749676) (lf 123155906297886)) (node (lf 122608365592719) (lf 4228259873) (lf 3252619) (lf 12214689846)) (node (lf 30239724199943) (lf 14966989007) (lf 3359035) (lf 30239724199943)))) (node (node (node (lf 872488965) (lf 10920688686960707141640) (lf 123709085573265) (lf 3293515)) (node (lf 112711552868493) (lf 3288702993) (lf 15906676901) (lf 138548129792016)) (node (lf 88520954929289) (lf 8389107771) (lf 2039929) (lf 15301640227)) (node (lf 6509830161) (lf 1630279) (lf 3211543) (lf 15772221512))) (node (node (lf 2617368583) (lf 1433773) (lf 53332555816989) (lf 3473761)) (node (lf 82209907429036952849072136) (lf 1387141674136125476) (lf 843817) (lf 15771828248)) (node (lf 51131384569883) (lf 139100905906333) (lf 1711436585126035516) (lf 109962437656616)) (node (lf 417827) (lf 114362699792520) (lf 3227941) (lf 136354475212896))) (node (node (lf 13745036271623) (lf 12685025453) (lf 69825498701855) (lf 3424633)) (node (lf 29138736029701) (lf 101717107859607) (lf 876643) (lf 10469859356)) (node (lf 34636696870935) (lf 96114251522628260181950494) (lf 141304359002361) (lf 126455917625396)) (node (lf 125905424130181) (lf 1941709) (lf 3457327) (lf 16912449643))) (node (node (lf 84122371432581) (lf 91277957943850287122137102) (lf 1585320401457348688) (lf 3506559)) (node (lf 47832446984199) (lf 136901614182553) (lf 8523735119) (lf 136350046027806)) (node (lf 8191210140627843072142) (lf 1441185969645944864) (lf 3350935) (lf 139650191573046)) (node (lf 100617059377319) (lf 16040714439) (lf 3350935) (lf 100617059377319)))) (node (node (node (lf 2483200005) (lf 101716705222821) (lf 123709085524113) (lf 3424599)) (node (lf 918828891648401540) (lf 401425) (lf 131407143297191) (lf 10200834072)) (node (lf 101165808427158) (lf 8389107765) (lf 17181909176) (lf 1925155)) (node (lf 88521357598865) (lf 56630687948871) (lf 3473689) (lf 15033172054))) (node (node (lf 9597689991) (lf 1433763) (lf 68725987057693) (lf 3228003)) (node (lf 7674566190327676371080) (lf 1387141674136010772) (lf 991333) (lf 86871887822876)) (node (lf 51131384569877) (lf 4228341815) (lf 140754468831420) (lf 126455112319016)) (node (lf 1351717) (lf 12175328519692063703106) (lf 3227943) (lf 15301697636))) (node (node (lf 22541666164741) (lf 15906218149) (lf 69825364418639) (lf 3187075)) (node (lf 1237015) (lf 101167352037526) (lf 1941613) (lf 10603487262)) (node (lf 86441664369572614550798350) (lf 105015642808479) (lf 141304291885304) (lf 138550545711156)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 3506485) (lf 138555109113976))) (node (node (lf 110511187370117) (lf 12819226791) (lf 1585320401323032608) (lf 86871082516496)) (node (lf 100615582834823) (lf 1116994424494424216) (lf 140203773452463) (lf 11275624488)) (node (lf 53328528793625) (lf 811075) (lf 3547567) (lf 15301640259)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 3473729) (lf 127005875314855))))) (node (node (node (node (lf 155655) (lf 127005875298439) (lf 53331750395977) (lf 3293511)) (node (lf 110512261243017) (lf 16040452239) (lf 123709957996704) (lf 100065222246416)) (node (lf 18143619768341) (lf 12819341499) (lf 7449976881) (lf 1335363)) (node (lf 53328528777241) (lf 1646725) (lf 3211535) (lf 16912449603))) (node (node (lf 1155205) (lf 828755251310133384) (lf 188022797295638) (lf 3293533)) (node (lf 113809185431687) (lf 3691421747) (lf 130857387475110) (lf 10201096216)) (node (lf 32437673631771) (lf 68723570810909) (lf 8389615675) (lf 16912449571)) (node (lf 123705863938193) (lf 127007083520135) (lf 3391773) (lf 16643981398))) (node (node (lf 11208351879) (lf 3288703013) (lf 53332690034775) (lf 3539313)) (node (lf 1543675923) (lf 103366442524836) (lf 6778593321) (lf 100066027552796)) (node (lf 87971467575436) (lf 8523341879) (lf 1720444884026638398) (lf 139649252048936)) (node (lf 55528894275589) (lf 6241787981) (lf 3522857) (lf 15435915366))) (node (node (lf 79791760605864921497911300) (lf 1433647) (lf 140202833862863) (lf 3441021)) (node (lf 30238247673863) (lf 136901614297269) (lf 139104127590605) (lf 10603749406)) (node (lf 122606218076311) (lf 1144019321196232862) (lf 3187075) (lf 123157516910646)) (node (lf 30239724216359) (lf 7449862223) (lf 3473719) (lf 30239724216359)))) (node (node (node (lf 1335431) (lf 1384489) (lf 6510223377) (lf 3195211)) (node (lf 95117487743109) (lf 3288719377) (lf 140752589553824) (lf 125353990062096)) (node (lf 1261021641035644936) (lf 1548349) (lf 1657385143260282928) (lf 1335382)) (node (lf 2214797329) (lf 15369609349) (lf 3227925) (lf 125357748158536))) (node (node (lf 2617319431) (lf 483373) (lf 6376104027) (lf 3375457)) (node (lf 113810124955783) (lf 3691405331) (lf 6913040425) (lf 125354526933016)) (node (lf 12483543195) (lf 103915996946589) (lf 1711436586065690716) (lf 98967321215016)) (node (lf 1335331) (lf 1477224663142154248) (lf 3490079) (lf 126458870415456))) (node (node (lf 13356032135) (lf 7315234853) (lf 53332690001951) (lf 3252619)) (node (lf 29139004465171) (lf 1396146124410372118) (lf 8120770601) (lf 123155772080156)) (node (lf 1302559) (lf 69823216705591) (lf 140754602934462) (lf 12080300084)) (node (lf 125905692598437) (lf 1712333) (lf 3260715) (lf 139653412798566))) (node (node (lf 92919001325703) (lf 4228243495) (lf 139653010940110) (lf 3383707)) (node (lf 47832446984211) (lf 101716973658265) (lf 1135037413930401964) (lf 125354929586206)) (node (lf 8191075032088930599054) (lf 1441185969645944864) (lf 3260675) (lf 15772074038)) (node (lf 56628540203047) (lf 16040730831) (lf 3391803) (lf 56628540203047)))) (node (node (node (lf 1409359877) (lf 101716168335525) (lf 123709085556937) (lf 3342667)) (node (lf 95118293049477) (lf 401453) (lf 15839568036) (lf 139647641436176)) (node (lf 101715094462601) (lf 68723570860085) (lf 3080313) (lf 15302156388)) (node (lf 88521357631641) (lf 47834058006599) (lf 3375385) (lf 136352864600136))) (node (node (lf 2617434119) (lf 1417379) (lf 68725718605853) (lf 3490145)) (node (lf 82209907429036952849055752) (lf 1387141674136125460) (lf 8121016393) (lf 136349643374616)) (node (lf 33537319477269) (lf 851282596235411612) (lf 17181941996) (lf 11274993704)) (node (lf 811043) (lf 647245) (lf 3309861) (lf 138553498501216))) (node (node (lf 40133315338247) (lf 15906250925) (lf 69825364451415) (lf 3449251)) (node (lf 29139004465157) (lf 105015642742935) (lf 1007723) (lf 136349911810076)) (node (lf 52228882915351) (lf 105015911309471) (lf 141304359002337) (lf 12080472116)) (node (lf 99517413499013) (lf 1679501) (lf 3375413) (lf 16913358972))) (node (node (lf 92918464454789) (lf 11879702695) (lf 1585320401457348640) (lf 3539327)) (node (lf 84022336846697872777953286) (lf 833265998702641304) (lf 8523735087) (lf 138549069316126)) (node (lf 1318945) (lf 175926021586976) (lf 3416479) (lf 13422362691)) (node (lf 96218610196615) (lf 13893165199) (lf 3375425) (lf 96218610196615)))) (node (node (node (lf 9463472261) (lf 101716168319113) (lf 1008921229322191048) (lf 3490135)) (node (lf 918828892453707908) (lf 97318524493969) (lf 15973802182) (lf 10939990040)) (node (lf 101165338640520) (lf 4094009373) (lf 2039992) (lf 1335403)) (node (lf 123705863954585) (lf 56630687883271) (lf 3490073) (lf 15301640278))) (node (node (lf 10134560903) (lf 1532079) (lf 68725718491165) (lf 3285391)) (node (lf 7674638247921714299016) (lf 103366442524836) (lf 827465) (lf 10469269532)) (node (lf 85835946946058649289785356) (lf 4228341791) (lf 2089087) (lf 11275165736)) (node (lf 29140078370853) (lf 1695949) (lf 3309863) (lf 15772450916))) (node (node (lf 40133852209157) (lf 12684992653) (lf 52232641437727) (lf 3219847)) (node (lf 30238247673875) (lf 855785096552431766) (lf 8389501029) (lf 10940039198)) (node (lf 88521357615255) (lf 140200551833775) (lf 141304291885280) (lf 139650057355316)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 3522869) (lf 139654620758136))) (node (node (lf 110512261111941) (lf 11745419407) (lf 141302345490641) (lf 9663963152)) (node (lf 100615985488007) (lf 1531963) (lf 131407143362735) (lf 12080021539)) (node (lf 2214846481) (lf 1679561) (lf 3383707) (lf 15435874371)) (node (lf 127004935774343) (lf 1712209) (lf 3506497) (lf 127004935774343))))) (node (node (node (node (lf 9518817198302440767492) (lf 6715398561535624495238) (lf 6510223437) (lf 3342663)) (node (lf 9887652997286160605188) (lf 8781505959783715618958) (lf 140752589668512) (lf 109960827043856)) (node (lf 13745439023113) (lf 12685107355) (lf 7449747505) (lf 13422362659)) (node (lf 2214830097) (lf 15369576581) (lf 3457297) (lf 17046683715))) (node (node (lf 1351813) (lf 828759099802173576) (lf 188022327394326) (lf 3211615)) (node (lf 96217938927759) (lf 3959857203) (lf 843877) (lf 109961363914776)) (node (lf 10404369013426501148690) (lf 103916399665309) (lf 8523833435) (lf 16912769148)) (node (lf 123705863905425) (lf 127007486173319) (lf 3490077) (lf 16912449622))) (node (node (lf 13355835527) (lf 4094042157) (lf 69825498701915) (lf 3359091)) (node (lf 1812127763) (lf 1499191) (lf 991305) (lf 10469531676)) (node (lf 103364831715482) (lf 4228243487) (lf 141304358887615) (lf 100067638165556)) (node (lf 88255274378863047984037892) (lf 7315529805) (lf 3162411) (lf 15772467302))) (node (node (lf 84122371432583) (lf 3288719399) (lf 123710025097375) (lf 3506557)) (node (lf 47830433718279) (lf 101717107875993) (lf 139104127590573) (lf 109961766567966)) (node (lf 122606218076303) (lf 4228358193) (lf 3195139) (lf 125356540198966)) (node (lf 30239321546759) (lf 6375989263) (lf 3506487) (lf 30239321546759)))) (node (node (node (lf 10872733828) (lf 26940786663461) (lf 123709085573321) (lf 3244363)) (node (lf 95118293082253) (lf 401455) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 1261025489527685128) (lf 4094124085) (lf 1007667) (lf 15033172003)) (node (lf 53328528744465) (lf 1876101) (lf 3277077) (lf 126457259802696))) (node (node (lf 4764803079) (lf 876591) (lf 6241869851) (lf 3408225)) (node (lf 113811198828687) (lf 1482805) (lf 991335) (lf 126454038577176)) (node (lf 1286173) (lf 139100905971885) (lf 1711436586065690684) (lf 100066832859176)) (node (lf 303139) (lf 14027399367) (lf 3522847) (lf 15033262176))) (node (node (lf 7305658333200028598407) (lf 7315365933) (lf 69825498701903) (lf 3375481)) (node (lf 15944596496389) (lf 1396149973036613654) (lf 893035) (lf 125354795368476)) (node (lf 34636831121431) (lf 69823216672815) (lf 1153061708313116862) (lf 123157382692916)) (node (lf 99517145063557) (lf 15906513101) (lf 3309867) (lf 16643981419))) (node (node (lf 110511187370119) (lf 7449468967) (lf 1843297) (lf 3408255)) (node (lf 30238650327047) (lf 136901614280873) (lf 1957999) (lf 126454441230366)) (node (lf 8191210140627843104918) (lf 175926021685296) (lf 3293443) (lf 136351656640566)) (node (lf 56628540137479) (lf 14027448463) (lf 3211583) (lf 56628540137479)))) (node (node (node (lf 2483101701) (lf 101716705222823) (lf 114912724066449) (lf 3457357)) (node (lf 112710479093893) (lf 3288670225) (lf 1892455) (lf 85772107743256)) (node (lf 828750302635278472) (lf 4094074925) (lf 2097401) (lf 15435874339)) (node (lf 88521357631633) (lf 56630687899719) (lf 3408153) (lf 138551887888456))) (node (node (lf 4764917767) (lf 1532077) (lf 68725987057741) (lf 3514795)) (node (lf 114910844559501) (lf 1387137825643986964) (lf 8121016361) (lf 138548666662936)) (node (lf 51129505521685) (lf 1135011022429913260) (lf 17181941948) (lf 123156577386536)) (node (lf 1351843) (lf 745549) (lf 3326245) (lf 139653010145376))) (node (node (lf 22541666164743) (lf 12684992677) (lf 52232909938719) (lf 3506553)) (node (lf 10182728842672787832836) (lf 104465954168998) (lf 1941739) (lf 138548935098396)) (node (lf 52228882882575) (lf 140200551866551) (lf 141304358969569) (lf 15772057652)) (node (lf 125906229502117) (lf 15906480269) (lf 3391797) (lf 17046683755))) (node (node (lf 110510650499205) (lf 12819243183) (lf 12986944728738600452128) (lf 83572547584016)) (node (lf 87421443301511) (lf 1116994424628740264) (lf 110621361574202983892762670) (lf 139648580960286)) (node (lf 2214846493) (lf 175925887369248) (lf 3449251) (lf 704579)) (node (lf 127005338443943) (lf 16040845519) (lf 3408193) (lf 127005338443943)))) (node (node (node (lf 11074084997) (lf 6789194545579406164104) (lf 1008921229322158224) (lf 3539287)) (node (lf 43433863667727) (lf 97318390276241) (lf 15973802150) (lf 92369177608216)) (node (lf 828750302635278472) (lf 8389107757) (lf 17181909176) (lf 1925283)) (node (lf 123705863954577) (lf 98531217785703672605851654) (lf 3522841) (lf 15435874390))) (node (node (lf 11208302727) (lf 1925295) (lf 12839366271999406604316) (lf 3342703)) (node (lf 7674638256168252850316) (lf 12617973941) (lf 827433) (lf 10940022812)) (node (lf 85837127663781805736280084) (lf 8523341883) (lf 1720444884832075870) (lf 15771959336)) (node (lf 29139809902597) (lf 1925327) (lf 3408169) (lf 136354743648356))) (node (node (lf 22541666230281) (lf 15906349229) (lf 69825364418591) (lf 3375485)) (node (lf 47830433718291) (lf 104465886920854) (lf 8389501005) (lf 92369580261406)) (node (lf 105014166282395) (lf 140200551833759) (lf 141304291852512) (lf 12214362166)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 3359031) (lf 139654889193596))) (node (node (lf 92919001391241) (lf 16040452263) (lf 141302345490593) (lf 10939924496)) (node (lf 86871620378758) (lf 4228358203) (lf 140203773255855) (lf 12080930868)) (node (lf 53328528793617) (lf 15369609417) (lf 3178761) (lf 876611)) (node (lf 100617059360903) (lf 53331750412361) (lf 3522881) (lf 100617059360903))))) (node (node (node (node (lf 1106053) (lf 8486285992611741450374) (lf 6510223433) (lf 3457353)) (node (lf 9887797121270329483268) (lf 1450033) (lf 1153045214564843680) (lf 9664380944)) (node (lf 18143619751945) (lf 12819325083) (lf 892977) (lf 13423108168)) (node (lf 53328528777233) (lf 1876173) (lf 3522833) (lf 13422477384))) (node (node (lf 1105927) (lf 828759099802157192) (lf 1540282755446259734) (lf 3293535)) (node (lf 113810124972175) (lf 3557187603) (lf 8121016421) (lf 10201251864)) (node (lf 102815008792731) (lf 139100906021045) (lf 8523833403) (lf 17046683683)) (node (lf 1008894837821505688) (lf 113263121064070) (lf 3522845) (lf 17046683734))) (node (node (lf 11208417415) (lf 7315267629) (lf 53332690001999) (lf 3391859)) (node (lf 15944596496403) (lf 1396149973036711974) (lf 991273) (lf 109961632350236)) (node (lf 103364630364300) (lf 8523341871) (lf 140754603065566) (lf 12080144436)) (node (lf 99517413531813) (lf 7315628109) (lf 3195179) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 4228259887) (lf 140202833862815) (lf 3539325)) (node (lf 47832447000599) (lf 136901614297257) (lf 139104127393965) (lf 10603905054)) (node (lf 105014031999119) (lf 4228358177) (lf 3227907) (lf 126456051843126)) (node (lf 56628540153895) (lf 14027448519) (lf 3522871) (lf 56628540153895)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 114912858284177) (lf 3260747)) (node (lf 112710479126669) (lf 3288703017) (lf 1876069) (lf 136349106503696)) (node (lf 1261025489527668744) (lf 4094124061) (lf 203417839222834) (lf 15033720928)) (node (lf 6509830169) (lf 125358017413252) (lf 3293461) (lf 13422649416))) (node (node (lf 1543626759) (lf 10994736881380318609442) (lf 68725987057755) (lf 3440993)) (node (lf 1187857) (lf 33538661720085) (lf 843849) (lf 10201423896)) (node (lf 51129237069845) (lf 139100905971869) (lf 1711436586065559612) (lf 11274838056)) (node (lf 319523) (lf 13490512009) (lf 3178789) (lf 15772418144))) (node (node (lf 1122313) (lf 11879686309) (lf 53332689936415) (lf 3408249)) (node (lf 29139004497941) (lf 105015777091751) (lf 909419) (lf 126454307012636)) (node (lf 17044242358287) (lf 69823216672799) (lf 140203706269886) (lf 125356405981236)) (node (lf 125906229469349) (lf 14027432077) (lf 3326251) (lf 16644923512))) (node (node (lf 110512261111943) (lf 4228243471) (lf 53332690051105) (lf 3441023)) (node (lf 47832447049751) (lf 136901614280857) (lf 8523735143) (lf 10604077086)) (node (lf 8191210140627843104910) (lf 175926021685280) (lf 3326211) (lf 138550679928886)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 3277119) (lf 88859811084653856798556166)))) (node (node (node (lf 2483134469) (lf 101716168335497) (lf 123709085556881) (lf 3359063)) (node (lf 112711552966797) (lf 401449) (lf 61029808136231) (lf 86871619387416)) (node (lf 87971199107208) (lf 4094074909) (lf 17181909176) (lf 15436374118)) (node (lf 123705863954589) (lf 47833655336967) (lf 3424537) (lf 139651399532616))) (node (node (lf 4765048839) (lf 1925293) (lf 53332555702301) (lf 3539297)) (node (lf 6493974569610265067656) (lf 11363464594523139899412) (lf 6912811049) (lf 139648178307096)) (node (lf 51129237020685) (lf 1564735) (lf 16980476092) (lf 125355600674856)) (node (lf 1368227) (lf 745551) (lf 3211559) (lf 126459138850916))) (node (node (lf 40133852209159) (lf 11611185293) (lf 69825364451359) (lf 3539321)) (node (lf 10182836931262867980292) (lf 104465954168982) (lf 1958123) (lf 139648446742556)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 141304224751841) (lf 136351522422836)) (node (lf 125906229436549) (lf 1695823) (lf 3424565) (lf 17047576702))) (node (node (lf 92919001325701) (lf 16040468655) (lf 1585320401457250336) (lf 85771570872336)) (node (lf 100615985504407) (lf 1116994424628740248) (lf 140203773452495) (lf 11274616867)) (node (lf 2214846489) (lf 581699) (lf 3514795) (lf 15033172035)) (node (lf 100616656707719) (lf 16040714383) (lf 3440961) (lf 100616656707719)))) (node (node (node (lf 1122437) (lf 828759099802173604) (lf 1008921229187940496) (lf 3178845)) (node (lf 9961593105864873598982) (lf 97318457409704) (lf 15503769766) (lf 98966247473176)) (node (lf 101165808427144) (lf 8389107741) (lf 8523849851) (lf 16643981347)) (node (lf 88521223381137) (lf 127007486189767) (lf 3277083) (lf 876630))) (node (node (lf 13355786375) (lf 1053944579064430754) (lf 12839492372788972978204) (lf 3457393)) (node (lf 7674638256168252850312) (lf 12349513892) (lf 8121000009) (lf 92369446043676)) (node (lf 85837127663781805736230924) (lf 4228309039) (lf 1720444884832075838) (lf 136350717116456)) (node (lf 55528894308389) (lf 15705161932) (lf 3424553) (lf 138553766936676))) (node (node (lf 40133852274697) (lf 15906218125) (lf 69825364353055) (lf 3391869)) (node (lf 30238650343447) (lf 101717107974313) (lf 8389500973) (lf 98966650126366)) (node (lf 122606352326807) (lf 140200551768223) (lf 141304157634784) (lf 109963377180726)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 3408183) (lf 8412526040113556504708))) (node (node (lf 110511187435657) (lf 12819226767) (lf 141302345375905) (lf 92368640737296)) (node (lf 100066162565254) (lf 4228341787) (lf 1076488969238724782) (lf 12214255651)) (node (lf 6509830175) (lf 13758963845) (lf 3227913) (lf 1925187)) (node (lf 127005875364007) (lf 6510223439) (lf 3547567) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5d43efc34106dd 0x1f8e1ca84208fc3 0x1f961cc84470841 0x18ba3f3c30b0a6d) (w 0xb0a3f4c5970ca6 0xb0a3f5c1d30656 0x147c2a047ed839a 0x109a3f8c34f0fdf)) (q (w 0x1fce2c9857b0c2e 0xf4c04c47f5821a 0x1fe622584268fef 0x17723fdc66b0c2d) (w 0x1ffe2c987fd8cd6 0x18b4400c6610cbd 0x2016239852b1007 0x14fa403c1e3058d))) (q (q (w 0x71c274480989de 0x202e1e882c1039e 0xefc04d80a30175 0x524182812a901b) (w 0x1fec2c9412b8286 0x17c086880f8846 0x150428682c89023 0x15dc33785e51027)) (q (w 0x205630c861b0aea 0x1ac34782950e7d 0x11941df481780ca 0x206e15182c89033) (w 0x19ac334481d81de 0x1504410c65d103f 0x208e28f845d0a5e 0x1fe2412c0cf0565)))) (q (q (q (w 0x154429947f981c2 0x20a60cd811c904f 0x18b42d1c6610b45 0x19a4335864c9057) (w 0x19842fa482d8a26 0x20c6335862a905f 0x143a419c4770cd2 0x1cfa322c57b0c8a)) (q (w 0x145241ac2eb05de 0x194c2eb48378aa2 0x20e61ae82d68baf 0x127a41dc8310c2d) (w 0x18d4319483d83f2 0x11dc420c5fb107f 0x211641785d49087 0x20d439582f10ead))) (q (q (w 0x211e1a18540906b 0x17ca424c2ed0a39 0x154c29a484b8cd6 0x213e25387a8909b) (w 0x17ca079c59101e5 0xdcc16385918ffa 0x1b4c17886be90a3 0x215615182b490a7)) (q (w 0x27e13783e5013d 0x1692137c59106e5 0xe043a743e58aee 0x144c2bb86548b4b) (w 0x18ac23b48578c66 0x1734314861090b3 0xb0a42dc22f0772 0x15c42e7485d838e))))) (q (q (q (q (w 0x198432745cf845e 0x215442fc5130baa 0x21860fb82da90ab 0x45a431c32f0a69) (w 0x21041b948658326 0xb94361486788ee 0xf2c1d848698d7e 0x21b6127823e90d7)) (q (w 0x32437c6610ba9 0x18d42ec48718e42 0x21d625c86aa90e7 0xb6a43bc32f0579) (w 0xd5411f487983e2 0x21ee425866886ab 0x21141ba487d86e6 0x22062a8851690ff))) (q (q (w 0x220e0d081930dd1 0x22160da81b70445 0x221e2fb86530ca1 0x1502444c1a1022d) (w 0x1734117488b8a4a 0x1cd417887b08b9b 0x223e0fd8224911b 0x32448c1f905b1)) (q (w 0x10e409f48938db6 0x6dc16c8700912b 0x226607c800c912f 0xe7c3c3489b8ee2) (w 0x227e2c8836e913b 0x198a2ebc5d70cc5 0x175c29746638ca6 0x228e26d85309143)))) (q (q (q (w 0x1e6a452c4390a5d 0xdec1df48a78702 0x22ae42282b29153 0xdd2456c07f022d) (w 0xa5c42848af852e 0x21462a887a70686 0x1b9c05f811302e1 0x5cc0c8817f0d0e)) (q (w 0x22ce410852c9163 0xb1c45ac7fd0cb9 0x22de28f83430a5e 0x22e634f82e30d41) (w 0x22e417482ef0e89 0x22ee1a182c69173 0x22f61a1889f058d 0xdbc417c82f0cbd))) (q (q (w 0x175433085bc917f 0x5c41f7846a8b7b 0x23061cf88a888d7 0x199a461c8ab06e9) (w 0x228415848c58af2 0x231e25e86aa9143 0x1a5a464c6b11181 0x132434e48cb82fe)) (q (w 0x233e02583a6919b 0x2324468c4c90d49 0x15dc30d842091a7 0xd0c22482c70bca) (w 0x5cc05f867491ab 0x17cc1b6836f0532 0xc6416385dd0af6 0x15442a786b5066e)))))) (q (q (q (q (q (w 0x1a8415188d50d6e 0x1a7410b81f9042a 0xf9c1f786a711a6 0xe4434f88cf07e6) (w 0x146c464849903c2 0x234434e42158a2a 0x1862467c51b05da 0x108433786198ca6)) (q (w 0x112446a850d108e 0x2324467821491a7 0x5fc1a48372842b 0x179c462852c9193) (w 0x178632985e0918b 0x192c2b348cf8cde 0x8fa46ac0050b92 0x194c2df48d7865a))) (q (q (w 0x235e19388d68b7f 0x23662b9865f0a5d 0x11e446dc8030a5d 0x20c641885dc91bb) (w 0x108246fc2a30561 0xd0c1b948e18892 0x2396271849291c7 0x5c2473c2a3058d)) (q (w 0xcc411f48e9832a 0xc1c1b043298652 0x15ba475c17102d6 0x95411f456f8ae2) (w 0xb5c15f82bd06a6 0x186e31a861a8ae3 0xd0c47348ed8bca 0x1a8445c82d691df)))) (q (q (q (w 0x23ce28f852e91e3 0x11e247ac40708ed 0x21041b748f79006 0x22fc29748f988e6) (w 0x23ee422836e917f 0x101c23c48fd8566 0x236e46d847291ff 0x14b2480c29706e5)) (q (w 0xc641ba8903905e 0x241e47682ca920b 0x1caa484c4c90f2d 0x137c296490b8992) (w 0x243e281852c921b 0x4322cec5790b39 0x102c23b491181b2 0x15a42b380049227))) (q (q (w 0x245e2648736922b 0x1e2a48cc12702d9 0xd0c480491b89b6 0x2476398875f031e) (w 0x170a48fc02503b1 0x15e42f345c38af2 0x24860fa823e8bcf 0x8ba2bcc5790bb5)) (q (w 0xb8c15f45db91aa 0x17262e4822e91ab 0x8fa491c60d0771 0x14c2192c32b064a) (w 0x190431f4925905e 0x1efc2a887c08c7f 0x17543308594924f 0x24ae25e878a9253))))) (q (q (q (q (w 0x95415e492d8e62 0xd0c13788ba925f 0x181e320860684df 0x211a0b2c165016d) (w 0x177433488bb0a1a 0x63c23b862b0af6 0x101c20586848cd3 0x24ce04481489263)) (q (w 0xaea49ac4c90e59 0x17dc1b9493785c6 0x24ee17182d69273 0x150249ec4e50925) (w 0x1ffc086493f8a1a 0x158c2b080048fff 0x158e32085c08ac3 0x10922e0c18308e5))) (q (q (w 0x39c1518907920e 0x194e32985969283 0x251608489438bee 0xb32488c04f1221) (w 0x38437049478682 0x1b9447486c69293 0xdcc1ba8349062e 0xfbc3988685052e)) (q (w 0x43a474c3f3073e 0x2536068894b80b6 0x212e1ba884b0c2d 0x253e39984c90f0d) (w 0x23824a8c2a30595 0x244405f49538c2e 0x1a1c2c9819511d6 0xa1c14c857b0d92)))) (q (q (q (w 0x9bc0fa85dd062e 0xa8c4a788e7117a 0x63c1f983e70686 0xe9c3a587610dce) (w 0x1124220804b03c2 0x15443d088c108a2 0x22a43c345dd8892 0x1e8439984c9113a)) (q (w 0x11242ee868783f2 0xcdc20588e88bbb 0x17cc315837308ee 0x23a62bd8952913b) (w 0x132414b8749113a 0x18aa44ec18f0722 0x101c474c47711d2 0x63c44e87311223))) (q (q (w 0x245a44ec3a70722 0x227434349178976 0x85428a85dd0096 0x1a1e28d82d103f2) (w 0x1eea44ec73d1151 0xdec1c083bf097a 0x7e4343839f113a 0x1dac46987a08d0f)) (q (w 0x7841c8839f1152 0x1d842038668913b 0x22742ee81e10f0e 0x234c488875e92a7) (w 0xe4444e8953031e 0x145434385dd03c2 0x25043d345dd842a 0x1a1e0f083910ee2))))))) (q (q (q (q (q (q (w 0x14542ee85510eb6 0x23043cb489d842a 0x254e3a189118992 0x17743eb889d03f2) (w 0xaf22eec5150aa2 0x6dc0fa82ed11ae 0x22762a887d712a6 0x15ec2f984c91239)) (q (w 0x146c17188e10c2e 0x23041c8820b129e 0x85428a85dd113a 0x254e171851a923b) (w 0x247411e8955840a 0x177402581b70416 0x253c22488e8923b 0x63c4608731080e))) (q (q (w 0x146a474c3910e7a 0x2474474895785da 0x85428a85dd113a 0x22762ad85148bbb) (w 0x11b42ee84990a9e 0x23041d383ef04f2 0x1e52474c04b047a 0x185c212491d8992)) (q (w 0x256e012800c92b3 0x25761ba89430219 0x6dc4ab88e912a9 0xd0c45f48e98096) (w 0xd742a749558a3e 0x2586068810e92bf 0x1afa4b1c89f11cd 0x22a41d349658992)))) (q (q (q (w 0x259e3d088a98096 0x14ec4b4c46d0ab5 0x654341496b8bba 0xdd419b829902e2) (w 0x3642bb85fb06de 0x25b623b84270c66 0x15a42b3894d0009 0x11e421a83b90c1a)) (q (w 0x15d42bb85970c66 0xcdc1b785f70bf6 0x1d7406e80e50a9e 0xc640c787690dfe) (w 0x3022b3c4070ede 0x1a0c0ca808d053a 0x165c086804f00be 0xdbc11f85f70aea))) (q (q (w 0x153c3b5833706ae 0x1b844b684430ace 0xc640c783910ff2 0x159e20387610ede) (w 0xdbc2b4c3370a9d 0x159c30b857b0be6 0x159e3b78319031e 0x15d6159850d0a5d)) (q (w 0x15ce2b985d50cbe 0x33c21c84790c5a 0x24d40fa85670d86 0xe7c1f7875f080e) (w 0x6dc1eb83f307ce 0x1dbc18c818f0932 0x8543b587711152 0x259a2b3c96b0bba))))) (q (q (q (q (w 0x15de0f083911282 0x15a42bdc31912c5 0x8540c7849903c2 0x11b42bb855b07de) (w 0x15a610a85670bba 0x15de2cd88730565 0xe442b489410f49 0x159c2ee821503c2)) (q (w 0x109c41d84768acf 0x165e26487428ad3 0x1efa2eac0e10dc9 0x245c496460d8702) (w 0x153c167851a8c2f 0x1d0a32fc46d0ab6 0x197a439c7330892 0x159c1f785dd0932))) (q (q (w 0x197c48587488cbf 0x153a32fc39f11d2 0x23411f88a986ae 0x1b7c36081950172) (w 0x15a423c844b0872 0x13c02f8681080e 0x63c469810d0eb6 0x256433585930c56)) (q (w 0x1d643a4874501ce 0x7e40fa85670e96 0xe440db81e10cbe 0x23a42ee82150932) (w 0xfcc1f383ef077a 0x12c1d38515073e 0x18d42fd88ae842b 0x17642ba43bd8c66)))) (q (q (q (w 0xe0c00645678cca 0x85402581b70aeb 0x1d6c469874a842b 0x22e417787590aa2) (w 0xe440f0851b0a2a 0x2e22eec2150202 0xba428d463380e2 0x106a474c2150cbf)) (q (w 0x245e05f80b7079e 0x24b639688d30e65 0x8544acc2f10a35 0x259e264875e92c7) (w 0x22c4428496b91a6 0x1d84151851b0a2a 0xf9c1f7839112d6 0x24b4139827907e6))) (q (q (w 0x6dc0f08963040a 0x23a42ee82150722 0x165a2eec04b074e 0x21462a8879712c6) (w 0xbc4458c5970f2d 0x177442885170a8e 0x126402583a707de 0x8f446045dd842a)) (q (w 0x146c428c2f1040a 0x85402581b70bba 0x1f4c46045dd91d2 0x146c1788741123a) (w 0x153a2eec5dd042a 0x23a6178820504f2 0xac248ec2f10a39 0x14a44b448fb91f6)))))) (q (q (q (q (q (w 0xc8429645dd8bba 0x20ec238492d89be 0xc16182833492c7 0x109219ac083023d) (w 0xa541ba496981b2 0x12c0db88e892d7 0xb142ee82150932 0x23044b344998a36)) (q (w 0xba4178876b0e5a 0x126610a84990a36 0xe9c0db82e910a1 0x854025849907de) (w 0xbbc28d42158a36 0x177626487488933 0xb3210ac2150a29 0xefa428c3730b22))) (q (q (w 0xfce40c817107e6 0x12f43e083811161 0x1f5c46048198e86 0x20640fc86869183) (w 0x20661e884928d0f 0x23a61dd837d074d 0x23a4275891f0925 0x1d0c11884bd0f82)) (q (w 0x146c17482f1040a 0x155c3eb804b036e 0x1ed434386b7055a 0x120a343c515042a) (w 0x2442474c3ef07ce 0x146c17687430fae 0x1e22343c6870eb6 0x15541cf89118992)))) (q (q (q (w 0x247e10a85150d0e 0x12c1d3837d077d 0x12f43d4891f0f5e 0x85428a86870aaa) (w 0x25164a28374923f 0x146a4b3c4bd0f51 0x6041ba496d85e6 0x223428d496f863e)) (q (w 0x1a1c2aa891f0a22 0x1d32446c2150a2a 0x1d8c3cc86a91282 0xe440f0888d12ae) (w 0x155448f873503f2 0x1a1e10a85150d0e 0x223622e83490a81 0x14f248fc0a5017d))) (q (q (w 0x8d41b1497189de 0x1c07e49738462 0x25d6046814881fb 0x14024bbc4670a95) (w 0xf408e497987e2 0x47c00e82be92f7 0x1fc622e87f092fb 0x12224bfc4130915)) (q (w 0x3e410344898882 0xb5416b81b704e6 0x260e03c811e9303 0xa124c2c4db0a59) (w 0xe4424f4987814a 0x262e0ff82d49313 0x14bc328c6630ca1 0x26363fd864c8cc7))))) (q (q (q (q (w 0x512184c1270611 0x11c4bd498f824e 0x21b613a886c92f7 0x5c24c8c03f093d) (w 0x15bc00249938882 0x265610182d88adf 0xd8a4cbc0a1017d 0xd2441143638606)) (q (w 0xd561ad83549047 0xb620ebc1d7057d 0x150a4ccc2d704f2 0x13bc1b8899b90f6) (w 0xb5c4cc8362933b 0x24be49782be86c7 0xdc42fec5ff0bf9 0xcdc16a43718ce6))) (q (q (w 0x26861aa82d6933f 0xaf44cc857106c5 0xfe605383f886c7 0x15c601e8043016d) (w 0x124a4d1c04705a9 0xdc444649a584a6 0x16b21b8c3490a3e 0x22cc3f745ad8bfe)) (q (w 0x269e07b81189167 0xdca446c51f1119 0x1b3a4d4c513110e 0x21f24d5c7c9063e) (w 0x20e243ec88d0692 0xd5c2a549ad81ee 0x8c3fb49af847e 0x13fe26b84fe8fef)))) (q (q (q (w 0x822102c1b70409 0x6dc1034209836e 0x140626b8500840f 0x13aa274c4d509d1) (w 0x6d40ed44eb89aa 0x7660da81d883b7 0x77a0eec1b503b9 0xb844d641df836a)) (q (w 0x21b60da886c9363 0x7ba4bcc4d712f1 0xddc1ce41ef835e 0x13d626784f4873b) (w 0x712246c4d10919 0x1bc44741c5835a 0x226e394889a911f 0x251a4d9c2e70a35))) (q (q (w 0x65c1f9494781de 0x202e26a880a87e7 0x122b6c56d0009 0x15ac00245658aca) (w 0x15ae2e2822e800b 0x8ba2e2c5c7045d 0x1744138422f8b96 0x171e2f4830084e3)) (q (w 0xee2180c5eb0601 0x182c1dc45cb8c12 0x17a630783b88ba3 0xee22f5c6110771) (w 0x18541e443b98c26 0x123631c848c8793 0x143a304c6470a1d 0x19ac2d4450f8c92)))))))) (q (q (q (q (q (q (q (w 0x171e33585c68b53 0x1822180c6610601 0x19042c246098cc2 0x9c632082708b0b) (w 0x166a1e4c6410791 0x18d42d5459b8c6a 0x169e2ff85a68b57 0x15aa2c3c5ff0b0d)) (q (w 0x19642e5456b8cb2 0x159632d85648b97 0x17422e2c65b0b89 0x192c2bf45d18cb6) (w 0x162e325858a8aff 0x16e22d8c64b0b61 0x192c30045b98c96 0x1236325848c8bff))) (q (q (w 0x8ba002c63b0009 0x18ec2f4422f8c76 0x160631485808bd3 0x16822c7c6290b1d) (w 0x18a430145a18c52 0x180e31486228c03 0x15b2305c6290c4d 0x18a42f5456d8c52)) (q (w 0x16d62f885b48bd7 0x322f8c71d077d 0x6cc24641ab8356 0x183e37c800c891b) (w 0x32308c7130019 0x1c9400646138e0e 0x188e394800c8c2b 0x32313c70b0019)))) (q (q (q (w 0x1c5c00646298e02 0x18e634d800c8c6b 0x3231dc70f0019 0x19f400646418dfa) (w 0x192635e800c8c8f 0xdaa325c0071019 0xdae1a0881d0b22 0x196618b83190da9)) (q (w 0x176e15382a50bb5 0xafc497801d03b5 0x19863e783be8cb7 0xb22335c0f910e1) (w 0xefa33ec34101de 0x97429a471d88c6 0xf444dac4e9101b 0x4c429549b78a66))) (q (q (w 0x16b44008157130a 0xd3c3f886730cda 0x4c626d851f08ba 0x223c111824f03bd) (w 0xd3c40e45ad83f6 0x144c443836e8fe3 0x1d42447c3170692 0x17aa4dcc749072a)) (q (w 0x1dc222dc45b08aa 0x19f24ddc3490682 0x73415f49bd8546 0x270625c874e937f) (w 0x1d924e1c4b90f81 0x12fc3e049c58972 0x13143c549c78f2e 0x12e43df49c98972))))) (q (q (q (q (w 0xc6418f86c09397 0x26d64da8532939b 0x273e37283410ebd 0x27463df84bf0f29) (w 0x144a1b5c31706d5 0x7e424e4887910e 0x275626c87e693a7 0xb624ebc87f0561)) (q (w 0x63c47f45718ae2 0x276e06d891493b3 0xee2445c4451115 0xb224eec3ff080a) (w 0x278606d89df8556 0x278e26384bd0f79 0x5c2222c44508e5 0x142c649e58142))) (q (q (w 0x1116218844493cf 0x15b204dc3d30135 0x143416349e9818e 0x27b60f282ca93d7) (w 0x3024f7c7d7077d 0x265a4f8c08900ea 0x23405b499780d2 0x11e24fac0a113e7)) (q (w 0x38c4ed49f7880a 0x204e40f881293b7 0x1334269852d0fa1 0x27ee28f898493f3) (w 0x14ba4fec4d30a55 0x265c43849ff8a46 0x9a429f499793e2 0x9944f5826984ce)))) (q (q (q (w 0xd644c349eb84ce 0x27c61ae854a930f 0x280613382650599 0x14c24fec4cd13f9) (w 0xc444ff4a03848a 0x279e4f380d693ff 0x248a502c59d0cad 0x31c21f4a0787fa)) (q (w 0x248c2f489150c42 0x134c267853c9413 0x11dc1ee853c9417 0xcf41b7444d889a) (w 0xc4419d836e941b 0x28460ff82dc941f 0x152a501c2471405 0x83c1654a138abe))) (q (q (w 0x256e0da895a841f 0x14fa50ac34506e5 0xc445064a178a4e 0xa2414785cc941b) (w 0x17cc40f8540851f 0x265e0ca89969433 0xdba2f7c5ef06a1 0x28641b74a1b8bfa)) (q (w 0x194c2fb836e9433 0x250e4a1810e943b 0x204a50fc99b06e5 0x1ffc16648138ffa) (w 0x288628f88da8fff 0x22fe21c831f117d 0x11ca481c90306dd 0x13244954a239082)))))) (q (q (q (q (q (w 0x289621c84729257 0x289e08787e908ed 0xb22514c4bd0dd5 0x1d92515c5f30ffa) (w 0x12f43db4a2d897a 0x28c625e87c0945f 0xc7426f892506e9 0x28ce03483b0924b)) (q (w 0xd0c40985f31201 0x204e1a18812946b 0x127c24d827d0409 0x24e63298938946f) (w 0xd0c40985f306e5 0x28ee28f853c9473 0x2f251ec08f0291 0xd644c54a3f814a))) (q (q (w 0x290e19282bc9483 0x29162288349143d 0x1b9a523c4bd0f35 0xfac2804a4981be) (w 0x1cdc16f87649497 0x28561458a14949b 0xb22527c31d06e9 0x882528c0df0682)) (q (w 0x7ac1634a53809e 0x7b416541eb867e 0x17342e4856d13b6 0x2fc00d80bc94ab) (w 0x295e1e586608037 0x11da52cc29106e9 0x1a1c24e4a5b889e 0x297629d86878936)))) (q (q (q (w 0xe9a52fc3190a59 0x76a1f7c04907de 0x155c28c4a618702 0x14662aa851894c7) (w 0x1082098c0ef0261 0xf44c84a658882 0xb6401e811a9323 0x20ee41d842294cf)) (q (w 0x12e439b4a6988e6 0x147c46c866c94d7 0x236621c83230fde 0x32536c071023d) (w 0x3d408e4a6f80da 0x29ce032819914e3 0x29d608c803b023d 0x14c2530c38314c1))) (q (q (w 0x24bc0ed48f791ee 0x85424e4a77857e 0x112c23b42158936 0x9cc05b4a7982fe) (w 0x3ec3074a7b814a 0x29fe101849e94fb 0x81a4d1c9a31275 0x58c0a14a8184e6)) (q (w 0x110c534415f82be 0x200c2984163885e 0x2a0e21a84dd11fe 0x280e18e8a0306e9) (w 0x144a542c0e70849 0xddc542898d931a 0x2a2625c8778950f 0x144c545c7fd0c99))))) (q (q (q (q (w 0xa8c547c2c9151b 0x2a4e03b811e9523 0x42254ac0cf0211 0x1843974a97831e) (w 0x205254cc2ed021a 0x1e1454dc4490686 0xddc54280e70aa2 0xdb4487853e953b)) (q (w 0x19142fa866d0cba 0xde415183190c12 0x852304c3430a3e 0xa0c0b8490f89da) (w 0x144a550c54d153f 0xe043b94aa38c9a 0x1dca553c779154b 0x1c408b4aa9898a))) (q (q (w 0x2ab61c68a889557 0x2abe27b839f0935 0x2ac6149831506e9 0xb0a559c0ad02e1) (w 0xa641b94ab5839e 0x2ae61f68170956f 0x144a55dc4c10e5d 0x20c08d4abd8caa)) (q (w 0x2b0627b84a2957f 0x144a559c4651565 0x16c40e24ac38c9e 0x2b1e178811a958b) (w 0x2072456c1991159 0x10a6214861d0bce 0x2b260cc807d0229 0x228a565c5510a95)))) (q (q (q (w 0xc644ec862d1002 0x6e414382209147 0xac41ba81e1159b 0x250615183191282) (w 0x146c3978a990e8e 0x13c2bc85fd00c2 0x2a1430e859d021a 0x2a66073818f06ee)) (q (w 0x13c2bc85fd1281 0x2a1430e859d021a 0x25063a380e706ee 0x1cba567ca2b06dd) (w 0x147c4234ad185e2 0x2b5625e872e95a7 0x10a61a080ef0851 0x1cbc25e84c9154d))) (q (q (w 0x155428a4ad785da 0x16ae2d585e495b3 0x126c10083f50a01 0xbc456a4adb893e) (w 0x1cbc176894095ab 0x2b54351818f097a 0x150a4a0c7830ef2 0x186c3388343121e)) (q (w 0x1de256ac8e10892 0x292c1d84add897a 0x2b860cb848495bf 0x2b4a571c05f0219) (w 0xa8c1594ae58892 0xa8c18b82b295cf 0x2bae0c6891295d3 0xbd2547c50d151d))))))) (q (q (q (q (q (q (w 0x7ec24f4aed80d6 0x16ac1644aef8746 0x6041b745ab82ae 0x2af62cd8abc95e3) (w 0x5dc1b74af3821a 0x211a57bc34115eb 0xdd2416c51f105a 0x97c2754887910e)) (q (w 0x2bee232848295f3 0x2aa655483811511 0xec257ec34306d9 0x18243c14aff8106) (w 0x2c062aa85570f0a 0x120a486c31d1219 0xd0c1644b03832e 0x39c583c2a3160b))) (q (q (w 0x2aa428a87809613 0x1d1c56b851a9617 0x1e04585875d1602 0x155c28a4aa99552) (w 0x12c456a877a95af 0xddc28d82f10e5e 0x14ec2ad8a9d0d46 0x1d7428a8aa90eee)) (q (w 0x146c1c08940953b 0x1e142a88aa90eee 0x25063ae8515153a 0x2b4256ac3190561) (w 0x1dcc54c86a30992 0x15443c1875d1282 0x2aa43bb851b0a2a 0x1dca3aeca9d0f0a)))) (q (q (q (w 0x20cc2a14783895e 0x1d763ae87749067 0x2a92469c1e711a5 0x2a243ae8781098a) (w 0xec23aec75d0f02 0x6241b74941873e 0x2a6603681169513 0x2a7618f829906e9)) (q (w 0x88a552c44b08e5 0x73c15f4aa983f6 0x132c2608aa695a3 0xcdc16e4aa78e5e) (w 0x7e417282d89603 0x132c3bd872f1617 0x88a586c75d0966 0x146c3c04b0f83f2))) (q (q (w 0x299e07c8a669623 0xba41728abb0f01 0x1dec0fc872e9577 0x2c4e3ae84a70982) (w 0x46a58ac5530a65 0x112c2104b17803e 0x11042414b1986ee 0x223e0ba888e9637)) (q (w 0xe043bc8b1305b1 0x146c3c08b0d0ee6 0x2a9c3c04b0d8eba 0x1d7458682e905ca) (w 0xe3455d8778954f 0x1c0c3ae8aa71132 0x2a9c55688989577 0x2aec58887030eba))))) (q (q (q (q (w 0x2ab612b81d8954f 0xaf255dc35d05b9 0xb7c5684b0d85be 0x2c4618c836e95a3) (w 0x1402589c3570611 0x10ac1dc4b1d84ee 0x940ec4b1f878e 0xfe620783f883b3)) (q (w 0x14da465c18f1195 0x1ac41df4b218652 0x4a618381289647 0xc1e2068413077d) (w 0x108a592c3550a91 0x8fa593c7fb01ce 0x14d4299825d0606 0x642b78b1e9653))) (q (q (w 0xac429782b30a5a 0x176e2ed82b2963f 0x5aa432c0f510c9 0xc8c4524b2b8252) (w 0x5f423b48a58a3e 0x27b40e2417d8812 0x17242b685b101e2 0x92c2984b2d8b9a)) (q (w 0xa0c1fb84fe8497 0xc8412582b089ff 0x1092125c80110de 0x1fec1658b2f806e) (w 0x3c432b864d0bce 0x2cce1ec839c9663 0x1bda59ac4490845 0x2b5259bc2ed097a)))) (q (q (q (w 0x45a56ac1ad0362 0xdcc59cc04f02e6 0x1ff42b185f30422 0xa5c45d83430bc6) (w 0xbc417486f70dfe 0x2cee0d681b1035e 0xa5c33d807d0ded 0x2cec28d4b3d8532)) (q (w 0xc6443f8ad49677 0x5cc24c8b3f8df6 0x2d0659e87230232 0x1bdc10885bd15a9) (w 0x6bc17782f10df6 0x2cf45a085bd835a 0x1c9c2a88723009e 0xbbc59f4b3d9676))) (q (q (w 0x2cfe08b811b02e6 0x2cfc14b8ac70ded 0x1c9c2a88723167a 0x44c28d4ac79676) (w 0x19ec54e86ba8227 0x47c0b981990326 0x1c8c56a86fb05de 0x21bc59a87270aa2)) (q (w 0x17cc2f2861b0bbe 0x6c40d782cb0ffa 0x2b5417786fa8cf7 0x155c0cd8723023e) (w 0x177c437867b0e1a 0x3dc37f87090596 0x44c06c81b1035e 0x11440bf8a348227)))))) (q (q (q (q (q (w 0x15442ab87270e1a 0x177c4378ad50e46 0x1bdc37f8341059a 0x146c0d782f105d2) (w 0x44e06c81130db2 0x2b1c08984990df5 0x1e403681aa8227 0x19ee26287050236)) (q (w 0x263622e898d0845 0x28d621c831f11b5 0x6aa50eca1d0211 0x281408741ab81f2) (w 0x2b1e070898c953b 0x108a4dfc2df137d 0x7fc24e4b3b8882 0x2cfe26386f6967b))) (q (q (w 0x1c425a0c05d021d 0x12e43828b438702 0xb2a5a2c71f098a 0x75449e4b4781ce) (w 0x2d2e289871e9693 0x1bda5a6c4b90e21 0x233c29f4b4f92ae 0x136424948cf8686)) (q (w 0x6c40d78b4696a3 0x146c59b8b4296a7 0x2d0e2648b4e966f 0x2d145a18b370e09) (w 0x2cdc56a86fa966f 0xfc41d34b4390de 0x1ac08a4b45893a 0x20f25aac0f9169f)))) (q (q (q (w 0x5e45524b57968a 0x14542aa870c96b3 0x2d6e14b8375031e 0x2d6c393851f0c89) (w 0xc642fa81b30362 0x144c38f8ad50ba6 0x2cdc37d8b430c9e 0x144c38f82e70dee)) (q (w 0x1bfa0d9cb430c9e 0x6c40d781b3168e 0x16f20d9cb430bbe 0x1bdc14b83751672) (w 0x2cdc37d831905e2 0x1a6432785f51696 0x1bfc16580d90366 0x6c40d78b430bbe))) (q (q (w 0x16f41748b4a8b7b 0x2d0c32781b30d32 0x16f61c889688367 0x146a4b4cb431585) (w 0x6ce4b4871f0366 0x25a61ea825f09d1 0x2b0e0d98ad70e45 0x238256ac30b0a69)) (q (w 0xa5c1084b398722 0xad421186f7020a 0x1fec47786ff1366 0x18ac2f385c30af2) (w 0x6b40d881af0c6e 0x1c9c2248b370df6 0x6cc39185150aa2 0x1c122e1cac30e1a))))) (q (q (q (q (w 0x170c23b84070702 0x14542a887270892 0x1c340c781b30e46 0x142433445c39586) (w 0x1bdc4d986ff04de 0x6bc2e18711097a 0x154439384490362 0x63c0d987230a2a)) (q (w 0x1a622e1cac30e1a 0x44e28a85c30226 0x247a2e1c85f0561 0x1c3603e86698536) (w 0x1c14388c083022d 0xc5c35d8193098a 0x15e426382b10dee 0x3bc36c85130cae))) (q (q (w 0x6c40d782cb01b2 0x1bec089871f035a 0x1c7c5468699166e 0xfa424541af8226) (w 0x1c141c181aa8d77 0x1bfc34c84c50cf6 0xb94089871f035e 0x6ae0d786ff0d32)) (q (w 0x2cfa0d7c3c3087d 0x6ae089871f0356 0x1c7a33dc3d911c1 0xefa34cc11310be) (w 0x1c1438a883d073e 0x138c38c84c5095a 0x2d4c37b86ff169a 0x144c32b85e7098e)))) (q (q (q (w 0x1a64158830b0a6e 0x1c8c0d681b10356 0x1bec089871f0366 0x1a8a089c709166e) (w 0xde424641ab954e 0x6c61ea8af8835b 0x6aa0d9c2e31345 0xb945aa4379950e)) (q (w 0xdae0ba836a891b 0x16b234cc17b1429 0x62445f45ad800e 0x1b660bf8a448d47) (w 0x107237bc2931249 0x14d220ec41f0776 0x1bc2d6441f8aa2 0x1cfc040868e8b5b))) (q (q (w 0x44c06689e88df7 0x1bfe4b48148819b 0x151a382c1c30569 0xb9c28b47098aa6) (w 0x1c563fd84228a2f 0x109238cc4190915 0x1c8e1ca871f81ba 0x1c9e20384db11ed)) (q (w 0x292a42fc0e70215 0x37421148bf84ee 0x17443128460924b 0x268e3c287d50ba3) (w 0xb2a4f4c3950849 0x13d250ac0eb0556 0x112c3d34a4584da 0x112437a4a8788a2))))))))) (q (q (q (q (q (q (q (q (w 0x1e52543ca870dce 0x13e42504a8d898a 0x2b0e27c854e954f 0x3bc57cc45d0845) (w 0x2cfe07a863a966f 0x144a35dc6bb0909 0x62c52c46638cc6 0xa8c515836c94b3)) (q (w 0x114c29e4a2b8686 0x11542114b438a4a 0x2a3c29f445581c2 0x1816302839c951f) (w 0x2d1e33385fd06d9 0x2d2e20b8411077d 0x4325a6c55313e1 0x11ca5a9c0e102ee))) (q (q (w 0x15825aac4770786 0x44c00245618226 0x15960898564800b 0x24522b7c1130add) (w 0x44c2b649158226 0x173608985cc8adb 0x17222e7c1130b9d 0x44c2b545c98226)) (q (w 0x171608985c48ad7 0x216a117c113045d 0x44c147485b8226 0x28260898a08851f) (w 0x276a4f3c11313cd 0x44c52a49db8226 0x176e08985da94ab 0x2cb258fc113163d)))) (q (q (q (w 0xd2457a41138226 0x24fc0bf88fc95eb 0x7ba596c34908a2 0x18825adc56d0b76) (w 0x18860d785e98bd2 0x55c0ac802f0add 0x6bc069812f0196 0xf741dc85cb0c3e)) (q (w 0x133c239847716aa 0x17ec41f85f30b52 0x6be2b685cc805f 0xbc3fd8b190ee9) (w 0x222c596836f0be6 0xd242a1817f0fde 0x286c339402f88a2 0x5fc1a4802f07bb))) (q (q (w 0x18c2b0857c805f 0x7142b685b29117 0x19ac5a788709437 0x1ebc1df4b199526) (w 0x2d3e2b783b8965b 0xdbc1ba8339051d 0x28960c48a2496bb 0x5225afc1bf0569)) (q (w 0x24825b0c25f04ba 0xb844cc4921836e 0x172c30f843c96c7 0xacc00c8a1a8b97) (w 0x1594079461f8562 0x8c411d833281e7 0x286e16f82ba8477 0x2d9622384431245))))) (q (q (q (q (w 0x153a5b3c2e705ad 0x39c1644b6986aa 0xfc1d34b6b8546 0x2db61c884a0807f) (w 0x2dbe24e804b0935 0x17fc1ce4b7189ae 0x79c47345ff9246 0x2dd628f880896e7)) (q (w 0x216a3c8c3810f21 0x12c439e4b7789be 0x1e463c887ba96f3 0x15bc3024b7b895e) (w 0x14ae28f852a8c0b 0x124a5bec1b90925 0x135411b81d983b2 0x2dfe0758422846f))) (q (q (w 0x1124077817f1471 0x63c0738a389703 0xb8415f4a398892 0x2e1626b89d29707) (w 0x179c40f893f058d 0x2a125c3c6570c9a 0x10825c4c64d0ff6 0x3dc16d4b8b8ff6)) (q (w 0x2e3e3fd87e2971b 0x88a5c8c84506d9 0x1eea5c9c077039a 0xb725cac2370956) (w 0x2e6619b8b9781b2 0x17225cdc18f06e5 0x13542494b9d8b62 0x2e7e25887c489ab)))) (q (q (q (w 0x135c24e8b710409 0x227c5b5423d847a 0x1cf411e8b9e913f 0x2e7e28f852c96e3) (w 0xbc41778b950e79 0x1ebc10a87c50a36 0x2e5626b85150aae 0x39c54dca9b0845)) (q (w 0xb9c5bc4ba18892 0x8543e28ba10ed6 0x1ac42a887d709ae 0x14542ab87af172a) (w 0x187a358c7a10a36 0x2dcc15982c90186 0x24344c281ed0546 0x179c28f831911de))) (q (q (w 0x19b440086730af2 0x23ba0f6c34316ea 0x2e1424e876b03c2 0x12943e247a189ae) (w 0x243626b8a5d0f5f 0x2dea54dc4491535 0x135c52e87c5121a 0xbb411e87ae921b)) (q (w 0x1f1211ec51b05c6 0x1dac3d087af83da 0x1cf433382e70bce 0x1d5418c84bd130a) (w 0x147c28d877f047a 0x1ac43e9890d0fae 0xb8c1768b70847b 0x12743d7473d8a36)))))) (q (q (q (q (q (w 0x8dc17382130ed6 0x1eec26a873d0eaa 0x146c48687d7047a 0x1dfc26b86b10fa6) (w 0x8f60dc82b8846f 0x2e3226aca2306e9 0x250c1ba44d7866e 0x1cf640a84228d63)) (q (w 0x1dae1a1875581ce 0x26123bfc1bf0561 0x21ec1b647a1968e 0x32452a47af96ea) (w 0x1f164ed85c88f77 0xac23e9c30b0565 0x116449147d7854a 0x1064241481588a6))) (q (q (w 0x17240f28914921b 0x11dc21789dc9287 0x3942b74a2388e6 0xc4c2964a5581ba) (w 0xffc42d4b478a46 0x2dd616f82d696e3 0xdb25bcc51f12e1 0x11da5bdc31d0526)) (q (w 0x13143c84b8593ba 0x63c58847918972 0x170621c85c09623 0x16da5c6c02d1509) (w 0x17325cac1ef0b8a 0x1f3a5d1c347067a 0xb3211bc2370f22 0x162c06a479183c2)))) (q (q (q (w 0x1dc08a47cf8b92 0x2e9e0778422974b 0x3c448a4ba98896 0x2eb619c85c89757) (w 0x2ebe2b0858901a9 0xdb4473820d0561 0x2ec62fe85e70af2 0x11c2200c40110b5)) (q (w 0x77c1104bb3880e 0x2d362338b4c976b 0x26a4099c13306d9 0x10c13d8206976f) (w 0x2aec1ae8bb982e2 0x2aec35c4bbb832e 0x2eea5dec6c30dae 0xf8451d4bbb88ce))) (q (q (w 0x122a5dfc4590842 0x148c2964bc1833a 0x1d345a6875a9787 0x2f163a286df0eb2) (w 0x2f1e18a81c10571 0x21da5e4c9b10dd1 0x2f243b14bcb85c2 0x2f3617082d89793)) (q (w 0x19125e1c3111785 0xae2268c4d309a2 0xee2322c1bb062a 0x150c2a083e10a4a) (w 0x2f3e279854287c3 0x1f5a5e8c0a10099 0xd142e447d78626 0x10c1034bd38676))))) (q (q (q (q (w 0x2f5e0cd86b897ab 0xb52556c0211559 0x21c09d4bd9836e 0x2f265e486a8810f) (w 0x277a5edc4f90e11 0x4d41b749df81d6 0x8dc11f41398272 0x192e11b864a847f)) (q (w 0xc92194c2370651 0x8dc1f94325846e 0x21b611b886c87e7 0x235a1aac23706a9) (w 0x8dc4d748d7846e 0xd8e11b8362935f 0xefa4d0c2371341 0x8dc38e43bf846e))) (q (q (w 0x290e11b8a428e3b 0x2c92594c2371651 0x8dc1834b25846e 0x2c8611b8b20860f) (w 0x2da25a5c2371695 0x8dc4904b69846e 0x6ac06180f2846f 0x1d345e487b481e7)) (q (w 0x2f2607d82da9243 0x1b0c35c89b10dad 0x2f7e19f85cc97bb 0x14dc1ea8b6109d1) (w 0xed423043d58292 0xd7c11f43b38766 0x2ac5958170876b 0x143415840ab81ea)))) (q (q (q (w 0x187c121836c88c3 0xc542e64b2b8562 0x68419a4be1861a 0x2f8e230852e866b) (w 0xafa5f2c18b0ced 0xd7c5504be7836a 0x2fa61af854c9543 0x18a2561c35f1585)) (q (w 0x24c3144beb8012 0x5240a28127047e 0x2a844d74beb97d6 0x220c5eb86ca9543) (w 0x64c0cc86769107 0x1ae40cf867897af 0xc9442e4bd797ae 0x2f3242ec35b06aa))) (q (q (w 0xa6c05b4bed83ee 0x50c0a481610652 0x29405b4bef8112 0x2fce028810c97e3) (w 0x2faa430c0f910c1 0x8fa5f5c7010652 0x5140468bf5824e 0x7120a2c3290292)) (q (w 0x2d3436e4bf78b5e 0x286a5fcc7410e5a 0xd4c11f4bfb839e 0x2a40264bfd86b2) (w 0xa6c1944bff83e6 0x105404780c10292 0x14e612a85389803 0x2cb2601c8d70a69))))))) (q (q (q (q (q (q (w 0x7041584c0588d2 0xcfc4734c07862a 0x26a227ac4f5148a 0x8fa522c33f051a) (w 0x7ba4c7c329131e 0x28544ef8c0984d6 0x303641e86349817 0x2f22607c1f905a9)) (q (w 0x1ac5384bc983ee 0x304607d863a94e3 0x21e2609c4f30a7d 0x25e44e9487986b2) (w 0x7ec5f54c15907a 0x140c1b64beb83ea 0x24b45d18c178a7e 0x306628f83190a5a))) (q (q (w 0x24665fe8919047d 0x2a7a134c26906d9 0x20f424e897906b2 0x306e0358612953f) (w 0x46260ec1a10e21 0x21c260fc0f70336 0x2d1424f4c2181f6 0x308e4bc849c968b)) (q (w 0x1232612c0e50ad9 0x72c49e4c278326 0x30ae07a88709853 0x9e613d827902e1) (w 0x30b620884170cc1 0x422589cb13047d 0x11943304c2f81ce 0x30ce03588709863)))) (q (q (q (w 0x27d261ac2990d1d 0x235c55a49f580ce 0x2ad6111822704e6 0x30de24983d109d5) (w 0x190a161c3250585 0x13b424e46438bfa 0x73c4428ab49873 0x27d614e89f4956b)) (q (w 0x111c1ff83990ad1 0x2dde26e8b769877 0x43261ec59d16a5 0x24e602f82991272) (w 0x153a61fc28d06e5 0x62c49c4c4189fa 0x1c2627b87089273 0x1982621c4630cc1))) (q (q (w 0xd1c1344c4588d2 0x311e27684a084d3 0x882624c4f7074d 0x2caa4d2c1cb134a) (w 0x2d9a625c5fd0af2 0x3d43144b6797fa 0x313e07a8622989b 0x210623c884106e9)) (q (w 0x822628c9290211 0x89c111820984e6 0x3156625867298a7 0x2daa62bc1e10595) (w 0x258c3f14c598bce 0x2b145e947e3880e 0x17c14c86b092c7 0xd6416e4ac58316))))) (q (q (q (q (w 0x31760fc8c1518b7 0x422532c39114c9 0x119c5704c5f82ee 0x31862dc8b6495c3) (w 0x318e0da81b7043d 0x31961cd8399169d 0x311a633c9791079 0x64455b4c478722)) (q (w 0xa7414d823e956f 0x6444218ab698d3 0x2e740e24c6b8816 0x31b61498374973b) (w 0x13b43e389d30ed9 0x14945a18971108e 0xce419f81ae908f 0x1ec44bf879292e3))) (q (q (w 0x2f7e19c8bde92ff 0x31be27c835f0a91 0x2672638c3291099 0x5415c499d8532) (w 0x31d60c8891298e7 0x1f43808bef1899 0x317e0708c5e98ef 0x127a63cc3290a69)) (q (w 0xe444834c7b873e 0x241e24e849b03c2 0x13ec1fa83f711d5 0xa0c235849e91d7) (w 0x11ae280827d0502 0xfd62a483f50a95 0x2d02235c8eb08d5 0x63448987e9031a)))) (q (q (q (w 0x31f62bc82b89683 0x1ef2054c0a9047d 0x1b44384c7f8976 0x320e023849e9903) (w 0x1cd4642c4c10f51 0x29ae2638a6a990f 0x1afa644c4c70e61 0x131c3a14c8b898e)) (q (w 0x323e25c87a8991b 0x1272442c0831109 0x13043554c9189f2 0x3256263869c9927) (w 0x1ce264bc4c70e55 0x9dc59e4c99898e 0x308e611849e9937 0x2e264ec39f0941))) (q (q (w 0x12b43db4c9f814e 0x8fc11b8c909943 0x320603c8c80846f 0x8fa648c93f0569) (w 0x21ec49f4ca38612 0x329e0c086ca994b 0xed2654c1e1188d 0xe54469435786ae)) (q (w 0x2c9427c8328876b 0x28465fe8a1091a7 0x327a592c4f91649 0x292c11f8501011a) (w 0x2ff416b4c9f832a 0x78c2b68be09957 0x269e17489a6995b 0x14dc2728bfd1945)))))) (q (q (q (q (q (w 0x32be27185329947 0xd82658c469077d 0x8543564235846a 0x8521b0c4ed09de) (w 0x173c5c24cb388d6 0x63c56a8374970b 0x32de02a810c996b 0x32e60c78061144d)) (q (w 0x31be29a8c6f0651 0x2fa4dac3cd1369 0x26d42994cbb8346 0x32f62038cb8936b) (w 0x24f262dc1ff18b5 0x2f8229cc4e50a72 0x2c9c2c9493d851a 0x330627c8b3c997f))) (q (q (w 0xca429b84e30cc1 0x257a661c7211982 0x210c1ba495f89ee 0x31e2663c191198b) (w 0x23f229cc5391422 0x24fc1594a11994a 0x17cc2fa881f10de 0x2e441594ca586da)) (q (w 0x127a664c2a30686 0x8c04d4ccb874a 0x218617288608137 0x3132448c2df1121) (w 0xbac5c94c4d81ee 0xcd617583349727 0x2c4a302c3770c09 0xddc2ff4b13864a)))) (q (q (q (w 0x217616f885c8bff 0x2dda475c4f711d5 0xddc6324b77899a 0x33365f3836298cb) (w 0x302a58cc2e51631 0x2046004c0b8006 0xf861bb83e09803 0x31da5f5c1f917d5)) (q (w 0x245f74c77832a 0x27d60ca89f497df 0x31da1f0ca0b07c1 0xca46514c7781ee) (w 0x2fbe0ca8bee9947 0x333e2a58bdb1651 0xefa668c06110bd 0xb9c3504cd38822))) (q (q (w 0x11ac24e4cd585e2 0x2c1c47780d903c2 0x7e454f446b8a76 0x5c40568660953f) (w 0xd6429b84e31862 0xc5c36981971946 0xf22056c7210616 0xfb42804085810a)) (q (w 0x1345ff83b10942 0x18121e4c3a303f6 0xfe25ffc4f109de 0x330a1fcc46909ee) (w 0x6040844cc3955e 0x207c4378c9099af 0x1a3a648c5f30bea 0x1aec3304cd982f6))))) (q (q (q (q (w 0x25fe3d8855312fe 0x1a52508ca1106dd 0xdca66dc189031e 0xa3c10841338266) (w 0x39416e856d03c2 0x3102147c0d9020a 0x2972620c46906be 0x13ec3434cdd89ee)) (q (w 0x13cc50f468793de 0x65c618848689e7 0x2e6c59385f299bf 0x194c5c6810c99c3) (w 0x17cc2fb8ce38ff6 0x339e440879699cb 0x173a274c4e91641 0xaf2674c293051a))) (q (q (w 0x179c5834ceb91ae 0x1b7426086ea99db 0x1cd425a87aa99df 0x1a7425a86ac99e3) (w 0x324e649869c99e7 0x1b7267ac4c70e69 0x13146444cf7898e 0x33ee26386f899f3)) (q (w 0x23845c38ca90a85 0x193440f87fb0892 0x32a6263872c970f 0x1f2a57dc40d15f5) (w 0x1eaa67ec7c1094e 0x2624470484f909e 0x3ec3114cff8ff6 0x144c50281089a03)))) (q (q (q (w 0x328625c8ca0940b 0xb52681c4b90d99 0x1c4a682c1f906aa 0xa0460a4d078972) (w 0x33066608ca29a13 0x8ae115830d0c3d 0x203a685c4ad0f19 0x1e4a686cc5f01c2)) (q (w 0x278c39f4d0f8a2a 0x422689c5151a23 0x345e06c8d15901e 0xad2648cc911735) (w 0x314615380dd18a2 0x2e8c5f0887f0c89 0x3144648856d068e 0x16402a8449031e))) (q (q (w 0x2e8c27985cc90ff 0x314606e8d1489e7 0x2e8c279830d1949 0x16443f81bb0ada) (w 0x1124628829700aa 0x65437f487f831e 0xc5c37585370d9a 0x17ec1ba88c90616)) (q (w 0x13ca652c2970b36 0x43a279c30d062a 0x2d043458ca510fe 0x112425e87790f72) (w 0x183a5a0c18f1462 0x329653e82dd0406 0x324419b83490dba 0x21cc3a1800f002a)))))))) (q (q (q (q (q (q (q (w 0xb43f981089923 0x32442b647f381ca 0x1cec397818f09e6 0x1282648c8730e86) (w 0xb3c30c8c9f1672 0x316c652866f06a6 0x24fe4398743127e 0x20fc4708b5507c1)) (q (w 0x174c2ec87fb103e 0x1d0c439893f0e0a 0x343436e8a7d001e 0x173c33f856d001e) (w 0xa3414c836517c2 0xc5418b86bf1922 0x314439d872f061a 0x63c43987f3009e))) (q (q (w 0xae40e185da87c3 0x2d0c42d493f978e 0xdd41ff85050526 0x20fc2fa8b5508ee) (w 0x174c2ec886f103e 0x284419e8347127e 0x1cbc0c787f307c2 0xf8643987430e76)) (q (w 0x14163008b330841 0x108a279c93d09e5 0x2842282c50501ca 0x11dc28284f31746) (w 0x21bc3fd8637178e 0x43c2ca85930b3a 0x1cdc3a1887307c2 0x154428d8b410e76)))) (q (q (q (w 0x34441d4818f092a 0x17cc5ff8b8a87c3 0x11240c78b9b143e 0x1cac25e874e8fe7) (w 0x2d021f0cd1307c2 0x1c8437c86fd0aa2 0x1e2a1f0cd1307c2 0x24fe22484bd197a)) (q (w 0x110422589f10dd5 0x12f43c584071972 0x2ce42a889e29673 0x1cc249fc93f1462) (w 0x2d0639b8b398976 0x1ea21f0c3e1127e 0x343a49fc7bd15ae 0x24fa5c5c7890aae))) (q (q (w 0x2b5c39a493f897a 0xf8449f8bff8e7e 0x32462a88c6e87c3 0xf8464fc8c70d39) (w 0xf84516872c87c3 0x19145a18b8487c3 0x1674437881f0c6e 0xcf41a385950b26)) (q (w 0x112443f8a1f021e 0x239243fc297031e 0x27c415c8cb10372 0x3842fa86e510de) (w 0x154456a894506ea 0x1dcc3c7887f0f2e 0xe0414b84c90ebe 0x21fe0c7821509da))))) (q (q (q (q (w 0x21fc1c084c91715 0x13243c9487f87c2 0x32ac1c68c20945b 0xe045164b858e42) (w 0x21fe1f0887f1963 0xd1c2b68be10565 0x150c072805b0a1a 0x207c084810f0a7a)) (q (w 0x18dc315859d0af2 0x1d0c439847718a2 0xd1e0c7873b0e5e 0x14f629984e3077d) (w 0x101c1a38cdd0aa2 0xe0410a873109da 0xf8443f873f17fe 0x1cac1c085dc868f))) (q (q (w 0x23421a3c3e1068e 0x21fe34e85dd8702 0x2f421a3c3e1068e 0xe8c07d806980d2) (w 0x1fa45ac43e18406 0x38450247e998be 0x2036406853291a3 0x42436e80d91956)) (q (w 0x144c32b859d18be 0xbe426386f90e5a 0xd1a5ffc3470a22 0x63c5ff4cb9898e) (w 0x32f60db82d897ff 0x1572687c35d0ab9 0x344623685111072 0x3442689c33705ad)))) (q (q (q (w 0x195c2ce810901b2 0xbe465c86dd0a26 0xd1c28888d117fe 0x19ee33d847697ff) (w 0x2ffe1a38bff1951 0x1a2688c37711c1 0x2ffa034c2030746 0x32541a34bff831e)) (q (w 0x10645e04bff97fe 0xdbc49e83729783 0xe04535493d9746 0x15b402d87311a33) (w 0x2fe41208743127a 0x1cec36e87351956 0x167408784c70e5e 0x14a428986570bfa))) (q (q (w 0x39406e80e117fe 0x144417c80d9197a 0x2e8c4804bf9868e 0x167408780590ada) (w 0x32ac32b82410bfa 0x1d1c36f8bc50a26 0x32f45fc872b0ea6 0x36407080dd01ca)) (q (w 0x144417c8bff0a52 0x16740848ca9068e 0x24061a385130cae 0x1ba43c483831821) (w 0x2fe665e8caa978b 0x25d268dc3df0c09 0x32ae37c8cab0662 0x58468ecb4b0171)))))) (q (q (q (q (q (w 0x42c044804f0286 0x1afc65580d914fa 0x62c0c086dd0cfe 0x2ffc65c873518be) (w 0xbe428986570b3a 0x24040b983470a22 0x5c2480c3471952 0x24cc31d4a7d814e)) (q (w 0xd1c4808c9497ff 0x2406580836e868f 0x1bc4655cd0f05b9 0x14d40fc80d901c2) (w 0x343e0fc82dc9973 0x277268fcb350fb5 0x29e40ab85cf085a 0x1bc4146844b0fd2))) (q (q (w 0xc541868d1f06ba 0x1f3419b8a1d1736 0x164c3fd85a90f02 0x167431b859b0bf6) (w 0x2fba0abc18f0212 0x101c34787930102 0x65461a442d8816 0x328c27686ff0a16)) (q (w 0x11dc2208ac30a9e 0x308426c8721085a 0x17be11785ee885b 0xa9437fc243051a) (w 0xacc15c8945143a 0x52c21686d3062e 0x18dc2cc863f0f9a 0x14ec0c781090b3a)))) (q (q (q (w 0x1fe41c8883c885b 0x157429b842d0de2 0x164c3fd81571a1e 0x26cc0c78cb90212) (w 0x1f6a0abc3470a6a 0xb7455d83371422 0x10b668686f11a2e 0x28723f4c275047d)) (q (w 0x2aec06c89450dfe 0x112422587db0de2 0x7e4159842d054a 0x26cc0c787cd0572) (w 0x55e1a381570616 0x36429a830b1201 0x1bfe0fc818f0212 0x882480c1f91955))) (q (q (w 0x240212cc25904a6 0x317c08486f101b2 0x17d437f89b3031e 0x55c2ec886f0b36) (w 0x26cc3d84157868e 0x1d5a0abc34702ae 0x55e1a381571366 0x1bfe224883b08ed)) (q (w 0x15b449e84f318d9 0x289c31b805b0bfa 0x24060c7840708ee 0x18a261ac4bb0ec9) (w 0xefa636c1fb0706 0xec41cf8cab86f6 0xfec34180811973 0x18a2489c4771226))))) (q (q (q (q (w 0x1d74279856d001e 0x2b3415c44f38ed2 0x13c1e484f306ea 0x17f42ce8579021e) (w 0x1d7c63689130c6e 0x38407286e11202 0x31443b4875d01b2 0x34543b88449031e)) (q (w 0x14542a887710892 0x1db43a28763031e 0x145a0abc34702ae 0x2ff416e44f38aae) (w 0x14d4299825d0a2f 0x2406279872103f2 0x244e27981f90859 0x2b360ce8b4d153d))) (q (q (w 0xca4047829b147d 0x105c48981810da6 0x67456684411862 0x14d41858ac50d1e) (w 0x1bc406c8900947f 0x3082566c4f301c2 0x13cc4808c518706 0x13cc3908a3e9203)) (q (w 0x2d5e0fc8b56947f 0x1e4c51f8c6d81f6 0x240627987571202 0xcdc2a584410859) (w 0xc2c57a8a1d0fb6 0x5dc2cd85fb0a6a 0x2404378442d98be 0x1d5c0fc8acd085a)))) (q (q (q (w 0x3ec2ba442d89e6 0x13cc6288c5c9203 0x2b360038b56947f 0x31fa5dac2311769) (w 0x13cc3c98757015a 0x21c44fa8516815b 0x145e39081f9159a 0x6044898441153d)) (q (w 0x1a3c0ce85170da6 0x1e4c06c80ad158a 0x13cc3ab8553147e 0x2b663680ac9227) (w 0x1b4c0c08b011439 0x2b1434781f90a2e 0x2b463684f30f26 0x2b62a98a3f1226))) (q (q (w 0x343211dc23b1829 0x1f6c05686f108ba 0x2b6279842d0aa6 0x55c0568ad70ed9) (w 0x2e641b740ad868e 0x294a0abc18119ae 0x10b61ba810f050e 0x3042279c0d91409)) (q (w 0xa6c62d822100e6 0x1b2c37486890652 0x10b40c7818b0e1e 0xc2c15c81b902ae) (w 0x16742bc8c5f0a6a 0x7e428986570bfa 0x244e1498ba28a2f 0x1fec1ba836f0a0a))))))) (q (q (q (q (q (q (w 0x144c32b864d0bfa 0x112442b8477080e 0x2aea42bc18f092a 0x215c3ad8a3f89e6) (w 0x234436f85350616 0x145c3a9874d031e 0x8f4216451783f2 0x55e18b8156885b)) (q (w 0x1b6c1aa82590a6d 0x9660fc8abb05ba 0x13c12c830b0859 0x63c084810f01b2) (w 0x13c12c442d83f2 0x966084810f01b2 0x1ba442bc1f91575 0x30440398bee94a7))) (q (q (w 0x9640c5868914a6 0x2a9a12cc6cb0dd2 0x9641948ac314ca 0x10b438786e90d96) (w 0x15e43fd8c5f02ae 0x195c32685fd0b3a 0x1b7a12cc1f90a26 0x1d340c788d1147e)) (q (w 0x7e4288855d04b2 0x9661a380ad0a2e 0x10b627c829b130d 0x128228bcc670939) (w 0x8e428b48d1917e 0x34244e9451783f2 0x294e25c86ea947f 0xfc40248575074d)))) (q (q (q (w 0xb7428b883d13a6 0x234a532c1f9147e 0x14cc35c86db04ba 0x29944268553169a) (w 0x17f42ce8c5f02ae 0x14ce0fc85130cae 0x1a02469cc5b0651 0x190402786c117de)) (q (w 0x3ec0858cd70316 0x3172279c0d909e6 0x195c2ce84f3169a 0x317a279c5330a26) (w 0x14cc27986df157a 0x31c44068b2489e7 0x13cc05645338aa6 0x173212cc259068e))) (q (q (w 0xdd2187c30f0636 0xe3a18dc36f1226 0x2bec65544f38796 0x154c2338cce9227) (w 0xc6c1148be094cb 0xc6e2b68229927a 0x18a249ec9910791 0xe34262875f15de)) (q (w 0xd1c0568259138a 0x966262875e815b 0x3249ec0fb1279 0x20f41d18aa7871a) (w 0x1a6c26286a510ea 0x2b361a380ad0d42 0xaca57dc1f919fd 0x26cc3594b99854a))))) (q (q (q (q (w 0xd1c05686a1159a 0x13b45b68b88815b 0x39c40f8a8f0a26 0xd1e07387fd0f22) (w 0x317c3a68a650dbd 0x1e4637e80e7152e 0x2a8a547c75b157a 0x2b361a18abd868e)) (q (w 0x217c0f0804f0445 0x195c2f3859d0596 0xa8c42a81b90a26 0xbdc5668a8f01ce) (w 0x2a3e0568511058a 0x7bc2db84d10b89 0x9ac5c6824905fa 0x2dac165885f15ce))) (q (q (w 0x179c2ce85790ff6 0x215428986570c9a 0x83c124c0e70546 0x83e07382a310aa) (w 0x1d6c20c8b1b1025 0x5cc54b87910e9a 0x1d2434080e70212 0x83c3958cd100ba)) (q (w 0x19342f3859d10be 0x125454785130cae 0x7ec438405d815a 0xc2c0dc89330446) (w 0x2b5c0b982b3056a 0x2b5c17b868f0da6 0x2c1c66b85df10de 0x13c151805d058a)))) (q (q (q (w 0x2b407381090216 0x2b4073810b00be 0x164c3fe8b06841f 0x2b4073820f05fb) (w 0x88414d8c22841f 0x24cc31d81fb0f23 0xacc15a830b0372 0x177c34486cb10de)) (q (w 0xa8c5838a9719ae 0x5cc085804f0a76 0x17c42fc0e70212 0x83c17e80e70216) (w 0x1f6a107c0ad01ce 0xbf639086f114ca 0x2c6e62f8a8f95ae 0x164c3fe867d151d))) (q (q (w 0x1ed258dc2a31636 0x1ec438786e91922 0x317c66b8a970d96 0x8f410f4b6d81ce) (w 0x142a11ec28706ca 0x13b411e837513aa 0x101c23b84410a9e 0xbdc3d887db031e)) (q (w 0x18fc2ca886f058a 0x18dc2cd85fb0b32 0x7845b583370b3a 0x2db42c987fd0596) (w 0x39c02e820f1636 0x107a11ec0ad0546 0xeaa3e9c7b50fa6 0x16e420181ef072e)))))) (q (q (q (q (q (w 0x110c22385c910b6 0xae412183748757 0xeac21149d5862a 0x17242dc81ef171a) (w 0xeae07382c50eba 0x1f54565844111e9 0x12540c789d50756 0xcdc15180e70596)) (q (w 0x1f4c5b5833f0672 0x17ec31b823d0546 0x21bc3fe87fb0c0e 0x164c2cc859b0b3a) (w 0x2c6c1058b6d0b2a 0x83e056805d041e 0x1064241837b1861 0x2b5c37887930d1e))) (q (q (w 0x317c107805d10be 0x39c084818b02e6 0x2c6c5b6420f815a 0x83e056805d041e) (w 0x7bc11ec0371509 0x275442fc5c90b72 0x12543e687b1031e 0x1fec2ca886f0416)) (q (w 0xcfc19c859b0bf6 0x2c6c15182cb16d6 0x83c2c987fd160e 0x23d6056805d01ce) (w 0xa8c16587d510bd 0xcfc19c80e7160e 0x2cec565485f96d6 0x1f4c0c789d510be)))) (q (q (q (w 0x2c1c19b8b1b11ea 0x1ff43fd85fb16d6 0x16542c9859b10de 0x1740738495041e) (w 0x83e05682a30416 0x5ba3e9c449164d 0xfac1f4828517ea 0xd040bb889e90bf)) (q (w 0x2b2e41b875a91eb 0x1d3454b85930fa6 0x39c107875715ae 0x1ef2107c05d015a) (w 0x33443c9838116be 0x177c2f2886f0b36 0xbf258dc73f0546 0x2c6c1518b070cfa))) (q (q (w 0x27742854b1b81ce 0x1d74223844309ea 0x109a27ac63d058a 0x132427a84771666) (w 0xa5c1ba87e709b2 0x2f7c0f285cf0c02 0x2c1c1658339067e 0x17ec31b864516d6)) (q (w 0x21bc3fe87fb0c7e 0x164c2cc859b0b3a 0x1ec40c78a970b2a 0x12543e6873f1636) (w 0xbcc28d82a301ce 0x17410780ad058a 0x15442fd8cb489eb 0x28e454b875b0b36))))) (q (q (q (q (w 0xbcc53182970e9a 0x1743ab80e7058a 0x2b410784f50e56 0x1a941c0887480bb) (w 0x1acc27ac4c5041f 0x109a31fc05d0c7b 0x191607882cb006e 0x11241b0c3610a85)) (q (w 0x5cc6594b1b8686 0x1aa42038b3388ee 0xad40dc879096bf 0x2d7c35280810a76) (w 0x23bc34b80d903c2 0x15e441f867d160e 0x2c6c33986710bce 0xa8c1628c6b0cea))) (q (q (w 0xd0c35484490a76 0xd861a183608f23 0x2c1c0b980d91965 0x19cc2fe85e706e6) (w 0xa5c5c0869706c2 0xb141a187910d3a 0x1aa4224853b0d3e 0x174056863f15ae)) (q (w 0x2b441b86b6815b 0x121a02ec05d0c7e 0x26da056c197136a 0x2b43754361891e) (w 0x8ec36144878d9a 0xe3461088d28477 0x18fe3b686f10e42 0x20f45ab8049153d)))) (q (q (q (w 0x8ec262863e8f23 0x121e243853b0a6a 0x1174220805d019e 0x1b940cb8790953f) (w 0x26dc1c0875f0d8e 0x14ec1b08a9f1637 0x1174220805d019e 0xe346088538953f)) (q (w 0x1c3c36586e9136e 0x33c22e8a9f0ec6 0x8ec29a4a9f80ba 0x20f41c884208477) (w 0x1b8423283be96bf 0x144c32687fb16be 0x121c29a8caf0c7e 0x33c1b089b70476))) (q (q (w 0x234a1b0c05d0a76 0x1c1c372883d07de 0x8ec1b08b1b0ebe 0xe0429a853b019e) (w 0xefa11dc05d136e 0xd8641e89d307e2 0x8ec1b08ac70ed9 0x2d7a11dc9b7195e)) (q (w 0xd86289864d0ff6 0x2a7c11d87630f62 0x33c64586d28477 0x29ac05686f087df) (w 0x121e1c08cf8815b 0x1bc463c82311709 0x2b4243876d0e42 0x17422e844107de)))))))))) (q (q (q (q (q (w 0xe1c1df40ad85f2 0x3844078b528c7f 0x1841188b850de2 0x1c843c9873f18f2) (w 0x26dc1c084870eda 0x17417c80ad07de 0x41c02a831a815b 0x1ec2083c0c901a2)) (q (w 0x2b611d80ad19ea 0x11dc11484c50a09 0x1fec32b85fd031e 0x207c5058655107e) (w 0x112411dc5130c9a 0x112424a823a87df 0x186c33888468477 0x101c1ff85eb0a0a))) (q (q (w 0x18ac5aa84770452 0x1e0457d818f0be6 0x125411d876d0f9a 0x1b4a243c0ad0892) (w 0x6dc65143ef87de 0x14164db8a4119fe 0x14d406c833117f1 0x3094086480f8e2a)) (q (w 0x17cc2c981070452 0x2be2423c0c901a2 0x1fec28286f101c2 0x1e0439f818f108e) (w 0xfbc11d876d0f9a 0x121c17c80cf092a 0x15d2056c0ad00ba 0x40c18d423b927a)))) (q (q (q (w 0xc6e06480d101ca 0x8ec1f7c4c50d8d 0x14ec35e8ac70d72 0x14ec3c84487819e) (w 0x121e2208487032e 0x108a11dc5170475 0xb421345058206 0x34418d856d021a)) (q (w 0x8a43fd859d0192 0x207c50586570bfa 0x108228bc5130c9a 0x141428b437786ee) (w 0x144c32687fb06ee 0xdde29d823b090e 0x20f2243c4c50dc9 0x121c282c5750746))) (q (q (w 0xddc1b0845d0db6 0xe042d6857486c3 0x1c0417b825906ef 0x2b429d855d06c2) (w 0x31fc3c940ad80ba 0x121e1d2863e86c3 0x14141b0883d16ae 0xe5c3fa45178e42)) (q (w 0x1fec57c479180ae 0x2b428b876c8feb 0x145e68c8cf8815b 0x13a2423ca2d0e7d) (w 0xb5407d84fb12e6 0xdec16c84a30cc2 0xe042ba82030746 0x1db439086d3108e))))) (q (q (q (q (w 0x14ec05682f90a2e 0x1e22056c05d019e 0xcc45ff44e98996 0x6545e28bf900d2) (w 0xea437486cb0d12 0x234e01686048663 0x1d2249ec0cf1915 0x14ec11d8973898a)) (q (w 0x1d1464b8ac70dbe 0x32da056c0ad0eae 0x3943c8423b81ca 0x2a7e5988b5a8f23) (w 0x179c5b582cb069a 0x1d7407385130cae 0x21c258dc2a3058a 0x30a44c7866900ce))) (q (q (w 0x1c8425d87bd071a 0x2be43788c2d032e 0x1b4c58385e50c36 0x1e4c07389390d1e) (w 0x1c841bb87b10686 0x2c1c2f2861b166a 0x39c24a820b1636 0x3442638b1a86ef)) (q (w 0x7946564b1b8192 0x17cc15781070422 0x178c3fe8a2b0ac6 0x1f3439f8b07052e) (w 0x39c24a83771636 0x34406782c50eba 0x2b343ab42118192 0xb1402e82f70422)))) (w 0x6ec08940ad815a 0x211837e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(13,7674638256168252850309),(23,572010483016966175),(31,113263121064073),(46,9335092931777203462164),(52,69822882498108619129757831),(66,70620673229270291127007496945937809412),(67,386605299501656585157741767432309592686596),(77,11544002701),(79,9961669676404387733510),(84,6862963503626974257287),(85,67103020661321796974485639),(86,626472621802425019665935425561),(102,14942159953224739758086),(121,16321605477540953281576964),(126,86871620378757),(131,6490685541977482450971669496504329),(137,28317776298909169624835092882556359134184931999748),(148,12819071131),(149,87971534708876),(152,314474552636983693281715281949),(153,1441185968840482837),(156,1441203012210237461),(162,76470978287234057459966097),(171,792366256702272357632512827412),(175,1004390138615357580),(177,4612122917624860639254),(178,552174456161016907438387986568),(190,12986944728737324982289),(213,548888),(214,218259904036963),(215,262463237744553761983627837444),(216,16913375373),(217,1121500773102297223),(226,10773348923201055662084),(235,125906430894213),(236,1062975418221822120),(237,1026915284316102788),(238,1026919682362613892),(239,1026919682631049348),(245,1396172513025081391),(246,4686036001304925888565),(247,10847144907794660253702),(258,819750800968704134),(259,1035923583082487942),(260,1035927981732978822),(263,83571004473368),(264,28317776281210997159190652304382521572008489271300),(266,136905171460193),(276,14906410433264178602016),(277,6247229765882024544791083056513030),(279,1806001728584532012),(282,1144019320927797421),(283,9408879911371919401122),(285,10330568516987066195975),(286,12617964789824101752839),(287,102266259734690),(292,299612320325443395514253123604),(293,15385147558008279416877),(300,109963377582134),(308,14094753694022032130095),(311,4685720720192743718944),(312,128452426897000134244352014),(316,8191142590481790394518),(327,221510853513378783377578244692471825946850530508816388),(353,6789217066326187851933),(382,76473708716141072675176478),(384,126035017979635242799349786),(386,1135011022027194523),(387,15101206729),(388,855787295844065437),(391,1819512527667970077),(397,6490685541978257272776157523271701),(402,851279847053607069),(404,1139514621251829917),(408,42041521157974300927962859002745028624),(410,8301940156211544694937),(419,1022608292601824830011570839577),(426,1148522920622260386),(427,1148522919883980959),(432,136354744303736),(433,9371774752393350365334),(437,3209981195945246973981),(440,38388006850629059836379167),(444,66526292500535),(462,12027736546106405347334),(469,255944744668834054945442173165908674650444837786279961),(473,12913288357932668919838),(474,38387195238940657974698025),(476,15053020595190753755202),(478,194067829170208),(479,1687756),(484,628943362839408237873101602951),(490,1139536062668079261),(494,210560637960224),(496,8523301086194899755143),(498,3514653),(503,109961632751644),(505,68009604521225754697244822),(506,140754602811582),(508,77077544328550300773507217),(512,17614238560735380151424580822902341649),(526,123159329702032),(527,140204713124028),(532,3468379737511575330847),(534,631419242253923238865752285329),(546,12987079838376621506589),(550,115465402853049207104331808),(554,1540281106178498585),(557,122407650373614628820762655),(560,1387176309222187044),(565,6288118973136728911036075431354421),(579,127008962568327),(580,1153045213624926303),(582,824251651280019591),(588,16711590041),(616,27716837426),(618,3579091739246187642912),(619,6789226069127060463679),(628,1008916275814727721),(629,138554371571884),(633,125358352957572),(634,10201538584),(639,16040902799),(640,139654017433774),(642,1040442027123482786),(647,237502699683890),(651,1376377),(652,140204444491960),(661,1711437685778645084),(665,77078356093389128183595165),(668,5192923326018621546727992022245526),(670,140754468774094),(688,1751936540138848260),(690,1769950938648330244),(691,15790975927630359339028),(692,29319919505397767626555414),(693,1751958533056086060),(694,1823994134176776196),(695,1842008532686258180),(696,455617249307241882806865985671),(697,15385147558008749203476),(698,13490208902),(699,1265544484197122068),(700,3547445),(701,4611965271844411719712),(703,3252489),(704,3318029),(706,3481873),(707,3547409),(709,3252501),(711,3318037),(712,2629943),(715,139649252048969),(717,3514649),(718,3547417),(720,3318043),(721,3416349),(722,110512999006260),(723,3547421),(724,3383583),(725,232751467765222564116929134614),(726,69823878703367138647023751),(728,3252517),(730,3350821),(732,3252519),(734,188029844250711),(735,3449129),(736,12987070831177568067609),(737,544968543817842724),(738,1769972931565568044),(739,124826092160020613624643610),(740,1783483730447679532),(741,262472305979671133941301526556),(742,1819512527466643500),(743,1842030525603495980),(744,2555846082366163931527589801771038),(746,7379409246058533036055),(747,3121461),(749,51177427936563469212387987540404125700),(750,125904282263576),(752,3449143),(755,3547447),(756,12876304794493026664514),(757,14942340130748496445506),(759,311992928758686608703401328670),(760,13826097315),(766,3547457),(767,262474119257666047147497807878),(768,3318087),(769,3318109),(770,30830486416546749686530052),(771,3481929),(772,572025876649533493),(773,3318111),(774,138551954997348),(775,92367970402344),(776,125353319235684),(777,109960156446792),(778,138547458769020),(779,15302459560),(780,3449175),(781,3514711),(783,51177306242105847302383458256748167174),(784,2515281262251981717995589676318748),(785,139646970396798),(787,8993669206),(788,100064551796790),(793,62870046267194771252543621),(794,126452830863462),(796,83571877380120),(797,123154295980128),(798,16644243480),(799,1876174),(800,98965040169012),(801,3023169),(802,103374594981762691779411975),(803,79173830869008),(804,85770900635676),(805,515044718053547159299254452359),(808,3121529),(809,3449113),(812,138548934582325),(813,1026921882258309257),(815,16711606425),(816,136353267941496),(817,563017031751532604),(820,62870599741582824055120008),(821,9150409303414520447096),(829,871613155500394659892387504160),(830,1396163716932059167),(835,9372067512758952124542),(844,175925014814737),(849,563017030140674077),(856,2213825479221123907592),(861,140752589545632),(876,572017632325533727),(891,68725651120160),(893,9150490359409638965264),(895,4685909891720205828118),(898,11363649242107861958661),(900,9408979015306290381007),(902,62870599741582824055185553),(904,905316444572688534),(906,227055460081686),(908,1153045213155164305),(910,140202833862860),(911,1540278906014343187),(913,12618036865012607426579),(915,37782658542159797328248864),(926,4685896380920115945494),(938,4685896380920115945497),(942,1491011),(949,572008835561480217),(959,11363649245956354228265),(961,13422616643),(968,3468379739159299039239),(976,4612235513111425548336),(983,4686036001304657494064),(989,28317776302989068642130713966038496449290116964356),(994,2150098843603716468584700197396484),(999,2150079032935904534211003999731716),(1001,15237582615368918556697),(1003,1387177408666705956),(1007,1441184869798641695),(1008,1441184869798633501),(1009,3800466180031243804745),(1010,1540287703919812687),(1011,16980475965),(1012,860289795288826018),(1013,828761848849604741),(1014,846777897163497605),(1015,1720444885033271358),(1016,11437553330685045284895),(1017,21103462042240423482400742790119079940),(1018,1860056470931103766),(1019,11543904397),(1020,12618009843414641926169),(1021,3383639),(1022,3383607),(1023,18740379517029239962648584),(1024,3416445),(1025,3121505),(1026,37783433354953239219109920),(1027,11437260579116744564777),(1028,1720444884832018494),(1029,130304745840809),(1030,17181941933),(1031,8377269068079601316481537067958359),(1032,28412966823192977729568785),(1033,1860056471401062422),(1034,119688342092276803664707650),(1035,9150274186628532469809),(1036,15369609380),(1037,1396149973036736534),(1038,11437373172956055117855),(1039,3383679),(1040,3137917),(1041,4686035995259021262879),(1042,11363464594523139842073),(1043,140204713124076),(1044,8301863582922177691784),(1045,2892061),(1046,572025880273731639),(1047,3121473),(1048,2892087),(1049,38387453493361538668937248),(1050,833250051756556328),(1051,17114833145),(1052,1148519072331456662),(1053,194070111248406),(1054,127006882062505),(1055,3514721),(1056,3579082725449863135264),(1057,1445708813008764960),(1058,2629941),(1059,136352864993400),(1060,140754199945385),(1061,188570271088672),(1062,140204712927420),(1063,1035953273654157408),(1064,2287643989510319243286),(1065,6825997952935096811548),(1066,544965795038658580),(1067,9408879909722450550934),(1068,1855536379099480096),(1069,262470492037476332793191841836),(1070,77076068480927015890075805),(1071,284510456374389121731173684360022534103182),(1072,855784545856987271),(1073,140754468380829),(1074,716158662683459719),(1075,3579091732649252093984),(1076,6825997952930667626524),(1077,112713432350856),(1078,105015844151461),(1079,3416373),(1080,136348435513464),(1081,1144006670839177256),(1082,125354527105048),(1083,139100570427549),(1084,6789226074075533926550),(1085,3137857),(1086,4686035992507624718367),(1087,125905356914712),(1088,140204713124024),(1089,725163659088871452),(1090,905324691513958553),(1091,66524480405536),(1092,1013396238090027144),(1093,178283314408939000453610389508),(1094,1720444885033213983),(1095,572023676686557213),(1096,1040432131384615062),(1097,86870412263454),(1098,703187724824897537175839735820),(1099,101166009729078),(1100,824247802519543940),(1101,9371635123209427206198),(1102,139654890201312),(1103,26296424243129542303285273),(1104,37783433282875301464260644),(1105,37782658542159797328191513),(1106,14020097521897922011165),(1107,13489700950),(1108,1148548761762881695),(1109,1445688469291941908),(1110,905310946544763025),(1111,175925887311904),(1112,139651399876734),(1113,38388007008281438160666684),(1114,3121463),(1115,38388006873147058443141158),(1116,1121498015665127448),(1117,1396185707164614694),(1118,4685743240939793858592),(1119,139654017458353),(1120,1144041312435626110),(1121,2213848007116409012244),(1122,1400688211777126460),(1123,125354526449688),(1124,1441221706256875551),(1125,86871619936289),(1126,92369177878552),(1127,1400689311288770615),(1128,9371986435870628913318),(1129,30830486416546749686554628),(1130,136901480063140),(1131,1139514621721690274),(1132,38388006895683748747452445),(1133,37783433305411993916112928),(1134,37783433305410893599178784),(1135,1387141674270367780),(1136,1540300898059345990),(1137,1441221703438303264),(1138,139103590523044),(1139,1396149973036736550),(1140,123708951290016),(1141,72241841050081336164081814),(1142,2810167),(1143,1396185707164639270),(1144,75262642718388286111776792),(1145,1711437685778513980),(1146,3210003715043230998553),(1147,37782916796576829731733536),(1148,3579091739246321958944),(1149,2287666510258040504352),(1150,2287666510258040471572),(1151,1585320401322975264),(1152,905324141288349847),(1153,4612235516959716245536),(1154,4612235516959112167456),(1155,8781690558432116359190),(1156,139651399532585),(1157,98967321387060),(1158,1013431975439237265),(1159,136904700715105),(1160,123158724870185),(1161,123708548317343),(1162,1787965337157812228),(1163,554659404659050867546205044872),(1164,4503148070659668846165739286274198),(1165,1026930674592751688),(1166,140754199847065),(1167,62870636662092569238446216),(1168,67704494910301063121977368),(1169,14610298737421724516418),(1170,1540282755445891091),(1171,9482747975546707083364),(1172,2531609),(1173,15302459433),(1174,1711436586065240109),(1175,12349513901),(1176,109960827248721),(1177,846764701413154949),(1178,100066833014838),(1179,1121499673590669476),(1180,328796859336409105),(1181,1121500773102297238),(1182,6198808636832289595413),(1183,1139536058104152105),(1184,1040445877025054856),(1185,17613609726801645310645872814238875652),(1186,2213825479221123923988),(1187,1396163716931960863),(1188,6715326459403781218327),(1189,10330505461644010881029),(1190,10330505473189352775685),(1191,13423149142),(1192,1396146124611698710),(1193,16711606453),(1194,4686035995257209282592),(1195,16711590057),(1196,16711491737),(1197,1351814),(1198,2213825479221123923976),(1199,9408879931165477626015),(1200,10330415389651463372805),(1201,262473513798478917671705632772),(1202,92369446314012),(1203,125359358738473),(1204,15906668685),(1205,1441184868859117585),(1206,1121496374854353048),(1207,1441220603456757785),(1208,262463237929061735117369688068),(1209,109963243364404),(1210,846771848440160401),(1211,1153061707440439455),(1212,139654017376430),(1213,828754151395762311),(1214,828761847977156741),(1215,77078356169914583492591688),(1216,69520245219352135804977305),(1217,905324690909896837),(1218,1711436586065633340),(1219,71937838568131166416920721),(1220,15503507527),(1221,1040435979876753583),(1222,572023678968258582),(1223,76470978332271153312424093),(1224,15503270023),(1225,7010483411371250794591),(1226,1040432681274491015),(1227,614081131044552415654418980984),(1228,101167352111254),(1229,1445725306757038142),(1230,38387195225416114324635665),(1231,101167352037439),(1232,9408668240540165488790),(1233,628911624662493794067850821662),(1234,1031419433766404232),(1235,1121496923267915929),(1236,66524614623264),(1237,1135033560404377661),(1238,1148519072331456665),(1239,77380661294708645384437919),(1240,1148518522441425049),(1241,16711606441),(1242,140754468765905),(1243,17181941988),(1244,8486403092793753395252),(1245,139650191056927),(1246,1396163716932083743),(1247,100617462030469),(1248,125356406153268),(1249,139653278580857),(1250,125356540370998),(1251,1144039663100477561),(1252,15302459513),(1253,138553766936697),(1254,98966516506685),(1255,900819991636017215),(1256,1135032463845720185),(1257,130857387352233),(1258,11807303344999421444116),(1259,2213848007116409045024),(1260,1585320401322975257),(1261,14647012062339038109700),(1262,15053020599039849799746),(1263,1396163717401862163),(1264,1396149973036507155),(1265,16644866089),(1266,67102393472023290447011975),(1267,19949194611137382822494212),(1268,1540287703248609302),(1269,14094708658021262041135),(1270,11437229051169969717255),(1271,139651802824830),(1272,1153061707239055519),(1273,53199119357155448965939336),(1274,6383334645262242160775),(1275,1585320401323008032),(1276,208924121587772),(1277,1711437685778587708),(1278,208915598762076),(1279,208915598639163),(1280,1396146124343336982),(1281,14020966716625668907040),(1282,544953148775776276),(1283,980480551227314684194674253890),(1284,168797668150216573936684183442075429158916),(1285,210015244607582),(1286,1441221708136013856),(1287,1441220604194979871),(1288,38386863039906499495460884),(1289,9408974521052444737726),(1290,1396163716931960851),(1291,1720444884026376251),(1292,4686022485557973057568),(1293,846777347407683748),(1294,2287666498711490576404),(1295,4685968442362444513312),(1296,38388006895683750760775712),(1297,1010265462141159845005571407904),(1298,1585335794821480477),(1299,29319919473846178935898120),(1300,125354929102878),(1301,4685743240939995267094),(1302,136352864600105),(1303,126459138850857),(1304,139653278580777),(1305,936859236700397703),(1306,4612235510914549547037),(1307,1040440377788924038),(1308,4685909891718528237593),(1309,1720444885033402462),(1310,923341288442667153),(1311,1144041311764406441),(1312,1040432681274695839),(1313,828761848916754589),(1314,66524144853024),(1315,15301525545),(1316,711616023815725079),(1317,139654017458350),(1318,8412548563055132721192),(1319,1441220603456888864),(1320,1396146124410314777),(1321,125354929758238),(1322,15089828501747556081668),(1323,136353469284472),(1324,1441184869127495697),(1325,12986944721041146249247),(1326,140204444598503),(1327,1711436586065690677),(1328,110512462692517),(1329,139104932864184),(1330,9408979015306289889439),(1331,101167351931015),(1332,3579091739247999451158),(1333,15302197369),(1334,828750302635237509),(1335,905312595812098180),(1336,6789163015433742393479),(1337,828749752879423623),(1338,101165808427143),(1339,1026921882258309252),(1340,1585320400987488287),(1341,52896666541324006669254792),(1342,67103020796430335752716433),(1343,127006882062471),(1344,1035925232349929606),(1345,4612122909927339950112),(1346,1540278906014588953),(1347,139648580722783),(1348,1441205211233746973),(1349,3088695),(1350,138551887888505),(1351,9335092956514470527006),(1352,544969643463712790),(1353,828755250907390085),(1354,10330415389651731947542),(1355,1261061223655587860),(1356,905311496300576903),(1357,572010484828921878),(1358,1697874653382606856),(1359,513162758738454520807604329922920399912964),(1360,633902377326244210292368334998),(1361,3375225),(1362,12986944727638752886815),(1363,15369257094),(1364,8523224517304988532871),(1365,720660063086321797),(1366,98967322140813),(1367,140203236384969),(1368,175925417582624),(1369,68009715161149554038136982),(1370,9335083926778918805640),(1371,175928370511889),(1372,67103094659984316997820566),(1373,1148518521434792086),(1374,69820152100722944894230553),(1375,905324691513876630),(1376,1148544912465641638),(1377,1148544913472086175),(1378,328795759824764945),(1379,572023678968258585),(1380,6789163014883583901841),(1381,1139547607003021364),(1383,2287666511357552099350),(1384,125906363785385),(1385,1720444885033271351),(1386,17181941821),(1387,16980582625),(1388,17114800353),(1389,1144041313912012935),(1390,15301369897),(1391,9372022460269601341576),(1392,1153061707440185501),(1393,10330505461644010897425),(1394,14093884498192760496183),(1395,1387141674270367764),(1396,1387138925356883988),(1397,1585320401456799761),(1398,74960226931168379862589575),(1399,127007083274375),(1400,1441185969645789209),(1401,544953148775776264),(1402,1441221703773708313),(1403,1441184869798633497),(1404,1540300897387798550),(1405,124830114095224165166227543),(1406,1441221703773904944),(1407,936859236700594329),(1408,100616455241791),(1409,1013431975908991133),(1410,1396185707164614678),(1411,1396185707164639254),(1412,11437553330685045284889),(1413,1040432130579177622),(1414,103366375415977),(1415,8523224525001905701000),(1416,11806479210458009477145),(1417,77075699505508196780597405),(1418,140204713017569),(1419,101165338640517),(1420,9150409312211217621112),(1422,139654017433777),(1423,34714098371530974360876913147404806476809793323014),(1424,1139540459775082653),(1425,113263389114392),(1426,77380661335245990034505890),(1427,1860038328989442073),(1428,1153060605646979234),(1429,435612606965043339685143058709363996901382),(1430,123159128408160),(1431,1540278903933943815),(1432,1697904891965882375),(1433,479159780664439514949373153804837202935888),(1434,1540300898059345942),(1435,1540300897387995167),(1436,109962437894184),(1437,188031454339094),(1438,130857387352239),(1439,8264857501485405077600),(1440,125357748715560),(1441,1720444884026613847),(1442,127007016140934),(1443,1711436585125765173),(1444,139103590326445),(1445,15101206673),(1446,1148557008301383839),(1447,262470492037476332790507159556),(1448,15369273453),(1449,1261055726500126728),(1450,1585320401457225760),(1451,1040441477367668870),(1452,12986944727638752878617),(1453,252559716987521837668862312452),(1454,122113314174699270299787296),(1456,130303739035805),(1457,824258249356419222),(1458,119687567288493311217205314),(1459,75262384554053699334561942),(1460,9408911456361258516642),(1461,11437373172956055117849),(1463,15973802119),(1464,2150175605558518084890695901233196),(1465,11437445230550093045801),(1466,855784546662424726),(1467,37782953658532082238308398),(1468,1720444885033345118),(1469,175930249560109),(1470,15839567909),(1471,1540282755446136851),(1472,4685909891718528237599),(1473,100617461989529),(1475,113949781466451338357882935),(1476,1697904892972556313),(1477,9335174007563464998984),(1478,12617964789823162097671),(1479,1860043277261791305),(1480,169878707732528),(1481,815244452427931781),(1482,262474118076930293647676858374),(1483,104465886920727),(1484,1387141674538803220),(1485,1441205211233648665),(1486,262473513614020486333089488900),(1487,1711437685778645052),(1488,572010484828921881),(1489,1819524075560099884),(1490,6789163015433339715717),(1491,1540282755446136863),(1492,1540284404713578527),(1493,119989097627488584571437060),(1494,14610298722576773791788),(1495,19948309149407446254534660),(1496,130868507639794965915516969),(1497,1585320401457348681),(1498,564555066070058200467288162436),(1499,11806461176817106788373),(1500,569519520464782982939780833430),(1501,631418941572030865646854316182),(1502,50176177573767325092659228),(1503,14094852773214035828815),(1504,1153045213155156113),(1505,208915598770235),(1507,1387164214124453908),(1508,7010591510957722427527),(1509,1139511323186667673),(1510,824258248752439446),(1511,1720444882952634415),(1512,59847953106111429574983815),(1513,1783483730783207455),(1514,1035923583082487951),(1515,725163654659670032),(1516,104465954168995),(1517,9408979015306290380975),(1518,54709649410832983379918876),(1519,1819512527802261548),(1520,1819512527668027438),(1521,114859316620739711664037924),(1522,702640708921819161),(1523,12349513891),(1524,9445881514501053210783),(1525,626467481580236849956997275702),(1526,6752323575429251383431),(1528,53199193144132843315757192),(1529,10330320810210796642311),(1531,14315123785353289572356),(1532,828762948294140054),(1533,1031427681043259561),(1534,860288145685758111),(1536,626459624743009983883606466705),(1537,1153060604975890594),(1538,9408848406517640323168),(1539,1387164214124494893),(1540,10847144917140509089798),(1541,93702598165064096694992915),(1542,7305734904838517456998),(1543,1040435979876753577),(1544,8264965591174996852832),(1545,1720444884831682607),(1547,115464222261428490498195516),(1548,1000371018179327176932072439861),(1549,7379458821942680780872),(1550,8301940149613669589142),(1551,1013411083510341785),(1552,9150409306713055330424),(1553,139653480300710),(1555,6752269526736433258631),(1556,139103590260905),(1557,9150301217023463555192),(1558,1117016416672948344),(1559,10330568524683647590420),(1560,9150598493085333971064),(1561,9150346253018797736056),(1562,125356539977782),(1563,138553834438820),(1564,15503507567),(1565,3800466176182080241686),(1566,1950106469487812616),(1567,175926021578784),(1568,140201625510047),(1569,9408956494009484279928),(1570,9408956492908697215096),(1571,127004733988935),(1572,9408915964909829283974),(1573,71946493676245762537683182017566621702),(1574,716156463525953590),(1575,9371662145907978174590),(1577,69520023849408354581545094),(1578,63638818702590038332034387890814468102),(1579,1396207697397170198),(1580,15975272215088604815385),(1581,1040432130981879958),(1583,1261055726500126740),(1584,89162190343223924555874370),(1585,101166882300067),(1586,262474421489161483201370275844),(1588,837766848812695697),(1589,53332622688273),(1591,77380661434351569243201693),(1592,9408979012004332454045),(1593,11363464594521126412293),(1594,193520556818449),(1595,626448742861052901885496926262),(1596,1153060604506030237),(1597,127007486189734),(1598,1950091627557322772),(1599,136354743648329),(1600,1117003218775253112),(1601,127006881800327),(1602,1026943868463743017),(1603,1026943871618064480),(1604,109962438058056),(1606,139649252049017),(1607,125359358943328),(1609,1026913084218744856),(1610,92369178271768),(1611,98967321780276),(1612,126455112474726),(1613,127005875380399),(1614,1071983718800367782),(1615,125355601100824),(1616,15436906617),(1617,76473007523665454468161693),(1618,69822476669743945925820456),(1619,1008892084880678937),(1620,100066833408054),(1621,1687753),(1624,136354810757161),(1628,127007553298568),(1629,68009751991577410062631048),(1630,101167352012950),(1631,1265563178176536601),(1632,631425893117061752478521090205),(1633,5172640921552978603829538548064376),(1634,3579091732649117876256),(1635,3579091732649117876241),(1636,4685743240939995267092),(1637,127007485902983),(1638,1144015472704266390),(1641,123709085548689),(1642,1121498023382663192),(1643,1261023840260243476),(1644,1116971880478416927),(1645,85772108308513),(1646,140204444541135),(1647,633900261816902501809832304760),(1648,29319919505387871015403545),(1649,1042470337879146586326182313991),(1650,97019507005258390101475335),(1651,9335174007567760212040),(1652,224857241894961),(1653,1139511872942620834),(1654,1950128461331210262),(1655,1026913084621398046),(1656,1035951070872805472),(1657,1035920283473485848),(1658,123156577591392),(1659,92369580924958),(1660,13423149177),(1661,11275624569),(1662,1144040764491153529),(1663,15238051027666000945239),(1664,9371770235597569949822),(1665,125354795540508),(1666,77077544224957611994587298),(1667,15302156409),(1669,126457259958344),(1672,1540300898059345987),(1673,101167351906367),(1674,3468379716618840883220),(1677,30831113605845255811284996),(1678,8301755488833801126024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabe3618afb0d95 0xdde56b89b30ec5 0x1d7a2b1c7fb166a 0x6540a286690102) (w 0x11dc34183fb080e 0x11242fd883f18ea 0x1da43b186e10636 0x40c4d9875d0e02)) (q (w 0x33c157856301c2 0x9c2ba42af95ae 0x8a4203856d0ebe 0x1c043b4818f08ee) (w 0xddc22489b30eba 0x34415785f30c56 0xabe056805d0192 0x1cd21bbc9890849))) (q (q (w 0xe0449f45638992 0x2b5c39a85631716 0x158e15780ad0a22 0x210a2f1c7fb1669) (w 0x1cbc398831b080e 0x24aa49fc1030892 0x132436386e51946 0x33c67f81b703fe)) (q (w 0x207c505893f01c2 0x329249fc5e30892 0xa3a4c4c6dd0706 0xcf45d185bf0376) (w 0xa5c18d87f30bee 0x32407280d10ada 0x33fc16789891a22 0x38449f83a90a36)))) (q (q (q (w 0x1fec40f8a0b0bc6 0x1dcc083428f8892 0xfec65c87310f1e 0x43423b804f080e) (w 0x18ac2c985f3031e 0xc6a083c28f0892 0x32167c78f0ee6 0xebc24f8991036e)) (q (w 0xb3a18dccb9003e 0x11dc1fd831b080e 0x17cc31581070206 0x1744b68449051e) (w 0x41e2b182af015a 0x6540a281f506ed 0x1b2c38789390d12 0x186c59b86e9019e))) (q (q (w 0x39c1a18b070bca 0x241c1f58b2c851f 0xa3c3c4831b06f6 0xb144b682a301ce) (w 0x1740568ad7020e 0x41e08380e71536 0xefa147c9b31215 0xdec10a82af87d6)) (q (w 0x1d343a482cf8636 0x3219ec28f15ae 0xc6c1c183ad14fe 0xcf45d08744875b) (w 0x41c0568ad70e9a 0x1b2c5a686b8815b 0x131454741078dae 0x158e26287b0867b))))) (q (q (q (q (w 0xcf60568177067a 0xa4c1468057035d 0xccc1ba810d05f6 0x9742fe859d0616) (w 0x2c542a986570a6a 0x1b4436286cb0a26 0xbf2199c6d30dae 0x14cc3ed42fd898a)) (q (w 0x158c2dfc4c50e42 0x33c056833d0666 0xcf602e80c901a2 0xcf619e84c50ed9) (w 0x41e2df81070d85 0xb5c55d81f905f1 0x1ed4374835d0b7f 0x29943704107820e))) (q (q (w 0x41c38087710ec6 0x2b419e80d901c2 0x1ae2083c05d019e 0x1b2c199817714ca) (w 0x842199c6d70d7a 0x846162875d0546 0xbf219ec4c50fb5 0x13e463842fd82ee)) (q (w 0xd044bb85490db6 0xc2c17e889f066e 0x158c19e884d0aa6 0x34406780ad0666) (w 0x41c073805d0192 0xbf61c089b6820f 0x1b5c36586c70aa6 0xe0451887428667)))) (q (q (q (w 0x1dc439487970a0a 0x1c1c299433d815a 0xcf42a982fd0ebe 0xbe45f5842c867b) (w 0x1a2419886e9028a 0x1d8c0b9818b02ee 0x330464743318e1e 0x1ed43b186e90e1e)) (q (w 0x33c199833d0f62 0x10b6083805d015a 0x14164068b2518f1 0xa6434c8be1110d) (w 0x195c2fe856d1116 0xb421245338a26 0x1fec10585330ac7 0x2f4a35ec5130c9a))) (q (q (w 0x221c4d48915062a 0x1af439a829700aa 0x324068810d085a 0x195c2ce87ad0eee) (w 0x1e2419887b10a26 0x41c199833d0f6a 0x15602e80cf015a 0x384374885719e9)) (q (w 0x1d8c3da805501b2 0x41c199833d0f62 0x15602e80ad019e 0x1f6c3cb83811385) (w 0x195c4e78c588663 0x1e4c383851314ca 0xb14198855305fa 0x1cd414d82848663)))))) (q (q (q (q (q (w 0x51410884f9014a 0x62c1b386890562 0x1ba438787ad02e6 0xcfc19c833714a2) (w 0x39c16581e116d6 0x2f845ae42118546 0xcf65c6856d16b6 0xb2c19f8211021a)) (q (w 0x16742bc87fb16d6 0x195c32685fd0bce 0x1ec43d687b50a26 0x39c151875d0662) (w 0x34424a8055058a 0x33c08383330192 0x221a02ac05d015a 0x15743ed829915aa))) (q (q (w 0x27ba083c18f08da 0x4340278669081e 0x2e5c34981950f2e 0x6540a28c0106b2) (w 0x1ca40fc81070d26 0x1f6a083c18f0f2e 0xb42994211991a 0x1bd4198cb530ff2)) (q (w 0x344108820b020e 0x195c2ce87d50192 0x1314289864d0ff6 0x1f6c3c280cf0dae) (w 0x154056818f00ba 0xb2c19f833c820f 0x39c1518b6b021a 0x12540c781070ee2)))) (q (q (q (w 0x15402e80c901a2 0x179c2fe87850faa 0x19343fd86570b3a 0x41e05687db0a26) (w 0x1922108c3ff0c09 0x1b1c42b80fb0706 0x195c2ce8330867b 0xcc6289864d0ff6)) (q (w 0xcfc1b3cb8d16b5 0xa8c5b5810d0596 0x1ae419e86c301ce 0x131449e820b0662) (w 0x3240688495031e 0x16742f386c50da2 0x144c32687fb0cae 0xefa19ec0cf0da6))) (q (q (w 0x8c1c4815f12be 0x10b61ae85bf1842 0x384225883b14f1 0x1314203842d0de2) (w 0x17402a8107067a 0x2941af8284885b 0x51427c81f50536 0x13dc31f4533832a)) (q (w 0x12ec2a787bd0b7f 0x24e440883370882 0x29444188a788d7b 0x132439f85330de2) (w 0xa8c0c786bd0d1e 0x1c843b6840701ce 0x15419e842d098a 0x2722216c10700ba))))) (q (q (q (q (w 0x240442b46bd9982 0x16f460646bd8d7a 0x1af4004800b1576 0x234a2dec49503f2) (w 0x1af62118425088e 0x32424a86c5821a 0x195c2ce864d0ff6 0x3640c780d10a26)) (q (w 0x10b42de82f91072 0xcf4289864d0ff6 0xbe6083805d00aa 0x144c32687fb06ed) (w 0x84601682108b7b 0x36416e85450939 0x7e42de850503f2 0x1b6c0c783308b7b))) (q (q (w 0x82c2de87030e36 0x29e410887f88663 0x195441f864d0ff6 0x3440c7810d19ee) (w 0x144c32b859d0192 0x8440708cf68423 0x34424a82f90662 0x15419e842d0192)) (q (w 0x1b12108c10700ba 0x195c2ce8495031e 0x11da17cc64d0ff6 0x102c55b80b1013e) (w 0x14cc2c186830532 0x41408188970aca 0xbe406c80e701ca 0x161c2fe80c901a2)))) (q (q (q (w 0x1d7432a883f0cae 0x1b1204fc14b05ee 0x19343fd86570b3a 0x32a2198c18f0a26) (w 0x324068833101ce 0x144c2168495013e 0x41c02e8055067a 0x39c4a4409f8422)) (q (w 0xcc417c85128663 0x3240688211013e 0x27e216805d00aa 0x5240a3815b01f9) (w 0x13e404a82dd0652 0xe8c00686610a8a 0x7e441e8aaf093a 0x278a04ac7210a0a))) (q (q (w 0x1e4c04a873f1986 0x17419e809f085a 0x8fa04ac055020e 0xca429b830909ce) (w 0x2abc2a284f90cc2 0x1e4c3908c6f120e 0x1fe20adc2a301ce 0x186c086888b005a)) (q (w 0x33842f28593052e 0xd045288c6b164e 0xa8c0ad86f10896 0x63c04a876d01ce) (w 0xcf4216809f0f02 0x17406480d1020e 0xf64504405580aa 0x43423b8b55005a))))))) (q (q (q (q (q (q (w 0x5e43fc845516b2 0x1e1454386f501c2 0x26cc2cb40958faa 0x15439483ad0f2e) (w 0x217c20d409f815a 0x2dc44f808f066e 0xa6c33481f517c2 0x514052823104c6)) (q (w 0x17c2b68693032a 0x1f54394804f00ae 0xea43da818f0f0a 0xcfc55883aa820f) (w 0x17ec5b582cb0672 0x166c3fe87fb0c0e 0x41c08685930b32 0xa8c07387d5092a))) (q (q (w 0x41e3da818f0416 0xdec48386871495 0x2b5c08387970636 0x3444b682a301ce) (w 0x33c36b80550192 0x2b404f877100ba 0x186c41f8094820f 0x179433e40958b36)) (q (w 0xa8c08386f5012a 0x14a43da809f0ee2 0x15456b80d1015a 0x15602a883700ba) (w 0xdf404acaaf077d 0x1d6c26287491382 0x27e02a8757015a 0x15404f80ad1595)))) (q (q (q (w 0xa5c1468b5a813f 0x2c1c57e88ef01e2 0x1aca056c5e70bfa 0x108a083c09f098a) (w 0x41c107415b88a6 0x7ba083c09f0d66 0x2edc15889eb041a 0x16242db80d5062e)) (q (w 0x17f40d585610aca 0xa8c326881f0af2 0x195c2f388ef0686 0x6ac5d7420d8a26) (w 0x11141ff85ea841f 0x6241148b5508ee 0xbe60ca81448423 0x2d5423b8445140d))) (q (q (w 0x3ce07984228613 0x27c08389b31199 0x78462388e08663 0x1fec40f88bb0a86) (w 0xcf61a184490ffa 0x1a5c19e862b1665 0x112454d80d901de 0x2b5c35484070d6e)) (q (w 0x1a7c19886a10546 0xeb2198c107013e 0x3c00643ab8d36 0x844040820f0792) (w 0x17cc31586750d2e 0x36407880ef0186 0xd0c54d833d18d6 0xeac35082f30546))))) (q (q (q (q (w 0x6ac19886a50a36 0x1124357869b0d3e 0x1740838ad70d52 0x1aaa02ec09f0d6e) (w 0xa5c66243318c7e 0x20dc02e43ab880e 0x2be4449405d820e 0x6fc1c08610820f)) (q (w 0x1b720dfc60f0c26 0xa64398867f00d2 0x1a61b78175052e 0x80c16e833706da) (w 0x15e415c81bf01f2 0xc5c28986570bfa 0x36457c86b8837f 0x7e417282d9183e))) (q (q (w 0x224c3fa864c875b 0x307c289862301b2 0x2a4c58c848d05b2 0xf260d081f905ca) (w 0x2d5a216c4c90e7d 0x2c02222c2e514ce 0x6dc449836d01ee 0x183c006888f052e)) (q (w 0x19fa273c3170c46 0x33e2282c2970532 0x111421683a9088a 0x2be4374442d8752) (w 0x172222c0d901ee 0xeb4199442d885a 0xefa199c7fb0792 0x80c251804d07ee)))) (q (q (q (w 0x1b41d1837b075b 0x321e4c6c70c92 0x68408b899119f6 0x222436343c98792) (w 0xf261e48383003e 0x41e3fd81070c45 0xe0c3cb8af90dc9 0x36407c80f7020e)) (q (w 0xccc1e481078ff6 0x17421685130c9a 0x15d407c8a988667 0x1c8436987930342) (w 0xcce216805d0666 0xb7419b80690265 0xc5c27381bf0406 0x1a628986570bfa))) (q (q (w 0x2c2c03483831911 0x174289864d020e 0x1361fb804c80d3 0xdec03680f90759) (w 0x1c843c985750746 0x174216833300d2 0x11145858cf480d3 0x1ed4289864d0ff6)) (q (w 0x1a602e80690f62 0x1361d2804d0945 0x1743ab8b0b192d 0x263436f410780d2) (w 0x1d5c08380d901ee 0x1a602e80690eb6 0x41e3148ae90c91 0x4ce35c8ae90dc1)))))) (q (q (q (q (q (w 0x6fe59b888f0d85 0x224c0cd87111689 0x188c00687f1036e 0xe344e443338c52) (w 0xdec4e443ad8706 0x1ac02683bf0c7e 0x179c1d6833303f6 0x13602e85130cae)) (q (w 0x1bc4429829906d5 0x6940cd81a10d1e 0x45c03b8c328667 0x82c026876d0666) (w 0x13602e806905ea 0x26ec0df881d0ee1 0x1ac0368cf8837f 0x41c0df81331052))) (q (q (w 0x19342f385790ff6 0x832083c5130cae 0x1bd401380d30196 0x6fc44986b90dc2) (w 0x195c32685e70ff6 0x40424a8513020e 0x205c1b586f0820f 0x41c3b688710da6)) (q (w 0x46c58b819b0342 0x174034804d0232 0x7c5768640809b 0x1b7c0cd81170232) (w 0x144c32687fb166e 0x1343ad87570e8a 0x126a026c05d00d2 0xf2c1df810787d6)))) (q (q (q (w 0x11041c884830267 0x19343fd8423084a 0x8361c68360837f 0x144c39088710aea) (w 0x36407f819b037e 0xf2c15740ff80ba 0x3fc0248c82837f 0x2b2026c04d00d2)) (q (w 0xa8c57382b10032 0x179c58380eb0af2 0x12542ae8ad5015b 0x3fe3da81010356) (w 0x195a157c0f113d9 0x1ec43b1851301fe 0x1a402e804d0e9a 0x1940238116809b))) (q (q (w 0x2d841d28099093e 0xf4c29b863b165a 0xc5c36581490046 0x1ff423540478616) (w 0xdb407785f30dd2 0x197c3b183431456 0x256439a8297008e 0x1ea41c08910808f)) (q (w 0x220c18b877f00d3 0x17d43fe886f103a 0xa8c1a183730be6 0x11c0b9865f0ec6) (w 0x1ed44ac8735052e 0x1740268ad70e9a 0x1365c8877e808f 0x1b0c43480f71591))))) (q (q (q (q (w 0x3fe35f86770d72 0x1c5444980d91749 0xcce172848d101e 0xdae236855d136d) (w 0x1be436e80f70a71 0xcce32684490666 0x1a0c03e8c77022d 0x3fc199872d0dc2)) (q (w 0x12540568c750422 0x17f401781010356 0x282c32a883f0cae 0x1124289864d103e) (w 0x2b6236855d06d6 0x71207fc0d30e09 0x24a45734211802e 0x12d435f43338212))) (q (q (w 0xeb62bb810886d7 0xa8c0738183019e 0xfde0678d148793 0x1aaa216c7fb1751) (w 0x1d3a222c69d0956 0x39c199446b894a 0x12041f5854689cf 0xe94251453988c6)) (q (w 0x342a251c4fb0402 0x10342404545898a 0x160e20984808aef 0x1e322c3ccbf18bd) (w 0x181e26485bd8962 0x181c39884af0e71 0x118e23187088cef 0x2a1233ecb3b0a95)))) (q (q (q (w 0x164c25087fb0722 0x39c3ff810d03c2 0x1b3c0c186ac8d0f 0x1b4621b84788d8b) (w 0x29bc08b47018806 0x3d400647038706 0x1cf2381c3830e06 0x1c0a384c34f01de)) (q (w 0x5fc552471b8326 0x1aac38186ea8fe3 0x1c4c0b9818f02fe 0x10b431587f08fe7) (w 0x1ffe216862a8feb 0x83a406c0e70ebd 0xe04398480f96fe 0x13f45f44811898a))) (q (q (w 0x20464088a6a902f 0xd8a22ec45d0e11 0x2f7a1b1c2e101ee 0x1c261ba836f0526) (w 0x10fa368c4050da1 0x16452a443f8bd2 0x17a63fd867a80b3 0x1b0437e871b0e91)) (q (w 0xa244d4467b8dbe 0x108c01a85fe9053 0x103c1df40358842 0x11ca20ac4150bff) (w 0x184a418c4430862 0xe043cb483b80e2 0x277242bc4cb10a7 0x217e23b84730862)))))))) (q (q (q (q (q (q (q (w 0x1a14363870d0289 0xcfc61f41458e0e 0x1c362f58709061e 0x1b92434c8990235) (w 0x1a140cf8145174e 0xfec1c086c70816 0x1d7a0a2c51708ee 0x3ac5d5488395a2)) (q (w 0xc3e1878708911f 0x88244bc3390b89 0x103c4a048bb83c2 0x2336368870c881f) (w 0x15ba469c0e71529 0x2332470c0d10192 0x20c6162875d1062 0x1ab2480c6010b75))) (q (q (w 0x13143cb493d80ba 0x25261c08544927f 0xe8c006495f9942 0x20c1c183b112ef) (w 0x5124c4c9c91a0e 0x13141ff878f1062 0x19343fd86570bfa 0x195441f84770702)) (q (w 0x26241c082590a26 0x20fc28b847707f6 0x1b320a2c5130caa 0x1bac41889898e36) (w 0x272468384b90f72 0x20fc32b85fd138a 0x106a4c6c5130caa 0x64c4c749cf8796)))) (q (q (q (w 0x1b944188ac30d8e 0x1d7c262878f0e0e 0x26346148381098a 0x51422084470896) (w 0x195c32a85fd107e 0x25ca0a2c5170a26 0x257a4b9c9c10702 0x516256893d028a)) (q (w 0x1724110888f18ad 0xa1c19f83390372 0xc5c1ba836f0562 0x301c04186d701fe) (w 0x1f543e089c70e36 0x10b419e86f50e52 0x17f432685170546 0x144c32b85790bce))) (q (q (w 0x26365c3851281ff 0xa8c07f833d10a5 0x1d7a07fc5130c9a 0x3fc4e2833d8702) (w 0x257c0a2875d098a 0x3fe4b984ad127a 0x1fec16583670219 0x193419f85e70b3a)) (q (w 0x2a4406880c90cae 0x39c15182490a26 0x12b43ae87670ea2 0x82c07f8101013e) (w 0x25dc250409f8a2e 0x7d45c9822504ee 0x3fe175808319d6 0xd0436685330dd5))))) (q (q (q (q (w 0xffc670868b1062 0x18ac23b85090816 0x1ee428b8b270be6 0x22ec50a41458972) (w 0x14dc4f381c704a6 0x13c0098b8d1626 0x233454b810d0d9a 0x39c15685fd0b3a)) (q (w 0x1fec3fe88d70f72 0x144c32b8655107e 0xb02124c4b90a2e 0x23343668b13038e) (w 0x235c12485f30c56 0x110c22586eb1586 0x1ee40a28441088e 0x21d45d089c30972))) (q (q (w 0x32844e48d0701fe 0x12b435641458a2e 0xd9e4a481448493 0x1a941758c1b1569) (w 0xc9c4054831898a 0x1c1c3cb8237846e 0x124c4188ba1098a 0xd9c1c683811692)) (q (w 0x51628b8145039e 0x27141b3c4c50679 0x1d7404f81451017 0x272425c87f2813f) (w 0x1a1429986e4828b 0x19ea299c4c50e0e 0x14d418580ad098a 0xfbc299893f0aba)))) (q (q (q (w 0x5141c683811062 0x5cc105846d0a22 0x257c0bf81910312 0x2b628b809f031e) (w 0x21d41c683811061 0x63c4af80ad00ba 0x55a04fc517013e 0x1df42b540ad819e)) (q (w 0x3940e285af0ac2 0xae413382a5054e 0xdbc159810913aa 0x17f418b80cf110e) (w 0x144c32b85790b3a 0x514639810e828b 0x15e42ce8317019e 0x270a0a2c5130cae))) (q (q (w 0x7243268d0515f6 0x16b4587800d0a26 0x145c17280ff0106 0x341c4e4895f013e) (w 0x87c13a88d681ff 0x26a20abc2df1436 0x34144e186ff0a12 0x36419b8157038e)) (q (w 0xb7c448818f05aa 0x341c07f805d10ea 0x145c04f895f03f2 0x21841aa8a3e81ff) (w 0x124448800b00ba 0xfc46148381074e 0x257c07f89d3107a 0xb7204fc517013e)))))) (q (q (q (q (q (w 0x12b464c40ff81f6 0x3941cd842682af 0x335c066830e8737 0x68c486430f8302) (w 0x5160c081448a2f 0x14ce2a985390c7d 0x1d22115c2a50455 0xd1a29cc3811106)) (q (w 0x252c2b643478686 0x80c07f4561819a 0x7e416f82d481ff 0x6dc63d85f08b5b) (w 0x15d6577837b0aea 0x17c64e4895f14d6 0xb0233dc0c3041d 0x1df629b86ff8922))) (q (q (w 0x27c3f9c4c50f11 0x27c29980469063 0x27e41885f112be 0x3431f81fb1995) (w 0x14ce1758be7071a 0xcbc2f98af10d8d 0x1df41a183470616 0xab429986a50a72)) (q (w 0x124c38382370f2e 0x33e404f8c29039e 0xe04262895f0be2 0x12bc3e3409f8be2) (w 0x23ea299c793046f 0x29e229cc3170312 0xd8c37845f18ffe 0x1c841a183490eda)))) (q (q (q (w 0x21143bf43638fb6 0x1dfe0c4831706ea 0x1ea43c484c30e69 0x1d0c1a1872c8987) (w 0x149c1a585408fff 0x171418682b08a4f 0x7bc5ad85b70386 0x277c16480f1180e)) (q (w 0xa8c2f3857911ce 0x150618c8902861b 0x1d4a418c65114bd 0xd242a0483d94be) (w 0xc8c46d454182ee 0x220e0c188538872 0xb1c1548b770a59 0x1d44276849d03c2))) (q (q (w 0x14fc609845f08ae 0x1d6c28f8ad31012 0x11d222bc3410aaa 0x173c5bb89dd089e) (w 0x143429082c703c6 0x1a8c29889ff0dee 0x17cc3fe834102ea 0x17ec41f85f51002)) (q (w 0x1d3421c831f0fc2 0x1ff440f880108ae 0x1d4c3f085f30bea 0x111c3a5444f863e) (w 0x173c5bb89dd08ea 0x115e3a981010356 0x148422b833f100d 0x14bc29889ff0a1a))))) (q (q (q (q (w 0x17ec3fe8801107e 0x1bdc1ba85f30bea 0xc7c0c48439052e 0x404178872b1172) (w 0x36413c445785de 0x78402582cd040a 0x1104276849b093a 0x1ff440f8ad30a7e)) (q (w 0x1ebc1b687510be6 0x1d6c28f8343052e 0x115c3a685550336 0x22e418f844f0dbe) (w 0x6ac36087590e56 0xbbc17482f10202 0x113e0f1894284f3 0x14bc09785c7058e))) (q (q (w 0x20042f987fd0356 0x32c15881bd0376 0x17d443782a30566 0x239a163c29706da) (w 0xb1c22bc523089e 0x17cc3fe81ab0196 0xac40de81bb0566 0xdb42fa886f0546)) (q (w 0x136452f42c7852e 0x155436b84930a3e 0x6e416386cb0d9a 0xa8c02682b113f2) (w 0xdb42fa880110de 0x264a026c659052e 0x25e42a182810506 0x78424f849d09da)))) (q (q (q (w 0x1f7458388ef01b2 0x1bcc3e485550336 0x207c080804d0f66 0xdb42f987fd16e6) (w 0x13613c8659052e 0x17cc3fe881d0f49 0x2c7a141c65906da 0x2b4c07680e908be)) (q (w 0xb1e151851f160e 0xf8c22782710b91 0x24540dd8b1f0b8e 0x54c15182b1037a) (w 0x3a422b80ed02aa 0xa8c15881bb037a 0x10cc10741538ffa 0x5560d589151246))) (q (q (w 0x2740a785c70b99 0x1b2c2aa86d6813b 0x2740978158829f 0x14bc26e815302aa) (w 0x3a42b6845714be 0x16a42fc81ab01da 0xacc40085f30ffa 0xa8c15881bd0376)) (q (w 0xa5c1b685f510de 0x48c180409d82ea 0x32c1668457089e 0x6f4163814f013a) (w 0xac415989f90376 0x21bc400804d0506 0x17cc2fa87fd103e 0x4040d5829706da))))))) (q (q (q (q (q (q (w 0x13613c82a30cb2 0x199c29f850314bd 0x33242e98579103e 0x27628f82a30566) (w 0x136439b8b7d11f5 0x23cc52f8985026a 0xcc5ad41238a3e 0x207c58388ef1826)) (q (w 0x48c333865d0bce 0x7b404e80cb01a6 0x1cd42aa87430a3e 0x6ac02687410d7e) (w 0xa8c32c82f10202 0x2b6439a404d84f2 0x12f403441238ffe 0x4be1c0878880d3))) (q (q (w 0x1340918ad900d1 0x2422034c2f105d2 0xd0c25e87c10702 0xbc4026812300d2) (w 0x2ae4241404d85d2 0x8d2034c63f08ca 0x297c26c81d90462 0xcdc1b685f51002)) (q (w 0x1d9414b87710a3e 0x1a2091c72d097a 0xe3462640698336 0x1cb425e876500d2) (w 0x5d443e876080d3 0xa5c09180690dc2 0x1dbc3b185550ee2 0xbc4026872d0d86)))) (q (q (q (w 0x9e432c82ef05d2 0x1a60dc8b50809b 0x1c9a091c2970efd 0x12c102414f8872) (w 0x142a0a9c49d0936 0x12cc3ce41598c86 0x1bd43ef87708357 0x62c0bb86788377)) (q (w 0x81619183c8837b 0x8d626f84db0c3d 0x9c608680130211 0x1ff432989e10ade) (w 0x191a141c5f30bee 0x1a1203cc07f00f2 0x47c53a80791076 0x1fe40780f280f3))) (q (q (w 0x26a42898a8b1401 0xaa401581ae81e7 0xb241668271021a 0x179c4f0859d01e6) (w 0x1e820d7c5130cae 0xba163c3430a3e 0xc640174301862e 0x164c3fd89e8889f)) (q (w 0x170a22bc0cf19ae 0x1f4150445f8632 0x2c119821f18a6 0x11d611c81b7036a) (w 0x14a425e8c370e25 0x2d6a285c1b50466 0x150e01980c30032 0xdb223ac2f108e9))))) (q (q (q (q (w 0x11d437c45a98632 0x1a6c24a82c50962 0x101c2b444758e42 0x197c31445c3872a) (w 0x24005872108ea 0xbc444244758d36 0x171e0db800b168a 0x6dc28a85511845)) (q (w 0x183c28587250472 0x1c8423a87170b8e 0x11d600580090d36 0x2c00484c50c25) (w 0x6dc0058b448a17 0x184e1e385ca8b8f 0x142e28583811a0d 0x124a163c297058d))) (q (q (w 0x142c23a4643836a 0x46438882f488eb 0x13ac0da88188d37 0x171c38b46a38926) (w 0x1a8a35fc3a9095e 0x1bf2351c1b50466 0xd2c50b46fd8582 0x2428588708e23)) (q (w 0x204150450b8016 0x28e2150c22318c6 0xbb4314860f052e 0x20dc28d872905c6) (w 0x1c9e285800b0012 0x6dc0da82330541 0x17438542338472 0x88404086468543)))) (q (q (q (w 0x2c00482870532 0x2e6a3bfc1b7036a 0x1dfc37c45918b22 0x1be635f8707052e) (w 0x40415087270e15 0xc6442584248e4f 0x127c39280e70722 0x129438b82a10e16)) (q (w 0x4040db83810c22 0x18a437c8475031e 0x8cc176864105ce 0x2c28586bf0e0e) (w 0x1c9c35142338012 0x12c425e87170e26 0x2c00482330c1e 0x2b644bc423388ea))) (q (q (w 0x6dc150c49f093a 0x8e6119870f0472 0x2411c84a50c69 0xc6437e42398016) (w 0x1c4a0dac1b50616 0x1c3c56b82390d46 0x1a8c68342338466 0xa640c583748473)) (q (w 0x21c404f82388a17 0x8ce00580090466 0x189a11cc02b0215 0x8ce004800b0466) (w 0x18a6384831d17bd 0x18d61518319159d 0x1402351c2330019 0x1afe24f849b04fa)))))) (q (q (q (q (q (w 0x2aa37cc95900b9 0xc3a37ec4650336 0x872187c5fd0b3a 0x1732383c2df03ee) (w 0x2fb2385cba3179e 0x1dc313471781f2 0x3242b2472580d6 0x277c5b589e68acb)) (q (w 0x2b82393c2c50eba 0x104c1df477f8aaa 0x104e2aa86bb0916 0x2f8a3d0c19112d5) (w 0xdd23d7c86f1002 0x27ba3efc29502f6 0x2dfa3f0c411082e 0x1f2a3ffcc0b18c2))) (q (q (w 0x34045b34807894a 0x255c3ad480f8e52 0x10d423c48198fb6 0x28c40ea8a60903b) (w 0x1d6c2cb87970e86 0x940ee48199032 0x12f43a141dd8702 0xab40ee88b09077)) (q (w 0x3041f680b683bb 0x23fc3d7862c87db 0x237c494810c9097 0xc6447d487d81ce) (w 0x22c614b85a8910b 0x47a45ccc4f0231 0x22e60cd88b9003a 0x1dc44dd82a31109)))) (q (q (q (w 0x170e22585c29177 0x23360ee89590fb5 0x15a247dc4a50f81 0x188a1fec44707fa) (w 0x12bc3cb490d93ea 0x12420b83f29253 0x127c1508b450cd2 0x1ed41d484af0f96)) (q (w 0x1e5c05f848302d2 0x1f840b4c7b50702 0x146c109821b0432 0x1a4c012890d03be) (w 0x6040c587b50dae 0xfce1568173031e 0x26a486c7e10f69 0x77c48680c102d2))) (q (q (w 0x3020b4c7b5033a 0x6740b482570fc2 0x21bc2fa850b0d26 0x86c10c877111be) (w 0xab40dc82e70426 0x155c3ee83190d6e 0x146c01285150f6a 0xab402e880682d3)) (q (w 0x5a4236855b0f4e 0x20640ee88cd0a2a 0x1c220b4c7c10fb6 0x9c40648b8d0ada) (w 0x1fec0738109021a 0x17d42ec859b0ba6 0x1e143ea88df10de 0xfcc0dc87a70d6e))))) (q (q (q (q (w 0x203c3b888cd0d6e 0x7740b481d10396 0x14da0efc7db1032 0xc2c18c87dd0922) (w 0x5a640c816903be 0x3442c9888b16a5 0x10b463580270192 0x1dc44dd86230b0e)) (q (w 0x1f2c2e189b3004a 0x1e14070844b00ba 0x1adc0bb820b055a 0x14543d385570f6a) (w 0x1bd446681dd0fb6 0x6e44d988ba83bf 0x1f7437a86b702ee 0x23340ee87db03be))) (q (q (w 0x4320b4c81902d2 0x28da0eec0570066 0x91c44341df9906 0x131c0b44219849a) (w 0x95e151845e849b 0x1d6c1f9c1cf1385 0x1e9c04f87dd04ae 0x9343a181b902d2)) (q (w 0xf7c21589a2849b 0x5dc0818423084a 0x136c3ee4491831e 0x161e0b487a7013e) (w 0x161c3e0885702d1 0xd4422d84228b87 0x17142b685ed01ca 0xdd41b782670b9a)))) (q (q (q (w 0x3441e384910432 0xa9c15282b90f5e 0x1d0c0e7875b0632 0x1f542c387c10b86) (w 0x17f432781b90f0a 0x19343fd86570af2 0x1e9c04f87dd0a26 0x32321a8c24d02d2)) (q (w 0xc2c3ad8491961a 0x14341a8852d14be 0x1f74289864f1002 0x1dc40b487a7013e) (w 0xc2c2484351849a 0x117c3ad824d0ee2 0x27c3ee81b906a2 0x21e2248c1690f4e))) (q (q (w 0xb7c0e68a431a02 0x60437a86d7191a 0x1ca4248888702ee 0x6e41a8845f0eb6) (w 0x5a43d3809f0fba 0x1d0a126c24d0ee2 0x1d6c1f9824d052e 0x1f740dc835108be)) (q (w 0x9360b487a7013e 0xd463ad81cd0c45 0x14342f782190a59 0x52c1a8845f054a) (w 0x193c40081b90faa 0x1dc4430888704ce 0x195c2fe836f066e 0x1e9c04f87dd0a26))))))))) (q (q (q (q (q (q (q (q (w 0xfce12686b702d2 0x216c22d83990841 0x91c1e384330b9a 0x303c29686630f96) (w 0x20043c287d50a1a 0x144c32687fb0c9e 0xe6422f83508733 0x21841f986f5141e)) (q (w 0x1adc0dc877105ca 0xdbc1338337049a 0x221c28986570bfa 0x1e9c04f87dd063e) (w 0x2afc4e3435182d2 0xbac0e781cd189e 0xb1412b81bb0eb6 0xc7c12686b70372))) (q (q (w 0x1f7428986570bfa 0xd440b487a7013e 0x1b603686228377 0x32321a8c2570eb5) (w 0x1e5a0ddc1690376 0x1b63a184cb00da 0x74036806b0c45 0x1dc444d8b0a80db)) (q (w 0x144c3268cfd085a 0xfce45d875a8733 0x1ed460e83351132 0xe0443286f50732) (w 0xcd604f87dd0e52 0x47c24682eb07e5 0x2a1c0be43998342 0x5f637a83990f6a)))) (q (q (q (w 0x29c43b882eb06a1 0x20fc0be8193184e 0xcd43cb85130caa 0x27c3ee81b90c46) (w 0xae20bec06d0f4e 0xa9c148828b0f9e 0x117c4438579054a 0x1d6c18c85130cae)) (q (w 0x1f540be800f039a 0x93435b87dd0372 0x1b5c0b487a7013e 0xb9408a417d8376) (w 0x47a148c7711136 0x1f7412b875b05d6 0xa460128291013e 0x6e40be8693033e))) (q (q (w 0x6ec36b806d0f4e 0x5f60b4824d0d6e 0x1240f381df0f95 0x313c37a800d128e) (w 0x1ca408b889b1132 0x10020f3c7a70e86 0x2d5434c831d085e 0x1f7c50787f114f2)) (q (w 0x1ed437a8a870d26 0x1f540d08193033e 0x79a19ac7a70f0a 0x179c41f8335004a) (w 0x144c32b86550bfa 0x1b5c036817d0e86 0x93435b87dd0376 0x1b60b487a7013e))))) (q (q (q (q (w 0x5220becc8d02d1 0xa420ddc143060a 0x1bd20f3c1730372 0x6440bd87b51172) (w 0x79c10d807d0d26 0x1e9c0b4806d02fa 0x462036c24d0d6e 0x33c47e416985d2)) (q (w 0x14fa0bec2a30302 0x207c0aa8ad307c6 0x17cc00c80cb0066 0x221447e8acf0876) (w 0xa8c45e895506de 0xc7c1a1817d0a3e 0x5f625287be82ab 0x29d408f801f0019))) (q (q (w 0x12c43e441e78342 0x9362248a208437 0x12bc3a8805d0e95 0xc1625e85a48523) (w 0x17428d8335906a 0x142450f43518eae 0xe043a443999066 0xf8e25e84c90e9e)) (q (w 0xfce3a884b10e55 0x144425888350a35 0x13ac11881528803 0x256c1d3849307e2) (w 0xe2c0ef8049070a 0x25640ef80490c82 0x155c20087510cbe 0x23a41d341538a2a)))) (q (q (q (w 0x45c4c88a37075e 0x9e40d0865f12b2 0x155c20087510a36 0x1caa0a9c1530a2a) (w 0x54c3a78959097a 0x14441a8874882a7 0x9e61f9874b0eb2 0x1be43a8838108d5)) (q (w 0x1d643a482790e96 0xa421a8c90b04f3 0x1a7c13c87590202 0x1d1213cc35112b2) (w 0x11243aa42918686 0x506093814086a3 0x24521c2ca9d0a25 0x14fa1c5c05b00ae))) (q (q (w 0x1f9442d43af8686 0x1006264883487e7 0x2b8a1a7c34f1065 0x9140d7446b831a) (w 0x2ca41408546848b 0x147c429448d8a96 0x1d0417886b48923 0x152e06885648a8f)) (q (w 0x1fa22b2c4490bd1 0x2152181c30304a2 0x161e4b080d1002a 0x15aa2d2c1891469) (w 0x1c6219dc3450676 0xe8c53f45c38346 0x2cf414082dc8ba7 0x974160428183fe)))))) (q (q (q (q (q (w 0x171a12ec1d50926 0x80c55345c78702 0xd522f4c5c7093a 0xa0416e897904ba) (w 0x2a9c101849f0092 0x32ea140c5e90b8e 0xa4c2f745c7882e 0x5dc35c45ed851a)) (q (w 0x1a6627b83be8c83 0x333237cc0f91329 0x2ea38cc92f1342 0x211a208c0a70822) (w 0xe94560475199f2 0x17f460b47558406 0x297c326881f0cae 0x193c40083190a3e))) (q (q (w 0x1f3e26086cc8f0b 0x14c413383c510b5 0x280c4ff837506de 0x19343fd8562878b) (w 0xe744808c088fbf 0x9c401b87268fcb 0x39c5c48c2f059a 0x1fa632b859d0bce)) (q (w 0x245406b82390599 0x1bb211cc58b13b6 0x3024165458b8502 0x91c296480f8592) (w 0x5ba40cc31d06da 0x119c602416f824e 0x20d60cf89329067 0x1f920f6c60903d9)))) (q (q (q (w 0x8cc5504609806e 0xff61c983fc8fcb 0x345238ccbe70e31 0xf0c310484781ce) (w 0x3ce19f80f28787 0x1d021e2c9fd0789 0x9540a44621898e 0x6ea429caad0376)) (q (w 0x6ea42ac1b116c2 0x133441e48578fee 0x6be18e81ae907b 0x2962430c4d9173d) (w 0x8cc1aa4879863a 0xd3e228834e9137 0x14be290842b0a5d 0x22e6446887b15e9))) (q (q (w 0x52245dc9590d59 0xc8c41248cd865e 0x23a625b8788904b 0xeba480c4990e91) (w 0x242e0c0834307ba 0x2a1421184470c11 0x12943b2490d81ce 0x250e18c8886927f)) (q (w 0x2cea4a4cb090f49 0x252407385e50c36 0x1f224a4c6b50eb2 0xa64471494b895e) (w 0x2d2c24148e38316 0x19644adc1a312ab 0xbb43ac82a3159e 0x1dbc3d2854701ce))))) (q (q (q (q (w 0x19663a0851b05ce 0x1a4432c817312a9 0x2c243fe85f311c6 0xbc417689490eb2) (w 0xb9c3b783430f4a 0x19663a0851b0a8e 0x196632c8ad90fb9 0xc1c18d47598992)) (q (w 0x258625e87be9293 0x86c3ac89490f29 0xe9c51b46598cb2 0x252625787948eb3) (w 0x1f624b5c2eb0a35 0xe044e54977951a 0x25ae4b587d912ee 0x217a3efc0290fbd))) (q (q (w 0x18843ec485f96ca 0x25de4b5851b0c43 0x25ac4bb82ef0c41 0x25ae2168aa28c43) (w 0x43a1d0c3a10761 0x207202cc10900b2 0x111c22183b913ba 0xf8c395481d9446)) (q (w 0x25de3ab83e39366 0x1a8a4c9c3a31465 0x47608e89830092 0x260e080820b12d9) (w 0x268e18882a9159d 0x26ee41f82831039 0x2e6c42885fb03d2 0x7a60c780e7051a)))) (q (q (q (w 0x26ee07389bb0bf5 0x16744ef82710471 0xc7c40e86370bce 0x2dec1b785c90b9e) (w 0x7a4073818f1346 0x1d4c3a382790e8a 0x17dc67189ba83d3 0x1d4c0c781e90be6)) (q (w 0x1d1407382790e8e 0x8e60738ce483d3 0xc07380d70211 0x2cbc16640018002) (w 0x42c987fd0ff6 0xa3418f822f0b1a 0x8e45bd837306de 0x1d6a000c0e71346))) (q (q (w 0x125440489b90826 0x17240d185b903de 0xa344e684250d02 0xdcc1b7850d0532) (w 0x17ec16682c916f6 0x166c3fe87fb103e 0x9e44d187530b26 0x18c1ca81ee81af)) (q (w 0xa342e4857f0b72 0x1ff4393422f8532 0x268c11783730be6 0x35c1388109021a) (w 0x7a43a687530002 0xc7c3a280e71306 0x1092117c279063a 0x23b44ef42c98ff6))))))) (q (q (q (q (q (q (w 0x245403181ef0e46 0xa342e4857f0b72 0xb242f983730532 0x4344d18747045e) (w 0x1d4c00080d704e2 0x39c4c181e90e9a 0x7be13c831d0e8a 0x2454492844112a9)) (q (w 0x1a042e4861b0346 0xb3414c828d0bca 0x273418e81ef10a2 0x35c13889a30e8e) (w 0x7a43a687530002 0x1d1407382791306 0xf7c29783b881af 0x2c9c164880109ba))) (q (q (w 0x17cc2fa82831206 0x35c567836f0a1a 0x9e43a387530002 0x1daa000c74501ce) (w 0x1d6c4aa80d78882 0x1a0436f86c10efe 0x5cc0c581770302 0x1d140f4874d0002)) (q (w 0x60a9869f07c6 0x25dc56c82910eb5 0x63a580010a22 0x54e2e78293149d) (w 0x16042f5831d0109 0xc3c40086290a62 0x18dc31686310bfa 0xce45bb840711fe)))) (q (q (q (w 0x15c138846b067e 0x279a042c18f021a 0x21421a84390ffe 0x2a5c086827100ae) (w 0x1d4c30c86530bc2 0x39c0b183fd0e8e 0x43a6818f04f2 0x276421a85ea810b)) (q (w 0x63c2fb862f0c52 0x7bc257808483df 0x7a407383fd02c6 0x1d4c14787451306) (w 0x1d340c782790e8e 0x1af2042c74b0002 0x243450a41ef8c32 0xe043a784a503de))) (q (q (w 0x7a4073810d04e2 0x1d340c787451306 0x2143a4874b0002 0x7be2f086530c32) (w 0x21604283050e91 0x21439589b303dd 0xce419f815283df 0x20744d9874503d2)) (q (w 0x1cac0f785f70c5e 0x9e43a38753010a 0x43a6818f0e96 0x17ec41f85648003) (w 0xc7c0a740858be6 0xef423c414f8312 0x54e0c4831f0872 0x62418f84391081))))) (q (q (q (q (w 0xfc4c88a3683d3 0x1a7c288840083df 0xcd434f422f8002 0x8bc3a485110002) (w 0xd0c54440018a36 0x9e61e28478845f 0x3192141c439063e 0x1fe4070892504e2)) (q (w 0x15aa147c44b02f2 0x11244164291867e 0x44b98756860b 0xa0e0c482828003) (w 0x2bdc06f8177035d 0xc3e2338b02835f 0xf3c20d83e90155 0x28403280bf016e))) (q (q (w 0xcd625c879a8157 0x144c32b85fd035d 0xdce1708718835f 0x6407480ed041d) (w 0xa8c44288fd159e 0xcfc5d640e98682 0x16c42c780d513be 0x3b600c81c50b66)) (q (w 0x1842107c64500fd 0x185a1cac38310ca 0x49c0b080b718d2 0x219430880890286) (w 0xe540c98713022e 0xe560c7888682c3 0x29aa1dec06502c1 0x1e1a1e7cca11616)))) (q (q (q (w 0x4444be43e3813e 0x100628f88b28223 0x203fc01900fd 0xa3c3024565937e) (w 0x11dc5aa83d9005a 0x1fec22581630ff2 0x43432a883f0c9a 0x5e432b859d04e2)) (q (w 0xf401d82da82f3 0x15fe28f86628ad7 0x1b7467784b50b15 0xdac367458b8002) (w 0x163625a86ce86d7 0x1e722c7c6210d69 0x27c3cc45b3813e 0x181604f879a8bc3))) (q (q (w 0x30435f8419074d 0x142c341819d0822 0x7ec10b86670bfa 0x15041508a5f0dc2) (w 0x14543b8855b0a3e 0x13640d8823119aa 0xc640e5849304a6 0xbb40008c290ede)) (q (w 0x33741df41b18a36 0x72c24983d10362 0xa8666e863e8363 0x104624f83f10c7d) (w 0x84e28d8213093a 0x84c61b805d0ec1 0x6c428d82ed05e2 0x84e1dd863e8363)))))) (q (q (q (q (q (w 0x150628a82a10ab5 0x68442a88530925 0x24d2308c2f3009a 0x6c61c0875f0362) (w 0x18a62d4882f14bd 0x1a8a0acc15906e9 0x11b42a0462f871a 0x18c627581d88a83)) (q (w 0x150402e89b3129d 0x6c432f83810502 0x19162e9862e8a83 0x8c44bc8a7f0c5d) (w 0xa042ab86310d03 0x1742ad46318a2a 0x18c234fc7990d07 0x1a040ec463187a2))) (q (q (w 0x197c28a869f0c62 0x191448841d98502 0x14540ec85550e6a 0x1742ab879883b3) (w 0x7660ec85e88c63 0x7622f4c6590f65 0x6c44d981b10a82 0x76625d87868363)) (q (w 0x2f0a2a0c9330d45 0x30d2340c5951002 0xefa34fc9b30362 0xe8c1cf800d06fe) (w 0x1a7c2ba875e86ff 0x12f4396469f9366 0x1af60d887650d3e 0x122a360c3830d45)))) (q (q (q (w 0x110c4024417882e 0x197c34e46df8a42 0x1c4e34f86bd097a 0x1af218ec31d0b9d) (w 0x6c438986ab0cbe 0x1c8e25e8b388e27 0x1c8c36084191325 0x199c2fe850b0cfe)) (q (w 0x12f456c874313f6 0x174c36047238632 0x174c264878a8ba7 0x1a7c0d887230e6e) (w 0x29da2e9c7130d7a 0x417188d5004a 0x1a7c35e81b10ba6 0x1c4e56b86588ba7))) (q (q (w 0xd6c4c545d38ba6 0x1c9e0d8892a8e47 0x4141c583fd1245 0x1c9c5a041058192) (w 0x17ba393c69f0362 0x199c146859d18be 0xa94481852d120a 0xc641598bc70a1a)) (q (w 0x9c360472b89b6 0x1cb639783a91116 0x17ec2b7883f1039 0x324396850b00a2) (w 0x63c397873b01a2 0x2d1c67440518632 0x17d4333881d06ea 0x17644378579107e))))) (q (q (q (q (w 0x4322ecc319031e 0x1a0652a85cf0d02 0x20045a98b470bdd 0x207431b862d0b3a) (w 0x2c4414682930d02 0x1a0618c818f06ea 0x20fc0868a551039 0x1a042fb85fb0ca6)) (q (w 0x176439580d100a2 0x136c28a855b0a76 0x1ccc0c780550e82 0x1cec39787370d3a) (w 0xba42e9869f0362 0x1c9c35e82e30002 0x15be2b7881c80a3 0x17ec329883f0476))) (q (q (w 0x1efc18c88af0bee 0x12f43dc879b00aa 0x324068818f05d2 0x258211dc2e30002) (w 0xb8c174800100aa 0x20fc02c881c8bb3 0x22bc2fb85fb0ca6 0x176425e83190f72)) (q (w 0xb8c56e818f0002 0x6c456e823b148e 0x14446380510d7a 0x14635e82e90362) (w 0x16622888431191 0x1cd2028c0510a35 0x174c0d8869f12ce 0xc940a4405180a2)))) (q (q (q (w 0x8ee4ab80008363 0x2b7a228c9910c45 0x127c51b827d007a 0x188a2e9c051058a) (w 0x8822ecc06f00f6 0xe0c00681fb11a2 0x1b439488c10762 0xe043e0883b0bb2)) (q (w 0x48e15181228bb3 0x1452311c5d91211 0x25643d389570d06 0x7e00f84508d03) (w 0x32228c6810e85 0x19608b8aab00ca 0x1142340c4430845 0x255c2cb44518c46))) (q (q (w 0x14022cbc5d90f2e 0x674241866908ca 0x62c4ae45018fc2 0x1404349805f0532) (w 0x39c48388f50dea 0x1e5c4ac801f0d6e 0x1e9c02882a30bb2 0x1f742cb80010632)) (q (w 0x145200fc45115ae 0x1d0c518851b0c22 0x11b42cb8ad7003e 0x7e02882c508a2) (w 0x2072228c389077d 0x27e41ba82430b9e 0x200441f85f30562 0x177c2f287fd10de)))))))) (q (q (q (q (q (q (w 0x164a280c319031e 0xac01b810d0592 0xce428082cb16b6 0x1d7418c889f067e) (w 0xa8c0c780e7058a 0x1e5201bc0d10192 0x44c11080810976 0x90c14386910ffa)) (q (w 0x257428585930372 0xac11c810d10fa 0xb143ae81e116b6 0x34406482a301ce) (w 0xcfc10580370fa2 0xae0c7889f0672 0x15c089c6c10f29 0x434384856d004e))) (q (q (w 0x17943fe859b0be6 0xb143ae802b0596 0x34406482a301ce 0x125410580370fa2) (w 0x63c08082ad00aa 0xc4058402b80a2 0x15b43fe85850596 0x11ac5ef85930b32)) (q (w 0xb143ae805f1272 0x1502018c407031e 0x1bcc2b68195004e 0xb143ae834117be) (w 0x16445b5405f8fa2 0x1a4401881128163 0x2f7c2b6802700be 0xc6162875d0fa2)))) (q (q (q (w 0x17e27b84690a9d 0xa8c07380310161 0x404156805500a2 0x1a440ca8a3c8063) (w 0x17e02f83bf0532 0x25c0a4815d028d 0x65405389f2812f 0x25c1df82990d22)) (q (w 0xa1c119805f06ae 0x11541ec83c280bf 0x1fd4225842914f2 0x434027805f0de6) (w 0x17942cd861b107e 0xc54018836516d6 0xb143ae802b0616 0x344064818f01ce))) (q (q (w 0x7c01b86d50fa2 0x33c24a80510416 0xae08082ad00aa 0x17142db823d101d) (w 0x15410584950fa2 0xb2c3fd8101055a 0x2dac19c833f0546 0x39c54b85930ffa)) (q (w 0xc64573403180a2 0x17ec4ea8031006f 0x2a5c2ca859b10de 0x63c02880e70056) (w 0xc619c89a28057 0x331a02fc02b0475 0xc3407640978532 0x1d741498369051a))))) (q (q (q (q (w 0x109a058c5e7058a 0xec2089c0f1072e 0x12ec198415d837e 0x15d4352821509ee) (w 0x6fe29d805f003e 0x3ac2bc82350801 0x19cc151831901e2 0xd0c57280010e7a)) (q (w 0xb143ae855b1092 0x82c294846d00a2 0x6fe0df801f0892 0x1fa11ac2650619) (w 0x2c1c15882b301e2 0x19bc2f385790c32 0x2b9401788d90ce6 0x8f602e86a680ff))) (q (q (w 0x3a618c817f01d1 0x151c0df82f10d4d 0xbc4176820b047a 0x127427683ae837f) (w 0x22dc32e81e1103e 0xac211ec51f11e6 0xdbc1b681390162 0x2c615185fd0af2)) (q (w 0x2b4c0d684dd1029 0x19cc28789fb0a5a 0x125411e80b10cce 0x147c15182c50eba) (w 0x418c8343013a 0x15542f4801f0d4e 0x6fc35485150aae 0x14417882ed0d5e)))) (q (q (q (w 0x642b640b18416 0x301c5ef80f10273 0xb2c50a82b10566 0x1d742f3857911ce) (w 0x146a0d6c2a3058a 0xd0456740b18162 0x17740588c9e837f 0x211ec0b10d3a)) (q (w 0xd0c00f42658932 0x21943ac430d80a2 0x144162838103de 0x1ea428d8cdd009a) (w 0x15443748735097a 0x2b641a0851503df 0x8f40588051061a 0x1ff44de8798861b))) (q (q (w 0x17a40f785a90be6 0xbbc0008515106e 0x14439a82970a36 0x7be058830d047a) (w 0xcc60f785291139 0x11a1b2c2a31761 0xcc42f487990932 0xdb20f7c23d03de)) (q (w 0x2b6400f43318a0a 0x13c40f28b1e86d3 0x21bc56983af11de 0x19cc06184cd0ffa) (w 0x18a42f985f50cce 0xa5c45883651456 0xa8c28f82c50eba 0x214a0f2c319013a)))))) (q (q (q (q (w 0x1454249804d0342 0x297c4fd84d90e6e 0xbbc00083190a3e 0x304c2a1404d8bd2) (w 0x207c58388ef0562 0x199c32e85e70af2 0xc6404e81e5009a 0x146c17780010546)) (q (w 0xb143ae84950a3e 0x7bc56b85e900a2 0xda4058823d061a 0xe7c1fc404d83de) (w 0x145434c855a83cb 0x14a4026821508da 0x24ac39b41ef8426 0x84e0f7831b0162))) (q (q (w 0x18dc23c84391311 0x418c87a10bfa 0x2bc0c8841d0932 0xfec026847508da) (w 0x1a8a158c0b10e6e 0x1b341de816100e2 0x1a2c1fd804d03d2 0x2c439b82970562)) (q (w 0xd94157897082c3 0xa8c162875d0bce 0x8f40b0821283d3 0xfac1c089ce82c3) (w 0x11b41098161042a 0x126411e4161809a 0x3bc31a82648427 0x7bc375834102fe)))) (q (q (w 0x8f4026805102c2 0xe04058894f02c3 0x1cca0b0c1610f36 0x7be0b080b1097a) (w 0x6645398a6d0d45 0xac60b98702855f 0x102c0ac84ed14b9 0x56618c804d0532)) (q (w 0x22b407a83830c1d 0x2c415881590cfe 0x156c177800108ea 0x14a4026846d0a2a) (w 0x2c426d84bd1672 0x56611e851b02c2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,1805979735667294212),(13,7674638256168252850309),(15,139654688727166),(21,616563961265769125533633126425),(23,572010483016966175),(24,562982392705581078),(26,6936846558568276579038940359131208),(27,1387177408398270484),(31,113263121064073),(35,9372085527155850346583),(38,136904700592152),(40,16711999542),(42,76473081297118850762317849),(44,4685909887869767647263),(46,1139537711398584407),(47,75264155427950332706742297),(50,729671110833127569),(52,15368822821),(54,17047003262),(60,828750302634639376),(63,172884213550897369327930348304761845334040),(66,11843381705806361255968),(67,386605299501656585157741767432309592686596),(74,140203236360393),(75,436900846270644241),(77,11544002701),(78,38388006738039069622050836),(79,16979533911),(84,6862963503626974257287),(85,4543754980432328064379527609065607),(86,96724396570101606156312601),(88,136904701190168),(102,14942159953224739758086),(107,1004372541730906137),(116,37782510779034580006699032),(118,421967749281364223386256700565464404918293),(121,544965794635972630),(126,86871620378757),(127,1040435979809448071),(130,1182071540036068061029989426087454395779424265),(131,127007620456646),(136,6789217054780443140229),(137,12617996332615961337863),(142,7416487435122894905480),(145,3726679182293311234077),(148,12819071131),(149,87971534708876),(151,125909114552392),(152,314474552636983693281715281949),(153,15503859910),(156,14942159957622517809158),(160,6936818032816711508108),(162,36573695783999581769146393),(167,563005485268672541),(169,563003285104304157),(170,38388006936194704312893469),(171,15436415097),(172,1121523311479595032),(173,1540300897656692758),(174,131405130023048),(175,1004390138615357580),(176,1121523309197688856),(177,4612122917624860639254),(178,552174456161016907438387986568),(180,1121496923267866774),(183,67102393593621030745907342),(188,62642404865037224959078919200963739666),(190,138553766936679),(213,126451958071369),(214,1072088114281993254781722206246),(215,309521583738395426547699015705),(216,6678505070089200705676),(217,1121500773102297223),(218,10939768893),(221,9297969755651279397004),(222,86871082541081),(223,2213857014314590003222),(226,10773348923201055662084),(235,125906430894213),(236,13422600278),(237,1026915284316102788),(238,10330505465492771381255),(239,1040440377788924055),(242,9408879922918737567889),(243,1013411082101039257),(244,71946615422696261450314445896686911492),(245,1396172513025081391),(246,572025879065452597),(247,1121523309197574168),(258,37782510923150869070585881),(259,1035923583082487942),(260,1035927981732978822),(262,136352864706680),(263,465557787439442404442638990741024547184644),(264,10773348923201055662093),(265,136904701288472),(266,136905171460193),(268,66527768715296),(269,138553901154345),(276,14906410433264178602016),(277,762601289780520574314646487046),(279,11806488217657130016797),(281,163),(282,4828255632155160073100154074422081500387541031),(283,136354877866057),(284,11843201538727830822919),(285,16711491636),(287,102266259734690),(290,20106723535091665441359745146522116118),(292,126454038732824),(293,15385147558008279416877),(294,38388006895682650913603616),(299,563016477566214180),(300,109963377582134),(302,15369412781),(306,16711360564),(308,14094753694022032130095),(311,4685720720192743718944),(312,1261025489527685125),(316,517287690242321588260938783469957099782176),(320,127008962437301),(321,7708187255893969360900892949757981),(327,56830176156968597781785874137180528665),(328,14352044305545041469484),(336,140204444541157),(343,101165741318289),(353,6789217066326187851933),(355,4686036000205011607593),(356,227054990180374),(359,136904701452385),(380,9334836216703309029521),(382,17181941961),(384,572010482547023901),(385,105016045478050),(386,4686036011202611175479),(387,15101206729),(388,65803925514002631188525785215066701853),(391,1148541613997547677),(397,15503851721),(398,15089999660526044921902),(402,851279847053607069),(404,1139514621251829917),(408,1441244249399476284),(409,18135916674775919785852948),(410,15301812310),(413,1751958533391613983),(414,125906295783478),(419,124830113842996195069714457),(423,38387453493353840409575455),(424,4685909891718998056985),(426,1148522920622260386),(427,1148522919883980959),(432,136354744303736),(433,9372062981668111056959),(434,15975159623998408925225),(435,125906296184886),(436,136904701649022),(437,1035920283741921308),(440,38388006850629059836379167),(441,100617461899414),(443,1540358077294501910),(444,66526292500535),(447,127007083520162),(450,544953148775759880),(453,14647043593583743614985),(458,544988885252702233),(460,4685968444013859553312),(461,12618036868861837647879),(462,12027736546106405347334),(464,936862535436533895),(469,3579091728800827121696),(470,18135842874288826065534996),(471,1720444884832075831),(473,12913288357932668919838),(474,38387195238940657974698025),(476,15053020595190753755202),(479,1687756),(482,63144820480369490933441471402446651424),(484,29319661129369800717606937),(487,1026921330623299705),(490,1139536062668079261),(494,210560637960224),(496,8523301086194899755143),(497,139101643677768),(498,3514653),(502,7637744768020833730696),(503,109961632751644),(505,465523892308116344900996872957946289831980),(506,140754602811582),(507,28412966733120985450618902),(510,3579060206902842753046),(512,4686036004055584063548),(519,1040445326866129032),(520,131407143542950),(521,1148554809278275744),(522,14027399313),(523,1153045213423599761),(527,140204713124028),(534,1860039978256883743),(543,307041169708493860410606764060),(546,1026913084218597400),(550,115465402853049207104331808),(551,572025878662783007),(552,1687685),(554,1540281106178498585),(555,31133049917337438513209366),(557,122407650373614628820762655),(558,69824827285535),(559,563016477431971876),(560,1387176309222187044),(561,1148557008704381135),(570,1335320),(579,127008962568327),(580,1153045213624926303),(582,1153061709319749794),(584,38388006895683748143300637),(593,127007485976711),(609,1026943873765933152),(616,27716837426),(618,3579091739246187642912),(619,6789226069127060463679),(627,26296350433634148407255060),(628,1008916275814727721),(629,138554371571884),(633,125358352957572),(634,10201538584),(639,16040902799),(642,11275468849),(645,175925887180817),(651,1013431975439212689),(652,140204444491960),(659,1720444882952609847),(661,1711437685778645084),(663,1711436584253612092),(665,136354878521464),(668,3578947602616963858461),(670,140754468774094),(674,15436677241),(675,9298280511169976664088),(677,14499438108649850052614),(688,8215069157966257656968425051930630),(689,1540278902792986631),(690,100616656429108),(691,15790975927630359339028),(692,29319919505397767626555414),(693,855785096552194183),(694,1823994134176776196),(695,58488567378209362856227501089109360644),(696,455617249307241882806865985671),(697,15385147558008749203476),(698,15503794345),(699,1153045214564835529),(700,3547445),(701,4611965271844411719712),(703,572025880273715260),(704,3318029),(705,1153045214564819145),(706,3481873),(707,84629271732816998652125189),(709,6752265022584633327646),(710,1035913684322689052),(711,138550612819992),(717,3514649),(718,3547417),(720,3318043),(721,3416349),(722,563017030140936221),(723,3547421),(724,1441220604396478512),(725,232751467765222564116929134614),(726,1040435979809628329),(728,3252517),(729,139103656943718),(730,3350821),(732,3252519),(734,126457259556905),(735,140203773452517),(736,12987070831177568067609),(737,1153045213155139729),(738,1769972931565568044),(739,68009641311112967805321352),(740,1783483730447679532),(741,262472305979671133941301526556),(742,1819512527466643500),(743,1842030525603495980),(744,2555846082366163931527589801771038),(745,76775977100564977975607464),(746,7379409246058533036055),(747,3121461),(749,51177427936563469212387987540404125700),(752,139103254290528),(753,1860056471602651158),(755,3547447),(756,138555176222816),(757,14942340130748496445506),(758,38085074311363111414013982),(759,311992928758686608703401328670),(760,436896997979906079),(766,3547457),(767,114912656957585),(768,3318087),(769,3318109),(770,139103522725988),(771,15436677161),(772,30830486416546752706707495),(773,3318111),(774,138551954997348),(777,269902968640626434001976442908),(778,138547458769020),(779,15302459560),(780,3449175),(781,3514711),(783,51177306242105847302383458256748167174),(784,138550613057660),(787,8993669206),(791,1876102),(792,77682819084264534397091936),(793,62870046267194771252543621),(794,4611965271844411670550),(796,83571877380120),(797,123154295980128),(798,16644243480),(799,1876174),(800,711654505246326809),(801,15839568035),(802,127008962584759),(803,79173830869008),(804,85770900635676),(805,515044718053547159299254452359),(808,3121529),(809,3449113),(812,138555177050236),(813,1026921882258309257),(815,16711606425),(816,136353267941496),(817,563017031751532604),(820,62870599741582824055120008),(821,9150409303414520447096),(827,15436677288),(829,1033125767164584837124),(830,12618726008122424090646),(832,1540284404982276118),(835,589329277375936477927898816520),(844,140203773452492),(845,74960817226978739038134422),(849,1097860),(856,2213825479221123907592),(861,140752589545632),(863,139653480562886),(864,1646726),(866,8486204919017993150497),(872,1585320400316006429),(876,572017632325533727),(879,37782916796576830470152224),(891,68725651120160),(892,1040432681274515591),(893,9150490359409638965264),(894,8301967165713808564359),(895,130307497361589),(896,12986944719391476154397),(897,905312596282040473),(898,11363649242107861958661),(899,55315034761450421757214855),(900,14906410421716219519008),(901,122115601665565293843791916),(902,6490633543660572011995913401925661),(904,1720444884026351671),(905,16711950460),(906,227055460081686),(907,824258248953766023),(908,101167352160406),(909,905312596214915225),(910,140202833862860),(911,1540278906014343187),(913,1148544910922014895),(914,92919001325654),(936,16644636840),(938,1148544912465518727),(942,1491011),(949,572008835561480217),(958,139103590383797),(959,1148554809277931677),(961,13422616643),(962,1697926886896156725),(968,3468379739159299039239),(976,1441205211099373585),(983,15385147558008749203492),(989,28317776302989068642130713966038496449290116964356),(994,2150098843603716468584700197396484),(999,1026906485067948060),(1001,15237582615368918556697),(1003,1387177408666705956),(1007,207263780380679),(1009,3800466180031243804745),(1010,77380661294707545067479190),(1011,16980475965),(1012,113944468511401040792485913),(1013,828761848849604741),(1014,846777897163497605),(1015,1720444885033271358),(1016,1585320401323089951),(1017,123158725075040),(1019,11543904397),(1021,3383639),(1022,3383607),(1024,3416445),(1025,3121505),(1027,139653412798565),(1029,12214804534),(1030,7379517332449589927959),(1031,767611684168060962188527058950),(1032,11275280424),(1033,1860056471401062422),(1035,9445881505703953555615),(1036,14020966716627682312237),(1037,1396149973036736534),(1038,1010265462141159845005101645856),(1039,3383679),(1040,3137917),(1041,4686035995259021262879),(1042,11363757328498918924313),(1043,140204713124076),(1044,544969642926743584),(1045,2892061),(1048,1697925787183579189),(1049,1148540514217484384),(1050,846763051877277829),(1051,17114833145),(1052,1148519072331456662),(1054,1711466822836895851),(1055,3514721),(1057,1445708813008764960),(1058,2629941),(1059,3468379729263694389268),(1061,309514329667000428806529122336),(1062,140204712927420),(1063,1035953273654157408),(1064,2287643989510319243286),(1066,1135037410306162845),(1067,9297969755651279397008),(1068,1855536379099480096),(1069,262470492037476332793191841836),(1070,77076068480927015890075805),(1071,67798660490775583349769749641025552413),(1072,1711498159052529724),(1073,140754468380829),(1075,3579091732649252093984),(1076,6789226066927634415748),(1077,112713432350856),(1078,105015844151461),(1079,3416373),(1080,136348435513464),(1081,1144006670839177256),(1082,125354527105048),(1083,139100570427549),(1084,1441220603255398417),(1085,3137857),(1087,125905356914712),(1088,140204713124024),(1089,37783433305411991298613273),(1090,4611965270744698748960),(1091,66524480405536),(1092,1013396238090027144),(1093,178283314408939000453610389508),(1094,1720444885033213983),(1095,14647106643980540108804),(1096,1040432131384615062),(1097,86870412263454),(1098,703187724824897537175839735820),(1099,14499618258134516482092),(1100,824247802519543940),(1101,140200551833772),(1104,37783433282875301464260644),(1105,37782658542159797328191513),(1106,14020097521897922011165),(1107,13489700950),(1108,1148548761762881695),(1109,1445688469291941908),(1110,905310946544763025),(1111,175925887311904),(1114,3121463),(1116,4686035992508430016537),(1117,1121522762394681368),(1118,4685743240939793858592),(1119,139654017458353),(1121,2213848007116409012244),(1122,1400688211777126460),(1125,86871619936289),(1126,1139510222265753740),(1127,1400689311288770615),(1129,84628017354219986402648089),(1130,136901480063140),(1131,1139514621721690274),(1133,37783433305411993916112928),(1134,37783433305410893599178784),(1135,1387141674270367780),(1136,15089733919008555704326),(1137,1441221703438114833),(1138,139103590523044),(1139,1396149973036736550),(1140,1008916274606768169),(1141,72241841050081336164081814),(1144,75262642718388286111776792),(1145,1711437685778513980),(1146,3210003715043230998553),(1147,37782916796576829731733536),(1148,3579091739246321958944),(1149,139653278580839),(1150,2287666510258040471572),(1151,1585320401322975264),(1152,1121506268646277172),(1153,4612235516959716245536),(1157,38387896273747409478328345),(1159,136904700715105),(1161,123708548317343),(1162,1787965337157812228),(1163,554659404659050867546205044872),(1164,4503148070659668846165739286274198),(1165,1026930674592751688),(1166,140754199847065),(1167,62870636662092569238446216),(1168,67704494910301063121977368),(1169,14610298737421724516418),(1170,1540282755445891091),(1171,9482747975546707083364),(1172,139651399532647),(1174,1711436586065240109),(1175,12349513901),(1176,109960827248721),(1177,846764701413154949),(1179,1121499673590669476),(1180,328796859336409105),(1181,1121500773102297238),(1182,9334863232799689334808),(1183,125356540223542),(1184,1040445877025054856),(1185,563016477431955488),(1186,2213825479221123923988),(1187,1396163716931960863),(1188,138551887888487),(1189,138553901154377),(1190,10330505473189352775685),(1192,1396146124611698710),(1193,16711606453),(1195,16711590057),(1196,16711491737),(1197,123709957578897),(1198,2213825479221123923976),(1199,1884281),(1201,262473513798478917671705632772),(1202,92369446314012),(1204,15906668685),(1205,544988887064698911),(1206,1121496374854353048),(1207,1441220603456757785),(1210,846771848440160401),(1213,828754151395762311),(1215,77078356169914583492591688),(1216,69520245219352135804977305),(1218,1711436586065633340),(1219,71937838568131166416920721),(1221,1040435979876753583),(1222,69820152100728444130148407),(1223,76470978332271153312424093),(1224,15503270023),(1226,1040432681274491015),(1227,614081131044552415654418980984),(1228,101167352111254),(1229,1445725306757038142),(1230,38387195225416114324635665),(1231,101167352037439),(1232,9408668240540165488790),(1234,1031419433766404232),(1235,1121496923267915929),(1236,66524614623264),(1237,1135033560404377661),(1238,1148519072331456665),(1239,77380661294708645384437919),(1240,1148518522441425049),(1241,16711606441),(1242,140754468765905),(1243,17181941988),(1246,1396163716932083743),(1250,125356540370998),(1251,1144039663100477561),(1252,15302459513),(1253,138553766936697),(1255,123159329751240),(1256,1135032463845720185),(1258,11807303344999421444116),(1259,2213848007116409045024),(1260,1585320401322975257),(1263,1396163717401862163),(1265,16644866089),(1266,67102393472023290447011975),(1267,19949194611137382822494212),(1272,1153061707239055519),(1275,1585320401323008032),(1276,208924121587772),(1277,1711437685778587708),(1280,1396146124343336982),(1282,544953148775776276),(1286,1441221708136013856),(1287,1441220604194979871),(1288,38386863039906499495460884),(1289,9408974521052444737726),(1290,1396163716931960851),(1292,4686022485557973057568),(1294,2287666498711490576404),(1295,4685968442362444513312),(1298,1585335794821480477),(1299,29319919473846178935898120),(1300,125354929102878),(1301,4685743240939995267094),(1302,136352864600105),(1303,126459138850857),(1307,1040440377788924038),(1309,1720444885033402462),(1310,923341288442667153),(1312,1040432681274695839),(1313,828761848916754589),(1314,66524144853024),(1315,15301525545),(1316,711616023815725079),(1317,139654017458350),(1318,8412548563055132721192),(1321,125354929758238),(1322,15089828501747556081668),(1323,136353469284472),(1325,12986944721041146249247),(1327,1711436586065690677),(1329,139104932864184),(1331,101167351931015),(1332,3579091739247999451158),(1338,101165808427143),(1340,1585320400987488287),(1341,52896666541324006669254792),(1342,67103020796430335752716433),(1344,1035925232349929606),(1345,4612122909927339950112),(1346,1540278906014588953),(1348,1441205211233746973),(1350,138551887888505),(1352,544969643463712790),(1355,1261061223655587860),(1357,572010484828921878),(1359,513162758738454520807604329922920399912964),(1363,15369257094),(1364,8523224517304988532871),(1369,68009715161149554038136982),(1373,1148518521434792086),(1374,69820152100722944894230553),(1377,1148544913472086175),(1378,328795759824764945),(1379,572023678968258585),(1383,2287666511357552099350),(1385,1720444885033271351),(1387,16980582625),(1388,17114800353),(1389,1144041313912012935),(1395,1387141674270367764),(1397,1585320401456799761),(1401,544953148775776264),(1402,1441221703773708313),(1404,1540300897387798550),(1407,936859236700594329),(1410,1396185707164614678),(1411,1396185707164639254),(1412,11437553330685045284889),(1416,11806479210458009477145),(1417,77075699505508196780597405),(1418,140204713017569),(1422,139654017433777),(1424,1139540459775082653),(1425,113263389114392),(1429,435612606965043339685143058709363996901382),(1430,123159128408160),(1432,1697904891965882375),(1439,8264857501485405077600),(1441,1720444884026613847),(1442,127007016140934),(1443,1711436585125765173),(1444,139103590326445),(1445,15101206673),(1447,262470492037476332790507159556),(1449,1261055726500126728),(1450,1585320401457225760),(1453,252559716987521837668862312452),(1456,130303739035805),(1457,824258249356419222),(1458,119687567288493311217205314),(1460,9408911456361258516642),(1461,11437373172956055117849),(1463,15973802119),(1464,2150175605558518084890695901233196),(1466,855784546662424726),(1467,37782953658532082238308398),(1468,1720444885033345118),(1471,1540282755446136851),(1472,4685909891718528237599),(1473,100617461989529),(1478,12617964789823162097671),(1479,1860043277261791305),(1482,262474118076930293647676858374),(1484,1387141674538803220),(1486,262473513614020486333089488900),(1487,1711437685778645052),(1488,572010484828921881),(1497,1585320401457348681),(1498,564555066070058200467288162436),(1500,569519520464782982939780833430),(1501,631418941572030865646854316182),(1502,50176177573767325092659228),(1503,14094852773214035828815),(1504,1153045213155156113),(1505,208915598770235),(1508,7010591510957722427527),(1509,1139511323186667673),(1510,824258248752439446),(1512,59847953106111429574983815),(1514,1035923583082487951),(1515,725163654659670032),(1516,104465954168995),(1517,9408979015306290380975),(1518,54709649410832983379918876),(1519,1819512527802261548),(1522,702640708921819161),(1523,12349513891),(1528,53199193144132843315757192),(1529,10330320810210796642311),(1531,14315123785353289572356),(1532,828762948294140054),(1533,1031427681043259561),(1534,860288145685758111),(1537,1153060604975890594),(1539,1387164214124494893),(1541,93702598165064096694992915),(1544,8264965591174996852832),(1548,1000371018179327176932072439861),(1551,1013411083510341785),(1553,139653480300710),(1557,9150301217023463555192),(1558,1117016416672948344),(1560,9150598493085333971064),(1564,15503507567),(1565,3800466176182080241686),(1566,1950106469487812616),(1568,140201625510047),(1569,9408956494009484279928),(1570,9408956492908697215096),(1572,9408915964909829283974),(1573,71946493676245762537683182017566621702),(1577,69520023849408354581545094),(1578,63638818702590038332034387890814468102),(1581,1040432130981879958),(1583,1261055726500126740),(1588,837766848812695697),(1589,53332622688273),(1594,193520556818449),(1596,1153060604506030237),(1598,1950091627557322772),(1599,136354743648329),(1600,1117003218775253112),(1602,1026943868463743017),(1603,1026943871618064480),(1607,125359358943328),(1609,1026913084218744856),(1610,92369178271768),(1613,127005875380399),(1614,1071983718800367782),(1616,15436906617),(1619,1008892084880678937),(1621,1687753),(1624,136354810757161),(1630,101167352012950),(1638,1144015472704266390),(1641,123709085548689),(1642,1121498023382663192),(1643,1261023840260243476),(1644,1116971880478416927),(1645,85772108308513),(1647,633900261816902501809832304760),(1651,9335174007567760212040),(1652,224857241894961),(1654,1950128461331210262),(1656,1035951070872805472),(1657,1035920283473485848),(1663,15238051027666000945239),(1665,125354795540508),(1672,1540300898059345987),(1673,101167351906367),(1674,3468379716618840883220),(1677,30831113605845255811284996),(1678,8301755488833801126024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd040bf80ef159d 0xa8c18c84bd0dba 0xac620385f0847b 0x2186c4bd0e61) (w 0x7bc0ac823d0426 0x58402880b1009a 0x1342df821482b3 0x584493851482c3)) (q (w 0x21fa0acc53b02b2 0xe0435241618162 0x5860b086aa83df 0x5cc50f84490f0d) (w 0x132437281df11d6 0x2c416282970db2 0x56400f80510686 0x84e1f884ed009a))) (q (q (w 0x6642828873143d 0x7c1a188eb02e6 0x13b40b0804d02b2 0xfc402882c503be) (w 0x5fc1a741df8162 0x1cc420381df0dba 0x7c02880b10426 0x854276804d02b2)) (q (w 0x5fc02c41df809a 0x84e058861680b3 0x77e10981df0c7d 0xfc411ec37d077d) (w 0x13405882150ba6 0x6244878a1e869f 0x2e04375871b0d9a 0x1441a184750892)))) (q (q (q (w 0x1cdc14b804d003e 0x5640ef8161069e 0x77c1a7879b0162 0x154424640b182b2) (w 0x2c4247821282b3 0x2c4167804c8163 0x15b4293870a809b 0x32c2f98033103e)) (q (w 0x22f456781c30382 0xc5c29c8a1106de 0x39c52440b18312 0xd0c282885082c3) (w 0x242a0b0c16103bf 0x4cc18d4213863e 0x4cc1d186a28267 0x85426141338706))) (q (q (w 0x1a8c1d3838d07e2 0xb1451b42cf92ae 0xb3e167895700a2 0x1df218dc9570c2d) (w 0x1a6411f855b064e 0x127c100838704ba 0x2c28a831b0936 0x18fc18d4201859e)) (q (w 0x80610082cf074a 0xb3e1198487154d 0x84e28f82130d91 0x192c10980e703bd) (w 0x65c0d1816083bf 0x5cc12e829f03be 0xfac27681e10906 0x126c24f8adb0946))))) (q (q (q (q (w 0x17a400f82cf0d7e 0xe1c4c88ad715b2 0x11b40268051154e 0x586100823312ae) (w 0xd0c33985fd0661 0x76c160830b075e 0x13b458e82310176 0x114025849d1846)) (q (w 0x7c02889910d7e 0xeec1e583d3000e 0x7c28f8161071e 0x11b44ab8ad70bd2) (w 0x1b1a003c0070402 0x184343404592ca 0x261439b878b0f36 0xdbc27685f51002))) (q (q (w 0xd0c28f831f1216 0x1442418173008a 0x4cc0034045809a 0xf9c08340078002) (w 0x240c2978b768177 0x17cc2fa88131002 0xb143ae836f0062 0x4aa083c3430a3e)) (q (w 0x41c0b9848308ca 0xf5c185832504c6 0x41c06b8044820f 0x255c026805101ce) (w 0x11623685e90466 0x11439982c70f35 0x11b42f4895700a2 0xefc05d830b003e)))) (q (q (q (w 0x941c482c10046 0x2b5c0b080070d46 0x1e00081330402 0x4cc0038ad90401) (w 0x9415f40078002 0x1160d184168047 0x1c4411f84f9003d 0x2ee276805105f6)) (q (w 0xa5c399857503b1 0xa8c2a8801f04de 0x1c156805500a2 0x35e28a804d0202) (w 0x404156805503b1 0x2ed2083c007009a 0xec42508a4b04ee 0xbcc351806f0746))) (q (q (w 0x784083851b0706 0x40402882c501ae 0x154400382ad009a 0x1340c7848f0a2a) (w 0x41e318851481af 0xab4026810101ae 0x40408340d7800e 0x41e00382ad009a)) (q (w 0x1c15680550f35 0x189a099c04d0202 0x18fc27d8c2303f6 0x40400382ad00aa) (w 0x854179838d009a 0x14542a881330a36 0x40402882c5020e 0x35c00382ad009a)))))) (q (q (q (q (q (w 0xae54d802a80ab 0x35e28f88cf160d 0xb1428d857505e5 0xab4026810100a2) (w 0x346c2114107800e 0x199c0818cec8267 0xd0c4fd809d1206 0x136c56c801f0a3e)) (q (w 0x1c18c804d00a2 0x3152081c0550f4a 0x13b404e853f0192 0x2dbc105851f0686) (w 0x189c179801f004e 0x1e6c1c6851b15b2 0xb143ae83190206 0x14415182ad0202))) (q (q (w 0x1c02a87a5009a 0xebc43d8b10813b 0x7a081c51f0686 0x13b408181618542) (w 0x1c02a87a5042a 0x2743cc8051009a 0x40e1a08634813b 0x76629685d715cd)) (q (w 0x1e1c04e84bb0f35 0xc64003409d820e 0xb2c0ee8b5a83bf 0x199c06485e70b3a) (w 0x8b40ef89f903b2 0xb143ae849509a6 0x14407380550546 0x776026809d000e)))) (q (q (q (w 0xc64100c343159d 0x1c1518ad9003e 0x144026809d01ce 0x2745d0805e8427) (w 0x134083878900a2 0xc3425d8213045b 0x25b212ec1070976 0x1340808051058a)) (q (w 0x82c137c007055a 0x11dc4968b708543 0xd2c32e862b16aa 0x1f4c2248351069a) (w 0x1e240b1805f0a3e 0x1e3c15087310426 0x41c00382c50eba 0x144026809d01ce))) (q (q (w 0x1f4c22488588427 0x274026805100be 0x23fc21a810480bf 0x166c41f810d0212) (w 0x10440f082cb0bca 0x17c39b873b042a 0xb143ae840702c6 0x14407380070546)) (q (w 0x13404e821304ba 0x2ec19085c480bf 0x164c437881f15ce 0x16dc2a581090b2a) (w 0x9c4c8880f134a 0x7841358b45093a 0x1d7424a8b6b0596 0x41c00382a3058a))))) (q (q (q (q (w 0x144026809d01ce 0x179430d8376804f 0x39c119826f004e 0x9e026809d00a2) (w 0x9bc01381fb0c5d 0x77c06881d8804f 0x14426684d303ba 0x7a05dc04d000e)) (q (w 0x1c1518ad90402 0x144026809d01ce 0x2ec01387a90632 0x84c12e800700be) (w 0x1340c782130992 0x35c28188c4803f 0x39c18c8a2b1612 0x14400380278a3e))) (q (q (w 0x17e1b4809d009a 0x58200fc01f0f52 0x1c028801f004e 0xefa00fc04d013a) (w 0x7a013c0450d76 0x17c116401f8976 0x41c00f82a10e62 0xa840158740803f)) (q (w 0x27402880e7000e 0x15400f85e9009a 0x1c0f6878c800f 0xae1768000803f) (w 0x1aaa022c82113f5 0xe043e0404d894a 0x1d94232823c80a3 0x200457a89fb0dc2)))) (q (q (q (w 0x2de4339866d0bfa 0x146c17387670ee2 0x196456c8441000e 0x17e4d9875e80ab) (w 0x276041811d15fd 0x11f404e89b30d41 0x15466a851d08f6 0xc6411d405580be)) (q (w 0x2b4a02ac65900aa 0xc640038807008a 0x15411d8051008b 0x27656c84410cb2) (w 0x7b405dc3810f6d 0x1c11d8045013a 0x15432c844115b2 0x1540f6823a808b))) (q (q (w 0x1143cb80070f1a 0x11656b865915b2 0x240453181ed0cb1 0x1e5c003878d05e2) (w 0x1564d9875f15b2 0x1d7c176801f0001 0x7e56c879705ce 0x2c243fe85f311c5)) (q (w 0x12045a587870d0a 0x400f85e90aae 0x11b417382ed0ebe 0x7e56c8797008a) (w 0x255c00081ed00bd 0x298c32c80070f1a 0x7e56c8797003e 0x7e00f80550d49))))))) (q (q (q (q (q (q (w 0x428d81ed19a9 0x15600388bb12ae 0x24742c185771645 0x11b402a85e90aae) (w 0x2bfa022c01f008a 0x314c4bd804b08fe 0x1c32f806d0446 0x1adc48e808305e2)) (q (w 0x7e00f8ad9008a 0x1d9a022c18117c9 0xd0c47e404b927e 0x129436640558546) (w 0xefc18383a080bf 0x35e19c8290813b 0x4161c084a50e6d 0x245430f84e11245))) (q (q (w 0x148406580d31662 0x92c3318ae70a62 0x195c2bc82a30646 0x11c2083c64f1002) (w 0x41e08383ff088e 0x249428980e102f1 0x476289864d0ff6 0x29f20b0c2bd0001)) (q (w 0x11642e5417988d2 0x77629783c483b3 0x6ba08ec44b0239 0x99c1f941af8682) (w 0x10bc5888375054a 0x1fec2fd82b313aa 0x164c2cd886f0ae6 0x77e0c783190b2a)))) (q (q (q (w 0x15ca100c93b0001 0x77e2ca81df086a 0x84e20284dd11ed 0x236a10ac2e914cd) (w 0x1ce2116c521085e 0x1c33b8007020a 0x60406789d4820b 0x297c12184608477)) (q (w 0x86618a821906ea 0x1943fb825f0a6d 0x15b211ec19b0292 0x4fc07180db0022) (w 0x169c3848109021e 0x36e0c085fd0b3a 0xa3417f81510bdd 0x36c4b7836f19ae))) (q (q (w 0x4f42ce85fd0dee 0x36e18f81810b4e 0x2071c32b0001 0x71c000415183a6) (w 0x74e1778000838f 0x212ec2bb0001 0x1fac000425f857e 0x9be171800084d7)) (q (w 0x2148c2c10001 0xbac00042a18fda 0x7360e680008577 0x215ec2df0001) (w 0x73c00042bf85c2 0x7560ea8000839f 0xbd2160c2ad05ed 0xcbc00042c7855a))))) (q (q (q (q (w 0xb3e19680008597 0x216fc9370001 0x235400042e1864a 0xba64d8800085c7) (w 0x2175c92f0001 0x75c00042ed91ae 0xbbe32d800083af 0x2179ca430001)) (q (w 0x293400041b38366 0xbde431800085eb 0x217dcb630001 0x2f2c00042ff96ea) (w 0xc6e5e68000861b 0x2190cccd0001 0x2c4c00043259122 0xcae5fd8000864f))) (q (q (w 0x2196c85d0001 0xb0c000432f97ba 0xcc643b80008587 0x21a5cb490001) (w 0xab4023434d9806 0xd3e2d68000808f 0x21a8c2ad1279 0x2f9c000436386c6)) (q (w 0x176156805c86d3 0x6ea1bbc2ad0d35 0x1c5c00041bb855a 0xe3e383800086fb) (w 0x20f2140c2810001 0x1c64000439f855a 0xe9615688568743 0x2156c2ad10a9)))) (q (q (q (w 0x188400043a7919a 0xef65c180008777 0x21e1c9530001 0xdcc00043c58b1e) (w 0x446088800086e7 0x21e9c6ff0001 0x6c400040238046 0x40e07781028003)) (q (w 0x1e720d8c4b10e65 0x12943cd43d9895e 0xfe625c88a687e7 0x1954269883f020d) (w 0x1d7421c85130cc6 0x1f1a083c323058a 0x8cc25283b106fe 0x21c21bfc3810f7a))) (q (q (w 0x278c39f807b00de 0xdfc20686608823 0x2b641c0837b0822 0xb844ba832686ff) (w 0xc76188831c881b 0x153a109c4350425 0x3282208c23709ee 0xb2c1ea4417892a)) (q (w 0xa8c18b8ace883b 0x2b3c286890a884f 0x113442d44298686 0x1c0d8879c889b) (w 0x6c63d189590f46 0x2e72230c0d717ed 0x92c298852309b6 0x6aa234c8010cc6)))))) (q (q (q (q (q (w 0x1e1c1c686271552 0x6c40e787250702 0x1ccc26581b08357 0xe043c341ab8356) (w 0x15ca0d5c1ab08d7 0x11e2238c3230872 0x33c20c3c40b030e 0x1174378447b8502)) (q (w 0xa3e22a828e88fb 0x166c41f82710add 0x4f222ac61b0736 0xae209ec4731056) (w 0x168c437813b002e 0x19c45a1843e8277 0x29a4315861b16aa 0x112427787150846))) (q (q (w 0x544148447f9876 0x91c506844c82a3 0x9a44438435085e 0xc644798a5f031e) (w 0x207c32b85fd0a3e 0x144c32a883f0c9a 0xd040778426848f 0x22341a483dc84d3)) (q (w 0x2044082873e87bb 0x11364ef8c4a820b 0x120647380331035 0x7761ed831903b9) (w 0x225a241cad718fd 0x203c40d85b7067e 0xe15180030186 0x30e24184bf0c09)))) (q (q (q (w 0x2c542718c430919 0x22641b944838aa6 0x26da243c3bd004a 0x9a2241c5530906) (w 0x664055426982ea 0x11e02382368157 0x8de2368721090e 0x8f403582c70595)) (q (w 0x1bc461586fd022e 0x18fc0068a7508ba 0x8dc3b680c3071a 0x1c8424187210fb6) (w 0x2dc04484f2846f 0x185c03e829b0cd2 0xe3439082f9014a 0x8f60cc8c2b0752))) (q (q (w 0x26e615808b0135 0x26d463488a90ab9 0xfac390838d0c2e 0x29c31980b707d2) (w 0x26c22880710332 0xea40cc8237047a 0x1e4a04dc7a31856 0x29e390809b0e36)) (q (w 0x21d211bc32d05a9 0x223211ec2490502 0x1aca124c9fb1042 0x12c408242c790ea) (w 0xcae195810487d3 0x1e121f5c4c503dd 0x312424f44838686 0xfd429e448d893a))))) (q (q (q (q (w 0xe041f943f58aa2 0x12bc3c380070f3a 0x9e224cc0070f3a 0x193c40086570bfa) (w 0x205a13cc655107e 0x41224dc40d0abe 0x73c0824227844e 0x21c461589e4839f)) (q (w 0x47c00e86a28947 0xe043d444c394ea 0x138626387b0899b 0x412279c3810f79) (w 0x12bc3b3406b80d6 0x1406257878889f7 0x1d92281c4af0d8d 0x12f4082433d867a))) (q (q (w 0x12bc3e5401f803e 0x143e238862c8a0b 0x412293c4af0f25 0xce43e242238446) (w 0x8d44734539867e 0x99c2ed42358bce 0x17f42bc836f0476 0x281444386570052)) (q (w 0x33c18b8513070a 0x8ee00c867a8053 0x1f1a29eca910902 0xb8229fc4af098a) (w 0xaf45ec82d503e2 0x22403880b68a83 0xb5407c827b1126 0x226c4d085411302)))) (q (q (q (w 0xafc17480e305c2 0xba433c82bf02c2 0x11d429d82c5065e 0x22400e8a7a80e3) (w 0xb8c1758639064e 0xd7413781b305aa 0x9cc17780b6803b 0x9f42af85488367)) (q (w 0x1a9c04f80018002 0xb740bc8b23011e 0x9ee359835d08ea 0x9f64c384fd08a1) (w 0x27c0af849b08a1 0x3ec35386390112 0x336c00e86b304f6 0x64403888cb0cea))) (q (q (w 0x5cc236818902fe 0x9bc28c401d88ea 0x9ee0ab86b280e3 0x3ec31c856500e2) (w 0xb72038c01d0d52 0xd7403882ff1772 0x74354817308ce 0xb14478827a80e3)) (q (w 0x1acc13782d884f7 0x9ec1ad84f5040e 0x9bc127857084f7 0x38c04686b305be) (w 0x3472127c35509ea 0xb7e021803d011a 0xba62e38cd3017d 0x10c0fe82df053e)))))))) (q (q (q (q (q (q (q (w 0x9ec12782dd007a 0x4aa0fec69508ea 0x9dc5b440b5816a 0x234047871d053e) (w 0x2d617480b50172 0x11d4020c0410076 0x5ec33a81fd0d2a 0x1aa4038869702ea)) (q (w 0x25d205cc173003a 0x3f431c40e381c6 0x1aa40b981fd0172 0x5ec33a8175003a) (w 0x18e200ec0710d2e 0x1a5419685410542 0x71c1c740b9857a 0x19c16a8355053a))) (q (q (w 0x7415e80b903ee 0x1a5c0ba817b0cea 0x1a8a00ec47500e2 0x1c600e837d0aca) (w 0xbec18d897b040d 0x44608888988173 0x11d4095c2bf023e 0x1c405c801d02e6)) (q (w 0x760b9801d057e 0x5c417f80a517a9 0x1ae45de846706ba 0x14ec0b982c5008a) (w 0x1c600e818102ee 0xd6c10084b50de1 0x2eec3768105040e 0x38e07183548173)))) (q (q (q (w 0x5cc05c81fd85ba 0x1c45dd86db037a 0x38a05cc01d02ee 0x2d2071cbbb0db6) (w 0x38c16e803d0086 0x2eec0de86db0172 0x1c400e817702e6 0xbfc65e832c807b)) (q (w 0xf6038803d057a 0x2cb42f0808f0001 0x2aec10081790f62 0x1c3c34486e906ba) (w 0x62c0b9803d0d96 0x740c08177031e 0x1d425487888003 0x75c05287a9016e))) (q (q (w 0x1eac1688a81040e 0xf6608808901f6 0x9f413b855f0a99 0x10e1ae82d504de) (w 0x10c19382e102a1 0x9bc3d885e102be 0xd74387803d05aa 0xa8201ecc110112)) (q (w 0xd7401e82bd0a82 0x1b2c34486e91822 0xb840498148807b 0x5cc0048c41064e) (w 0x407d86a308a2 0x10407e88928013 0x7c411b40418db6 0x1b6c02082bd05e6))))) (q (q (q (q (w 0x401e8009037a 0x62c0c781770302 0x260b9801d0202 0x3ec324856507d1) (w 0x400486cf0d72 0x600e81770302 0x414140800713c5 0x26000835d069e)) (q (w 0x414081771451 0x1aca00ec1050012 0x4003801d192a 0x1c8c26182c2803b) (w 0x5cc119801d057e 0x8cc179401d8002 0x7415e8723007b 0x5d434b401d8002))) (q (q (w 0x190434a40418302 0x5cc09540418082 0x8cc004801d0082 0x1ba40bb86a88013) (w 0x329c354401d9196 0x604163404399b6 0x1c600080070502 0x41400384c70da5)) (q (w 0x240388001064a 0xb840a886a280e3 0x2aec23381b71232 0x1d61ae80ff18b6) (w 0x7fc17089331125 0x6f40fe86db0406 0x5cc00480750db6 0x1c31e800102ee)))) (q (q (q (w 0x19d203ac0710002 0x5cc3548191081a 0x28f45964093803a 0x62c0c7868902f2) (w 0x2aec0db82e10126 0x1d400e835d18b6 0x4004817300e2 0x462000c00906e6)) (q (w 0xafc08882bf02e6 0x5cc08f810108ea 0x5dc11e4009857e 0xcc437940718012) (w 0x24e2a0815680eb 0x58436d82f31316 0x114c0ec40b580e2 0xf1c05a83370fde))) (q (q (w 0x1934400881f173e 0xc2c2bf85130c9e 0x11b409681610dce 0x1bd403a86e30dde) (w 0x24a038c0710002 0xbcc0b08a4106b2 0x1a22038c07106d2 0x1aa203ac675031e)) (q (w 0xbca049c18b0322 0x6ca05ac70f1332 0xb541798565014a 0x75c135808917fa) (w 0x2d4071cc110173 0x1d411e818f0e1e 0x5cc038801d0126 0x419040718012)))))) (q (q (q (q (q (w 0x11d405c8638816b 0x63c38780e28173 0x1d405a80fb0172 0x240b9801d0126) (w 0x2945a5801a803b 0xb5407d82730d46 0x1aca00dc03d06b2 0x146c03ac6f102ee)) (q (w 0x1c40b9801d0036 0x1594222401b8012 0x1a5c07d863903ae 0x19d4003817b0d5a) (w 0x6c03880090d66 0x75c252868a803b 0x3ec00386470d1a 0x740c581bd0d1e))) (q (q (w 0x6e05a80710036 0x7636981810d65 0x24405e886d04b9 0x4a40b58465077e) (w 0xd4c0058bfd01f6 0x10641f740718142 0x94412d80bc8123 0x114050809100e2)) (q (w 0x2ff402181730302 0x2400d80410016 0x72005c009047a 0x6c00580458a36) (w 0x6042c6400b8012 0x2f2400e8105047a 0x3ec4ca800b0402 0x2e004801b0082)))) (q (q (q (w 0xdac020c5650c91 0x24614087ce80e3 0x2c020810500e2 0x2411e801b0302) (w 0x2e004801b008a 0xaf408280910d9d 0x2c137801d0302 0xaf408284b50012)) (q (w 0x24005826f003a 0x1061408c928037 0x2400e801b0479 0x1aca00dc00b04de) (w 0x2c1378009047a 0x5cc1a5841c808b 0x138c29b40718036 0xb2c4c78ab3077e))) (q (q (w 0x24620e8bfd01f6 0xe9c14880210d45 0x5cc03880910596 0x1d42010c2330036) (w 0x842ac801b0b86 0x2c15e826f0002 0x4263868e8003 0x2c15e810504de)) (q (w 0x321a000c0450316 0x63c00087b108f6 0x2c13782bd008a 0x5dc0208cf28003) (w 0x403a82bd0b16 0x6004800b04de 0x1d82004c9b30209 0x2004430400b813e))))) (q (q (q (q (w 0x144c0da864f0c86 0x36006809f0c2a 0xe7a00dc2bf0df1 0x1c509402189a6) (w 0x11600383628083 0x4ea013c1a3004d 0x10bc36f407181a6 0x1960cf806480eb)) (q (w 0x1032048c40b012d 0xbc40824093832a 0x41205ac51d012f 0x72408240b9853a) (w 0x3fe0e3810481c7 0x412088c2e70209 0x1f408241298536 0x206040810480fb))) (q (q (w 0x412041c0830209 0x1cc082407780ee 0x19e033810480e7 0x412037c06f0209) (w 0xb94082412b839a 0x54615e81048277 0x4120abc1f10209 0x7d4082415f83e6)) (q (w 0x6ce0fd810482d7 0x4120dac1f90209 0x74408241b78396 0x1ee03d8104838f) (w 0x4120e4c2170209 0xaec08241cb83ee 0xae0158104839b 0x4120e8c21f0209)))) (q (q (q (w 0x89408241d9843a 0x416110810483e3 0x77a0edc20b03b5 0x9141b741df8632) (w 0x25c28d41f39352 0x144c286883083eb 0xafc0b041f788be 0x144c328824683f3)) (q (w 0x2004297827883f7 0x20fc23c83db0c9e 0x5415a41fd8caa 0x2a32085c0d10216) (w 0x20c11141ff8702 0x7fc4e542018276 0x2e403980c08407 0x5463e42078116))) (q (q (w 0x144c01483850cae 0x560c080cf062e 0x1b4c00e80cf0665 0x7c2014c3190d66) (w 0x22ac384420b836a 0x17bc22d85cc842f 0x30401c80bc843b 0x87e07c86a28073)) (q (w 0x1ad2110c5d50d49 0x36416c4225813e 0x71211bc1b50e2a 0xd243c2423d8032) (w 0x3d607a86a2848b 0x1ee03d806f0d45 0x1e24123c4af0f55 0x1eaa12dc007049f))))))) (q (q (q (q (q (q (w 0x124a135c007094a 0x8543514273855a 0x213c259812e842b 0xe8c0d984a0825f) (w 0x9e609583bc84ef 0x46c08c807d0351 0x9b61368b9484f7 0x147213ec12b04b9)) (q (w 0x824111429b8ab6 0x2a43514209844e 0x2a60b68171024e 0x1c3d584ab0999) (w 0x1eac0fa88e903ea 0x4bc3d84127800e 0x97a097c495024e 0x135c374416d839e))) (q (q (w 0x4ec28982450f0a 0x18ea122c7ab036a 0x4bc3d5801b04f2 0x17843d9812f048a) (w 0x13a2122c1270f62 0x49c3d882450702 0x1ec412284c10f52 0x120c2894245824e)) (q (w 0xe345b7800c853b 0x1eac28f83af09da 0x144c326881f025e 0x17843d982450ec6) (w 0x1ec464781270f62 0x754642400d824e 0x7340b0412f81fe 0xc9c374894703c6)))) (q (q (q (w 0x195c2f38291025e 0x343da870f0a26 0x4be09387b104c6 0x3640e6807d0229) (w 0x61450082890d12 0x179c1b7836d02e6 0x195c18f81d58bfa 0xcfc09785130d96)) (q (w 0x17843d981f90ec6 0x226a097c1270f62 0x6d410082d504aa 0x1ec425f884f0f12) (w 0x1ea400687b5024e 0x20a415f812f02da 0xb140008921068a 0x49c3d8800d0202))) (q (q (w 0x144c0ea865682db 0x1b2c0b68763067e 0x1c3c097830b05c2 0x4be09387b104c6) (w 0x277c0f582351655 0xa8c1b2848106da 0x15e42f385fd067e 0x71c0e5863a82db)) (q (w 0x129c3d4822703e2 0x1a2403e820b0f56 0x71e09d82870516 0xdb41a289ad0dd1) (w 0x17f418c813b038e 0x13820e3c5130cae 0x1d8c0e381d5824e 0x144c18c865702da))))) (q (q (q (q (w 0x1ecc3d68777025e 0x1ed409387b10bc2 0xc4c5cc412f801a 0x10941ef842282db) (w 0x17bc0a68422838f 0x17f42d48943043a 0x1f5c12b864d0ff6 0x137428986570af2)) (q (w 0x127a0a6c1f709be 0x141c0a641e3836a 0x343d6877703ee 0x1ec42f087b3025e) (w 0x4ec113414d824e 0x1a2403e82870ec6 0x120422641f78532 0x640e285af01ae))) (q (q (w 0x90c0fb82a3006e 0x179c18c87ad0eee 0x1ecc28986570af2 0x6e409387b10bc2) (w 0xe920e2c1d5029a 0x1ecc4a18173015e 0x2cfc41987e4815f 0x2bc3448089011e)) (q (w 0x1b2c23082410376 0x643748469026a 0x1eb41518037137a 0x157c097800d0f6a) (w 0x15e42f3864f0632 0x17f42d481d5029a 0x250c0b985130cae 0x1ec42f087b3038a)))) (q (q (q (w 0x36433e40af824e 0x258a097c2411342 0x3dc31d86e9001e 0x4bc16b87ad01f2) (w 0xcdc05787630276 0x7540a681c50b52 0x195c32685fd0ff6 0x343da870f0a26)) (q (w 0x1ec42f0855f0f66 0x73412f400d824e 0x1ea400680af839e 0x12e409387b1098e) (w 0x124a006c1270f62 0x1a8a07cc4e5036e 0x972093c06b00ee 0x4be0a882cf01fe))) (q (q (w 0xee209ac00d0f31 0x64230414d99d2 0xd0406f81f2836f 0x1f420e2c2c50eba) (w 0x5dc0e241d58042 0x6ae0e681aa838b 0x2fc04780a3077d 0x19e201ccb4b0072)) (q (w 0x296a051c1a3032e 0x11bc12541f387fe 0x195c2bc85fd0432 0x3b4107864f1002) (w 0xa8c32687fb0bce 0x15e401b82570032 0x47a076c5130cae 0x7de04181cd0342)))))) (q (q (q (q (q (w 0x766169830303b1 0x106a0f0c1e10209 0x3041f68261079a 0x4d435441f9811a) (w 0x876093811e841f 0x65404680b90181 0x14f406b8588846b 0x144c32b85e701aa)) (q (w 0x136c11e40d58032 0x173c5e187d702da 0x207410c828d0b6a 0x15e42fe818f072a) (w 0x20fc32788010cae 0x35e18c85130caa 0xe0e0800301a9 0x3562dc8c0b1229))) (q (q (w 0x127c246804905b1 0x4a41424049836a 0x13e40b5835f014a 0x17243ef80d482db) (w 0x2914018810d04e2 0x179c2fe818b10f2 0x39c28986570b3a 0x7060cf8a3c81ab)) (q (w 0x27da11ec4e31629 0xc644504245886a 0x19c03986a28497 0x1ce507814c80cf) (w 0xc7c512843903f9 0x7f60c48655107e 0x1ba2115c9850455 0x17f43d68763038a)))) (q (q (q (w 0x1b940d78794838b 0x2a212ac75d0ebe 0x8cc044808d06ae 0x17f42bc89d48153) (w 0x98e25786a484c3 0x167405642858d5a 0x53435840ad8bfa 0x248c15382a50716)) (q (w 0x160406280868513 0x98411481090ac2 0x16c2fe859d0b4e 0x11dc513863700ae) (w 0xc5c0678ac50312 0x13cc3c94057880e 0x16e3e3853f094a 0x6fa02ac31700a9))) (q (q (w 0x252c3ca408781be 0xa4c00c87ba818b 0x7ac46f80370672 0x179c2bc8b1106ea) (w 0x6615183190bfa 0x146a043c2a3010d 0x101c02c40df8a8e 0x8c417c4059852e)) (q (w 0x3e45fc41bf8466 0xe404486a281f3 0xe603381a307da 0xe4060808f077d) (w 0xe603381a3185a 0x28ba060c12917e1 0x12c43d541a38962 0x11cc0ee847883d7))))) (q (q (q (q (w 0x167440085fb0c6e 0x122a0eec5950b36 0x8cc11f4231985a 0x9861198328847f) (w 0x26ba145c23305d9 0x8cc5fe428d8466 0xa861198326853f 0xd32153c2331231)) (q (w 0x8cc63c42ad8466 0xaee11982f8856b 0x1c0a15ec2330e35 0x8cc43442bf8466) (w 0xb1e11983568587 0x2c82167c2330605 0x8cc03242d18466 0x79e11981e680cb))) (q (q (w 0x562049c2330125 0x8cc24341598466 0x76611981d885a7 0x3041308141047d) (w 0x2e407181f88283 0x224060814104c2 0x8d41f689ce81c7 0x1ab20fcc0b90152)) (q (w 0x6dc1b74233895e 0x18b42fe85730f5e 0xc6437b84790c6e 0x9860038606836f) (w 0x1d7a16bc0090ebd 0x1c3c6811103da 0xb7e25287a885bb 0x86a117c317045d)))) (q (q (q (w 0x1c0d142e1800e 0xb9625887b68347 0xb9e37683010d9d 0x122c24283cb1861) (w 0x1f6402e805a85d3 0xa2441242ed8f46 0xa2618c8181019e 0x60414488450451)) (q (w 0x1a3a144c5eb0b96 0x337c2fe850b185a 0x297c177c6d30cce 0xa241e083c70876) (w 0x1e0421584490f62 0x14a42ac851f0f9a 0x1f6c18c88b90de2 0x8a2178c7930f46))) (q (q (w 0xa24203818f1086 0xbbc3d842898bd6 0xf1c21a843b14be 0x22e4378851f0782) (w 0xba2177c7a30632 0x1bc40cb85290ab2 0x1ec436987db1172 0xbbc144842f0866)) (q (w 0xc643e6878105e2 0x156435987930f46 0xa263ed82ed0a52 0x6d467f8bc10f61) (w 0x1a3c3b6805b05d3 0x17f42f3850b1612 0x12f44fd86670cba 0x22e437883810f7a))))))))) (q (q (q (q (q (q (q (q (w 0xa243d187db0632 0xbb435985290ab2 0x1e4c1c984208513 0x26143de83810f46) (w 0x19b433788010c32 0xa2427884591476 0x1f6c17683190a3e 0x125402d42898f46)) (q (w 0x14a42ac823085df 0x1e4c4ec87b1033a 0x142c3478665107e 0x1bc447986670bfa) (w 0x1f6c3d183191046 0x1ef425e82e88463 0x8c2174c7a30702 0x8c635982ed0512))) (q (q (w 0x1db411882e900b5 0x179c2858b090d1e 0x199c32e86f10bfa 0xc6447985591046) (w 0x1f6c14482ed0a52 0x2572118c6b30f46 0xff40a689230716 0xa26073818f1506)) (q (w 0x2b0c42d82410519 0x1982120c441088e 0x24434781e506f6 0x1f343c084350482) (w 0xc64236855f0f46 0x1014120428d8fb2 0x136c1468a6911ee 0xa243c983810f7a)))) (q (q (q (w 0xccc19f86f10192 0x18d4081803102c6 0x1743ec855f0632 0x11b411887cd0f02) (w 0x1acc3b680e7031e 0x1bc2120c05b0f46 0xa26220844b13e2 0xff41dc88e11a29)) (q (w 0x2aec378428d8f22 0xa2414680d901c2 0x1e0421784c9036a 0xc6454187a30f9a) (w 0x1a43de42e9831e 0xba4451884b11ee 0x63c1188793080e 0xc64236855f0482))) (q (q (w 0x1acc3d1805d0fb2 0xa2614487a280d3 0xf8433083890d45 0xb461e41e583ca) (w 0x63c23b85690c6e 0x17cc3fd8034805b 0x2384016850906ea 0x63c68a80750772)) (q (w 0x222c61e40758632 0xffc0f9802d0c6e 0x3240f286f100ea 0x1f343c08d1501a2) (w 0x136c25e83a90f8e 0x1a3c0c783810f7a 0x1e8c3ec83190122 0x3840f286f0805b))))) (q (q (q (q (w 0xa24048868f005a 0x157c1208231086a 0x1f64359831908da 0x1f1c03487a300ba) (w 0xa1c4cb86f0805b 0x20fc1ba86d30fe2 0x199434785fd015a 0x14c41fd840b0cce)) (q (w 0x136c0da802d11ee 0x1a41c087bd097a 0x1f1c02e87d90632 0x904359818f0f46) (w 0x1a60ef8108805b 0xb203ac18f07ed 0x7a4230402d85de 0x14bc12586f70cce))) (q (q (w 0xf5c2e885210856 0x1e043de83870cc2 0xc6415187a30f9a 0x152c11c8708815b) (w 0x2b2084c6250c16 0x18d447a83b30976 0xeb408480c901a2 0x1db418c82a301ce)) (q (w 0x2b63c087cd0f46 0x25743fe8061101d 0x16ec38482930be6 0x1e4448a856d0b92) (w 0x344064833f015a 0x1e0401883ad0c6a 0x1db407382a30f9a 0x1a3a018c3190f46)))) (q (q (q (w 0x14ec018818b12b6 0x23d437887b108ce 0x1e8c3b687d90632 0x186183830e8063) (w 0x8c401480310f26 0x1bc4073802d0f62 0x1743ec831911ea 0x1e8c3b686b30f8e)) (q (w 0xa942f6402985de 0xc61d68a1d128a 0xe1c31787550cc1 0xa6401c868e80bb) (w 0x17463f4039850e 0xa601482310f26 0x1f1a02ec1b50939 0x1ec4118837f0052))) (q (q (w 0x2fca014c2ef005a 0x2e3c2c9402d831a 0xc245c7862a815b 0x1124056810f0716) (w 0x115c06e80cf031e 0x1a60c78068815b 0x33c21c81dd021d 0x184c2964109831e)) (q (w 0x2eca087c51f11e6 0x62e21c88a51006 0x26208ac0f70229 0x128a04cc4e309ca) (w 0x20c08f418d906a 0x624421822e83bf 0xf9c5e886a283cb 0x4a40b580bf122e)))))) (q (q (q (q (q (w 0x2940cc807d01c6 0x79436984c90576 0x1f1c37880d90d1e 0x101c1588a9b18d6) (w 0x11240148793095e 0x1e8c3ec87db0686 0xa8c05840e388da 0xbf407140b18686)) (q (w 0x38e3ec846d0aba 0x100c0698525169d 0x79402a8a19010a 0x11240c48317045e) (w 0x2a6c07880eb0686 0x38c18c807e81d7 0xa408082a30686 0x1fe3d187db0892))) (q (q (w 0xeac071c13b046d 0x62418b84770c56 0x452078c4070892 0x1a3c5eb86f100fa) (w 0x38c3158c7514f2 0x1f1c20384490276 0x13243c987a3095e 0xa425787c701e2)) (q (w 0x1e4c03f876d0fb6 0x4ec08d40e38f46 0xe0c16140f18106 0xa408ac13b0106) (w 0x7a6071807f0eda 0x10c43fd84ab0069 0x13542f98085086e 0x62422482950f42)))) (q (q (q (w 0x22b43474035862e 0x1f341c087bd006a 0x38c1d487a30fb6 0x1db401480f703d2) (w 0x320408b403580fe 0xd4369819301ee 0x38c03f876d0052 0xc2c2ae8534806b)) (q (w 0x1bc4227802f0fb2 0xbe3ed846d006a 0xc5c0c482991185 0x245201ac76d0546) (w 0x4dc5b280b300a6 0x161441f81870e02 0x32c06985f90bf6 0x1e0414c803506ea))) (q (q (w 0xc5c0c487a30f9a 0xb1a01ac7930812 0x28405581710172 0x301c5ef40538332) (w 0x17d4447886f084e 0x6243868b650bd6 0x1fe22384430546 0x22c1f683890835)) (q (w 0x21c2042c0b9040e 0x11b40178053041a 0xa404d8441025a 0xd63c980350d1e) (w 0x624203814f036d 0x6e40f040538872 0xd402987d88117 0xd63c9876d0f9a))))) (q (q (q (q (w 0x8440928431027d 0x1c1403885b10572 0xa4c2b685c901a6 0x44c2d0833f0672) (w 0x1c24544837516fe 0x17f42bc85a70ff6 0x11dc31b862d0c56 0xa8c18b8189080e)) (q (w 0x52c3e68781006a 0x28b43d187930eda 0x3dc09d8838806b 0xa401780350992) (w 0x12429f40358f26 0x4ec01780718f26 0xd437882690eda 0x112c1d580290f46))) (q (q (w 0x62418b80350de2 0x5e201ac7a30f26 0xf043478661014e 0x1c241ba85eb0532) (w 0x26e0c987cd0f02 0x10fc1e084110cc1 0x1e042fd883f08f2 0x110c22084070f9a)) (q (w 0xe3404c40a1888e 0x1f9c0a483d5031a 0x64c050809b0616 0x110429484470886) (w 0x1e8c3c982b10de2 0xa401a86d3005e 0xd7c5b082d08137 0x64c017809b058e)))) (q (q (q (w 0x1e8c3c982b10de2 0x26e01480350da6 0x110401780410a65 0xcc11d40a188da) (w 0x15ec442863511fa 0x1f6418c80a1066e 0xd401481010136 0x502019c76d0546)) (q (w 0x64c05381bf0152 0x30411f409b80fa 0x5c461580850112 0x28603e819302de) (w 0x1534050804109fd 0x1bc4020c09b0abe 0x1b4c3d187930562 0xa4236802f006a))) (q (q (w 0x2dc0b381f88143 0x236163808d0172 0x644347807d0142 0xbc23684410066) (w 0x1db415886f10326 0xd436987a30f26 0x3c04c40338052 0x2f7c0a483d50ada)) (q (w 0x31ac18583150fce 0x1f343c0868f0122 0x2dfc15886f10326 0x1b4c3d187930226) (w 0x502007c029006a 0x26c0df8c45011e 0xbc007807d0133 0x1db415886f10326))))))) (q (q (q (q (q (q (w 0xd436987a30f26 0x1c22007c0330052 0xc6401b88df0272 0x2dfc089800f0fb2) (w 0x18ac2fe85790ff6 0x1f343c084770c6e 0x1db43c984070f46 0x64c04c400f8066)) (q (w 0x104347403380fa 0xac4378800f0322 0x1b4c3d187930eda 0xa4236802f006a) (w 0x1a3c03e8193011a 0xac4378800f0322 0x1b4c3d187930eda 0xa4236802f006a))) (q (q (w 0x6ec12881648083 0x23c0c981c10286 0x1f40198041188a 0x1bc400781910d1e) (w 0xbc014876d0562 0xd436987a30f26 0x3c09d8070801f 0x1e4c264802f0052)) (q (w 0x20fc368807e801f 0xdd44eb85fb0386 0x85a017c3170546 0xa8c03f85eb01a6) (w 0xce2238443062e 0x15e40d6808b11bd 0xa1c01986d10c6e 0x1e8c3e68781005e)))) (q (q (q (w 0xa400780830eda 0x66415f402f862e 0xa401780910d1e 0xc5c00783810f7a) (w 0xbc15e86d2805f 0x1ef425e8029001e 0x51a017c00f0702 0xc2c090853712d2)) (q (w 0x1b4c56785ab0fb2 0x9a41a080ef0206 0x1e8c01786f10896 0x3c1c0876d0546) (w 0xddc1c18c2a805f 0x5cc0bf86f10067 0xbe0078029005e 0xba01ac3830cd5))) (q (q (w 0x12f40078029022a 0x3e00783810f7a 0xbe1d888bf03e1 0x45a020cb4b0911) (w 0x1ec41c68c2b0336 0xa40938029001e 0x45c1c68c2a80ff 0x1bc403f83608117)) (q (w 0x1e8c3b686d304d2 0x1bc40cd803280ff 0x1ec43d1876d04d2 0x1b4c03f8029001e) (w 0x122c35d8a568067 0x49c615888880ff 0x1fc2ac80c3071a 0x3c3d880330342))))) (q (q (q (q (w 0x1e8c3ed847d0052 0x22c63f407f8eda 0x1ec43c981a1024e 0x310a045c029001e) (w 0x236242848b0796 0x154c3ec80390b51 0xd043fe85f3011a 0x1fc04586f1137a)) (q (w 0xcc0d0876d0f46 0x1e4c014800f0f62 0x145c66c81028073 0x1e8c4bf8c430fb2) (w 0xa41bd83a90342 0x1f6a03fc00f0f62 0x179430d807f15f2 0x36461586f1137a))) (q (q (w 0xa43d183831112 0x2c1203fc00f0f62 0x3272045c9fb116a 0x20c03f408d89ee) (w 0x1db401480330072 0xe609d8c1e8067 0x1c43d1800f008d 0xa401987930276)) (q (w 0xdc403887da808f 0x1a3c14c80470fb2 0x4ec3d1811f034a 0x1bc43698175062e) (w 0x1ec401980290072 0x11e0148127001e 0x1ec402381a10439 0xa4019813b001e)))) (q (q (q (w 0x3c01a80f0801f 0x1324007c0290066 0x5d41ee40298f26 0x3c25e84f28067) (w 0x6140aa400f8052 0xc8c21c88dc8053 0x11e28186ce806b 0x12bc2f1880d0d49)) (q (w 0x1a34257868480e3 0x26649487ca80ff 0x1e9c364818b0f0d 0x1d7c05687668137) (w 0x1d7406780550ed2 0x1a9407586a080ab 0x1563ae80550d5e 0x1e5c3b880e708ad))) (q (q (w 0x11c02a86b70f96 0x3c0038499049e 0x10dc68988f880ab 0x1f0c1d580570222) (w 0x12bc18b80070ef6 0x15e224807501b2 0x44425280f90f15 0x36402b878d0962)) (q (w 0xa14224800700ea 0x1f8c3cb4075800e 0x11c21c84910f96 0x28600780070136) (w 0x1b243c384070069 0x8ca01ac4490a3e 0x2202bc00700ae 0x15c3c680a78962)))))) (q (q (q (q (q (w 0x11c02a8099000e 0x3c24c8173000e 0x26a02ac00f04b6 0xd63d387a5006a) (w 0x1c22480a10189 0x1c04c8035001e 0x24403f4035801e 0x112425782e70332)) (q (w 0x340038047062e 0x26e00780550362 0x794050c65f0ebd 0x26c37281991262) (w 0x3402384490602 0x1540d8800f000e 0x15600780070132 0x167446980570ecd))) (q (q (w 0x101c1a884770c6e 0x12642248007095e 0x12bc3624057801e 0x3c003804700ae) (w 0x1d7c2c988d280af 0x1c6352818300e2 0x1c418080750dc9 0x15c3c686a50306)) (q (w 0x3c0038499008e 0x15e00780070132 0x93a038c25b001d 0xd4007800700ae) (w 0x60c13186c4806b 0x3c0038047006a 0xd60078007049e 0x101c0f2865f0ecd)))) (q (q (q (w 0x11240078007095e 0x1c02385050362 0x25c03c4057801e 0x3c1a184b1133a) (w 0x6c42248189062e 0x15c3c687970142 0x340078007008e 0xd602a80350362)) (q (w 0x3a023c4af0d9d 0xeaa02ac035106e 0x54c02940578882 0x101c00387c30f92) (w 0x47a029c00f095e 0x14a03ac07d012e 0x3c00384fb00aa 0x3c00383d880a7))) (q (q (w 0x10e428788fe80f3 0x1c35687c9019e 0x1540078189095e 0x11c00780530cbe) (w 0x1d2023c00f000e 0x199c14140538332 0x11c406d85f50c5a 0x1dcc29d8443088e)) (q (w 0x26606784390f1e 0xadc09f80170009 0x4942bc85a70b3e 0x148c06e80e501c2) (w 0x29a409e86370a1a 0x2642e0822d1106 0x1dcc35280cf0306 0x1621c83230f0e))))) (q (q (q (q (w 0x1c3c684b103e9 0x1e543638005001e 0x1c402a8035008e 0x5e24c800e800b) (w 0x1f2c01ac38111f5 0x211a023c0070892 0xe043b24055819e 0x1543b38071894a)) (q (w 0x1eda02ac00f000e 0x1f0c3e583810162 0x26600780070eba 0x1adc37a80530d25) (w 0xd0c4cd822e80a7 0x9a4048805309de 0x12c418b8099001e 0x14e00780470132))) (q (q (w 0x14c3b384a50679 0x15400783a9000e 0x1400b800f008e 0x20dc3b740478312) (w 0x14e00783170792 0x183202ac83701bd 0x3c02a8123106e 0x26425e833c8133)) (q (w 0xea4007805300aa 0x11e00b8005008e 0x37452a891510bd 0x2ea029c6d101ca) (w 0x1c02ac4bd0962 0x26e00780090133 0x1dc2023c005008e 0x10e41918205049a)))) (q (q (q (w 0x1a8435781548143 0x229402840a98d6e 0x12f445785f51002 0x156c05480b50646) (w 0x14a028c5290142 0x1da401888950022 0x42462f862d07ca 0x11c42b3820503ba)) (q (w 0x1d7421c8323019e 0xc61c0804c8023 0x1c28d80970d5a 0x26429d8011001e) (w 0x5c023800500a2 0x12008c189001e 0x17a008c0110136 0x3c00386cf0702))) (q (q (w 0x1eaa002c011000a 0x139c3b18007014e 0x83c3cc80cf062e 0x4d43658043001e) (w 0x1e43c34005800a 0x10e0d886a68023 0x1d7a023c4e70ecd 0x5c02384af09ce)) (q (w 0x33c18b800f000e 0x181c00440178302 0x5e0078007002e 0x1c356809714c5) (w 0x1c2f48607095e 0x1f2a023c46d001e 0x1d428c868d0052 0x25c13486ed0336)))))))) (q (q (q (q (q (q (w 0x1c3e186ad0ece 0x1c0238607095e 0x5c0218005001e 0x1a9413081f48053) (w 0xa600b800f0052 0x3c003865f0d59 0x69403e811e808f 0x11e2578046809b)) (q (w 0x3c023865f0d49 0x146130800e808f 0x5e00b80470051 0xa60028713001d) (w 0x1f0c3b381550f95 0x1d940f687c0808f 0xe0402fc4a500a7 0x14a023c181008e))) (q (q (w 0x11c00f80bb0702 0x141d4800715b2 0x240148017001e 0x26400b4047801e) (w 0x1b5a00bc047001e 0x2456c86c303da 0xa400780070d9e 0x1b3c2588017000a)) (q (w 0x160078007002e 0x8a4492894d0ad9 0x18ac2fe859d0ff6 0x11243c884770c6e) (w 0x1f2a00bc407031e 0x1d9c41b80e71536 0x1ab2014c0070012 0x1f24014804783ea)))) (q (q (q (w 0x11fa014c0070f56 0xd2437280f901b2 0x63c277812d0732 0x1dcc5d0875f0892) (w 0x12943c584af0f1e 0x2e84257875f0222 0xad203ac0290a02 0x12bc01440798252)) (q (w 0x2f203ec00f0932 0x1e40528969136a 0x1a1419b83f5032a 0x21c0488acf0dca) (w 0x39c15a830b0882 0x107c0ac88270546 0x1f43cb875f0aa2 0x3c24c800500ea))) (q (q (w 0x1f46734079831e 0x126403a80790222 0xa4280800f000a 0x6ea03ac00f0932) (w 0x252203cc089010a 0x3c24c802900ea 0xd45d0807080eb 0x17fa01ac8370012)) (q (w 0xe4434483b110d6 0x186c2f98a8511c6 0x1d8c58485e50ffa 0x1b0403780350f6a) (w 0x3c0048499106e 0xd41c0817c806b 0x3c24c802900ea 0x1c60fa86a4806b))))) (q (q (q (q (w 0xc203ac035001e 0xa4257807503ea 0xa601a800f0932 0x15a018c1930439) (w 0x1f2c20f81590616 0x1f0c3bd818f002e 0xe045174035800e 0x12c400380350f1a)) (q (w 0xd6014800f0932 0xa401a82e1001d 0xa4007800703d6 0x1d9c0c989a6806b) (w 0x1c02c8a9b0dda 0x1bb45c0876680af 0x1c1c182bd042a 0x1d9c1a18c6a80eb))) (q (q (w 0x64c032816900fe 0x16402b86ed01b2 0x1f2c22480750f1a 0x1c35685150aa2) (w 0x141078297001e 0xa400784990962 0xe0c10a4035806a 0xa401a821a80af)) (q (w 0x3c389800f000e 0x1c2411c88e08053 0xb201ac31909ce 0x23842fb8a550ca6) (w 0xb6562850b01a2 0x20e402cc0fb0d45 0x654033807900cb 0x444016868d00eb)))) (q (q (q (w 0x17ac1dc80350ece 0x1f2c3c686ed1506 0x3c003877b0f86 0xa418c8529000a) (w 0x112c2238443031e 0x1e2a016c0110892 0x44403284a5071a 0x17ac1dc80350ebe)) (q (w 0x110c0c78029001e 0x1e3c2248797088e 0x112c25786e50ee6 0x63c1098011005a) (w 0x20e2016c0290632 0x1f2c3b386ed0222 0x5c06c80e701c2 0x1dec3e1878d051a))) (q (q (w 0x84c008800f000e 0xc640c7802d045a 0xb7414d40178052 0x15ba032c5290a76) (w 0x18dc06880c90736 0xc6400c84e70c3a 0x148c1154019831e 0x249413382930bde)) (q (w 0x2c441ba839b051e 0x16742bc88010ff6 0x18dc316862b0bfa 0x6418c818f0426) (w 0x14a403a800480f3 0x1d600781110052 0x11542fd807306e9 0x1b9411080690192)))))) (q (q (q (q (w 0x1e423b83ff00ea 0x1943cb80190ebe 0x1e0c257878f0d0a 0xb4048822d002e) (w 0x40400780110426 0x460c780290632 0x3c00383f30f39 0x17ac01a83b8802f)) (q (w 0x58c1bd83bf07ae 0x1d743e1876701ce 0xb618c818f0426 0x17ac1dc8035127d) (w 0xc640c782130eba 0x1ee201ac4470886 0x6449f4065894a 0x5c0168065006a))) (q (q (w 0x4400483810eba 0x46014800f000e 0x1e240078007048e 0xe0416f40178022) (w 0x1c00887ab002e 0x2640288011801e 0xc2008c011001e 0x1c35686ed012e)) (q (w 0x1aac01886ea802f 0x12bc00380468033 0xb6008800f00e2 0x6600c80970d55) (w 0x5c3b3817f0205 0x3a400c4017800e 0xe04252812d0eca 0x10c0168009002e)))) (q (q (q (w 0x3c0028011041e 0x1c30380118052 0x1540084017801e 0x460078007002e) (w 0x9c37381bd010d 0x7b43d385550efe 0x4400780070f3a 0x5e0148319000a)) (q (w 0x116458488b5021d 0x1dfc3e5876b08a6 0x4b400387c30dda 0xb143ae831908da) (w 0xc6447a84af0033 0x1b943bf8796804f 0x23d400c81ed004e 0x1400880170632))) (q (q (w 0x1d9a00cc029001e 0x6425780070012 0x3c00c82d7001e 0x9e04b81e68033) (w 0x3c0038019050a 0x1c3038011000a 0x22c3e54019801e 0x5c073805f0f6e)) (q (w 0x2b6418c80070546 0x4400c80090702 0xe040258029001e 0x6400780070012) (w 0x3c00c800700aa 0x13 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12281348129),(1,3456780220052176321164573013130731999514001429),(2,10469965877),(3,2040039),(4,8053497881),(5,139100435718198),(6,123155570753623),(7,16643981365),(8,15033368629),(10,4464589483685653487641),(12,13422755893),(13,1040432129505288244),(14,1116978479696379937),(15,1121520009051963416),(16,208915598762037),(17,12349120564),(19,1121520012810723368),(20,8322482229),(21,136901613223976),(23,628945780691178085265613848616),(25,4686035992508430016541),(27,1387177408398270484),(28,1013410532143865896),(30,101166747983924),(31,113263121064073),(32,1153045210403577951),(34,9371986405079067910196),(36,9408879919069306216488),(38,1013411081496961064),(41,76775202080550422720577589),(43,136902688039065),(44,100615985488004),(45,16644882552),(46,130857387352104),(48,1148541613527785629),(51,9731907624),(53,84121834545192),(54,17047003262),(55,110510113611816),(59,84121834528808),(61,13490004008),(64,110510650499112),(65,110511187370024),(70,1148544912465666214),(73,9408623191348745478196),(74,140203236360393),(78,1013422079834390663),(79,16979533911),(81,1013398437380734992),(87,125904349462568),(93,126457326911588),(97,139103523577929),(102,14942159953224739758086),(106,20771641868175471513174810896978092049),(107,2535600813986079145007359803588633),(118,1393961289188053105859462935689310239308611608),(121,544965794635972630),(122,87421443301508),(126,86871620378757),(127,95118829191208),(129,4612077861835095932959),(130,792724804889280552),(131,309521583406448604964677025821),(133,93097618525725993520513029),(142,309521583738535051881183698969),(147,10268778536),(148,97318524297256),(149,90718635196456),(151,1139511322648936488),(152,314474552636983693281715281949),(153,6936836650513678730098507465670660),(154,15033639008),(157,101717107744808),(162,36573695783999581769146393),(166,32039854985043497655418929),(168,101717106917416),(171,100617059360808),(173,1540300897656692758),(174,131405130023048),(175,96218475716648),(176,12617973812),(181,127005338427432),(182,9408879905323732836392),(209,16711974953),(213,1031408433079156776),(215,37783396452440847497289753),(216,10268639318),(217,127004801294376),(218,127005875298344),(221,9297933720256989200437),(226,130874484934370631762051097),(227,188022327468054),(228,101716033871912),(229,100616522227752),(230,101715093651496),(231,125905154768936),(232,828759099600830504),(233,136901614051380),(234,208924121587765),(235,125906430500916),(236,472950223541218124266982146088),(237,1026915284114505769),(239,905324690909896744),(241,127006882062376),(243,123707407442073),(247,125904282517528),(248,828759099600601128),(251,8301940143016330559528),(253,314474553374939047715043450905),(254,1697925785505513501),(255,138553834045561),(256,7416415367633520762920),(257,16912449657),(260,69520023849405603923410984),(261,8523224525002375233576),(263,15033171992),(268,940931155286215545139826630688),(270,101165808427048),(271,100615582834820),(273,828753601908244520),(274,684615321202122776),(275,828759099466383400),(282,62870525909568882736169000),(283,124830114099735459160317992),(286,1148557008570163405),(290,1585335794821341216),(292,4686036000206823587871),(298,623982232806138868106862854169),(299,563016477566214180),(300,109963377582134),(302,103366442385460),(303,12349374516),(306,16711360564),(308,391843407708020765),(309,136904230871136),(310,274854729018971232707811794950),(311,136901614297140),(312,1261025489527685125),(313,9298190427634974040117),(315,1071983718397173800),(316,824242853374230568),(317,67706635011892872198930472),(318,846777893941313576),(320,127008962437172),(325,139100905914420),(328,12617809972),(334,572025880273412149),(335,105015642783903),(336,9408623198495705374772),(339,549700692219197856098387468438),(342,140754468323380),(343,101165741318289),(344,436896997510144031),(352,1116994424628510773),(356,227054990180374),(357,139100905775156),(359,12819341489),(361,12282175540),(369,136901479923764),(370,126459138834473),(373,12349448244),(378,8412548518521824772136),(379,140754468184116),(386,4686036011202611175479),(387,15101206729),(390,1139511321576022068),(398,1842040974185308206),(405,1031427681042202664),(408,139100570230836),(410,15301812310),(413,1751958533391613983),(414,100062269603894),(419,124830113842996195069714457),(432,136354744303736),(435,125906296184886),(441,100615582826548),(444,66526292500535),(458,544988885252702233),(462,12027736546106405347334),(464,101167351906356),(471,1720444884832075831),(474,38387195238940657974698025),(477,138548733771828),(479,1687756),(481,16711606324),(482,138546787024920),(487,1026921330623299705),(489,130307497361460),(497,139101643677768),(501,125904282918936),(508,13489872982),(512,4686036004055584063548),(519,1040445326866129032),(521,1148554809278275744),(522,14027399313),(523,15301812327),(532,314470017652382996545465950230),(534,1860039978256883743),(558,69824827285535),(561,1148557008704381135),(565,15368634440),(582,1148544911995617414),(616,27716837426),(629,138554371571884),(634,10201538584),(637,126456051605558),(645,175925887180817),(659,136352864600167),(661,1711437685778645084),(665,136354878521464),(668,262463237929061735117839589380),(671,16644882505),(674,15436677241),(689,1540278902792986631),(693,855785096552194183),(694,1823994134176776196),(700,3547445),(703,572025880273715260),(707,84629271732816998652125189),(718,3547417),(722,563017030140936221),(729,139103656943718),(734,126457259556905),(742,1819512527466643500),(755,3547447),(756,138555176222816),(757,14942340130748496445506),(759,311992928758686608703401328670),(766,3547457),(768,3318087),(769,3318109),(770,139103522725988),(772,30830486416546752706707495),(799,1876174),(802,127008962584759),(815,16711606425),(832,1540284404982276118),(849,1097860),(864,1646726),(893,9150490359409638965264),(894,8301967165713808564359),(900,14906410421716219519008),(911,1540278906014343187),(942,1491011),(949,572008835561480217),(1003,1387177408666705956),(1007,207263780380679),(1012,113944468511401040792485913),(1017,123158725075040),(1021,3383639),(1024,3416445),(1029,12214804534),(1036,14020966716627682312237),(1038,1010265462141159845005101645856),(1039,3383679),(1055,3514721),(1062,140204712927420),(1075,3579091732649252093984),(1079,3416373),(1080,136348435513464),(1082,125354527105048),(1084,1441220603255398417),(1088,140204713124024),(1093,178283314408939000453610389508),(1101,140200551833772),(1107,13489700950),(1135,1387141674270367780),(1138,139103590523044),(1145,1711437685778513980),(1153,4612235516959716245536),(1161,123708548317343),(1165,1026930674592751688),(1167,62870636662092569238446216),(1180,328796859336409105),(1184,1040445877025054856),(1185,563016477431955488),(1192,1396146124611698710),(1199,1884281),(1205,544988887064698911),(1207,1441220603456757785),(1218,1711436586065633340),(1222,69820152100728444130148407),(1224,15503270023),(1231,101167352037439),(1236,66524614623264),(1237,1135033560404377661),(1246,1396163716932083743),(1250,125356540370998),(1251,1144039663100477561),(1252,15302459513),(1253,138553766936697),(1256,1135032463845720185),(1265,16644866089),(1267,19949194611137382822494212),(1277,1711437685778587708),(1286,1441221708136013856),(1290,1396163716931960851),(1312,1040432681274695839),(1314,66524144853024),(1315,15301525545),(1321,125354929758238),(1329,139104932864184),(1346,1540278906014588953),(1350,138551887888505),(1355,1261061223655587860),(1359,513162758738454520807604329922920399912964),(1374,69820152100722944894230553),(1377,1148544913472086175),(1379,572023678968258585),(1385,1720444885033271351),(1387,16980582625),(1397,1585320401456799761),(1401,544953148775776264),(1410,1396185707164614678),(1416,11806479210458009477145),(1443,1711436585125765173),(1445,15101206673),(1449,1261055726500126728),(1461,11437373172956055117849),(1478,12617964789823162097671),(1487,1711437685778645052),(1488,572010484828921881),(1503,14094852773214035828815),(1517,9408979015306290380975),(1548,1000371018179327176932072439861),(1553,139653480300710),(1557,9150301217023463555192),(1564,15503507567),(1569,9408956494009484279928),(1570,9408956492908697215096),(1583,1261055726500126740),(1589,53332622688273),(1594,193520556818449),(1599,136354743648329),(1607,125359358943328),(1613,127005875380399),(1616,15436906617),(1621,1687753),(1624,136354810757161),(1643,1261023840260243476),(1665,125354795540508),(1672,1540300898059345987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735175 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x68402b841300a5 0x7c05d83810d56 0x1c00c83a90012 0x14008800f0052) (w 0x1f22004c4c5000b 0x514366400f8b66 0x261429684d90926 0xacc15c850d0372)) (q (w 0x12008c0050632 0x22402c4015802a 0x2d2c11a81bb054e 0x119c0cb816d00ce) (w 0x6604f87b2802f 0xcd2005c00b0edd 0x1e1a00fc7610c8a 0xa6002800907f2))) (q (q (w 0xa404f82030009 0x131c002402d800a 0xd625680048063 0x1dd2021c129123d) (w 0x1fec01081fb1a22 0x144c327864d1002 0x432023c005005a 0x13c58885870a72)) (q (w 0x90c11385fd0b3a 0xe540dc8657050e 0xb1412b85130582 0xb418c80050a22) (w 0x1e7c3c3801f031e 0x1400487750f3a 0x841bc80d6803f 0x14289864f1002)))) (q (q (q (w 0x1364249891a8097 0x843bd80d680a3 0x14289864f1002 0x6d403d810480a7) (w 0xdec04a40558ee2 0x144029805500af 0x17bc3eb8b470372 0x99c08e82870096)) (q (w 0x2c4401083950432 0x15e44008319031e 0x144c32b864f0bfa 0xb40048047003e) (w 0x1200fc035000a 0x18436140358972 0x18a023c7710dc2 0xdbc19d857d0ac6))) (q (q (w 0x317c07080130432 0x15e42ce8b5302ee 0x2004010864d0ff6 0x195c2fe850b0c9e) (w 0x4e18c80050a26 0x56c21080e50739 0x180c21e83b708a6 0x30640a284dd0c02)) (q (w 0xc642bf89fb173e 0x207c3fd86570bfa 0x193c40080210c9a 0xefa025c0050a26) (w 0x1b5c36781b5011a 0xe044898a5280a3 0x142c1bd80510146 0xc6432b85fd000a))))) (q (q (q (q (w 0x11e0028513008e 0x1b1c3af80170d09 0x11c3c687970dca 0x195c2fe850b0a52) (w 0x1400983190a26 0x4b40678010802f 0x200432b8579002e 0x4600285130c9e)) (q (w 0x8d40ca808f0375 0x20420a86cb012a 0x1ba43da8689002a 0x443d587890eee) (w 0x200401085290096 0x195c2fe850b0c9e 0x4c18c80050a26 0x2a7a008c005095a))) (q (q (w 0xcfc00283790546 0x254408580c9095a 0xa8c5b580e7006e 0x15e42ce85e70022) (w 0x4600285130cae 0x42009c1971225 0xa4016801f0012 0x5601a88a68023)) (q (w 0x4600284c70021 0x1443a800903de 0x131423540118022 0x7e09d8048802f) (w 0x87a010c29d0009 0x27241e78201004a 0x960da8011000a 0x45a016c9c50009)))) (q (q (q (w 0x20c0cd838301ea 0xd600880051392 0xdec345840f077d 0xd4375810302f6) (w 0x272c4e484b90106 0x44012802d013e 0x7242464025800a 0xa4012800c806b)) (q (w 0x326c0f840258022 0x78c61183f1007e 0xfe09d81b500ba 0x2a32023c3670009) (w 0x27c01f80470042 0xa40128381000a 0xfa010c53b0022 0x5ec4a1401f803e))) (q (q (w 0x1201fc0050532 0xe0400f804784b2 0xd2024c011004a 0x1e5c08b811900d6) (w 0x9ca01ac0f50336 0x5cc43788df0372 0x9a408185df0d8e 0x2401a86e5137a)) (q (w 0xe341c0809f0632 0x340128021000a 0x2a3402480290022 0x941c08005013e) (w 0x1465080218052 0x1a3401f86ec804b 0x3c09d804d0072 0xa40108011001a)))))) (q (q (q (q (q (w 0x49c08b4035800a 0x1bb41c6819b01ea 0x179c01a8767137a 0x8401285130cae) (w 0x44014800d000a 0x11c00f8010801b 0x7c1c0802c803f 0xb641c1821e8043)) (q (w 0x44010813b036a 0x41c076401f803e 0x193421680110202 0x2a34010c0050a26) (w 0x20040ea801f091e 0x125400685130c9e 0x82012c005013e 0x95c08380370006))) (q (q (w 0x15e42f380110202 0x1400685130cae 0x75401289d10007 0x144c04f864f1002) (w 0x4600f8005092a 0x2600880090f0d 0x15c3ee4011802a 0x193c40081d50006)) (q (w 0x12540088513013e 0xe004801f000a 0xc1a1898d0021 0x12540068005003e) (w 0x2600285450007 0x241c080031941 0x14da001c031000a 0xf4a002c0030596)))) (q (q (q (w 0x1600180050596 0x27c1f184cb0355 0x2600183810776 0x2ba006c00304c9) (w 0x62443340118006 0xbdc3e386d3008a 0x157414b8407095e 0x11b400883810f26)) (q (w 0x5600184490a76 0x1bb463582af0d19 0xd0c2de83b508ba 0x13ec19e401f8892) (w 0x1c0e9801f0cbe 0x441c0848f002a 0x132400840158006 0x97a00fc3810f26))) (q (q (w 0x7c0e9888100da 0x5600181b1002a 0x1f6c25b84630f8d 0x1db437e86f108ba) (w 0x1a8c1698793000a 0x4d456b863f071a 0x6c41c08011002a 0xc1dd80090006)) (q (w 0x6cc4c88104800b 0x7fc04f846a8013 0xc1658290802b 0x562628014803f) (w 0xc010c02b0a35 0xa61c08526804b 0xf4a016c3810a65 0x5ac61c40318006))))) (q (q (q (q (w 0xc4185828b0852 0x73c249801f0da6 0xc600182810eda 0x39c018801f0039) (w 0x1acc01682810eda 0x543ec87a3000a 0xa42002c003039e 0x1bc46228ac30516)) (q (w 0xa04472876d0562 0xe043c980290f8e 0x1f6c0e787d90f46 0x7e0018015000a) (w 0xa2c6218bdb0a7d 0x7c3d8884d047a 0xe043c980050fb6 0x132400180150fb2))) (q (q (w 0x1600a83810f26 0x1e3200ac0030042 0x132400384b10702 0x160028015003f) (w 0x1aca00ac3050d65 0x131c008402187d6 0x4601080111962 0x67404980670085)) (q (w 0xc7438440218006 0x13440e3881d0bd6 0x9c45c689e70556 0x2a5c522824515e6) (w 0xb143ae818f03fa 0x20fc32b859d0bfa 0x19343fd86810caa 0xa600180e70a26)))) (q (q (q (w 0xc60088017000a 0xc601883810fe5 0xb2416684970f19 0x147c1a183af068e) (w 0x207c32b85e701ce 0x222a01ac5130c9a 0xde2b685cd10f2 0x133c154839704d9)) (q (w 0x2c141648819059a 0x147c2598343075e 0x195c2f385fd01ce 0x193440f864f1002) (w 0xd043f440398a26 0xe401a403f82ee 0x865a58020806b 0x8434284ad01a9))) (q (q (w 0xb1412a875d0d8e 0x863cb878f0a52 0x1c245798b8d0199 0x8418f818119ae) (w 0x39c162875d0f1e 0x1fec32b859d0bfa 0xd426285130c9a 0xc400280170702)) (q (w 0x2443840118022 0xe341e884eb04a6 0x14294853f0926 0x441c08793039e) (w 0x2626380058006 0x1bb436780130f55 0x10ec29540118f1a 0x1324002401789ba))))))) (q (q (q (q (q (q (w 0x1600483810f26 0xb3c2b5400986ce 0x72c0a881d10446 0xcac0eb86a30006) (w 0x131c00181cf02a2 0xa0401640098012 0xc00480050eda 0x12004c025000b)) (q (w 0x822002c009003e 0x972004c6a300ee 0x1ac111815f0516 0x5ac145401f8006) (w 0x2403b827d0446 0x26001801f0d46 0x97200fc3050449 0xc12f40218006))) (q (q (w 0xc60018160805b 0xbaa01ac00305c5 0xc14540398006 0x11600189e68087) (w 0xbd201ec0030079 0xc17b40478006 0x12e001830c8093 0xab2026c0030541)) (q (w 0xc1d040518006 0x15600183c280a7 0xdca02ec0030789 0xc198405f8006) (w 0x18e001826e80c3 0xaa011c0030045 0xc0e6402b8006 0x6e001801a80cb)))) (q (q (q (w 0x2033c0030255 0xc0a840018006 0x1c600180fe80d3 0x7da039c00304f9) (w 0xc09740758006 0xe001827880f3 0xb203ec5e90fb1 0x10c018407f80ce)) (q (w 0xa7c16d804382ae 0x9ea042c06900f2 0xcd43d1408780ca 0x1cc3514089800a) (w 0x23600289c88117 0x1452380250111 0x27c182805c8113 0x1aca047c0050f7a))) (q (q (w 0x21a00fc065003e 0x1a8a042c21f010a 0x1edc3b2801b0006 0xd6416d401b800a) (w 0x10a043c06902ae 0x8c0ed404380d2 0x1403180350072 0xd611286b28047)) (q (w 0x1db201cc5130fb1 0x103c655400b8016 0x240338c2b0352 0x47c08d84a50f8e) (w 0x23c16287930106 0x27c00f8061006a 0x23c25d808900ba 0x2e8404440098112))))) (q (q (q (q (w 0x23c25e800880c3 0x212004c08900c2 0x1fc01a805d0096 0x224004800b00d2) (w 0x1ef430287be806b 0x8dc007404b800a 0x1f6401c84ad0c9a 0x1bec05f403980d2)) (q (w 0x9d4203827f0f26 0x69c34783fb00a2 0x18ac14f8aeb08ee 0x12943e3823705aa) (w 0x27c024804300f2 0x1a401a81010072 0x12c29d855d0892 0x224004800b0002))) (q (q (w 0x2400289e28013 0x1ac0cf811e8013 0xc2c63a808b0d1e 0x19c420086d3107e) (w 0x12e456983430b4a 0x54047801f09b6 0x2245d0851f0892 0x12b400d400b8012)) (q (w 0x5600287bd0d56 0x1db4001821f00bd 0x2c00a84b90d66 0xf452087b68007) (w 0x169425686eb0d9a 0x1ef43b28047158e 0x56002851f0892 0xc4185899f0801)))) (q (q (q (w 0x1a4369803d02ae 0x136c25c876d0b4a 0x11240058003002a 0x278c004851f0112) (w 0x343554003800a 0x940014009800a 0xc25e80088017 0x1d9a004c0610016)) (q (w 0x2c00384b10046 0x323c001c0030012 0x9ac3d84009800a 0x1400187a90012) (w 0x260cd821c8007 0x1b3418f80330dd6 0x1aac001806503ce 0x164043400b800a))) (q (q (w 0x1d94023807f007a 0xa1c105400d800a 0x457989a9009e 0xb5419b82d901b2) (w 0x12a00ac069036a 0x22200dc5110972 0x2af4005c01b0016 0x12b404484b90f6e)) (q (w 0x271426380050686 0x10cc0a6401f800a 0xc7c4b7801711e6 0x207c3668a0d177e) (w 0x342fe88010ff6 0x1bac32b864f0c9a 0x1ee40058ac70a26 0xb1400d80890ef2)))))) (q (q (q (q (q (w 0x12e4002801f0002 0x1c1724001898e 0x9400280010f7a 0x2e00280010f7a) (w 0x3601580650d65 0x1bc1d1815d04ed 0x30c3c986c100b6 0x1400180010056)) (q (w 0xe8c0178276802f 0x6e037853b0366 0x30c3c986c100b6 0x4001801714c6) (w 0x9243764017800a 0x1ab401380091356 0x11b403e8089000e 0x1e000800d0006))) (q (q (w 0x1b4c0ba81310ed9 0x1acc00481e70de2 0x5c03e800b0112 0x4006800308da) (w 0x2425280068013 0x222003c0170016 0x104347400988ba 0x65c3c989390ed6)) (q (w 0xc00486f10026 0x22407383430002 0x7418f89028013 0x15641a180090da6) (w 0x14ec01580098eda 0x5c03e84db0a3e 0x2c001846d0002 0x22006c0070202)))) (q (q (q (w 0x1f426d851f0a76 0xc2368001002e 0x146c00381010016 0xe00584bd001a) (w 0x1b02003c00100b5 0xd8400180690036 0x278c0028001000e 0x1540014001800a)) (q (w 0x1940ef40018002 0x1420b87bc8007 0xce41b74007894a 0x87c02940098622) (w 0x2e034807f09ea 0x226c03881d90041 0x72c16c82d50076 0x36034807f0d46))) (q (q (w 0xb200bc0010f4d 0x435b806500da 0x4c01487b48037 0x1f540d786f50dae) (w 0x4e000809f0fba 0x9c406387df006d 0x335c004810d01e6 0x1f541d480130302)) (q (w 0x17f404f87dd01ce 0x271c00086570b3a 0x1dc400b801b0a26 0x2600280010eba) (w 0x132009c0050669 0x20420a816d046a 0x64c4b58a52802f 0x1403a8003041e))))) (q (q (q (q (w 0x14681800510ea 0xc1c4a0895e8007 0x6e041837b077e 0x6c10781fd0a25) (w 0x27c02e800309ea 0x234009875d1016 0x1ec04e86c08007 0x3c01480108037)) (q (w 0x3e289803f0752 0x1c7c50a81c70c11 0x9c43f487df008a 0x179c0c78a97021a) (w 0x19343fd86570b3a 0x5c344401181ce 0x71436587ad01aa 0x6a00bc75d0032))) (q (q (w 0x3c008801706f6 0xea428986570eba 0x1f7c0998a84801f 0x335c0868271018e) (w 0x1674073800f0302 0x144c32687fb0cae 0x4c00389c50752 0x272400280030012)) (q (w 0x15c3ed4003800a 0x1c00187c70002 0x31fa004c0030f26 0xe00280090006) (w 0x54000800d0f95 0x2600180070016 0x87c03b81d900e5 0xec0ec400b80d2)))) (q (w 0x3f403480210d46 0x226c1ae80710016 0x1f1c0da82d905aa 0xc03480090fb6) (w 0x60128001000e 0x1400081a313c5 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h44 h52 h56 h58 h59 h64 h74 h96 h106 h108 h110 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u105 := (R (R (R (R u106 (R Z2166 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2169 u74 74) 106) u108 108) u110 110) u122 122)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2064 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z981,Z2020,Z3645⟩,⟨Z186,(R u85 Z1170 85),(R (R Z2482 u108 108) u110 110),Z3901⟩,⟨Z565,Z1470,(R Z2856 u120 120),Z3986⟩,⟨(R u32 Z789 32),(R u106 (R u98 Z1752 98) 106),Z3378,Z4097⟩⟩,⟨⟨(R u65 Z67 65),(R Z1038 u116 116),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3746⟩,⟨Z331,(R (R Z1232 u96 96) u120 120),(R (R Z2645 u116 116) u123 123),Z3924⟩,⟨Z618,Z1518,(R u57 Z3111 57),Z4012⟩,⟨Z816,Z1798,Z3447,(R Z4128 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),Z1076,Z2382,Z3830⟩,⟨Z405,(R (R (R Z1339 u74 74) u89 89) u122 122),(R u52 Z2662 52),Z3944⟩,⟨(R Z718 u74 74),(R u32 Z1559 32),(R (R Z3234 u59 59) u64 64),Z4032⟩,⟨Z901,Z1905,Z3512,Z4147⟩⟩,⟨⟨Z161,Z1128,Z2406,Z3875⟩,⟨Z519,Z1423,Z2770,Z3965⟩,⟨Z761,(R Z1601 u96 96),Z3317,(R Z4055 u107 107)⟩,⟨Z936,(R u37 Z1970 37),Z3575,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z988,Z2029,Z3661⟩,⟨Z284,(R u32 Z1187 32),(R Z2486 u108 108),Z3909⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1496 u89 89) u125 125),(R u56 (R u52 Z2878 52) 56),(R Z3997 u107 107)⟩,⟨(R u32 Z793 32),(R u106 (R u98 Z1756 98) 106),Z3412,Z4105⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1044 21),(R (R Z2196 u41 41) u59 59),Z3756⟩,⟨Z343,(R u57 Z1248 57),(R u52 Z2650 52),Z3931⟩,⟨(R (R (R Z669 u69 69) u73 73) u109 109),Z1536,Z3158,Z4016⟩,⟨(R Z827 u96 96),Z1818,Z3460,Z4133⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1081 21),Z2388,Z3841⟩,⟨Z462,(R (R Z1364 u28 28) u59 59),(R u56 (R u52 Z2666 52) 56),(R Z3951 u107 107)⟩,⟨(R (R Z723 u74 74) u110 110),(R u32 Z1563 32),(R (R Z3259 u123 123) u125 125),Z4038⟩,⟨Z921,(R Z1931 u34 34),Z3521,Z4152⟩⟩,⟨⟨Z174,(R u21 Z1133 21),Z2428,Z3880⟩,⟨Z524,Z1430,(R Z2802 u120 120),Z3972⟩,⟨Z770,(R u32 Z1614 32),Z3322,Z4059⟩,⟨Z953,(R u101 Z1986 101),Z3589,Z953⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1010 u28 28),Z2046,Z3668⟩,⟨Z289,(R u32 Z1196 32),(R u98 Z2586 98),Z3916⟩,⟨Z596,(R u32 Z1504 32),Z3052,Z4001⟩,⟨(R u32 Z797 32),Z1765,Z3424,Z4109⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1060 85),Z2333,Z3761⟩,⟨Z378,(R (R Z1310 u28 28) u58 58),(R u56 (R u52 Z2654 52) 56),Z3935⟩,⟨Z681,Z1546,(R (R Z3184 u58 58) u64 64),Z4022⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1869 u108 108) u116 116),Z3491,Z4138⟩⟩,⟨⟨Z146,(R u85 Z1104 85),Z2392,Z3860⟩,⟨Z473,Z1375,(R u37 (R u21 Z2719 21) 37),Z3955⟩,⟨Z736,Z1579,Z3291,Z4043⟩,⟨Z925,(R u101 (R u98 Z1937 98) 101),Z3540,Z4158⟩⟩,⟨⟨Z178,Z1154,(R (R Z2456 u44 44) u64 64),Z3885⟩,⟨Z532,Z1440,(R u56 Z2814 56),Z3978⟩,⟨Z775,(R (R u32 Z1630 32) u64 64),Z3328,Z4064⟩,⟨Z967,(R u101 Z1996 101),Z3613,Z967⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1026,Z2055,Z3719⟩,⟨(R Z296 u69 69),(R u56 (R u32 Z1202 32) 56),Z2639,Z3920⟩,⟨(R (R Z614 u74 74) u108 108),(R u32 Z1513 32),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4006⟩,⟨Z808,Z1782,Z3436,(R Z4124 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1065 85),Z2345,Z3769⟩,⟨Z401,(R (R Z1314 u28 28) u58 58),(R u56 (R u52 Z2658 52) 56),Z3940⟩,⟨Z690,(R u32 Z1554 32),(R (R Z3210 u110 110) u122 122),Z4027⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z3501,Z4142⟩⟩,⟨⟨Z155,(R u85 Z1109 85),Z2399,Z3866⟩,⟨Z512,(R (R Z1391 u89 89) u123 123),Z2753,Z3961⟩,⟨Z748,Z1596,(R (R Z3312 u96 96) u120 120),Z4048⟩,⟨Z930,(R u37 Z1959 37),Z3569,Z4165⟩⟩,⟨⟨Z182,(R u85 Z1166 85),(R (R Z2461 u44 44) u64 64),Z3897⟩,⟨Z546,(R Z1446 u96 96),Z2850,Z3982⟩,⟨Z784,(R u37 (R u1 Z1678 1) 37),Z3339,Z4087⟩,⟨Z971,Z2009,Z3617,Z971⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z982,Z2022,Z3649⟩,⟨Z187,(R u85 Z1171 85),(R (R Z2483 u108 108) u110 110),Z3902⟩,⟨Z566,(R u85 Z1475 85),(R u56 Z2863 56),Z3991⟩,⟨Z790,(R u106 (R u98 Z1753 98) 106),Z3384,Z4099⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),(R Z1039 u116 116),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3747⟩,⟨Z333,(R u57 Z1239 57),(R (R Z2646 u113 113) u123 123),Z3926⟩,⟨Z621,Z1519,(R u57 Z3112 57),Z4013⟩,⟨Z818,Z1801,Z3452,(R Z4130 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1077 21),Z2383,Z3832⟩,⟨(R u1 Z408 1),(R (R Z1340 u74 74) u122 122),(R u52 Z2663 52),Z3945⟩,⟨(R (R Z719 u74 74) u110 110),(R u32 Z1560 32),(R (R Z3236 u59 59) u64 64),Z4033⟩,⟨Z903,(R u37 Z1907 37),Z3515,Z4148⟩⟩,⟨⟨Z164,Z1129,Z2416,Z3876⟩,⟨Z520,Z1424,Z2796,Z3967⟩,⟨Z763,(R Z1603 u96 96),Z3318,Z4056⟩,⟨Z941,(R u37 Z1972 37),Z3577,Z941⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z989,(R u56 Z2031 56),Z3663⟩,⟨Z285,(R u32 Z1190 32),(R (R Z2487 u108 108) u110 110),Z3910⟩,⟨(R (R Z589 u28 28) u44 44),Z1500,(R (R u56 Z2883 56) u64 64),(R Z3998 u107 107)⟩,⟨(R u32 Z794 32),(R u98 Z1757 98),Z3415,Z4106⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1046 21),(R u37 Z2278 37),Z3758⟩,⟨Z344,(R u57 Z1251 57),(R u52 Z2651 52),Z3932⟩,⟨(R (R (R Z670 u69 69) u73 73) u109 109),Z1543,(R (R Z3179 u58 58) u64 64),Z4017⟩,⟨Z830,(R (R Z1840 u34 34) u44 44),Z3465,Z4134⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1083 21),Z2389,Z3854⟩,⟨Z465,(R (R Z1365 u28 28) u59 59),(R u52 Z2667 52),Z3952⟩,⟨Z724,Z1566,(R (R Z3260 u123 123) u125 125),(R Z4040 u107 107)⟩,⟨Z922,(R u101 (R u98 Z1932 98) 101),Z3522,Z4153⟩⟩,⟨⟨Z175,(R u21 Z1140 21),(R (R Z2429 u107 107) u109 109),Z3881⟩,⟨Z528,Z1434,(R Z2803 u120 120),Z3973⟩,⟨Z772,(R u32 (R Z1627 u28 28) 32),Z3323,Z4060⟩,⟨Z954,(R u101 Z1987 101),Z3591,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1017,Z2048,Z3670⟩,⟨Z290,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3917⟩,⟨Z599,Z1507,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4002⟩,⟨Z804,Z1770,Z3432,Z4111⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1061 85),Z2339,Z3762⟩,⟨Z379,(R (R Z1311 u28 28) u58 58),(R u52 Z2655 52),Z3937⟩,⟨Z683,(R Z1547 u96 96),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4024 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z3495,Z4139⟩⟩,⟨⟨Z148,(R u85 Z1106 85),Z2394,Z3861⟩,⟨Z476,Z1384,(R u37 (R u21 Z2720 21) 37),Z3958⟩,⟨Z737,Z1591,Z3293,Z4044⟩,⟨Z926,(R u101 (R u98 Z1938 98) 101),Z3563,Z4159⟩⟩,⟨⟨Z179,(R u85 Z1156 85),(R (R Z2458 u44 44) u64 64),Z3886⟩,⟨Z533,(R Z1441 u96 96),(R u56 Z2815 56),Z3979⟩,⟨Z777,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3331,Z4079⟩,⟨Z968,(R u101 Z1997 101),Z3614,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1029,(R Z2058 u120 120),Z3722⟩,⟨(R Z298 u69 69),Z1214,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3921⟩,⟨(R (R Z615 u74 74) u108 108),(R u32 Z1514 32),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4007⟩,⟨Z810,Z1785,Z3437,(R Z4125 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1066 85),Z2349,Z3823⟩,⟨Z402,(R (R Z1336 u89 89) u122 122),(R u56 (R u52 Z2659 52) 56),Z3941⟩,⟨Z692,(R u32 Z1556 32),Z3211,Z4028⟩,⟨Z894,(R u101 Z1889 101),Z3505,Z4143⟩⟩,⟨⟨Z156,(R u85 Z1110 85),Z2400,Z3868⟩,⟨Z515,(R Z1392 u123 123),(R u56 Z2764 56),Z3962⟩,⟨Z751,Z1597,(R (R Z3314 u96 96) u120 120),Z4049⟩,⟨Z932,(R u37 Z1960 37),Z3570,Z4166⟩⟩,⟨⟨Z183,(R u85 Z1167 85),Z2469,Z3898⟩,⟨Z555,Z1447,Z2851,Z3983⟩,⟨(R u32 Z785 32),(R u106 (R u98 Z1749 98) 106),Z3341,Z4089⟩,⟨Z972,Z2011,Z3618,Z972⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z983,(R u56 Z2025 56),Z3651⟩,⟨(R Z268 u5 5),Z1180,(R (R Z2484 u108 108) u110 110),Z3906⟩,⟨Z567,(R u85 Z1481 85),(R u56 Z2869 56),Z3993⟩,⟨(R u32 Z791 32),(R u98 Z1754 98),Z3395,Z4101⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R Z1040 u116 116),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3752⟩,⟨Z334,(R u57 Z1242 57),(R u56 (R u52 Z2648 52) 56),Z3928⟩,⟨(R Z644 u5 5),Z1532,(R u57 Z3117 57),Z4014⟩,⟨Z821,Z1810,Z3456,(R Z4131 u107 107)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),Z2385,Z3833⟩,⟨(R u1 Z417 1),Z1341,(R u56 (R u52 Z2664 52) 56),Z3947⟩,⟨(R (R Z720 u74 74) u110 110),(R u32 Z1561 32),Z3246,Z4034⟩,⟨Z906,(R u37 Z1908 37),Z3517,Z4149⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2417,Z3878⟩,⟨Z521,Z1428,Z2797,Z3969⟩,⟨Z765,(R u32 Z1608 32),Z3319,Z4057⟩,⟨Z944,(R u37 Z1973 37),Z3578,Z944⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z990,Z2042,Z3665⟩,⟨Z287,(R u56 (R u32 Z1191 32) 56),Z2511,Z3911⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1501 32),(R u57 Z2925 57),Z3999⟩,⟨Z795,(R u106 (R u98 Z1758 98) 106),Z3417,Z4107⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1052 21),(R u37 Z2285 37),Z3759⟩,⟨Z346,Z1288,(R u56 (R u52 Z2652 52) 56),Z3933⟩,⟨Z671,Z1544,(R (R Z3180 u58 58) u64 64),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),(R u98 Z1845 98),Z3467,Z4135⟩⟩,⟨⟨Z139,(R u21 Z1085 21),Z2390,Z3858⟩,⟨Z470,(R (R Z1366 u28 28) u59 59),(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨Z730,Z1571,(R Z3262 u123 123),Z4041⟩,⟨Z923,(R u101 Z1934 101),Z3524,Z4156⟩⟩,⟨⟨Z176,(R u21 Z1142 21),Z2435,Z3882⟩,⟨Z529,Z1435,Z2806,Z3974⟩,⟨Z773,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3325,Z4062⟩,⟨Z956,(R u101 Z1988 101),Z3608,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1020,Z2050,Z3675⟩,⟨Z291,(R u32 Z1199 32),Z2594,Z3918⟩,⟨(R Z612 u74 74),(R u32 Z1511 32),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4003⟩,⟨Z805,Z1773,Z3433,Z4112⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1062 85),Z2343,Z3763⟩,⟨Z395,(R (R Z1312 u28 28) u58 58),(R u52 Z2656 52),Z3938⟩,⟨Z684,(R Z1548 u96 96),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4025⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),Z3496,Z4140⟩⟩,⟨⟨Z149,(R u85 Z1107 85),Z2395,Z3863⟩,⟨(R Z481 u42 42),(R (R Z1389 u89 89) u123 123),(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z742,Z1592,Z3296,Z4045⟩,⟨Z927,(R u101 Z1941 101),Z3564,Z4160⟩⟩,⟨⟨Z180,(R u85 Z1157 85),(R Z2459 u64 64),Z3895⟩,⟨Z543,(R Z1442 u96 96),Z2832,Z3980⟩,⟨(R u32 Z780 32),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3333,(R Z4083 u107 107)⟩,⟨Z969,(R u101 Z1998 101),Z3615,Z969⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1036,(R Z2062 u120 120),Z3724⟩,⟨Z320,Z1220,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3922⟩,⟨(R Z616 u108 108),(R u32 Z1515 32),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4008⟩,⟨Z812,Z1788,Z3439,(R Z4126 u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1068 85),(R Z2351 u42 42),Z3825⟩,⟨Z403,(R (R (R Z1337 u74 74) u89 89) u122 122),(R u56 (R u52 Z2660 52) 56),Z3942⟩,⟨Z694,(R u32 Z1557 32),(R (R Z3232 u59 59) u64 64),Z4029⟩,⟨Z897,(R u101 Z1896 101),Z3509,Z4145⟩⟩,⟨⟨Z158,(R u85 Z1111 85),Z2401,Z3873⟩,⟨Z516,(R (R Z1393 u89 89) u123 123),(R u56 Z2767 56),Z3963⟩,⟨Z753,Z1598,(R (R Z3315 u96 96) u120 120),Z4051⟩,⟨Z933,(R u37 Z1961 37),Z3572,Z4167⟩⟩,⟨⟨Z184,(R u85 Z1168 85),Z2471,Z3899⟩,⟨(R (R Z560 u73 73) u107 107),(R u21 Z1449 21),Z2852,Z3984⟩,⟨Z786,(R u98 Z1750 98),Z3351,Z4091⟩,⟨Z979,Z2016,Z3619,Z979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z985,(R u56 Z2028 56),Z3656⟩,⟨(R Z270 u5 5),Z1182,(R Z2485 u110 110),(R Z3908 u107 107)⟩,⟨Z576,(R u85 Z1487 85),(R u56 (R u52 Z2872 52) 56),Z3994⟩,⟨Z792,(R u106 (R u98 Z1755 98) 106),Z3399,(R Z4104 u107 107)⟩⟩,⟨⟨Z88,(R Z1041 u116 116),(R (R Z2195 u44 44) u59 59),Z3755⟩,⟨Z335,(R u57 Z1245 57),(R u52 Z2649 52),(R Z3930 u107 107)⟩,⟨Z647,Z1533,(R u57 Z3118 57),Z4015⟩,⟨(R Z826 u96 96),(R (R Z1813 u97 97) u107 107),Z3458,(R Z4132 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),Z2387,Z3835⟩,⟨Z460,(R (R Z1363 u28 28) u59 59),(R u56 (R u52 Z2665 52) 56),Z3949⟩,⟨(R (R Z722 u74 74) u110 110),(R u32 Z1562 32),(R (R Z3258 u123 123) u125 125),Z4036⟩,⟨Z920,(R u37 Z1913 37),Z3519,Z4151⟩⟩,⟨⟨Z173,(R u21 Z1131 21),Z2418,Z3879⟩,⟨Z522,Z1429,Z2799,(R Z3971 u107 107)⟩,⟨Z767,(R u32 Z1609 32),Z3321,Z4058⟩,⟨Z945,(R u101 Z1985 101),Z3579,Z945⟩⟩⟩,⟨⟨⟨Z35,Z992,Z2044,Z3666⟩,⟨Z288,(R u32 Z1193 32),Z2541,Z3915⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1503 32),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4000⟩,⟨(R u32 Z796 32),(R u98 (R Z1761 u97 97) 98),Z3418,Z4108⟩⟩,⟨⟨(R u1 Z99 1),(R u21 (R Z1059 u5 5) 21),Z2332,Z3760⟩,⟨Z353,Z1305,(R u56 (R u52 Z2653 52) 56),Z3934⟩,⟨Z678,Z1545,(R (R Z3181 u58 58) u64 64),Z4020⟩,⟨(R u21 (R u1 Z842 1) 21),(R u98 Z1848 98),Z3488,Z4136⟩⟩,⟨⟨Z141,(R u85 Z1103 85),Z2391,Z3859⟩,⟨Z471,Z1372,(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨Z735,Z1572,(R (R Z3263 u123 123) u125 125),Z4042⟩,⟨Z924,(R u101 Z1935 101),Z3525,Z4157⟩⟩,⟨⟨Z177,(R u21 Z1143 21),Z2439,Z3883⟩,⟨Z531,Z1436,(R u56 Z2811 56),Z3975⟩,⟨Z774,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3327,Z4063⟩,⟨Z959,(R u101 Z1995 101),Z3610,Z959⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1023,Z2052,Z3716⟩,⟨Z293,(R u56 (R u32 Z1200 32) 56),Z2613,Z3919⟩,⟨(R (R Z613 u74 74) u108 108),(R u32 Z1512 32),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4004⟩,⟨Z807,Z1774,Z3434,Z4113⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1064 85),Z2344,Z3764⟩,⟨Z400,(R Z1313 u58 58),(R u52 Z2657 52),Z3939⟩,⟨Z689,Z1553,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4026⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z3500,Z4141⟩⟩,⟨⟨Z150,(R u85 Z1108 85),Z2398,Z3864⟩,⟨(R Z484 u42 42),(R (R Z1390 u89 89) u123 123),(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z747,Z1595,Z3302,Z4047⟩,⟨Z929,Z1958,Z3566,Z4161⟩⟩,⟨⟨Z181,(R u85 Z1159 85),(R (R Z2460 u44 44) u64 64),Z3896⟩,⟨Z544,(R Z1443 u96 96),Z2849,Z3981⟩,⟨(R u32 Z783 32),(R u37 (R u1 Z1672 1) 37),Z3337,Z4085⟩,⟨Z970,(R u101 Z2000 101),Z3616,Z970⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z1037 u116 116),(R Z2063 u120 120),Z3742⟩,⟨(R Z326 u5 5),(R (R Z1230 u96 96) u120 120),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3923⟩,⟨(R (R Z617 u74 74) u108 108),(R u32 Z1516 32),(R u57 Z3106 57),Z4011⟩,⟨Z814,Z1797,Z3446,(R Z4127 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 (R Z1075 u69 69) 85),(R Z2354 u42 42),Z3829⟩,⟨Z404,(R (R (R Z1338 u74 74) u89 89) u122 122),(R u52 Z2661 52),Z3943⟩,⟨Z697,(R u32 Z1558 32),(R (R Z3233 u59 59) u64 64),Z4031⟩,⟨Z898,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3510,Z4146⟩⟩,⟨⟨Z159,(R u85 Z1112 85),Z2402,Z3874⟩,⟨Z518,Z1422,(R u56 Z2768 56),Z3964⟩,⟨Z757,Z1599,(R (R Z3316 u96 96) u120 120),Z4053⟩,⟨Z934,(R u37 Z1969 37),Z3574,Z934⟩⟩,⟨⟨Z185,(R u85 Z1169 85),Z2481,Z3900⟩,⟨(R (R Z564 u73 73) u107 107),(R u21 Z1461 21),(R Z2855 u120 120),Z3985⟩,⟨(R u32 Z787 32),(R u98 Z1751 98),Z3353,Z4092⟩,⟨Z980,(R u56 Z2019 56),Z3620,Z980⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
