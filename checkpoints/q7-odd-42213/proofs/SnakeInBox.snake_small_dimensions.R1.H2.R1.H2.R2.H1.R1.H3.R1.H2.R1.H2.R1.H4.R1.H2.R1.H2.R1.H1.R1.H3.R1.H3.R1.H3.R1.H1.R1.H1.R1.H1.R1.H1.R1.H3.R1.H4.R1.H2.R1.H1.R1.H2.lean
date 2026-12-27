import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2601279 : Store4 := (node (node (node (node (node (lf 57349) (lf 680003) (lf 62129856700463) (lf 15033761888)) (node (lf 6493974569610265067656) (lf 14027448463) (lf 141304358887615) (lf 6493974569610265067656)) (node (lf 123705863938193) (lf 68725987057755) (lf 3326247) (lf 123705863938193)) (node (lf 132504104607913) (lf 9445746397716005191840) (lf 3375461) (lf 132504104607913))) (node (node (lf 2483200005) (lf 5839118407) (lf 1974385) (lf 12886392896)) (node (lf 5704491029) (lf 101553901350691461298487312) (lf 141304224686305) (lf 5704491029)) (node (lf 127005875364007) (lf 105181121531399715726917660) (lf 3277119) (lf 127005875364007)) (node (lf 12953510057) (lf 13208337187768711561254) (lf 3375473) (lf 12953510057))) (node (node (lf 1122313) (lf 1477237857080344584) (lf 811091) (lf 12885778496)) (node (lf 14429642887) (lf 1531274456545771588) (lf 3326211) (lf 14429642887)) (node (lf 7315267629) (lf 53332690034775) (lf 3162443) (lf 7315267629)) (node (lf 35738221977629) (lf 132506789404841) (lf 3473789) (lf 35738221977629))) (node (node (lf 1171471) (lf 14832771277) (lf 8523833435) (lf 16644882534)) (node (lf 1286173) (lf 122060220711062) (lf 3408153) (lf 1286173)) (node (lf 12819226767) (lf 17114603743) (lf 3408215) (lf 12819226767)) (node (lf 140200551866551) (lf 110016824881924623630434348) (lf 116558702215196) (lf 140200551866551)))) (node (node (node (lf 1204357) (lf 1613893) (lf 110621361578709332567638062) (lf 1925288)) (node (lf 7674638256168252850312) (lf 16040714383) (lf 1153061708313116862) (lf 7674638256168252850312)) (node (lf 1351717) (lf 68725718605853) (lf 3260715) (lf 1351717)) (node (lf 1482805) (lf 6913040483) (lf 3506533) (lf 1482805))) (node (node (lf 1543577607) (lf 56630687948871) (lf 13577312605488510795824) (lf 14362787926)) (node (lf 46732801187861) (lf 132506252353741) (lf 9482770506747171700928) (lf 46732801187861)) (node (lf 11342749833) (lf 123709890977949) (lf 3408193) (lf 11342749833)) (node (lf 16711590057) (lf 130857454854342) (lf 3482023) (lf 16711590057))) (node (node (lf 139273) (lf 12175328519692063703106) (lf 2072825) (lf 139650862661696)) (node (lf 153933104447496) (lf 1531274456545656852) (lf 3482023) (lf 153933104447496)) (node (lf 15906349229) (lf 69825498701903) (lf 3293515) (lf 15906349229)) (node (lf 68723570810925) (lf 893035) (lf 3383707) (lf 68723570810925))) (node (node (lf 11745239183) (lf 5436465223) (lf 1711436586065690716) (lf 16644964464)) (node (lf 8117414157133615939732) (lf 136904298930389) (lf 3522841) (lf 8117414157133615939732)) (node (lf 35737416622097) (lf 140202699579599) (lf 3178845) (lf 35737416622097)) (node (lf 17114325175) (lf 132507057823917) (lf 1376419) (lf 17114325175)))) (node (node (node (lf 1335431) (lf 5704818693) (lf 140203907735759) (lf 17047027838)) (node (lf 82814444134824463330082835) (lf 7583965263) (lf 141304359002337) (lf 82814444134824463330082835)) (node (lf 95119098552453) (lf 68725987057741) (lf 3211569) (lf 95119098552453)) (node (lf 1387141674136125460) (lf 13134568226422340206660) (lf 3457383) (lf 1387141674136125460))) (node (node (lf 4764917767) (lf 118211393151111) (lf 9445818464107210014928) (lf 1491051)) (node (lf 1237015) (lf 1080987069898670284) (lf 9482761497348356702400) (lf 1237015)) (node (lf 10994736881380318609442) (lf 123709890928797) (lf 3522881) (lf 10994736881380318609442)) (node (lf 4228341787) (lf 130857387475110) (lf 3252619) (lf 4228341787))) (node (node (lf 42333143965709) (lf 1679437) (lf 2072805) (lf 139652204838996)) (node (lf 18790645768) (lf 1540282755446358086) (lf 3244301) (lf 18790645768)) (node (lf 4228259887) (lf 123710025195735) (lf 3178833) (lf 4228259887)) (node (lf 9298023808194401697964) (lf 1941613) (lf 3506559) (lf 9298023808194401697964))) (node (node (lf 13892968591) (lf 7449731143) (lf 1711436585126035516) (lf 139654889193596)) (node (lf 999887088542466190) (lf 1794139) (lf 3490077) (lf 999887088542466190)) (node (lf 62126769446929) (lf 1843297) (lf 3318163) (lf 62126769446929)) (node (lf 1441187619047702576) (lf 139104127590605) (lf 2031779) (lf 1441187619047702576)))) (node (node (node (lf 873787397950718084) (lf 97926681115943859833552900) (lf 9372026984762366017710) (lf 12080472116)) (node (lf 3556941843) (lf 62128917192781) (lf 141304358969537) (lf 3556941843)) (node (lf 100617059377319) (lf 51132995575837) (lf 3473717) (lf 100617059377319)) (node (lf 12282290327) (lf 1062977070777794724) (lf 3309933) (lf 12282290327))) (node (node (lf 11208417415) (lf 4765294601) (lf 9445818463007429755056) (lf 16912924796)) (node (lf 12282159251) (lf 5704933395) (lf 3227907) (lf 12282159251)) (node (lf 1053944579064430754) (lf 121510330736797) (lf 3408201) (lf 1053944579064430754)) (node (lf 35738222026805) (lf 7584161895) (lf 3375485) (lf 35738222026805))) (node (node (lf 95118293082253) (lf 7315497029) (lf 2040025) (lf 16644833376)) (node (lf 10537361555) (lf 122060287959238) (lf 3391763) (lf 10537361555)) (node (lf 7449600047) (lf 140202833862871) (lf 3473749) (lf 7449600047)) (node (lf 69823350956091) (lf 68727060930605) (lf 16644177936) (lf 69823350956091))) (node (node (lf 10035389090457605750792) (lf 100949364644900102929432590) (lf 1720444884832075870) (lf 10035389090457605750792)) (node (lf 999903581216882830) (lf 8255135771) (lf 3326245) (lf 999903581216882830)) (node (lf 132503030849681) (lf 193520556818512) (lf 3473761) (lf 132503030849681)) (node (lf 175926223028272) (lf 69826572574823) (lf 1376323) (lf 175926223028272))))) (node (node (node (node (lf 155653) (lf 811075) (lf 69826438291535) (lf 15302197348)) (node (lf 7674566190327676371080) (lf 14966972615) (lf 140754603065566) (lf 7674566190327676371080)) (node (lf 303139) (lf 53332555816989) (lf 3162411) (lf 303139)) (node (lf 132503030800529) (lf 9445746397716005126304) (lf 3391845) (lf 132503030800529))) (node (node (lf 4630814725) (lf 6912860231) (lf 62129856946225) (lf 1491011)) (node (lf 3556941829) (lf 132506252353743) (lf 141304224555201) (lf 3556941829)) (node (lf 8486285992611741450374) (lf 105181121517887267174711324) (lf 3326271) (lf 8486285992611741450374)) (node (lf 16711688375) (lf 13208364209916567142438) (lf 3408241) (lf 16711688375))) (node (node (lf 73735) (lf 1477237857751449608) (lf 811059) (lf 131954281152576)) (node (lf 14429905047) (lf 1531274456545771540) (lf 3350935) (lf 14429905047)) (node (lf 4094009381) (lf 69825498701915) (lf 3195211) (lf 4094009381)) (node (lf 68723839311925) (lf 132506789388457) (lf 3506557) (lf 68723839311925))) (node (node (lf 1216014783430647814) (lf 15906513101) (lf 8523833403) (lf 16107044971)) (node (lf 10478164998020038606868) (lf 123709622509781) (lf 3424537) (lf 10478164998020038606868)) (node (lf 16040583343) (lf 140202699612375) (lf 3424599) (lf 16040583343)) (node (lf 17114325179) (lf 110016824868412175078228012) (lf 117658213859356) (lf 17114325179)))) (node (node (node (lf 1335429) (lf 5704884293) (lf 140203907735783) (lf 16107503728)) (node (lf 7674638256168252833928) (lf 8781650092566125265038) (lf 140203706269886) (lf 7674638256168252833928)) (node (lf 55528894341157) (lf 53332555767885) (lf 3309867) (lf 55528894341157)) (node (lf 33538661834789) (lf 1876069) (lf 3359079) (lf 33538661834789))) (node (node (lf 4764803079) (lf 47834057990151) (lf 13577312605488242360368) (lf 15033876576)) (node (lf 117108525670547) (lf 123709085556881) (lf 9482770506747171569856) (lf 117108525670547)) (node (lf 15637815465) (lf 121510733455517) (lf 3440961) (lf 15637815465)) (node (lf 16711688361) (lf 130857454854310) (lf 3539313) (lf 16711688361))) (node (node (lf 92918464454791) (lf 1679555) (lf 2040037) (lf 2031683)) (node (lf 18790662164) (lf 990910679573102740) (lf 3514795) (lf 18790662164)) (node (lf 8707709976289488437388) (lf 69825364451415) (lf 3342667) (lf 8707709976289488437388)) (node (lf 68723570810909) (lf 909419) (lf 3408255) (lf 68723570810909))) (node (node (lf 13892722831) (lf 6376005711) (lf 1711436586065690684) (lf 139654083887216)) (node (lf 8117414157133615939724) (lf 136354006221012) (lf 3293467) (lf 8117414157133615939724)) (node (lf 62126769446959) (lf 14967038159) (lf 3277149) (lf 62126769446959)) (node (lf 17114325167) (lf 139104396091597) (lf 1490979) (lf 17114325167)))) (node (node (node (lf 1597575) (lf 6778560517) (lf 140203907735727) (lf 12215287860)) (node (lf 84672462880915) (lf 62128917192783) (lf 141304359002305) (lf 84672462880915)) (node (lf 125905692598437) (lf 53332555702301) (lf 3375413) (lf 125905692598437)) (node (lf 1387137825643986964) (lf 13134568226422340206628) (lf 3506535) (lf 1387137825643986964))) (node (node (lf 13355786375) (lf 127008023044231) (lf 9445818464107210014896) (lf 1925302)) (node (lf 5838659603) (lf 1080978823360118928) (lf 3162371) (lf 5838659603)) (node (lf 1433773) (lf 139103322218701) (lf 3547567) (lf 1433773)) (node (lf 8254873627) (lf 1908841) (lf 3449251) (lf 8254873627))) (node (node (lf 9887797121270329483268) (lf 6241787981) (lf 2072789) (lf 131955757547606)) (node (lf 1269787) (lf 1540282755446358038) (lf 3293453) (lf 1269787)) (node (lf 7449485359) (lf 140202833862875) (lf 3375445) (lf 7449485359)) (node (lf 9298023808194401697948) (lf 68727060930661) (lf 3539327) (lf 9298023808194401697948))) (node (node (lf 927837190414786694) (lf 5302181903) (lf 1153060608667254972) (lf 927837190414786694)) (node (lf 999903581619568790) (lf 6376104027) (lf 3522845) (lf 999903581619568790)) (node (lf 11216124826914795126800) (lf 53332690051153) (lf 3375457) (lf 11216124826914795126800)) (node (lf 1441187619047702576) (lf 139104127590573) (lf 12080971828) (lf 1441187619047702576)))) (node (node (node (lf 2483101701) (lf 125908377247941) (lf 8855513644349823500462) (lf 131953475846196)) (node (lf 5704425491) (lf 7584096337) (lf 141304358904033) (lf 5704425491)) (node (lf 127005338443943) (lf 68725718556701) (lf 3506485) (lf 127005338443943)) (node (lf 104465886920854) (lf 1892455) (lf 3211631) (lf 104465886920854))) (node (node (lf 13355901063) (lf 5436399625) (lf 1007715) (lf 17047142526)) (node (lf 14429642899) (lf 6107619411) (lf 3252619) (lf 14429642899)) (node (lf 1417261) (lf 139103053717661) (lf 3424585) (lf 1417261)) (node (lf 68723839311931) (lf 7584161893) (lf 3391869) (lf 68723839311931))) (node (node (lf 112710479126669) (lf 7315628109) (lf 8523849851) (lf 16644866148)) (node (lf 12550643867) (lf 122060287959190) (lf 3277079) (lf 12550643867)) (node (lf 91277957943850287122137102) (lf 15101321431) (lf 3490133) (lf 91277957943850287122137102)) (node (lf 69823350956079) (lf 68726792429645) (lf 11275567132) (lf 69823350956079))) (node (node (lf 10035389090457605734408) (lf 14027448519) (lf 1720444884832075838) (lf 10035389090457605734408)) (node (lf 10805813393) (lf 122060556427418) (lf 3211559) (lf 10805813393)) (node (lf 97318390276241) (lf 193520556802128) (lf 3490145) (lf 97318390276241)) (node (lf 175926223011888) (lf 62129856897103) (lf 1597608) (lf 175926223011888))))) (node (node (node (node (lf 9518817198302440767492) (lf 1614019) (lf 69826438291503) (lf 15436415078)) (node (lf 7674638247921714299016) (lf 16040714439) (lf 140754603065534) (lf 7674638247921714299016)) (node (lf 319523) (lf 68725718605909) (lf 3195179) (lf 319523)) (node (lf 3959857203) (lf 9445746397715736690848) (lf 3424613) (lf 3959857203))) (node (node (lf 13221601413) (lf 6912925767) (lf 13577312605488510992464) (lf 1597622)) (node (lf 5704425477) (lf 123709085573265) (lf 141303956250849) (lf 5704425477)) (node (lf 11879653543) (lf 123709890978005) (lf 3350935) (lf 11879653543)) (node (lf 16711606441) (lf 128108608413863) (lf 3441009) (lf 16711606441))) (node (node (lf 1140924421) (lf 1477237857751433224) (lf 679987) (lf 16644571200)) (node (lf 963870385950048390) (lf 1531270608053633044) (lf 3416479) (lf 963870385950048390)) (node (lf 7315234853) (lf 53332690001999) (lf 3244363) (lf 7315234853)) (node (lf 68723839311917) (lf 136905372803241) (lf 3539325) (lf 68723839311917))) (node (node (lf 9731956871) (lf 13758931085) (lf 2072701) (lf 2031723)) (node (lf 10478164998020038557708) (lf 136903762043093) (lf 3473689) (lf 10478164998020038557708)) (node (lf 16040452239) (lf 14967070935) (lf 3473751) (lf 16040452239)) (node (lf 12819292335) (lf 139104396091621) (lf 16644276252) (lf 12819292335)))) (node (node (node (lf 1597573) (lf 6778626117) (lf 132507192058063) (lf 2031784)) (node (lf 1812127763) (lf 1712209) (lf 141304359002361) (lf 1812127763)) (node (lf 55528894275589) (lf 68725987057749) (lf 3326251) (lf 55528894275589)) (node (lf 29140480991253) (lf 59930430971973) (lf 3408231) (lf 29140480991253))) (node (node (lf 1543626759) (lf 56630687883271) (lf 13577312604388730732592) (lf 15302312036)) (node (lf 117108525670533) (lf 132505178579089) (lf 9482770506746634698944) (lf 117108525670533)) (node (lf 8560081976655523119240) (lf 139103053766813) (lf 3473729) (lf 8560081976655523119240)) (node (lf 105565331554472) (lf 127558852591782) (lf 3359091) (lf 105565331554472))) (node (node (lf 92918464454789) (lf 1794255) (lf 2040021) (lf 2031811)) (node (lf 153933104447496) (lf 1761367) (lf 3547567) (lf 153933104447496)) (node (lf 1433647) (lf 69825364418639) (lf 3359055) (lf 1433647)) (node (lf 139100906021021) (lf 1007723) (lf 3441023) (lf 139100906021021))) (node (node (lf 11745222791) (lf 7449747535) (lf 1711436586065559612) (lf 16913465468)) (node (lf 8117414157133615890572) (lf 136354476007638) (lf 3326235) (lf 8117414157133615890572)) (node (lf 35737416605713) (lf 17114587351) (lf 3342685) (lf 35737416605713)) (node (lf 1581121) (lf 139104396091565) (lf 1491107) (lf 1581121)))) (node (node (node (lf 1335443) (lf 55531042086981) (lf 140203773452495) (lf 105565196386356)) (node (lf 1220629) (lf 6510223437) (lf 141304358969585) (lf 1220629)) (node (lf 1324083581831888902) (lf 68725987057693) (lf 3391797) (lf 1324083581831888902)) (node (lf 1387141674136010772) (lf 13134550210374361710628) (lf 3178861) (lf 1387141674136010772))) (node (node (lf 11208351879) (lf 963883583311200390) (lf 8892402629997261095088) (lf 16107618416)) (node (lf 5838659591) (lf 5839167571) (lf 3187075) (lf 5838659591)) (node (lf 1532077) (lf 123709890863261) (lf 3227973) (lf 1532077)) (node (lf 12685107355) (lf 62129454243941) (lf 3187075) (lf 12685107355))) (node (node (lf 86321394720901) (lf 7315529805) (lf 1876181) (lf 16644751446)) (node (lf 1270064576834273307) (lf 1540278906820018198) (lf 3211535) (lf 1270064576834273307)) (node (lf 7449468967) (lf 15101321435) (lf 3391829) (lf 7449468967)) (node (lf 9298023808193998979228) (lf 62129722662989) (lf 11275468816) (lf 9298023808193998979228))) (node (node (lf 1187857) (lf 7449862223) (lf 2089087) (lf 1187857)) (node (lf 999903581619568782) (lf 6241869907) (lf 3178789) (lf 999903581619568782)) (node (lf 97318524493969) (lf 1585320401457348688) (lf 3408225) (lf 97318524493969)) (node (lf 175926223028284) (lf 139104127393965) (lf 1491112) (lf 175926223028284)))) (node (node (node (lf 4630585349) (lf 954875284410613892) (lf 9372026984762365821102) (lf 16644472884)) (node (lf 1946329093) (lf 6510223377) (lf 141304224751841) (lf 1946329093)) (node (lf 127005875314855) (lf 68725718491165) (lf 3522869) (lf 127005875314855)) (node (lf 12282405033) (lf 13208364209916567371846) (lf 3285391) (lf 12282405033))) (node (node (lf 13356032135) (lf 1477237857751449668) (lf 1007699) (lf 117660629778496)) (node (lf 118209782145171) (lf 5839151123) (lf 3260675) (lf 118209782145171)) (node (lf 3288703013) (lf 139103053652125) (lf 3457353) (lf 3288703013)) (node (lf 68723570860085) (lf 128108608659625) (lf 3416479) (lf 68723570860085))) (node (node (lf 112711552868493) (lf 7315496973) (lf 8389615707) (lf 139653278580836)) (node (lf 14698127515) (lf 118761685827734) (lf 3326231) (lf 14698127515)) (node (lf 11745419407) (lf 140202833862863) (lf 3539285) (lf 11745419407)) (node (lf 1432213954964701230) (lf 68726792429613) (lf 98966515908636) (lf 1432213954964701230))) (node (node (lf 114908697059469) (lf 14966989007) (lf 1720444884831944766) (lf 114908697059469)) (node (lf 15100813469) (lf 1810525) (lf 3227943) (lf 15100813469)) (node (lf 132503030833321) (lf 9445746397716005191888) (lf 3514795) (lf 132503030833321)) (node (lf 565315) (lf 69826572574799) (lf 14228455508) (lf 565315))))) (node (node (node (node (lf 1106053) (lf 1630403) (lf 110620845065368920025317422) (lf 1376363)) (node (lf 7674638256168252850316) (lf 13893165199) (lf 140754602934462) (lf 7674638256168252850316)) (node (lf 1368227) (lf 51133398294557) (lf 3244331) (lf 1368227)) (node (lf 3557187603) (lf 9445746396616225063072) (lf 3457381) (lf 3557187603))) (node (node (lf 11074183301) (lf 5839052807) (lf 13577312605488510992432) (lf 14228570196)) (node (lf 5704687637) (lf 132505178595473) (lf 141303956250817) (lf 5704687637)) (node (lf 15637749927) (lf 139103322218715) (lf 3375425) (lf 15637749927)) (node (lf 16711688373) (lf 131407143297191) (lf 3457393) (lf 16711688373))) (node (node (lf 73733) (lf 647245) (lf 1666398938913718322) (lf 138551351017536)) (node (lf 1543675913) (lf 12544200348022960848916) (lf 3449251) (lf 1543675913)) (node (lf 7315234829) (lf 69825498701911) (lf 3260747) (lf 7315234829)) (node (lf 68723839311901) (lf 1117024664621449384) (lf 3359103) (lf 68723839311901))) (node (node (lf 113809185431687) (lf 8707854109071898083468) (lf 68726792364093) (lf 2031851)) (node (lf 8117288054694580748428) (lf 136904298930391) (lf 3490073) (lf 8117288054694580748428)) (node (lf 1450033) (lf 17114587355) (lf 3539287) (lf 1450033)) (node (lf 140200551833775) (lf 132507057823949) (lf 1376291) (lf 140200551833775)))) (node (node (node (lf 1204359) (lf 6778691653) (lf 132507192058031) (lf 16912810108)) (node (lf 5570224147) (lf 6510223439) (lf 141304359002353) (lf 5570224147)) (node (lf 10773348923200854310916) (lf 53332555767837) (lf 3522863) (lf 10773348923200854310916)) (node (lf 1387141674136125476) (lf 59930430971941) (lf 3424615) (lf 1387141674136125476))) (node (node (lf 2617434119) (lf 127008023109831) (lf 141303419363537) (lf 15436529766)) (node (lf 954862087049461892) (lf 132506252353681) (lf 9482770504547611443392) (lf 954862087049461892)) (node (lf 385069) (lf 123709890928845) (lf 3506497) (lf 385069)) (node (lf 136352328237236) (lf 1071984270166769830) (lf 3391859) (lf 136352328237236))) (node (node (lf 1155085) (lf 1053962173398220994) (lf 2039989) (lf 16644735060)) (node (lf 18790662152) (lf 52232641372183) (lf 3383707) (lf 18790662152)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 3457359) (lf 3288719399)) (node (lf 139100905906333) (lf 1958123) (lf 3473791) (lf 139100905906333))) (node (node (lf 13892706439) (lf 6375989319) (lf 14020088513050138345532) (lf 17047683198)) (node (lf 10805797015) (lf 136354476007636) (lf 3440925) (lf 10805797015)) (node (lf 62126769446957) (lf 17114587343) (lf 3211615) (lf 62126769446957)) (node (lf 35738356260913) (lf 132507057627309) (lf 2031651) (lf 35738356260913)))) (node (node (node (lf 1597587) (lf 55531042021381) (lf 140203773452463) (lf 125356405981236)) (node (lf 1946329107) (lf 7583965261) (lf 141304358969569) (lf 1946329107)) (node (lf 1324114368157466630) (lf 68725718556749) (lf 3424565) (lf 1324114368157466630)) (node (lf 12819292327) (lf 13134568226422339960868) (lf 3244397) (lf 12819292327))) (node (node (lf 13355835527) (lf 1035941177349128326) (lf 9445818464106941382832) (lf 2031798)) (node (lf 1252047976952643590) (lf 6107603027) (lf 3195139) (lf 1252047976952643590)) (node (lf 1925293) (lf 139103322218653) (lf 3375433) (lf 1925293)) (node (lf 1548349) (lf 7047274597) (lf 3219847) (lf 1548349))) (node (node (lf 95117487743109) (lf 6241755205) (lf 2105593) (lf 138552827412566)) (node (lf 1270064576834265106) (lf 1540282755446259734) (lf 3457297) (lf 1270064576834265106)) (node (lf 4228243471) (lf 123710025162959) (lf 3424597) (lf 4228243471)) (node (lf 1564735) (lf 68727060930637) (lf 12214992912) (lf 1564735))) (node (node (lf 10035244958226898321416) (lf 7449731087) (lf 69826438225983) (lf 10035244958226898321416)) (node (lf 999903581619536014) (lf 6376087635) (lf 3227941) (lf 999903581619536014)) (node (lf 132503030849705) (lf 193520556818524) (lf 3440993) (lf 132503030849705)) (node (lf 1441187619047702576) (lf 1957999) (lf 12886278208) (lf 1441187619047702576)))) (node (node (node (lf 2483134469) (lf 1630279) (lf 9372022478413690945710) (lf 139650057355316)) (node (lf 3557007381) (lf 7583965201) (lf 141304224751809) (lf 3557007381)) (node (lf 127004935774343) (lf 105180088500219139439820828) (lf 3211583) (lf 127004935774343)) (node (lf 16711606453) (lf 13208364209916567371814) (lf 3342703) (lf 16711606453))) (node (node (lf 7305658333200028598407) (lf 1477224662940811272) (lf 1007667) (lf 125357211287616)) (node (lf 12282159239) (lf 1744981) (lf 3293443) (lf 12282159239)) (node (lf 4094042157) (lf 1826911) (lf 3490121) (lf 4094042157)) (node (lf 35738221977645) (lf 136905372803303) (lf 3441021) (lf 35738221977645))) (node (node (lf 112711552966797) (lf 14027432133) (lf 8389615675) (lf 15435915366)) (node (lf 120409073885339) (lf 999917878962077846) (lf 3375385) (lf 120409073885339)) (node (lf 16040452263) (lf 15101321423) (lf 3359063) (lf 16040452263)) (node (lf 12819325111) (lf 110016382146554406048989228) (lf 12215091228) (lf 12819325111))) (node (node (lf 114910844559503) (lf 16040730831) (lf 1720444884026638398) (lf 114910844559503)) (node (lf 15100813457) (lf 53332555817045) (lf 3309863) (lf 15100813457)) (node (lf 132503030833297) (lf 8302034753247350751392) (lf 3539297) (lf 132503030833297)) (node (lf 581699) (lf 69826572574767) (lf 14362673238) (lf 581699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb42339c22505a1 0x15da33ac229068a 0x11f233bc4e30b66 0xad4169467988b6) (w 0x11a421e82c08cf7 0x13242df85590cfb 0xe5c2c28587098e 0xe5e1e9820f0776)) (q (w 0x160a33fc43d08f9 0x1a0e2d186818b7a 0x137c267855f05ad 0x29c0c84685819e) (w 0x1a262e4855e8d0f 0x16f42dd468b8a6e 0x11a4347c5750d1b 0x12140af819a8d23))) (q (q (w 0x7340e7813903ce 0x13d4087415f88e6 0x12ce00284b3096a 0x137a25ac3f908f5) (w 0x1a4e16984f58d12 0xb0a34ac44505a5 0x17242e34697856a 0x168a34dc5b90d33)) (q (w 0x27c0c8469d8d1a 0x1a8622281c10d3f 0x154a351c3890739 0x1a9e2af86a58b92) (w 0x1aa628b85b309dd 0x16b626785ad088d 0x191a355c5bd0a51 0x1922246c499091a)))) (q (q (q (w 0x12362468671093e 0x171c24fc5c90ae5 0x1a9c162464786f2 0x1a9e0f581388ce3) (w 0xde2356c5b30a2d 0x1abe29784cb0af6 0x19b433784930c89 0x16a42b2448d891a)) (q (w 0x16f42aa44938b22 0x157a359c5750d63 0x15d41bd449f893e 0x15ea35ac555098a) (w 0x1aac28a457b8afa 0xbe40d980d68d6f 0x6ce22d847881af 0x13bc17cc5b30aad))) (q (q (w 0xb6a277c0e5058e 0x10f423c46b986b6 0x116c23d46bb85a2 0x1afe2e485268d7b) (w 0x171c267852703f1 0x13c626584f08d83 0x1124361c4530c9d 0x6060c084328d8b)) (q (w 0x1522341c6830859 0x4c4124850b0ae2 0x1b2622785f28d8f 0x9de13982770d75) (w 0x143609884c30a19 0x137235dc3f908fd 0x16f428a44dd8986 0x17c432680188d97))))) (q (q (q (q (w 0x1b361f584728c9b 0x15f428d46cf867a 0x1562369c55b0da3 0xb1436ac5870b52) (w 0x36404946d7872a 0x78409c40938156 0x1afe35f85c683c3 0xb2236cc6c108fd)) (q (w 0x15f42ad46b58d6a 0x1b761e884728db7 0xdf22c5c5c90b15 0x111416246df8666) (w 0x142e28581308dc3 0x12d2371c285083d 0x1ab42df44b58d82 0x1b062d985be8d5b))) (q (q (w 0x654372c6ad08d9 0x1aae35585ba8dcf 0x4742fe46e983ea 0x1bb622281908dd7) (w 0x17342b1c5b30ac5 0x16cc29d46ef85a2 0x90c379c5770de3 0x12e237bc3790deb)) (q (w 0x1428386f98b62 0x1437c85448df7 0x1a441ba46f98492 0x1bf6347846c8d23) (w 0x16c42a246ff86f6 0x1c0e1a382d08e03 0x8f42aa85bd0a71 0x37419682fa8e0b)))) (q (q (q (w 0x7340e781388e0f 0x130626184c0839b 0xb04261c4410721 0x160e26285550b06) (w 0x157c267857306ed 0x2a416144cf85a2 0x116c2364709861e 0x1c36347837a8e17)) (q (w 0xdda387c20f0c7d 0x81c11a47118d66 0xf41b68283046b 0x1c4e0d585f48507) (w 0xf4c31a47158c42 0x1adc0fa47178c5a 0xa6c1bd47198322 0x9ec1f7824e8e37))) (q (q (w 0x1c7610384370866 0xa0e1d382830905 0x121237ec6fd06ed 0x1bac3134197832e) (w 0x1c86355846a8e3f 0x17d2391c1c303f6 0xf6423547258346 0x14fe2be853e8e4f)) (q (w 0x1c7a274c4cd09d1 0x83c164471f889a 0x6060c087168e53 0x1772395c20f0581) (w 0xa341bd45dd8142 0x4740d486128e5b 0x1cc608e86128e5f 0x1ca217cc2f90b7d)))))) (q (q (q (q (q (w 0x1cce2df84c70aae 0x156c236843d0585 0x146c26384cb0b7e 0x1ccc31644cb8a2e) (w 0xc340e1846d0a2f 0x18b22adc45b014e 0x29c28b47338e52 0x12ec25c80048a2f)) (q (w 0xf440c086208973 0x116c2ad851708d2 0x47418683a7074a 0x6a4398844b0c76) (w 0x155c1614181823a 0x6442df8445098e 0x34225dc4cb08da 0x604308451789c2))) (q (q (w 0x10c22adc71f0506 0x182c11e8731851a 0x11a41e883d3071e 0x131426385390b7e) (w 0x83c16485550aae 0x10c239ac44b0c06 0x16fc23483d10e5a 0x155c26284c70aea)) (q (w 0xe5c164860b0aaa 0xe5e053830d041e 0xe5c218c44b0c05 0x29c2ad845b0e6a) (w 0xc341d383a5043e 0xe5e141871f0302 0x17d21d2c0db01e5 0xe5c364455b833e)))) (q (q (q (w 0x606141871f0302 0x12ea141c20f0c2d 0x17cc1cbc0a70386 0x14342cf471f861a) (w 0x1cb6107862c8b3f 0x1cbc22d855b0e3d 0x156e186845b072e 0x186a12cc25908d1)) (q (w 0x185c30a83d3094e 0x1336266851c8e3f 0x1c5c26385bf08d1 0x188439984a70aae) (w 0x155e37d8130898f 0x131437dc5390479 0x186c2dd83bb0536 0x1c7c14184a708d2))) (q (q (w 0x131a30ac30d0c2a 0x116c30a80a7061a 0x17da263c21f0302 0x131c08e86158346) (w 0x18fc0d58602898f 0x131e225855b098e 0x10fc265c4cb0321 0xe5c0e180a70e2f)) (q (w 0x1c7e24a8648872f 0xa6c10787050591 0x1976335865d0776 0x14f41dd829b0479) (w 0x190c16485590992 0x197424c863f0e1e 0x1264253871e8933 0x6240538397098e))))) (q (q (q (q (w 0x112c0c0830d043e 0x132628381308933 0x18ea283c2f90585 0xe4231fc611023a) (w 0x6a42fb46438876 0x151412444a7894e 0xdc40d384ac8a8b 0x131c253847508ca)) (q (w 0x11c20d3c1810ab6 0x16a42d344a78d56 0x8f2263c579095b 0x15e61bd855b8de6) (w 0xa6c10785a78776 0xc3424a860b0c06 0x197610f81a90c22 0x125430d829b0b4d))) (q (q (w 0x197430f86170506 0xc342258499034e 0x8f20c0c21f0302 0xbea0d3c20f0776) (w 0x12661b3828381ba 0x169e28a85bd09c1 0x155430bc6e10325 0x64a2aac4c50a2a)) (q (w 0x16a429e461b814e 0x177230fc4e50a7b 0x1242ea45dd814e 0x34433b837a8cbb) (w 0x1aae21f847c8cd7 0x183a379c6b109c1 0x6042248639023a 0x1c1618783768303)))) (q (q (q (w 0x32a387c0b105ad 0x184238fc2c30de6 0x16cc271472f823a 0x32c399c52b09c7) (w 0x1cde15a87028e6b 0x17d239cc30f0bbd 0x167a08dc11b0242 0x11f40ac840703b2)) (q (w 0x11c068440788f2 0x1cee0c086268b3f 0x1cea39ec1ab0e49 0x122a0c0c1810dd6) (w 0x28c06846eb83d2 0x60622681808e77 0x11b239fc059010d 0x16ec3a0c191087e))) (q (q (w 0x7d2262c4c50a2a 0x1b440c845158a52 0xde22ddc0cb09ce 0x33a24fc2d7093e) (w 0x5fc043461f8c3e 0x1d0e0f1848a8da3 0x1d1631c81a50c1d 0x1d1e30981a50be5)) (q (w 0x1d062e1851b0e81 0x132a3a4c29b093d 0x11a2265c1cb0152 0x724235474b87a6) (w 0x6d40e841c987b2 0x74c09a81d4836b 0x7461b08482826b 0x65c0c0862b074e))))))) (q (q (q (q (q (q (w 0x1cbc31d8197874e 0x1cd40fd4197832e 0x7560e381fa83a7 0x18aa1d3c31b0995) (w 0x18fc24b8601023a 0x16020cbc181032e 0xc6c25d44cb8b92 0x110c1c945818396)) (q (w 0x14742c281930727 0x17142df85330b66 0x1a5c17c846c8a3b 0x18fe0e580a90636) (w 0x10de21b82630865 0xb54397c4410739 0x28418d86968e6b 0x1d3e14f82428e9b))) (q (q (w 0x11e23a8c0690111 0xc6c161475387f2 0x1d5e29c82448eab 0xb62360c6c10b09) (w 0xd4416c475986ae 0x1d761b084868eb7 0x116c18d850708d9 0xa16142841c8a0f)) (q (w 0x107620184050d8d 0xe722d2c5b30b49 0xbe4237475f8876 0x8541ed8761858e) (w 0x16162d985848ec7 0x171a36ac6d50721 0x16a42c845c78d4a 0x1a961ad83848b23)))) (q (q (q (w 0x1d9615183570709 0xe023b3c335070d 0x11aa3b4c3510652 0x16a42c3476b87a6) (w 0x14ee2d2853a8b0f 0x157a2d2c2e305b5 0x83c16a83950996 0x12265c389044a)) (q (w 0x8941d144c18982 0x1db603480f68abf 0x11fa0f0c1e703c1 0x14cc29841e78d7e) (w 0x10b614f842c8a63 0xe823b7c2af0115 0x163a3b8c2250712 0x2a43aa458f8b66))) (q (q (w 0x92438085348b67 0x1d0c35384868a6b 0x78c24346a78816 0xf3c20f47018272) (w 0x106e1e7841a883f 0x8da20cc3cf0831 0x81410e4207840e 0x41e0838122840b)) (q (w 0xa12091c3cf0dc5 0xf241f1421d879e 0xa161e483e0846f 0x45a1e7c3c907bd) (w 0x41408a4117820a 0x4560fe8218820b 0x43a10cc3cb0811 0xedc3b8410f8206))))) (q (q (q (q (w 0x4de09b871c87bf 0x1d8a1f0c0a90b01 0xd3413b43e3862e 0x10261e5841c84ef) (w 0x12081c1030965 0x12dc002441d897e 0x1625e80048967 0x4c2048c4d90121)) (q (w 0x141409844b78a06 0x4c62848130897b 0x9220adc50f02b5 0x150c12444bf8a82) (w 0x140e2a3824889b3 0x922282c5490491 0x153413c42498a96 0x9e62a782788a13))) (q (q (w 0x1422223c5af088d 0x16f404845098b92 0x111e2de84468123 0x9e226bc5a909ad) (w 0x15f427342798b52 0x13ce29984f289cf 0x12da0adc53302b5 0x16d425f44b78b6a)) (q (w 0x12ce2db84b2897f 0x136225ec5b70979 0x16c427b44d98b6e 0x13f62d884fc89ef) (w 0x4c2002c59d0009 0x167428141318b3a 0x134e2b884d28a07 0x1072275c57109d5)))) (q (q (q (w 0x15c4282441d8ae2 0x143e29285228a0b 0x13b227cc52509f1 0x149428044ed8a4a) (w 0x92e12580188a03 0x62291c5fb0031 0x5c12740198c4a 0x36006824e802f)) (q (w 0x148a009c013049d 0x17b400c424f8bd2 0x132e1db84ca8033 0x148e0c381850aad) (w 0x3400980170c99 0x4741d645258cce 0x5c41e9842c8a67 0xaf411384b8885b))) (q (q (w 0xdf22a0c2d305ae 0x4741d545438546 0xadc37c45478816 0x28416442b78572) (w 0x152e14d82448a93 0x3442a6c6f30591 0x1ac437081908a9f 0x1c5c25d45578d96)) (q (w 0xa4c14c82488977 0x10ac23b83788527 0x11de1b287068533 0xa622b8c4e90b55) (w 0x136a14cc57f0b56 0x8da002c0b7000a 0xdda11bc5050b32 0xdb424344db8686)))))) (q (q (q (q (q (w 0x136e18184da8afb 0x1492122c53b0489 0x10722c0c36b06ca 0x116c3b5459d812e) (w 0x16be1e684688b53 0x19322d8c45f08d9 0x11ea2dac0bb0182 0xa122dbc15102a6)) (q (w 0xa161e484bf0b2a 0x12fc2a845bd8282 0x172624784828aa3 0x9222f4c1e9090d) (w 0x123c24344dd89ba 0x16be1e485ae8bf7 0x16c209fc13f08e1 0xc41d046258376))) (q (q (w 0x7a42be4031805e 0x1b861c483908afb 0x1b8e1e683cb08f1 0x11aa379c1d903e9) (w 0x23c16146438c86 0x50409f408f8136 0x1c1e061819a827f 0x21a231c46308f5)) (q (w 0xf3a38bc06b054e 0x1bca2ccc5050b32 0x14840ee46f38376 0x1bd637a837a8a43) (w 0x1c76271852b03e9 0x1492399c73301a1 0x9023a1c33d065a 0x1a6423e47638426)))) (q (q (q (w 0x1ba6374870a8ee3 0x7d23b9c45b0df9 0xd0c28247218e42 0xd0c2a247758692) (w 0xc541bb47778692 0x34433b83788ef3 0x1df618686388ef7 0x160e18683d30b05)) (q (w 0x7141ec84a703f5 0x129e35982c287b3 0x121c24181630835 0x12d622d84b48d67) (w 0x2023bfc069010d 0xf6c1c8478180ca 0x7f411e420d841a 0x9a41ce478383fe))) (q (q (w 0x166c10c478584da 0x166e0b681fa8433 0xeaa2a3c3c10a8d 0x65e23a83a9032e) (w 0x1ca3c3c1c308d5 0x1ce07980f102c2 0x58614f82450859 0x91621d84410ec1)) (q (w 0x10f42c486db058d 0x916122846f0722 0xb4a216c3d10731 0x1a2433d42d38d12) (w 0xfec111839c88df 0x1c3638684708b13 0x1d861d481810755 0x11e22a4c20f0a91))))) (q (q (q (q (w 0x2d4260478987fa 0x151412485410166 0x88413b85088a83 0x9de34c868907fa) (w 0x38a249c4930739 0x162c39a40d381a6 0x11bc26f45098d12 0x1b5636a82c488df)) (q (w 0xf5c38d868f08e1 0x4fc0fd468f8622 0xd1c382413f838a 0x1cd636981908e0b) (w 0xe0a3c5c4130911 0x1e3e250878d855e 0x1222038c07101ed 0x6423c8c41106ba))) (q (q (w 0xd7c03847938152 0x1e56266819080e3 0x32a3cbc2a50709 0x38a27ac2d509ea) (w 0x1ae2354c1910d52 0x14fc3c146b985ce 0x7e23ccc39d0b26 0x3fc1c2479b8a62)) (q (w 0xb6401d82da8f3b 0x1e8606082e08f3f 0xeb401c82e705b9 0x3f41c040398466) (w 0x75c03080f68f47 0x1e961b0838280c3 0xb123d3c35105f5 0x71439347a98e6a)))) (q (q (q (w 0xcd407e837e8e4f 0x1e761b0879c8f57 0x1eb60b8829f0855 0x80c0ff83b90f31) (w 0x1bc429541ff87f2 0xee434587828407 0x1a2e100829b0ce6 0x22a3c1c64708fd)) (q (w 0xb6a3ccc2ad00b6 0x634223436586ca 0x111e19f837e831b 0x7d23d7c1e90335) (w 0x16c07347b18386 0xbcc12447b3866a 0x55408247b584b6 0x16223dbc39d0742))) (q (q (w 0xc9c3d345898772 0x1ee60f084848f4f 0x14ca291c5230321 0xa2420d47bb877a) (w 0xad4265416582ca 0x132e38e80ca8513 0xe5238ec29b0de9 0xd1c23c4395841e)) (q (w 0xc3434b47bd88b6 0x1efe14e837a8d2f 0x17ac2f781a50bcd 0x65e20581968bcf) (w 0xe1a2f5c21f0e05 0xefc0cb427d84fa 0x17be1f68472832f 0x1ed23d9c1010f65)))))))) (q (q (q (q (q (q (q (w 0xf2411b47b58792 0xf660b783d8846f 0x9da0b0c3bb02c1 0x92213bc291069a) (w 0x16723e0c2ff0616 0xb1204ec5e7013a 0x4340c9418d831a 0x120e24884828b3b)) (q (w 0x10e23c6c49b0f19 0x6520bfc3ed02fe 0x2cc16a47c38da6 0x1f1e11287c5857a) (w 0x32a3e4c2eb0701 0xbe43aa446f88de 0x1d5621f844508da 0x1c3614d83d30e19))) (q (q (w 0xe243e5c2250739 0x2cc11486f88f9b 0x1be62f3867b05a2 0xd3e26c856f069d) (w 0xe022b7c22505a9 0xcd41c1427d84fa 0x10f43c447cf8552 0x10ac0a082368f13)) (q (w 0x191c3a94237884a 0x11841a584788fa3 0x1f5607f80f08fa7 0x179c1a5834d0d8d) (w 0x1a1e0c286868faf 0xdda3ecc4910bd1 0x101a3edc37904a6 0x179c20444078bce)))) (q (q (q (w 0x12ce2f384b28813 0x130215bc5e7056d 0x179c25c44c18bce 0x10762f3841c8973) (w 0x1432285c5e70a15 0x179c264450d8bce 0x12de2f384b68993 0x4c225ec5e70979)) (q (w 0x179c00241318bce 0x1b1e2f386c6800b 0x148a2a0c5e70a81 0xa3c36345238bce) (w 0x1f760e1870a8bcf 0xeaa3efc5030ad5 0x18e21dec11d077a 0x13f408247e1834a))) (q (q (w 0xd3423f41058992 0x1f8e14d842a89fb 0x8f23f2c4c10491 0x17823f3c28f0442) (w 0x10fc1d345e1813e 0x15a418f47e98c7e 0x84081431f897e 0x1512010c18f0322)) (q (w 0x1e4a25fc3450682 0x82c3f245698382 0x1e8611987a08f27 0x8f23f5c4430f95) (w 0x87c38747ed844a 0xcc41c1470f8336 0x1fc618683968fdf 0x1fce0eb80b10335))))) (q (q (q (q (w 0x182201ec03d040d 0x1f2a304c633034a 0x1f442b9843b0b16 0xfe414d83b906f2) (w 0x107427f4633868e 0x4240ca47f58f6e 0x1fe605385568fef 0x1caa399c73303f5)) (q (w 0x11a6234872b85f2 0x1f2a377c6ef0ea5 0x1bbc2e684410b1e 0x1fee11283f90ea6) (w 0x7ec25a85310531 0xdc10344b58536 0x1ffe10782c48ffb 0x100c23c4801814e))) (q (q (w 0x83c2ab48038692 0x12dc2ca4805814e 0xa862a882a0896f 0x118a049c0b90125) (w 0x1e24168446383b2 0xc04149455184d2 0x13022cac37706f2 0x11aa403c0b3016a)) (q (w 0x1092404c45f037a 0x12e2405c42b0282 0x9bc11e480d844e 0x30c2d2426f84d6) (w 0x76c0ec850a901f 0x1d4c21d839e9023 0x1114384439f87f2 0xdc07848138ad2)))) (q (q (q (w 0x13343588812806f 0x1826304866681e3 0x121a333c3610fb1 0x8b416a47d98922) (w 0x41a409c8070982 0x7a407b803502ba 0xd61b080fd0f5e 0xd3416882710365)) (q (w 0x140c2b58320820f 0x140e1b0878c82bb 0x12222b5c2b50ffd 0x102c1b081e90936) (w 0xf761ee846a8f1b 0x11aa40ac8070f81 0x1094331481788be 0xb5411c80cc9033))) (q (q (w 0x65211cc2b5058a 0x200240dc1bf0216 0x7141ee481d856a 0x6ee0dd881687bb) (w 0x207e10882210fc9 0x9c613482710849 0xfa410c3ff08fd 0x9a41bc403f80ca)) (q (w 0xc5c182854484d3 0x18e0ab80629047 0x55e1058227103d 0x120a0c5c18b0b59) (w 0x182409c4417882e 0x57e304815e8273 0x1a9a0e6c6090399 0x18240f045ad8c12)))))) (q (q (q (q (q (w 0x1a9e304870083c3 0x4a006c6090019 0x182400b40138c12 0x182630487b8802f) (w 0x1c0600680170031 0x1ee60068017049d 0x4e23c5c1eb0f15 0x29c30941eb83d6)) (q (w 0xc601887b6903f 0xb523dbc1c308e1 0x6fc285402b8056 0x71c2ed48258372) (w 0x106e08e841a838f 0xd3a1f2c3e50731 0x209e179830d062e 0x4e2414c16f021d))) (q (q (w 0x3b4074805901b6 0x77c09c40e9839a 0x55c16841df83ca 0x5f42194157858a) (w 0x1ee2219c3c10816 0x4c38047b98026 0x8c0df81028e03 0x20ae10b87e48207)) (q (w 0x1e4a416c6b10ffd 0x94c11e47938422 0x1eec10e83bc905f 0x11ec21181f2843b) (w 0x70c23581c91022 0xa8c1c1442388b6 0x4e2419c4a11063 0x7ca1d2c1df074a)))) (q (q (q (w 0xffc21341f38b6e 0x50e0a1810e87ff 0x2fe05f80b90c99 0x10aa2dbc0a10bc9) (w 0x95c0ae44c7898e 0x1c1418784a6906b 0x14427744a7856a 0x582028c319042a)) (q (w 0x3d20b0c20f0092 0x67430e44ef82ca 0x1242ec4705834a 0x103e20783aa906f) (w 0xa8c41cc3290a49 0x20ee1c283810f9e 0x20f615282ab0a49 0x14920b4c16903ed))) (q (q (w 0x8540ae41f786be 0x21061af8832907f 0x14922dbc5b70e3d 0xfe43af484386ce) (w 0x179418785b68ebf 0x1cae395846c908b 0x1cc22d5c5310b55 0x8943e6823d07ee)) (q (w 0x211e2d581f88e63 0x37411a803b006d 0x10bc1548525075e 0x18da01bc0fd0546) (w 0x90a424c7050352 0xcdc3d1484b8a7a 0x184e3828612909b 0x105424148499092))))) (q (q (q (q (w 0x20e619a8838909f 0x21461a9835d0a49 0x632421c36f1085 0x15bc14485610d62) (w 0x6361c4820f056a 0x19ec19f803706fd 0x47417588050ac2 0x198407e83c10c6e)) (q (w 0x179416682bf031a 0x70c39582fd0c7e 0xad424d866f08b6 0x6360ed81f2806f) (w 0x65440d810d0a46 0x14a42e5855d099a 0x2d40f9c805058a 0xad41078037014e))) (q (q (w 0x19bc22d81c30c96 0xde32d88490936 0xb5433d8271104d 0x144c28c8689095a) (w 0x9c41a742898322 0x1a2425682d50cf6 0x9c615a85b90b82 0x9c43c3843f0511)) (q (w 0xc5c05381c3056a 0x9c64248397060a 0x5ac1248401084d 0x4340858523100e) (w 0x170428e84cd095a 0x1322085c0b50b8a 0x109c25c816f02d6 0x14641fb8217095a)))) (q (q (q (w 0x10ec0c8848b0daa 0x42c3c38817087e 0x2cc05a81e906c2 0xe5c18b830504e2) (w 0x62415a81af014e 0x70c325837103da 0x12a423a83d31092 0x19b432d80370cd2)) (q (w 0x5ac1ff403783da 0x1b1c11582d08217 0x61408585230fae 0x10c066422b8322) (w 0x20140f984e1016a 0x2122138c2b5041e 0x4341154289814e 0xf8c28e881b060a))) (q (q (w 0x1a2425682890976 0x17142dc85c1099a 0x70c15a845b0ed6 0x18ec1e986231092) (w 0x129424b81a50c6a 0x1b5c0c585528457 0x201c124418b858a 0xdc11587e08513)) (q (w 0x8ac0d2862c8457 0x8242164037806e 0x70c34687f90f0e 0x159c2b084cd0fee) (w 0x1bea115c0a70386 0xdfc3c9828d0ff2 0xb4405a833f069a 0x1e4a1f1c56f0f8e))))))) (q (q (q (q (q (q (w 0x10c22181870b12 0x1fe42c880cd0322 0x15842b284e9099a 0xad4330856f0ace) (w 0x8d21ffc0a70c96 0x1eec1de803b082a 0xffe16680b107fe 0x59607b81650915)) (q (w 0xf8e15a822507c5 0x87c217844705a1 0xf8c33087bb077a 0x116c1e1822b01fa) (w 0x7b415a866f0952 0xbf40e1864b006e 0xe5c18d85e5060a 0xb34175866d1092))) (q (q (w 0x3f40b2422b857e 0x66a0b2c1e906c2 0x59408e83bd0902 0x8ac24d866907fe) (w 0x179418281c3006e 0x19b442483970636 0x8ae34a819082cb 0x7b40d7c189035d)) (q (w 0x8e21ffc84907c7 0x146c34484e70db6 0x5941ff42398a26 0x155c27080cc82cb) (w 0x8e3f280230036 0xde0b2844b006d 0x19620b2c1db0209 0xdc424866d0fe2)))) (q (q (q (w 0x100629c81a687ff 0x18ac1ffc1a507fd 0xde42487f1006e 0x19ca20ac0a9094d) (w 0x10b615a820f0ce2 0xde01b83ff0c71 0x19141ffc1a10c6d 0x111e0d28620885f)) (q (w 0xf3a240c037085d 0x69424044a7896e 0x12040d580370c42 0x19cc21d8492806f) (w 0x1c42240c7fb044a 0x1cca249c709061e 0x176425bc04902e2 0xaa415586690a33))) (q (q (w 0xe0413e83550a4a 0x66a13ec2eb070e 0x47410e856783ca 0x179407e827c843b) (w 0x19641cb82fd0636 0x70c01b82cd057e 0x212432280a70cda 0x19b442486450fe2)) (q (w 0x1626154838684fb 0xd541af85251072 0xffc13e46719076 0x18b234ac1a504fb) (w 0x70c13886d78896 0x2124053845b0c46 0x18ec34a827d0c42 0x10cc2d646fb8d2a))))) (q (q (q (q (w 0x1b541e887310c5e 0x1ea429c858d0886 0xad4316872d100a 0xf1422585ed014e) (w 0xdc13e81a506c2 0x188442481c31092 0x1f8437d827d034a 0x110c3d4403784fa)) (q (w 0x18d41e9820f0daa 0x1e8a219c0a7056a 0x70c21945ad86c2 0x1b5c13e44339092) (w 0xdc34a86210866 0x1ea421f8270806f 0x1f82138c0a7056a 0x18aa01bc27d006e))) (q (q (w 0xdc42484338fe2 0x1f8434a86210d2a 0xde13e81ab04fa 0x57213ec53b0849) (w 0x57616282c30416 0x15a4162883f0585 0x20aa29dc6cb0d62 0xd1c32c4215842a)) (q (w 0x1194322848d0946 0x69c16780ca891b 0xcdc07e837f051a 0x15642f284e90a7a) (w 0x9c416281c10aba 0xb3415f82eb041e 0xcfc053864b056a 0x12843348849091a)))) (q (q (q (w 0x69e01b84910cde 0x110c21f818b03e5 0x7ce0c382150317 0x92426483d50215) (w 0x13342ce84c10972 0x1ea42ae81bf0372 0x332085c215058a 0x2d427085610056)) (q (w 0x3360d386588057 0x15bc10f87bb0cc1 0x1ac40ae41a785aa 0xad431b81a70ac2) (w 0x2124053864b08ca 0x1244337834b069a 0x33432d80370cb2 0x61c18c802282bb))) (q (q (w 0x7042b485b7032a 0x574053864b01c2 0x123405382b50472 0x19bc1a5834d1092) (w 0x8e01b86590922 0x186a0aec41d1021 0x40e05381910206 0x90414b80470511)) (q (w 0xb142ac853d047a 0xb3c05982b50f26 0x29c3258023034f 0xd3425086691092) (w 0x1964248866f0696 0x20a40e94023806e 0x9240e084f9032a 0xb141618257106a)))))) (q (q (q (q (q (w 0x2d401582390d62 0xd2c06680230002 0x12843378669069a 0x119415a86590922) (w 0xdc24680a70c96 0x6e406a40019092 0x13040c380910322 0x1ac427682c5042e)) (q (w 0x38427087c10d96 0x192c42280cb0e3e 0x85c40a4023814e 0xae15a82c50586) (w 0x1a8c3d7811d0cc1 0xfdc01585530b16 0xb3c31b81e90916 0x192c15a80230162))) (q (q (w 0xd14424833f014e 0xd1c337848d0682 0x1382011c0370002 0x8c05a80cb105a) (w 0x8e42480a7056a 0x8dc1fb86eb0c6d 0x13941858373095a 0x119415a80cb0e3e)) (q (w 0x212419f80a70c96 0x123c3348341068a 0xdc00083470cde 0x2d40d340238046) (w 0x19bc24786690046 0x41a383450682 0x2124053864b006e 0x19ec41685608003)))) (q (q (q (w 0x8e42480a7056a 0x7cc29d85a30215 0x14a40b781fa8123 0x15a438c86cb1022) (w 0x10742b683210382 0xb141618217100e 0x2d405980a7056a 0x13f40f7842a819b)) (q (w 0x1a6425681910aa2 0x154c2ac84cd0d12 0xff412380cd0aba 0x8c05980b50122) (w 0x212401b8465014e 0x5ac0ad40cd856a 0x142c4088273022e 0x13ec40d82d10df2))) (q (q (w 0x12cc20e84cd0ac6 0x11e410b85d30b9a 0x33421f81850316 0xad4048824707fa) (w 0x2124053803708ca 0x24601180b50166 0x206c2ce815d08f9 0x15742a984cd0d32)) (q (w 0x2d405980a7103a 0x83c0c540cd88c2 0x2d404880cd01ab 0x212405382b50046) (w 0x246053846e8047 0x198435d8165073d 0x1a64168821f0f76 0x6e42a986890b16))))) (q (q (q (q (w 0x40c0c882c5037e 0x196c42480a7056a 0x191425086690046 0x1964248866f0946) (w 0x2cc3258001006e 0x55a066c637016a 0x144c28d86890db6 0x42e053864b056a)) (q (w 0x87408bc7fb0cc1 0x18dc08580cd087e 0x212404880b10166 0x128433480230cb6) (w 0x124433784a30c8a 0x192c00080370cb2 0x19841de86368123 0x11843e9875307ee))) (q (q (w 0x18dc3dd8116819b 0x17342b182d1043e 0x196c0488461019a 0x19bc32286690046) (w 0x196424884a30942 0x43258037056a 0x167440a83768123 0x157435884cd0aea)) (q (w 0x2122015c0a70056 0x9a439b40cd903a 0x154c35886890aea 0x19bc325802b019a) (w 0x401b848f08de 0x35442480a70122 0x123c337846f016a 0x192c01b82b50cd2)))) (q (q (q (w 0x33642480a70002 0x66c08e842d0cc1 0x12bc23780b103d2 0x7b431b80cd0842) (w 0xdc40008849014e 0x196a000c42f0122 0x684322409188a2 0xdc0008090819b)) (q (w 0x35633386588003 0xafc19f82eb1099 0x196401b8001059a 0x3f417586708217) (w 0x45c0118668822f 0xafc333866f0216 0x43258037059a 0x5a4286410b8cb2))) (q (q (w 0x14bc40d86871022 0x29c27084e70d96 0x11440341578382 0x14140ab80cb01a2) (w 0x29c15a80510492 0x1161a5834d0382 0x1ac27980d30fa9 0xb0c29280b10aba)) (q (w 0xbf419383330b6e 0x1142ec80ff0f92 0xad416682bf067e 0x17940e080a70c96) (w 0xaa41758386808b 0x1f2442083550a4a 0xa8c175838480a3 0xc9c199852506be))))))))) (q (q (q (q (q (q (q (q (w 0x14616682bf00a2 0x83c3fc80490a2d 0x3fc2ec81c1014e 0x114011866900a2) (w 0x192c01b86670cde 0x179442486590002 0x14f43f340238216 0xb140c585590056)) (q (w 0x11bc05a82b5041e 0x66a015c0a7068e 0x192c015405183be 0xae31b80231092) (w 0xfac3d781190835 0xcf423780b102be 0x121419f836f1086 0xac33785e903d2))) (q (q (w 0x29c00085f1006e 0x124a015c6371092 0x105433785e9067e 0x415a802b0bca) (w 0x631b80231092 0x60008091006d 0xafc3e44023819a 0x8e01186368057)) (q (w 0x186a066c1a50c75 0xfe424040d38212 0xdc22480228217 0xde0d584468047) (w 0x55e2fb81a30e29 0x1b409c4037806e 0x196c1dd866880db 0x5762ba837482b7)))) (q (q (q (w 0x6520afc3990cb5 0xdc1ff41658b4e 0x18320b4c0370c1a 0x2c4028418b87fe) (w 0x5a60b48644834f 0x5e43a841ef806e 0x37e06f82fa82f3 0x7340e784130c11)) (q (w 0x85635f86aa83e7 0x3da0f5c1e303d5 0x1124306421783be 0x8de19f85e8843b) (w 0x73409c83f508e5 0x48609085668473 0x1c62123c16b1049 0x3fc2814215842a))) (q (q (w 0x80610082b684d3 0x1d520f9c48f03e5 0xee43fd42718636 0x42e1dc810a84e7) (w 0x1f32144c6e3080d 0xee425a42b7876e 0xc861028398859f 0x19ba1bac04901a1)) (q (w 0xe7e2a385330bd6 0x11ba0fbc35503ed 0x114157817f034e 0x12841ba81170bb2) (w 0x198433484e9023a 0x1ffc1db83bb0aba 0x17c415a82cd057e 0x19940f780010766))))) (q (q (q (q (w 0x196422486670cde 0x19843348689073e 0x1ffc1db83bb0aa6 0xecc31b84510cb6) (w 0xad40f7821d0002 0x674224861d0cca 0x622486370c1a 0x1160ef876d0749)) (q (w 0x176a08bc21503e9 0xa941c140a18142 0x3f40fb838282ff 0x69e424821c833b) (w 0x1432000c001014e 0xeb20f7c16f02d6 0x8563448703043e 0x18321cfc0010d89))) (q (q (w 0x1a4c06543bd889a 0x148a1eac2bd0166 0xfd640d8195021a 0x17f21ffc81103e9) (w 0x131c1bc4407889a 0x105633b80ca8827 0x20440fa824703f1 0x106e03580f6848f)) (q (w 0x75c0cd442b86be 0x4c60988520885b 0x1392217c16b07e9 0x113431344479096) (w 0x32c3f981f488c3 0x11f60b7881088df 0xeba237c1c108dd 0x11e40eb83f70e1e)))) (q (q (q (w 0xd1c10a843d0cfe 0x7ea10ac6990d12 0x209223cc1f508fa 0x4be1238479025e) (w 0x7ea123c1850321 0x4f60df8195027a 0x1e3a23ec0ff0f1d 0x89c34244818202)) (q (w 0x68430642278086 0x89e05a82268343 0x1842242c1f30d9d 0x3ec074448d834a) (w 0x7e00f810e81d3 0x137c36586890455 0x342115c0cb09c2 0x5940684447888e))) (q (q (w 0x124e30f824282cb 0xdea251c35d109d 0x42a25ac2950626 0xc8a085c273087a) (w 0xc0c14942738fbe 0x197a181c37906ee 0x2062191c3cb056e 0x8621e5c3c90796)) (q (w 0xadc1ef84d902aa 0x7408a41558646 0x9ca08ac243047a 0x26426042198576) (w 0x27c23743238146 0x12407f85d487bf 0x131e023876288df 0x136611287c70fe9)))))) (q (q (q (q (q (w 0x8b605a822d0a11 0x13fc259809d0b3d 0x2d41fa44ed89f6 0x2742cf841c89f3) (w 0x55e0ab860c813b 0x1366344858b09b1 0x13f602180470ae6 0x140e11286f706f2)) (q (w 0x14261dd820f0b05 0xf2a09bc1370271 0x181a1e5c6630536 0x1486318851b834a) (w 0x14ce30c87870c81 0xb8228dc51b0cc9 0x1bb4161453b840e 0x154605380ca8a8f))) (q (q (w 0x14a28dc51b0c61 0x1cd42d9405384ba 0x1244359425d8152 0x1e9c07782da8acf) (w 0xe0436180010caa 0x16ac21440ef864e 0x3be22480ee864f 0x1ffa214c02901a1)) (q (w 0x3fc3e4456d8da6 0x6860d181a08b07 0x17fa2cfc20f0dc1 0xf4426145a38002) (w 0x1ac43408473058a 0x168e2d185fc8987 0x1e5a2d3c2ab0f71 0xd4407745ab86ae)))) (q (q (q (w 0x16ce195849881df 0x1f622dbc3b90fd9 0x431345e986b2 0x1dc429345eb8c52) (w 0x18260d285fc8bdb 0x1d2230cc29d0ded 0xbdc0aa461b844a 0x1a242c5820d0ade)) (q (w 0x138426f826b0d02 0xe6c34280cf0926 0x55611283b70712 0xc42c9853f098d) (w 0x1a24350856e85ef 0x32c27084df0d96 0xaac3d544c7813e 0x187612b882e8a7f))) (q (q (w 0x120a30fc25b063d 0x88c11e448386b2 0xae4161423d8f0a 0x9ee13d82068573) (w 0x2042320c8470fc5 0x694127465f8eea 0x198a333c0190cc7 0x64008800b002a)) (q (w 0x4400580150be2 0xc34284815c8017 0xf5c33e40118536 0xe4c2ce40158416) (w 0x43608686cb0d02 0xe020aec3590b49 0x30c3d7420b84c2 0xe060b881fa84c3))))) (q (q (q (q (w 0x1121c8c6dd0721 0x4840e643938186 0xc14236412188e6 0x1696333864c8b3b) (w 0x107200ac3170029 0x1002331c09b014a 0x1f2a200c29b0a12 0x4741e3450987f2)) (q (w 0x1e7a1d4c3b10752 0x208428543b186a2 0x26425943c79022 0x16b624b85ac8ccf) (w 0x77212ec1cb04b9 0xc74363467182a2 0x11c02184d88cef 0x19ee188837a89b3))) (q (q (w 0xa04040467d852a 0xa3c24f42818116 0x334308449f868a 0x10c01780ce819b) (w 0x19fe1178758805f 0x3b2343c1510261 0xe42076c0e7036a 0x1fe416281b70882)) (q (w 0xb6a0dac6b10d02 0x12941be439186a2 0x3c42ba42a38546 0x112404840f18afe) (w 0x1a4e1a3877286fb 0x1b822f9c6130be5 0x3d21dac3d3076a 0x10541bd40f581ba)))) (q (q (q (w 0x184e06182e0882b 0x1a5602380430971 0x1b1a277c4ef0915 0xd642b346758cea) (w 0x10441b485c88acf 0xe4e07d839286d3 0x21a141c32b0505 0x1a542a2408780ca)) (q (w 0x2a437687088657 0x15d4358857f099a 0x9413282048b93 0x204412d8504804b) (w 0x11ec235846d069a 0x1a642e287d30366 0x81622d8513099a 0x178a132c0a30ccd))) (q (q (w 0x1104018447b813e 0x162c34482d705a2 0x4c60b781308a27 0xa9404245e382d6) (w 0x2a4138408580d6 0xad412e4271874e 0x54412a86c684bb 0x18940fd81f508e2)) (q (w 0x27c0684255827e 0xde418085e6874f 0x6ca2f3c7db06ee 0xb120acc67902b2) (w 0xcbc29246258f86 0x51c0294325864a 0x51e1ad880e80a7 0x1202197c0ff0855))))))) (q (q (q (q (q (q (w 0xcf411c442b866e 0xcf61dc85088473 0x112138c1cb04e1 0x88424f404581f6) (w 0x40e0fe81028903 0x9520dac0a70369 0xf2429941fd8b5e 0x7860f0848684ab)) (q (w 0x16920e2c1c50b35 0x37406c800d801a 0x1174179846c893f 0x3c05e853a8a13) (w 0x14ce22d874a801f 0x16b229dc1cb0d3d 0x1a922cdc33105d2 0x10aa105c35b0416))) (q (q (w 0x1a54264442b86b6 0xa2c0b184188b5f 0x58e060823101ee 0xdfa118c0d90fa9) (w 0xbea145c2a506ae 0x19b217dc0dd0652 0x37427744198e8a 0xd9e1b3848689df)) (q (w 0xa82333c1a90e8d 0x19ea150c305062e 0xd141a082490526 0xd1c0ac42938b2a) (w 0x16560b881d482b3 0xf4c14b86830419 0xf6c18b8468841b 0xf6e07e8766852f)))) (q (q (q (w 0x15e217cc2f90a65 0x133a234c28f0446 0x124a267c3410576 0x130434a822706e6) (w 0x16436844c1900e 0x15e618a837a8a67 0xe8a012c0250295 0x122a0a7c14f02a6)) (q (w 0x1aca0a9c39d07ee 0xa1c3fe439d849a 0xd761ae8830850f 0x1b7a12cc25704b1) (w 0x4240a5448b8942 0xab41f582668cf7 0xab63af875284cf 0x1b9217dc35505f5))) (q (q (w 0x1782341c1cb0636 0x17d22eec5f30bba 0xe7c31445e18352 0xc9e19381fa8d3f) (w 0x860c880990041 0x3ba16ec19905b9 0x1e1a351c49d05ce 0x1ab43c346a5887e)) (q (w 0x20240ac850a8d5b 0x15cc34686990392 0x12041bc85050aea 0x56614d834708b6) (w 0x562359c1ab0c41 0xa6c34883010622 0x18b41e986310c46 0x6a42f986350896))))) (q (q (q (q (w 0x18ac1a3863908b6 0x1ca20acc1a50c76 0x189c40f830d05f2 0x18ec0ac862905ca) (w 0x18ac31a844b0c5a 0x5660d481a50c72 0x1acc17cc1c30e19 0x1a462f9844b0c5a)) (q (w 0x74c265816b03b9 0x26440684c083bb 0x1a340dd44c18146 0x130406581dd09c2) (w 0x12042a282490a1e 0xeec0d586210386 0xc4431382e50c52 0x11d4348830d0602))) (q (q (w 0x188c0d485f302b2 0x112c31683d30c62 0x69431a862b0c72 0x43429c854a82b3) (w 0xeec02382130146 0x7ec0dd8670821b 0x15d4298868d0f62 0x201c28f82930afe)) (q (w 0x2cc05a810d0966 0x1fc431382e50c52 0x70c1e986310c46 0x18b40d486210be6) (w 0x18e431586350896 0x43623a81a502b2 0xb9428682930c51 0x1bcc31381db02de)))) (q (q (q (w 0x188c3f887b10e46 0x15ec2e285310c62 0x116c2f987870b86 0x43431d81a90c42) (w 0x18d431c83d30c56 0x6ac22581a50c5a 0x5663ba812e821b 0x8a086c4490219)) (q (w 0xb9c31386290776 0x18b4318810d05d2 0x4360d286350896 0x4410f833f05b1) (w 0x18a422486390802 0x18b431883bb0046 0x18ac08686350896 0x13e40654011834a))) (q (q (w 0x69400884608377 0x207c39682c48023 0x1da4155870083bb 0x18a4080867f070e) (w 0x9c401182fd0bbe 0x189c0b085d7072e 0x113422484570e8a 0x112c31683bb0c62)) (q (w 0x188400881a90be6 0x69431a810d0356 0x43615583868023 0x153c27082fd0985) (w 0x442fa416181a2 0x161c2e186428427 0x642138c5590db6 0x70c222843d0d5a)))))) (q (q (q (q (q (w 0x83c13887fe8527 0x642138c3d30776 0x13342e182c58d4a 0xb660e1855d0db6) (w 0x70c053829304e1 0x180c203827187a6 0x112c00882130c2a 0xb960cf85f28527)) (q (w 0xe1a149c2130526 0x175408085ab0b4e 0x83c0da84e106ea 0x29c17386a30776) (w 0x176c2fe85a3066e 0x112c2f9849d0c06 0x67c14987450022 0xcbc3dc43878426))) (q (q (w 0x75c05880ff0416 0x13842ea81f50196 0x17dc40284b70a52 0x3842ee86030bfa) (w 0x17da105c2e70be6 0x168c351820b0382 0x112c1c3819f0be6 0x127410981a10022)) (q (w 0x1d1422982930e8a 0x686008860b0526 0x183c105c7f1080d 0x67c2f980110bee) (w 0x180410981a30892 0x1802008c0110342 0x8d20d0c62b034a 0xeb420680c3000e)))) (q (q (q (w 0x441df81990756 0xbf43d185de8427 0x18840e184bb07c2 0x207c173835b0356) (w 0x189c22785f3018a 0x1d1422d82130bea 0x44252844d0892 0x18ea004c0070012)) (q (w 0x3160048011032e 0x2400881970919 0xe3c3124009818a 0x6b40e182d90046) (w 0x18c42f9881f03ba 0x188439682b50c5a 0x112c38985e10047 0x17ac3a286270c52))) (q (q (w 0x2ec00c40c5889a 0xefc00480c50072 0x93a00cc1a10022 0xeb401d81a50172) (w 0x66400883bf0012 0x1842004c1a10032 0x64421f818d0f1a 0x13842e584cd0376)) (q (w 0x15ac402855d0a52 0x17fc30385f90c06 0x17dc3a281c3014e 0x113422586090b46) (w 0x440d0819f0be6 0x2435c81a50346 0x8c3a240198342 0x1ae431386290bd6))))) (q (q (q (q (w 0x684004844d0e26 0x642f080190896 0x17cc3f884608013 0x17d438986210352) (w 0x112431c40198012 0x8e0d280198032 0x18f434b85c70f79 0x68c3f880a70c92)) (q (w 0x67c2f984190bfa 0x112422680230032 0x243b083f7032e 0xb7201cc011077e) (w 0xee00c80090302 0x2ee32881e70f61 0x1844385869b08fd 0xcfc0eb80bb061a))) (q (q (w 0x30c0e182db0336 0x68c22c803b0bee 0x8c00c819f0be6 0x1d841fb8197089a) (w 0xe400883bf0012 0x2601184490c1e 0x46206822f075d 0x663d886bf0cf1)) (q (w 0x183a011c20f0bf9 0xee2fb8039838e 0x3600b80130019 0x32009c1010219) (w 0x40400987690b56 0x39c02a82b2802f 0x180a05dc007093e 0x19742a740c58776)))) (q (q (q (w 0x6060dc8718821b 0xd600480b10069 0x1584358856b0861 0x89415a803505aa) (w 0xb9201ac0090c0a 0x4a01ac035014e 0xc5437f4013866a 0x6663b287b8832f)) (q (w 0x67e00483530739 0x4561e983d70229 0x18320d1c36f0835 0xcc13d41a98e4a) (w 0xa1c02c873f0102 0x6ae28481fc8067 0x6b630280090c19 0x16220dcc2250a25))) (q (q (w 0x6ee3b287b90666 0x122a0e3c3570545 0x82c2fb41dd8552 0x79e364860f0e4a) (w 0x133a0fec7c70655 0x54433a420b8602 0x1ec40fd8445030a 0x14bc0c8813d0602)) (q (w 0x139c36584c50d12 0x84e0e184e109be 0x138410983110989 0x8d614d855a845f) (w 0x1bf2109c21301a1 0x4f2127c45d0602 0x624057427b813e 0x4d60c48134815f)))))))) (q (q (q (q (q (q (q (w 0x952076c18901d9 0x6c30b41898312 0x1241d34255803a 0x10e412f83988527) (w 0x14c40ac425f87ce 0x19406c824a82b3 0x68c07b80f30a4a 0x2c0f480bf09de)) (q (w 0x1e403081f88497 0x1b84360824480c3 0x25e04b83d480f3 0x7e6365868d0589) (w 0x1d7424d81310cd1 0x7d40ea815103ae 0xf3404f81f90a52 0x196422d866f08be))) (q (q (w 0x13342e28471062a 0x4c60e0843f0a76 0x1062122c0fd0f9d 0x1ac42a342a38002) (w 0x96c1e742b38d96 0xb160e1846d0f0e 0x200216ac1710c81 0xc5426242018402)) (q (w 0x30c31b42d98396 0x162c39782d085bb 0xd141fd82290d12 0xcbe0f3860c8657) (w 0x126c24343358c02 0x874197860106c2 0x126c3c8421d83d2 0xd4e14d8782865f)))) (q (q (q (w 0x133410285c50391 0x51421341c988b6 0x63e0df816f031e 0xdd2102c44b0c19) (w 0xec4103436f814e 0xa8a103c2e70eb6 0x15c43d643878fd2 0x241268206871f)) (q (w 0x2f605e82e0840f 0x182c126c1d70bf5 0x14a419f829b03ea 0x3c4159837706f6) (w 0xef42fe80a90382 0x1832078c1a90bee 0x70c0d541a98d92 0x81406241ab84d6))) (q (q (w 0x9c430740c58c16 0x180c1de85fd0892 0x183439285f7040a 0x11240f341a98352) (w 0x3bc0dd439d8c1a 0x180c1db81ac8377 0x9140cc41ad840a 0x182c252835b01fa)) (q (w 0x180417382070352 0xb220ccc60d073a 0x1a5441141a988ce 0xb04120823d0136) (w 0x1ac429e85910ad6 0xad415185610aca 0x204a04dc2250712 0xa5c124850105ee))))) (q (q (q (q (w 0x184422d834b069a 0x15bc3e285f5006a 0x6b4112809b05a2 0xa8c2fc86070046) (w 0x243028389056a 0x17fc1de85fd0c1a 0xcd410286030332 0xd61de81990b46)) (q (w 0xef42fe80a905c9 0x184204dc0350bb6 0x17d404d8507043a 0xad400080390c1a) (w 0x176c1de85fd0546 0xed201cc157006a 0x11c42df85850046 0x2439286050076))) (q (q (w 0xe430583d30c1a 0x180c00082a30636 0x176c1de85fd040a 0x2842fe4039806a) (w 0x1e204dc035077a 0x183c01d831b07a6 0x314011809b0892 0x17f410286030c16)) (q (w 0x181401a85db077a 0x15a203cc7250012 0xb1c222843d0d06 0xec36487410db6) (w 0xd42ed85fd0c1e 0xef401187250bee 0x43201dc2050c06 0x17f401d81bb01fe)))) (q (q (q (w 0x81430183bd0046 0x129401c85ff05ce 0x16f40fd403b80f2 0x14f4297859f047a) (w 0x139427386810b16 0x3440db84e109be 0x17e4237838902c2 0x8c21087250bee)) (q (w 0xc1c0d682050c06 0x183c25281bb0632 0xef42fe803b0636 0xb9c03c80350bb6) (w 0x2430280390bfe 0xd41de85fd0142 0x184407881a68073 0xe540a2828509b6))) (q (q (w 0xa542c385750b3e 0x1ca435a85590d62 0xc3c23284690136 0x6b401c860103ce) (w 0xef42fe85f90046 0x18141c480350bb6 0x108410286030012 0x1b32011c60d00f2)) (q (w 0xd7c0bf40358666 0xee1a885248073 0x8c026804b0c99 0x26e382802280f3) (w 0x8a050c1130045 0x11742ce40a98786 0x3c608e8022818b 0x189a086c3b70b3d)))))) (q (q (q (q (q (w 0x1ce431341138efa 0x55e0d28022823b 0x199c01141618c52 0x6661e0802282ff) (w 0x15d208fc11f0045 0xee433041a585b2 0xd62508034834f 0x8a096c12d0045)) (q (w 0x83c0da41ad878a 0x67e24b819e8377 0x6220f3c74d0545 0x126c1ae4189879a) (w 0xe607f8038840b 0x129a10ec63f0545 0x241d4423d8792 0xa161e485988483))) (q (q (w 0x7e2106c3bb0419 0xc3415041f98386 0x63622d818c852f 0x952037c06f02c5) (w 0x5ec01140a5814a 0x5ee0be802282c7 0x8a088c1110045 0x5dc011417d8306)) (q (w 0x5d60ba802282ef 0x8a095c12b0045 0x1340114125824a 0x12e0258022809b) (w 0x8a093c1270045 0x4a401141198232 0x4a60e1822e8047 0x83c08681a91009)))) (q (q (q (w 0x43634086b1014e 0x1dba0c1c1c507fd 0x6a602a817d0202 0x4b607881990259) (w 0xaac2d280ad0175 0x204042808b00ca 0x13b401840658662 0x58c026808a8063)) (q (w 0xae420e405780ae 0x2a421a40818cc6 0xde41a487c0810b 0x5dc09c40bb86f6) (w 0x164c156417782f6 0xd5c01d41c58ba2 0x8be24784848077 0x1d3a0e3c2e7038d))) (q (q (w 0xe0212ac5d9106e 0x80e2ec82550406 0x138c3e380310195 0x149c29586890b16) (w 0x2c40224031844a 0x19cc2b78637067e 0x5d43bf42558be2 0x2640c3819282eb)) (q (w 0xce410d82ca8327 0x36c03685a48437 0x1b607980f701b2 0x91a079c3f90391) (w 0x96c11e40f7837a 0x91e0258780847b 0xa860ed84050d79 0x46e0cc811b081d))))) (q (q (q (q (w 0x782156c3570a85 0x5ec21c42b98bde 0xb6a160c0a907d2 0x7bc12442c786da) (w 0x154026808283df 0x43c27b85968107 0xcdc13f8382821f 0xd6424885670906)) (q (w 0x16c033800c84ff 0x32033c0870112 0x19c043c2ab054a 0x43e08782c480cf) (w 0x126c19783670019 0xaae035800c854b 0xae2162c3e90641 0x7cc0068363065a))) (q (q (w 0x7ce2478369045e 0xa040a582630561 0x32117c0590116 0x9820f1c1e30472) (w 0x58c045423981e2 0xfa131c0fb00b2 0x8cc08f804b0182 0x126c20581d0807f)) (q (w 0x47e06182c68183 0x1a24339832b0431 0x6f60de85b083a3 0x866025804d0b49) (w 0x13407380d90b49 0x1e6419c805b0096 0x104401e40e782fa 0x3ec0198612807b)))) (q (q (q (w 0x50c0c942338726 0x1ddc10084f70d2a 0x29602180a50692 0x3ec3cc82ab0111) (w 0x224153800c8113 0xe4a0a1c17d0f32 0xfcc23b800d06d6 0x4820c9c00b07e2)) (q (w 0xdac10b41218016 0x30c153806b0a66 0x602100c00b01f6 0xbbc08f4181830a) (w 0x47e15f837102ae 0x47e08f81570cdd 0x47c10bc4490c6d 0xd4a08fc30d0832))) (q (q (w 0x1762153c34907fa 0x196c1ba81210326 0xfe40dd84e30cc2 0x4bc32085290a56) (w 0xa9c0c0850503de 0x7b4257864b0a36 0x30c053837108ea 0x2ec2bd81c48243)) (q (w 0x7bc28683490446 0x104a0c9c29b02de 0xfe40c9829902b2 0x5660ed81d90536) (w 0x19840c9c0f10e0d 0x192c09081d702b2 0xc2c17f82fd02ae 0x53a090c11f0a36))))))) (q (q (q (q (q (q (w 0x13a42c780d10476 0xa3c2e985cd0d8e 0x10243c186d908fe 0x45e0c08117037e) (w 0x48609081570cd1 0x15402c81eb00d9 0xfe4320406d8016 0x188c28d862f03de)) (q (w 0xa9c0c086370012 0x18dc004862e829f 0x188c053814f02b2 0xc2c17f811f0a36) (w 0x47e09086350242 0x48629884cd0279 0x1040a7c0fb0285 0xdd406885d702b3))) (q (q (w 0x3440ac85d88377 0x2a41f2415986ea 0x65432d82090212 0x1b2c05388050aae) (w 0x143414780ba8153 0x14bc2bf813d0d8e 0x138427384e90d96 0x19940ec847702b2)) (q (w 0x14a205dc0a70c96 0x1e6a0e2c1f50152 0xde4024857f02e6 0x1dd414785110ef6) (w 0x6fc41286c7097a 0x108405d8181038a 0x2ee053864b0cca 0x1ac429e80a50485)))) (q (q (q (w 0x1384272821f0d96 0xdcc061815905be 0x192c332830b067e 0x1aac06940a5814e) (w 0x17c36586990296 0x14427084df02f6 0x149405380c302b2 0x2c0cc80f10022)) (q (w 0x3c4008852507d6 0x29408b86610332 0x7140a681cd014e 0x7cc33780bb03b6) (w 0x1124332864b042e 0x2c17f830b023e 0xafc1b882ef08ee 0x100c3c140a58892))) (q (q (w 0x10a2069c349051e 0x61c29580b709c6 0x2de38c81f50996 0x19bc18582ff0175) (w 0x2ee005863703e6 0x138402f867b0aa9 0x564292817b07da 0x44061847700a2)) (q (w 0x18dc00580a701e2 0xedc330820f039a 0xecc05d814d06fa 0x56a008c00b014a) (w 0x4600880a508a2 0x146c06984dd016d 0x46224801080bf 0xcfc0b382330bb1))))) (q (q (q (q (w 0xfe41a9864105aa 0x1b12052c00b0cc2 0x55c23040118022 0x2ee0ab8626816f) (w 0xde208bc1570c69 0xf7a08fc29b046a 0x1cca0a5c53109d2 0x61c0c2869503de)) (q (w 0xc3c362414d8a8a 0x4720b9c0110bca 0x11340b9801102ae 0xf4130401182e6) (w 0xdb4309836d0dd6 0xf8a01ec3e30cde 0xf6337803d0472 0x49c092841f086d))) (q (q (w 0x640eb819b0232 0x11d419f858106d6 0xbc1d0411d8186 0x138c25c8389076e) (w 0x14ac2a282850b16 0x4ec05180990a4e 0x17c3d880d30e42 0x116c0e181d703be)) (q (w 0x48c09b402f8016 0x5dc0cd8119024e 0x3e406d80dd0016 0xb8410f8287005e) (w 0x198431b80c3023a 0x10843258665059a 0x10b43c1402f88ea 0x10dc21c83f7051a)))) (q (q (q (w 0x30c19f858107de 0x8fc1c6824280bf 0x1ec4390852b0de2 0x176414e870703ae) (w 0x4440968041009a 0xb843d0821f0b4a 0x11540bd865b00be 0x3c404980c300a2)) (q (w 0x70c01781990c6e 0x12ac017c00b08b6 0xdc40f6803d08ea 0xc542f283010622) (w 0x44336830d0c9e 0x7b42be81ae807b 0x34e22a865a80bf 0x64c0eb872107a6))) (q (q (w 0x7641a481ee81f3 0x69c05282cf0fa2 0x116c31b80f90cc2 0x199414d805f0cde) (w 0x19a432781c30c96 0xc042f2803d0962 0x19b418683150622 0xf6008837103da)) (q (w 0xf422681570225 0x941cc40118022 0x960bd83e90142 0x81c00682a907b5) (w 0xf617381c7094a 0x8ba02fc38f06dd 0x36410c85a5004e 0x3ec07480eb048e)))))) (q (q (q (q (q (w 0x1640b181cf0266 0x440d040278016 0x296108810e8143 0x7d207cc52f027a) (w 0x17c2eb410f8bda 0xfe410380870772 0xd6c1bf803d0c6a 0x18bc07e815705ce)) (q (w 0x33201ec00902ae 0x28401e82e70b5a 0x1d1201ec2fd016e 0x55c2ef40a18892) (w 0x2dc050831b0223 0x51c31b403d807a 0x196405bc64f0143 0x32089c03d0022))) (q (q (w 0xd6c07e82451066 0x10ac2ec41198942 0x37c08c411d86de 0xec1f6811b0272) (w 0xedc01a84730cc2 0x138405481b5036e 0x114432d820f023a 0x18201ac00b0942)) (q (w 0x139c26b852f05ba 0x2f410c403b89ca 0xe4c0b182630066 0x8c42d240338016) (w 0x1bc030c0830b6a 0x4e2037c10100d6 0x36406d80af00ae 0x5d40e680e901d6)))) (q (q (q (w 0x20f4037800d00b6 0x1be005810108ee 0xa0403380550b49 0x32033c2190202) (w 0x20f4033808b00b6 0x1ba033c2190202 0xfe402f85d906b6 0x11d415f8661034e)) (q (w 0xbf408980350cd2 0x20e01e80110cb2 0x18607e835b00c1 0x36c10c82630271) (w 0x3402d80eb01b2 0x184034806b039a 0x11dc07e803f107a 0xa7c01d40618016))) (q (q (w 0x176441b817106de 0x19a41ad80fd00c2 0xbf401a80830077 0xf408980110cb2) (w 0x15c02585a4806b 0x8041c9800f04c6 0x3f41ad82af0016 0x1fe440280f8801f)) (q (w 0x138427386cb0d1a 0x176441b836f02ca 0x18da025c1c3014e 0x4432c804b001e) (w 0xd4336845b0842 0xa5a007c03d0226 0x172c11f847f04d6 0x1860e187f90a72))))) (q (q (q (q (w 0x184104820f02bd 0x75c0a4843507ee 0x87c06c870701d6 0xb8401180410b4a) (w 0x3c4131805700b2 0x192c33280c30726 0x5f4157807506b6 0x12c007803f0332)) (q (w 0xbf4008865901fa 0xd4336845b0842 0x18dc005803d0226 0xbec41e400f807a) (w 0xe0c25b80238bb2 0x196417e835b01fa 0x70c08980a70022 0x3c25486690cda))) (q (q (w 0x11d40f6803d006a 0x126c122800c801f 0x78a01ac0fd040a 0x17a424884a3082e) (w 0x3f417d835904fe 0xcc31b403f8016 0x29c25b85d9107a 0x19b40e1866901fa)) (q (w 0xd6417d8035007e 0xcc11c81ae8067 0x19bc08982fd03da 0x4401e8659001e) (w 0x196418d80b6801f 0xf400785e50022 0x3bc156800c8067 0x19b2025c4a103ba)))) (q (q (q (w 0x19641ad804b0066 0xce17e803d0022 0x13841b7847d0bb1 0x193c18d866d0152) (w 0x17940e0803305c6 0x4432c800f06b6 0x1462019c2fd007a 0xdba025c37f107a)) (q (w 0x17641c0852b09c6 0x30c1c8804b01fe 0x704050864f0c6e 0x3c1ad85e5013e) (w 0x19a417e80110cb2 0x15b2025c03d0066 0x11c13785230f12 0x14140b7816b0052))) (q (q (w 0x4bc0fd80cb01a2 0x14a427085390b96 0x7041dd820f100a 0xc6c3368091013e) (w 0xb8c32783070632 0x179432586650096 0x19a40088659001e 0x1452025c03d0066)) (q (w 0x193c0eb837d100a 0x1660e084530bd2 0x133400d80430a45 0x14740b7816b0192) (w 0x11ac39184e10b8a 0x56c1e9813103f2 0x57405884550cb6 0x164336831b0c9e)))))))))) (w 0xcc334804b0cde 0x19940088659013e 0x3c2f281c10c96 0x4601b800f807a))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,3173137230899041058820),(4,2040039),(5,163),(6,14631420108),(7,118203741642805),(8,136903626825781),(9,9445746394416463192209),(10,14021056788619625930829),(11,77379554481080116186423441),(12,4686035996357056512053),(15,1315106069726666765),(16,762601289780525077914945159174),(17,1117016416673046544),(18,8892375604549863833773),(19,76473413536707950306107537),(21,633900261816965561004399525973),(23,23386791817766993523241903283452053478924765110325),(24,6510911005433813373948848412721158),(26,77077913344508114606178461),(28,1153045214430617745),(29,344406966260209358601740757249722356867125),(31,9408979020254092648605),(34,67102135271651103778979985),(38,9731907717),(40,824253300950188182),(41,1207024624592855044),(43,936843840987472005),(47,34156213156230585140027409),(49,1216014784571498502),(50,39881403943123953188259889733298126984),(51,74961702832821664457310353),(54,77077212075463599038013581),(55,23204159874495687441266753180650350765293366812725),(56,8301967182757513920662),(57,67102983767830900373586054),(60,136349240926345),(64,122416283436329225825599492),(66,8892402629997059768496),(67,123709689569425),(68,72845824349043035194138760),(71,1531274456545288211),(73,117110270566547),(75,51682885214227),(77,1499188),(78,14943123743886230568966),(80,136354543100117),(82,517249969381991904215428989827118587543589),(91,136354543099988),(93,16711843924),(95,136351724003460),(96,140203907670241),(98,1711436583985127484),(102,17047691390),(105,16644743268),(106,1148557009844887648),(107,155039394127890),(115,72845639868082703123513489),(118,5111711971772292256281481385705525),(120,15503646887),(121,420610109544294033325885302574594197520437),(122,8191340761509778399374),(123,1387177408666705940),(129,6247229771624791176886891294375942),(130,3910970977696532979718),(131,115465033918169381509677135),(133,572019281996005463),(134,15385147564058814881845),(135,4686022485558174400572),(136,16711385116),(138,6653432572926306143540192748372038),(139,16712073328),(142,5679701161644639281302990347739189),(143,4169432588352227950660),(144,1950094376336465940),(148,46691668915620048241965111134101348372),(149,1908913),(150,8892371075659052908680),(151,122113314269304002955452469),(152,74958013056127568376668189),(154,1135012671898484789),(158,11807303351597028188180),(159,14020966716625669070893),(161,8892312516218238148744),(165,15975704617828108115997),(166,153825243944818341567565991143493490597908),(167,1085487367500996744),(169,886442145340542819275419435078),(170,2555893128923655251886275052093448),(171,2039991),(172,10331293706490718953492),(173,136355549839465),(176,16711860310),(178,270245117116448776),(180,2031680),(188,8892267488468502978696),(189,16174686381),(190,16174686353),(191,2039860),(193,1000352270494192435406595129361),(196,1711473419906539573),(197,2031809),(198,115464222261430136812830767),(199,7464689339364227666481515552194605),(203,4612235510913610252317),(204,16175145191),(206,77380403053827703516528797),(207,1148554810285105371),(208,16711942240),(209,9408771827179080302737),(210,13023964319322235707412),(211,136354877808745),(212,8892344039765556920453),(213,7708107968795214563182757821292597),(214,16712081641),(217,1720444885033402462),(220,15238334720356054188119),(221,10331262168646527721492),(222,1711436584052023349),(226,626472622170932011342408155189),(228,420610109544294034534921802653665629536309),(232,309054618121269122691902417531447726050083228803940380),(233,292766964349321236),(234,1441220604597764125),(240,9445881505702342918306),(243,186922815889437),(249,77078356138419626899161245),(251,136354543165644),(252,15385147566805177770004),(254,6936846558870360446474261157658633),(255,572019281995890755),(256,8892299031259624218769),(257,74958713987364174378311740),(258,9408924968811891384480),(261,563003285842878534),(262,4612194980717195272240),(265,170158797820741757707687475590031625846792),(266,1022608598670481767612419940439),(268,9799082121),(269,8449581680390233628820),(270,549486988999696413),(275,6308945927),(277,3468379732013882720276),(278,15237506058024617959431),(283,140754602614879),(286,33853944789828779494457388),(288,8855509139100794405047),(290,9445818456959444689053),(292,15053020595190753755202),(293,42374172997506639345862977524197367940),(294,1148557009375445055),(295,563003286044237884),(298,846825946618403321258921615442),(300,1711436586065436741),(302,4612077878327770497053),(303,77380144830940816575168676),(305,936843840786145416),(306,1769950940997263366),(307,76473450412173454421926028),(308,1148550411231920273),(312,4612194980716322758709),(313,2515281262251981731506388558430236),(315,1860056472676393039),(316,128452427041132916653998094),(317,11807303351597028188189),(318,12138466567739165966416),(321,122060489269405),(324,7748194942241286616875219410231340),(325,68010194893611054184792209),(329,153935184896017),(336,14093884498193162969135),(337,8322211925),(338,1148550411231789246),(345,15384998935372755279892),(347,1612349146651205719),(352,1153054011127627949),(354,596757225082654602035285229700),(361,1860038328989663254),(364,15385147560757058314260),(380,37783101282034714921148469),(381,15101288605),(385,1010265461698437987236542169117),(399,2150173130585465956269840052797468),(401,1842008535035191302),(402,1117016417478811854),(403,34156213174242234870497328),(414,13208440776058034995287),(423,311992929976338370547801489474),(434,120411020517526),(448,1441214007528095761),(451,47834460495901),(457,67103315912816914985099409),(459,563000536660975669),(463,2072663),(466,549700692219197857197966205078),(483,8195039304452853096163089016373292),(485,1657456611449176161),(492,563012082002829357),(494,14020088513049668362285),(506,51177428023221085793878941840464576518),(522,436899746758705172),(526,1823994134176776196),(529,67133762608537995128238390456628027445),(535,419246653542222150748269365000684769017862),(537,8264961068879242076213),(547,468418346409426952),(560,16711598164),(561,1720444884026400827),(572,122113314269304002955452476),(573,963856087936049173),(576,53332153065494),(585,468418346409443336),(588,140202498285725),(598,3481969),(601,1769950938648330244),(602,193520556679197),(603,508942496047464465),(607,119687567288493311217205314),(610,15385147558008749203476),(611,3800421128089433776150),(612,1783483730447679532),(613,292768064666255380),(614,3547445),(617,3318029),(619,3481873),(620,124825428261902437403082761),(627,3514649),(628,3547417),(629,3318043),(632,3514653),(633,3547421),(634,391858252255772692),(635,3252517),(638,106691540967682999782490121),(641,257522661627212913174079209538),(642,14942340130748496445506),(645,1819512527466643500),(646,1842030525603495980),(651,27917451272),(656,2039915),(657,51177427936563469212387987540404125700),(658,136354073264332),(664,3547457),(666,11990861078954968186946),(669,1387177408264028189),(671,8302034751047588880529),(672,6936846556150277352341345514569732),(674,14610298737421724516418),(676,1531279404817883165),(678,1265562078530797588),(679,414377899525832712),(680,153937332576278),(683,15384967400829514850324),(687,13208364209916567281702),(689,3449175),(692,11363577191111095369757),(700,1585335794821365789),(701,3514721),(702,140754602877111),(705,633900261816965561004399952017),(707,3481957),(709,3383655),(712,3481959),(714,11806479219254303629329),(717,1148554809278374045),(724,14020097521898996146236),(727,32038969451239472898392073),(729,140202431127709),(730,136353871487108),(731,12101573075742046683204),(733,270245118055989268),(740,13023838211936069525533),(753,38085332759438776219418673),(755,7139717697535322645810782765695020),(756,1148557008301646014),(780,3837359668177185939464),(781,4169428084752600719382),(782,1477237858623922246),(783,2211045119104011747347490360803356),(793,572019281996030039),(803,210562987049040),(815,2576128492272046993798201755557932),(821,436899746758688776),(825,1540287703718486098),(827,20771337599841348607198328976205774877),(828,1720444885033271358),(830,193522435891277),(834,423386198426435592),(835,4649056922773817270316),(836,3383639),(837,4169428084752600719427),(838,3416445),(839,563012082338471996),(841,4686035998008136097852),(842,218257487446025),(844,3383679),(846,3121521),(847,16980295862),(848,1387154319325175837),(851,9445881505701738938530),(852,27807507699143586152136724),(855,176478126587984),(856,3416405),(858,3579082728199984545812),(859,2629941),(866,2072660),(869,3416373),(873,2793781),(880,13134568226422474448964),(883,37783433282875301464145940),(884,4686035995257544884284),(885,140203706269879),(887,314473646385412919117069566022),(888,3449161),(889,1441221708136063035),(890,3837359667078345834504),(891,3837359668177857462280),(894,4612235510914550038588),(895,4612235510914415722556),(901,1711437685778513980),(906,16711598144),(907,8892262985418631422092),(909,193521630584924),(910,4169432588352093732872),(912,4612235516959917588540),(913,4612235516959917514800),(915,14020088513050473668653),(916,1531279404817883156),(925,153935184723973),(926,2040001),(928,15790975927630359339028),(929,1139547059999326365),(930,16913473660),(939,1873554624960036872),(949,14020088513050473963580),(956,1585335794821480477),(963,14020088513050138124341),(965,1153061708514443439),(966,1148550411634614455),(970,1950091627557437460),(972,72845344589573134576918664),(974,9445881507353825247377),(978,9445881507354093682848),(983,140200014823574),(984,1441220604597878837),(985,8301958157414907936913),(986,15053034108739421585474),(987,14020088505352482988085),(991,193520556802065),(1001,1720444884026613847),(1006,14020097521897586565173),(1013,13208364209916567281715),(1015,77379554490085665703985309),(1016,563003285440045109),(1025,14093884496543895789647),(1026,1878056575655444533),(1027,1842020080779714564),(1029,13577312605488242360365),(1032,14905541226988472623148),(1037,11363649248705133256724),(1051,16644177929),(1054,1117016417277452433),(1057,140204377366732),(1064,1148554259522642124)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601279,get4 s2601279 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601279 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3e008800f02d1 0x4614786471005 0x6e2ec88370c31 0x83c1db810d0ead) (w 0x20dc14e866a8067 0x2342d740378bb2 0x105406881510362 0x7d413d80e303f6)) (q (w 0x19b201ec1c1013e 0x15d434684530fba 0x191432c86690e36 0x1b14258404b801e) (w 0x12c33782bf0afa 0x1114081404b8c6e 0x1ca40688029011e 0x29c35a85510586))) (q (q (w 0x1334358804b0c9e 0x1c6c2bf857509d2 0x1914334800f0536 0x197a025c18b0cb2) (w 0x9ec0fa8377096a 0x13a4365852f0afe 0x1660e084e109ce 0x140c3808d0d51)) (q (w 0x32c0688029008e 0x16604f81c100b2 0x138416c84530cd9 0x19b4278874080c3) (w 0x14046845301c6 0x11c325800f059a 0x18406580d10052 0x16322809f0382)))) (q (q (q (w 0x714337833f0499 0x3c166805906ee 0x7042e4864b0cca 0x1432787f10cda) (w 0x19640c586450bca 0x6ac1bd40058096 0x1a34297857f06ee 0x16627084e709d2)) (q (w 0x342da806d0e2d 0x3ec04480e7009a 0xcfc146817d0b66 0x1efc1bb837b0bb2) (w 0xa54017404d801e 0x116c37e86ff0686 0x114c33684ab0386 0x1964322800f08ea))) (q (q (w 0xa341318392805f 0x1041bb837b067e 0xdc26280d10aea 0x3c32580590386) (w 0x4fc34340598016 0x1a343d881fb037a 0x1342bf85750a62 0x19b40e18665001e)) (q (w 0x2c31b866f03e6 0x7cc3368059012a 0x1964322802f0cde 0x99a017c00b0c6e) (w 0x10402d854f0412 0x8040a187430a4a 0x19b4061836501f6 0xbbc05387f1006e))))) (q (q (q (q (w 0x1914007802f0c9e 0x12c00286370cb2 0x2c35340058316 0xde00583a4805f) (w 0x112025c00b00a1 0x2c0f040458016 0x148c36980808017 0x4bc0fd816f02d6)) (q (w 0x35a026c2b30a52 0x1b9c09880530006 0x134c27584f7003e 0x5ac0d8850b0992) (w 0x3942ca81d503ea 0xf64278852901c6 0x11443368741098a 0x19a4332800f0716))) (q (q (w 0x5a42f281c1013e 0x10c023804c8007 0x3c362820f0a9e 0x70404f864b0cca) (w 0x7e32d81690bca 0x1334021842f03e1 0x20142ae854f0a52 0x1b140eb8549041e)) (q (w 0x3c00f866f0bd2 0x27c002864b0cca 0x196c0b485e50382 0x19b413880b6803f) (w 0x14001865b003e 0x1762001c66902d2 0x69c03783f900be 0xcdc1ad803b0cc2)))) (q (q (q (w 0x11d415f80050006 0x114c327866902d2 0x7c01f866e803f 0x193a00fc003000a) (w 0xbec006403b872e 0xa2c25483590a7e 0xe042ec8101002e 0xf4c3db85c50a62)) (q (w 0xb8c19884550cb6 0x7c33681c30076 0x1400786690006 0x12001c16903da) (w 0x19b401d800d8142 0x5a40078451002f 0x14c1db86e0803f 0x1a5409684d10cc2))) (q (q (w 0x5f431b81870212 0x1242b4819501ca 0x161c0208837008e 0x15642a784cd09e6) (w 0x192c2a4820f0aba 0x193a01fc1c1013e 0x7c32d803f001a 0xc0b4800f0bca)) (q (w 0x83c2a6811c801b 0x3c229864f014e 0x7c32d8017000a 0x5a40078003001a) (w 0x240ab862e8007 0x362248002800b 0x188200bc44d0005 0x1cf40ab8627072e)))))) (q (q (q (q (q (w 0xc006800f0e8a 0xacc28b4003802e 0x6ea006c0a70382 0x3643d9400f89c2) (w 0x5e03385250156 0x96c129827d0c39 0x8a41a686ee803f 0x19541cf866c807f)) (q (w 0x14ea028c003009b 0x14e0e1809f029a 0x179418f80fd0055 0x7c19f82f300a6) (w 0x18cc112810b0cb2 0x19840d383f901e6 0x70c17e86650c96 0x4ba015c0030caa))) (q (q (w 0x141418f80530d6e 0x14c41c0802280a7 0x1e1c2f285c5033a 0x14c128825b063a) (w 0x192c17983470cb2 0x116c33482fd0cca 0x70c0f684650952 0x8e00186550cde)) (q (w 0x14c14d86af025d 0x1f403240538a0a 0x20f410c80f500fe 0xe0433c85d903ae) (w 0x24c0ce85310d32 0x17142dc81f701fa 0xc743c386590bca 0xbf4128825b0622)))) (q (q (q (w 0x18dc0e1845b0cd2 0x5c09583ae80b3 0x176410f83f70072 0x1a641c082d10366) (w 0x17142dc85310d12 0x3c422a865b0b52 0x7b423284a90cd2 0x19642f2866f0c6e)) (q (w 0xbc4180830905ea 0x193c011805900a6 0x70c17e86650c96 0x12a401580030caa) (w 0x5a402881ed08ca 0x7da00bc6690cde 0x17942ec85830026 0x87417584b70cb2))) (q (q (w 0x5c15f80a70fe2 0x1194254845b05fa 0x195433781c303da 0x19a40b480510006) (w 0xb422280208027 0xa4413c82d705a2 0xc32a864b0442 0x1a342b187270ed6)) (q (w 0x6cc2e585cd0b9e 0x4c1fe834d0392 0x5a402881c308b6 0x19bc33486650c96) (w 0x1952009c0030caa 0x21a00bc003073e 0x52c2f287ef0506 0x11940f684a901e2))))) (q (q (q (q (w 0x196407f803b0c6e 0x17642e1857b0e36 0x1c2c2e285310702 0x86334866f0386) (w 0x1154051881b0cb5 0x7642a08505078e 0xcfc0fb867904a2 0x1334332864b0042)) (q (w 0x9dc01d86990d12 0x15ec38d86590b72 0x19a438585c50b86 0x19bc00186550386) (w 0x87c22a82408043 0xaec3e982d107ee 0x1a2401d80210696 0x1c2c31b85b90d32))) (q (q (w 0xc32a866f0386 0x110c0c781048043 0xcf4231822d0abe 0x840d3866107f2) (w 0x162c26686690cca 0x1a640c685c1095a 0x1c2c2e285310b72 0x19bc02881c30026)) (q (w 0x4e001865502d2 0x120412483230455 0x2c43d74021844e 0xc0407882370042) (w 0xc32a86650c96 0x8e0e186690d1e 0x19a401182f901a5 0x7b425886370026)))) (q (q (q (w 0x19b43f8864f06e2 0x5a40018655073e 0x6e42b940238cc2 0x107425f830309fe) (w 0x111c0238695100e 0x131c18980b50166 0xae112829b013e 0x1bac13983f7003d)) (q (w 0x7e19f8341068a 0x47c2b9825703a1 0x192c015801f06f2 0xe6c0d382bf0cca) (w 0xc32a82250536 0x95419d8026803f 0x136401e84410bca 0x13a426684f30d12))) (q (q (w 0x15fc2b988370a62 0x19b400f871b0dea 0x69c1b886650c96 0x19a4112829b0736) (w 0x32a00fc0030caa 0x10c19180278252 0x82c24084930492 0xc8c109402b844a)) (q (w 0xd1425f82490d2a 0x1e52016c2250416 0x140c2bf80c70886 0x2cc01683790dee) (w 0x70c347802b016a 0x192c14d8225003e 0x69c00186550cca 0xa8a00fc39b0cd2))))))) (q (q (q (q (q (q (w 0x8c00f864f0fe2 0x4c00186550c6e 0x18dc06a801f82d2 0x6142f140238026) (w 0xe62dd84cb03a6 0xc9c41b816700cd 0x88414882750926 0x19c2ec403b8cd2)) (q (w 0xf6334816702e2 0x10ec22e820d069d 0xf4c01d803d0e46 0x16cc22a865b02b6) (w 0xe404f85e50126 0x19a432a86650c96 0x70c32c800308ea 0xb4c293403b8cda))) (q (q (w 0xf439181fb087a 0x16cc22a865b07a6 0xec04f85e50126 0x19a432a86650072) (w 0x1964001801308ea 0x19b40e18637003e 0x66a01cc1690046 0xe405881e901e2)) (q (w 0xe633086370026 0x2b402a805701d9 0xcc42d9824b010e 0x54a01dc0ff06c2) (w 0x179404f81f90b1a 0x196c1c483d30076 0x7b4112820308aa 0x5a4011866d0386)))) (q (q (q (w 0xe6c0d380030caa 0x18dc0f486690072 0x7c32c801306c2 0x176424c883c8047) (w 0x19a417584b706fe 0xd8417e81c3014e 0xc6c2f280fd0026 0x193c1518169072e)) (q (w 0x196400186550046 0x19f425f4013803e 0x3442ba86950ef2 0x5c336812905b2) (w 0x192c04f84c70166 0x5a400186550cca 0x11c094873a802f 0x92401088070646))) (q (q (w 0x1a4c00882270622 0x460e1845b068e 0x7e29284110dd5 0x20da011c5b30436) (w 0x8a01cc041029e 0x1a1404a865b067e 0x1994325802702aa 0xe432a82250842)) (q (w 0x1fc4327866f0b66 0x5a400182ed009a 0x4c32c80170bca 0xb4128801e804f) (w 0x1954332864b067e 0x193c2d980030026 0x5c2f281690fe2 0x192c0948158803f))))) (q (q (q (q (w 0xc00986550cca 0xe60b480170bca 0x8e10d88430045 0x6c01dc079029d) (w 0x254011865b076e 0x2d4059801f0072 0x16cc31b8093004e 0x193c10580110cde)) (q (w 0x5c2f2804d0fe2 0xbb400986650c96 0x198411281690cb2 0x179a008c0030caa) (w 0x2c42b9804b0276 0xc440788021042a 0x76c0ec8637049e 0x192c1a386930032))) (q (q (w 0x70c00981990cca 0xc32a839f0cda 0x3c41d5401782d2 0x5c337840b0c6e) (w 0x196400880130332 0x1a2435082d08023 0x34427084df0d96 0xc32a85e5013e)) (q (w 0x9ec33b401782d2 0xd2c1a6870b031a 0x137c34c868d0386 0x27c07b84e70a5e) (w 0x196a00cc4e10d96 0xaa41fb82c1056e 0x7a433082a50912 0x19bc060849b0016)))) (q (q (q (w 0x192c26f858b0032 0xcfc00880130cca 0xc32a85e50c6e 0x39200dc16900a2) (w 0x151418e874109e2 0x7e0e1834b069a 0x2c0f4805d0549 0x13c00f866f0936)) (q (w 0xabc0be86950116 0x1764059804101fe 0x6c14980cb01a2 0x4400986650c96) (w 0x179404f8637067e 0x5a402880030caa 0x1ed40a0850c8017 0x794038401b83f6))) (q (q (w 0x1ba43da8720803f 0x7c01b813b1022 0x92412882830a4a 0x2d4403864f083a) (w 0x1cec05380990162 0x199432580d1019e 0x18dc00880fd0386 0x1440b4845b067e)) (q (w 0xc32a834d0696 0x1bcc0c6801a803f 0x1a64297870b08d6 0x138426f84e70d1a) (w 0x192c22d834d003e 0x70c00186550cca 0xa9200dc16900a2 0x7e24d81e9048a)))))) (q (q (q (q (q (w 0x98c0bc80bf006d 0x10441b81a9055e 0x18dc00f866f0036 0x2c07e833f0026) (w 0xa0c01d400b8022 0x4c053864f0126 0xe143f782ea8037 0x1c2c30f846a8043)) (q (w 0x7c31b402388b6 0x19bc09d8288803f 0x3c43c682210096 0x19cc21f8661002e) (w 0x1a2434c86a10a76 0x2c427084df0d96 0x27c11580d10c6e 0x4c21086550bca))) (q (q (w 0x1440e180110006 0x8f200bc00b02d2 0x7e4297813d07ea 0x138427386cb098a) (w 0x18a013c1c301a2 0x6cc03b807b04da 0x149c296869909ae 0x76c285818302da)) (q (w 0xde22d810f03b2 0x176400d80e703ed 0x4ec076804f006e 0x107426a83310a16) (w 0x28c04c82650c9e 0x7640138095014e 0x192c113810f03b6 0x7b400984210cca)))) (q (q (q (w 0x5c07e81c308ca 0x2c31b845b0022 0xc32a816900a2 0x2fc03c81a88037) (w 0x51405240278172 0x7e42ab8805032a 0xde0e186cb0d1a 0x6c3378361003d)) (q (w 0x5e00b80110026 0xf4432d83f70109 0x174c23583dd0366 0x107440881210b8a) (w 0x179404f8097021e 0x2c0e186650c96 0x4415780470086 0x5c009883702fa))) (q (q (w 0x5a422d80030caa 0xd54022401b80a2 0x6c0a78263004e 0x20dc15780410c6e) (w 0x6e0098011002e 0x7a40d1832505d5 0x2c407f82690f3a 0x179404f822b0c6e)) (q (w 0x1440e180030caa 0x20dc157800b02d2 0x6c337849b002e 0x82005c0110026) (w 0x2c080879910a2 0x5f400d866f0936 0x5c0208837055e 0x2e00980030022))))) (q (q (q (q (w 0x1412008c25f0589 0x173c2118015018a 0x70c29685c10ab2 0x560ab800a8027) (w 0x13f200bc1a10015 0x65c38d871d0876 0xc54112829b0772 0x1124005401b8396)) (q (w 0xa6c0d28578803f 0xc329847b0cae 0x18bc00d86388043 0x2431180210c6a) (w 0x6e00a801f0016 0x6c010c1110015 0x1c540054017802e 0x67c043879c8037))) (q (q (w 0x55c00d4027892e 0xc314401b8016 0x1d14001869e8073 0xc423c403b8016) (w 0x14ec00c8443013a 0x27c0e080f30216 0x131c05a80b30772 0x64013863a8033)) (q (w 0x18c431385d705d2 0x27c0e08387096e 0xec317800b0c46 0x5c00580090072) (w 0x8400a86350036 0x5e04387a4802b 0x66005801f0e89 0x16dc15e801d0965)))) (q (q (q (w 0x6e4378867309f6 0xa42b985770d12 0xee411286f706f2 0x96429a401d8536) (w 0x116c2db8425022a 0xd2c1dc822507f2 0x14dc2dc810b069a 0x7430d401f8b42)) (q (w 0xc0b0800a803b 0x86002800a8007 0xac05980b50059 0x62434e83ca804f) (w 0x9c0ab86228053 0xee414d868f0052 0x640e181ed0016 0x9e00d80030042))) (q (q (w 0x9c010868b0039 0x7600581a10006 0x7600e81170015 0xa84231880b0209) (w 0x1a6411684ad0746 0x8c00f85c10b16 0xd2c1fc83b9044a 0x7fc290810b069a)) (q (w 0x3f419f837f051a 0x7e1b880e10216 0x1400f80cd0015 0xcc400d81c30006) (w 0x741748015057e 0x742cd80190016 0x2c08b800b002a 0x7c05d800a803f)))))))) (q (q (q (q (w 0x6442c887ea803f 0x18c40e480130772 0x70c22d83f9007e 0x175a009c623056a) (w 0x125c0cf80fd002e 0x70c009863b096e 0x55c1cb82fd014e 0x54005801f000a)) (q (w 0xc00c801b003a 0x2a002c00b022e 0x4e005815708c2 0xc00d84330545) (w 0x34408381fc802b 0xdc27085610b96 0xc5c22d80a7056a 0x18c41518397060a))) (q (q (w 0x108400580090c5e 0x188c00d8003000a 0xedc31640178026 0x110c2a9802509b2) (w 0x9740f38135001a 0xafc0f680e10636 0x631182a30002 0x1c31681090021)) (q (w 0x124039803302ca 0xe0c2eb80dd051a 0xafc1348035040a 0x1e07e8361014e) (w 0xbf419482b3001d 0x5ec00085df000e 0x29c1b0878b005e 0x13d405882a30386)))) (q (w 0xad400281ad044a 0x18ec3178015014e 0xc00d80130012 0x2c0ab800b002e) (w 0x125400b863a8003 0x55c002800b0002 0xe04d80018016 0xc31b800102fd))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601279 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 (R u1 Z1677 1) 37),Z2816,(R Z4025 u20 20)⟩,⟨Z400,(R u101 Z1988 101),Z3246,Z400⟩,⟨Z818,Z2332,Z3506,Z818⟩,⟨Z1226,Z2484,Z3775,Z1226⟩⟩,⟨⟨(R u1 Z43 1),(R u36 Z1770 36),Z2859,(R Z4050 u27 27)⟩,⟨(R u12 Z472 12),Z2035,Z3304,(R u12 Z472 12)⟩,⟨Z980,Z2353,Z3610,Z980⟩,⟨(R u92 Z1425 92),(R Z2618 u59 59),Z3826,(R u92 Z1425 92)⟩⟩,⟨⟨Z141,(R (R u36 Z1842 36) u44 44),(R u57 Z2926 57),Z4073⟩,⟨(R u79 Z556 79),(R (R Z2138 u44 44) u58 58),Z3327,(R u79 Z556 79)⟩,⟨(R u21 Z1080 21),Z2383,Z3661,(R u21 Z1080 21)⟩,⟨Z1512,Z2680,Z3877,Z1512⟩⟩,⟨⟨Z300,(R u101 Z1933 101),(R u57 Z3117 57),(R Z4151 u60 60)⟩,⟨Z671,(R (R Z2222 u105 105) u123 123),Z3433,Z671⟩,⟨(R u85 Z1169 85),(R u79 Z2418 79),Z3718,(R u85 Z1169 85)⟩,⟨Z1592,Z2777,Z3950,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1712,Z2830,(R Z4029 u20 20)⟩,⟨Z404,(R u101 Z2000 101),(R Z3262 u123 123),Z404⟩,⟨Z883,Z2339,Z3522,Z883⟩,⟨Z1288,(R u57 Z2490 57),Z3782,Z1288⟩⟩,⟨⟨(R u1 Z90 1),Z1782,(R Z2883 u64 64),(R Z4055 u27 27)⟩,⟨Z478,Z2051,Z3312,Z478⟩,⟨(R u92 Z1029 92),Z2359,Z3615,(R u92 Z1029 92)⟩,⟨(R u92 Z1435 92),(R (R Z2641 u113 113) u123 123),Z3830,(R u92 Z1435 92)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2973 121) 122),Z4078⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z2143 u44 44) u58 58),Z3335,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u85 Z1111 85),Z2390,Z3668,(R u85 Z1111 85)⟩,⟨Z1518,(R u37 (R u21 Z2710 21) 37),Z3881,Z1518⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1959 37),(R (R Z3179 u58 58) u64 64),(R Z4162 u60 60)⟩,⟨Z720,Z2261,Z3439,Z720⟩,⟨Z1190,Z2425,Z3742,Z1190⟩,⟨(R u79 Z1598 79),Z2792,(R Z3982 u20 20),(R u79 Z1598 79)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1727 36),Z2840,(R Z4033 u20 20)⟩,⟨Z429,(R u36 Z2017 36),Z3293,Z429⟩,⟨Z921,Z2343,Z3546,Z921⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2562 u58 58),Z3789,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),Z1809,Z2906,(R Z4059 u27 27)⟩,⟨Z512,(R Z2058 u100 100),Z3316,Z512⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2368,Z3619,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1461 21),(R (R Z2646 u113 113) u123 123),Z3854,(R u21 Z1461 21)⟩⟩,⟨⟨Z262,Z1905,(R u122 (R u121 Z2977 121) 122),Z4123⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z2191 u44 44) u59 59),Z3375,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1131 21),Z2409,Z3689,(R u21 Z1131 21)⟩,⟨Z1548,Z2753,Z3885,Z1548⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),Z4167⟩,⟨(R u79 Z772 79),Z2276,Z3456,(R u79 Z772 79)⟩,⟨Z1202,Z2435,Z3756,Z1202⟩,⟨(R (R Z1627 u16 16) u28 28),Z2796,(R Z4012 u60 60),(R (R Z1627 u16 16) u28 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1737,Z2854,Z4044⟩,⟨(R u12 Z462 12),Z2025,Z3297,(R u12 Z462 12)⟩,⟨Z967,Z2347,Z3568,Z967⟩,⟨(R u92 Z1375 92),(R Z2590 u113 113),Z3816,(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1822 36),Z2911,(R Z4063 u27 27)⟩,⟨(R u79 Z550 79),(R u57 Z2074 57),Z3321,(R u79 Z550 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2373,Z3653,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1501,(R u36 Z2653 36),Z3873,Z1501⟩⟩,⟨⟨Z287,(R u37 Z1911 37),(R u122 (R u92 Z3094 92) 122),(R Z4138 u60 60)⟩,⟨(R u79 Z645 79),(R (R Z2217 u105 105) u123 123),Z3403,(R u79 Z645 79)⟩,⟨(R u21 Z1144 21),Z2414,Z3712,(R u21 Z1144 21)⟩,⟨Z1557,Z2768,(R Z3915 u60 60),Z1557⟩⟩,⟨⟨(R Z378 u16 16),Z1983,(R (R Z3232 u59 59) u64 64),(R Z378 u16 16)⟩,⟨(R u79 Z776 79),(R u37 Z2296 37),Z3496,(R u79 Z776 79)⟩,⟨Z1218,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761,Z1218⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z2811,(R Z4020 u20 20),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 (R u1 Z1678 1) 37),Z2823,(R Z4026 u20 20)⟩,⟨Z401,(R u101 Z1995 101),(R (R Z3258 u123 123) u125 125),Z401⟩,⟨(R u21 (R u1 Z836 1) 21),Z2333,Z3517,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1227,Z2485,Z3776,Z1227⟩⟩,⟨⟨(R u1 Z45 1),(R u36 Z1771 36),Z2863,(R Z4051 u27 27)⟩,⟨(R u12 Z473 12),Z2045,Z3306,(R u12 Z473 12)⟩,⟨Z985,Z2354,Z3612,Z985⟩,⟨(R u92 Z1427 92),(R Z2619 u59 59),Z3827,(R u92 Z1427 92)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u36 Z1843 36) u44 44),(R u57 Z2927 57),Z4075⟩,⟨(R u79 Z557 79),(R (R Z2140 u44 44) u58 58),Z3328,(R u79 Z557 79)⟩,⟨(R u21 Z1081 21),Z2385,Z3663,(R u21 Z1081 21)⟩,⟨Z1513,Z2686,Z3878,Z1513⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u101 Z1934 101),(R u57 Z3118 57),Z4154⟩,⟨(R Z694 u16 16),Z2250,Z3434,(R Z694 u16 16)⟩,⟨(R u85 Z1170 85),Z2420,Z3719,(R u85 Z1170 85)⟩,⟨(R u79 Z1595 79),Z2778,Z3951,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u36 Z1723 36),Z2837,(R Z4030 u20 20)⟩,⟨Z405,Z2009,(R (R Z3263 u123 123) u125 125),Z405⟩,⟨Z901,Z2340,Z3524,Z901⟩,⟨Z1293,Z2541,Z3784,Z1293⟩⟩,⟨⟨(R u1 Z92 1),Z1783,(R Z2884 u64 64),(R Z4056 u27 27)⟩,⟨Z492,Z2052,Z3313,Z492⟩,⟨(R u92 Z1033 92),Z2362,Z3616,(R u92 Z1033 92)⟩,⟨(R u92 Z1438 92),(R (R Z2642 u113 113) u123 123),Z3832,(R u92 Z1438 92)⟩⟩,⟨⟨Z173,(R u101 Z1890 101),(R u122 (R u121 Z2974 121) 122),(R Z4097 u60 60)⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z2165 u105 105),Z3337,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1128,Z2394,Z3670,Z1128⟩,⟨Z1519,(R u37 (R u21 Z2716 21) 37),Z3882,Z1519⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1960 37),(R (R Z3180 u58 58) u64 64),Z4164⟩,⟨Z721,(R (R Z2273 u76 76) u100 100),Z3447,Z721⟩,⟨Z1191,(R u79 Z2426 79),Z3746,Z1191⟩,⟨(R u79 Z1599 79),Z2793,(R Z3985 u27 27),(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u36 Z1728 36),Z2841,(R Z4034 u27 27)⟩,⟨(R (R Z455 u89 89) u105 105),Z2019,Z3294,(R (R Z455 u89 89) u105 105)⟩,⟨Z922,Z2344,Z3563,Z922⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2563 u58 58),Z3791,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),Z1811,Z2907,(R Z4060 u27 27)⟩,⟨(R u12 Z516 12),(R Z2060 u100 100),Z3317,(R u12 Z516 12)⟩,⟨(R u85 Z1060 85),Z2369,Z3620,(R u85 Z1060 85)⟩,⟨(R u21 Z1467 21),Z2647,Z3861,(R u21 Z1467 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1907 37),(R u122 (R u121 Z2978 121) 122),Z4129⟩,⟨Z618,(R (R Z2193 u44 44) u59 59),Z3378,Z618⟩,⟨(R u21 Z1133 21),Z2411,Z3707,(R u21 Z1133 21)⟩,⟨Z1549,Z2764,Z3886,Z1549⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1971 37),(R Z3208 u125 125),(R Z349 u69 69)⟩,⟨(R u79 Z773 79),(R u37 Z2278 37),Z3458,(R u79 Z773 79)⟩,⟨(R Z1205 u20 20),Z2437,Z3758,(R Z1205 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z2797,(R Z4017 u20 20),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1755,Z2855,Z4046⟩,⟨(R u12 Z463 12),(R u36 Z2028 36),Z3298,(R u12 Z463 12)⟩,⟨Z969,Z2348,Z3569,Z969⟩,⟨(R (R Z1393 u89 89) u123 123),Z2594,Z3820,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1825 36),(R u57 Z2923 57),(R Z4064 u27 27)⟩,⟨(R u79 Z551 79),(R u57 Z2076 57),Z3322,(R u79 Z551 79)⟩,⟨Z1076,Z2374,Z3654,Z1076⟩,⟨Z1504,(R u36 Z2659 36),Z3874,Z1504⟩⟩,⟨⟨Z288,(R u37 Z1913 37),(R u57 Z3106 57),(R Z4145 u60 60)⟩,⟨(R u79 Z647 79),(R (R Z2219 u105 105) u123 123),Z3427,(R u79 Z647 79)⟩,⟨Z1154,(R u79 Z2415 79),Z3713,Z1154⟩,⟨Z1562,Z2770,(R Z3943 u20 20),Z1562⟩⟩,⟨⟨(R Z379 u16 16),(R u101 Z1985 101),(R (R Z3233 u59 59) u64 64),(R Z379 u16 16)⟩,⟨(R u79 Z805 79),(R (R Z2325 u105 105) u125 125),Z3500,(R u79 Z805 79)⟩,⟨Z1220,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762,Z1220⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z2812,(R Z4021 u20 20),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1692 65) 101),Z2824,(R Z4027 u20 20)⟩,⟨Z402,(R u101 Z1996 101),(R (R Z3259 u123 123) u125 125),Z402⟩,⟨(R u21 (R u1 Z842 1) 21),Z2335,Z3519,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 Z1242 57),Z2486,Z3778,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1773 36),(R Z2880 u64 64),(R Z4052 u27 27)⟩,⟨(R u12 Z474 12),Z2046,Z3307,(R u12 Z474 12)⟩,⟨(R u92 Z1020 92),Z2356,Z3613,(R u92 Z1020 92)⟩,⟨(R u92 Z1429 92),Z2630,Z3828,(R u92 Z1429 92)⟩⟩,⟨⟨(R u12 Z152 12),(R (R u36 Z1844 36) u44 44),(R u57 Z2928 57),(R Z4076 u60 60)⟩,⟨(R Z562 u76 76),(R (R Z2141 u44 44) u58 58),Z3331,(R Z562 u76 76)⟩,⟨(R u21 Z1083 21),Z2387,Z3665,(R u21 Z1083 21)⟩,⟨Z1515,Z2691,Z3879,Z1515⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1938 101),Z3158,(R Z4156 u60 60)⟩,⟨(R Z697 u16 16),Z2252,Z3436,(R Z697 u16 16)⟩,⟨(R u85 Z1171 85),(R u79 Z2421 79),Z3721,(R u85 Z1171 85)⟩,⟨(R u79 Z1596 79),Z2790,(R Z3958 u60 60),(R u79 Z1596 79)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u36 Z1724 36),Z2838,(R (R Z4031 u20 20) u60 60)⟩,⟨(R u1 Z417 1),Z2011,Z3291,(R u1 Z417 1)⟩,⟨Z903,Z2341,Z3525,Z903⟩,⟨Z1296,Z2553,Z3786,Z1296⟩⟩,⟨⟨(R u1 Z99 1),Z1785,(R Z2885 u64 64),(R Z4057 u27 27)⟩,⟨Z503,Z2053,Z3314,Z503⟩,⟨Z1038,Z2365,Z3617,Z1038⟩,⟨(R u92 (R Z1441 u76 76) 92),(R (R Z2644 u113 113) u123 123),Z3833,(R u92 (R Z1441 u76 76) 92)⟩⟩,⟨⟨Z179,(R u101 Z1895 101),(R u122 (R u121 Z2975 121) 122),(R Z4098 u60 60)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2170,Z3339,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1129,Z2399,Z3680,Z1129⟩,⟨Z1536,(R u37 (R u21 Z2720 21) 37),Z3883,Z1536⟩⟩,⟨⟨(R u79 Z343 79),(R u37 Z1961 37),(R (R Z3181 u58 58) u64 64),(R Z4165 u60 60)⟩,⟨Z723,(R (R Z2274 u76 76) u100 100),Z3449,Z723⟩,⟨Z1196,(R u79 Z2427 79),Z3749,Z1196⟩,⟨Z1606,Z2794,(R Z3986 u27 27),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1729,Z2849,Z4035⟩,⟨Z459,(R u36 Z2022 36),Z3295,Z459⟩,⟨(R (R Z957 u20 20) u27 27),Z2345,Z3564,(R (R Z957 u20 20) u27 27)⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2565 u58 58),Z3810,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1813 u100 100),Z2908,(R Z4061 u27 27)⟩,⟨(R u12 Z521 12),(R u57 Z2067 57),Z3318,(R u12 Z521 12)⟩,⟨(R u85 Z1062 85),Z2370,Z3635,(R u85 Z1062 85)⟩,⟨(R u85 Z1481 85),Z2648,Z3866,(R u85 Z1481 85)⟩⟩,⟨⟨Z284,(R u37 Z1908 37),(R u122 (R u121 Z2980 121) 122),(R Z4130 u60 60)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z2194 u44 44) u59 59),Z3384,(R (R Z642 u5 5) u15 15)⟩,⟨(R u21 Z1142 21),(R u79 Z2412 79),Z3708,(R u21 Z1142 21)⟩,⟨Z1552,Z2765,(R Z3900 u20 20),Z1552⟩⟩,⟨⟨Z353,(R u37 Z1972 37),Z3211,Z353⟩,⟨(R u79 Z774 79),(R u37 Z2281 37),Z3488,(R u79 Z774 79)⟩,⟨Z1214,(R (R Z2456 u44 44) u64 64),Z3759,Z1214⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z2799,(R (R Z4018 u20 20) u27 27),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1760 u100 100),Z2856,(R Z4047 u60 60)⟩,⟨(R u12 Z470 12),(R u36 Z2029 36),Z3302,(R u12 Z470 12)⟩,⟨Z971,Z2349,Z3570,Z971⟩,⟨(R u92 Z1422 92),(R Z2615 u59 59),Z3823,(R u92 Z1422 92)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u36 Z1839 36) u44 44),(R u57 Z2924 57),Z4069⟩,⟨Z554,(R u57 Z2080 57),Z3323,Z554⟩,⟨(R u21 Z1077 21),Z2375,Z3656,(R u21 Z1077 21)⟩,⟨Z1507,Z2677,Z3875,Z1507⟩⟩,⟨⟨Z289,(R u37 Z1915 37),(R u57 Z3111 57),Z4147⟩,⟨(R u79 Z648 79),(R (R Z2220 u105 105) u123 123),Z3430,(R u79 Z648 79)⟩,⟨(R u85 Z1167 85),Z2416,Z3715,(R u85 Z1167 85)⟩,⟨(R (R Z1579 u15 15) u27 27),Z2771,Z3944,(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨Z383,(R u101 Z1986 101),(R (R Z3234 u59 59) u64 64),Z383⟩,⟨(R u79 Z807 79),Z2329,Z3501,(R u79 Z807 79)⟩,⟨Z1221,Z2482,Z3763,Z1221⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2814,(R Z4023 u20 20),(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1698 65) 101),Z2829,(R Z4028 u20 20)⟩,⟨Z403,(R u101 Z1997 101),(R (R Z3260 u123 123) u125 125),Z403⟩,⟨(R u85 (R u65 Z868 65) 85),Z2336,Z3521,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u57 Z1245 57),Z2487,Z3780,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z69 65),(R u36 Z1774 36),(R Z2881 u64 64),(R Z4054 u27 27)⟩,⟨(R u12 Z475 12),Z2047,Z3308,(R u12 Z475 12)⟩,⟨(R u92 Z1024 92),Z2358,Z3614,(R u92 Z1024 92)⟩,⟨(R u92 Z1433 92),Z2639,Z3829,(R u92 Z1433 92)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4077⟩,⟨(R u12 Z567 12),(R Z2142 u58 58),Z3333,(R u12 Z567 12)⟩,⟨(R u21 Z1086 21),Z2388,Z3666,(R u21 Z1086 21)⟩,⟨Z1516,(R Z2699 u100 100),Z3880,Z1516⟩⟩,⟨⟨Z333,Z1957,Z3178,(R Z4157 u60 60)⟩,⟨Z719,Z2255,Z3437,Z719⟩,⟨Z1182,(R u79 Z2424 79),Z3724,Z1182⟩,⟨Z1597,Z2791,(R Z3981 u20 20),Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u36 Z1726 36),Z2839,(R Z4032 u20 20)⟩,⟨(R u1 Z421 1),(R u36 Z2016 36),Z3292,(R u1 Z421 1)⟩,⟨(R Z906 u20 20),Z2342,Z3543,(R Z906 u20 20)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2554,Z3787,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),Z1808,Z2893,(R Z4058 u27 27)⟩,⟨(R Z509 u76 76),Z2057,Z3315,(R Z509 u76 76)⟩,⟨(R u21 Z1044 21),Z2366,Z3618,(R u21 Z1044 21)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z2645 u123 123),Z3835,(R u92 (R Z1443 u76 76) 92)⟩⟩,⟨⟨Z247,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2976 121) 122),(R Z4121 u60 60)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z2188,Z3341,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),Z3684,(R u21 Z1130 21)⟩,⟨Z1546,(R u101 (R u85 Z2742 85) 101),Z3884,Z1546⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1969 37),(R Z3183 u58 58),(R Z4166 u60 60)⟩,⟨(R u79 Z751 79),(R (R Z2275 u76 76) u100 100),Z3454,(R u79 Z751 79)⟩,⟨Z1197,(R u79 Z2428 79),Z3752,Z1197⟩,⟨Z1608,Z2795,(R Z4011 u60 60),Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1732,Z2850,Z4042⟩,⟨(R u12 Z460 12),(R u36 Z2023 36),Z3296,(R u12 Z460 12)⟩,⟨(R (R Z960 u20 20) u27 27),Z2346,Z3566,(R (R Z960 u20 20) u27 27)⟩,⟨(R u92 Z1372 92),(R Z2567 u58 58),Z3813,(R u92 Z1372 92)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1814 u100 100),Z2910,(R (R Z4062 u27 27) u60 60)⟩,⟨(R (R Z538 u15 15) u27 27),(R u57 Z2070 57),Z3319,(R (R Z538 u15 15) u27 27)⟩,⟨(R u85 Z1064 85),Z2371,Z3652,(R u85 Z1064 85)⟩,⟨Z1500,(R u36 Z2650 36),Z3868,Z1500⟩⟩,⟨⟨Z285,(R u37 Z1910 37),(R u122 (R u92 Z3091 92) 122),Z4131⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z2195 u44 44) u59 59),Z3395,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1143 21),Z2413,Z3710,(R u21 Z1143 21)⟩,⟨Z1553,Z2767,(R Z3902 u27 27),Z1553⟩⟩,⟨⟨(R Z374 u16 16),(R u37 Z1974 37),Z3231,(R Z374 u16 16)⟩,⟨(R u79 Z775 79),(R u37 Z2287 37),Z3491,(R u79 Z775 79)⟩,⟨Z1215,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3760,Z1215⟩,⟨(R (R Z1630 u16 16) u64 64),Z2806,(R Z4019 u20 20),(R (R Z1630 u16 16) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1765,Z2858,Z4049⟩,⟨(R u12 Z471 12),(R u36 Z2030 36),Z3303,(R u12 Z471 12)⟩,⟨Z972,Z2351,Z3608,Z972⟩,⟨(R u92 Z1424 92),(R Z2616 u59 59),Z3825,(R u92 Z1424 92)⟩⟩,⟨⟨Z139,(R (R u36 Z1840 36) u44 44),(R u57 Z2925 57),Z4071⟩,⟨(R u79 Z555 79),Z2117,Z3325,(R u79 Z555 79)⟩,⟨(R u21 Z1078 21),Z2382,Z3658,(R u21 Z1078 21)⟩,⟨Z1511,Z2678,Z3876,Z1511⟩⟩,⟨⟨Z293,(R u101 Z1932 101),(R u57 Z3112 57),Z4148⟩,⟨Z654,(R Z2221 u123 123),Z3432,Z654⟩,⟨(R u85 Z1168 85),(R u79 Z2417 79),Z3716,(R u85 Z1168 85)⟩,⟨(R u79 Z1591 79),Z2776,(R Z3945 u27 27),(R u79 Z1591 79)⟩⟩,⟨⟨Z389,(R u101 Z1987 101),(R (R Z3236 u59 59) u64 64),Z389⟩,⟨(R u79 Z812 79),Z2330,Z3505,(R u79 Z812 79)⟩,⟨Z1224,Z2483,Z3764,Z1224⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2815,(R Z4024 u20 20),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
