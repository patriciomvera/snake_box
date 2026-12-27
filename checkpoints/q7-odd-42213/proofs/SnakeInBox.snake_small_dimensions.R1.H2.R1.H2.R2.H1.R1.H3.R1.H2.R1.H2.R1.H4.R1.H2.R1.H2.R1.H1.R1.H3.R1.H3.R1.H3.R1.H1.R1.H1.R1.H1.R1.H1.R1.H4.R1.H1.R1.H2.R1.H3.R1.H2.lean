import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2720984 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080930868) (lf 57349) (lf 57349)) (lf 15906218125) (lf 53331750412305) (lf 8855513644349823500462)) (node (node (lf 9887797121270329483268) (lf 126456051843126) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1098981675319459988) (lf 9076798002144061571222) (lf 141303956283609)) (node (node (lf 14429642899) (lf 15772450916) (lf 14429642899) (lf 14429642899)) (lf 12819325111) (lf 12913288357382577635406) (lf 3326217)) (node (lf 125906229469349) (lf 14564335753) (lf 57731273252903) (lf 3293533))) (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 16175079633) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 16643981376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1107989974220062870) (lf 6376104027) (lf 1144052309766652090)) (node (node (lf 1270064576834273307) (lf 139654083887216) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 35738154827808) (lf 17114587343) (lf 3162407)) (node (lf 127004935774343) (lf 1679555) (lf 1108016365720617126) (lf 3244397))) (node (node (node (lf 13221601413) (lf 1597608) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 14430134419) (lf 2007267)) (node (node (lf 14161240211) (lf 16107044931) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 53332555817045) (lf 69826371108926)) (node (lf 999887088542466190) (lf 14295867589) (lf 9445746397716005191888) (lf 3277107)) (node (lf 385069) (lf 7315628109) (lf 1941613) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 8117540287063797563540) (lf 16712114357)) (node (node (lf 117110136283283) (lf 125358687682646) (lf 117110136283283) (lf 117110136283283)) (lf 4094009373) (lf 123709890978005) (lf 141304291852528)) (node (lf 319523) (lf 14430101703) (lf 57731139018789) (lf 3211591)) (node (lf 1417261) (lf 7449731143) (lf 62129856897103) (lf 524316)))) (node (node (node (node (lf 548871) (lf 1335360) (lf 548871) (lf 548871)) (lf 7449485359) (lf 12396644407632502292496) (lf 62129856946225)) (node (node (lf 9731956871) (lf 136351656640566) (lf 9731956871) (lf 9731956871)) (lf 34088551858214) (lf 123709622509781) (lf 136905708437720)) (node (node (lf 14429905047) (lf 15435915366) (lf 14429905047) (lf 14429905047)) (lf 140200551833775) (lf 123710025162959) (lf 3277077)) (node (lf 6641602578041397330052) (lf 118760544960648) (lf 495453140528414790) (lf 3277151))) (node (node (node (lf 2483101701) (lf 1335403) (lf 2483101701) (lf 2483101701)) (lf 35737416622097) (lf 8855446076609906966672) (lf 1085498367919390896)) (node (node (lf 3422724115) (lf 14362001475) (lf 3422724115) (lf 3422724115)) (lf 4094124083) (lf 6376087635) (lf 8188166236)) (node (lf 119859250946194) (lf 680003) (lf 53332689952801) (lf 3309863)) (node (lf 8486285992611741450374) (lf 1794255) (lf 66528037642343) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 15302197348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1080961229026328744) (lf 51132995510293) (lf 2023651)) (node (node (lf 3556941843) (lf 17046683715) (lf 3556941843) (lf 3556941843)) (lf 33539064504349) (lf 51133398294557) (lf 141304358887615)) (node (lf 4362346525) (lf 14295801989) (lf 9445746397715736690848) (lf 3244349)) (node (lf 876603) (lf 14027432077) (lf 7584194605) (lf 125353990062096))) (node (node (node (lf 11208417415) (lf 12080472116) (lf 11208417415) (lf 11208417415)) (lf 29140480991253) (lf 9003002018649834291348) (lf 1117027413064843444)) (node (node (lf 116560313360530) (lf 131955757547606) (lf 116560313360530) (lf 116560313360530)) (lf 12685050028) (lf 121510666338508) (lf 3162371)) (node (lf 1368227) (lf 14430036103) (lf 468429893160960036) (lf 3162443)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 69826438291535) (lf 14362001436)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 4228243471) (lf 14027448465) (lf 508967238281003088)) (node (node (lf 1187857) (lf 14227767360) (lf 1187857) (lf 1187857)) (lf 105015642841239) (lf 136904298930391) (lf 1040507)) (node (node (lf 17593662603272) (lf 139653412798566) (lf 17593662603272) (lf 17593662603272)) (lf 35738356260913) (lf 15101321423) (lf 3326231)) (node (lf 56628540137479) (lf 630851) (lf 495452590436827174) (lf 3162467))) (node (node (node (lf 4630683653) (lf 16643981347) (lf 4630683653) (lf 4630683653)) (lf 62126769446957) (lf 5704933395) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 15301640259) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8254906427) (lf 14832853147) (lf 7248511036)) (node (lf 51131384569877) (lf 1728707) (lf 53332622835744) (lf 3244331)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 893035) (lf 3187075))) (node (node (node (lf 4764803079) (lf 16107503728) (lf 4764803079) (lf 4764803079)) (lf 3959857203) (lf 414377900465750036) (lf 2056403)) (node (node (lf 3557007381) (lf 125358553464916) (lf 3557007381) (lf 3557007381)) (lf 35738221977629) (lf 53332555767837) (lf 9445881521099733975230)) (node (lf 53330676293661) (lf 125907840311429) (lf 15504023779) (lf 3309887)) (node (lf 1532077) (lf 14832738445) (lf 132507057823949) (lf 131951059927056))) (node (node (node (lf 1140924423) (lf 139650057355316) (lf 1140924423) (lf 1140924423)) (lf 29140413874196) (lf 51682885648454) (lf 16712130743)) (node (node (lf 5838659603) (lf 126458870415456) (lf 5838659603) (lf 5838659603)) (lf 35738356211759) (lf 69825498701915) (lf 3252619)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 1099008066820260036) (lf 3293515)) (node (lf 12685025453) (lf 14966972615) (lf 110621361578709332567638062) (lf 876572)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 16174948557) (lf 141303419363565)) (node (node (lf 44533509398537) (lf 15435874368) (lf 44533509398537) (lf 44533509398537)) (lf 855784546461073558) (lf 16711885013) (lf 8523833403)) (node (node (lf 2147663880) (lf 16644923512) (lf 2147663880) (lf 2147663880)) (lf 35738289143856) (lf 17114587355) (lf 3195173)) (node (lf 96218610196615) (lf 745539) (lf 1108016365720846534) (lf 3178857))) (node (node (node (lf 11074084997) (lf 12080971828) (lf 11074084997) (lf 11074084997)) (lf 11216124826914795126800) (lf 14430150867) (lf 679987)) (node (node (lf 14161191059) (lf 876611) (lf 14161191059) (lf 14161191059)) (lf 12819325083) (lf 14698569883) (lf 69826438225983)) (node (lf 3394471143134332092428) (lf 46734412128261) (lf 141302345474265) (lf 3178801)) (node (lf 792726454291169416) (lf 7315529805) (lf 1941739) (lf 11275468816))) (node (node (node (lf 4765048839) (lf 12080119860) (lf 4765048839) (lf 4765048839)) (lf 92484965266054652776169490) (lf 121510330785989) (lf 1728691)) (node (node (lf 5704687637) (lf 131955623329876) (lf 5704687637) (lf 5704687637)) (lf 4362575901) (lf 6241820749) (lf 141304358969585)) (node (lf 53330676293649) (lf 56630687948871) (lf 59930162520133) (lf 3195205)) (node (lf 1925295) (lf 5436465223) (lf 1080994218401956012) (lf 1335324))) (node (node (node (lf 11342520453) (lf 116560447045686) (lf 11342520453) (lf 11342520453)) (lf 1098981675319574692) (lf 122610110881991) (lf 16577781975)) (node (node (lf 47832446984211) (lf 136354475212896) (lf 47832446984211) (lf 47832446984211)) (lf 69823216672815) (lf 69825364451415) (lf 3350935)) (node (lf 99517413531813) (lf 14027382921) (lf 9003074083391570215076) (lf 3293521)) (node (lf 11611185293) (lf 16040714383) (lf 140203907735759) (lf 17046683676))))) (node (node (node (node (node (lf 155653) (lf 12214255651) (lf 155653) (lf 155653)) (lf 1433647) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 112711552868493) (lf 12214689846) (lf 112711552868493) (lf 112711552868493)) (lf 1499191) (lf 9076770979996205891734) (lf 1153058410315284696)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866551) (lf 123710025195735) (lf 3178765)) (node (lf 125905424130181) (lf 118761216065732) (lf 61029808365639) (lf 3342685))) (node (node (node (lf 1089541) (lf 15435874339) (lf 1089541) (lf 1089541)) (lf 16040583343) (lf 15101206673) (lf 141303419117745)) (node (node (lf 7674638256168252833928) (lf 17046683712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653868811560468630) (lf 6241869907) (lf 8255283293)) (node (node (lf 1270064576834265106) (lf 139654620758136) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 1597507) (lf 1843297) (lf 3211559)) (node (lf 127005875364007) (lf 1794253) (lf 9076870067985174806694) (lf 3309933))) (node (node (node (lf 11074183301) (lf 14228455508) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 14698569875) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 16107724912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026805) (lf 6510321755) (lf 141304358985967)) (node (lf 999903581619568790) (lf 15369609413) (lf 8302034753247350751392) (lf 3309875)) (node (lf 483373) (lf 14027432133) (lf 7584194661) (lf 116557896908816))) (node (node (node (lf 10134610055) (lf 123157382692916) (lf 10134610055) (lf 10134610055)) (lf 12282388627) (lf 9003002018649834406036) (lf 16443547861)) (node (node (lf 117110136283269) (lf 126458199326806) (lf 117110136283269) (lf 117110136283269)) (lf 95507501207548606221221916) (lf 123709890928845) (lf 141304291852512)) (node (lf 417827) (lf 15503843527) (lf 59930162274341) (lf 3227975)) (node (lf 3288703013) (lf 5302181903) (lf 62129856897071) (lf 548892)))) (node (node (node (node (lf 548883) (lf 548899) (lf 548883) (lf 548883)) (lf 4228243495) (lf 12396716465226540220432) (lf 62129856716849)) (node (node (lf 11745239183) (lf 139650191573046) (lf 11745239183) (lf 11745239183)) (lf 34088551858198) (lf 14564384981) (lf 140754200477912)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 17114325175) (lf 140202833862871) (lf 3293461)) (node (lf 8412526040113556504708) (lf 118761216065672) (lf 495453140528414758) (lf 3293535))) (node (node (node (lf 4630585349) (lf 1925283) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 1728595) (lf 1153054011731607728)) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (lf 8254890043) (lf 8255168603) (lf 8188166204)) (node (lf 33537319477269) (lf 811075) (lf 53332555735073) (lf 3326247)) (node (lf 8486322024707295297670) (lf 1925327) (lf 66528037642341) (lf 3285391))) (node (node (node (lf 1105927) (lf 15436415078) (lf 1105927) (lf 1105927)) (lf 1080961229026328720) (lf 50583239802948) (lf 2023635)) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (lf 4094124085) (lf 6241869853) (lf 141304358756543)) (node (lf 6509830173) (lf 15369543813) (lf 1859683) (lf 3211583)) (node (lf 10994736881380318609442) (lf 14832738501) (lf 7315693645) (lf 126453501706256))) (node (node (node (lf 13355901063) (lf 15772057652) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 1761367) (lf 17114800375)) (node (node (lf 116560313360516) (lf 136353804124246) (lf 116560313360516) (lf 116560313360516)) (lf 1564735) (lf 123160135106764) (lf 3187075)) (node (lf 1466531) (lf 15503777927) (lf 486444291670442020) (lf 3195211)) (node (lf 7315234853) (lf 14027448519) (lf 69826438291503) (lf 15033171996)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 132506252353743) (lf 508967238281003056)) (node (node (lf 26939175837705) (lf 14362001472) (lf 26939175837705) (lf 26939175837705)) (lf 100617327796375) (lf 16711885015) (lf 1007707)) (node (node (lf 17593662603272) (lf 16107044971) (lf 17593662603272) (lf 17593662603272)) (lf 35738356260897) (lf 17114603743) (lf 3293467)) (node (lf 10846928735012479320070) (lf 745549) (lf 127008828350631) (lf 3195235))) (node (node (node (lf 4630814725) (lf 16644333688) (lf 4630814725) (lf 4630814725)) (lf 62125695672337) (lf 6107619411) (lf 1007667)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 4501284810151336230938) (lf 14967070931) (lf 2089087)) (node (lf 2213753419977885646860) (lf 1859779) (lf 53332488618016) (lf 3260715)) (node (lf 97318121808009) (lf 1679437) (lf 909419) (lf 3219847))) (node (node (node (lf 4764852231) (lf 16644374648) (lf 4764852231) (lf 4764852231)) (lf 3557187603) (lf 50583239688212) (lf 2056371)) (node (node (lf 5704491029) (lf 126458065109076) (lf 5704491029) (lf 5704491029)) (lf 4362575925) (lf 6510321741) (lf 9445881521099197104318)) (node (lf 4362346513) (lf 125908377182341) (lf 8634112179769926238370) (lf 3326271)) (node (lf 1925293) (lf 15906480269) (lf 132507057823917) (lf 136349106503696))) (node (node (node (lf 1140924421) (lf 12214337590) (lf 1140924421) (lf 1140924421)) (lf 32988905898004) (lf 51682885648406) (lf 17114783975)) (node (node (lf 3691175943) (lf 15033262176) (lf 3691175943) (lf 3691175943)) (lf 69823350956087) (lf 53332690001999) (lf 3260675)) (node (lf 55528894275589) (lf 14027382981) (lf 1099008066820260004) (lf 3342667)) (node (lf 11879686285) (lf 16040714439) (lf 140203907735783) (lf 1925148)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 14027432081) (lf 141303419363537)) (node (node (lf 1771031555610981269512) (lf 876608) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1107989974220161190) (lf 16711950553) (lf 17114816731)) (node (node (lf 2147647496) (lf 17046683755) (lf 2147647496) (lf 2147647496)) (lf 35738289143840) (lf 140202699579599) (lf 3227941)) (node (lf 127005338443943) (lf 876635) (lf 1108016365720846502) (lf 3211625))) (node (node (node (lf 13221568645) (lf 12215189558) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 14698586323) (lf 67076786634802)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 16845889723) (lf 16846119067) (lf 69827176546398)) (node (lf 10805797015) (lf 55531042021381) (lf 141302345474257) (lf 3211569)) (node (lf 92919873962120) (lf 5436448781) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 121510599237781) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (lf 33538661785629) (lf 6241820701) (lf 141304358969569)) (node (lf 15100813457) (lf 56630687883271) (lf 59930162520101) (lf 3227973)) (node (lf 1532067) (lf 6376005711) (lf 1067481769849749676) (lf 1376284))) (node (node (node (lf 11342585993) (lf 117659958689846) (lf 11342585993) (lf 11342585993)) (lf 1098981675319574676) (lf 122609976533143) (lf 16577781943)) (node (node (lf 47832446984199) (lf 139653010145376) (lf 47832446984199) (lf 47832446984199)) (lf 11732417495893935570990) (lf 69825364418639) (lf 3178761)) (node (lf 95119098552453) (lf 14564253833) (lf 1099008066820014244) (lf 3342673)) (node (lf 15906218149) (lf 8781650092566125265038) (lf 140203907735727) (lf 1376291))))) (node (node (node (node (node (lf 548869) (lf 12215148598) (lf 548869) (lf 548869)) (lf 3288719399) (lf 53331750395921) (lf 9372022478413690945710)) (node (node (lf 112161729912964) (lf 15772074038) (lf 112161729912964) (lf 112161729912964)) (lf 34638307680295) (lf 9076798002144061472918) (lf 140754200477940)) (node (node (lf 12282159239) (lf 136354743648356) (lf 12282159239) (lf 12282159239)) (lf 17114325179) (lf 140202833862875) (lf 3326221)) (node (lf 125906229502117) (lf 972891882010476680) (lf 56631493189671) (lf 3211615))) (node (node (node (lf 872488965) (lf 15436374118) (lf 872488965) (lf 872488965)) (lf 16040452239) (lf 16174948497) (lf 1153054011731837136)) (node (node (lf 1204243) (lf 14227767363) (lf 1204243) (lf 1204243)) (lf 1531963) (lf 8255152219) (lf 8255152189)) (node (lf 12550627475) (lf 565315) (lf 53332690051153) (lf 3227943)) (node (lf 127005875298439) (lf 1925325) (lf 62129454243941) (lf 3342701))) (node (node (node (lf 13221666949) (lf 14362673238) (lf 13221666949) (lf 13221666949)) (lf 132503030800529) (lf 8043744303020015894674) (lf 2007219)) (node (node (lf 1220629) (lf 16643981379) (lf 1220629) (lf 1220629)) (lf 35738222026781) (lf 53332555816989) (lf 141304358985919)) (node (lf 1318945) (lf 13758931077) (lf 9445746397716005191840) (lf 3326259)) (node (lf 483375) (lf 14832771277) (lf 62129722662957) (lf 117657408552976))) (node (node (node (lf 11208351879) (lf 125356405981236) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 9002984002601856041108) (lf 16443547829)) (node (node (lf 98966046916740) (lf 14362173526) (lf 98966046916740) (lf 98966046916740)) (lf 12685099188) (lf 123160135155924) (lf 141304291786976)) (node (lf 811043) (lf 13893165191) (lf 486445941139456068) (lf 3293511)) (node (lf 4094042157) (lf 7449862223) (lf 69826572574799) (lf 1597468)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154436111) (lf 15101206735) (lf 62129722499121)) (node (node (lf 13892722831) (lf 548928) (lf 13892722831) (lf 13892722831)) (lf 30239925518358) (lf 136903762043093) (lf 140754200461528)) (node (node (lf 963870385950048390) (lf 131956831289446) (lf 963870385950048390) (lf 963870385950048390)) (lf 17114325167) (lf 15101321431) (lf 3326229)) (node (lf 1368103) (lf 118761216049288) (lf 468430992672604198) (lf 3318163))) (node (node (node (lf 4630618117) (lf 16107044899) (lf 4630618117) (lf 4630618117)) (lf 62125695688721) (lf 5839167571) (lf 1153054011597390000)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 4228341811) (lf 14967087323) (lf 8188035132)) (node (lf 51129505521685) (lf 1614019) (lf 53332622934096) (lf 3162411)) (node (lf 97318121824421) (lf 1794243) (lf 1621357445551800420) (lf 3342703))) (node (node (node (lf 1543577607) (lf 1376363) (lf 1543577607) (lf 1543577607)) (lf 1466419) (lf 50583239802900) (lf 2023603)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 4094124061) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 35736342732817) (lf 125908377247941) (lf 6913040483) (lf 3244351)) (node (lf 1433773) (lf 15906480325) (lf 7315693613) (lf 9664552976))) (node (node (node (lf 13356032135) (lf 131953475846196) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 52232641470535) (lf 16712130791)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 35738356244535) (lf 1826911) (lf 3195139)) (node (lf 1859747) (lf 127008023109831) (lf 486445941139210276) (lf 3244363)) (node (lf 7315365933) (lf 14966989007) (lf 110621361578709332567834702) (lf 15301640220)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 4058562945784431820814) (lf 123709085573265) (lf 508967238012370992)) (node (node (lf 44533509398541) (lf 15033172032) (lf 44533509398541) (lf 44533509398541)) (lf 105015642742935) (lf 15101272277) (lf 1007675)) (node (node (lf 2147663892) (lf 16108052592) (lf 2147663892) (lf 2147663892)) (lf 35738356162593) (lf 140202699612375) (lf 3326235)) (node (lf 10847144907794593103878) (lf 647235) (lf 131407143297191) (lf 3228003))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 62126769446929) (lf 5839151123) (lf 811091)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 16846151899) (lf 69827243663455)) (node (lf 3394471143134332141588) (lf 1613893) (lf 141302345490653) (lf 3309867)) (node (lf 792726454291169416) (lf 5436448837) (lf 876643) (lf 9663905808))) (node (node (node (lf 2617434119) (lf 17047027838) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 121510599237843) (lf 1859795)) (node (node (lf 3556941829) (lf 14227955796) (lf 3556941829) (lf 3556941829)) (lf 35738221912093) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 1876069) (lf 3350935)) (node (lf 1433763) (lf 8707854109071898083468) (lf 132507057627309) (lf 139647641436176))) (node (node (node (lf 1188959098322862084) (lf 12214362166) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 103915996881045) (lf 47834259308566) (lf 17114783959)) (node (node (lf 5838659591) (lf 15772418144) (lf 5838659591) (lf 5838659591)) (lf 69823350956079) (lf 69825498701911) (lf 3293443)) (node (lf 10773132750418740527108) (lf 14564253893) (lf 1062975421309026468) (lf 3178833)) (node (lf 15906250925) (lf 13893165199) (lf 132507192058063) (lf 16107044892)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 132506252353741) (lf 141303419363505)) (node (node (lf 7674566190327676371080) (lf 1925184) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1107989974220161174) (lf 1117015867454570708) (lf 17114816699)) (node (node (lf 1269787) (lf 17047576702) (lf 1269787) (lf 1269787)) (lf 292768064666468384) (lf 14967038159) (lf 3309861)) (node (lf 100616656707719) (lf 12175328519692063703106) (lf 1071983720075411622) (lf 3228009))) (node (node (node (lf 10000375941) (lf 1376320) (lf 10000375941) (lf 10000375941)) (lf 132503030849705) (lf 14295916691) (lf 2023669)) (node (node (lf 12013723795) (lf 1597547) (lf 12013723795) (lf 12013723795)) (lf 16845856923) (lf 9224371956933029675162) (lf 69827176546366)) (node (lf 12819112087) (lf 11953868503918561476612) (lf 123709890896033) (lf 3309873)) (node (lf 96768366002312) (lf 6241755205) (lf 1925347) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 121510330671253) (lf 16712114405)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 4094074925) (lf 6241755165) (lf 141304358904033)) (node (lf 1335331) (lf 12027664488512300269574) (lf 55531981545509) (lf 3293509)) (node (lf 1925307) (lf 7449747535) (lf 1957999) (lf 12080021532))) (node (node (node (lf 15944059559941) (lf 123157516910646) (lf 15944059559941) (lf 15944059559941)) (lf 1098977826827436180) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 10256777044238822162438) (lf 126459138850916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 11732696719620923932718) (lf 12913153249393756520526) (lf 3227913)) (node (lf 125905692598437) (lf 14564335813) (lf 1892455) (lf 3277139)) (node (lf 12684992653) (lf 1712209) (lf 140203773452495) (lf 1376419))))) (node (node (node (node (node (lf 155655) (lf 524323) (lf 155655) (lf 155655)) (lf 4228259887) (lf 62128917192721) (lf 1974385)) (node (node (lf 1216014783430647814) (lf 131953610063926) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 34638307581975) (lf 9076798001593970114710) (lf 1153058410315284696)) (node (node (lf 14429642887) (lf 139653278580836) (lf 14429642887) (lf 14429642887)) (lf 12819292335) (lf 15101321435) (lf 3293455)) (node (lf 125906229436549) (lf 114362498449544) (lf 61029808136231) (lf 3244383))) (node (node (node (lf 1409359877) (lf 1925155) (lf 1409359877) (lf 1409359877)) (lf 1450033) (lf 132506252353681) (lf 1153054011731837104)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 4228358203) (lf 6241869851) (lf 7315628093)) (node (lf 14698111123) (lf 581699) (lf 53332690051105) (lf 3260711)) (node (lf 6715398561535624495238) (lf 1695939) (lf 66527500755045) (lf 3211631))) (node (node (node (lf 13221798021) (lf 15033761888) (lf 13221798021) (lf 13221798021)) (lf 797232803100295312) (lf 1744981) (lf 2056439)) (node (node (lf 1946329107) (lf 16644595832) (lf 1946329107) (lf 1946329107)) (lf 4362575931) (lf 6241869909) (lf 141304358887647)) (node (lf 2214830097) (lf 15369674949) (lf 9445746397716005126304) (lf 3178813)) (node (lf 876591) (lf 15906513101) (lf 7584194637) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 126455917625396) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 9003002017000365523092) (lf 16443416757)) (node (node (lf 116558232961156) (lf 15772336214) (lf 116558232961156) (lf 116558232961156)) (lf 12685099180) (lf 123160135155916) (lf 141303889133792)) (node (lf 1351843) (lf 15503909063) (lf 486445941139456036) (lf 3342663)) (node (lf 7315267629) (lf 7449731087) (lf 69826572574767) (lf 14227767324)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 16174948559) (lf 62129454063665)) (node (node (lf 13892968591) (lf 1597504) (lf 13892968591) (lf 13892968591)) (lf 34088551759894) (lf 15101272279) (lf 2056315)) (node (node (lf 2214780949) (lf 136354877866086) (lf 2214780949) (lf 2214780949)) (lf 1144019321196298414) (lf 140202833862863) (lf 3162391)) (node (lf 56628540203047) (lf 647245) (lf 495453140528185382) (lf 3342687))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (lf 35737416605713) (lf 6107603027) (lf 1007715)) (node (node (lf 3422740499) (lf 15033983072) (lf 3422740499) (lf 3422740499)) (lf 4228341787) (lf 16846135515) (lf 67077457805372)) (node (lf 51131384602653) (lf 1630403) (lf 53332622934048) (lf 3195179)) (node (lf 92919941079177) (lf 1925339) (lf 1925227) (lf 3252619))) (node (node (node (lf 2617319431) (lf 1925288) (lf 2617319431) (lf 2617319431)) (lf 3691421747) (lf 46734747664404) (lf 2056419)) (node (node (lf 1946329093) (lf 123159530176596) (lf 1946329093) (lf 1946329093)) (lf 35738221977645) (lf 6510321749) (lf 9445881521099734106302)) (node (lf 53328528777233) (lf 117111747289221) (lf 106993846205060452603936802) (lf 3277119)) (node (lf 1417379) (lf 15906611405) (lf 110016382146554406048989228) (lf 15771762704))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 32988906012692) (lf 52232641372183) (lf 16712130775)) (node (node (lf 3691175955) (lf 125359358771296) (lf 3691175955) (lf 3691175955)) (lf 69823350956091) (lf 53332690034775) (lf 3227907)) (node (lf 1351717) (lf 127008023044231) (lf 130307497681061) (lf 3260747)) (node (lf 11879686309) (lf 16040730831) (lf 110620845065368920025317422) (lf 15435874332)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 15101206733) (lf 508966138500743216)) (node (node (lf 26940249612297) (lf 15301640256) (lf 26940249612297) (lf 26940249612297)) (lf 135801968320663) (lf 136904298930389) (lf 8523833435)) (node (node (lf 1476558856) (lf 16643981419) (lf 1476558856) (lf 1476558856)) (lf 35738221944865) (lf 14967070935) (lf 3178789)) (node (lf 100617059377319) (lf 745551) (lf 135805189808295) (lf 3309923))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 11215908654132681342992) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 12013707411) (lf 15436636262) (lf 12013707411) (lf 12013707411)) (lf 16845873339) (lf 14967070875) (lf 69827243532351)) (node (lf 3394471143134332141580) (lf 55531042086981) (lf 141302345490641) (lf 3326251)) (node (lf 96768366002340) (lf 6241787981) (lf 1007723) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 119311307530389) (lf 1859763)) (node (node (lf 5704425477) (lf 15772319828) (lf 5704425477) (lf 5704425477)) (lf 4362575917) (lf 6510321693) (lf 9408965512754617893054)) (node (lf 6510092321) (lf 1630279) (lf 57731139264581) (lf 3178821)) (node (lf 1532079) (lf 1695823) (lf 130307497500845) (lf 286748))) (node (node (node (lf 11342520455) (lf 13087719478) (lf 11342520455) (lf 11342520455)) (lf 846776247694688404) (lf 51682885550102) (lf 17114783927)) (node (node (lf 5838921751) (lf 131956428636256) (lf 5838921751) (lf 5838921751)) (lf 69823216705591) (lf 69825498701903) (lf 3326211)) (node (lf 10773348923200854310916) (lf 13356277897) (lf 1099004218327990436) (lf 3211601)) (node (lf 12684992677) (lf 16040845519) (lf 132507192058031) (lf 16643981340)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 123709085556881) (lf 141303419347121)) (node (node (lf 7674638256168252850316) (lf 16107044928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1107986125593821334) (lf 1794139) (lf 16846119099)) (node (node (lf 1270064574820999186) (lf 136355548954736) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 35738289045536) (lf 17114587351) (lf 3326245)) (node (lf 127005875314855) (lf 1695949) (lf 1108012517094375590) (lf 3178861))) (node (node (node (lf 11074117765) (lf 1376323) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 14698602707) (lf 2056437)) (node (node (lf 14161207443) (lf 1925315) (lf 14161207443) (lf 14161207443)) (lf 9224227824150620029082) (lf 1810525) (lf 69827176415294)) (node (lf 12819062935) (lf 11953940561512599404548) (lf 141302345474209) (lf 3227955)) (node (lf 96768365985928) (lf 7315497029) (lf 2056427) (lf 9664200720))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 9003002018649834406084) (lf 16712114389)) (node (node (lf 83418980840616371454885892) (lf 123159664394326) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4094074909) (lf 105180088500219139439820828) (lf 141303956250849)) (node (lf 303139) (lf 12027736546106338197510) (lf 59930430971973) (lf 3342661)) (node (lf 1053944579064430754) (lf 6375989319) (lf 69826572574823) (lf 12214255644))) (node (node (node (lf 42333143965709) (lf 125356540198966) (lf 42333143965709) (lf 42333143965709)) (lf 9002857884217955877012) (lf 8191327264458147414166) (lf 2039929)) (node (node (lf 12282159251) (lf 15301697636) (lf 12282159251) (lf 12282159251)) (lf 11732696719070832541742) (lf 12913288357932669026382) (lf 3260681)) (node (lf 99517145063557) (lf 14564237449) (lf 61029942616135) (lf 3178845)) (node (lf 15906349229) (lf 62128917192783) (lf 140203773452463) (lf 12080021539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249644085a9110d 0xa6614c864d0541 0x9de13b86450501 0x1afa140c25b0539) (w 0x10b423942a18d22 0x1aa4318844a924f 0x24ae31886be9253 0x24b6332866706a9)) (q (w 0x93c497c0d904dd 0x19d428d847c9263 0x24d606c81149267 0x15d62ba86410af5) (w 0x1ba4375871702ed 0x195c2cd457b801a 0x3dc08a49378c9a 0x24ee2ef86bc9273))) (q (q (w 0x11ca49ec6330515 0x190c230493f8c72 0x93c145446188d2 0x2506216844c88d3) (w 0x12124a1c6750901 0xd8423fc47f0c96 0xd2423249458a12 0x9ba4a4c0e3128f)) (q (w 0x1eac393494b81a2 0x25362a685888e4f 0x253e437849910bd 0x254645084991121) (w 0x1a36346863d0d15 0x11c24a9c7b30ed5 0xc340ef4955885a 0x256636f868c92af)))) (q (q (q (w 0x21c421c851f1285 0x11c24adc86110be 0xc2c14c495d8c6a 0x19dc185829c92bf) (w 0x258e1b3859e92c3 0x2596451896110e5 0x1aea4b3c3670905 0x143424049698d22)) (q (w 0x25b631886ba92d7 0xd0422f496f88e2 0x25ce216844e92e3 0x25824bac6910d79) (w 0xda4242497784b6 0x77a242c6750a3e 0x59c0bc81811202 0x25ee1b4847e92f3))) (q (q (w 0x1a444bec2f30d7d 0x2606285897a92ff 0x9ea4c1c5a711dd 0x93c13849858c9a) (w 0x8441068288930f 0x8461a08460841b 0x23b24c4c2eb063d 0x1a224c5c66b0cde)) (q (w 0x1e343b8498d8ce2 0x263e0e5839d0e6a 0x26462dd85fb03bd 0x20e24c9c19d053d) (w 0x97c13d49958cc2 0xf9c4b7499781c2 0xda401043e387c6 0x25be175829c87cf))))) (q (q (q (q (w 0x1cde0e586f90e6d 0x6ea4ccc6770539 0x24ac238499b80da 0x267e2ef86c0933b) (w 0x9ea4d0c645053d 0xf0c1c549a384b6 0x1be438849a58712 0x269e0f781de8e23)) (q (w 0x231e41988c70041 0x16824d4c3690905 0x77a4d5c19f0cf6 0xcbc1f343038606) (w 0x59c0b481ba87cf 0x26be34b86be935b 0x26c63258659053d 0x113a4d9c677053d))) (q (q (w 0x1cd40e549b58c72 0x26de33586868e6b 0x6f24dcc5130a91 0xfcc30249bb8342) (w 0x26fe1e68624937b 0x1b424e0c243037d 0x135c09c49c38c7e 0x271e33e829e938b)) (q (w 0x272626b82df0d59 0x196a4e5c5c30d61 0x197c34449cd895e 0x27460cf8844939f) (w 0x274e1fe806f0719 0x1ab24eac4bf0d59 0xbcc14449d78d22 0x276e0cf884293b3)))) (q (q (q (w 0x1cb24eec3cd0bb1 0xd1c2bb49df8f62 0x72c4ef870293c3 0x1a7c32d47038102) (w 0x277e24c86888d3f 0x18e413749e38cbe 0x277e33689de93cb 0x254c3d349e78cbe)) (q (w 0x27ae2f789e9873a 0x27b64ec863312f9 0x1cc44f7c7af0ddd 0x7ec2ec49f1801a) (w 0x6fa4f9c5710aee 0x27d62ec81f503f6 0xe7400689ef0ed9 0x196c362829c93df))) (q (q (w 0xd4c4f946c584c6 0x27e6127826c93ef 0x159a4fdc7af0ed9 0x96c13e49fd8c5e) (w 0x280627a847093ff 0xc7a501c1590a65 0x93c1444a0585e6 0x28260c08572940f)) (q (w 0x30a37bc6f90ded 0x187c4ee46f984be 0x15cc0df857703ea 0x18d42b2461f8302) (w 0x7dc0ef49dd8896 0xa0413e827b0602 0x98432d4a0b84b6 0x283e19a8570941b)))))) (q (q (q (q (q (w 0x1aa2508c26103bd 0x36c2264a138d22 0x19843424a1589a2 0x28663368684942f) (w 0x13b41ab895510c1 0x19b434286610a3e 0x28760ab852e9437 0x18e4216828910f5)) (q (w 0x36417584cf089a 0x286e0c68a1b0a3e 0x287e43f85c3110d 0x1b3c510c63f0d09) (w 0x286e2ca866d1436 0x189c1f585d50761 0x1b32511c32f0c56 0x16543368a1b1442))) (q (q (w 0x18ac0fa86249437 0x18fc18586ce9443 0x16543368a1b0d0a 0x18fc23c86cc9437) (w 0x1a0a23cc6850d1a 0x289e32f8a258932 0xbac1858a0710f1 0x198432f86cf10be)) (q (w 0x16540c68a190c7e 0x276c43c4a298cda 0x189451085da93b7 0x286e50d8a289457) (w 0xc82514c69d03bd 0x3dc23b4a2d85a6 0x1aaa518c4f5145f 0x18243554a338b92)))) (q (q (q (w 0x28de24c88dc946b 0x217c34889c90fcd 0x19b4342865f0cc2 0x19b4342865f11ba) (w 0x55c5024a399436 0x170c313886c9477 0x89c51d4a3d8b82 0x1a443548a3d10b2)) (q (w 0x28f606987dc9477 0x198442b8a3b10e1 0x28ee0cf84cf0b2a 0x1a1251fc3fd0a65) (w 0x1a1251dc66d1476 0x19b44328a418cba 0x17043544a3b9476 0x24c2522c5731487))) (q (q (w 0x29264518a4785a6 0x1fa2525c2d30d59 0x364226842d06ce 0x1bbc0064a4d899e) (w 0xb7c52646ef8de2 0x1bc634884cf0d5a 0x1aa4526c6310899 0x14ca528c4cf149f)) (q (w 0x29560aa8a53880e 0x1bc4524ca491115 0x19b40cf8a171476 0x28ee32e85708de3) (w 0x295e2e085c311c2 0x9c452cc6390899 0x25041b3884494b7 0x28e437884cf01b2))))) (q (q (q (q (w 0x295c4744a5d9436 0x29744ca868494af 0x19b450d8a390de2 0x286e21f869e8de3) (w 0x18a251cc7370f59 0x3b408a4a5d8b82 0x29861df86a894bf 0xa72531c227063d)) (q (w 0x29960b481a31422 0x114a533c1811075 0x96c13c4a69818a 0x98415d865a94d7) (w 0x68c0b481df14ca 0x29be0cd81de94db 0x1aa2538c0d9130d 0x27c40e54a738b86))) (q (q (w 0x29d6319826e93e3 0x29de52582d301b2 0x72a53cc83d1072 0x18cc35447318e62) (w 0x29f6317856494f7 0x1ab23b6c76d0739 0x2a062258a7f8c62 0x9ea541c0d30fe9)) (q (w 0x7dc13d4a858086 0x2a2606c8270950f 0x113a51ec0d91479 0x52c3f04a8b866a) (w 0x18cc35f4a8d82ae 0x1bac374800c951f 0x1bae268844c8dd3 0x196a548c0f708e9)))) (q (q (q (w 0x13442974a93817e 0x2a5e0a5852e952b 0x3644a04a9989a2 0x11da54ec4cf1537) (w 0x2a744ca4a9f81da 0x26560cf8845033e 0x224a550c69114e5 0x1984267886114ee)) (q (w 0x2a7454888569547 0x19844ca8aa3085a 0x10b4548499586ae 0x287c53385729547) (w 0x34c3ef4a678b82 0x2a9e276852e954b 0x1ac4554c2d90fbd 0x133c2c9885714ce))) (q (q (w 0x299e36c83571546 0x8405c80b30d89 0x96c535827b0086 0x28a62df8a288d8b) (w 0x1b5c05f84b30889 0x25dc14a8a290cb6 0x113406289ff03ee 0x111c0b4825b0d8a)) (q (w 0x1b16267852e8967 0x67c0d184b31071 0x1b4336832f14ce 0x10b44ca85930b2a) (w 0x34c22644b3899e 0x133c25987f914cf 0x299c3f044b3885a 0x10b425984cf14cf))))))) (q (q (q (q (q (q (w 0x12ce21683571402 0x1a6c555c5190dad 0x12ce54e84b2955b 0x23b252bca570d51) (w 0x295a557c89313b2 0x295e2678aaf0db2 0x295a526c4cf1499 0x1a241ba8a4d14b2)) (q (w 0x133c2c9818d0cda 0xd9c37884b3132a 0xd9c37884b310f6 0xd9c37884b313a2) (w 0x164c06987e88b27 0x12ce37883670966 0x20f22c9c0d30fc1 0x67c42a46f1833e))) (q (q (w 0x274613082be932b 0x3b4526c0c50229 0x2966175828e94af 0x84c2f782ef1471) (w 0xa32557c6bb0d7e 0xd9c4664ab1849e 0x31425f84629567 0x182e3058530956b)) (q (w 0x277a55bc66d0d11 0x18e414649df8cc2 0xd4c2bb4ab988ea 0x2af607b8ab89577) (w 0x46a55fc30b0dad 0x2af44ed4ac181aa 0x2acc259818d06ae 0x18cc35644b38966)))) (q (q (q (w 0x1f6a559c26f13b7 0x13d442a4ac389ae 0x98c32d4ac5908a 0xc1436b4ac7887a) (w 0x1bc637888729593 0x9ba259c9e70965 0x1ab2565c2df01b6 0x10e42404acd899e)) (q (w 0x172416e86aa959f 0xe744a9878495a3 0x2b22280c50112a7 0x3b423a4ac98d3a) (w 0x2b5611a831c95a7 0xc8256bc2df0fc1 0x19843444ad9846a 0x2b760a887dc95b7))) (q (q (w 0xb9a56fc2d90fb9 0x2fc2224ae183ee 0xb940e882e895c7 0xba624d884685cb) (w 0x211a572c5130d99 0x28bc43e4ae7833e 0x13b424d88df15ce 0x1a2c23c863f0d9a)) (q (w 0x16541ab866d0d0a 0x2a8c46e44798966 0x19b41b388ed144e 0x265423c888b06ae) (w 0x14342a1447988f2 0x1a2e06887f88b2b 0x23b44cac0f70519 0x222c127818d06ce))))) (q (q (q (q (w 0x1fe2573c855033e 0x2b6c4384ae989b6 0x24e2573c66d15ce 0x2bb60698aeb8292) (w 0x21540cf888b0ff2 0x124424b88ed11ba 0x12cc47d88a315ce 0x2bbe06887ea95cf)) (q (w 0x10e42324af18966 0xb640a4832095e7 0x93c578826e95eb 0x67c43e889505a6) (w 0x2b9c36d84b3108e 0x2bb43f54af188f2 0x2bc443189df119e 0x211c0cf887d112a))) (q (q (w 0x11e457386db0966 0x11e457386db11be 0x1faa23cc3670966 0x136c3564ae789b6) (w 0x2502578c2df15db 0x2be606d8af789b6 0x2bee32f848d0d11 0x16f445f8ae30cb5)) (q (w 0x1622571c5bf075e 0x2bda57ec4750c6a 0x22c0504aff81a6 0x2c062ef86ba8117) (w 0x1a1a581c4db0899 0x167a343c65f092e 0x215a582c66d0aa2 0x2c1e32286610536)))) (q (q (q (w 0x11f2584c5ff03bd 0x2a145354b0b8a12 0x140c23e4a8584b6 0x11042414b0d887e) (w 0x2c4633e8103161f 0x15e2589c5130da1 0x15342c54b15866a 0x1d663d98758962f)) (q (w 0x2bb258cc49b0d11 0x3b44b24b1b8d22 0x1ac036829e92cb 0x2c7e0b78276963b) (w 0x180a590c4e90a81 0x17ac4c74b2387e6 0x18d42c64b258bd2 0x2ca625f8540964f))) (q (q (w 0x6a2595c5510b35 0x19644d8829d043a 0x2cbe2ef8b16965b 0x1142598c62f0b11) (w 0x170c3554451866e 0x2cd61ab85a29667 0x19b459bc65d0d11 0x9ec15a8ae09673)) (q (w 0xd5c2cf4ae184fa 0x2c9c23a4b3b831a 0x2b3e2448ace964f 0x2cf601b803904ed) (w 0x234a59fc5dd0b31 0x269a5a0c8d90bbe 0x1842cf49a78432 0x190432b82789687)))))) (q (q (q (q (q (w 0x190432b827c968b 0x2d26210862a968f 0x166a37bc6f70019 0x142c23f4b4b8ce6) (w 0x2d3e33c859e969b 0x18b2181c3090605 0x75c1734b518842 0x2d5626d86b096a7)) (q (w 0x2d5e332818704f9 0xa7a5acc2210535 0x87612d8281043a 0x9f25adc67b0501) (w 0x142c4a14a87950e 0x2d7e2ef861296bb 0xa6a58fc2c1163d 0xc0c1404b6185d6))) (q (q (w 0x2d962a6858c96c7 0x2d8a505c21d1415 0x2341fd4b638cee 0x2da6210838a96cf) (w 0x2dae00b800f01cd 0x15c25b6c0690535 0x2cfa5b7c5d10686 0x36c5814b3f86ae)) (q (w 0x2dce24d868c96e3 0x28a25bac36b16d1 0x2dde36a86d10bf6 0x1b425bcc2d90fdd) (w 0x18cc347828b05d6 0xe744fd875a96f7 0x255c5bb49fb867e 0x255e33985f31592)))) (q (q (q (w 0x28a40ef83050da1 0x1b4c32386d496fb 0x1a862df86a08da7 0xdc2302c5bb0c09) (w 0x16ec3004371865e 0x154e19985528c03 0xd52222c3310889 0xcb44964355865a)) (q (w 0x24b624789448dab 0x6aa0d3c169034d 0x5a40d441ab82d2 0x180e2dd86028353) (w 0x176a2ecc5b90bb1 0x59c0c445db8b72 0x62e0b3818a8313 0xa024a2c5bb1379))) (q (q (w 0x19844ff49bd8ce2 0x2dfe3388a1693ff 0x269a57dc66f15f5 0x16ec59149a782ce) (w 0x2e0636f8b729647 0x64a2e7c5b10b9d 0x5840ca419382c2 0x9660b18258832b)) (q (w 0xcfa21bc329086d 0xc9c1ae433f864a 0xd7e193835e86bb 0x17c20bac15f02e9) (w 0xc9419e45f18b66 0x17b62d985ec867b 0x153a2f7c5b30bdd 0x57c0bb454f8b6a))))) (q (q (q (q (w 0x2606247898082ef 0x26ea242c1070909 0x198c4f049bb80ee 0x2aee3318aba93c3) (w 0x2c1a5c1c66d1631 0x19ec5324b078c7a 0x288e0e98a2294cb 0x25924fac5b913e9)) (q (w 0x1694597496581ee 0x2cb63258b2c965f 0xf8a228c4d908a1 0x198c4fb43e389f6) (w 0x2c962d98b2493ef 0x187a536c67b14d9 0x169458b461f8cc2 0x15ee0af857a970b))) (q (q (w 0x3237ac6f50019 0x1bcc00646ed8dda 0x1bce39681ca801b 0x72a396c72f0395) (w 0x1cfc12c41cb8e66 0x1cce3a082588e5f 0x96239fc74304b1 0x1da41ce42598e8a)) (q (w 0x1d0e3b5839c8e83 0xe723a2c76f0739 0x1dcc1ce47698ee2 0x10de3be8436873b) (w 0x153a3b5c7950a9d 0x1e5c2a7476f8f26 0x153e3c8854e8ee3 0x1c82387c7b10e1d)))) (q (q (q (w 0x1ec437947218f62 0x1d063d887408de7 0x1c622a7c7b10a9d 0x1ecc37647198f66) (w 0x1cb63d9872c8ddb 0x1dba3a1c7b30e85 0x1ebc37e476f8f66 0x1c6e3d7871a8dfb)) (q (w 0x1d6a392c7af0e49 0x1ebc3b1475b8f5e 0x1dce3d7879c8ec7 0x1daa397c7af0e5d) (w 0x1eac37f476b8f5e 0x363d5800c8dff 0x1d120e5c7ab0395 0x1e3438347458f56))) (q (q (w 0x1c2e3c6870a8e0f 0x1d72389c78d0e25 0x1e343b2475d8f1a 0x1de63c687788ecb) (w 0x1e2a3bec78d0f01 0x1e3437a47818f1a 0x1da63c687688deb 0x1c7a3a9c7550ea5)) (q (w 0x1d5438a471f8eaa 0x1cae3aa872a8e2b 0x1c32380c7550e01 0x1d54382470d8eaa) (w 0x9663aa82588e0b 0x823aac8bf0041 0xcc401043a7874e 0xcb619680208663)))))))) (q (q (q (q (q (q (q (w 0x823c5c80d0041 0xc8c010478d917a 0xcbe19780208647 0x82199c3330041) (w 0xeb401043a18742 0x1e464208020875b 0x823c9c8b30041 0x223c0104795914e)) (q (w 0x1e7646580208f2f 0x823d5c8c30041 0x21dc01047af9156 0x1ece45b80208f63) (w 0x82406c8af0041 0x1f04010484190ba 0x863f280208f83 0xec200fc01f0761))) (q (q (w 0x541d847e59022 0x6e00d83b0802b 0x1d521d8c82b0fc9 0x5b42a947559056) (w 0x1e2e0ae878a8aa7 0xc8a3c6c8290f19 0x5b41994323901e 0x1f963308a848667)) (q (w 0x153a3b8c1650ee1 0x5943b7454f82ca 0x1dae0b2876a8edf 0x1e4a3c8c7fd0f21) (w 0x20543ca47939042 0x1e5e40487968f2b 0x1eaa3cec8370f39 0x20643d747ab905e)))) (q (q (q (w 0x1ec640287b08f5f 0x20323d9c8250f65 0x2004420480d903a 0x1ede3db87c09023) (w 0xa62010c7d90041 0x17042bc47c194ca 0x9444f848418d62 0xd1c1c6485d84a6)) (q (w 0x7c46348778842 0x223e48c80150036 0x229e210834b0719 0x167a455c2d10641) (w 0xa6a457c19f0cf6 0x143c00d48b395c2 0x7bc0c548b78a0a 0x22f60d089bb0376))) (q (q (w 0x1a7454382e704f5 0x93c13748bf8ca6 0x232e12f827c9187 0x219a532c3031331) (w 0x9f2542c86d0bbe 0x16ac4324b8782fe 0x16ac4904b8990da 0x16ac4434b8b920e)) (q (w 0x18fc45f4b8d90fe 0x23442d588d8917f 0x169c2d5890c971f 0x2b7e1698ade9723) (w 0x2e4e28784130a81 0x166a5cac5f3126d 0x15442f98b97833e 0x10c13c4b998cee))))) (q (q (q (q (w 0x2e763ab833c9737 0x2e7e2b3862f0d51 0x2e86218842f13dd 0x2e8e26880d308a5) (w 0x18d413b816f0ad1 0x2e96229844b018a 0x1bba5d3c9b504dd 0x13c44d74ba981de)) (q (w 0xffc201839c935f 0x2b6056811e9757 0x184a08fc25513e1 0x30a5d6c5b10b66) (w 0xefc2294baf8202 0x2ece12b828a9763 0x13c42974bb581de 0xa2a5dcc4c1176f))) (q (q (w 0x156431d4bbb8c72 0x360068708977b 0xc8a384c4c5176d 0x24ca5dbc0e101c6) (w 0x38c231493386c2 0x2f0606386f4977f 0x15345e1c5df0b11 0x6c00f8796978b)) (q (w 0x18cc1444bc7802a 0x2f2e07684809793 0x247400a801b0f39 0x2f3e2018532979b) (w 0x18425e8c567120d 0x3cc5d44bd387ca 0xa342458bca9753 0x2f2e21c816102c6)))) (q (q (q (w 0x25ea5eac5df0c21 0x170c2b2497b820e 0xc9419588b117af 0x2f6e267853297b3) (w 0x2f762d885b70d55 0x23445efc6911665 0x1d1e3a382e297c3 0x2f8e2e184cf173d)) (q (w 0xa9c17e81cb0e9d 0x2f9e2db86a897cb 0x275c35686930a01 0x26a608389a897d3) (w 0x1ab25f5c2550c75 0x2fbe1668bed8d2a 0x25225f8c6750dad 0x41c46349498cce))) (q (q (w 0x82435e4bf38202 0xc942254bf5840e 0x31408d4bf78652 0x8145e48bf497f3) (w 0x1bcc39c4bc9840e 0x1dd63a0877497f7 0xd9c23e4bfd8816 0x1bdc3af4bff8cf2)) (q (w 0x30061928031067a 0x300e21c848b0901 0x1cc2602c5b50acd 0x30261568c078e5e) (w 0x302e1038205051d 0x1ac25f3c5b117cd 0xcdc4ee4c0d83ca 0xb1c5f64c0f8b96)))))) (q (q (q (q (q (w 0xed453e86a89823 0x3406f4c138b96 0x305628f88a2801b 0x2c5a60bc0570b19) (w 0x159a60cc209040a 0xcdc5d04c1b8a9a 0x30765fb844d08a6 0x307e1ef83e50b11)) (q (w 0xcf202ac055182d 0xd9c5a74c17876a 0x30862f9862a969f 0x15b2611c54d0ac9) (w 0x1aea612c3bd0782 0x1afa613c5b70b66 0x1662614c2ef0d32 0x30b62f98c2b86ce))) (q (q (w 0xe1a02ac54d00a9 0xf7435d4c2f884a 0x3012618c4f70a62 0x7943554c058b62) (w 0xbbc18d4c338b9a 0x1a8c2ad863a986b 0x30de53e86aa8ab7 0x30ca61cc0470659)) (q (w 0x1e4a619c5cd13fa 0x30ee00a801f0036 0x1b9a606c1e71819 0x30f636886d70be6) (w 0x259a61fc5f30dad 0x30e2620c4390916 0x4241514c3982ce 0x3116276847e9887)))) (q (q (q (w 0x22745e34c4781da 0xed41dc89dc978f 0x31161ab8c449893 0x1afa043c0870135) (w 0x1c143bd409b89ee 0x2061dd80810816 0xeee2d885b50ac9 0x2292382c6990d79)) (q (w 0xf2c2734c4b9806 0x7c1974c4d88ca 0xed41dc8928989f 0x1da43d185ce98a3) (w 0x31563d685ee98a7 0x27c262bc5c10c59 0x17cc2cd4c5985ae 0x30d61638c3498b7))) (q (q (w 0x166a62ec2f5063d 0x1eba62fc5f70346 0x239c00f80150036 0x1d3e3a782fe98c3) (w 0x17cc24386550b31 0x135c3fb4c6386ce 0x319e32786d698cb 0x19f41b4810b0905)) (q (w 0x31ae614898e98d3 0x1aba636c42f0895 0x78c0f285670c5e 0x10e45ff46af83ce) (w 0xd9c1c54bff8916 0x103c20c888e98df 0x31ce1d484e698e3 0x31d6225855f0d51))))) (q (q (q (q (w 0x168263bc3db0a5d 0x193c2cd4c798bee 0x1b642f986cd18f7 0x1b34327859898fb) (w 0x1b6463e85f30966 0x31fe1868b7698fb 0x320626b82d90d59 0x320e27b84f10ed1)) (q (w 0x2f3648e801f1799 0x321621c848d08c5 0x2582643c51f1191 0x10142994c898212) (w 0x14ba646c4cd1917 0x59c13c4c8f89ae 0xd5c2434c9182d6 0x121c32a859e9927))) (q (q (w 0x133c2e189dc992b 0x325e071802093bb 0x313e1b08369189d 0x245400f801b0f55) (w 0x326e070832e9933 0xe3264ec4391291 0x1a4c3544c9f868a 0x328e16b83209943)) (q (w 0x3296076836708fd 0x120c25b8341189d 0x40406184651806 0x327421c825f01c2) (w 0x329c4d487b0994f 0x20144428439193a 0x26941aa8388994f 0x325e0708c969953)))) (q (q (q (w 0x167c2cc8221034d 0x154e2de85529957 0x32b61c5803b0705 0x1192657c3550705) (w 0xb043584cb181c2 0x2e6e5cd827a9967 0xe1265ac2230c01 0x42c23f4cb780ba)) (q (w 0x11041984cb986d2 0x32f612d8c889977 0x1b3a65fc5f91455 0x1a0a660c5fb061a) (w 0x2fa2661c66b0db2 0x14bc44188751552 0x331e1ed8500998b 0x329a664c0d31605))) (q (q (w 0x306418f4ca78916 0x328a666c2f11997 0x2fdc45246af8d5e 0x90c11e81de999f) (w 0x1b5a668c6291592 0x307c2984cd38a3e 0x33562f98cd0983f 0xd5c3d685f10b11)) (q (w 0x122c5e5847d0e6e 0x1641ae4bcb8872 0x17c42c48b1719af 0x58c39b87670f5a) (w 0x140434984a90c76 0x15346668bcb199e 0x1abc2768c1117ce 0x1d743d146af9826))))))) (q (q (q (q (q (q (w 0xc45e5c5cf067e 0x1402666c44d03da 0x1ab435886930b96 0x23f445a8b7919b3) (w 0xcdc4944cdb97ce 0x172c3584cdd8b96 0x338663b853299bf 0x6e25fdcbfb0471)) (q (w 0x63c1444ce380de 0x6441464ce585e2 0x1cd439886f51752 0xf741ec858899cf) (w 0x331a60fcc1f19d3 0x1ac429986930b96 0xb6426b852f0d5a 0x213441f88490fb6))) (q (q (w 0x331e29186e30d66 0xd60508035013d 0x1ac2675c22f0641 0x33be66a8ced8b82) (w 0x21e2678c8bf0cb5 0x33ba653c675194e 0x1f9c40a88d705b2 0x1aba677c67517fe)) (q (w 0x13b46778cdb0b4e 0x32f46538ce10a5e 0xff433a86b30c0e 0x1e40228386994f) (w 0x1b5c57080b301ce 0x166432b864f18c6 0x2a9c33a85f306ce 0x336a073c44707fa)))) (q (q (q (w 0xf6c66e8cc50d5e 0x1abc2d38cda8d5f 0x32f4073852f07b6 0x19d43598607194e) (w 0x145423e40e78a66 0x325c1b4801b0d5f 0x24cc22f84630682 0x1fcc3f384390916)) (q (w 0x19d425f84cf09ae 0xda40808792994f 0x122c64e8c0308fa 0x14bc27686750872) (w 0x2640404cc5994e 0x46c4e2802b181a 0x181c1ed8a810642 0x34c65382d90a5e))) (q (q (w 0x14cc3f68cc511a2 0x1ab2040cca701ce 0x336429740e78d26 0x231448b8ca718ee) (w 0x148c37186b305b2 0x20448285330fee 0x1b8c3738cc7194e 0x7ac0ba40818a46)) (q (w 0x31412f8cf0938b 0x154c1b481150f2e 0x300c5ff847d01da 0x122c64e852f09da) (w 0x2e8263bc6750872 0x114c581804d0056 0x338466e81150236 0x329c63b889101a6))))) (q (q (q (q (w 0x201c446889b0fc2 0x148c3718081112e 0x17cc2cc4081951a 0x30b633a8c2c98ef) (w 0x329e19d80d708a5 0x166a662c5dd0b15 0x19ac359859908f2 0x331e16986aa88f3)) (q (w 0x139266cc0bf0889 0x323a272c4eb0746 0x126434644eb8296 0x33be0a88a9499b7) (w 0x26da678c5df12d1 0xf4404249b78db6 0x27405081f3007a 0x33ce1f88370807b))) (q (q (w 0x184a67ac65f08c9 0x170c61b4cf78b86 0x275616089d499f3 0x2d0a67dc5c10ae9) (w 0x17443164b4380be 0x33e61698cf899fb 0x214267fc2d31395 0x1a32680c8490b56)) (q (w 0x101c30b4d038db2 0x341e3488c749a0b 0xe1a684cb470aed 0x1d5c19f4d0b87fa) (w 0x16a44284d0d8dd2 0x6142b94d0f9096 0x12cc2cd4d118ba6 0x15442b944b38b32)))) (q (q (q (w 0x345636c86849a27 0x2d6268bc5511475 0xb644eb4b598446 0x38c07087909a33) (w 0x2c160d28b049a37 0x96c3388b6d1379 0x2db603481a8937b 0xfa268ec0d90899)) (q (w 0xd9c1c143e387c6 0x10e422f43e98926 0x348624986889a3f 0x1b4c3688b591451) (w 0xd1c22f4d238606 0x1a445784d25892a 0x15342d285669a4f 0x130c277852e9a53))) (q (q (w 0xb5c60683209a57 0x2ed40c7811e981b 0x24b208fc28f0516 0x138c00d840d196e) (w 0x32de1b484e108ba 0x123c696c4210a91 0x1284254844c9a5f 0x5840b182888953)) (q (w 0xca41938a909a63 0x22c42d58bd89a67 0xca406c844e9a6b 0x34c3f14d37864a) (w 0x34e61928329089e 0x197469dc5510cb5 0x34fe348863a9a7b 0x350622f804508c5)))))) (q (q (q (q (q (w 0x52c08a4d438cbe 0xb6458d4d4581a6 0x1b6c44688c91a8f 0x1f8c6a288ad0a8a) (w 0x350c45280ed0276 0x12dc24080bb0646 0x351625c84b10cde 0x35126a4c14b0a65)) (q (w 0x133c5fb4d458926 0x9ec12f8c389a97 0x34408a4d4d84ee 0x55c08a4d4f8296) (w 0x354e69988a89aa3 0x1af26aacd4b1149 0x93c31d4a35946a 0x356619583291aaf))) (q (q (w 0x354c43a4d5b8d22 0x136c5fb4d459a8a 0x357e2fd86d29abb 0x17cc45a85a70b11) (w 0x1a4446486cd0bba 0xc9c69a88c10c76 0x3586458832b0652 0x354a6b1cd391149)) (q (w 0x123c2a04d658912 0x1140724d678842 0x12e4231845f016a 0x2a444544d698962) (w 0x120431e84629ad7 0xc9c2458d6a9adb 0x5443f14d6f8652 0xc942d585649ae3)))) (q (q (q (w 0x56c2a14d738656 0x35de21185429aeb 0x1f8a6bcc5c31ae5 0x35ee33188a51596) (w 0x18f425b84bb1ac2 0x34d225bc875049e 0x12dc36e88c11af6 0x93c31d86911192)) (q (w 0x231443a832b0652 0x199c6b144b79a8a 0x35a225bc4b710b6 0x35744528d65177e) (w 0x12dc43a84b10972 0x12de09383230fc6 0xbc404ac0950e05 0x3044606831b0642))) (q (q (w 0x135c16c8533026e 0x12dc4568d710fc6 0x1445c880b111a 0x12de08e88750722) (w 0x4dc60680950641 0x135c0a882d90a66 0xe4400288b91016 0x22d43398c3e812b)) (q (w 0xc9c46085f10b22 0x28e4464832b072a 0x22e44058235045e 0xe461b18598826f) (w 0x1b3225cc6730bfa 0x280225dc6730be6 0x30aa381c329064e 0x19cc66a4a398cf2))))) (q (q (q (q (w 0x17e428786d2977f 0x7c00a8322987f 0x1f8a6a2c41319ab 0xb441374d199a32) (w 0x35a61278d6181b6 0x23226b8c34708c9 0x19e42414d7b9286 0x35fe0fd81889afb)) (q (w 0x35124b3c67912cd 0x35e44604d45883a 0x35566aa88ac9b03 0x1b4a6c1c5130da5) (w 0x230a6c2c5f90a42 0x36260688d8785be 0x32b46574d8b8fc6 0x363638d8176995f))) (q (q (w 0x9ba6c7c5a90b11 0x252a6c8c0d105be 0x364e16c894b849e 0x2c0c4524d958fc6) (w 0x1f8c19480c5176e 0x2ec1a983229b2f 0x22b46b28b5d08ca 0x229446480950872)) (q (w 0x357417882f305da 0x216c3328d970636 0x1f8c0a482d91b2a 0x223469988a9023a) (w 0x34cc24788a89b2b 0x19d436e8b129b2f 0xbcc04a88c9115a 0xaf415c831b05e2)))) (q (q (q (w 0x4a40a482d9054a 0x22a408e80110fc6 0x22c46bc88c11a66 0x21d444684b71b2a) (w 0xbcc6b28d7a857b 0xb646ae831b114a 0x22a428687e30292 0x30605d80c11a66)) (q (w 0xc6c60882f10129 0x55c3f182d909ae 0xaf419180c1115a 0x2564468875023a) (w 0x15d2060c55113c1 0xfc4241411d868e 0x123424042bd8902 0x12444b54d5d8cde))) (q (q (w 0x35e6179831a9acb 0x11926bdc14b1271 0x12346264d958796 0x366632f8439190a) (w 0x118a6cacd9508c5 0x36646a94c4d989a 0x1f8c6c4885b176e 0x25446284b710ea)) (q (w 0x3666169831a896f 0x269225bc4b71aa9 0x17742c44d5586ce 0x351645d8d449b37) (w 0x354a6cec4911ad5 0x36726cfc6890cde 0x367a6cec329064e 0x231425b8d9d0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x216a6cfc875012a 0x367e43a8d9f1ab6 0x2d74285813f0da1 0x1a0c31f86431aa6) (w 0x232436d866b10ea 0x25446284b71b3e 0x231425b88751b3a 0x56c2a44095812a)) (q (w 0x11f40358480896f 0x19bc21c848d1b3b 0x13b44bf8c869b3f 0x229469b885a990f) (w 0x19bc3448afb0cc2 0x19bc6904da18926 0xfb421f801a9b47 0xe2c4d2848308fe))) (q (q (w 0x17c034866f0926 0x124436f86829b4b 0x1a42414da78cde 0x36ae32e86829b53) (w 0x368643a8da11aa5 0x1b426d6c5110a81 0x24ea65ac6cd196a 0x15c26d7c69105e6)) (q (w 0x9143154db1868e 0x36d627a897e9b67 0xc826dbc4f519e1 0x198c6b84db985b2) (w 0x36ee1a083829ae3 0x36f645a85a71161 0x11926dfc5f90da5 0x312c4544dc181ca)))) (q (q (q (w 0x1f8a625cd4b1a66 0x19d446486911902 0x21d44468d331152 0x22a40838c871896) (w 0x21d404a888d1a66 0x191c3288d9c9897 0x37160a4831a9b87 0x123c4bd4dc785b2)) (q (w 0x34cc454897b8a1a 0x21d404a8c4b115a 0x312e2ef8974812b 0x25ca6cbcd9710e9) (w 0x27844524dc9818a 0x372e41f81811a72 0x11826a2c01b1a89 0x34944524dcd868e))) (q (q (w 0x19946e586551a72 0x373e28585409b97 0x8f437982a503bd 0x5d431487170486) (w 0x17040f585dd041e 0x15a42b285890b1a 0x31bc45a85a7107e 0x203c1938d331152)) (q (w 0x1445c880b1176 0x1084133832b064a 0x2edc21e8462800b 0x37461918d630cce) (w 0x22c4002803b00ee 0x20fc43a8d971b96 0x1dc03c8dd0800b 0x1084002883f071a))))) (q (q (q (q (w 0x89c62b40059b2e 0x1f8c16c83210d62 0x14fc29e8145097e 0x335262bc88d000a) (w 0x5341904cd58036 0x104c45d8d449b97 0x12fc2708cce9a8b 0x35161e28d44999f)) (q (w 0x12fc36e8d191191 0x11c464388a89a33 0x15242768329064e 0x223468c8ccf1a8a) (w 0x146cb887518ae 0x315e45d8cd4800b 0x35c2100c2010bb1 0x15442bb4ccf887a))) (q (q (w 0x10e465b845e99ab 0x22ec1938bb71ad6 0x19544f94cb78652 0x32dc2308d7109c6) (w 0x199469c88a5068e 0x146cb88751176 0x34662888542996f 0x1465b8d811161)) (q (w 0x32de1798318800b 0x216a6a2cd371149 0x1643a80051b16 0x35ae33c83670b41) (w 0x356e36d8d5b1191 0xa2a519c2d71465 0x362e1278d8185e6 0x144c25b4d9781ee)))) (q (q (q (w 0x1434688c4896f 0x374e0ff85d89ba3 0x3756348893b1181 0x19846ea8ab71169) (w 0x2324446885b05e6 0x374436d86df1ab6 0x126c00288c510ea 0x22b2002c005118a)) (q (w 0xb4c1364d5b8e06 0x32ac6d2859e9ba3 0x2b6a6d2c3670cde 0x375e2498dd58cde) (w 0x1f8a6ecc40f0c55 0x35bc64e4ddb8296 0x202c5fd4ddd90ea 0x37744524bfb9172))) (q (q (w 0x97c5d74ddd9a72 0x2545db8ddd0646 0x2ebe69c88a50872 0x12fc2768dc30979) (w 0x103c299853118ae 0x1dc4d2838b07fa 0x22b404a8d6f06d2 0x229421c8875000a)) (q (w 0x22b444681571a72 0x354c41f8baf000a 0x63409b409590ea 0x5bc0f181b717f6) (w 0x9b417582f1044e 0x1a54643831b0642 0x55c30382d30d22 0x34cc4548d590d1e)))))) (q (q (q (q (q (w 0x93c4468005115a 0x20fc43a809510b6 0x46c4e98532812b 0x31425f8ddb026f) (w 0xd1c21c8d7108be 0x22944548d6f0cc6 0x22b443a8d4b1a66 0x2544608d35000a)) (q (w 0xe0a002cda1118a 0xd842078095868e 0x274e0b7857490eb 0xc6a5d7c3630715) (w 0x6840dd4bb782a2 0x315e31081be97f7 0x1202643c3471a3d 0x120268fc43f0a2e))) (q (q (w 0x35fc2b84d39887e 0x354e32186550aee 0x6ea6acc4210719 0x19c459b4d6f833e) (w 0x368617583189aff 0x22ec40783030f81 0x67c41f47c1800a 0x376e10785f09b87)) (q (w 0x273a6eec677157d 0x67c14f49cf8ce2 0xbac11383189bbf 0x378e126826e9bc3) (w 0x9f26f2c65d1631 0x37a612d8de78cca 0x2f0e19583271785 0x1f026f5c1f90311)))) (q (q (q (w 0x15442bb857103f6 0x37b61268dd08f83 0x23242bb816f1332 0x6342c84def800a) (w 0x195c36b82a30bba 0x19dc19583270c9e 0x1f0445a8def000a 0x280446483470616)) (q (w 0x11c427680ed000a 0x22a4193832908ea 0x125445647c18cc6 0x34dc45287c11bdf) (w 0x89c45587e28f83 0x77c191817b0372 0x167c2ff836b06f6 0x195c1308263126e))) (q (q (w 0x2804464830b0546 0x67c24a88ad02ae 0x1445d880f0cf6 0x11d40768d37114a) (w 0x6e641f83270652 0x18ec08782b10635 0x1cb4161825104de 0x83c0b881930e46)) (q (w 0x169c5b285890ad2 0x1f0445881b9116a 0x202c194832708ea 0xcac19280091172) (w 0x6e645480050506 0x1a3c35a8ddd1191 0xac62ee84ed000a 0x302418d82a9180d))))) (q (q (q (q (w 0xa0c00588b91016 0x1c9c0c946b5800a 0x2435a81c30e66 0x83c00282830016) (w 0x113c24a88a48017 0x2c0ab810f115a 0x16242c682b10c76 0xcac1928329064e)) (q (w 0x13d46f788a48017 0x258406288c9089e 0x20fc45881811bd2 0x11c4076800b0b4e) (w 0xc94194832708ea 0x6e442d825b1152 0x96c14f400b800a 0x22d433d81b910b6))) (q (q (w 0x370c07680050016 0x11d400588b5000a 0x122c4548329064e 0x6e60c08de88017) (w 0x2e446800b1ac5 0x32fa158c0790375 0x1ad636e839f0826 0x32ea393c93f0519)) (q (w 0x19e423f848106de 0xbb405389f08f83 0x202e1448ce5051a 0x6f2407c21b0c05) (w 0xa6a4f8c19b047a 0x10b423a4c078cf6 0xfcc03083709977 0x166265fc383071a)))) (q (q (q (w 0x12841ce4d638ce6 0x19e46204dc38782 0x283633d8a0c9883 0x37be2f986730b41) (w 0x37c617b82f9131d 0x64a6f9c0470311 0x37d62c4858d041e 0x2d9a6fbc551115d)) (q (w 0x133c5404b678822 0x10f407086f89bf3 0xae615c81288df3 0x37ee20684170035) (w 0x37f607b893f0515 0x326648a80151931 0x1aac01786f71b85 0x37fe13686ad04de))) (q (q (w 0x321a42ec85d04dd 0x10fc3574c878cc6 0x1a444e446af8cea 0x380616e86ac9393) (w 0x1cc24b8c4e312e1 0x7ac3584d8d9b1a 0x8941fc86009c07 0xb74701826c844b)) (q (w 0xa3402c847487f3 0x13d44934e0381f6 0x58c0b0828c9c0b 0x198469088169c0f) (w 0x382e082878a9c13 0xc6a706c49b136d 0x12fc4eb4e0f85d6 0x199c0718b869c23))))))) (q (q (q (q (q (q (w 0x264e0858992970f 0xc6a64ec48b1939 0x371c4034e1385b2 0x46a70ac7d705d6) (w 0x38660a48e1780de 0x6ea70ace150501 0x382c70dc17f006e 0x38760a481149c17)) (q (w 0x201a70fc5c3173d 0x385407687d71c3a 0xa5c7054e15818a 0x6fa14bce150166) (w 0xc8408d822700de 0x201c06287d70292 0x385431e82790582 0xc1c14c4e0b84b6))) (q (q (w 0x1e2a711c1971c43 0xa6415f819d016a 0x5e471181df0602 0xa5c705804304ea) (w 0x209c0ae8e150c8e 0x10b469f427584b6 0x5940b186671026 0x204c24a8462852f)) (q (w 0x135c26d842b1036 0x1a444eb863b097e 0xb040b281630fae 0x9d412d829704f6) (w 0x204c57f87d684eb 0x3fc082878b170e 0x96c13a883512c2 0x9d4084881684eb)))) (q (q (q (w 0xbac6e387d6852f 0x205c33e82970502 0x2caa13ac80704ea 0x9d43fd42978346) (w 0xafe4b6847284eb 0x1e2e0b1816113b1 0x35c2409c65904f9 0x381a413c4390916)) (q (w 0x1544615496d81ee 0x30ae3a284369657 0x3822703c179036d 0x121a704c66f08d6) (w 0x382e1ab86d70ca2 0x1a3270ac491136d 0x25b44014e23892e 0x382440b896d84ea))) (q (q (w 0x1a4427a86ba9c13 0x389e33589e29c4b 0x3812714c4f512f9 0x133c4a04e2b81ee) (w 0x38be2e786aa9c5b 0x17743288c930b21 0x5843698b131927 0x38c628f867502ca)) (q (w 0x162c2c685dd1c15 0x38c436e882d0b52 0x3824418816502c2 0x1202705c51f0cea) (w 0x123c23f4e31891e 0x382c411851f06ce 0x28a2705c96d102e 0x6040cd85730ba6))))) (q (q (q (q (w 0x166c3fd864f0c7e 0x1b4c31f864f0102 0x19d40ae85f30dae 0x206c4b688170a3e) (w 0x3b469882eb1c16 0x20d40b18161051a 0x9d44018e090f16 0x19441b3848682bb)) (q (w 0x19d40ae86e70da2 0x382c4b688170a3e 0xa340768d3105d6 0x1e2c41a816302c2) (w 0x57613a88031c12 0x1b9c2d48cc50da5 0x20c40b28161105a 0x324c368482d9c12))) (q (q (w 0x19d40b281610da6 0x190c32a8a089927 0x169c24387fb103e 0x18642c8858b06ae) (w 0x20c40b281610bba 0xdd42bb41659c12 0x120424387fb0302 0x18fc32786510102)) (q (w 0x20b464981650dae 0x25b440b851f0cea 0x34c41758e0b1036 0x58c0b0828d01da) (w 0x200c704878b106a 0x574411408184ea 0x66c63c40818102 0x5860a3811a82bb)))) (q (q (q (w 0x1f5a040c081100d 0x59604087ff05be 0x57c040826d0ffd 0x278a040c16502c6) (w 0xd1c233415f8ce2 0x19042cd41638cc6 0x9d62fc8dd882cb 0x2f3a3c5c5f308f1)) (q (w 0x19c434247d7899a 0x1ffe09280c28ff7 0x14ba401c23b0115 0x13d450e480789ea) (w 0xa5e33d8296902f 0x17cc342864108f1 0x1244346481b8db2 0x208e249868c903f))) (q (q (w 0x3482416c4cf1565 0x198c23148318cba 0x1dc61958770906b 0x153a3b5c32b0ed5) (w 0xcac3b7454f8656 0x8061e982008edf 0x35721e9c65f1909 0x122c643496d8872)) (q (w 0x206e339881a9413 0x2e4a43bc49510ed 0x169c5b24b938dba 0x31e62d38b1696cb) (w 0x31f202ac5a700a9 0x19b42594c7d8ce6 0x32163368d208967 0x3552643c6631a49)))))) (q (q (q (q (q (w 0x19bc6b24c938926 0x34963368d3c998b 0x21d24c9c67d1325 0x16c46e148758916) (w 0x261631e89849a63 0x318a5e2c5a51789 0x169c60d4c638cea 0x337626c8cdc9837)) (q (w 0x22f235ac3ab0d69 0x16ac5eb48bd801e 0x30ce0f18c3297af 0x328a639c39f18e5) (w 0x19dc6914ca38462 0x30f63398c3c9a47 0x3a6074801101d5 0x3ae2ce86490b41))) (q (q (w 0x303a2cec0771179 0xedc62445a189b2 0x303e1db8c12917b 0x1f4a609c4d918a1) (w 0x1f2a624c85300f6 0x231a628c7c90b4e 0x2c3a69ec85300ee 0x13341ce4b0f8166)) (q (w 0x33c5e044c18982 0x4244394bc18102 0x34360408d0c9aab 0x1e8a6aec0f7124d) (w 0x3c423a47798ef2 0x3dc08b4d65886a 0x30ee4808c3a9b87 0x376621084950a81)))) (q (q (q (w 0x46c08c80a71801 0x3c42394e098102 0x3c41ac89ee9c17 0x27be040892708e2) (w 0x38ce3a1878509fd 0x326a71ac8c91236 0xdd42314c9b81c6 0x38e664d84671c6f)) (q (w 0x38ee1ce84c70895 0x38f604086f71a1a 0x38fe07c82570519 0x390626c8a610895) (w 0x112c356803118b1 0x1ac262cc081089a 0x170c6944e4389ae 0x391e2ff86d69c8b))) (q (q (w 0x27f62e189fd1665 0x19cc2d185bb1611 0x191431e8dde9613 0x392e16b86ac9c93) (w 0x11fa726c15319d5 0x1f02727c05d00c2 0x74008850d0202 0x19e41b38b0c9ca3)) (q (w 0x1a5c27c86ba9ca7 0x395e49e86bc9cab 0x113a72cc76706bd 0x13ec4c743398672) (w 0x24ba72dc08109f2 0x1954233492f84a2 0xedc2974e5d8c82 0x2045574e5f8a62))))) (q (q (q (q (w 0x2c960408b24955f 0x1bb2374c0810dd1 0x2045d046ed8102 0x1bde04086f69743) (w 0x1bd2377c0810ddd 0x20439a46f58102 0x1cde04087368e6b 0x1bca398c0810e61)) (q (w 0x20439646f38102 0x72e04081ca8e5b 0x31aa60ec0811839 0x2044c74c6b8102) (w 0x30260408c08931f 0x3002006c0810019 0x2045f24c018102 0x2ea60408ba897cb))) (q (q (w 0x47a673c08119cd 0x204405411f8102 0x37c60408df09017 0x37fa42ec08110b9) (w 0x2046c64dff8102 0x33160848cc48103 0x22026c6c2d313ad 0x39864c686890cda)) (q (w 0x398e37a87290329 0x399643f85a71101 0x399e47080c111c5 0x5da734c6f50e69) (w 0x8bc4c74e6b8e2e 0x15445cb4e6d97fa 0x39c630286289cdf 0x39ce0fd81ef0c51)))) (q (q (q (w 0x39d603a86e90df5 0x1fec342866b1115 0x1cc439281929cef 0x39ee249898c9cf3) (w 0x39f6335866d1221 0x7c00a801b1019 0x1bdc1ce4e7f91ea 0x3a0e0a88c8e9d03)) (q (w 0x3a160c782f9140d 0x110433e81030901 0x1a4c2e5898e9d0f 0x3a2635686b10d2a) (w 0x3a2e0de8039036d 0x3a3606c80d10fcd 0x137a537c16914dd 0x15ea3bfc7410efe))) (q (q (w 0x15ee136826f005e 0x179435d83db0c21 0xa40f1885c9d1f 0x45408d827301ea) (w 0x6841b7859e9d23 0x13bc3b64e938cf2 0x8242f74e9589e6 0x28460cb8a109d2f)) (q (w 0x3a663388299053a 0x284614c8a1114c9 0x3a6e26d80db1565 0x377a74ec3030dad) (w 0xdc1c24ddf8cf6 0x119a74fc34908c2 0xa2a750c66701c6 0x23d2751c24f01ee)))))))) (q (q (q (q (q (q (q (w 0x67c2d14ea58936 0x36e06d87f29d4f 0x16e42dd84210c49 0x3aae33d8e6e9d53) (w 0x36c2756c4cf0899 0x3abe2de85b90cc6 0x1fca758c4f50541 0x3abc4804eb385be)) (q (w 0x2e5e33d8b969d6b 0x1d5275bc35701d5 0x2e6c13d865b0172 0x1fca75cc5bd0b7e) (w 0x1d8c1af4ebb9606 0x16ec51c4ebd8eda 0x2c9435e4ebf8b7a 0x33de2ef8cf69d83))) (q (q (w 0x1022761c29b1109 0x13d427d83b90eea 0x2d7c15f86151caa 0x1dd645d85af0bbe) (w 0x263a418c66f1061 0x2db414e4ec58b92 0x2cbc48a4b6d8536 0x3b2635c828e9d8f)) (q (w 0x3b2e08a80c502c5 0x196a766c1550a65 0x16f42df84390cfa 0x3ad2767c66704b6) (w 0x19cc3674ed18b86 0x3b5607b87269da7 0x2a7a72cc6f71cb1 0x221254fc2a306ae)))) (q (q (q (w 0x6340cf8357157a 0x28e4473859b0b32 0x15c276bc5bb0b7a 0x4a26f9c5731be6) (w 0x10d431d4129816a 0x3b6e07c84729db3 0x2c6a76ec4bf0a65 0x108c1254edf8582)) (q (w 0x13b455f4ee18716 0xcba55fc5bb0b7e 0x3a02771c045016a 0x5443f94ee587b6) (w 0x24044bc85729dcf 0x16f42dc81dd03b2 0x16f42dd8b969dd3 0x3bae5478288972f))) (q (q (w 0xc64776c2d90fe5 0x16fc33986d705d6 0x3bbe44e82270b76 0x3b413b81290285) (w 0xc7c14782c1028a 0x247418782f3196e 0x7640c681ad1dde 0x213c11383af03ba)) (q (w 0x2a42094c89d0506 0xc3e07b81439776 0xd5c48e88e705e6 0x166c07586730cf2) (w 0x22742de85bb0252 0x2eee16887f28253 0x22741138eef8632 0x247433986d69de3))))) (q (q (q (q (w 0x16ec2df82eb05e6 0x4a4778886a9de7 0x2212094c89d1de6 0x4a64278129172e) (w 0x19cc48e82f31339 0x16ec33d8ea6933b 0x16ec0754ea78b7a 0x358c4f6891c9de3)) (q (w 0x3a9c4428ef1031a 0x213c44e85bd0b76 0x3b5a4f6c12909da 0x165e42789ed0b2e) (w 0x22142cb899d0b35 0xd5c1b38b9711ce 0x213c09484ed13da 0x4a644e85bd0b76))) (q (q (w 0x263a2cbcb691dc1 0xee40f68ce919ca 0x1c14319862f0d2e 0x177c49d8b5f0c2a) (w 0x89c45d85af0b52 0x227417981291216 0x27b60a687f2933b 0x267448a82450f9e)) (q (w 0x89c1798cb7063e 0x11bc3ba499d913a 0x24ec360862f0b12 0x91448a85a90bbe) (w 0x4a448582270f9e 0x89c4f6831e9de3 0x19f44738ef1113a 0x1dd24f6c99d110a)))) (q (q (q (w 0x4a448585a9044e 0x22740a487f28eeb 0x227411383211de3 0x9ec52b82989deb) (w 0xb041898bbb10d6 0x22144f682eb1dea 0x193431e889d133a 0x27b6776889c933b)) (q (w 0x18c414685871521 0x170c59986130c66 0x54c3e78245122a 0x242c44e822701ee) (w 0x89c4f683210252 0x19dc442867511ce 0x169c44e899d123a 0x4a4485863d1dd2))) (q (q (w 0x13fc2938e8894af 0x11cc31d83590956 0x644377843508ea 0x1cc42a688bb051a) (w 0x3a262d7872d0f0a 0x3a2407d82871015 0x9bc176817102e6 0x16bc18c832104da)) (q (w 0x93c67282271176 0x2eec44e81291216 0x12fc225480b913a 0x5bc5dd826c9d13) (w 0x93c40589010ae6 0x239c4428a5710d6 0x267448e86750cee 0x22742de85b90c7a)))))) (q (q (q (q (q (w 0x9341278ec29017 0x1fca4cec16f04da 0x15cc33188d71d36 0x2eec18c82eb133a) (w 0x202c11385bd0b72 0x185c48a499d913a 0x295e11383fd0c46 0x18943e783fd1405)) (q (w 0x22742dc85bb048a 0xbcc669891c9407 0x16fc28586d699a7 0x19647184ec38b76) (w 0x2214084850d0546 0x23d4761891d196e 0xc6419082eb1dce 0x227440582271d66))) (q (q (w 0x2c5c2e28e789c63 0x1dd42ef8b5f01ea 0x54c3e78245122a 0xbcc17a8bbb0642) (w 0x227411385af05de 0x1dd6094890b0b4e 0x24745afc5130dad 0x16ec2df82eb0eea)) (q (w 0x1dd644e82271dde 0x3acc77acee70641 0x239c3ba88f51def 0x89c4ce89011c62) (w 0x3bd23bac80b113a 0x267647a889d044e 0x16ec2df86d70a26 0x22741138da11016)))) (q (q (q (w 0x37866f0889c9b43 0x2214718c25b0535 0x368448e8de1196e 0x21ac405889d044e) (w 0x199477447758eea 0xcd45eb480b9202 0x378601781749b43 0x334a3bac9ed0ee9)) (q (w 0x27b62dd85bf05d6 0x334e0f481ed0acd 0x27b417986751239 0x3ad62d38eb493db) (w 0xbac774c2d30631 0x16fc50b86cf10d6 0x227433582270b76 0x6ec0b785669df3))) (q (q (w 0x15342d285c300f6 0x242c53b886b1016 0x92c48a889d0252 0x74c0ec8ef90db2) (w 0x246471388d7099e 0x1b6c5724ef98eea 0x16ec2df8ef911ea 0x2b963ba89190cd6)) (q (w 0x198412d8ae3053d 0x126c48c4ae38ce2 0x124c4734ef98eea 0x3bee44e88f51b6a) (w 0x130416182cf0e6d 0x14bc13785eb0bd2 0xa7c175824d0d82 0x36408a80ed0532))))) (q (q (q (q (w 0x239c57184f510d6 0x22ec2d781570926 0x227447a81291216 0x3bec442867111ae) (w 0x2464572891d1df2 0x1dd448c84990eea 0x3be626d87f295c7 0x197c43588d714ee)) (q (w 0x3bee44e898d0cc2 0x22743308a4710d5 0x1b7c62589149dfb 0x19bc4738db511ea) (w 0x4a4485868d0d12 0x33da77ecefd113a 0x3bfe48a8cf78b4a 0xbcc1138eef10d5))) (q (q (w 0x3bfa777c89d110a 0x36d447a8eff8dbe 0x202c3468afb11ce 0xbcc77e88d71dde) (w 0x22741138efb110a 0x247457181291216 0x1dd63ba891915ca 0x29da571c6450535)) (q (w 0x1b544354ae5899e 0xd544b9857301b2 0x16f42dc83a511ae 0x3b415143a5866a) (w 0x1b743124efb85d6 0x16e42dd84271dfb 0xd6c07d8b269e03 0x1dd63ba884e964f)))) (q (q (q (w 0x1cc2781c157063d 0x1aa2782c1750e36 0x305c783c693098e 0x10243bb87590e86) (w 0x185c01983b519d2 0x22ec2d785670aca 0x4a4485854d044e 0xc2c58947598b86)) (q (w 0xbac6c147778cee 0x18f432682789627 0x17c0d881a8982f 0x360e0368da88363) (w 0x16f42dc81ad0ae5 0x143423e4da98eea 0x3c2e3318da89e13 0x12545b283570b2d))) (q (q (w 0x7640d8818d03a6 0x2404094890b0eea 0x1eb22cbc84f1e16 0x84c2f88f0d8e6e) (w 0xc8418f82a719a6 0x1f3c12581590c0e 0x89c2d781d903a6 0x2d9458b83e10a9a)) (q (w 0x3ad444e859711ea 0x242c4278f0b1202 0x3c3e3ba818d0252 0x9e4442824d1329) (w 0x2eec435866714d6 0x239c0ab83210582 0x6b40c682270916 0x26563ba884f113a))))))) (q (q (q (q (q (q (w 0x6c44ca8da10711 0x23d45b2835703b2 0x24543ba818d0b2e 0x24042a68f0f048a) (w 0x4a4485884f1e16 0x2c94163831c8b2f 0x7ac25083c10d72 0x15a42b285330a62)) (q (w 0xe241c5833507fa 0x89c45d899502b2 0xd5c2a681d90362 0x245412287cf16ca) (w 0x3ad444e8b170bbe 0x3c2c4808775031a 0x213c094890b0b2e 0x2eee24a8b68932b))) (q (q (w 0xd5c48a899511ea 0x165c58b8b650bbe 0x213c7858eb51202 0x7643ba81b1031a) (w 0x2da22cbc1291216 0x6344858b6506ae 0x76409487750362 0x113c06d886a932b)) (q (w 0x16340d486351016 0xe2c19a835700da 0x63421089951ab2 0x242c0ec87750362) (w 0x6a62cb88d70252 0x112a6d0c1ad0ae9 0xcd427686e11652 0x18d41fe8da11602)))) (q (q (q (w 0x162c30a89010c5e 0x245412485df162e 0x16e40ec81d30352 0x19fc3ba818d044e) (w 0x165c46b81291216 0x25bc18c41a98d66 0xdc43aa82d30206 0x18f4322806d0356)) (q (w 0x36a44358b69114e 0x245442789011016 0xeac0d485a90b4e 0x7643ba81b1044e) (w 0x6a644e81291216 0x123c1a583a511cd 0x213c48081ad1b42 0x4a448585b90b4e))) (q (q (w 0x6a60d485970eea 0xcd416980db174d 0x36e4058da110d6 0x165c46b85b91202) (w 0x1fca1d5c775113a 0x22ae44e82271156 0x305c0628a5f0501 0xbcc4358277110a)) (q (w 0xc7c45582c105d6 0x54c0d682270642 0x177c48a82450f9e 0x1dd40c683ab162e) (w 0x4a4485889d0352 0x265477041a9909e 0xd5c0ec81b103a6 0x634094890b16ca))))) (q (q (q (q (w 0xd2c1d243ab8eea 0x1dd42dc81ad1b42 0x3c0412443a58b2e 0x7640e983a5048e) (w 0x123c47381a9123a 0xe9636e8ea8848f 0x245412580910eb1 0x91c48085a7074a)) (q (w 0x4a448581d903a6 0x91e47a81a9123a 0x91e12383ab11e9 0x74c1d280db0491) (w 0x1dd444e85b903b2 0x6a448e859711ae 0x36e123890111ea 0x213a0d4c16f04d9))) (q (q (w 0xb4c6fc42479016 0x202c6d0886b066a 0x1dd42dc8555109e 0x227406d859711ae) (w 0x24542678a028493 0x235c113861714ae 0x92448085a70b2e 0xff406d81291216)) (q (w 0xeae2f1898e874b 0x227406d82271ded 0x227477380da8eb3 0xcd41c383fd17b6) (w 0x235c0ec81b10ad2 0x2d941ab854d0b2e 0x92448080db0b4e 0x1dd40c681291216)))) (q (q (q (w 0x158c1d283869157 0xd5c0ec81b1066a 0x242c124890116ca 0x6c63ba818d0252) (w 0x235c0d884cf1749 0x240406d85a70b2e 0x22ac094890b0492 0x3bd20d8c75910d6)) (q (w 0x36c11381b10582 0x111206dc84f113a 0x196c22b80b91cf6 0x19c44c6825b13fe) (w 0xebc0ec85bf0356 0x19840d681290b7a 0x6c63ba80db1232 0x3bfc06d8b731231))) (q (q (w 0x19841138e0d123a 0x242c40580db1232 0x3b9c53142498252 0xe9612488f5113a) (w 0xe944f6893911cd 0x221444e80c51dce 0x92447a81b1033a 0x55c19041b18eea)) (q (w 0xb04124899c874b 0x1dd40d681b104ee 0x126c57288f48363 0x227432f88d70493) (w 0x6c443580db1232 0x19ac65b891c875f 0x1fec34282d3110a 0x21ac44e8227075e)))))) (q (q (q (q (q (w 0x36c48c868d0362 0x36c2498918875f 0x6c468e886a8b2f 0x165e2cb88e7085a) (w 0x165a3acc2c10641 0x126446b4597899e 0x165e06d89190b2e 0x22ae36f8ec71239)) (q (w 0x24042cb88f51c1a 0x4a448586811b52 0x1dd406d8919031a 0x19746d44597875e) (w 0x24724b7c0db1232 0x1a244c6866b1dde 0x165c0d880db1232 0x23d436d88aa8b2f))) (q (q (w 0x165c32f88d715ca 0x21ac1d7896f1202 0x4a4485889d0362 0x36c48c8775031a) (w 0x1a4435540db909e 0x24746db88e68253 0x1fca0d8c66b0cde 0x197c12788d71596)) (q (w 0x6c450b868510d6 0x24542de84b31216 0x16e42dd80db0c4e 0x22720d8c68d1d4a) (w 0x2dfc435868d0492 0x19c4342865f11ae 0x1fca0d8c1b1110a 0x1b2c4a142499392)))) (q (q (q (w 0xebe32186451332 0x1ac22cbcbdf1239 0x389c46b8627899e 0x23d436c89150b86) (w 0x3bb412381b10db6 0x278c46b4247913a 0x2274123886b15ca 0x19ac0d886db11ea)) (q (w 0x1b9451f8628848f 0x16ec2918157099e 0x22740d880db0b72 0x3a9412389e311ae) (w 0x24ec48a46cb8d12 0xbcc71488f50dbe 0x19bc485888511ce 0x1a44365866d0ce2))) (q (q (w 0x22740d88247123a 0x1b6c2cb8914848f 0xb4c57288f50dbe 0x197c435890111ae) (w 0x6c412386610cba 0x5bc13941b1913a 0x165e1758c4a848f 0x339a365c4d70fe5)) (q (w 0x22ae06a87758192 0x15924b7c6cb0a65 0x9b24cac569138a 0x17a435d499d84a2) (w 0x35419e49c589ee 0x150a501ca8904e2 0x5d251fc50d0912 0x131c6364a578e3a))))) (q (q (q (q (w 0x2a26379879e94c7 0x108447a815712dd 0x16e42dd862907fa 0x364139496f81b6) (w 0x2e961ad8b649653 0x245644e896f1229 0x1c124b7c0d9174d 0x83c39b4da985de)) (q (w 0x165624785949c53 0x2d7a752c14b0fe5 0x19d47614ea98616 0x1a4c25086a89d6b) (w 0x249c08789409d8f 0x14c42618baa9dcf 0x3d437b4eef8a5e 0x199c32d4ef581e2))) (q (q (w 0xb2c3554ef790d6 0x2e5c4854eff8d2a 0x6c448c85a9172f 0x162a780c84f122a) (w 0xafc31780f51cf2 0xbbc5cb85df1602 0xa0c42789150b5e 0x7944c74f019e02)) (q (w 0x22145198f009e17 0x24544bf869105ea 0x16fc33b8b5e9e03 0x3c0448e82eb0b76) (w 0x171c4c74b5f91ea 0x16a42c383590c26 0x10cc7798a331216 0x11dc23985130c62)))) (q (q (q (w 0x3dc176872705e2 0x22ec2d78b5f110a 0x6c448c891511ea 0x1bba780cf01123a) (w 0x1cc402c8435004e 0x11dc2398119022a 0x221407b82ed0e4e 0x8c4115831516be)) (q (w 0x245445d85af1e02 0x16ec2df8ea896bf 0x24744428ea98cee 0x23d45af82a11bfa) (w 0x2c045cb4b5f913a 0x24743488915109e 0x23d433e82eb1d86 0x24725cbcb5f11ce))) (q (q (w 0x2e5c47a82a11d52 0x242c33c8ed6972f 0x213c3488b011d87 0x247448a8b5f11ce) (w 0x239c47a82eb1d6a 0x3b5c4274f0196be 0x9341278ef69e1f 0x10e456780ed0516)) (q (w 0x21aa77bc5bd0b7e 0x213c4988b331016 0x15e2788c8d7122a 0x24044bc85798cca) (w 0x3bdc7768f1092f3 0x221433a889d0a16 0xb5c11883189ddb 0x21ac0c085789e23)))))))))) (q (q (q (q (q (w 0xcc19d8a711202 0x339c06b844f066a 0x18cc318869519ca 0x22ec2de85b90b5e) (w 0x3c442bcceed109e 0x3bdc46b8f0f1216 0x24742858675113a 0x245447a8bb50542)) (q (w 0x2e5c4428b5f11ce 0x28e44854b5f9e02 0x24642de85bb0b52 0xcd44b94a398362) (w 0x1d437e8730972f 0x133c77386c49e03 0x36660ab8d989e1f 0x1b2c2974f13913a))) (q (q (w 0x1fca365cb5f1d4a 0xedc30a4b5f81a6 0x16bc0a483150efe 0x1842752c9151176) (w 0x8c472d83b70782 0xbd41778ea50642 0x245445d85af0d72 0x3a9636584f909f6)) (q (w 0x13d448e8677157d 0x1440278ab8957f 0x3a9c4854f1581ee 0x32ec37b835706b6) (w 0x22ec08780cb01ae 0x108c2a34ea7909e 0x3a9c4a084bf1e2f 0x13ec27c8e41073a)))) (q (q (q (w 0x3aa448e86e10d22 0x22ec2d781530f9e 0x245436584ed0c0e 0x514473842d0362) (w 0x1684763839c8f9f 0x32ec48083df0b86 0x3140878ea70372 0x1b2c42788bb0b5e)) (q (w 0x239c2168ebb122a 0x22ec2d78e329d4f 0x170c19a89789d77 0x7642508ec718da) (w 0x213c2de85b903ba 0x4820ecc9150d96 0x95c058c0b1055e 0xe7438a86f7176a))) (q (q (w 0x370c26c8f150056 0x2d7c58189731282 0x221407b8a9107be 0x1b2c45d85af1d4e) (w 0x48647381d9085a 0x1db475484fb1239 0x3c407a802b0dde 0x45408d84d9110a)) (q (w 0x2d7c4b989411272 0x22ec2d781d90242 0x21ac47388f50d96 0x24040b789fc8243) (w 0x268c0dc827d0582 0x76648a884f04b6 0x9544bcc72d0e45 0xa2c2f38059032a))))) (q (q (q (w 0xc3c6258975051e 0x16bc34882f31466 0xc5430a4b5f922a 0xf6c1ef83e5061e) (w 0x1ac41db86169d4f 0xc562e38313062a 0xb640ce8e0f0531 0x4543f9875501da)) (q (w 0x7645c380c501c2 0x766333884f04b6 0x24543658ed11d8d 0xf7c1f28afc8eab) (w 0x13b47798ebb1216 0x2ed416c800c9d77 0x393403a4ed18636 0x1e2439686ff05ae))) (q (w 0x3aec1c784ff0f0a 0x1d5476882ed05e2 0x45408c80271e2a 0x76444280f716be) (w 0x3bc436588bb0b5e 0x48444e886b11ae 0x12191ce 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(5,14563614787),(6,207993875794555023565875363844),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,80273342496796),(26,7674638256168252850309),(30,66800826099900788803485832),(42,544992186538844167),(64,32040223829836485148057604),(67,5476443726140886613743508215889926),(69,7674638264415596716168),(74,1031443076219535558),(77,572024229395554366),(86,1270064574820999191),(88,5719862362222146245051168197869587),(96,127008962683044),(109,1925297),(115,6174761020),(116,14228553877),(117,130857387475110),(142,129757741752484),(143,2150190453584733520903729460592644),(144,1058463567156346932),(148,8523710524),(155,7969876198701979140116),(161,391851654649405462),(174,9076883578782177681577),(175,16711852215),(176,15944260919304),(177,1031445275242807444),(178,1108020214481346726),(186,1315079681447600132),(187,1315106069726666756),(196,810742502202318980),(197,1026919682631049348),(201,1324087980348203014),(202,1324114368627269638),(211,819750800968704134),(212,90713736257586),(213,1035927981531652230),(216,2040043),(220,1031424932129874068),(229,1806001728584532012),(256,16108069005),(262,30239925592079),(264,990910679573176468),(270,1107986125795221654),(274,131957436235919),(291,90713736257556),(292,129201139884085),(300,15089697890763104739346),(314,1153061708514320560),(315,103366241058964),(320,1107989974220185750),(331,1071983720276615343),(332,104465886920854),(336,8523595838),(344,92919873962117),(348,119859586490514),(350,9076770979996205965462),(351,572017632124526614),(370,1548468),(372,136903761657952),(385,9408893424920318804130),(391,47833453936695),(394,4169432577355165458465),(401,80273342496835),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(412,382851053470777349),(414,1459212463857246212),(415,1459221259950268420),(426,1026937276964839556),(430,1468220762757849094),(431,1468229558850871302),(440,1035945575865442438),(456,1108016365720846543),(462,15053020595190753755202),(464,923326993851793540),(466,53330676514864),(467,932334193106534532),(469,18777597050402363529304283675741339692),(470,986377388634980484),(471,77682892853218186737672342),(472,119860593524899),(477,58830852235332),(489,1121517267924459668),(497,38387453479846891496267846),(499,968383332164452484),(500,1121523315238371524),(508,50581092057133),(539,14757800630218742456338),(546,981902380739747986),(552,454910297112158228),(560,990910679573102740),(564,34088551882774),(572,1148554810150936802),(575,999917878962077846),(578,140202229817479),(596,52232909922324),(601,1121527164602957921),(603,9445881507353825247377),(604,140203236540623),(605,9445881521099398504670),(608,123314344747336099095494722),(626,15034196180),(629,6510329885),(640,311992929939422362203222278210),(679,213861857525859),(681,15436906723),(685,4021845122763840700453),(698,129757741613220),(700,2843664915626458682858310962427131543027023890),(701,247607957346947703477347958790),(713,5704777749),(714,1013430876867526816),(715,105011884204135),(718,1040456870329131143),(720,57181383336013),(743,13429734148748914294828),(748,131957301805228),(749,130307430383788),(758,13503584177088541540430),(759,13503521126143398363182),(760,13503584177088541343790),(768,1080995317645164718),(769,1144046262788145326),(770,1144045712428351662),(773,4169464113549619372064),(783,636376444459064147031975338120),(787,59380138156092),(835,1153058410315129045),(837,139646432878613),(838,17181909208),(847,74357940935341590908985522),(848,139654822838458),(855,1148538315999994054),(858,1148550411433287887),(866,53332622876704),(869,1925214),(873,1153061708313116862),(874,1103494072113733764),(884,1751936540138848260),(885,436895898602283028),(886,1769950938648330244),(887,1787965337157812228),(888,127004800712758),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(894,3252489),(896,3350793),(897,69825498636355),(898,69826370846779),(899,3318031),(900,572010485097168925),(901,3318037),(902,3350805),(903,3186967),(904,3350807),(905,3318043),(906,3350811),(908,3219749),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(915,423386197419933718),(917,3350823),(918,1769972931565568044),(919,14646976032994075500562),(920,1783483730447679532),(921,14757656497436332810258),(922,1819512527466643500),(923,1842030525603495980),(927,14905230450026009223186),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(931,117268165960611931365933084),(935,14757962747159199006766),(937,3350847),(940,103908211294240),(941,3252549),(942,3318085),(945,3252551),(946,3318087),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,216060880781411),(952,222108194734179),(953,3252585),(954,144296838723706290810587421937615167987716),(955,1153061709118447799),(956,2990417),(958,3318109),(959,2150173130585465956269840052797468),(960,3318111),(965,1148554810352263394),(966,80273342496875),(968,92368775725188),(969,1026900988382969956),(970,954843394345042004),(971,80273342496832),(974,1143994578694602878),(981,1080944183911415920),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(987,657604719426961424),(992,69823657410009289765077124),(999,71032693901063564588228641),(1003,508960089911697440),(1010,1121499673590669445),(1021,140754200461495),(1023,7748474781954932375699),(1025,7674633757517434462344),(1027,572010485164728352),(1029,129204764352612),(1030,1008886589873487968),(1031,1144046262788145329),(1032,810728206269186100),(1033,1098994319703179412),(1035,572010485164728385),(1037,140204444623079),(1039,140754200305879),(1041,17181909207),(1043,125908511531156),(1046,436895897126084628),(1048,16711983319),(1050,8449599696438547857556),(1056,73752924623199417563578428),(1070,2150098844208105591415719610859524),(1082,1085493418707820751),(1083,1085493419378909320),(1095,1117012568181407864),(1107,8892362091552226476165),(1109,17614360195764928077464284904494039061),(1111,1040455772025577641),(1113,74357940741665914063470740),(1115,9408893443614701092999),(1118,468429892288651341),(1119,140204578349204),(1121,32989040254996),(1123,1116972980930379896),(1125,1098977825887781011),(1162,1925232),(1170,8855473083358559150134),(1171,51682885672982),(1172,59379802611780),(1173,69825297276990),(1174,123709488226454),(1175,46733271195701),(1176,46733271162933),(1177,1148536666665402575),(1178,46732801212438),(1179,130857387319462),(1180,47832447057940),(1181,572024230469492798),(1182,67624126308374),(1183,51682885394454),(1184,50583374045204),(1185,9408839395470833500310),(1186,1144045712428294318),(1187,9002984002601855647877),(1188,972894631594729605),(1189,32989040255005),(1190,495453140528439366),(1191,977380083239649332),(1192,119305065365568),(1193,12950091770787864870978),(1194,51682885673030),(1195,633902378027499746207540281506),(1196,136905372737752),(1197,65288635762665729982890036),(1198,54432134520902),(1199,140200014823574),(1200,140200014921878),(1201,1108012517094514854),(1202,801710008743493655),(1203,1040450275608510614),(1204,8523726942),(1205,9076811512942943682710),(1206,1121518367436087446),(1207,46733808074805),(1208,9003024536647971258573),(1209,47834460618772),(1210,8523726910),(1211,140200014946454),(1212,1328620168083259436),(1213,15101255815),(1214,572024229194113079),(1215,69825297129527),(1216,1148541614467235975),(1217,8412724170455587283040),(1218,135802303979668),(1219,30240126828564),(1220,105007722922016),(1221,136905774579798),(1222,136905573990583),(1223,262470492037476332793191841836),(1224,9408924976506190790818),(1225,968374537145360519),(1226,88255422209552704338296836),(1227,1098995419684708499),(1228,1148522370866495638),(1229,896309245586243719),(1230,32989308690468),(1231,572019281996005438),(1232,1108020210789826710),(1233,1098981675453816980),(1234,118761014739080),(1235,1053947328648847525),(1236,1108004270019068039),(1237,1071983718196240553),(1238,11342733448),(1239,69825498669118),(1240,116010759012502),(1241,1148518522240155798),(1242,46733808001044),(1243,1148554810553540824),(1244,9445881507353825247392),(1245,127005405552775),(1246,1121500773102297223),(1247,9445818464105330745541),(1248,1085462629294833800),(1249,9445881518900643610814),(1250,572024229798355023),(1251,968374537145335958),(1252,69825498357789),(1253,62129185718332),(1254,74357940935342691024781490),(1255,136903694917815),(1256,9224227824150620070042),(1257,129757741613093),(1258,14832607354),(1259,8523579452),(1260,571992890495352870),(1261,6174507059),(1262,4169432590551452655684),(1263,136904701550773),(1264,125909249728676),(1265,16712122581),(1266,45633759518740),(1267,16711999701),(1268,13540387581146570522690),(1269,2271904730338006202848682145497134),(1270,1058464114294644791),(1271,144296839291692997547935750815164783443972),(1272,1085494515534733448),(1273,73753330487615982296203460),(1274,1080994216388403336),(1275,72544183284552820330168453),(1276,32989040255012),(1277,262473514794756239832709087236),(1278,508963939275997220),(1279,1121496924677243028),(1280,572010484829143110),(1281,11953832471272177942564),(1282,571992890495336480),(1283,34088551882790),(1284,125908847091925),(1285,609140252437304072374580330644),(1286,75566866777478066511241399),(1287,1099008066820259909),(1288,631420149206578397316054794390),(1289,8523710556),(1290,436895898602479645),(1291,140754200477877),(1292,140754200461543),(1293,74357940935341591244529842),(1294,53332622934081),(1295,1080989267109191734),(1296,1153054011731607725),(1297,77380144857956366622785709),(1298,1153058410315284693),(1299,140754200477909),(1300,1148555905367113890),(1301,77380144857965164662227148),(1302,35737685065760),(1303,51682885550135),(1304,572010484829044791),(1305,67077793128493),(1306,4686022496003333521457),(1307,1144051209113419860),(1308,129207045595241),(1309,1121526064957112516),(1310,12080291861),(1311,8302025743299115614368),(1312,140754200477925),(1313,15905800284),(1314,9003042556540749824092),(1315,46733606707253),(1316,1144014369366646837),(1317,67076383842357),(1318,9999482902),(1319,59379802611732),(1320,59380138156052),(1321,508960090381090833),(1322,62128917282833),(1323,1819482839713095684),(1324,105007051751446),(1325,414377898519330836),(1326,1085498366040080493),(1327,10133700628),(1328,67076383940677),(1329,6107603012),(1330,77077654900915705845399702),(1331,50583239802944),(1332,81919790981188),(1333,1098981675453816996),(1334,4949487369053198098334472266375318),(1335,8634116660276118233255),(1336,46732935602212),(1337,67077793423452),(1338,67623992074260),(1339,50583239663669),(1340,98967321542741),(1341,7248511027),(1342,554002134774620228),(1343,6174695484),(1344,50583239688252),(1345,131948912222229),(1346,8855473082259450224692),(1347,1098977826827509908),(1348,1643872141999194156),(1349,108307600261140),(1350,794657),(1351,69825297104947),(1352,47834259308599),(1353,75566940623001154357485715),(1354,436900846605959197),(1355,53332622934045),(1356,53332622876701),(1357,50583374045237),(1358,53332153114677),(1359,609126650398519927660924878935),(1360,69826572492892),(1361,47834460635191),(1362,100061262823445),(1363,122602056810528),(1364,100059920703542),(1365,9408965512754617868478),(1366,1148553160883396798),(1367,2576168110887181895000463889670188),(1368,30240126844950),(1369,50581561843732),(1370,9002984002601855197205),(1371,136905574113496),(1372,391851654179504150),(1373,1031448573777313925),(1374,47833453879334),(1375,1058446524256346199),(1376,29139205685253),(1377,11275083869),(1378,1144031964371361887),(1379,75566940623001156706558099),(1380,1148553160883421371),(1381,46732801359901),(1382,67076719550524),(1383,9076811516241478590614),(1384,67077793030189),(1385,83018967040070),(1386,4169256928723025002513),(1387,4295467061),(1388,508942496047562769),(1389,136905708208309),(1390,810701263603138593),(1391,12080128061),(1392,1098983324587016340),(1393,1108020211259728038),(1394,53332018733109),(1395,123151745523797),(1396,139646433206357),(1397,391848905400360980),(1398,67075914039325),(1399,123151745196053),(1400,67075913981981),(1401,9002984003701568995476),(1402,4362469405),(1403,47834460299284),(1404,47834460495901),(1405,16711868629),(1406,4058752127208035762198),(1407,5839167517),(1408,572024230469492830),(1409,46734747344916),(1410,9187519006128649724039),(1411,9187582035080807628852),(1412,631419243840446821342454792354),(1413,74357239914028594649227462),(1414,9076811514592278274246),(1415,9076770979995400183955),(1416,972895730301067411),(1417,1153061708313141311),(1418,9003074083391569952837),(1419,495453140528439334),(1420,136905708437729),(1421,69824693108765),(1422,1107994922022486151),(1423,99515734925349),(1424,633893310382804295846721093836),(1425,1144046262788087982),(1426,314470321470415540720478142508),(1427,3837386685925653004295),(1428,46733271146532),(1429,1108016365720871127),(1430,69521019978091384634785926),(1431,572019281996062758),(1432,554003234286264390),(1433,67077793423420),(1434,9076870067985174544455),(1435,136905708314840),(1436,136904701681880),(1437,1108012517093335079),(1438,103366240837765),(1439,1108012517093662791),(1440,8855473099851636269140),(1441,1108012517093875847),(1442,124807187701924),(1443,124806717800596),(1444,1153054011731746992),(1445,1148548762367180966),(1446,9408852906269715513494),(1447,127008761372838),(1448,1153054011597529264),(1449,12685009068),(1450,59379332644893),(1451,1031423832416747653),(1452,1108016912255041711),(1453,1040435979809628310),(1454,9408852906269715611798),(1455,8670541719629283647510),(1456,1107986125593821247),(1457,77077654900917355112841366),(1458,544992186539229222),(1459,1071978770998018193),(1460,1085491219751551112),(1461,14228299911),(1462,74357424264358147099312296),(1463,1099010815599329485),(1464,46734747541533),(1465,17181909217),(1466,8892371098751481217159),(1467,633902378211998707192077582498),(1468,126450682830909),(1469,77380661402821421431185430),(1470,633902378211967181993612247202),(1471,140754199961781),(1472,16712081633),(1473,136905574113505),(1474,508967237945434150),(1475,959366238378991749),(1476,8855464075059792781364),(1477,9372026978707803414633),(1478,8855464076159304409142),(1479,8855464092651978825812),(1480,1080990362527146085),(1481,9408924968811891458255),(1482,1148550411634237606),(1483,108307734503444),(1484,9408924972111030050985),(1485,1098981675319574661),(1486,1747442840008957956),(1487,486445941139406884),(1488,262468981064678267941168398340),(1489,53332018757661),(1490,4464575992130506637319),(1491,382843355748802580),(1492,1787965339640979460),(1493,123314603042287727034376258),(1494,62129588469808),(1495,1040450275138723976),(1496,490942942623146004),(1497,34088551628819),(1498,4161200147),(1499,436884902144081949),(1500,572010485097603104),(1501,1085491219550224520),(1502,4501496501875354673202),(1503,5172611207365368985342241506926754),(1504,1823994134915096582),(1505,572019282063188035),(1506,572019281996062790),(1507,119860593524800),(1508,69822679752751),(1509,33853944789819434383802372),(1510,1144034165945630846),(1511,508960090381459488),(1512,76775201828339497806086180),(1513,4169450606599095320655),(1514,4685981960860727042128),(1515,544997684097597508),(1516,125351909720131),(1517,53332018855968),(1518,876604),(1519,69826572492860),(1520,8412670130559130435644),(1521,4169432590551452655652),(1522,38085074315869460290191404),(1523,876636),(1524,262472003711304727738079264828),(1525,549493036112371767),(1526,6174507067),(1527,6174498845),(1528,9408965508355497582782),(1529,1117010915222388856),(1530,69827176046639),(1531,6174711875),(1532,9999482888),(1533,1040424433662099591),(1534,277330608654923736974124138512),(1535,127008492937429),(1536,3099395315889445421062),(1537,1108007568553975958),(1538,58830852235300),(1539,1040435979809603750),(1540,262462330902642123870004674578),(1541,30239858483222),(1542,50581897322528),(1543,57181383303245),(1544,6174548027),(1545,5704917069),(1546,122609975935040),(1547,135802303979684),(1548,468430992873758767),(1549,544994935452770340),(1550,262473817100029646078455365636),(1551,3837386691975785865248),(1552,9445881516150924902576),(1553,486445941273698372),(1554,468429892825489444),(1555,8523702366),(1556,69825297129531),(1557,2150158273189152981948456065581074),(1558,1148550411634622679),(1559,1085476375001964680),(1560,572024229395554336),(1561,57181383041069),(1562,69823350923296),(1563,486445941139210300),(1564,108312969494662),(1565,1026940575633997924),(1566,77078245489489180878422206),(1567,9445881516150522241214),(1568,127008023158934),(1569,9076766462650871070886),(1570,972895727079120967),(1571,972895730300346391),(1572,136348636741648),(1573,69826572509246),(1574,73752740119740881854677140),(1575,70730204196258027511496836),(1576,8486529173794392449040),(1577,2271899778577775274351287710793772),(1578,15053047628335000698926),(1579,8892398111549998530696),(1580,166075409194554278433489542603624016920582),(1581,9408947495606859612326),(1582,571992890025566240),(1583,9076883578784056795311),(1584,981902380337037398),(1585,9408924972110560551062),(1586,136347495702621),(1587,9408947493957323702462),(1588,972895731106373767),(1589,21103644601263457654040081686669410348),(1590,50583642480708),(1591,1040450275608494216),(1592,1117025213370474616),(1593,15034196175),(1594,4501478487477516410962),(1595,9408947495606859612358),(1596,544996034964398118),(1597,1130538762374013094),(1598,9408961006405741690977),(1599,633902378211998707191070949538),(1600,67076719386653),(1601,122408425186410819356295234),(1602,136905574113495),(1603,1031448024491663570),(1604,140202162446514),(1605,436899746557460497),(1606,436895898266763281),(1607,53332622442525),(1608,134153036538019),(1609,1121523315238346888),(1610,74357461301979076122427542),(1611,959366236432547868),(1612,1080983771162443888),(1613,7859209291242790887558),(1614,118211795656837),(1615,972891882479747205),(1616,7248511067),(1617,62126769414176),(1618,1040453574210543639),(1619,55531511914501),(1620,8412688191692588777604),(1621,74357461319984127709347974),(1622,118761216065669),(1623,8412688191693260423366),(1624,73752444949314404689027219),(1625,12684460124),(1626,633902378359595187678180262094),(1627,571992890830938160),(1628,999917878961954951),(1629,47834460635158),(1630,140202162446517),(1631,8818579613909079687364),(1632,9445881521099734130863),(1633,1148554810553671896),(1634,1121520016703504567),(1635,67077457584181),(1636,5704925213),(1637,31435871794158843363450912),(1638,2271899776764091374508365482336317),(1639,1031443076219043987),(1640,42374132435165730489470671170989007010),(1641,468429893160902701),(1642,1099005318040944804),(1643,1468220762757849127),(1644,981902380739747991),(1645,17181909205),(1646,6778691661),(1647,55531511849020),(1648,53332488609824),(1649,792726454291169289),(1650,463906499438460975),(1651,17614360195764928077450771906454241284),(1652,468430992672694351),(1653,292766964148076561),(1654,15905554492),(1655,436900846606229533),(1656,69826572509278),(1657,1035950524204638342),(1658,9187451443338951557268),(1659,572019281996062768),(1660,4169432590549506334773),(1661,125907236061293),(1662,9445818459157528420528),(1663,508962289404616757),(1664,1080989266169765993),(1665,140204444623064),(1666,4169450606599229276177),(1667,4685945928214611927122),(1668,9003042540049216602260),(1669,108864805601361),(1670,30225949706249592599789572),(1671,1080990365681393769),(1672,9003096601389706944685),(1673,1099008066954502308),(1674,1148554810687914225),(1675,1121526065091354820),(1676,8302025743848535875744),(1677,959366237707739270),(1678,50583239802933),(1679,1108005919353659542),(1680,136905708437719),(1681,633902377769191259588846256290),(1682,9224493560170953719986),(1683,69824693051421),(1684,508966138433806372),(1685,53332421566496),(1686,9445818456959444779168),(1687,9445818456959444770976),(1688,15053034108739421585474),(1689,5839020087),(1690,125352446664771),(1691,5704802357),(1692,9076798003793396162710),(1693,75566940623003906559590578),(1694,1116972981131706488),(1695,69825565704242),(1696,9003002018649834406021),(1697,9187469459386929922181),(1698,14227628085),(1699,69824693149725),(1700,53332488618013),(1701,6510256195),(1702,9002898420463094104198),(1703,53329870954518),(1704,53330676203540),(1705,8449559153044570308740),(1706,118207633948726),(1707,549493036112338997),(1708,1085491219751534728),(1709,123153825849411),(1710,51682885673015),(1711,9445881516150320775343),(1712,382841706011574301),(1713,1148548762367180998),(1714,5839044627),(1715,9445818456959444811991),(1716,382841706145816605),(1717,130857387614374),(1718,549711876332749477534313398420),(1719,1040432130579267720),(1720,1031443076219551892),(1721,544997684567384131),(1722,8302034753247350751377),(1723,8302034753247350358161),(1724,571992890830938144),(1725,436896996301971476),(1726,8523368657784919343254),(1727,136904567357623),(1728,571992890495352854),(1729,9076770979996205637767),(1730,1153061708514320574),(1731,30240126771220),(1732,3691421725),(1733,571992890495377430),(1734,69825162911797),(1735,4464621033075656900678),(1736,3557179421),(1737,35737819324445),(1738,9002984002601856114836),(1739,572004985794388021),(1740,53330676531253),(1741,1076417492459208774),(1742,9076798002144061571207),(1743,1121518367436087431),(1744,8707894634869595381927),(1745,16712106199),(1746,75264266387692935362035880),(1747,1121530463808921815),(1748,69826370871355),(1749,1153058410315161816),(1750,9445746396616225063119),(1751,572019281995767863),(1752,1099008066820260053),(1753,9445818464105330450577),(1754,572010484829003831),(1755,572019281996030039),(1756,35737349390365),(1757,972894631460708550),(1758,1035953266741813315),(1759,9445881516150320914622),(1760,604180029024783603212443861124),(1761,47832446959624),(1762,35738289143837),(1763,4362584093),(1764,81919455436868),(1765,292766964349378577),(1766,1031445275444158612),(1767,77380661308244735987212496),(1768,35737685082148),(1769,131957301805245),(1770,136903694934197),(1771,16711868597),(1772,9445818456959444811989),(1773,13503584177088541343783),(1774,1148555359906676919),(1775,1040432131183288470),(1776,1315079681447600149),(1777,98410317651988),(1778,136905708314849),(1779,1031423832416878740),(1780,1031424932129833108),(1781,810740302977540228),(1782,98410653196324),(1783,1148550411634393254),(1784,2576128490155799620174094440783916),(1785,73753182891143742128226472),(1786,88859885128367218314625030),(1787,1040457421293019305),(1788,53332018757692),(1789,1053966022494265479),(1790,51682885484599),(1791,20272877106370138091793196425368715270),(1792,67076383744045),(1793,391858251249369095),(1794,572010484829167638),(1795,815248301188522150),(1796,3099395315890183536646),(1797,51682885648403),(1798,140204444647649),(1799,105007723020320),(1800,14832099388),(1801,35738288914461),(1802,1148554810553540823),(1803,9194176532),(1804,75320908816404),(1805,815244452427899013),(1806,35736074240020),(1807,508963939276259364),(1808,100617059352726),(1809,140754200305877),(1810,69826371133527),(1811,17114800341),(1812,15089936610131060293671),(1813,572010484829167671),(1814,53332153114644),(1815,110016751094943378976505900),(1816,1107989974220185766),(1817,311992929976338370547801489474),(1818,76771438557433324471173196),(1819,73752592523266994566897812),(1820,604181237950603219490953248902),(1821,1010191111727405922576937549890),(1822,17614299395585093018868970260237697028),(1823,47832447107091),(1824,67075914219597),(1825,59380137951261),(1826,62129320009764),(1827,77078245480481981489201327),(1828,1103508914581086358),(1829,67076383842349),(1830,35738154803217),(1831,999917878961578119),(1832,1040455223477985427),(1833,1040455223679320279),(1834,69826371084375),(1835,572017629976780822),(1836,30830486412040401280090116),(1837,2576128491667288936085707345477676),(1838,1022438075987951764),(1839,53332622811168),(1840,1121530462130192438),(1841,30830043577577798159613956),(1842,8486529194685113376822),(1843,7896165820435117408342),(1844,262463237744553761983627837444),(1845,1747451633954234372),(1846,152464114477142015958780054190553332850734),(1847,9076870067985376010409),(1848,628946386445504106124769886382),(1849,1085498366040055973),(1850,2435051291319650533380),(1851,1153058410180100150),(1852,32038674285319895036256262),(1853,136905573982391),(1854,136905774579814),(1855,1008926177124515936),(1856,262470492037476332790507159556),(1857,53332622712861),(1858,572013781216305199),(1859,999917878961954963),(1860,121501739794500),(1861,96768366002309),(1862,14227513365),(1863,4686022496006420889679),(1864,2150150839503402592754188985565204),(1865,1040455773166313607),(1866,119687567288493311217205314),(1867,13503521126143398363185),(1868,616564868735153834017265303702),(1869,46733271146525),(1870,5172633493308538258687149508755618),(1871,8117540287063663362181),(1872,8117526774614708363397),(1873,47832917008437),(1874,39048648499722113351209279037268025404),(1875,279805884455079153093212299297),(1876,140203504967863),(1877,1071983720276615337),(1878,53332018872340),(1879,15772459221),(1880,69825498636350),(1881,15771082805),(1882,1148547112696996030),(1883,130857387212871),(1884,74357940975856943178858630),(1885,2620509080422187663877700851187878330662051862),(1886,262474119257666047147430658054),(1887,15772475607),(1888,2576168108166508387948204992708652),(1889,129207046053990),(1890,2292182188181057955849465059819566),(1891,7248535643),(1892,4685972946511357853718),(1893,8449599694789077630998),(1894,53332488618001),(1895,1058464124227739829),(1897,9445881521099197178046),(1898,51682885427238),(1899,135255702692009),(1900,549493036447842323),(1901,423386199232012307),(1902,121502545084448),(1903,103912372346909),(1904,594279228904221104729859915912),(1905,7342691439533838475398),(1906,2150170653798360943369593620054020),(1907,423388948346871841),(1908,35738289086512),(1909,572008833883758630),(1910,77077691983575379249938494),(1911,123314603042287727302688800),(1913,8671010168207565119543),(1914,1842020080779714564),(1915,609137532022344205212752265271),(1916,15771344981),(1917,9076622340864583655447),(1918,9408924975959790854352),(1919,7248240693),(1920,262460819450183652363227676676),(1921,53330676531248),(1922,32038674276312695781498884),(1923,7248502869),(1924,9076811512942943682758),(1925,2150158270771006118243477641109550),(1926,1652879341253935148),(1927,53332622893141),(1928,62126769553453),(1929,129199126331445),(1930,47832446869511),(1931,9445746397716004733073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720984,get4 s2720984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c35585c70efd 0x247434884fb09f2 0x22ec2d787cf1d52 0x245447388f50d96) (w 0x76609082d30292 0x3aec0c886931bfd 0x3bcc18a80c91216 0x2d7c75388c3051a)) (q (w 0x221412780f71d46 0x22ec2d782d303b2 0x245447386cb09da 0xedc30841d98242) (w 0x227218ac5c70d52 0x3a944eb41d983b2 0x247433b86d68dff 0x3a4417580d90dfe))) (q (q (w 0xb4c190831b0456 0x22ec2d785bb0b7e 0x245447386cb09da 0x1bfe44e81d90242) (w 0x227416981a90369 0xa3408c818d00de 0x1bfc442824f01ee 0x36c473812103b2)) (q (w 0x165c48540db909e 0x3aa46ef8281123a 0x245412d867d0212 0x15e446b4121909e) (w 0x312c48e86751dee 0x3c445da8ebf1216 0x13b4090888513da 0x36c47a89150d96)))) (q (q (q (w 0x6a676f87f28243 0x1aa2090c1211139 0x199448085c31df2 0x264c46b81a91d72) (w 0x245412d8ecf0cfa 0x18420d4c84f0d22 0x42456741d98b86 0x165e4bc81948af3)) (q (w 0x240425f80c51069 0x245459986ad04de 0x21ac57887f28dff 0x263a3aac6910242) (w 0x19f42bc47cf862a 0x23d436584ed0af3 0x3acc37f47f391ae 0x10e43f98885049e))) (q (q (w 0x1a443aa88d70912 0x48443580db11ea 0x43c49e8eec8dff 0xc6c75488851186) (w 0x3ad4175889d05a6 0x48443586ff123a 0x227206dc8f501b6 0x1b2c27a88e713da)) (q (w 0x4846258ec28243 0x13d447381a9110a 0x245406d86cb109e 0x6a637386d28243) (w 0xbac0d446ff923a 0x148c27686070b76 0x6c4090891d122a 0x1f3a0d4c6cb01b6))))) (q (q (q (q (w 0x22742c3818f1466 0x9540c68b091216 0x24f4145828f06ae 0x221407b81a9061e) (w 0x74c27984ef157e 0x16f42d781dd1056 0x245406d86cb1176 0x1b320d4c121123a)) (q (w 0x6a447386750dce 0x16ec2df8121123a 0x148c36584ed0c0e 0x4860d8891501b6) (w 0x6a617a82ef0e69 0x16ec17582490dfd 0x148c36584ed0c0e 0x21ac0d8891501b6))) (q (q (w 0x4844358f130242 0x18f450740db81b6 0x235c06c8ed712e6 0x21ac51c8eaf11ce) (w 0x16ac48589011016 0x16f42dc80db0b52 0x6c448c8915109e 0x486598893a81b7)) (q (w 0x15d20d8c42d1c81 0x63414741d386ee 0x926317858a83bb 0x263a2d7c4c3131d) (w 0x134c64545b989de 0x16f60c88b268b77 0x16fe10582130b15 0x2852365c3fd0709)))) (q (q (q (w 0x50237fcd610c72 0xf6c30a406780ce 0xd6c23a475587ca 0x1fce77a86f70f9f) (w 0x1cfc15682a90631 0x1d7c19f8e3a9017 0x20d6252863a9057 0x11c4427c3e112d1)) (q (w 0x54c03a486b89f6 0x227636e8854910b 0x1b4a45dcaf70fb5 0x39a46bc30b0dba) (w 0x173435540e7898e 0x23d606987da91cf 0xbc408f48bb9176 0x242e156873e9203))) (q (q (w 0x2c2260cef50981 0x1d45da8257028e 0xe7438a87010dee 0x12a41de833b1e2a) (w 0x113422789391b86 0x249c2168a9107be 0x1a5471740b181ee 0x1a5435549158f3e)) (q (w 0x247617986bc9233 0x34324bcc3bd1a19 0xac4fd49ed8056 0x283e23a811707be) (w 0x113c1de89270952 0xa3a50ac42d089a 0xbcc72b8a398b0e 0x1bb472c878509fe)))))) (q (q (q (q (q (w 0x61c3c84abf87be 0x2c9e3198e409613 0x9ca598c96110e1 0x4bc1394b5f8d4e) (w 0x322e37a873e825f 0x13ec34881b10739 0x55c2994d6189f2 0xb3c0b882729bff)) (q (w 0x45402888849c5f 0x1c0477a8475022e 0x94c2a68d3e910b 0x45c02886f706be) (w 0x1db477a876308ea 0x11341de84fb073a 0x364227833b0952 0xb5c4734d3f885a))) (q (q (w 0x38ee210838291cf 0x167a748c2c71231 0x16d431d4ea5834a 0x1a5c1ce4ea78b6e) (w 0x242c1f087689d53 0x309c3198a8f0d76 0x1a6415386be9d5f 0x17cc2a88d629d67)) (q (w 0x1d5c1ac854e9d6b 0x1a9431d833f13f6 0x19dc151454f877a 0x36c40483029d73) (w 0x1364263876c9d77 0x2676165899c9d7f 0x25e62268979089d 0x3b4a01fc03f1bd5)))) (q (q (q (w 0x154462d4deb8be6 0x1d7438e4ec38ce6 0x3e45d94ecf867e 0x3b462a885709767) (w 0x27da0efc0db03bd 0x36c53649f781b6 0x282e06d8a0a94db 0x27ca30fc0db0c3d)) (q (w 0x36c51549f381b6 0x255e06d89569457 0xc0a4d3c0db134d 0x36c5be430381b6) (w 0x2d8e06d8b6296fb 0x52532c0db14c9 0x36c00d401581b6 0x7e06d801e8037))) (q (q (w 0x2efa45bc0db116d 0x36c6684bbf81b6 0x313e06d8c4e99a3 0x3692691c0db1a45) (w 0x36c6fd4da581b6 0x3a6606d8e989bf7 0x29ba74ec0db1d39 0x36c5084a6f81b6)) (q (w 0xa16142863a81b7 0x20dc4178ec31049 0x2faa508c1691042 0x544084beb8d2a) (w 0x3b7e08282989daf 0x1cd2776c3df1c65 0x2c7c3584ef185e2 0x9645de4b1f973e))))) (q (q (q (q (w 0x1a8c5de4ef39426 0x1d1e37987468d47 0x2ef600a801f0f61 0x3bde20b840d1799) (w 0x5400f801b0f65 0x3c4e03d83849df3 0x38cc1ef83e51299 0x10b42258bf7066e)) (q (w 0x3c6e1858c069e33 0x64a78ec42d14cd 0x1bd46458729038a 0x15344a6858b06b6) (w 0x83c5d28c8a8327 0x1eb40c985f1038a 0x329c22680a90fe6 0x17c62a6842d0c76))) (q (q (w 0x64e2a681930c75 0x38b25d2c0d30ff1 0x34744384f1f947a 0x2c7e2e18b1e9e43) (w 0x2f4a791c24f1c05 0x170c7638e3307b6 0x3c9606987ea97a7 0x3c9e00f801b1dad)) (q (w 0x3ca60be85d30ae5 0x5ac0b38de71041 0x5f42e985749bcf 0x2d1c16088409e57) (w 0x3cb6332884184ee 0x210622583351081 0x36a796c1811e59 0xe4c27f40db8616)))) (q (q (q (w 0x7c3c84f2f871e 0x1ec1c44f31802a 0x33066608b7c9e67 0x77a6afc30d1abd) (w 0x264436b4f35861a 0x215a79bc65304ba 0x32c3f94f3981b2 0x302a79dc42d10ce)) (q (w 0x2ecc18f86ef01f6 0x303439a4f3d85e2 0x3cf679e8f3f9822 0x5da7a0c5cd0d61) (w 0x81c18d4f438ac6 0x1ac27a2cf3f0642 0x3d2642b8f4785a6 0x6c435883131279))) (q (q (w 0x1bdc0288474927b 0x55c0658ef50232 0x3cb443f4f4b885a 0x112c1df893c9e5b) (w 0x18cc136493d885a 0x3d2c1da839c9e9b 0x112c0188bf71bfe 0x13cc2778941085a)) (q (w 0x147194f4b9e3a 0x3d4655289409e9f 0x3d2c7a783df1522 0x255c4404f4f885a) (w 0x287c58f85f10dba 0x99c002887d1e5a 0x59c216844b066a 0xb0413b81790302))))))) (q (q (q (q (q (q (w 0x22ec4a080c50d5a 0x31644808e5892af 0x11d47258c111e2a 0x47c72c4901885a) (w 0x464189828f00b2 0x11d4065811f9202 0x1ab4725895701ee 0x3d2c78e84ed1d8e)) (q (w 0x10b42258031000a 0x3d3c25583971282 0x1e1c3c08f3c9203 0xc407b84ff127a) (w 0x10b42258393071e 0x3140028f2d071f 0x10b42258337066a 0x1e041c7883a8f03))) (q (q (w 0x392c08f4781800a 0xf7c71984ab01ce 0x47e0658a9101ee 0x3c743c089011116) (w 0x112c01880051e96 0x2a423c0c941085a 0x15d443f478787be 0x18cc136816f0ac6)) (q (w 0x3d2416985c10d5a 0x1e04225833510ae 0x47a480c42d1e3a 0x10b4226844b0062) (w 0x147a589011e3a 0xefc1c78f48823f 0x11340028f4b023e 0x10b478e87810896)))) (q (q (q (w 0x15ec0f18318823f 0x16140ca438f84da 0x3c644b089108f03 0x3bd46ef875f067e) (w 0x38cc1ef847501da 0x112c0188bf71e96 0x47c12d8941085a 0x177430889029203)) (q (w 0x5e46918e9d0dba 0x1a3c33b82c104ee 0x379c48388ef0d62 0xcdc1da83bf0362) (w 0x13b445d81b91202 0x112c4a080c51e96 0x240608f825b085a 0x85249ec2d90fb5))) (q (q (w 0x14c08c8313062e 0x11d42f6805900a2 0x1cbc07a87a90e62 0x17c42ac863b1916) (w 0x30445fb80c5163e 0x99c216844b0062 0x25040658e4b0d5a 0x41407f879280a7)) (q (w 0x5fc029890712c2 0x199413b82831176 0x31435682c104f6 0x12ac763825b1282) (w 0x3c7408f8901072e 0x17b606c886280a7 0xc2c0cf8b950545 0x2534076886d10ce))))) (q (q (q (q (w 0xf6c1f2847503b2 0xcdc06c8e3307be 0x25042258bf71e96 0x14c79086771176) (w 0x34320ecc11f085a 0x38cc1ef847501ea 0xc45fb8f4b0196 0x7644a0842d0896)) (q (w 0x24063c78f2e8f53 0x255e1ab8df71e76 0x255c23a8ef51201 0x1ea41df8f4710ca) (w 0x2fdc08f8f4b03b2 0x2504216844b0062 0x76645d80531e3a 0x17c42108bbf10cd))) (q (q (w 0xa0c2768bd310da 0x3c8445d8bf7023e 0xe5c7a585ed085a 0x200476385c10726) (w 0x25040ec84ab01b2 0x3cec41544ab80a6 0x219421683571bee 0x11d477a882a8be3)) (q (w 0xe4c06c84ab0be2 0x47c45d81d9072e 0x10b4225803117ee 0x1ab2029c0531282) (w 0x3b3c0bb411f9e9a 0x12ae0a987b483b3 0x17c60b5816704f9 0x34223d4c54d0ad1)))) (q (q (q (w 0x364436482b8302 0x255e06c88649203 0xc36339830d1c8d 0x14a37fc6ff0fbd) (w 0x2a443ef4b95899e 0x12842168e3307be 0x2f4e02984d9000a 0x2f4a684c2c7131d)) (q (w 0x2f4e5ca805309b6 0xc6a6f3c2450379 0x170c2b64e47858e 0x3b3e0c08cd49c97) (w 0x3b465d4f198cca 0x1f8c719896107be 0x136c26c825b0942 0x2e565e98b9500a6))) (q (q (w 0x14c5e9c4db0fb9 0x1c408c4b95972a 0x8f412181de9e5f 0x14c2678ae69e77) (w 0x2c407b8a149e7b 0x158c0f58e6a8163 0x18cc01986ab0dd2 0x3c44b7826f04e6)) (q (w 0x32ec7a4c0d901ea 0x38cc1ef87e105a6 0x3cf42918b950942 0x2e5469b805309b2) (w 0x22625cac05309b6 0x1e0431d4f3d9bee 0x19940c08a6a8f03 0xc1c18081de9e97)))))) (q (q (q (q (q (w 0x2e5457480529e9f 0x2ba6076892680a7 0x1b2a5cac0531e1d 0x1b2e08d853100de) (w 0x5400f801b0041 0x3d4e26d87e09e1f 0x25dc43e4f1d9e3a 0x26cc4024f5581da)) (q (w 0x221a7abc16b02d2 0x1b744bb8f2d163e 0xcd44a080c51176 0x3b47aa842d0896) (w 0x5e45be4f2d924e 0xb04289898504ee 0x3b9c79f8f450406 0x15c37a80c51176))) (q (q (w 0x10b4225803108e2 0x3d5c4a080a717ee 0xc72101c92701da 0x3cb4101431d9832) (w 0x249c5ca8f551e3a 0x25dc3ef420380a6 0x80c26d892701da 0x18bc0d8420380a6)) (q (w 0xd6463c858b1c7a 0x204443385dd0046 0x6340ce819f0dae 0x98c289895f0616) (w 0x3c459884710ca6 0x19dc49380ed01ea 0x80c42d886310ae 0x22ec5ca8053085a)))) (q (q (q (w 0x25de26d87de8407 0x35741014b959ea2 0x1bbc75f420380a6 0x30661698f4897ef) (w 0x1faa773c03312f1 0x5c41364f2d95f2 0x157431d4f3f859e 0x3d1613782710d4a)) (q (w 0x9c47a280330a9d 0x25922a7c32704de 0x1134263854f049a 0x10b40298927089e) (w 0x10b4238820301b2 0x34dc60c454f80a6 0x80c2a78053124e 0x153e00d8f308407))) (q (q (w 0x1fe25dec01b1779 0x2dc43fc4f3195fe 0x3d2610188a29e8b 0x132408d802b13dd) (w 0x11341de87f90292 0x377c4888ba5089e 0x2154216887104b6 0x80c6ae888b1192)) (q (w 0x14c49380f501da 0x14c4938c191e92 0x14e7a482031192 0xc7a101c25b1bbd) (w 0x22ba264c2f10456 0x6524f7cddf0cae 0x38fc5d98c198416 0x3bd41ec839c9e93))))) (q (q (q (q (w 0x35c2988bb91cbe 0x3d4619384f5021e 0x301a7aac8af0f65 0x3bd46b04f59833e) (w 0x3b7e0ce8ede9eb7 0xa3435b82f90f01 0x160c3b847818516 0x246415686a30c76)) (q (w 0xab634886bb1d66 0x1f72351cf3b0379 0x1d941af491995ee 0x1647aec1950e52) (w 0x395c1478587041e 0xbcc27d842d08ea 0x83c7ae4f5f80a6 0x1b0477583e10b0e))) (q (q (w 0x10b4238805705e6 0x2032775c053124e 0x22127aec0ff020a 0x221621684490676) (w 0x3d8606580d70ded 0x13e44a08885141d 0x10b423a83271ac2 0x221602986910362)) (q (w 0x11244fd8c111de5 0x13e444280cb01ae 0x11d41938d6109f6 0x1a4478e81b1085a) (w 0x2a439f4ef380a6 0x304450985590c76 0x1a44018844913f6 0xccc7aa45598ed2)))) (q (q (q (w 0x2d1c45787ee9eab 0x35c3f98f5502fe 0x156422584db0196 0xc9c27d84f9085a) (w 0x3bcc2274f6386ae 0x358445d8f631de7 0x6c42168475064e 0x3fc02986911e3a)) (q (w 0x1fba7b1cb95020a 0x112c26d8f6106b6 0x13ec27c842d0ab2 0xc9c6b086910362) (w 0x22ec10180531e3a 0x3d8c21684751de6 0x37d44404ef3972a 0x6042bb854b0aa2))) (q (q (w 0xcd419d887f0cca 0x3d6c3958f61089e 0x11bc029842d1ac2 0x22ec7b1c0f5000a) (w 0x1f8c7ad4f659de6 0x3bcc0298aff01ae 0xcec0dc87ec9ecf 0x113c57b83251eb6)) (q (w 0x3bcc029842d1ece 0x3d7a779c8bb1eca 0x3bcc78e8f5b81ee 0x10b4442844e9de7) (w 0x3d7e19d87ec910b 0x3d2c1608cfb0d55 0x3d8c77a8f5f0302 0xcd43488af7110a)))))))) (q (q (q (q (q (q (q (w 0x13e44a083bd073a 0x314227832509f6 0xc940588053085a 0x10b477980c5089e) (w 0x1af2442c8bb1e3a 0x10b42ac4cfb8bce 0x3bd22acc6910362 0x6c4263839d01ae)) (q (w 0x112c23883270d22 0x14c493842d089e 0x10b4238896907c2 0x3162779c88500a6) (w 0x3aba053c0a70892 0x3af42c1863b015e 0xf840538941098e 0xa844b481b105ea))) (q (q (w 0x15c1938c290d22 0x3c74493842d08e2 0x3bcc44280a780a6 0x160e78e88851dd6) (w 0x22162168a3d089d 0x2c8c73749418b06 0x2462614c67b1bee 0x13ec4a0885b0ab2)) (q (w 0x160c0298f1d09f2 0x156405389408ab3 0x29c7ad8eea814f 0x98435140a79e3a) (w 0x67c4f78ddf06f6 0x160e0f5826c8ab3 0x6a435e86090631 0x1a4416986ab15a2)))) (q (q (q (w 0x25060d489748d47 0x27be35e8e970631 0x221605382671109 0x18ec1268ddf0fdd) (w 0x2fd418c47718ee2 0x14c69f80a698b3 0x6c421680ed141e 0x112419284f90d22)) (q (w 0xcc7a14a0f80a6 0xb4c355827303d6 0x3abe2f386129cdf 0x280c31b8df50ee1) (w 0x2854000803308de 0x2dc45078d3f067e 0x1d5c3958769085a 0x13e427d81b10e82))) (q (q (w 0x1a441928d610892 0x347402980a7110a 0x2b02395c42d014e 0x3bd40158033025e) (w 0x11240538d3f142a 0x13ec27c83bd073a 0x34743ef832500a6 0x2214053842d0e56)) (q (w 0x10b45b887da825f 0x2fda097c12f014e 0x113c22580cd01ba 0xab473782fa8e57) (w 0x1d0c3b4871b0e96 0x6c422484c71d7e 0xf8439582130d22 0x34dc238805712d2))))) (q (q (q (q (w 0x37473442ad885a 0x11347008eb3019a 0x15c10982ad13ae 0x34dc493847112d2) (w 0x14c21686910542 0x2092097c12f014e 0xbea156c16b1bbe 0x9c2395c72d0e96)) (q (w 0xc044d3477182ee 0x18ec2c2835e910b 0xa2c39486b70eca 0x13ec2378781051a) (w 0xef40198e808d6f 0x3e451e844f04e2 0x13e427d86b708ea 0x3c8c127826700a6))) (q (q (w 0x4bc1418005085a 0x34740978d5d014e 0x1fc2029c0a7085a 0x162c48440a789b6) (w 0x16d42d9818d033e 0x16c405386a8825f 0x22ca029c0530b6e 0x27fc41940a784b6)) (q (w 0x231a35bc1671002 0x21b23c0c10501fe 0x19c46f248b39702 0x283e06987f69407) (w 0x283c33886611631 0x13d47928053147a 0x34fe36d8b7297ef 0x1b5c22283a90c01)))) (q (q (q (w 0x80402444458cb6 0x2a4c22240498aea 0x1b645ac819f0aa6 0xc0c6918e9d014e) (w 0x2a1c5d288bf16c6 0x6e450786710cc2 0x14c235844704b6 0x2fdc51e84ed018a)) (q (w 0x29e02980c50d6e 0x282a100c053141d 0x804338866115d2 0x29c02980c50d6e) (w 0x80656e86c4814f 0x10b44938f5108e1 0x29e0538a3c888b 0x1ade20b83450709))) (q (q (w 0x84c549c1ed0e8d 0x14c57b87f695d3 0x2fde6a387f696c7 0x201a5b1c0a716c5) (w 0x3ab43f54d61899e 0x10b458c8b03085a 0x2d8c05386610ce2 0xac60bd82b096c7)) (q (w 0x1a2411185591645 0x195c14c8937115e 0x20422acc671053e 0x2d8c48c4e018562) (w 0x1ec6f340a7814e 0x2d8e26d86a89233 0x38ca2fbc5f70b35 0x17fc63d47878f0e)))))) (q (q (q (q (q (w 0xc360cd8673061a 0x1fdc2168a0f1605 0x223a6f3c05318f7 0x86c0da4e6f8a22) (w 0x3bce26d87f69dd7 0x29ca7a1c2f309fd 0x1bbc74a4a7d94fa 0x22045e288869ea3)) (q (w 0x240c6d788969eb7 0x2fd47574f638dbe 0x3d9e7b0839c9ecb 0x15a27b4c0591cb1) (w 0x3d841ce8337866e 0x3db606989729ed7 0x22647b7cd470fdd 0x35c0c94f719222))) (q (q (w 0x1ec20c9c42d0196 0x1bbc03b8079014a 0x3afc19a833b0712 0xd640c986a9089e) (w 0x1a442ef835706b6 0x222c4438a1f1eb6 0x10b47b8800510fe 0x34fc5c18b810936)) (q (w 0x2960538de70cc2 0x13ec27c87cf1ed5 0x3dc216889f12fe 0x9f40b78e450a9a) (w 0x1fd20c9c661018a 0x396a7adc89f1a8e 0x33dc228818f0462 0x3dc493842d165e)))) (q (q (q (w 0x11462ef82f30e0a 0x1a442e18f530d51 0x2e040c98f5b08a2 0x64e3308b190c9a) (w 0x9f4228c16f1a51 0x3dce2e180c51eb7 0x228c7b98aeb0ff1 0x2e0469f81931242)) (q (w 0x64e3308b190c9a 0x2940c98f63120d 0x34fc5c18b731ee2 0x379c33080a7000a) (w 0x64e0b78be2814b 0x3ab2575c07717f5 0x2fee216887d154a 0x5764f8837b02b9))) (q (q (w 0x9dc12e817903bd 0x57455b49f184f6 0x37c4760415d8cda 0x10b458187ea9d83) (w 0x38147b8cf251ec7 0x2940538bfb01ee 0x29c0528bfa9ee7 0x3a543e786ee97f7)) (q (w 0x5bc19b4f758b96 0xb1c16b8277131e 0x34ac7ba86270582 0x10b4267852f09e6) (w 0x295c7b543378a9a 0xcdc0e087cf0dea 0x35c06580c50a9a 0x133c29784f31a56))))) (q (q (q (q (w 0xcde07b8157085a 0x19840ae830d0dc9 0xb044f8415d942e 0x34543fa85c30c4e) (w 0x39f43f7815d0ff2 0x17c40698005066e 0x14bc2768661018a 0x3dc45fd8157099e)) (q (w 0x29c6f380a51ee6 0x11da0aec0d30fda 0xcde279830d86b2 0x3dc4216815d1d59) (w 0xd5c548415d814a 0x5742c98e2c8c4f 0x1faa052c0a51ee2 0x13d4222415d8292))) (q (q (w 0x15cc1a18dd28b27 0x192460b85770f9f 0x6043308b191702 0x187e1bf861e93e3) (w 0x1a240c0882b168e 0x3b3a415ca170cc2 0x187e33085510c3e 0x178e2f1818f0b15)) (q (w 0x20aa52bc5c71d89 0x604330827d0c9a 0x2c660628f629057 0x2c645fdc0c51c59) (w 0x3542415c9f11056 0x20ac6f34b1981ee 0x8d430b40a5814a 0x374e21187bb1057)))) (q (q (q (w 0x3db43ee4de787fa 0xcd431383829cfb 0x10b42e18de71cfa 0x189e029886f0936) (w 0x219459c8c4b10cd 0x21b442c82f30c4e 0x34fc5c0849b10e2 0x29442b805310de)) (q (w 0x3c7c43140a7814e 0x21c2052c0a5014e 0x1ac03340a79c56 0x185c1ee861280cf) (w 0x379e015844e8c4f 0x2df273ec1490fb9 0x13ec2384c7f98fe 0xd0c2ba4ec586b2))) (q (q (w 0x143c4474ecf8ba2 0x19ac68a4f1f8a0a 0x9a613485689a2b 0x1fda62cc2f518b1) (w 0x14c052842d16e2 0xb4c53a8cc69ec7 0x3db605280d91ed7 0x3aba7b9caf10fe9)) (q (w 0x2ccc7b94eaf8456 0x3d127b9c0a505a6 0x2942168f730d22 0xdc27b9c6df0db6) (w 0xfae1c4838d07d6 0x15627bac5dd01d5 0x13ec1864f77833e 0x3dce7b98f62861b))))))) (q (q (q (q (q (q (w 0x1fb2724ce491eed 0x241c34880a515e2 0x3dce7b18f730db6 0x3cac0be837f1381) (w 0x60c1a585749383 0x3de632a89f29eef 0x2e9a7bdca8b0aed 0xe743f98f7d8066)) (q (w 0x3dec2a88881061a 0x9bc139825302de 0x3ce453b84d9098e 0x3dee7a78e98861b) (w 0x99c2168d8b0619 0xe3a186c00505a6 0x3ce412782f301f6 0x141698267019a))) (q (q (w 0xe3e16988c2819b 0xc340668d470fbe 0x2924052865d0aaa 0x1b6c7b980a51406) (w 0x19242bb40cd9ec6 0xf7c7b4430d8c7a 0x10b423a8927051a 0x14c57288f89407)) (q (w 0x24da524c0cd014a 0x67c6ef82990d92 0x294e0ac8a529b17 0xe1c3118247037d) (w 0x1e419a847506ae 0x10b43728f5d174e 0x3b405280cd05a6 0x23dc2e18f6c848f)))) (q (q (q (w 0x29241238f698db2 0x2c9458b4247819a 0xa740c68f4f03c2 0x18ec1268251053e) (w 0x392434888f10a9a 0x19c440e88ad11f6 0x29d653a8b329ee7 0x10b41238f691ee5)) (q (w 0x292453b84c709b2 0x21f2123c0a5019a 0x17b447782471262 0x29416980cd04ce) (w 0xcba123c0a515ca 0x3ddc7ae4f69963a 0x3341238f6d0b82 0x1b944e08f7a9edb))) (q (q (w 0x270640e865d131a 0x20327b9c04f0b19 0x195c13185770696 0x5f418589611dbe) (w 0x3db44e0881d01b6 0x33452482470cba 0x21f206dc0a515ca 0x29406d80cd148e)) (q (w 0x36e10b81aa819b 0x332123c1bf0376 0x2282066c0a515ca 0x263a4e0c0cd00a6) (w 0x1f82524c4d9098e 0x1b6c451869115e2 0x225406680a51382 0xb7c3fb40cd819a))))) (q (q (q (q (w 0x2bc61058be49383 0x332544ca890b9d 0xa8a066c0a5153a 0xc1e0cf8c29060e) (w 0x34b27b6c4190c59 0x19743fd4d2d8936 0x3dee32e8a189eef 0x6da7bfc7251d29)) (q (w 0x6f27c0c16702d2 0x3e0e0cf88af06f6 0x3d8c0668b731e59 0x10b406c8ead014a) (w 0xd6474040cd814a 0xd5c7ba4e8186b6 0x25e4019844e9e5b 0x234050497984e2))) (q (q (w 0xc1e33d83069ec7 0x113c226833b0981 0xbb477844c1885a 0x46c0398ef49de3) (w 0x17dc0ef4f85822a 0x3d3c151865704c2 0x1d6c19f4f878cf6 0x2e9c77382729f13)) (q (w 0x2b6656c87d29dcf 0x2bf27c5c02904e5 0x39e27c6c0f506b6 0x3e3e17782f50462) (w 0x3e463fd8a191101 0xa627c9c5071779 0x17d40754f958442 0x7e60fc809e9f2f)))) (q (q (q (w 0x14ba401c07b1005 0x126c43e4f99951a 0xd2c0c385769f37 0x23dc2d588ee9f3b) (w 0x3e862ff859a9f3f 0x3e8e1a5818319a9 0x3aa545c0c51515 0xc9c4aa4fa586c6)) (q (w 0x3e9e0a2811492ab 0x21a27d4c5a71095 0x3c940584d579aae 0x240c2d488fc9f57) (w 0x3e5e1b18f969f5b 0x3e827d7c0ed1f0d 0x3e8633981df14de 0x22a7d8c42d0895))) (q (q (w 0x17d41c8408b847e 0xdf40f7862c847f 0xdf651d8df30ae6 0x2c921c8c18d1e59) (w 0x37ce35f86bb05de 0x36b2182c3051e69 0x14642a74dad881a 0x3ece3b481a89e6b)) (q (w 0xeaa2ffc5ff052d 0x123c72943ab8bc2 0x3ed612d8b869ca7 0x34b2595c6791655) (w 0x19947ce4d2d8dbe 0x317e33d8c5e9f3b 0x34325d0c3291741 0x19dc74e4d0d864a)))))) (q (q (q (q (q (w 0x325633c8c949d3b 0x27b272cc3271cb1 0x17c450549ed864e 0x38e63338e388be3) (w 0x3af24fdc32513f5 0x193479b4ebd864e 0x295e2d88a569e6f 0xeaa740c3271d01)) (q (w 0x1c7a443ab8b66 0x3ede17b87049e93 0x2aba1bec65d06f9 0x2e8471e4aaf984e) (w 0x280e6998a029c7b 0x27b255fc327157d 0xb7c74d49ed80a2 0x3cde0b58f369d37))) (q (q (w 0x2c7a4b2c6b312c9 0x2c745824b1f8b56 0x2c761758f02960b 0x36b66d68f930a81) (w 0xe1a7c9c5a50149 0x26dc42a4fb986ca 0xa8c17586c09f77 0x3ef607586570bba)) (q (w 0x3efe32386530545 0x1fda737c5071cdd 0x103400a4fc18292 0x1041aa4fc3882e) (w 0x3f161a583888083 0x4647e3c06f070d 0x3f2e06987d89f93 0x11e62a885fd08f1)))) (q (q (q (w 0x2a4414780591cb1 0x2ecc21680d701ee 0x200e21288029f9b 0x141445b801f1dad) (w 0x3b5e06987ee916f 0x3f3e118822b0e6d 0x11127d4cfa91091 0x1132222c4f5184e)) (q (w 0x103468c4fd191ea 0x192432b829c9a33 0x3f56179883a9fa7 0x3dc50a84fb1f99) (w 0x288c7d04a159aba 0x169c4884a239e76 0x169c4334f3b920e 0x260c4784fcd90ca))) (q (q (w 0x3b47de859e9307 0x19ec500847306ae 0x15fc2384fbd89ea 0x3f5e082879c8aff) (w 0x4642798f151cb1 0x55c6ae80f71522 0x3f6621680cb01ae 0x3f641da85a71a19)) (q (w 0x2a4408c853300a2 0x14c065815701ee 0x10b4226844b0062 0x3f660a981149a1b) (w 0x14c44f683d90981 0x133408d8a01184e 0x25cc08a852f01e2 0x13d44aa842d02ae))))) (q (q (q (q (w 0x13362d387ec8983 0x208641085a71049 0x5b441b85f31695 0x54199495582d2) (w 0x3eb25a5c01b003e 0x9847d04b919722 0x67c1818c070cae 0x30a61118c289f43)) (q (w 0x3eb643685a910cd 0x9c27edc5a90fe9 0x3c408a4fdd84a6 0x9cc0b9885c9fbf) (w 0x3d42394fe19c5e 0x3f9620a85429fc7 0x2aec7f3c04308c1 0x5a414f4fe986a6))) (q (q (w 0x9341514feb82d6 0x3fbe10986f29fdb 0x185a7f8c3df1cb1 0x15627f9c1eb03c6) (w 0x67c2be8d8b055a 0x72e0e5874e855b 0xc6a10cc21903bd 0x15660a48e1d1df6)) (q (w 0x15623a7c2310351 0x2aea2acc2d11bc6 0x3fd62a88de38306 0x17740758937153d) (w 0x18c449586bb05d6 0x2a7e33d84f51f7a 0x3ef6199832f115d 0x3ef47a7817b1add)))) (q (q (q (w 0x3aaa7fbc10501fe 0x38743ee4c299852 0xb1416a87349ff3 0xc6c3a783209ff7) (w 0xb2416d87348e9f 0xb6e0cf8a9e8593 0x301a7fec25104dd 0x177417585a30cae)) (q (w 0x11dc15f892b06ae 0x11c22d1c67b08e6 0x1b0449585dd166a 0x177475b830e9257) (w 0x3dc0ee80f71cae 0x2cd6211838c83bb 0x77275bc495068e 0x400642c8fff85e6))) (q (q (w 0x1cb2801c4351cc5 0x398c39184351d4e 0x3c540f482a7032a 0x370c461820b0052) (w 0x93c4c38ea3051a 0x65607b8283000a 0x28c43938391057d 0x11cc17c90028723)) (q (w 0xa0c0028dfd0e4e 0x78c190500381ee 0xe42802c2cf04e6 0x28921c8c4f501ee) (w 0x16423b4a258cda 0x373624a8dcca00f 0x38de32a8e371cb9 0xec400d801f0659))))))))) (q (q (q (q (q (q (q (q (w 0xc6a1a6c353069a 0xb6c41c500982ae 0x1c9c8039002a017 0xab43fd500381ee) (w 0xbc478a8e62855b 0x401e7518119051a 0x13e4806c43308e5 0x3b6e21a8edaa01f)) (q (w 0x6a808c2350f71 0x1182809c3c307de 0x1cdc62a5015818a 0x2c562e08b1498ab) (w 0x23fa80bc43b08bd 0x3dc6a750198b4e 0x406e068811a9a9f 0x12ea80ec0d11aa1))) (q (q (w 0x514526501f8a0a 0x408e05980e4a043 0x1cd2812c3b10661 0x148479a502785ee) (w 0x40a6107898e9e6b 0xf2815c4d50a65 0xbac5db502d811a 0x40c62a68c1ea05f)) (q (w 0x2002819c1510fb5 0x8c47784c919922 0x4ca81ac3210636 0x40de067811b004a) (w 0x2532815c4032055 0x246a81cc5e106b2 0x1774314503b984e 0x1aec10985eea07b)))) (q (q (q (w 0x11cc02b8ebc8bdf 0x13d43fc503f88e2 0x13bc262852ea083 0xd5c2378fc8a087) (w 0x14bc2628baa9f93 0x177c72a44c58a62 0x40d42648ffaa08b 0x21ca824c769208f)) (q (w 0x3fec81a4f3d9e7a 0x2ebe2088baea097 0x1bda826d02b2091 0x3d8a827c0d50192) (w 0x1d9439444118822 0x3d8e1a383868e53 0x3b7a7ebc0ff1fad 0xac2b650519e9e))) (q (q (w 0x160423b456d8052 0x169c44b50538e4e 0x3f6c3f750559132 0x415e00a83309fb7) (w 0x22622acc0d10ab1 0x278282cc89f0b52 0x1bca82dc16702da 0x5dc38b86e91172)) (q (w 0x81c128825301ea 0x9bc08a900504e6 0xb4406883210636 0x22e67c5811a8dd3) (w 0x1ba616880d10dd2 0x3e2e44f85ab112d 0x16fa82ecbc11ff5 0x1841c1505f8c6e))))) (q (q (q (q (w 0x4141515061871a 0x103c20c8014a0c7 0x3d41ad8476a0cb 0x382e21a8e0aa0cf) (w 0x52470e8bc12095 0x4146828879ca097 0x1ba2834cbc31181 0xa1c2c746e98292)) (q (w 0xc4c49c506b95fa 0x11da836cea31186 0x3dc1878afd0d72 0x41be78a904a95fb) (w 0x418a838c1450a85 0x19ec7185063834a 0x3bac49b4e31833e 0xcb453781df1686))) (q (q (w 0x29be326825f04ba 0x3bae11c86f30e71 0x1afa7eacfd510a9 0x1802839c69905ee) (w 0x123c23e507587e6 0x282446a50778a16 0x41e65f384bf099e 0x41ee48482031099)) (q (w 0x67c6c589a11ced 0x362e663889a9343 0x41ea73bc5b70b62 0x220c73b88690212) (w 0x90c181507b91ca 0xa6c4268e8b1226 0x16442c4818d0b52 0x20a62da85b31052)))) (q (q (q (w 0xa4636e86d10522 0x16cc1488d8f1225 0x1e3423e83570b6a 0x142c743867d1b3a) (w 0x194c414429196ba 0x1e3423e83570522 0x142c743867d1b3a 0xa4432c8c888523)) (q (w 0x220a148c48f1106 0x2d5a414c8e50212 0x4bc4af4b5781c6 0x23fc2d38883109a) (w 0xa44479882920f2 0x4be472891b20f6 0x226a148c65f1cf5 0x220c14888d515ca))) (q (q (w 0xfcc5c086008523 0x1b44366847d0612 0x1b6c4db863f0c86 0x20a633e84910a16) (w 0x23cc1488cbd10d1 0x220c09789171052 0x41ec2be891b11ca 0x5400f878c825f)) (q (w 0x122423e42918036 0x362c43448298872 0x362e084892c9913 0xa726c7c64308f9) (w 0x1af483cc2eb0212 0x41ee33e85b30b6e 0x121c48483570b21 0xa6432c818d033e)))))) (q (q (q (q (q (w 0x19f42da884d20f6 0x16cc2db86bd05d6 0x1acc81d810909da 0x4be4728883025e) (w 0x331a2c8c9e50899 0x13842a149e58b82 0x14447f2507b8a0e 0x33a41ed895c9fcb)) (q (w 0x33a60c78b1692bb 0x166c2cc806d034d 0x18e41298ee6a0fb 0x41fe0ad8f169dcf) (w 0x2b8a840c06d0545 0xd8423e4ae38c7a 0x121a841c509091e 0x313c71d50858212))) (q (q (w 0x7c00a8c99065a 0x363a843c48f0036 0x19d483b4d8f8c7a 0x13dc2f286c0a0ef) (w 0x42c081832ca113 0x25a47968470a117 0x46401381149e5b 0x6441ad8abc804f)) (q (w 0xb5c1638e5a957b 0x30346088730a11b 0x424656f8320a11f 0x45408d804d1839) (w 0x138c22f5093994e 0x494173434d869a 0xe7284ac6f9024b 0x205c72f90978986)))) (q (q (q (w 0xbfc3488c3109ea 0x55c39b872d0e96 0x1340158ba085ff 0x45408d8453089a) (w 0x13c028858c8e97 0x2ff202ac0550232 0xc7a5d0c2290456 0x13c7344c0b9816)) (q (w 0xa3c013811904aa 0x397e5da8c0b0516 0x39a6197833108f9 0x224a84cc4d70041) (w 0x1a4c52b509b80a6 0x13b44b4509d8d2a 0x42862488958a13f 0x15d201dc03b13e9))) (q (q (w 0x9bc0b7863313ca 0x39c2851c2d304e6 0x26821e1c39f0786 0x268633d8e490d66) (w 0x5b60b4816d0b3d 0x392640c867906ce 0x429628d85151e4d 0x13f2853c3c10efd)) (q (w 0xbcc72b495392a6 0x42ae17987b0a153 0x158c23084bf0d61 0x146c1d850ad866a) (w 0x3b3c3d550af8a2a 0x4c00e85a91042 0x42c62be81670032 0x1132859c3df131d))))) (q (q (q (q (w 0x310c3d850b594fe 0x4c0b5801d05e6 0x310e17581690032 0x824396873b046d) (w 0x170c16586170c22 0x200464b827ea16f 0x162c66b8588a173 0x32862618ca099af)) (q (w 0x1a9631986a504dd 0x92a85dc2eb1b31 0x1ff40dd8f8100f6 0x5a40b381cf0c0e) (w 0x142c5674f8183aa 0x73c1738c90a17b 0xb6485c50bf83b6 0x640b582c105a6))) (q (q (w 0x13842a250b982ce 0x430e2e08a12a183 0x431626d8a7f1605 0x1ac2863c1091365) (w 0x54c19050c98892 0x28d465b50cb846a 0x3f8a51ac69105e6 0x137c37a843309f2)) (q (w 0x35406c80d10192 0x13841d84cb78efa 0x3640ca4fe389c6 0x433e2118594a19b) (w 0x4346337849108f9 0xe9c1d681491e1d 0x121a869cf810742 0xb5c77850d58a3e)))) (q (q (q (w 0xcbc83b50d7a06a 0x120a86ccf810662 0x3e04198832f0916 0x43763628794a1b7) (w 0xcbc24390db09da 0x39fc33a90d30662 0xeb41d083a721b2 0x2eaa86fc1091f02)) (q (w 0x14bc299860d1d8e 0xc6c16387372132 0x1e34264831f0462 0x437c3d890d30646) (w 0xe841d390d91cfe 0x3d2a306cf81075a 0x124c73450df8582 0x438633a8f810a3e))) (q (q (w 0x1f5c19f8c6d1755 0x1e540138a730a66 0x1a3c39b848b0eba 0x1b9c3688ca321ae) (w 0xc8c3c6909921c2 0xe9c86c8e7f21a6 0xbac30383ad0742 0x39a407682ed05e2)) (q (w 0xcc4197851f090e 0x183630686751f02 0x18363068cbd0f61 0x3e0433a848b1cd1) (w 0x435c49a8794a1af 0x147c306881121a6 0xcc419790d501da 0x120a306cf810cea))))))) (q (q (q (q (q (q (w 0xcc419781090926 0x3cca49ac66f1f02 0x281411a87b70926 0xcb449a87b10f22) (w 0x1e748698f81065e 0x108c78949358c1a 0x1b043058e7e9e27 0xd72305c4ed0a1a)) (q (w 0x1cd42c4876507be 0x267c49d87050c5e 0x19e43d985a90bbe 0x3b4079860b090e) (w 0xc7c118822b1cbe 0xeb4191878d05e6 0xcc41d083a7065e 0x1e74869846b1f02))) (q (q (w 0x182e49a88c70c1a 0xcc419784ed2109 0x182c3d8867d1f02 0x39fc86d90dc8c1b) (w 0x183408484870a1a 0xe841d3832f075a 0x19f48698f810662 0x3c3a305c60b0f62)) (q (w 0x35c37a460d81a6 0xcb41c446c18196 0x8843014705865e 0x33d2110c59f0b32) (w 0x182c5e34935891a 0x3e041d683a1074e 0x4216333845e9e67 0x16ac869c9f31875)))) (q (q (q (w 0x199461d50d58c0e 0x29ca86bc5ab21aa 0x142c86850db8c62 0x438632e89f2a1bb) (w 0x438e199866313e5 0x10a40aa8e17070d 0x41b417f50e58f6e 0x1cb439d82371b32)) (q (w 0x184430b8c330412 0x24403d838707fa 0xc8c3c6860721ca 0x39fc3c8832f065a) (w 0x31842e185ab1dfe 0xeb41d083a71e66 0x263a17fc8c71f02 0x8b4119906d89e6))) (q (q (w 0x16ec30b85310986 0x8b60aa840714aa 0x82426984c320d9 0x184430b85330a62) (w 0xcbc1968d0a8467 0x3bfc11687b700f6 0x3ccc63085ab0b86 0xe9c1d6878d0646)) (q (w 0x101e3c88f810742 0x101c30b8c330465 0x16ac77f83230f1a 0xe9c7998c610b86) (w 0x8ce7c083ad0742 0x2b4416e81711e99 0x18dc85b826c880f 0x170c5cf85670a56))))) (q (q (q (q (w 0x43c239452b880e 0x1ac431886a50a4e 0xbfa352c5c31666 0x55c29586a504d6) (w 0x170c77f822d0466 0x12544638e7f0b56 0x3184191878d0932 0xe841d383ad1e66)) (q (w 0xb4c5e3422d9f02 0x3e041d683a1074e 0x8b423080c514ea 0xcb430390e30f26) (w 0x1ac2119cf810742 0x170c25f802105be 0x8ce11986630f26 0xe0c1c4807b0851))) (q (q (w 0xcc41968dc084d7 0xbfe7c0823304ce 0x8cc17f822d21a5 0xeb419683330c0e) (w 0x8b67c083a1074e 0x1ec41278acb1e1d 0x231c06685a91eaa 0xccc3038c3b21c2)) (q (w 0x1e44197832d0f1a 0x3ccc1168c610f2a 0x3e041d383a1075a 0x33433490d48467) (w 0xcb43c68333118e 0xeb4799879518c2 0xbfe7c083a70742 0x39fc295c4cf1a39)))) (q (q (q (w 0x8cc2aa82ff0936 0x3184216879104ce 0xeb4799822d0f2a 0x8b67c083a70742) (w 0x1e5c119c2d32195 0x8b41c4807b0f6e 0x3e04197832d0f22 0x1e542d280cc845b)) (q (w 0x1ecc4f890850f26 0x2adc1c1826b0a76 0xcb43c686070d1a 0x3ccc6308331065e) (w 0x3e041d083a7075a 0x9ae11688110cc2 0x10b4267860d0899 0x126424d87951cfe))) (q (q (w 0xeb47998c6104d6 0x9ae7c083a1074e 0x12fc26b8c9708cd 0x3fbc38b42ff8cce) (w 0xff40ba828b0c22 0x1ec41c3803301ee 0x7a43178a6b17ae 0x29ec0b782c10556)) (q (w 0x170c5cf86b114e6 0xcbc30389f30f26 0x29543db807b0cce 0x125473f833105fe) (w 0x435c3c680a50f2a 0xccc196822d1022 0x9ac4638f3318c2 0x3e041d083a7075a)))))) (q (q (q (q (q (w 0x5bc1608a6a8557 0x434c2e18b9f0d62 0x1edc0a389390f62 0x31464b84e71e26) (w 0xaac22f8465097e 0x435c05287950cce 0xccc303826b118e 0xcc4197832d0f1a)) (q (w 0xe9c1d68f3318c2 0x8b44088f810742 0x9ae24c845e845b 0x2aca116c22d0f21) (w 0x183616f82ab81a2 0xb341708f65131d 0x3672308c4dd0996 0x140c6ce46698a12))) (q (q (w 0x1a745118d628d4b 0x12ec2f9864f0d36 0x18c423a4a238dba 0x3a3c3088b3294eb) (w 0x18462e186911426 0xc762a685bf0639 0x145d98ea30019 0x16fc6654acb8506)) (q (w 0x541164c3b8a9a 0x37ec00f8c999932 0xd8c6574ccb882e 0x344e3318d129a17) (w 0x34767a48f7f1db5 0x13cc3b48ef10635 0x172c0ab80f720a6 0x55c695856b0b9a)))) (q (q (q (w 0x24844ac88fb1146 0xb0419a87a90b4a 0x262c4c2888b08ca 0x246c344898d0c96) (w 0x2adc488854d1192 0x228a6b1c9070cbe 0x262c44580f71c3a 0x263a6e0c689131a)) (q (w 0xa7a76dc4cb09ba 0xb8476d4f139fae 0x197c6e04edb859a 0x5bc6b180c50ff2) (w 0x52c3fc4d638302 0x237424c8d629b83 0x14ca6b1c92310e2 0x358c42a4f3389a6))) (q (q (w 0x3d560238fe69ac7 0x3dfe6b883471aa5 0x222a7f3c2df13f1 0x5bc3fc8fe702be) (w 0x18cc5994fe79246 0x24d621c89349fdf 0x1e72836c1011a3d 0x358a85bc101020e)) (q (w 0x27ca6b1c8dd1fce 0x42dc4964fe789c6 0x10e44b884e1179a 0x311c08a50d38916) (w 0x1fe2365c14b0d96 0x311e062827305be 0x1fe43ce83690d95 0x23ec623887101c2))))) (q (q (q (q (w 0x122c331816f21a6 0x10c0628a09068e 0x11f2365c8dd104e 0xfde33c859907ee) (w 0x2c2e33c836d1615 0x10e428184e11ad9 0x25ae31e896a988f 0xda432680c30f39)) (q (w 0x12b4258847f0902 0x244479d87a88187 0x10e40b789671adb 0x11c85b8335120e) (w 0x358c46e86cb0916 0x35b66b68906a1a7 0x258c25680b31cb9 0x1740d78bcd0f3a))) (q (q (w 0xe2420784190072 0x31041b38bff0706 0x2e2c79d848b0cf2 0x3140618460835f) (w 0x55408c811b01da 0x108420c8bcd11f6 0x30e21c8383081e 0x258e0e689451ce5)) (q (w 0x62c5c5c6671961 0x30c1b3837912c6 0x1ec03b87d50f3a 0x30e21c806f0072) (w 0x2e2c0c581ef0379 0x1fe21bcc18d0f3a 0x12fc3ae811f0592 0x5fc7aa833d10e2)))) (q (q (q (w 0xefc10783790046 0x15a42b3858d129a 0xd9c1b489110a9a 0x246c061838906ae) (w 0x6bc483843902de 0x358c365885521a6 0x12fc70f40c391ba 0xb26490816f1eaa)) (q (w 0x1e743208b0f08c9 0xe241f680770442 0x19e41b38bff0706 0x391449043798872) (w 0x30c16483791222 0x434c0d7890702de 0x23746b186cb10aa 0xc82061c8dd0916))) (q (q (w 0x9ca0d7c1ed03ce 0x2e2a164c0d105be 0xf7c75e4379887a 0xb842e486b08d97) (w 0x18bc0c08bd092c7 0x5bc4fc86ab10e2 0x2e2e1278dd0961f 0x29d42398e030d95)) (q (w 0x1aac1de8631094a 0x15aa252c55f0d62 0x37a5e8c6ab0c5e 0x4646e181491e92) (w 0x1c8c60c80011e2a 0xa34778872d0e16 0x3dc14582f105da 0x17342528bd08e17)))))))) (q (q (q (q (q (q (q (w 0x2e2c07b870b05ae 0x370460544a58b4e 0x1dfc4c78ef117a3 0xef416b82d90ed2) (w 0x29ec355856b1d8e 0x60448388c91236 0x21540b78b8b10e2 0xf7c12a86370c66)) (q (w 0x3dc49f863908ea 0x32c645180c311da 0x228c70fc2d90ff1 0x38cc1788bd0a1a7) (w 0x1ab469884a10e6e 0x32c42e685cb21a6 0x95449f847507be 0x246c25286330c72))) (q (q (w 0x60448380f71192 0x23b44518b8b10e2 0x21540b78d630186 0x2f462e58c00894b) (w 0x18dc12b8cb10ad2 0x35444388181120e 0x21546e081191e2a 0x129407b816f1716)) (q (w 0x300645180c311da 0x306c6128d1d1cc5 0x40c44c74d1d973e 0x34742e685cb0e16) (w 0xa2c14682ed05e2 0x4640138f151802 0x232448d8dc11a56 0x21c40c0890701ee)))) (q (q (q (w 0x30c47688a31716 0x129442a816f1ac6 0x32fc0d986289803 0x15f46b683351ab2) (w 0x1734490870b0842 0x241c48d85c10b86 0x228c5c588710302 0x5bc6b180c311da)) (q (w 0x300447d849510aa 0xb5c3854d1d91ba 0x246c68e8b0f1836 0x2e2c4388181120e) (w 0x358c06188ed1146 0x1c2e252885502de 0xcd41ab8e3b1241 0x32c42b484750b86))) (q (q (w 0x125438586370c72 0x241c2528c0111f6 0x21545c588710302 0x23b446e816f01ee) (w 0x4142252c8a30186 0x282a385c83701c2 0xcd4233864b1fae 0x12fc31b88370ad2)) (q (w 0x1c2c4d182c10d5a 0x15a631988710cce 0x15a479d8fd71bbd 0x5bc438817902fe) (w 0x8e22b4c555049a 0x1bd439d80f51e5e 0xc6c10387350e5a 0x128471a4a0b8642))))) (q (q (q (q (w 0x43c49f847507be 0x3545058b0f82ae 0x94c1288273023e 0x246c42a856905a6) (w 0x228c476816f1192 0x170c2e685cb0c72 0x222c6b180c311ba 0x18e45874569894a)) (q (w 0xc6c10381ca961f 0x2c3c0d78c018642 0x944139811f0782 0x21540c0887105a6) (w 0x5bc48d8569120e 0x129445180c311da 0x30c70f86aa8187 0x268a061c8a30c66))) (q (q (w 0x1c2c7eb879d212a 0x21540bc817f1dbe 0x52416c831b05d6 0x374443886670ff2) (w 0x228c252888b0186 0x372a061c8dd02de 0x140c69c44a585b2 0x104c36f85408ad3)) (q (w 0x428c2b089068e17 0x14c4b9833504e6 0x2c3e16980d91246 0x38ea658c65d19a9) (w 0x360c1234d1d86ce 0x3842314d638376 0x12f26b6c667087a 0x15a428180b50c8e)))) (q (q (q (w 0xcba623c439188e 0x35e26c1c043016e 0x1b746104dc185b2 0x408c62380e49843) (w 0x138424484631a82 0x14ca623c43f0cc6 0x3db270fc4cf1826 0x1ec3dd4f6d8baa)) (q (w 0x313c1b080149faf 0x3f5e7eb838c989f 0x8841cf83ef1a15 0x2ffc7d64d0b8b32) (w 0xf1479350318c0e 0x11da828c4ad07da 0x2cee07b8ed51676 0x3c9a84ac4e11e4d))) (q (q (w 0x405a20fc41f082a 0x404425250178cbe 0x41c0808e68a1a7 0x3c07247c18f82) (w 0x435617988569cd3 0x435e209841d1e4d 0x32d2870c0ed12b5 0x363c31f836106ce)) (q (w 0x123c36d850b1c2a 0x420c7934e158cde 0x126c32f843912e2 0x195478450e38cde) (w 0x126c30385551a16 0x394c87183670cde 0x3c2441888649e13 0x438e2bc88569e13)))))) (q (q (q (q (q (w 0x15cc2bb83cd0075 0x42442b403b8306 0x170c2d28c22a1cb 0x43a654c87dca1cf) (w 0x2bda512c65f1449 0x21843ee885f147a 0x43ae320868895ef 0x1f72876c66d0966)) (q (w 0x2cfc23850ef8296 0x106467e4b3f92d2 0x1f7456f8dca99fb 0x394c1a08f269b97) (w 0x43c621c8b0b1a3a 0x282443a89712129 0x10e48788fcd0cc6 0xd3479348758912))) (q (q (w 0x12d432d434d8cc6 0x2de05980b70902 0xe0a25ac5d11da1 0x42565ff836720a2) (w 0x1f740a78edd1411 0x3b761fe84250f76 0x1ec3dd81550235 0x31476e838d00de)) (q (w 0x3eb441c8347104e 0x3b761a38a09212a 0x1ec3dd81550231 0x259c0768c6f00de) (w 0x145c79350958872 0x2ffc84a841907da 0x3b745c48fcd1072 0x140c1a643ed8916)))) (q (q (q (w 0x3eb45c490311616 0x218c244887510da 0x18a21f6c43907da 0x10847d64875844e) (w 0x1eec0a785329dbb 0x394c793414f884a 0x3b7457b9031881a 0x3c9a57bc3c509ca)) (q (w 0xf142709095881a 0x15444f950f195ee 0x43ce5c483470cc6 0x12fc3ee83c5029e) (w 0x2bdc878886307fa 0x2bdc0a78fac95ef 0x218c25f83fd0fba 0x1034273414fa1e2))) (q (q (w 0x1f7257bc3c51e4e 0x138443190f19a92 0x2bde25f83fd15ee 0x14c430903109c9) (w 0xf140a78af710be 0x2bde1fe90f089cb 0x27b408d50f5897e 0x29cc2e383ab0b12)) (q (w 0x18c431a84310d52 0x258c0a3844d08a6 0x217c3ee8a3d17de 0x3c9c3dd849f09c2) (w 0x43d4431840d0846 0xf1425f885b10da 0x53e2728867029e 0x10843dd8ecd10c5))))) (q (q (q (q (w 0x12fc1fe814f084a 0xff456e8532829f 0x372a56ec4bf09cb 0x2b7c3564dcb846a) (w 0x216487ac691097e 0x43e61858856a1ef 0x108c4368ad50f75 0xbac56f853d1a5a)) (q (w 0x21c433584af0da2 0x52429d905121ee 0x53c43788590fba 0x3dc87c414f90c6) (w 0xf140a790948a77 0x55c5ed414f90c6 0x216456e814e8a7b 0x123421c847c829f))) (q (q (w 0x174c7684ad58cde 0x34b60f78fa095bb 0x219457b8c8710c5 0x217c21d814f0b86) (w 0x13946e98862a0a3 0x139682883fd0b52 0xff44db8bd510e1 0x21925eac4970cbe)) (q (w 0x53c5ea85a5190e 0x2bdc4314bd58876 0x4144272886f17aa 0x439c43244e590be) (w 0x53c1358347066a 0x20aa135c65f0876 0x108c43287bb0b86 0x16a40a783fd190e)))) (q (q (q (w 0x9ac437843b1057 0x135c3ee426b90be 0x9ac5eac86315ef 0x177c090426b89ca) (w 0x13960628ff88243 0xb6426d8a3d2169 0x145c28e8f269ba7 0x414608088109ff3)) (q (w 0x2a1284ac03113f5 0x121a595c5dd1656 0x11fa87cc6590526 0xd5c2c450fb989e) (w 0x43f6215863508fa 0x12da87fc0591cf1 0xd5c4a651018846 0x441628f8870a207))) (q (q (w 0x1afa6d9c4251b65 0x435c2a045ef8bde 0x1aa45748968a20f 0x1a4415089d7054e) (w 0x15240a7854495d3 0x35f61b78d7ca213 0xa7a885c1571af1 0x443633e82630206)) (q (w 0x443e03b83651ec5 0x313a888ccd31e09 0x53c1c651139002 0x25b4059832ea22b) (w 0x1f7288bcad51b3e 0x13b454bc4bf152e 0x446e2718f26a233 0x12b488c88630a12))))))) (q (q (q (q (q (w 0x41460839050a233 0x446688c82111ff1 0x25fc574c14b15d1 0x954814511d8a5e) (w 0x37c44ba828b051e 0xeb2814d11d09e2 0x313c1a484bd0176 0x12046ce911f8872)) (q (w 0x118431e863f1b1e 0x10e440090f708c6 0xd3c82850f7a232 0x446431e848108c2) (w 0xd3e21c90f71b2a 0xb84872d02921c9 0x1f7454b89d709ee 0xd3c25f84e310c6))) (q (q (w 0x365431e848101da 0x216c88c90f70766 0x43921a7c43910d2 0x2a5e434885b01da) (w 0x19f44338ec110ad 0x13b454b84810cf2 0xb842978c310e12 0x1a440a589d7059a)) (q (w 0x12fc27188630fba 0xecc21c886910b6 0x173c2a68bea952f 0x10dc43385df164a) (w 0x1e8c077867912ea 0x40a424087451be2 0x7b427684f11906 0x21a442d8a13223a)))) (q (q (q (w 0x275c21c844708d6 0x55c574443795ee 0xb5c17d47a38a5e 0x25a41098eb3131e) (w 0x1da43a886910d7e 0x13b457b87a28ea3 0x10dc42b867d0902 0x218c1d9843910d2)) (q (w 0x2ba48778c3095d3 0x25c2574c8630d22 0x25ae21c8ae912d6 0x1844436841d147d) (w 0x2a5c1f6886910b6 0xe7c1a687dd10ca 0x2bec43783a30872 0x25ac07680c51f4e))) (q (q (w 0x135c3d14a97869e 0x218c87781148f47 0x3144b580ed152e 0x5c734496b869e) (w 0x284c1dc8436952f 0x12fc2978d4909ee 0x10e4240867d10ae 0xd3c062811501da)) (q (w 0x12f221bc7dd0296 0x10dc574c45f1dc6 0x120431e86472226 0x25ac21c880108fe) (w 0x1f740a5811501da 0x3fe41a78a97018a 0x1424793443792d6 0xf451f4c838a06))))) (q (q (q (w 0x1bc3dd841f011a 0x45408b8145028e 0x3b4496403d818a 0x218c1a78f27007a) (w 0x438a01ec96b086e 0x216416c831b05e6 0x25ac6418543028a 0x10dc431803d09c2)) (q (w 0x1084308886c869f 0xfb4434885b069e 0x218c01e8c4710ca 0x1f7457d886f086e) (w 0xd3e31f84bc807b 0x442c20fc1e5063d 0x10de0ab82f31cbe 0x32d201ec48b0079))) (q (w 0x79472f496b8d36 0x311e01e9104947f 0x350423180b321b1 0x10e42448b5d1b3a) (w 0xc838cea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(5,14563614787),(6,207993875794555023565875363844),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(19,2147663877),(26,7674638256168252850309),(29,9003092097790079475845),(30,968391029953650740),(31,98967322140813),(32,1026937276964839565),(36,72543998668459206308331653),(41,66527433515093),(42,36573843430036157654892551),(51,999908529421893767),(64,32040223829836485148057604),(67,5476443726140886613743508215889926),(69,8892267488468502978696),(74,1031443076219535558),(77,572024229395554366),(82,6235476935654773530676),(83,76773430810292486347874356),(86,1270064574820999191),(88,3911101603527679991828),(91,4990076945549871644891738849583251),(96,127008962683044),(97,139649050722388),(102,761166618121920597),(109,1035927981732978822),(115,6107603004),(116,14228553877),(117,130857387475110),(142,129757741752484),(143,50581561843748),(144,4685981958661636407358),(146,103915392819347),(148,8523710524),(151,7181353014),(155,7969876198701979140116),(161,391851654649405462),(167,121510062096436),(174,123151745294369),(175,16711852215),(176,15944260919304),(177,1031445275242807444),(178,1108020214481346726),(182,135255433986211),(186,1315079681447600132),(187,1315106069726666756),(196,810742502202318980),(197,1026919682631049348),(201,6087934508263428333653),(202,459414994439020564),(211,819750800968704134),(212,14905541226988472623148),(213,1035927981531652230),(215,59927746158624),(216,67076048461901),(220,1031424932129874068),(229,38085074311363111413989420),(233,1062975419496824969),(236,3689691126249694732292),(238,1040401338749927479),(239,102266259734690),(252,62870636653088118829883534),(256,6641264767382044811316),(257,1040432131384615062),(262,30239925592079),(264,990910679573176468),(268,860289795288826018),(270,1107986125795221654),(272,76775866424604137023455430),(274,131957436235919),(278,80273342496881),(281,62126769479697),(287,1108018014988288207),(291,8486322021958314688646),(292,554003234286264358),(300,15089697890763104739346),(308,31435797993673398306627605),(309,542280910222408254704012763188),(314,1153061708514320560),(315,103366241058964),(320,1107989974220185750),(322,4501446951832817950759),(328,119860593524843),(331,1071983720276615343),(332,104465886920854),(336,8523595838),(341,50581561843741),(342,9187577554022310420630),(344,95119098560645),(348,119859586490514),(350,9076770979996205965462),(351,572017632124526614),(356,3557064733),(365,8523220013702877814871),(370,1548468),(372,136903761657952),(383,64383048409795003325096029),(385,1148522920622260386),(386,140200551743650),(387,628946084029577244384978870422),(390,135805055565988),(391,47833453936695),(394,549501284328996941),(398,31435871794158843229233184),(401,80273342496835),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(411,463924093772226582),(412,382851053470777349),(414,1459212463857246212),(415,1459221259950268420),(422,4645228938148338070026940874915892),(423,9039904516195934159002),(426,1026937276964839556),(430,1468220762757849094),(431,1468229558850871302),(440,1035945575865442438),(444,972894630655205523),(446,5192913425520880274340168823373992),(455,35737819324436),(456,1040401339421220919),(462,15053020595190753755202),(464,923326993851793540),(466,53330676514864),(467,932334193106534532),(469,279808000370424893023302664236),(470,986377388634980484),(471,77682892853218186737672342),(472,119860593524899),(477,58830852235332),(481,628946386445504104474898464942),(489,1121517267924459668),(497,38387453479846891496267846),(499,968383332164452484),(500,1121523315238371524),(501,8486475169086804394118),(502,7933059317379904643124),(507,69823804983961882663182534),(508,50581092057133),(515,62129185398829),(520,932341890627543176),(527,292768064733552672),(539,38387305919393554823045142),(546,572010484829167637),(552,743156068171702373),(560,990910679573102740),(564,34088551882774),(572,1148554809681158351),(575,999917878962077846),(578,140202229817479),(594,35737349365777),(596,52232909922324),(597,79169199546396),(601,1121527164602957921),(602,9003096602489420095684),(603,9445881507353825247377),(604,140203236540623),(605,9445881521099398504670),(608,4685909891720541642772),(610,1010193228122421062063626649629),(612,508942495712141344),(614,1026887242541228060),(626,810729850905460758),(629,6510329885),(640,311992929939422362203222278210),(661,53332018872373),(669,9408699764082584485911),(670,53332018856001),(679,119860593524904),(681,15436906723),(684,9076622334260735811613),(685,4021845122763840700453),(692,9076811514592278274198),(694,486445941138726917),(698,129757741613220),(700,1013431976379195575),(701,247607957346947703477347958790),(703,4095650118955552137298),(705,490925348289396781),(712,414377898989232148),(713,4685950429614880497685),(714,1013430876867526816),(715,32040297616812779986280454),(718,1040456870329131143),(720,57181383336013),(721,69822218338743175975985174),(727,2150175606465101769137225524953132),(732,17614238573116594006839822205619388460),(733,53331481591825),(734,468430991934283783),(735,468430992672546863),(743,13429734148748914294828),(748,131957301805228),(749,130307430383788),(753,4169432591651031146543),(758,1008905279020638229),(759,110621398517234025747955790),(760,9076897063191639670932),(763,9076883578784056729766),(767,1148544913941913775),(768,1080995317645164718),(769,1144046262788145326),(770,1144045712428351662),(773,7932757550916841644097),(774,6174449693),(776,38387564214363876540039197),(783,77682671429246054399647913),(787,508966138500735024),(820,74357239914028594649227399),(835,1153058410315129045),(837,139646432878613),(838,17181909208),(847,74357940935341590908985522),(848,139654822838458),(849,14905541230839514800181),(850,74357239927539943622721671),(855,1148538315999994054),(858,1148550411433287887),(859,8302007723402040770693),(864,1824004582758588422),(866,53332622876704),(869,32040297783470157602545670),(873,1153061708313116862),(874,1103494072113733764),(884,450407795855368221),(885,436895898602283028),(886,1769950938648330244),(887,1787965337157812228),(888,127004800712758),(889,1751958533056086060),(890,1823994134176776196),(891,1842008532686258180),(892,959366236768223379),(894,3252489),(895,6715051738727738425397),(896,3350793),(897,69825498636355),(898,7969723103255637049476),(899,3318031),(900,572010485097168925),(901,75264524615086170844102863),(902,3350805),(903,3186967),(904,3350807),(905,3318043),(906,3350811),(908,3219749),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(915,423386197419933718),(916,2679079),(917,32038895686787773938122796),(918,1769972931565568044),(919,14646976032994075500562),(920,1783483730447679532),(921,14757656497436332810258),(922,1819512527466643500),(923,1842030525603495980),(927,14905230450026009223186),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(931,262462633392378466706752110620),(933,32039928803546090067722260),(935,122106193763037305243140128),(936,2576128491365168170659189658984502),(937,3350847),(938,508963938873499696),(940,103908211294240),(941,3252549),(942,3318085),(945,3252551),(946,3318087),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,216060880781411),(952,88255274419400942658158596),(953,3252585),(954,144296838723706290810587421937615167987716),(955,1153061709118447799),(956,2990417),(958,3318109),(959,2150173130585465956269840052797468),(960,1116993323036344440),(963,20937491106743614927114551351960944695),(965,1148554810352263394),(966,80273342496875),(968,92368775725188),(969,1026900988382969956),(970,954843394345042004),(971,80273342496832),(974,1143994578694602878),(977,4685950429615349989405),(980,468430992873914404),(981,1080944183911415920),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(987,657604719426961424),(992,74357461301979627019059332),(999,73753330465096332945629348),(1003,508960089911697440),(1010,1121499673590669445),(1017,123616465476733269268643844),(1021,140754200461495),(1023,7748474781954932375699),(1025,1085463728806428817),(1027,572010485164728352),(1029,122103906101030099490308114),(1030,1008886589873487968),(1031,1144046262788145329),(1032,810728206269186100),(1033,1098994319703179412),(1035,572010485164728385),(1037,140204444623079),(1039,140754200305879),(1040,1035953269560516713),(1041,17181909207),(1043,125908511531156),(1044,9076811516241478590662),(1045,37388858054694326246527318386589311028),(1046,436895897126084628),(1048,16711983319),(1050,441403896880578610),(1056,604183956852898538062806163538),(1063,69825297244231),(1070,2150098844208105591415719610859524),(1077,69824827506767),(1082,1085498367919390769),(1083,1085493419378909320),(1090,105015642824869),(1095,1117012568181407864),(1102,1157557610486235262),(1107,8892362091552226476165),(1109,17614360195764928077464284904494039061),(1111,1040455772025577641),(1113,1121520014353891380),(1115,77077323039681759478710324),(1116,270245116848013317),(1117,11275001941),(1118,468429892288651341),(1119,140204578349204),(1121,32989040254996),(1123,1116972980930379896),(1125,1098977825887781011),(1131,9408924975959052632247),(1139,67076987822125),(1146,11274985493),(1152,1080962874132307989),(1157,14905252968024146075666),(1162,117269937023693289091981356),(1164,132502493905041),(1166,572024230267854903),(1170,8855473083358559150134),(1171,51682885672982),(1172,59379802611780),(1173,609136323133165828765366542398),(1174,123709488226454),(1175,46733271195701),(1176,46733271162933),(1177,1148536666665402575),(1178,1121514519011033236),(1179,130857387319462),(1180,47832447057940),(1181,572024230469492798),(1182,11274821693),(1183,51682885394454),(1184,14905541229190247358508),(1185,9408839395470833500310),(1186,1144045712428294318),(1187,9002984002601855647877),(1188,972894631594729605),(1189,32989040255005),(1190,495453140528439366),(1191,977380083239649332),(1192,119305065365568),(1193,262472306053458114634320543810),(1194,132506654630014),(1195,1026919677798555669),(1196,136905372737752),(1197,65288635762665729982890036),(1198,3837386685927398170694),(1199,140200014823574),(1200,140200014921878),(1201,62128581353501),(1202,1148515767353344023),(1203,1040450275608510614),(1204,8523726942),(1205,633902378211994207992644591822),(1206,1121518367436087446),(1207,46733808074805),(1208,9003024536647971258573),(1209,47834460618772),(1210,8523726910),(1211,100061799948342),(1212,2028451434957260068077355105665030),(1213,15101255815),(1214,572024229194113079),(1215,69825297129527),(1216,1148541614467235975),(1217,8486529217774857560160),(1218,135802303979668),(1219,30240126828564),(1220,105007722922016),(1221,136905774579798),(1222,136905573990583),(1223,262470492037476332793191841836),(1224,9408924976506190790818),(1225,968374537145360519),(1226,88255422209552704338296836),(1227,1098995419684708499),(1228,1148522370866495638),(1229,896309245586243719),(1230,3959857188),(1231,572019281996005438),(1232,75264155491024371352518710),(1233,1098981675453816980),(1234,118761014739080),(1235,105015844151461),(1236,1108004270019068039),(1237,1071983718196240553),(1238,11342733448),(1239,69825498669118),(1240,116010759012502),(1241,1148518522240155798),(1242,46733808001044),(1243,1148554810553540824),(1244,9445881507353825247392),(1245,127005405552775),(1246,1121500773102297223),(1247,9445818464105330745541),(1248,136347495407669),(1249,9445881518900643610814),(1250,572024229798355023),(1251,968374537145335958),(1252,69825498357789),(1253,62129185718332),(1254,74357940935342691024781490),(1255,136903694917815),(1256,9224227824150620070042),(1257,129757741613093),(1258,14832607354),(1259,8523579452),(1260,571992890495352870),(1261,6174507059),(1262,4169432590551452655684),(1263,136904701550773),(1264,125909249728676),(1265,16712122581),(1266,130300315705397),(1267,16711999701),(1268,13540387581146570522690),(1269,2271904730338006202848682145497134),(1270,3689691127350883926025),(1271,7423676388582859890083266424193084),(1272,1121522216397611177),(1273,9003092097790079762628),(1274,1080994216388403336),(1275,8855468603954362417285),(1276,32989040255012),(1277,32040223973969267557703684),(1278,508963939275997220),(1279,1121496924677243028),(1280,572010484829143110),(1281,252566065286988412263367589892),(1282,571992890495336480),(1283,34088551882790),(1284,125908847091925),(1285,152464114416257645017047235912217445679108),(1286,75566866777478066511241399),(1287,136347495604245),(1288,734156016010969188),(1289,8523710556),(1290,2576128493783388785307266648096823),(1291,140754200477877),(1292,140754200461543),(1293,74357940935341591244529842),(1294,53332622934081),(1295,1080989267109191734),(1296,1153054011731607725),(1297,77077913371531361771659426),(1298,140754200355029),(1299,140754200477909),(1300,1148555905367113890),(1301,9445818464106672947404),(1302,35737685065760),(1303,51682885550135),(1304,572010484829044791),(1305,67077793128493),(1306,572019279445590071),(1307,1144051209113419860),(1308,4095641094161963606038),(1309,1121526064957112516),(1310,12080291861),(1311,2150098845719594974887376522051606),(1312,140754200477925),(1313,15905800284),(1314,9003042556540749824092),(1315,46733606707253),(1316,262471398990104467996261335084),(1317,67076383842357),(1318,9999482902),(1319,59379802611732),(1320,59380138156052),(1321,508960090381361169),(1322,62128917282833),(1323,34156176199688194714189870),(1324,105007051751446),(1325,414377898519330836),(1326,1085498366040080493),(1327,10133700628),(1328,67076383940677),(1329,6107603012),(1330,9408663734191759048854),(1331,50583239802944),(1332,81919790981188),(1333,1098981675453816996),(1334,604184562976222496840935071894),(1335,38386042690662957084099721668462919812),(1336,46732935602212),(1337,67077793423452),(1338,67625804152854),(1339,50583239663669),(1340,98967321542741),(1341,7248511027),(1342,4169450606599498072132),(1343,6174695484),(1344,50583239688252),(1345,131948912222229),(1346,8855473082259450224692),(1347,1098977826827509908),(1348,277331515939669825596911108140),(1349,108311895253074),(1350,794657),(1351,69825297104947),(1352,47834259308599),(1353,269902967459890680502558244892),(1354,436900846605959197),(1355,12080816263),(1356,53332622876701),(1357,50583374045237),(1358,53332153114677),(1359,8523220012053610373207),(1360,69826572492892),(1361,47834460635191),(1362,100061262823445),(1363,122602056810528),(1364,100059920703542),(1365,9408965512754617868478),(1366,1148553160883396798),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,50581561843732),(1370,9002984002601855197205),(1371,136905574113496),(1372,391851654179504150),(1373,1031448573777313925),(1374,56630687752199),(1375,15952663001182005286527008519512702980),(1376,29139205685253),(1377,11275083869),(1378,1144031964371361887),(1379,75566940623001156706558099),(1380,1148553160883421371),(1381,215426956565512053559178346500),(1382,67076719550524),(1383,9076811516241478590614),(1384,67077793030189),(1385,83018967040070),(1386,1121518367436087494),(1387,4295467061),(1388,74958714018894319236644896),(1389,136905708208309),(1390,9003096602489420021933),(1391,12080128061),(1392,1098983324587016340),(1393,134702926586022),(1394,53332018733109),(1395,123151745523797),(1396,2787925302296982284059550938786404027631575174),(1397,127004935749767),(1398,67075914039325),(1399,123151745196053),(1400,38085074315869460290175015),(1401,9002984003701568995476),(1402,4362469405),(1403,98962556821556),(1404,47834460495901),(1405,16711868629),(1406,4685941425714160517175),(1407,5839167517),(1408,572024230469492830),(1409,46734747344916),(1410,75264709109552351511199879),(1411,9187582035080807628852),(1412,8449424029661579591814),(1413,8523409190731657134287),(1414,9076811514592278274246),(1415,76775939698090900040720437),(1416,972895730301067411),(1417,1153061708313141311),(1418,9003042556540749717573),(1419,495453140528439334),(1420,436896996973273108),(1421,69824693108765),(1422,105009870544944),(1423,6678387953955746127964),(1424,633893310382804295846721093836),(1425,1144046262788087982),(1426,314470321470415540720478142508),(1427,46734747738163),(1428,46733271146532),(1429,72543998754036393911902260),(1430,69521019978091384634785926),(1431,572019281996062758),(1432,6752319076777224814644),(1433,67077793423420),(1434,1013428676568686728),(1435,136905708314840),(1436,136904701681880),(1437,9076838540030144864311),(1438,103366240837765),(1439,74357461319945089140318290),(1440,8855473099851636269140),(1441,1108012517093875847),(1442,124807187701924),(1443,124806717800596),(1444,1153054011731746992),(1445,124809201172684),(1446,9408852906269715513494),(1447,127008761372838),(1448,1153054011597529264),(1449,12685009068),(1450,59379332644893),(1451,1031441424804364421),(1452,1108016912255041711),(1453,1040435979809628310),(1454,9408852906269715611798),(1455,490943490231140372),(1456,1107986125593821247),(1457,67077457747997),(1458,544992186539229222),(1459,1071978770998018193),(1460,1085491219751551112),(1461,14228299911),(1462,74357424264358147099312296),(1463,1099010815599329485),(1464,46734747541533),(1465,17181909217),(1466,8892371098751481217159),(1467,633902378211998707192077582498),(1468,126450682830909),(1469,77380661402821421431185430),(1470,77380661402821424854696098),(1471,140754199961781),(1472,16712081633),(1473,136905574113505),(1474,508967237945434150),(1475,959366238378991749),(1476,8855464075059792781364),(1477,35737819324452),(1478,8855464076159304409142),(1479,8855464092651978825812),(1480,1080990369707925609),(1481,9408924968811891458255),(1482,100061397295158),(1483,108307734503444),(1484,9408924972111030050985),(1485,1098981675319574661),(1486,1747442840008957956),(1487,486445941139406884),(1488,2150158271677774314969489882882095),(1489,53332018757661),(1490,139646433140757),(1491,382843355748802580),(1492,1787965339640979460),(1493,123314603042287727034376258),(1494,62129588469808),(1495,1040450275071107208),(1496,490942942623146004),(1497,47832917008403),(1498,4161200147),(1499,436884902144081949),(1500,572010485097603104),(1501,1085491219550224520),(1502,981897982156128310),(1503,631422266524079377970911060130),(1504,1823994134915096582),(1505,572019282063188035),(1506,572019281996062790),(1507,119860593524800),(1508,69822679752751),(1509,33853944789819434383802372),(1510,1144034165945630846),(1511,508960090381459488),(1512,32946955205141837599883270),(1513,98962288320564),(1514,123157382668340),(1515,544997684097597508),(1516,125351909720131),(1517,53332018855968),(1518,876604),(1519,69826572492860),(1520,8412670130559130435644),(1521,4169432590551452655652),(1522,38085074315869460290191404),(1523,876636),(1524,262472003711304727738079264828),(1525,53881573171255),(1526,6174507067),(1527,6174498845),(1528,9408965508355497582782),(1529,1117010915222388856),(1530,69827176046639),(1531,1116962534630006849),(1532,9999482888),(1533,81920126541909),(1534,277330608654923736974124138512),(1535,127008492937429),(1536,311992928832482594397054402592),(1537,1108007568553975958),(1538,58830852235300),(1539,1040435979809603750),(1540,262462330902642123870004674578),(1541,2398355982998862823446),(1542,50581897322528),(1543,57181383303245),(1544,6174548027),(1545,5704917069),(1546,122609975935040),(1547,135802303979684),(1548,1324114369768120326),(1549,544994935452770340),(1550,262473817100029646078455365636),(1551,3837386691975785865248),(1552,9408924972110761820336),(1553,486445941273698372),(1554,468429892825489444),(1555,8523702366),(1556,76775645023141754001875113),(1557,2150158273189152981948456065581074),(1558,1148550411634622679),(1559,1085476375001964680),(1560,572024229395554336),(1561,57181383041069),(1562,69823350923296),(1563,486445941139210300),(1564,108312969494662),(1565,3837386693622905561120),(1566,77078245489489180878422206),(1567,9445881516150522241214),(1568,127008023158934),(1569,9076766447803705073727),(1570,972895727079120967),(1571,1004420928699269172),(1572,136348636741648),(1573,69826572509246),(1574,73752740119740881854677140),(1575,981902929958592674),(1576,8486529173794392449040),(1577,2271899778577775274351287710793772),(1578,277332120402588641210264829996),(1579,8892398111549998530696),(1580,572024227247915055),(1581,9408947495606859612326),(1582,571992890025566240),(1583,1085494518957400239),(1584,981902380337037398),(1585,9408924972110560551062),(1586,136347495702621),(1587,9408947493957323702462),(1588,972895731106373767),(1589,21103644601263457654040081686669410348),(1590,50583642480708),(1591,1040450275608494216),(1592,1117025213370474616),(1593,15034196175),(1594,4501478487477516410962),(1595,9408947495606859612358),(1596,544996034964398118),(1597,136347495620693),(1598,9408961006405741690977),(1599,77380661402831873436385442),(1600,67076719386653),(1601,631423172812575185825494114417),(1602,136905574113495),(1603,1031448024491663570),(1604,98964234666091),(1605,163425616602537183589726994436),(1606,436895898266763281),(1607,53332622442525),(1608,134153036390452),(1609,1121523315238346888),(1610,8523395679381877997718),(1611,959366236432547868),(1612,8855419053362740609158),(1613,7859209291242790887558),(1614,118211795656837),(1615,972891882479747205),(1616,7248552027),(1617,62126769414176),(1618,1040453574210543639),(1619,55531511914501),(1620,8412688191692588777604),(1621,74357461319984127709347974),(1622,118761216065669),(1623,8412688191693260423366),(1624,1121523316177797284),(1625,12684460124),(1626,633902378359595187678180262094),(1627,8214690355266556165292224770646037),(1628,999917878961954951),(1629,47834460635158),(1630,140202162446517),(1631,8818579613909079687364),(1632,633902378359595188227398795426),(1633,1148554810553671896),(1634,1121520016703504567),(1635,67077457584181),(1636,5704925213),(1637,1080987620258488526),(1638,2271899776764091374508365482336317),(1639,1031443076219043987),(1640,5172623588277066710133864779817122),(1641,468429893160902701),(1642,1099005318040944804),(1643,98531513050719486512644174),(1644,981902380739747991),(1645,17181909205),(1646,6778691661),(1647,55531511849020),(1648,53332488609824),(1649,792726454291169289),(1650,463906499438460975),(1651,17614360195764928077450771906454241284),(1652,4058752127208975163439),(1653,292766964148076561),(1654,15905554492),(1655,436900846606229533),(1656,69826572509278),(1657,1035950524204638342),(1658,9187451443338951557268),(1659,572019281996062768),(1660,4169432590549506334773),(1661,572024230469156911),(1662,1153054011127603376),(1663,508962289404616757),(1664,1080989266169765993),(1665,140204444623064),(1666,4169450606599229276177),(1667,4685945928214611927122),(1668,2150158270771006118245676865667116),(1669,5152341178370925294362630842646726),(1670,36573585126071832366555191),(1671,1080990365681393769),(1672,9003096601389706944685),(1673,1062976521022120100),(1674,140204444647665),(1675,1121526065091354820),(1676,1013430876934627488),(1677,959366237707739270),(1678,8892371098751481864388),(1679,1108005919353659542),(1680,136905708437719),(1681,77380661294713593589498018),(1682,9224493560170953719986),(1683,69824693051421),(1684,508966138433806372),(1685,53332421566496),(1686,77077544220450713630974114),(1687,9445818456959444770976),(1688,15053034108739421585474),(1689,5839020087),(1690,125352446664771),(1691,5704802357),(1692,9076798003793396162710),(1693,75566940623003906559590578),(1694,1116972981131706488),(1695,17114800353),(1696,9003002018649834406021),(1697,9187469459386929922181),(1698,14227628085),(1699,69824693149725),(1700,53332488618013),(1701,6510256195),(1702,9002898420463094104198),(1703,436896996302168093),(1704,53330676203540),(1705,8449559153044570308740),(1706,118207633948726),(1707,6641377364520427208759),(1708,1085491219751534728),(1709,123153825849411),(1710,51682885673015),(1711,1153061708514443439),(1712,572010484829167648),(1713,4990042280206309504215136603504776),(1714,5839044627),(1715,9445818456959444811991),(1716,382841706145816605),(1717,130857387614374),(1718,990910679572979859),(1719,1040432130579267720),(1720,1031443076219551892),(1721,544997684567384131),(1722,8302034753247350751377),(1723,8302034753247350358161),(1724,571992890830938144),(1725,436896996301971476),(1726,8523368657784918950023),(1727,136904567357623),(1728,571992890495352854),(1729,7342610376390283010182),(1730,1153061708514320574),(1731,30240126771220),(1732,3691421725),(1733,123709488226487),(1734,69825162911797),(1735,1103503968993730758),(1736,3557179421),(1737,35737819324445),(1738,9002984002601856114836),(1739,572004985794388021),(1740,53330676531253),(1741,1076417492459208774),(1742,9076798002144061571207),(1743,1121518367436087431),(1744,8707894634869595381927),(1745,16712106199),(1746,9187519004480523124904),(1747,1121530463808921815),(1748,69826370871355),(1749,1153058410315161816),(1750,633893310309008307954044551222),(1751,572019281995767863),(1752,1099008066820260053),(1753,1153054011731288209),(1754,572010484829003831),(1755,572019281996030039),(1756,35737349390365),(1757,972894631460708550),(1758,1035953266741813315),(1759,9445881516150320914622),(1760,571992890495205405),(1761,47832446959624),(1762,35738289143837),(1763,4362584093),(1764,81919455436868),(1765,810710059696160785),(1766,1031448024491663508),(1767,77380661308244735987212496),(1768,35737685082148),(1769,98961751285789),(1770,136903694934197),(1771,16711868597),(1772,9445818456959444811989),(1773,13503584177088541343783),(1774,1148555359906676919),(1775,1040432131183288470),(1776,1315079681447600149),(1777,1031448573777354885),(1778,136905708314849),(1779,382851049645481989),(1780,1031424932129833108),(1781,9445881521099398504638),(1782,98410653196324),(1783,1148550411634393254),(1784,2576128490155799620174094440783916),(1785,2576168108166656024956687278940204),(1786,88859885128367218314625030),(1787,1040457421293019305),(1788,53332018757692),(1789,123709689569415),(1790,51682885484599),(1791,53332488618049),(1792,54408045217307422656348212),(1793,391858251249369095),(1794,572010484829167638),(1795,815248301188522150),(1796,3099395315890183536646),(1797,6308945939),(1798,140204444647649),(1799,105007723020320),(1800,14832099388),(1801,35738288914461),(1802,1148554810285105367),(1803,9194176532),(1804,75320908816404),(1805,815244452427899013),(1806,35736074240020),(1807,53332018831392),(1808,100617059352726),(1809,140754200305877),(1810,69826371133527),(1811,17114800341),(1812,15089936610131060293671),(1813,572010484829167671),(1814,53332153114644),(1815,454899300049461268),(1816,1040435979809628329),(1817,311992929976338370547801489474),(1818,76771438557433324471173196),(1819,9003033546046249164948),(1820,66498779337645340180627590),(1821,1085491219751551172),(1822,2150183031687485842189613885603844),(1823,47832447107091),(1824,67075914219597),(1825,59380137951261),(1826,62129320009764),(1827,35738289135648),(1828,15503482966),(1829,508963939276062756),(1830,35738154803217),(1831,999917878961578119),(1832,1040455223477985427),(1833,127008694296791),(1834,69826371084375),(1835,572017629976780822),(1836,3763487110841554223108),(1837,2576128491667288936085707345477676),(1838,1022438075987951764),(1839,262463238002880242658658484246),(1840,1121530462130192438),(1841,30830043577577798159613956),(1842,8486529194685113376822),(1843,7896165820435117408342),(1845,1747451633954234372),(1846,152464114477142015958780054190553332850734),(1847,1117016417612955768),(1848,628946386445504106124769886382),(1849,1085498366040055973),(1850,2435051291319650533380),(1851,876597),(1852,32038674285319895036256262),(1853,136905573982391),(1854,98960409002017),(1855,1008926177124515936),(1856,262474421489161483201370275844),(1857,53332622712861),(1858,572013781216305199),(1859,999917878961954963),(1860,121501739794500),(1861,96768366002309),(1862,14227513365),(1863,4686022496006420889679),(1864,7248289851),(1865,1040455773166313607),(1866,119687567288493311217205314),(1867,13503521126143398363185),(1868,75262642858011976906588310),(1869,5704687645),(1870,77078245444448234050519202),(1871,8117540287063663362181),(1872,8117526774614708363397),(1873,47832917008437),(1874,9076838540037124972679),(1875,7181320242),(1876,123315119627687931564097602),(1877,1071983720276615337),(1878,53332018872340),(1879,4685981960860726730799),(1880,69825498636350),(1881,69825297096763),(1882,1148550411634647238),(1883,1031448024021344392),(1884,9408695262138332397718),(1885,1148522920622260288),(1886,32040297760945562395926534),(1887,14610298739071461736514),(1889,1148550411634647206),(1890,572013783364026447),(1891,7248535643),(1892,4685972946511357853718),(1893,8449599694789077630998),(1894,53332488618001),(1895,132506520756388),(1896,1099008066954502340),(1897,9445881521099197178046),(1898,51682885427238),(1899,126450682994709),(1900,549493036447842323),(1901,32039965665502442018947101),(1902,69521536604025633131798580),(1903,104465886945415),(1904,594279228904221104729859915912),(1906,2150170653798360943369593620054020),(1907,247613699965983328697571246086),(1908,35738289086512),(1909,33853833920188962826453008),(1910,311992929976338370547667230786),(1911,123314603042287727302688800),(1912,14905446628856175190060),(1913,136347495669845),(1914,1842020080779714564),(1915,1144038015041675390),(1916,1035947774888738918),(1917,9076622340864583655447),(1918,9408924975959790854352),(1919,7248240693),(1920,262460819450183652363227676676),(1921,53330676531248),(1922,32038674276312695781498884),(1923,7248502869),(1924,628948804112653380494432280628),(1925,2150158270771006118243477641109550),(1926,1652879341253935148),(1927,119860593524764),(1928,62126769553453),(1929,76775866167869817178062974),(1930,47832446869511),(1931,9445746397716004733073),(1932,1040457421158785193),(1933,1148544910854865062),(1934,5839167552),(1935,9408956494009484279928),(1936,9371756706652786171986),(1937,391858251249393671),(1938,123151745458197),(1939,981897982156111924),(1940,9003096601389706879145),(1941,1085493417432424617),(1942,8523143429417253658706),(1943,17593662578695),(1944,139646433157205),(1945,53331683287072),(1946,140202699489448),(1947,77077913330979720920457388),(1948,819754093932625941),(1949,9371981942711529709673),(1950,8449500591400772173878),(1951,454899300049502253),(1952,55531511709741),(1953,866587045224723684386174132279),(1954,1143983580289581109),(1955,59379802447925),(1956,1324114371378864147),(1957,1031427681043259561),(1958,67623992074276),(1959,105015642783906),(1960,2150175607069896720337864199553028),(1961,6241820736),(1962,990910679572848773),(1963,140198672515126),(1964,1040435979809603753),(1965,604169449632310621236034855013),(1966,1008906931979452512),(1967,1026867448915394565),(1968,1842018981268070406),(1969,1031441426616467592),(1970,4686022496006420889647),(1971,262470492295739762522475110406),(1972,74356280534697629862477956),(1973,59377990410260),(1974,1153054009516753069),(1975,1035897740129378369),(1976,123151745474645),(1977,3837386691973973352455),(1978,127006881923183),(1979,140754200338615),(1980,9003092097789073129668),(1981,140754200355045),(1982,3136216737647807332357),(1983,69218973125743050730143876),(1984,1335409),(1985,8523413694878892556457),(1986,15089828501748025819153),(1987,72846303851796762539081878),(1988,1787984032748314628),(1989,1080989263015518272),(1990,495453140528324615),(1991,2576145826151573220057150113767430),(1992,1153058410179903542),(1993,418457889344036316109309911092),(1994,1076464776828543126),(1995,132506654990502),(1996,6510329948),(1997,1121515616441466934),(1998,125909249466501),(1999,8855464099249048592480),(2000,9408879909722651959458),(2001,1099005318040723589),(2002,130857387548838),(2004,1035953269896061033),(2005,67703757040556258896658487),(2006,8855473082259047522356),(2007,72846303851796762539081751),(2008,50583374045252),(2009,2576128490155799620174094575067180),(2010,959367338091946117),(2011,69826370822199),(2012,936862535100989575),(2013,9187577550725990121598),(2014,69822218352273219801628804),(2015,1130507972356915350),(2016,136347495440417),(2017,123709689569413),(2018,1031443075212312709),(2019,114362498449417),(2020,7674728292422779461664),(2021,10939441173),(2022,8486529193585601749044),(2023,15089945617330784911409),(2024,92365151445074),(2025,124807321936022),(2026,1144014372185055295),(2027,65289668987529132960546832),(2028,35735604461585),(2029,1080990362527146012),(2030,29139474219027),(2031,47830903455763),(2032,2150185501824687082370019671310342),(2033,1013431426489106595),(2034,8302025743848468381841),(2035,604187283170069174885906292932),(2036,8449626720235536687237),(2037,135252212474006),(2038,9076653868810755031091),(2039,62129185456179),(2040,3763563672035219521540),(2041,508963937866588197),(2042,1040457422299537541),(2043,69822513563232643302219912),(2045,14905446628856040898589),(2046,32989308690452),(2047,1040401338749952055),(2048,8523206479811566821428),(2049,4685932413567103328260),(2050,292763115857379348),(2051,138849662396997036723977615920736845840388),(2052,53330676531260),(2053,69822218401793570960498740),(2054,51683154124822),(2055,69825095983126),(2056,756683909819277361),(2057,1076480171736342663),(2058,990910679573102613),(2059,9187469461036398715076),(2060,1026887242675462247),(2061,29139205857288),(2062,436884901539848214),(2063,77380661420846272550281435),(2064,10805747734),(2065,98966181159044),(2066,65894242622850078675615876),(2067,122106193731488467680346156),(2069,508960089374457885),(2070,66800826311576018872311944),(2071,860240859504279581),(2072,69823768085966836678950964),(2073,92365486825505),(2074,122105677222655503660146720),(2075,270233571774644229),(2076,4169432591651232735311),(2077,17046528094),(2078,1085497266528452719),(2079,262474119405294048980687765580),(2080,1143967638042107932),(2081,436899197472735261),(2082,572019281995980887),(2083,122105677222655503324413981),(2084,18777495598732707710884520402922766365),(2085,2292174748450641606618551853170694),(2086,18777495616067495112125664433872830493),(2087,1842008535035191302),(2088,968372886065676340),(2089,3874280177923510427670),(2090,1035953266741813312),(2091,65894242622850079749456006),(2092,1080990362527146048),(2093,15369674915),(2094,262463238002875734110222065670),(2095,468430990323638319),(2096,118761216049287),(2097,9076838520244908998791),(2098,132505782591621),(2099,56631157776391),(2100,1080933736537448515),(2101,33249297426088228964261943),(2102,1108005919353659539),(2103,18777495591301440291835475201387315209),(2104,8302034753247350751265),(2105,69825297080375),(2106,1080995317645107374),(2107,1148541614467727558),(2108,1108003718115508287),(2109,8302021240249244057760),(2110,74357719596934550942761128),(2111,1153045214564941969),(2112,74356280566225577106915463),(2113,1108009217821393103),(2114,8117540287063797563573),(2115,68010121102126211715580016),(2116,572019281593229374),(2117,7932987261437885997188),(2118,2576128491667288936085707815362606),(2119,14610298738520363483168),(2120,98960408969248),(2121,32040260876468462656159764),(2122,32040223973969267557703701),(2123,123314344747336098625716290),(2124,657599221734318173),(2125,963836847690784832),(2126,4538408008819061309486),(2127,14966317166),(2128,136905372737751),(2129,1031432071169875988),(2130,9408843898519966613556),(2131,2211045119104011747347490360803356),(2132,572017630178107414),(2133,55011511845290076996640831),(2134,65289853238753650522161189),(2135,1148540514956050595),(2136,923327541929648231),(2137,2150170653798176453410861072367660),(2138,50583239622676),(2139,1144032512986611838),(2140,1098995418006036541),(2141,105009870544949),(2142,9408947486809692741782),(2143,16375898164),(2144,77379554490088964776173728),(2145,15905841244),(2146,46733270949908),(2147,1148536114761842854),(2148,486435493631197205),(2149,62126769537041),(2150,459414996452302901),(2151,1013430876867133585),(2152,9187491980683735875782),(2153,6198754589239519977489),(2154,6715425560586554433588),(2155,8892344073304956895284),(2157,62129185718355),(2158,9408960997608574828742),(2159,1031424932129873981),(2160,65288635654557348558962711),(2163,62129320009796),(2164,810701265549566004),(2165,136905708298456),(2166,1121527164602876001),(2167,98962556485665),(2168,810701265415307316),(2169,594281042182297085474839011380),(2170,121508115505217),(2172,74357129229051205103542439),(2173,67103426741923787264245910),(2174,609133602681357481412095959123),(2175,32039153918684608174850087),(2176,1153061707440652433),(2177,896276805966422117),(2178,1004420926484234292),(2179,5192893613644031880426395111161908),(2180,77379554490087313092378676),(2181,572010483352567863),(2182,118209782268051),(2183,8449568166842706763911),(2184,17614380564842423958690922368594124804),(2186,8154433765863354073140),(2187,75263823593770421912248452),(2189,68010231796105301280063540),(2191,340319257460483986281934957250008562458758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720984 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12346a1911707a5 0x320c5ea4e698872 0x311c01e887110da 0x1b748834c83897e) (w 0x12fc01e88710912 0x320c5ea8ec1988e 0x13942304c838746 0x21b42e18c37066a)) (q (w 0x12245ae8ec101da 0x1f7456f84d710c6 0xfb401e88710872 0x311c734886f0746) (w 0x219442c8801097e 0x3a72272cc830cc6 0x405408a49919322 0x12fc627869b223e))) (q (q (w 0x1f740a484e51002 0x19d46ce882910b2 0x21c45ae80ed188e 0x2f542448439007a) (w 0x1396270911a8913 0xf261e483d10a85 0x31021e8c2230c05 0x2572301c3492116)) (q (w 0x7c410c495d87b2 0x3b408c4219856a 0x67c70d89fe97ab 0x18f462d49ff82fe) (w 0xa44c34c478c82 0x1fa2560cac101aa 0x84c7864c5b81a2 0x395415085ef1d66)))) (q (q (q (w 0xcf2641c69109f2 0xdac7524e1b8056 0x110c4e64eb38cf6 0x1a7e221869e939b) (w 0xa8a760c3d10b35 0x19ec0d182970446 0xa5e15a89a28447 0x2e414b80bf16b5)) (q (w 0x2cc5ad42978cca 0x196c15b82bb1346 0x96c2a8867b052e 0xb643f342978cca) (w 0x7fc53542b59122 0x68c0ef81850ae6 0xa5c00e86650aa2 0x96c059829e8577))) (q (q (w 0x9fa15dc67b0576 0x19940c2857303fe 0x77c07f822283ff 0x7414b82bb03fe) (w 0x3aca111c25b0aa2 0x3e7419742978aa2 0x166c2cc8169034a 0xaee11185510cf6)) (q (w 0x15dc0228eb30659 0x96c2a8818503fe 0x1e42022c2230cca 0x88c14b8b5b9f7a) (w 0x32ea14bc5511f3a 0x5b41ab89751df6 0x3e045088819102a 0xaec2ee829702d2))))) (q (q (q (q (w 0x96c33d857d0aaa 0xaee3328d10852f 0x28462bb8abb0659 0x61c3d5c22d0f55) (w 0x2d6a508c6651422 0xa5c82d8eb31f3a 0x3a9214bc2230aa2 0x17621b7c67b06de)) (q (w 0xd442b980150bea 0x19942a8832d1872 0xd44584857686a3 0x68c02281df1436) (w 0x167c6fb859902da 0x88c332825b0cf6 0xd9c2a8829706de 0x3e044174045852e))) (q (q (w 0x68e33d906282db 0x217c437805310c1 0xfe01f83d48447 0xa5e21d8a9708c9) (w 0xd4659181d70d41 0x18241f284a113d5 0xc6435f86bd0412 0x1a4466383c117ba)) (q (w 0x153a1eac2d313ae 0x269a350c4e109c6 0xd1c56e4a1b84c2 0x10641c64add8cc6) (w 0xee44c74b098682 0xc8418d86b1040e 0x2a4a591cc0d1822 0x1aa43568a93854e)))) (q (q (q (w 0x3b54239820b0c62 0x30625adc0f71bfa 0x21b2394c35f0e52 0x582688c86517ae) (w 0xf044f4416181a2 0x1a444eb86ab13de 0xf9434886ad0942 0x8b24f4c9750542)) (q (w 0x19940c3827b04be 0x2554417418784ee 0x199c400482f9f02 0x40246cc90b912ab) (w 0x26e60a289b89d4b 0x255685c82d312a9 0x4c00e82d90041 0x5240104ee38032))) (q (q (w 0x741758ee30636 0x3b8e40480190026 0x376e5b28ddb1299 0xa3c01380591595) (w 0x2b2e07b830f1272 0x3dc1878581051d 0x34ee3318d3a9df7 0xa327c0c6752179)) (q (w 0x1b5a60cc28b1832 0x366e347862f1b36 0x3c327d3c4411021 0x1aaa7dece971792) (w 0xc6616b831903ce 0x3fe6150821312d1 0x402627084e3111d 0x69a80ac0f7051d)))))) (q (q (q (q (q (w 0xfec33d8065043e 0x265a032c59901d6 0x14342bc41a78cce 0x15e60b38d82843f) (w 0x25c24cbc2670149 0x19b42cc4971892a 0x1a9621f86a49b07 0x252814c15b219d)) (q (w 0x123c68e50638932 0x268614189a09a3b 0x1f021b6c36d07ed 0x105c81843f78cf2) (w 0x2a4e2d88a928f83 0x3152394c0590e51 0xec48434c558b66 0xf0e1e683c2a063))) (q (q (w 0x302a1e6c0c91fb9 0x71c5d04c0b85e2 0x29be0b58a6e838f 0x39b2308c5ab0c21) (w 0x2f9c84741c7838e 0x342e3368d0a9743 0x1d4202ac5a700a9 0x5448264751984e)) (q (w 0x2c8e5f38b229cdb 0x32ea7eec4211841 0x11341de811713da 0x220a4f6c973085a) (w 0x355e2db85b51aae 0x249c00183df13f5 0x428a826ccbb13da 0x421e06c8b97972e)))) (q (q (q (w 0x7fe0ff824d1405 0x934183c9b3060d 0x3c4378887312f2 0x413486680ed01ea) (w 0x2e5c1de84c71136 0x34dc2168973089a 0x22ec51e857d0aaa 0x421c82c497984ce)) (q (w 0x41324bcc05312f2 0xef42b08ee701ea 0x2f74139826f12e6 0xb4c06c8a7701ce) (w 0x14c69b89791f16 0x3dc1018b8c8ac3 0x1f324bccb9101da 0x54c1c38ebd0846))) (q (q (w 0x45c08a806f00a2 0x113419a83bd098e 0x15f47c5842d12e6 0x249c1ef83571722) (w 0x15845c489791976 0x244a3e6c0531176 0x1b8275ec8ff0b56 0x131c78b8e330d66)) (q (w 0xcd422584bf1dcf 0x1f4403d8423070e 0x19fc29185ab19ba 0x136477347d189da) (w 0xe1c19a844b097e 0x1f443e4807b0846 0x4640a281531d7a 0x35c0658e5900a2))))) (q (q (q (q (w 0x13b41ef87cd064e 0x25e465d892706ae 0x3e2c5c88b890afa 0x19fc21680530a46) (w 0x1ef23e4c5611176 0x1acc7ff86e120fe 0x1e2408c84ff02a6 0x131c71e874500a2)) (q (w 0x35c06584bf09b2 0x10b429189730896 0x249c1ef84ed064e 0x1ab23e6c67f1976) (w 0x18cc14781190626 0x3964501805900a2 0x2c406b80cb0892 0x1f3419a8f1910ae))) (q (q (w 0x249c1ef83270aaa 0x32ec1ab8df70afa 0x32c0ff85d88627 0x15cc1a180c501ae) (w 0x19940c08f190162 0x154418988591e7a 0x1f242b088bb0afa 0x7fe65d8357064e)) (q (w 0x1643c48f43051d 0x13642638e3d0e8a 0x249442083df064e 0x31406b80cb0372) (w 0x32ec2aa8053085a 0xc4e0c08665124e 0x113425483bd2099 0x41647d6831312e6)))) (q (q (q (w 0x14c291892703fe 0x15542b088bb085a 0x1143ef41ff8f92 0x14c57f80f71fb6) (w 0x67c18343138f92 0x98c7d187aa860f 0x3acc18386450f13 0x3f6c2a8831310ae)) (q (w 0x2bfc0ff80ed01ee 0x1f242b088bb00a6 0x9fc19a8dc883ff 0xb04126890919aa) (w 0x3a9c2d486650302 0x7fc489886917ba 0x14c45d85610f92 0x31413e41ff885a))) (q (q (w 0x3e740ff82bb14de 0x19940c08f190aa2 0xc1e78c833512e6 0x288a189c4fb0e85) (w 0x6b476145618a0a 0x433444541ad9842 0x6543ef47c990e2 0xc4a3e6c0d91d36)) (q (w 0x1a446ae81b109f2 0xc4e002886910ae 0x1e6c0cf87c90f9a 0x15f42aa86070b5a) (w 0x7fc21081ad060e 0x13ec79647cd80a6 0x29c44418a5b1d7e 0x10b4002831301b2))))))) (q (q (q (q (q (q (w 0xd5c7d78cba8fa3 0x1dcc3cd87d11bee 0x14c2aa86070b5a 0x2c3c45147d18afa) (w 0x1f343e8884190e2 0x59c0b7817d035a 0xc1c0ff84210cfe 0x1f365cc8840835b)) (q (w 0xd5c2768a2f1779 0x3ad451184b90ac2 0x19fc41787cd0f92 0x3b3c18385510afa) (w 0x1f7a0d6c1ff035a 0xc1c18985619d36 0x181c2d6879b035a 0x15f4029855503fe))) (q (q (w 0x6b418980d9032a 0x181c2d6879b060e 0x15f4029855503fe 0x3b47f6863a860f) (w 0x1a444ba8cbb05d6 0x3aac1ab85dd085a 0xc1c6fb819f0cf6 0x16b43cd876f035a)) (q (w 0x15540ff860700a6 0xfc76741ad8afa 0x2f9c84a403f8ba2 0x20e2183c44b089a) (w 0xc4e3f08a3d172e 0x1dbe3a087990b59 0xc4a3ccc5b11911 0x13e427d830709b6)))) (q (q (q (w 0x19ec34881b1167e 0x15442aa842d008a 0x93c8004313835a 0x3afc3b5863b1e72) (w 0x1a44002857d0aaa 0x112c4b983131aae 0x1704768479b885a 0x2cfc81f863d1e0e)) (q (w 0x10b443585510afa 0x1f2427c876e8f93 0x181c029879b066a 0x142be855503fe) (w 0xc4c6ab86910362 0x1923b7c42d10d6 0xd0c25a406586c6 0x1e6e7ff87e0896b))) (q (q (w 0xc05489fb12e5 0x242c15489ee8f93 0x18ec3e487330f9b 0x1d0c3b4876b0f4e) (w 0x220c439876d0e8a 0x15f40ff86070f36 0x127c18384db000a 0x10b434881b110d6)) (q (w 0x1d1681d903e8e67 0x2852032c5f500c9 0x2ef45e382f30522 0x10843a284ed00ca) (w 0x14359857d03fe 0x10b443586910362 0x3c1c0f68c8280cb 0x1ccc032839b01ce))))) (q (q (q (q (w 0x99c33284b510d6 0x181c21683130ede 0x15442be855503fe 0x33346364065835a) (w 0xe4c26380e71e0e 0xcbc75a4291885a 0x2f3400f801b002a 0xc4c25c88548627)) (q (w 0x20bc0d6855103fe 0x85c83e439b80ca 0x21c2399c6290b36 0x199439985f31e8a) (w 0xe6c2e884b50c7a 0x15440ff8421085a 0x3bf21cdc065035a 0xfc25f8f210be6))) (q (q (w 0x8fc18983430ba2 0x10b41cd80450cf6 0x6b42a881ff0842 0x407a01fc065105e) (w 0x3d82189c6dd0d36 0x1e3c22686331c06 0x38d427f84d91c82 0x148c6ae8cbb07be)) (q (w 0x222c07b88c9085a 0xfc18988548737 0xfe0ff81ad00ca 0xe74058835b1ec1) (w 0x2852032c89b1132 0xbcc48e8efb0b66 0x2c9c14641ad80a6 0x14c44c858100ca)))) (q (q (q (w 0x3dc65d83df085a 0x35c4f640659aba 0x16041ad8e3f157e 0x3dc65d8d5d00a6) (w 0x155429187ef09ff 0x19457f849f007e 0x2e54002849f007e 0x51474485468e67)) (q (w 0x15d419a883d063e 0x2d44113824303de 0x9623a2c3030ba6 0x18ec84387c90f9a) (w 0x1da43b587a71132 0x21ac1ce876d0e86 0x22d448886910362 0x7fc303842d1212))) (q (q (w 0xa0c24f803f0aaa 0x423448a42598e66 0x17ac2d98741164a 0x21a486f8bdc8edf) (w 0x1dbc4a0479b909a 0x2a2c2ba476f8ed2 0x39c23e6c1810372 0x1f343dd82451006)) (q (w 0x17040d781450fb6 0x1dbc16b8e4d0252 0x155430390870f36 0x21ac57f86910362) (w 0x1704094476f885a 0x1e6e7a587cd0582 0x10843f1876f0fc1 0x1ccc1d4803f03fe)))))) (q (q (q (q (q (w 0x1dbe24f8aff04b2 0x14c3b7857f12d1 0x9667988259085a 0x1b441758ee30e89) (w 0x1b7433b869b0a0a 0x1084216873304b2 0xc0c5bb425983fe 0x215c5cb88728aff)) (q (w 0xe1c1ab8aa31e72 0x3b3c0c083430366 0x1b74148839a8e67 0x1d162aa81ff0c0e) (w 0x5400d84ff0f2d 0x9d477c8bbd003e 0x96401f85231e62 0x181c2aa829119fa))) (q (q (w 0x21ca13ac74503fe 0x2e82032c00500ca 0x54c3b98c0b1d7e 0xf7c48487cb0b5a) (w 0x3dc6ae8a9109fe 0x13fe148842d00a6 0x143c0a989890da5 0x13fc5de87bd0bf2)) (q (w 0xfc2918f3100ca 0x1554148800504b2 0x91439981ff0c0e 0x7fc2108275044e) (w 0x2c9c74042758e8a 0x160406b80cb051a 0x14c1488cbb0162 0x212c42680f7085a)))) (q (q (q (w 0x7fc30382751076 0x2c6002803f0aaa 0xc1a13ac2d71c99 0x1a440d8886b12ee) (w 0x15540ff86070522 0xfc03281ad085a 0x181c2aa8291000a 0x196058869103fe)) (q (w 0x3be2058c6770afd 0x28840c285f91d9e 0x226484388670162 0x209448886dd0a26) (w 0x96401f81ff0842 0x3b3c2a7403f80ca 0x2d442fc824303de 0x13fe21085d31442))) (q (q (w 0x42c41d88ee31b7d 0x2d4227fc4ff0162 0xc0a287c5d30486 0x144c27f457f9dc6) (w 0x19412c81ff1e62 0x3cc201fc053007e 0xfe0ff803f0dba 0xc1c26d90870fb9)) (q (w 0xa4434881b110d6 0x1e6c2aa81ff0c0e 0x1f84216803f00ca 0x6c4435830709b6) (w 0x15540ff86070522 0x1f6c01f842d0d22 0x6c4435830709b6 0x181c01f82910d22))))) (q (q (q (q (w 0xfe216855503fe 0x3f1a032caff0fdd 0xd5c4b98117066a 0x1ec62842599976) (w 0x3ea47e4838702a6 0x41c408c44ff86ae 0x1022d6c06f06fe 0x91440180a30786)) (q (w 0x54c2a38c510dba 0x1067d48421028a 0x3d8472c90190739 0x16b4020811900a2) (w 0x112c25f84c709b2 0x35c06584ff066a 0xc9c1ef84ed04b2 0x10b42238cbb124e))) (q (q (w 0xfc82a81ff0842 0x3a9c1ce404180a6 0x3c407b8ef51916 0x16dc0e48cc701ea) (w 0x72677a839d0b62 0xfc06b8f5f12e5 0xa442af8c6c8787 0xa4602984c71e0e)) (q (w 0x1a4412d89611e75 0x3374720844d12ae 0x279431644ff89b2 0xa04121868f1f9a) (w 0x19dc28980b10eee 0x21ac79d86dd0616 0x39941e184ff0392 0x10b402080ed01ee)))) (q (q (q (w 0x36f47d488210842 0x14c01f90550522 0x10657f81ff0c0e 0xf5466385cd0351) (w 0x144c51143c38d22 0x151e683830689ff 0x1cfa2d6c9bf1455 0x1a440948cc7058e)) (q (w 0x7ac594880a8e67 0x1ccc35385cf03ce 0x1dac3cf863b0f92 0x6b475f87410ed2) (w 0x6c42a3889711fe 0x10b4148886b0d22 0x2bc12c41ad80a6 0x1f7a054c80b0152))) (q (q (w 0x72465d8357115e 0x152c2ab897301ae 0x33744358aff0c76 0x1a440298fff085a) (w 0x2a474b8974815f 0x1da43d383c30352 0x10b443582910e86 0x2a634888e719ba)) (q (w 0x1e644ba82eb1c61 0x2bc05485b31106 0xa442be86911ffe 0x181c57f87e30fc2) (w 0x22ec02081ff0842 0x2a445881ac8153 0x15f401f81ff0c0e 0x85c2cd40a98082)))))))) (q (q (q (q (q (q (q (w 0x2be339864f1452 0x13b41818d5d10fd 0x288405784bb1da6 0x241c2f986dd1842) (w 0x20bc01f81ff0842 0x12ea01fc0410152 0x1b7461080af0a26 0x20bc0ff84210be6)) (q (w 0xc7a0d6c0410152 0x3d3c1cd41c982a6 0x6b41488041105e 0x85e0ff86070152) (w 0x148c44587871ab9 0xa44464891b085a 0x2a466e81ff0c0e 0x38c4420403f807e))) (q (q (w 0x6b442a8217007e 0x6b605480410cfe 0x228c5878e0710e1 0x215401f8243033e) (w 0x2a402081ff0cfe 0x1b74510403f835a 0x1040d6803f0be6 0xfea01fc1ff0842)) (q (w 0x11441c40418826 0x13e42f740a99076 0x6b675487ad073a 0xb7409481eb13f1) (w 0x4a4170877e83ff 0x7345a942179426 0x1a4c25086ac84b3 0x4640798f6085c3)))) (q (q (q (w 0x78c2b3439b8236 0x75c3008e9c8787 0x8c472f41d183a2 0x224a0ebc2f3140a) (w 0x104e4508891007e 0xa2a25dc34b0aed 0x11ca154c2a9054e 0x151e07b8a910d96)) (q (w 0x2a422abc5811405 0x2f1443f45678b02 0x12a44a945ef9116 0x1cce1ef884e8d97) (w 0x4ae095812d13ad 0x4b61ee83db12d1 0x195c1308f2903bd 0x82c109858e87bb))) (q (q (w 0x141e28390c08e7f 0x440868ff71eb1 0x1b6c36f8ec08023 0x126c346819f1eb2) (w 0x1d1611381b6821b 0x1dae1c183cb195d 0x1dbe24d86db2201 0x1dce21d84e1190d)) (q (w 0x13d43c3c587057d 0x1ca23ccc0f715fa 0x38fc5d98cbb0b02 0x1b4207cc05301f2) (w 0x252228cc69b0a32 0x13123cdcb870cb2 0x3437786f71d2a 0x1e9e3218812898b))))) (q (q (q (q (w 0x39b23e4c25b138d 0x46c03982392112 0x1bcc37a8bc10e72 0x28144d78bc91ff6) (w 0xb1416a80f301de 0xbcc0ab910b086e 0x1aa221bc283000a 0x263c52b87cb89a6)) (q (w 0x25d4163809b1f7a 0xa0c002857d0d22 0x79417989af1792 0x1f368858157140a) (w 0x1f363e684370fdd 0x3d6a3e8c5a71845 0x197c66148038b86 0x202e42f886f129e))) (q (q (w 0x13bc1ce8bab1e65 0x3c32409ceef09e6 0x209c4328ddb1876 0x3b41ab8115018a) (w 0x2ffc4a1847d10ce 0x304429784ed07b6 0x19d41f690f1181a 0xf424588711016)) (q (w 0x55c43484890872 0x2c8a1f6c86d10be 0xf6c277880b95be 0x55c42d852f0a66) (w 0x4a21f6c3ed10c2 0x3fe22e6c5cd19a6 0x38a43d6484189ea 0x213e28991088f5b)))) (q (q (q (w 0x129245dc6dd1bb1 0x108c6ba490b846a 0x245624a890b0f76 0x137416c87690e9d) (w 0x1d045ce474f8996 0x213e0a2884e924b 0x25062e18ca11755 0x255e267848910bd)) (q (w 0x14641218f6d1e4d 0x200436c8d8516ee 0x1cdc40949738cd6 0x25cc4368ca312f3) (w 0x21c417582ed05e2 0x1b1427688391b6a 0x21a442b885902ae 0x8ac781498990b6))) (q (q (w 0x391c7888978937f 0x216c42c89bf02ae 0x13c80a497990d2 0x3c02027c0f70232) (w 0x391c18f82350456 0x21a402780270232 0x216416b885701ee 0x216473e88590636)) (q (w 0x125c32f898d009f 0x166c1f9810c938f 0x26343208645115e 0x436338819f0936) (w 0x219c2d28de510c9 0x217c41c80a5021a 0x21a402789c70ce2 0x263486a8870809f)))))) (q (q (q (q (q (w 0x197442c89c7936e 0x217c32f89c693cb 0x279443285a5014a 0x216443488670936) (w 0x270c4db49c7809e 0x21c44e1c5130db6 0x126c086885705e6 0x19b402782eb10b2)) (q (w 0x2db2027c839138e 0x159c147410d96b2 0x159e17980f7085a 0x28aa027c04f1165) (w 0x428443048b387e6 0x19746d349c7809e 0x13c40f886093cb 0x27b63608734903f))) (q (q (w 0x5924f7ca490d51 0x33c20b2c98d033e 0x2f141ab90d109da 0x26346f2864310ca) (w 0x219c43884910cde 0x21844e3886d1e12 0x280e40f86db009e 0x2a14501891d10ad)) (q (w 0x1b6c43886911e12 0x21844e3886d103e 0xe32027c859009e 0x271e1a5881f80f2) (w 0x1202501c3fd1fad 0x182e828860b0882 0x182a50ac079193d 0xd5c1b48bc5220a)))) (q (q (q (w 0x1a0a305c66f10b2 0x120c28f86430dca 0x219a515c66f08fe 0x414451583670c16) (w 0x181c0278a150c17 0x182a50ac83110ca 0x2194305c607009e 0x16946824a2b9062)) (q (w 0x28ac03c8c9310ce 0x285420d87bb046a 0x170c42c804f10c6 0x358a20dc83110ca) (w 0x10fc337826b0326 0x218c42c88670b4a 0x11c1234193809e 0xd9c6278193071a))) (q (q (w 0x20c443282831002 0x64e03c800f0836 0x1b92135c57d048d 0x1954341847d214a) (w 0x1a0e337804f0c82 0x342c2fe86af0029 0x9ac43386830966 0x64c1c48349008e)) (q (w 0x13c431800f00f2 0x106c41886070506 0x64e41888650c16 0x9ae3488c810fb9) (w 0x13c20dc86310b2 0x182c68188708c17 0x218a0c9c19310da 0x218a305c04f21de))))) (q (q (q (q (w 0x1202341c04f12ae 0x19bc0278863154e 0x263408486430d06 0x20e40c988570c16) (w 0x354c01c89e08327 0x4454230460b8caa 0x354408c80c500de 0x13c431885902ae)) (q (w 0x1a0e0c9886101ee 0x215a357cca30e6d 0xcd432f898d0d06 0x14f452a8a028d07) (w 0x133c41c833510b2 0x13c431868310be 0x280e6b0887092af 0x218c42c81571a06))) (q (q (w 0x2184341885f009e 0x1a0e4ab886d0326 0x67c37286c9160d 0xa0c4c6868d02ca) (w 0xbc435741658ce2 0x59442b89790d5f 0x170c74890e710ce 0x21b440988390d06)) (q (w 0x2184434885b02ae 0x13c43188590326 0x25e417686ae82cb 0x5944328d7f10ae) (w 0x216c434886d1026 0x218c0ab819310c2 0x3ec20b2c859009e 0x197c42f86af899e)))) (q (q (q (w 0x36d44388cc312af 0x13c431885910ae 0x594341819310c2 0x5944ab898c82cb) (w 0x64c430804f10c6 0x3a0c3ee41658d06 0x1a0e6b2800c8327 0x3c1a2eac5d50c51)) (q (w 0x255e3d2839d0b9e 0x19c433580a710ad 0x19fc4a7804f10c6 0x29e0b2849310c2) (w 0x253c02790e910c5 0x1f5a50ac1650cfe 0x3d847564a2b82ae 0x13bc2168a2b073a))) (q (q (w 0xc2c80a88569457 0x28ac436897305d6 0xd642c08a1509da 0x3584438885b06b6) (w 0x55c4348839014a 0x5944a7849310c2 0x19fc42c804f10c6 0x25cc29d84748b03)) (q (w 0x13b441c8d6110e2 0x55c21685810a5e 0x133c249886110b2 0x218c0b2867f129e) (w 0xec4084973809e 0x2cc47e98edf04c6 0x11d442b80ed0a76 0x1694432865d1522))))))) (q (q (q (q (q (q (w 0x21c42c0897310da 0x2940ab842d1ac2 0x13c43188591072 0x124c430867f129e) (w 0x25e201dc86902ca 0x253c02788631312 0x59424988610cfe 0x25ce07f8e008b03)) (q (w 0x67c4d08fa11dbe 0x219c41c88010616 0x10b450088710076 0x5942498861129e) (w 0x25e633f804f10c6 0x21b44c4c4ed18f9 0x21c44bc8581143a 0x253c21684cf1402))) (q (q (w 0x218c0b2849310c2 0x219c33f8859009e 0x262443849798076 0x16046da8a1d10da) (w 0x218c267885910ae 0x218433f894f009e 0xec43381650926 0xa6c3648a028b03)) (q (w 0x26ac32086570ff6 0xd5c2c0819f115e 0x29c01d886712f2 0x253c43081571072) (w 0x13c43181650926 0x4a201dc67f10b2 0x2a4c356404f835e 0x21c2053c6911426)))) (q (q (q (w 0x24dc1514165a016 0x11dc0768839033e 0x25a439982eb0bba 0x160627d867b0542) (w 0x172c4a7cadf0251 0x219442c81a90ed2 0xf7472a86bd03c2 0x24dc2fb85dd03be)) (q (w 0x2004322865704c2 0x1a4433d885b10d2 0x117a1eec19f0b02 0x11d424a83490856) (w 0x68c07680ff1022 0x177435e82eb0546 0x19ec457859b06ae 0xec437803f10be))) (q (q (w 0xef42b54937833e 0x172c01186a902ea 0x396c07f88110e36 0xbd415181a30e62) (w 0x216c43482eb05de 0x68e34888e70cf6 0x21643ee8adf1b89 0x24dc2a581a30ad7)) (q (w 0x239c55783dd033e 0x2164436858110ca 0x2b4a4bcc6910afa 0xbac0d182a30c6a) (w 0x166c1ab85dd0d7a 0x2abc4bc8641115e 0x19ec2be886511ce 0xf740cf85810d22))))) (q (q (q (q (w 0x24da0d1c85910da 0x1a440d186630aa2 0xec437803f10be 0x218c41c886d07ba) (w 0xd8c4d588388347 0x21b40d184e50bea 0x21bc431803f10be 0x2b1c40841a38076)) (q (w 0x37dc3b98eb306a2 0x198c2a88eab1fea 0x18443ee43518cf6 0x181c41c835110ca) (w 0x218c01f885f0346 0x21c442d886902ca 0x26aa0b2c03b10de 0x427c64a41a386ce))) (q (q (w 0x68c2ee810906ce 0x21c40b28861033e 0x67c4af81659072 0x35bc0fa81d28347) (w 0x37dc7d0817d036e 0x25cc7d041d3833e 0x20040d181d30b3a 0x1b5a0b2c19f02ca)) (q (w 0x135c6a441a39f7e 0x77c5148a0c86a3 0x5960b2883887bb 0x1b74289850f0161) (w 0x16066e987dc8a1f 0x24de24a90f50a85 0xbd40f38e5b1be5 0x21a42b58af505de)))) (q (q (q (w 0x132c26e869110b6 0x1f7416c89d70252 0xf4430816510ce 0x300a4b9c58110be) (w 0x25e633b81090a3e 0x55c42d880b21e1 0x25e443084ef09e6 0x218c2c0885f10e2)) (q (w 0x64c431897315ee 0x2c8c299419390c6 0x262626b82d91017 0x34ac42d84f30fba) (w 0x8242c749ab82ae 0x82639f831f040a 0x5246088c0d1801 0x21a425f87dd15be))) (q (q (w 0x3772501c9730506 0x177419a845f0c7e 0x21b42a6894d17ae 0x321c45d88651f9a) (w 0x64c27684951406 0x160442f897310e2 0xec437816510ce 0x150c81084609407)) (q (w 0x15345eb882b066a 0x321c45d886510da 0x283624a803b10de 0x1b4484e86dd10d9) (w 0xc8418d82eb040e 0x52450ac68f10b6 0x1f7456f86ad0d62 0x21842378a0d097e)))))) (q (q (q (q (q (w 0x280c1ab83df1052 0x64c276816510ce 0x217c4b988710cee 0x87c42f4a038b02) (w 0x68a506c1930b02 0x16242c685dd031a 0x143c41c41a38cee 0x18d40d18fad1f9a)) (q (w 0x11dc23880ed0a76 0x21bc0b288671002 0x3b7404a41a38076 0x125401d886f1f9a) (w 0x31470c87dc812b 0xd1c6b8814f070a 0x15aa287c495190e 0x12fc6088c0d0396))) (q (q (w 0x46c61d80c508c2 0x21a41c2806f1cfa 0x219404a84950506 0x21840d183570a1e) (w 0x28344b988711406 0x217c0c9816510ce 0x285435640958b02 0x22ec42784bf15be)) (q (w 0x21bc68887d10dba 0x21942a684950076 0x1084415886c8a77 0x143c29d8335012a) (w 0x217c0d1835706b2 0x25cc43886770b02 0x28344308a030326 0xec437816510ce)))) (q (q (q (w 0x64c4b988710a26 0x10ec86b838a812b 0x53c48a4193892a 0x20441a483850fba) (w 0x10f40c9886d020a 0xd5c24a847309da 0x10e443080ed08ea 0x160442f80950856)) (q (w 0x1bc73e8118829f 0x2cb20a7c0ed029e 0x26c20c9c00f00f2 0x20040c9881100be) (w 0x217c04a843d02ca 0xe2a0a7c14f0b02 0x196432588011ed2 0x20446fd814f092a))) (q (q (w 0x217c04a843b087a 0xd241f541938b02 0x12540a78193001e 0x217c04a843902ca) (w 0x1064793414f8b02 0x1b3c29086e7070e 0x1944325830b1bba 0x1e41a4803b0876)) (q (w 0x25421e819d1022 0x9ac438858110be 0xd5c2ee814f10c6 0x21947e68b65162e) (w 0x6340ce88111bc6 0x10f432a816510ce 0x21bc2c0885f012a 0x26ac23941658076))))) (q (q (q (q (w 0x10e4430842b01da 0x218c2c0885f012a 0x26cc4384193829e 0x25432c819304d6) (w 0x20e40b2814f10c6 0x14b41dc86a8812b 0x2ccc432414f89a6 0x109403d8f6282cb)) (q (w 0x25604a88588327 0xcfa0d1c2f10de5 0x3872135c4a90062 0x209c06287dd21c2) (w 0xfae223846b0916 0x143e82987990e4d 0x181c5508b2b10c9 0x154415481648a5b))) (q (q (w 0x1d344368b3b05fa 0x1c946f781570ce6 0x18c460c853110ce 0x1641ab83d906b2) (w 0x11cc49f818d0416 0x3dc6fe8ed508ee 0x21c404a885709e6 0x1f720b2c8630836)) (q (w 0x216c73a82a9818e 0x46478a8027022a 0xbf604a885701ee 0x10141ce82a90ded) (w 0x4540138f1505fa 0x216c4348d2b0232 0x215c43180f702ca 0x52c5ad4165812a)))) (q (q (q (w 0x21a40b2852902ae 0x43c404a885710c6 0x5964318af710c6 0x14ba154c1511311) (w 0x55c100885f0912 0x594430886310b2 0x219439b89408403 0x30341f683eb0992)) (q (w 0x217c24490f11822 0x106c42b885b10d2 0x55c04a816510c2 0x2e8217ec86310b2) (w 0x55c26485c31f12 0x255c31b805487b3 0x2e8439b8ce70dde 0x32c06b8c0d1822))) (q (q (w 0x31e471e43eb8e96 0x216c4348cd10bba 0x218433a803b10de 0x20045df886702ca) (w 0x13b420d88711072 0x63c60580f30402 0x21b45df886707d6 0x3c1c63685c107b2)) (q (w 0x1d2c28080d70196 0x387c29e83fd07b6 0x216c4348801099e 0x59420d88711072) (w 0xbf40ab820109da 0x21bc431885910ae 0x21620b2c0950076 0x2c4c0b242019ba6))))))))) (q (q (q (q (q (q (q (q (w 0x1b744008b7c85fb 0xf6633a81650a16 0x6dc0df805f0355 0x15020bec24302fa) (w 0x108424788290ed6 0x21947e6894d06ae 0xec43783d902fa 0x177436e8839012a)) (q (w 0x19d40b2850b0bf6 0xd0445b417d90ce 0x108424a8cbf1bb2 0x218401f885f09ca) (w 0xec43785f902fa 0x1eea0bec1650dba 0x2d246d982270392 0x59436e82fd1072))) (q (q (w 0x29220bec85902fa 0x17ac2f48a131d22 0x1a444ba85c10632 0x28140a987ba8393) (w 0x25442b8227048a 0x18a217ec8591072 0x217c17e84210392 0x59442d8869007a)) (q (w 0x25442b82f310ce 0x72642c817d10e2 0x3dc4ba8a39061d 0xbf604a885710c2) (w 0xbf40e485dd12e9 0x219c0be887105e6 0x5f604a885910ae 0x304426c84c713d5)))) (q (q (q (w 0x123c65241c5838a 0x71462a820f051e 0xc6428682a107ca 0x218401e885f12ea) (w 0x21a4179869103ba 0x181c0b2885710b6 0x5f42be809510b2 0x71427f8870838b)) (q (w 0x594400883902fa 0x716289816482fb 0x1a4c2e381492091 0x139435686b107ae) (w 0x1f7456f8915097e 0x216c4348859038a 0xfc42f809510ae 0x5f4436816510c2))) (q (q (w 0x716438803b10de 0x21620e4c42302c9 0x1eec0be886d1b96 0xea44b541c98392) (w 0x59424781c485fb 0x7240b28871096e 0x1f7451e8e1c87b3 0x89c01a43eb90b2)) (q (w 0x41443ee808d15ea 0xfac42f895b09ca 0x56c0e2846b0a72 0x7240b283d910b2) (w 0x56c2ca81c4806b 0xd60e4803502ca 0x1eec11a81532121 0x21640be886d006a))))) (q (q (q (q (w 0x3e04100885e806b 0x21c40e2803501da 0x14b201ac7dd02ca 0x217c0be886d17a6) (w 0x36ea0e2c035007a 0x7260b28417092a 0x3dd40c68ec91da9 0x215c0e2886101ee)) (q (w 0x43ca0e2c035012a 0x5f401d886f0392 0x271c7d390828393 0x3a4c24787c10442) (w 0x217c01f88610cf2 0x20e45c485510392 0x5f40b2803b10de 0xfda0e4c0350d66))) (q (q (w 0x200424787c1195a 0x34c053420182ca 0x88a053c4c70952 0x25a427684470402) (w 0xec0e280350392 0x13ec2e482168403 0xf44308e5b1caa 0x25a4100803d90be)) (q (w 0x25d418a82f705f2 0x216c43481c50392 0x594291809510ae 0xd4348817d10da) (w 0x216c434803c838b 0xc5401ec1650a46 0x25d417c82f70d22 0x2a144368fad12d2)))) (q (q (q (w 0x25442b803502fa 0x29a0e4c03b10de 0xd404a885705f2 0x45c04b8114814f) (w 0x1cd439d86c1046e 0x172414381910e5a 0x1ccc74787550b1e 0x72401f80a712a6)) (q (w 0xc5417b82f912d2 0x219c5428fad12ea 0x215c42d8869038a 0x21b40b28523012a) (w 0x1a4401d886f02fa 0x2b7c51a4097806a 0xd404a8857012e 0x215a04bc17d10da))) (q (q (w 0x218401a809503ba 0x2182053c09706ce 0x25c1ab8367145e 0x25442b80a70d72) (w 0x10f440840a7806a 0x12547fa8773069a 0xdac430803f10be 0x20e45c4836706c6)) (q (w 0x5f40b2803b10de 0xf44b44165812e 0xf601a817d10da 0xf422383670445) (w 0x25d418a82f705f2 0x25442b8691014e 0x5f4436803b006a 0x216201ec165012e)))))) (q (q (q (q (q (w 0xd5c2c4862f123a 0x3eb44338a85012e 0xec437817d007a 0xd601a809510ae) (w 0x42d201dc3bd14c1 0x339a01ec4db01a6 0x19a400d409581de 0xc449240978d4a)) (q (w 0x5962a882ba814f 0x1a6412a82f70565 0x7162f988d682fb 0x314a0e4c2b703bd) (w 0x1af41f2898f19f6 0x8ac62942018542 0x2c4624217931e 0x301c0e98c288017))) (q (q (w 0x180c1c441d3833e 0x8de6be87aa8447 0x1e5a159c8bf0069 0xade3338d6d1a82) (w 0xbf215dc4f509d5 0x329c60e434d8a2a 0x36441643d9899e 0xfb63208da487d7)) (q (w 0x1f9a1fbcaff119d 0x1eaa20dc4f5191e 0x2f2410a448992f6 0xbe410685eb031e) (w 0x8561658bec841b 0x2f2a254c3bf1795 0x293c22980330ac6 0x145469c44b7930e)))) (q (q (q (w 0x138c10844e58cea 0x1ab416081a68423 0x40449644ff8d22 0x14e61b283828a5b) (w 0xac1da80f31dc9 0x14cc08d8431085e 0x1bac5d18a95022a 0x10c60a584d101a6)) (q (w 0x1fd229dcce12125 0x135c4ed456b8862 0x3b622c0cd9105be 0xdc1c6459584a6) (w 0x42c08187aa8bf7 0x19a61b38cac8c07 0x296a34cc6050c55 0xfc46e46a581b2))) (q (q (w 0xcd44e946eb91da 0xfc3f347278b82 0xcbc1c1474d8fd2 0x40e08581032116) (w 0xec2085c32d0705 0x140c6b347558ad2 0x84624a82108f33 0x1eee471803f11a5)) (q (w 0x4a43e0c1eb04e5 0x111471647dd85ba 0x102c3bc85ce888b 0x135c3f3440b8772) (w 0x12fc0b14779899e 0x204601b83a69003 0x386a415c0fd022d 0xefe60d87a9077e))))) (q (q (q (q (w 0x21ea416cf9b1671 0x187c2498f391c5a 0x20b459c88791ef6 0x20b641d8b390932) (w 0x15447bb861d1f05 0x1146f680348c3b 0x19b4582483982de 0x3fc85d829c909f)) (q (w 0x11c41c884f065a 0x19b430c8a3b0ae6 0xd42a884b30cba 0x18741be4047808a) (w 0x20e62a884b3008a 0xcb234fc69f003d 0x17440ef869f0696 0x197433688390ba6))) (q (q (w 0x154425985f518be 0x17d602385511d66 0x17040618691198d 0x1e2c2fa8d171962) (w 0x11401a8ae50aa2 0x77c2e9837c8beb 0x317c02385f504c2 0x1142a884b30c3a)) (q (w 0x11c82d8814808f 0x35fc022803515ca 0xd4c1e78d16808f 0xd4e2a88fe913ee) (w 0xdf613780c90af5 0x19b456383530f55 0x34921a9c5510cba 0x3a62221c69b0886)))) (q (q (q (w 0xc0c1ee8189017e 0xd0c68b8cb10bae 0x11e42ff8443003e 0x98c02285510cba) (w 0x11c3728f7a817f 0x3acc3d580bf0a46 0x11e023816d0aa2 0x3e8c4218ae50069)) (q (w 0x19746bf80470932 0x35fa023c82d008a 0x12cc41e80bf8c3a 0xf7641680470aa2) (w 0x28941a986c30dc9 0x148c2a88eb30932 0x22421a9c5510966 0x11401a8353153a))) (q (q (w 0xd4c249889286a7 0x11c41683dd1afe 0x11c1748b38808f 0x74c7598788808f) (w 0x11c75580bf02da 0x11e32e8551105a 0xdec4078d2d1add 0x22bc2cd8f8307e6)) (q (w 0x2fe0cf816d0cda 0x2bac0e9c0ff0665 0x3d3c0cf82b103de 0xac632b8f5902da) (w 0xac474589bb03a5 0x263405f82ad033e 0x1a3436483d083a7 0x22bc2cd80bf07e6))))))) (q (q (q (q (q (q (w 0x19b40e9864115c6 0x390c3ef40bf833e 0x11c43f85c31552 0x2fc439888710fa) (w 0x74c2918f9a83a7 0x253c44542ad817e 0x15f47308d3f0cc2 0x11c43f85c3055a)) (q (w 0x2fc439888703a6 0x74e1f68c84817f 0x2e0a156c2d70e6d 0xba601a82b18cc2) (w 0x210a1a9c65f1705 0xd41a987db1d36 0x8da158c0bf0562 0x1bdc40942378c06))) (q (q (w 0x124c1b38d0a86a7 0x19046c7868d0d8e 0x3214249836721da 0x279c42143dd888e) (w 0x2fc02383dd07db 0x8b40d289b087bb 0x133c7e841a5846e 0xf7442283ed085a)) (q (w 0x2fc1588847017e 0x99c2f68fd8817f 0x279c48c88cf0f8e 0x2fc4d080ed033e) (w 0x2254423881d10fa 0x27fc7ae8202846f 0x21f411b8035108e 0xac65c080be846f)))) (q (q (q (w 0x8da1eec1010f61 0x3a0c3ef42378562 0x103c20c8bbc8563 0xf7602e83dc87db) (w 0x19542208b430f61 0x31bc33483dd0906 0xd9c336851707da 0xf7605f887b0926)) (q (w 0xd9c1ee8d8f0d11 0xf76336887b0926 0x13d4158c2b110e5 0x8dc1ee8c7d1116) (w 0xac411b43dd817e 0x62a158c3dd09da 0x90c4d68d6f0022 0x377c035836706f6))) (q (q (w 0x1904322859f1f06 0x19b40cf87fb0d1a 0x2fc1588b7f008e 0x36471688928023) (w 0xd44218ae50317 0x8dc00882b116fe 0x4650c88230cbe 0x186c3cb834507d1)) (q (w 0x12cc1b7823f178e 0x8dc3368655087e 0xd9c58880bf0022 0x43b21b7c4930562) (w 0x31a43cb8cad0c36 0x124c1b38b1106de 0x2fc00882b1046e 0x8dc2678f9886df))))) (q (q (q (q (w 0x224c11b84f51122 0xdbe158815f06de 0x4143d789ff1089 0x8dc74184f501fe) (w 0x3a0a1eec2b106de 0xf747f589a1158a 0xdbc36c82370cda 0xf7605f80110562)) (q (w 0x133c0ab88070fd1 0x32144f383dd0fce 0x282a1eec36f046e 0x3f821f4c0d50192) (w 0xfa408d8115009a 0x239c6cc82f505de 0x235445288d102ae 0x2b341698691119a))) (q (q (w 0xac21f4c69105a6 0x181c02383e91cf6 0xd41b780bf046e 0xf7633689e307ba) (w 0x259c3348e490205 0xd430d83e908d6 0x198432f86810966 0xdbc1ee86410c86)) (q (w 0xac411b8607008e 0xac2023c0bf0022 0x8dc57288dd139e 0x228c3368adb006a) (w 0x2fc00886d9008e 0x4436c8047146e 0x27fc7894103817e 0x40c572803504b6)))) (q (q (q (w 0x11c4518855033e 0x8dc15880110db2 0x23b2008c66d017e 0x304c4c740479e62) (w 0x40e3308ab6817f 0x228a11bc2e11311 0x124c081803515ca 0x39443ce42b1808e)) (q (w 0x3bdc656838b00ee 0x124c15888fb1ca6 0xac642a804706ce 0x19b415889e311b9) (w 0x97c070827e8563 0xf76277900c86df 0x117a1f4c5c314f9 0xfb632f8439091a))) (q (q (w 0x10fe33f8f1d12a1 0x40c01a8d4f0fc1 0x401a21fc011087e 0x55c07b8283000a) (w 0x10fc06a80c9049e 0x3dc6a8857d0022 0x26fa221c43f0022 0x14409873705e2)) (q (w 0x236223cc1570506 0x2c6400844b38932 0x17b64ef80348af7 0x17b42faca8311b1) (w 0x8c419045ff9036 0x17fe0ab82d70bfe 0x11e430ec2ed1c8d 0x2bfc3f8447982ae)))))) (q (q (q (q (q (w 0x11e4081849911aa 0x11e600880350bfe 0x206c08184990be9 0x110c01a857b08f2) (w 0x85a21fc2b1087e 0x1ac460885c30b8e 0x404c1c542178462 0x233a23cc38901d6)) (q (w 0xbc37a457b8ef2 0x9bc79f8ef101f6 0x281c1468e3f04da 0x3ee1278283000a) (w 0x27f22fac7790d61 0x17fe2e18c37215a 0x3aa322cfc31959 0x12fc53343d187a2))) (q (q (w 0x10346fd90568cd3 0x2d0c1c44681882e 0x5481246c386d6 0x17403484788d8f) (w 0x40e081803480d3 0x1fa223cc93d1079 0x21237bc89305b2 0x216050809d03e6)) (q (w 0x27600f801b1931 0xd4336861f142d 0x124c08141f38206 0x1e267b888de8c3f) (w 0x233a174c2e90c3e 0x126408182e90936 0x3b6c55042e98206 0x276230fc6911666)))) (q (q (q (w 0x6c363478b8c72 0x1fee3488c808d8f 0x2332407c7e91126 0x17b46eb882d9b6a) (w 0xd4008881b0562 0x19fc4a884b305d2 0x124c42244b38206 0x23a241cc1030bdb)) (q (w 0x203c158484f8926 0x124c174884f1036 0x38ac21f481b8206 0x206c17484b30022) (w 0x206e1c8843e8967 0x213e24c8e050fcd 0x213a42bc5e514ad 0x4407b843f0576))) (q (q (w 0x272a15dc2e90206 0x1de421fc8e10dee 0xba425981f30926 0x20e408182bb0932) (w 0x165c4ec41038576 0x52c268853a83e7 0x996132869e8577 0xba64678a471129)) (q (w 0x224c259cae51199 0xba408184430d3f 0x32ba174c1030022 0x1b0a221cd830c36) (w 0x10a2361c00f06aa 0xfbc03d868d0886 0x1b0c6558d83195e 0xa0c59c8ab70cbe))))) (q (q (q (q (w 0x11f2221c66d0022 0x32a400a82e90a2e 0x360c65783ef0886 0x2ce455b865f0c86) (w 0xd9c17444438cda 0x110e55b865f0886 0x350425e80b50659 0x43ac221451788be)) (q (w 0x4041d044438cda 0x259c649816900f2 0x190432182e9169e 0x19b455b89e30b3a) (w 0x110c59c810304ce 0x278c0e982e88887 0x19b422180110506 0x10b45b887e083a7))) (q (q (w 0xba608188911126 0xac2221c9311199 0x19b417582f31386 0x40c0088ea30022) (w 0xba4169844303a6 0x1f82174c0110206 0x44221c24f1b22 0x365c3f4459d8206)) (q (w 0x197c4db82b11b26 0x1674008810303a6 0x428411042b185d2 0x1904321836d21ba) (w 0x19b41588367156e 0x3fc423941d383a6 0xf7c394828a8443 0x93c2be847508e6)))) (q (q (q (w 0xac600880f70206 0x126c46f852b1199 0x40c0e984930932 0x3dc158828c85d3) (w 0x44081824f05d2 0x40c34f88de8563 0x74c24984990936 0x10b440d88ce8207)) (q (w 0x126c00882b10206 0x37ba008c1d30932 0xb4c6bc4103831a 0x1aaa158c15703a7) (w 0x160c35542e985be 0xfbc590436d85ba 0xbf465a86cd073e 0x221c678888a87df))) (q (q (w 0x126c0088d7f1102 0x21fc16c8bde8a57 0x2bb45f0458390e6 0x2b6c4f1803505be) (w 0x160e34885830ce2 0xd47a384db11b9 0x19c456d85c313c6 0x160c44588a3120e)) (q (w 0x34fc276852b0936 0xd469388d88a57 0x24843388adb13c6 0x126c69f852b110e) (w 0x1fbc67887f88a57 0x34fc008852b0fea 0x252c3f7452b89da 0xd40088daf15be)))))))) (q (q (q (q (q (q (w 0x167667888988b07 0x16722c1c0110b06 0x13b4008869112fa 0x266c1c5466d8a56) (w 0x1e6c6b6822d00ee 0x23b44cb88dd0186 0x1a346eb85370a6a 0xd229ac91b0936)) (q (w 0x169429a85379b12 0x14da29ac0111222 0x1fe429a890713e2 0x14d62958d3f0cda) (w 0x14d444f897f1241 0x14ae2768d3f0a56 0x39e229ac50d11c1 0x9ba02cc059040a))) (q (q (w 0x93c29bcc372192 0x4448885a50b86 0xedc1d5466d85a6 0x14aa34fc6130c2e) (w 0x1d8c75f452b9702 0x21fa361c3df19ae 0x2c6c3f746cd9b5e 0x206e27090168ec7)) (q (w 0x2944f885a5120d 0x444888a47006a 0x20e669f88a31236 0x23b46eb8a470069) (w 0x3bdc40d88dd1072 0x126c6ac838d1242 0x2c3240dcd3f1146 0x42da427cef706e6)))) (q (q (q (w 0x15a43368907138e 0xd433788a30936 0x241a42cc9211bae 0x21645e683430cda) (w 0x375c01a88a31242 0x256424d866f109e 0x19bc427838b06c2 0x2482336c8dd0936)) (q (w 0x20e6476883912b2 0x34fc24d88dd0cda 0x22cc5e6466d9036 0x10845b48dd909c2) (w 0x2442427c49b0dbe 0x2166490801121ce 0x216e73484e1189d 0xd1c483884f10b1))) (q (q (w 0x206c19a866d0682 0x1202336cd3f0a56 0x20e43378441216e 0x1dc3ce849b0a56) (w 0x206e69f866d00f2 0x20e632f80e11195 0x3b407b896d11d9 0xd43fc80d10222)) (q (w 0x206c46e80c31072 0x1dc3ea879d02a6 0x19b4037807900f6 0x19b669f88a30a56) (w 0xb4c2e18fef0a6d 0x248429bc8dd0b4a 0x25644f18907006a 0x222c3388d7f15b6))))) (q (q (q (q (w 0x4448888a30cda 0x1d12336c49b1a7e 0x1d165978cf7031a 0x9bc35585631369) (w 0xb4c34880d904e6 0x206c74d87ec9037 0x1b34481481b8cba 0x40424046cd91fa)) (q (w 0x12fc53b484f8882 0x126c211815b0a86 0x217e86587bc90b3 0x21661698daf10b2) (w 0x4442c88c31101 0x221a42cc2d301b2 0xb4c06c88591186 0x26345c0852b0cda))) (q (q (w 0x206e336849b1036 0x216617485c3112d 0x126c4c6844310e5 0x224c8818d8e8887) (w 0x197444b85a5019a 0x226c44f85df0886 0x2e0424d80111132 0x336336852b1036)) (q (w 0x225c4498f93113d 0x265a221c8991136 0x206e2d28daf1106 0x21fc052c5670149) (w 0x294443456791fe 0xd42b3881b1226 0x169436140a59ede 0x153455085df178a)))) (q (q (q (w 0x239447188e919e2 0x1422180a511c2 0x27c46eb898d12b2 0x4406680350cc2) (w 0x1d12052c66d0936 0x35fc4688e4502de 0x1b7c46c8daf10f2 0x29444888d316e6)) (q (w 0x296336849b0022 0x369c4b8816d10b5 0x33632f843915aa 0x138404e840d126d) (w 0x171c6f8444389c6 0xba427c8ea30b92 0x21cc44f87e10b06 0xd4221889b1126))) (q (q (w 0x126c32f898d000a 0x19b4348852b019a 0x138c270809d07ae 0x92c0de4443814a) (w 0x9640fb80850356 0x33d46a6883906ee 0x110c3cd8c9b074e 0x126c32f898d0022)) (q (w 0xfd41b2840d02da 0x29427184e1013a 0x227c42c87e083ef 0x7dc29f868c8497) (w 0x217c44341f78936 0x1a446c6824a86ef 0x12ae0a484aa8887 0xe9c22184ff0069)))))) (q (q (w 0xe2c8318cad00ee 0x1eaa221c4bf02da 0x7dc21e8459103e 0x274206844306ca) (w 0x19b424d84e309c2 0x8d467b41f7814a 0x230c44388810f7a 0x92c06282d30d9a)) (q (w 0x10f401a8463190e 0x1ec03b87ab1ada 0x3e3a125c69100f2 0x33dc18d835b86b6) (w 0x221c43f85ef165e 0x10f434043659106 0x1dcc643838d0887 0x459868e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1491011),(5,16644776003),(6,207993875794555023565875363844),(8,2040039),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496796),(19,2147663877),(26,1474612),(29,8187912261),(30,5704744989),(31,123703179010133),(32,72846562295392469364818062),(34,127008962437301),(35,139652339056725),(36,72543998668459206308331653),(39,571992890830856224),(41,66527433515093),(42,4464575992131244785671),(44,32039153918684608376176679),(50,126450683011157),(51,999908529421893767),(52,8523377665533124206727),(64,32040223829836485148057604),(66,62871669612198455084646532),(67,5476443726140886613743508215889926),(69,8892267488468502978696),(74,17614360195764928077450771906454282244),(75,74357239914028594649202823),(77,572024229395554366),(78,131956026753228),(82,136904298889385),(83,262470492258846274375257702421),(84,1040457419278696500),(86,1270064574820999191),(87,77078282337941328869294242),(88,77380661380303427321823394),(91,4990076945549871644891738849583251),(95,2150158272886810824055760099852332),(96,127008962683044),(97,139649050722388),(102,1121520017173307605),(109,1035927981732978822),(115,6107603004),(116,14228553877),(117,130857387475110),(124,4464503925739771846675),(125,262473816915472123455556984870),(129,1148550411634393127),(133,65289668996526435067805828),(134,74357756485899307592335528),(142,129757741752484),(143,50581561843748),(144,4685981958661636407358),(146,103915392819347),(148,8523710524),(149,69821203193877),(150,8523489359),(151,7181353014),(155,7969876198701979140116),(161,391851654649405462),(167,67076719624269),(174,123151745294369),(175,16711852215),(176,29139004432392),(177,1031445275242807444),(178,1085494519158710445),(182,1966243),(186,1315079681447600132),(187,1315106069726666756),(190,571990141984759834),(195,8449455562004655816817),(196,810742502202318980),(197,963823652276011061),(201,8892362084953949020305),(202,459414994439020564),(209,117571946960034927953240108),(210,4868350298464477930817219225223281),(211,117110606307475),(212,14905541226988472623148),(213,1035927981531652230),(214,8275537588913694137928542201675842),(215,59927746158624),(216,67076048461901),(220,1031424932129874068),(226,9408924972110761935031),(227,18611342099260499994968268333807779889),(228,1130507421997170850),(229,38085074311363111413989420),(232,5172633491494854327308035040927906),(233,571992890495377440),(235,314470926043897720038213550102),(236,3689691126249694732292),(238,1040401338749927479),(239,102266259734690),(249,21103644621062941758269227314788532230),(251,1121528263711891625),(252,62870636653088118829883534),(255,69822679785517),(256,172883715333817579719282907070393343229996),(257,1040432131384615062),(260,3837386676580475330592),(262,572013781216280623),(264,123709353992340),(266,6174498869),(267,2292174756309581874911115928371249),(268,105016045478050),(270,1107986125795221654),(271,123709488275639),(272,252566065176379990021716885508),(273,571993588077164204258500034696),(274,131957436235919),(278,80273342496881),(281,62126769479697),(283,240189082487568969585580572701),(287,1108018014988288207),(291,8486322021958314688646),(292,554003234286264358),(293,332155471620220836172893381308021252104319),(300,1548463),(306,74357940935334443680751763),(308,31435797993673398306627605),(309,97926681165491703145660485),(314,4362444817),(315,103366241058964),(320,1107989974220185750),(322,4501446951832817950759),(328,544997133670604885),(331,73752555643291295095881863),(332,104465886920854),(336,8523595838),(340,3579073717151499558941),(341,50581561843741),(342,15089914069593136513070),(344,572010483352526901),(345,140204578078772),(346,14227767357),(347,66498890031626628633772096),(348,119859586490514),(349,3911164660520807800852),(350,9076770979996205965462),(351,572017632124526614),(356,3557064733),(365,8523220013702877814871),(368,6376087612),(370,1548468),(372,67077457485853),(382,77380661402831324217852123),(383,64383048409795003325096029),(385,1148522920622260386),(386,140200551743650),(387,30226540096645993136242764),(390,135805055565988),(391,47833453936695),(393,1148550411634614491),(394,549501284328996941),(396,67074571878445),(398,31435871794158843229233184),(401,80273342496835),(406,887298196832829572),(407,896305396087570564),(408,950348591616016516),(409,124804368744580),(411,463924093772226582),(412,382851053470777349),(414,1459212463857246212),(415,1459221259950268420),(422,77380661402831324217827543),(423,9039904516195934159002),(424,6510215197),(425,2292174757820628414903069758767108),(426,1026937276964839556),(429,172882219891467661308025227170367893020711),(430,1468220762757849094),(431,1468229558850871302),(434,345766766256387064549051644335087688269856),(438,67073766473773),(439,9002970478057132163219),(440,1035945575865442438),(443,8855256889681965973558),(444,972894630655205523),(446,30225580730828577084637190),(455,35737819324436),(456,1040401339421220919),(461,15089819494550314680328),(462,15053020595190753755202),(464,923326993851793540),(466,53330676514864),(467,932334193106534532),(469,279808000370424893023302664236),(470,986377388634980484),(471,77682892853218186737672342),(472,119860593524899),(477,58830852235332),(479,802221719300356454291347898377),(481,3984965149814423953453),(484,8302034751047588905101),(486,3557064723),(488,76775645023129110087983270),(489,1121517267924459668),(490,4685932398172464201781),(492,32040260898986460792913926),(494,53332421566486),(497,38387453479846891496267846),(499,968383332164452484),(500,508963939276259396),(501,53332018692149),(502,1121517267924459716),(503,42540468498610616544949476626693554388),(507,1008922871206699037),(508,50581092057133),(515,62129185398829),(517,33853944789822183766851600),(520,932341890627543176),(521,1117016417009041472),(525,7821991497737679044640),(527,292768064733552672),(536,3911146639523953696797),(539,4685950429613403856925),(543,1026938370368700502),(545,8302016735000215036066),(546,69825498636373),(552,743156068171702373),(556,69219305198681369122979976),(560,990910679573102740),(564,34088551882774),(572,1376317),(575,999917878962077846),(578,140202229817479),(580,1080987620056645764),(594,35737349365777),(596,4132561619850535206916),(597,9664208929),(601,7896161280000776478773),(602,1099010815733571789),(603,277326377230065114390852894740),(604,140203236540623),(605,1099004218327728261),(608,4685909891720541642772),(610,10323037385189039406528903849940698339921562222596),(612,508942495712141344),(614,1026887242541228060),(626,1148538315999994006),(629,6510329885),(640,311992929939422362203222278210),(643,9445746396066469290144),(647,38387195238944507204919318),(651,340322912878049595222113151707322227269766),(652,1153061708849963198),(661,136904298979497),(662,123709488226451),(666,1026944425064693846),(667,628937617674501224959341764661),(668,972891882614456455),(669,32040260898990309553471508),(670,53332018856001),(675,262474119257706582842947330054),(679,119860593524904),(681,15436906723),(683,17447882224783805668369207009116045316),(684,9076622334260735811613),(685,4021845122763840700453),(688,100061262823477),(692,9076811514592278274198),(693,72539681724985153941946423),(694,486445941138726917),(698,129757741613220),(700,896314743211597958),(701,123159530152020),(703,140200551833772),(704,6509994013),(712,414377898989232148),(713,4685950429614880497685),(714,549493036447866899),(715,32040297616812779986280454),(718,1035897740867649600),(720,57181383336013),(721,69822218338743175975985174),(726,9445818464106672947397),(727,2150175606465101769137225524953132),(732,17614238573116594006839822205619388460),(733,53331481591825),(734,468430991934283783),(735,468430992672546863),(742,572014334059495469),(743,13429734148748914294828),(746,8892402614602286104749),(748,131957301805228),(749,130307430383788),(753,4169432591651031146543),(758,136903761657942),(760,9076897063191639670932),(762,116555481096252),(763,9076883578784056729766),(765,972891881875873925),(767,65289853238760249941073980),(768,1080995317645164718),(769,1080982120351064196),(770,1144045712428351662),(773,69218862436280206116585609),(774,6174449693),(776,38387859393795352796086301),(782,35738087776288),(783,314470926044055353172735410205),(787,508966138500735024),(802,1013429777422925957),(820,121501739794496),(822,136904298537086),(832,8302016733900568805522),(833,1764777630602932318445909328314372),(835,1153058410315129045),(837,139646432878613),(838,17181909208),(844,633902075796026815506279694510),(847,18777536198221792527885992874081648684),(848,1013431426489106600),(849,14905541230839514800181),(850,50583239565348),(855,53332153114692),(858,1148550411433287887),(859,8302007723402040770693),(864,1824004582758588422),(866,53332622876704),(867,981900731069595794),(869,2150173131189781296628164591108116),(873,1153061708313116862),(874,1103494072113733764),(884,450407795855368221),(885,9371959417022582866041),(886,1769950938648330244),(887,1787965337157812228),(888,127004800712758),(889,1751958533056086060),(890,1823994134176776196),(891,14362001469),(892,959366236768223379),(894,3252489),(895,6715051738727738425397),(896,3350793),(897,69825498636355),(898,7969723103255637049476),(899,3318031),(900,572010485097168925),(901,75264524615086170844102863),(902,3350805),(903,3186967),(904,3350807),(905,3318043),(906,3350811),(908,3219749),(909,3252517),(911,3350821),(912,3186983),(914,3252519),(915,125901396811813),(916,459410047710519335),(917,32038895686787773938122796),(918,1769972931565568044),(919,14646976032994075500562),(920,1783483730447679532),(921,8523472967),(922,1819512527466643500),(923,1842030525603495980),(927,468430990793498671),(928,14352044320389790793794),(929,14499618272979467206722),(931,262462633392378466706752110620),(933,32039928803546090067722260),(934,1013427578130604060),(935,2576145826152606305285870402666525),(936,314465183056012789434508877878),(937,3350847),(938,609134509375722245167246499990),(940,103908211294240),(941,3252549),(942,3318085),(945,1035897740129378364),(946,3318087),(948,14942340130748496445506),(949,8412710711890688999622),(950,14610298737421724516418),(951,140204444491921),(952,88255274419400942658158596),(953,125909182669013),(954,144296838723706290810587421937615167987716),(955,1153061709118447799),(956,14227873885),(958,3318109),(959,2150173130585465956269840052797468),(960,1116993323036344440),(963,38387195225429858958237718),(964,123159664394325),(965,572002786771132454),(966,80273342496875),(968,92368775725188),(969,1026900988382969956),(970,954843394345042004),(971,80273342496832),(972,9445818456959310586071),(974,1143994578694602878),(977,4685950429615349989405),(979,116010624778388),(980,468430992873914404),(981,131951194325124),(982,13540410107939457957927),(983,963850593599782998),(984,819735405523927094),(985,1035908187637710950),(987,657604719426961424),(989,8486515701484524347494),(992,490925348289355796),(996,968374537346662550),(997,67077457846349),(998,4685950432364330491959),(999,73753330465096332945629348),(1000,544994935452770372),(1003,508960089911697440),(1006,69822545502228),(1010,1121499673590669445),(1017,123616465476733269268643844),(1021,69825498456093),(1023,7748474781954932375699),(1024,1031441426750275677),(1025,73751153519569167631310949),(1027,572010485164728352),(1029,240188176235980160128348815392),(1030,1008886589873487968),(1031,117656267792470),(1032,7637681711578803675270),(1033,123314603042287726832926752),(1035,572010485164728385),(1040,1035953269560516713),(1041,17181909207),(1043,125908511531156),(1044,9076811516241478590662),(1045,84023517546402781887266822),(1046,64685353340880398324342839),(1047,15503483006),(1048,16711983319),(1050,441403896880578610),(1056,69825498636335),(1063,1108007568621101203),(1067,314470926228558829303919755310),(1070,2150098844208105591415719610859524),(1077,69824827506767),(1082,1085498367919390769),(1083,1085493419378909320),(1090,105015642824869),(1095,1117012568181407864),(1102,1157557610486235262),(1107,8892362091552226476165),(1109,17614360195764928077464284904494039061),(1116,270245116848013317),(1117,9408924968812025708757),(1118,468429892288651341),(1119,140204578349204),(1121,32989040254996),(1123,1116972980930379896),(1139,67076987822125),(1146,11274985493),(1152,1080962874132307989),(1157,62126769283089),(1166,572024230267854903),(1170,262470492258846274375257702404),(1171,51682885672982),(1172,59379802611780),(1173,609136323133165828765366542398),(1174,123709488226454),(1175,46733271195701),(1176,46733271162933),(1177,1148536666665402575),(1178,1121514519011033236),(1180,47832447057940),(1181,572024230469492798),(1184,123314603042289926527393858),(1185,9408839395470833500310),(1186,1144045712428294318),(1187,9002984002601855647877),(1188,972894631594729605),(1190,495453140528439366),(1193,262472306053458114634320543810),(1194,117108927635517),(1195,8275500448898905409603325349347372),(1196,136905372737752),(1198,468430991934496847),(1199,140200014823574),(1200,140200014921878),(1201,62128581353501),(1202,1148515767353344023),(1204,8523726942),(1206,1121518367436087446),(1207,46733808074805),(1208,1099002018432434381),(1210,8523726910),(1211,100061799948342),(1212,140202162692279),(1213,15101255815),(1215,69825297129527),(1216,1148541614467235975),(1217,8486529217774857560160),(1218,135802303979668),(1219,30240126828564),(1220,29319771890905084386869277),(1221,136905774579798),(1222,136905573990583),(1223,262470492037476332793191841836),(1224,631424986791600399434116333730),(1225,968374537145360519),(1226,88255422209552704338296836),(1228,1148522370866495638),(1230,3959857188),(1231,572019281996005438),(1233,1098981675453816980),(1234,118761014739080),(1235,105015844151461),(1236,1108004270019068039),(1239,69825498669118),(1240,116010759012502),(1243,1148554810553540824),(1244,9445881507353825247265),(1246,1121500773102297223),(1248,136347495407669),(1250,572024229798355023),(1252,69825498357789),(1254,74357940935342691024519315),(1256,9224227824150620070042),(1258,14832607354),(1259,8523579452),(1260,571992890495352870),(1262,4169432590551452655684),(1264,125909249728676),(1265,16712122581),(1266,1121528813736173783),(1268,314470623812604946517932359740),(1269,2271904730338006202848682145497134),(1270,262468980437398880948345544710),(1271,2474721398733659951458205332521004),(1273,9003092097790079762628),(1274,1080994216388403336),(1276,32989040255012),(1277,32040223973969267557703684),(1278,508963939275997220),(1280,572010484829143110),(1282,571992890495336480),(1283,34088551882790),(1284,125908847091925),(1285,152464114416257645017047235912217445679108),(1287,136347495604245),(1288,594280438199043157025853948038),(1289,8523710556),(1293,860288146155643045),(1294,53332622934081),(1295,1080989267109191734),(1296,1153054011731607725),(1297,77077913371531361771659426),(1299,140754200477909),(1300,1148555905367113890),(1302,35737685065760),(1304,572010484829044791),(1305,67077793128493),(1306,572019279445590071),(1308,4095641094161963606038),(1311,2150098845719594974887376522051606),(1312,140754200477925),(1313,15905800284),(1314,9003042556540749824092),(1315,46733606707253),(1316,262471398990104467996261335084),(1317,67076383842357),(1318,9999482902),(1319,59379802611732),(1320,59380138156052),(1321,508960090381361169),(1322,62128917282833),(1324,105007051751446),(1326,1085498366040080493),(1327,10133700628),(1329,6107603012),(1330,9408663734191759048854),(1332,81919790981188),(1333,1098981675453816996),(1334,604184562976222496840935071894),(1337,67077793423452),(1338,67625804152854),(1339,50583239663669),(1340,98967321542741),(1341,7248511027),(1343,6174695484),(1344,50583239688252),(1345,131948912222229),(1347,1098977826827509908),(1348,277331515939669825596911108140),(1350,794657),(1351,69825297104947),(1352,47834259308599),(1355,12080816263),(1356,53332622876701),(1357,50583374045237),(1358,53332153114677),(1359,8523220012053610373207),(1360,69826572492892),(1362,100061262823445),(1364,100059920703542),(1365,9408965512754617868478),(1366,1148553160883396798),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,50581561843732),(1370,9002984002601855197205),(1372,391851654179504150),(1373,1031448573777313925),(1374,56630687752199),(1376,30240126795781),(1377,11275083869),(1378,1144031964371361887),(1379,75566940623001156706558099),(1380,1148553160883421371),(1381,3210111805282712813596),(1382,67076719550524),(1383,9076811516241478590614),(1384,67077793030189),(1386,1121518367436087494),(1387,4295467061),(1388,74958714018894319236644896),(1389,136905708208309),(1390,1085494519158972589),(1392,1098983324587016340),(1394,53332018733109),(1395,123151745523797),(1396,2787925302296982284059550938786404027631575174),(1399,123151745196053),(1400,38085074315869460290175015),(1401,9002984003701568995476),(1402,4362469405),(1404,47834460495901),(1405,16711868629),(1407,5839167517),(1408,572024230469492830),(1409,46734747344916),(1412,1085486271747956872),(1413,8523409190731657134287),(1414,9076811514592278274246),(1416,972895730301067411),(1418,9003042556540749717573),(1419,495453140528439334),(1420,436896996973273108),(1421,69824693108765),(1422,105009870544944),(1423,6678387953955746127964),(1425,227808171048175156737998290976),(1426,314470321470415540720478142508),(1431,572019281996062758),(1433,67077793423420),(1434,1013428676568686728),(1435,136905708314840),(1437,9076838540030144864311),(1438,103366240837765),(1440,8855473099851636269140),(1442,124807187701924),(1443,124806717800596),(1445,124809201172684),(1446,9408852906269715513494),(1448,1153054011597529264),(1450,59379332644893),(1451,1031441424804364421),(1454,9408852906269715611798),(1455,490943490231140372),(1456,1107986125593821247),(1457,67077457747997),(1458,544992186539229222),(1459,1071978770998018193),(1461,14228299911),(1462,74357424264358147099312296),(1463,1099010815599329485),(1466,8892371098751481217159),(1468,126450682830909),(1469,77380661402821421431185430),(1472,16712081633),(1474,508967237945434150),(1477,35737819324452),(1478,8855464076159304409142),(1479,8855464092651978825812),(1480,1080990369707925609),(1481,9408924968811891458255),(1485,1098981675319574661),(1487,486445941139406884),(1488,1783476034336047136),(1489,53332018757661),(1490,139646433140757),(1491,382843355748802580),(1492,1787965339640979460),(1493,123314603042287727034376258),(1494,62129588469808),(1495,1040450275071107208),(1496,490942942623146004),(1498,4161200147),(1499,436884902144081949),(1500,572010485097603104),(1501,1085491219550224520),(1504,1823994134915096582),(1505,572019282063188035),(1506,572019281996062790),(1507,119860593524800),(1508,69822679752751),(1509,33853944789819434383802372),(1511,508960090381459488),(1512,32946955205141837599883270),(1514,10133700616),(1515,544997684097597508),(1516,125351909720131),(1517,53332018855968),(1518,876604),(1519,69826572492860),(1521,4169432590551452655652),(1522,38085074315869460290191404),(1523,876636),(1524,262472003711304727738079264828),(1525,53881573171255),(1527,6174498845),(1528,9408965508355497582782),(1529,1117010915222388856),(1530,69827176046639),(1531,1116962534630006849),(1532,9999482888),(1533,81920126541909),(1534,277330608654923736974124138512),(1535,127008492937429),(1537,1108007568553975958),(1538,58830852235300),(1539,1040435979809603750),(1540,262462330902642123870004674578),(1541,292764215503224854),(1542,50581897322528),(1543,57181383303245),(1544,6174548027),(1545,5704917069),(1546,122609975935040),(1547,135802303979684),(1549,544994935452770340),(1551,3837386691975785865248),(1552,9408924972110761820336),(1553,486445941273698372),(1554,468429892825489444),(1555,8523702366),(1557,2150158273189152981948456065581074),(1558,1148550411634622679),(1559,1085476375001964680),(1560,572024229395554336),(1561,57181383041069),(1562,69823350923296),(1563,486445941139210300),(1564,108312969494662),(1565,3837386693622905561120),(1566,77078245489489180878422206),(1567,9445881516150522241214),(1568,127008023158934),(1569,9076766447803705073727),(1570,972895727079120967),(1571,1148552611329007782),(1572,136348636741648),(1573,69826572509246),(1574,73752740119740881854677140),(1575,981902929958592674),(1577,2271899778577775274351287710793772),(1578,33854018585804027250196524),(1579,8892398111549998530696),(1580,572024227247915055),(1581,117653515968533),(1582,571992890025566240),(1584,981902380337037398),(1585,9408924972110560551062),(1586,136347495702621),(1587,9408947493957323702462),(1589,21103644601263457654040081686669410348),(1592,1117025213370474616),(1593,15034196175),(1594,4501478487477516410962),(1595,9408947495606859612358),(1597,136347495620693),(1599,77380661402831873436385442),(1600,67076719386653),(1603,1031448024491663570),(1606,436895898266763281),(1607,53332622442525),(1608,134153036390452),(1610,8523395679381877997718),(1611,959366236432547868),(1613,7859209291242790887558),(1614,118211795656837),(1616,7248552027),(1617,62126769414176),(1619,55531511914501),(1625,12684460124),(1626,633902378359595187678180262094),(1627,8214690355266556165292224770646037),(1628,999917878961954951),(1629,47834460635158),(1630,140202162446517),(1632,633902378359595188227398795426),(1633,1148554810553671896),(1634,1121520016703504567),(1635,67077457584181),(1636,5704925213),(1637,1080987620258488526),(1639,1031443076219043987),(1641,468429893160902701),(1644,981902380739747991),(1645,17181909205),(1646,6778691661),(1647,55531511849020),(1649,792726454291169289),(1650,463906499438460975),(1651,17614360195764928077450771906454241284),(1652,4058752127208975163439),(1653,292766964148076561),(1654,15905554492),(1655,436900846606229533),(1656,69826572509278),(1657,1035950524204638342),(1659,572019281996062768),(1660,4169432590549506334773),(1663,508962289404616757),(1664,1080989266169765993),(1665,140204444623064),(1668,2150158270771006118245676865667116),(1670,36573585126071832366555191),(1671,1080990365681393769),(1673,1062976521022120100),(1674,140204444647665),(1676,1013430876934627488),(1677,959366237707739270),(1678,1085494518890553540),(1679,1108005919353659542),(1680,136905708437719),(1681,77380661294713593589498018),(1684,508966138433806372),(1685,53332421566496),(1687,9445818456959444770976),(1688,15053034108739421585474),(1689,5839020087),(1690,125352446664771),(1691,5704802357),(1692,9076798003793396162710),(1693,75566940564456010818404530),(1694,1116972981131706488),(1695,17114800353),(1696,9003002018649834406021),(1697,9187469459386929922181),(1698,14227628085),(1699,69824693149725),(1701,6510256195),(1703,436896996302168093),(1704,53330676203540),(1705,8449559153044570308740),(1706,118207633948726),(1708,1085491219751534728),(1709,123153825849411),(1710,51682885673015),(1711,1153061708514443439),(1712,572010484829167648),(1714,5839044627),(1715,9445818456959444811991),(1716,382841706145816605),(1717,130857387614374),(1718,990910679572979859),(1720,1031443076219551892),(1721,544997684567384131),(1722,8302034753247350751377),(1723,8302034753247350358161),(1724,571992890830938144),(1725,436896996301971476),(1727,136904567357623),(1728,571992890495352854),(1730,1153061708514320574),(1731,30240126771220),(1732,3691421725),(1733,123709488226487),(1734,69825162911797),(1735,1103503968993730758),(1736,3557179421),(1737,35737819324445),(1738,9002984002601856114836),(1739,572004985794388021),(1740,53330676531253),(1741,631423777164660360175984369734),(1742,9076798002144061571207),(1743,1121518367436087431),(1744,8707894634869595381927),(1745,16712106199),(1748,69826370871355),(1749,1153058410315161816),(1750,633893310309008307954044551222),(1751,572019281995767863),(1752,1099008066820260053),(1754,572010484829003831),(1755,572019281996030039),(1756,35737349390365),(1760,571992890495205405),(1761,47832446959624),(1762,35738289143837),(1763,4362584093),(1766,1031448024491663508),(1767,77380661308244735987212496),(1768,35737685082148),(1770,136903694934197),(1772,9445818456959444811989),(1773,7423673912400549873440004898406470),(1776,1315079681447600149),(1777,1031448573777354885),(1778,136905708314849),(1779,382851049645481989),(1780,1031424932129833108),(1781,9445881521099398504638),(1783,1148550411634393254),(1784,2576128490155799620174094440783916),(1785,2576168108166656024956687278940204),(1786,88859885128367218314625030),(1788,53332018757692),(1791,53332488618049),(1793,391858251249369095),(1796,3099395315890183536646),(1797,6308945939),(1798,140204444647649),(1799,105007723020320),(1800,14832099388),(1801,35738288914461),(1802,1148554810285105367),(1803,9194176532),(1805,1459212463857246217),(1806,35736074240020),(1807,53332018831392),(1808,100617059352726),(1809,140754200305877),(1810,69826371133527),(1811,17114800341),(1813,572010484829167671),(1814,53332153114644),(1815,454899300049461268),(1816,1040435979809628329),(1817,311992929976338370547801489474),(1819,9003033546046249164948),(1820,66498779337645340180627590),(1821,1085491219751551172),(1822,2150183031687485842189613885603844),(1823,47832447107091),(1824,67075914219597),(1828,15503482966),(1829,508963939276062756),(1830,35738154803217),(1831,999917878961578119),(1833,127008694296791),(1834,69826371084375),(1835,572017629976780822),(1837,2576128491667288936085707345477676),(1838,1022438075987951764),(1839,262463238002880242658658484246),(1841,30830043577577798159613956),(1842,8486529194685113376822),(1843,7896165820435117408342),(1844,9187478468785342161058),(1845,1747451633954234372),(1847,1117016417612955768),(1849,1085498366040055973),(1850,2435051291319650533380),(1851,876597),(1852,32038674285319895036256262),(1855,1008926177124515936),(1856,262474421489161483201370275844),(1857,53332622712861),(1858,572013781216305199),(1859,999917878961954963),(1862,14227513365),(1863,4686022496006420889679),(1864,7248289851),(1869,5704687645),(1870,77078245444448234050519202),(1871,8117540287063663362181),(1872,8117526774614708363397),(1873,47832917008437),(1874,959356337337671742),(1875,7181320242),(1878,53332018872340),(1879,4685981960860726730799),(1880,69825498636350),(1883,1031448024021344392),(1884,9408695262138332397718),(1885,1148522920622260288),(1889,1148550411634647206),(1890,572013783364026447),(1891,7248535643),(1893,8449599694789077630998),(1894,53332488618001),(1895,132506520756388),(1896,1099008066954502340),(1898,51682885427238),(1899,126450682994709),(1903,104465886945415),(1904,594279228904221104729859915912),(1905,1564835),(1908,35738289086512),(1909,33853833920188962826453008),(1910,311992929976338370547667230786),(1912,14905446628856175190060),(1913,136347495669845),(1914,1842020080779714564),(1919,7248240693),(1921,53330676531248),(1922,32038674276312695781498884),(1923,7248502869),(1925,2150158270771006118243477641109550),(1927,119860593524764),(1928,62126769553453),(1930,47832446869511),(1933,1148544910854865062),(1935,9408956494009484279928),(1937,391858251249393671),(1938,123151745458197),(1941,1085493417432424617),(1943,17593662578695),(1946,140202699489448),(1947,77077913330979720920457388),(1949,9371981942711529709673),(1952,55531511709741),(1955,59379802447925),(1956,1324114371378864147),(1957,1031427681043259561),(1958,67623992074276),(1959,105015642783906),(1960,2150175607069896720337864199553028),(1961,6241820736),(1962,990910679572848773),(1963,140198672515126),(1966,1008906931979452512),(1968,1842018981268070406),(1970,4686022496006420889647),(1971,262470492295739762522475110406),(1972,74356280534697629862477956),(1973,59377990410260),(1974,1153054009516753069),(1976,123151745474645),(1977,3837386691973973352455),(1980,9003092097789073129668),(1982,3136216737647807332357),(1983,69218973125743050730143876),(1986,15089828501748025819153),(1987,72846303851796762539081878),(1989,1080989263015518272),(1990,495453140528324615),(1992,1153058410179903542),(1994,1076464776828543126),(1995,132506654990502),(1998,125909249466501),(1999,8855464099249048592480),(2002,130857387548838),(2005,67703757040556258896658487),(2009,2576128490155799620174094575067180),(2010,959367338091946117),(2011,69826370822199),(2012,936862535100989575),(2013,9187577550725990121598),(2016,136347495440417),(2018,1031443075212312709),(2020,7674728292422779461664),(2021,10939441173),(2023,15089945617330784911409),(2025,124807321936022),(2026,1144014372185055295),(2029,1080990362527146012),(2030,1148550411634614448),(2031,47830903455763),(2032,2150185501824687082370019671310342),(2033,1013431426489106595),(2034,8302025743848468381841),(2035,604187283170069174885906292932),(2036,8449626720235536687237),(2041,508963937866588197),(2044,8523595823),(2045,14905446628856040898589),(2046,32989308690452),(2047,1040401338749952055),(2049,4685932413567103328260),(2050,292763115857379348),(2052,9150598491986426708088),(2055,69825095983126),(2056,756683909819277361),(2061,29139205857288),(2062,436884901539848214),(2065,98966181159044),(2067,122106193731488467680346156),(2068,123709823836305),(2069,508960089374457885),(2070,66800826311576018872311944),(2071,860240859504279581),(2072,8302016736099391078512),(2073,92365486825505),(2074,122105677222655503660146720),(2075,270233571774644229),(2076,4169432591651232735311),(2078,1085497266528452719),(2080,1143967638042107932),(2081,436899197472735261),(2082,572019281995980887),(2083,122105677222655503324413981),(2084,18777495598732707710884520402922766365),(2085,2292174748450641606618551853170694),(2087,1842008535035191302),(2089,3874280177923510427670),(2090,1035953266741813312),(2092,1080990362527146048),(2093,15369674915),(2094,262463238002875734110222065670),(2095,468430990323638319),(2096,118761216049287),(2098,132505782591621),(2099,56631157776391),(2100,1080933736537448515),(2101,33249297426088228964261943),(2102,1108005919353659539),(2103,18777495591301440291835475201387315209),(2105,69825297080375),(2106,1080995317645107374),(2107,1148541614467727558),(2108,1108003718115508287),(2109,8302021240249244057760),(2112,74356280566225577106915463),(2113,1108009217821393103),(2114,8117540287063797563573),(2118,2576128491667288936085707815362606),(2123,123314344747336098625716290),(2124,657599221734318173),(2125,963836847690784832),(2128,136905372737751),(2129,1031432071169875988),(2131,2211045119104011747347490360803356),(2132,572017630178107414),(2133,55011511845290076996640831),(2135,1148540514956050595),(2137,2150170653798176453410861072367660),(2139,1144032512986611838),(2143,16375898164),(2145,15905841244),(2146,46733270949908),(2147,1148536114761842854),(2149,62126769537041),(2153,6198754589239519977489),(2157,62129185718355),(2163,62129320009796),(2172,74357129229051205103542439),(2173,67103426741923787264245910),(2174,609133602681357481412095959123),(2175,32039153918684608174850087),(2182,118209782268051),(2183,8449568166842706763911),(2184,17614380564842423958690922368594124804),(2187,75263823593770421912248452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720984 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c554814906c9 0x12aa1b2c88110f6 0x1fd227fc1451aee 0x35e45bc82d91b5e) (w 0x126c008836509fe 0x13ec674861e86cb 0x225c2ce85df0b4a 0x224c439889f0fc2)) (q (w 0x11641b288991136 0x263400280110496 0x5b4066849b0cbe 0x2943368d3f03ee) (w 0x29624d89590a56 0x1e5a066ce9b0fc1 0x34a20fbc101020e 0x68a0b8c5c502e2))) (q (q (w 0x242c42841a385da 0x92e21184210f72 0x2c921b2c67505f9 0x19c1b842cd859a) (w 0x19ac28282fc80cf 0x3146bd42fd8022 0x14ae1fc8af089ff 0xc1a17fc2ff0069)) (q (w 0x10b40d886a90abe 0x18cc2ab828c8363 0x3e465d80310362 0x133c02986af1c5a) (w 0x6c65cd803481f3 0xc1e31f865108c9 0x153a2abcbc10e69 0x340420b840d0ee6)))) (q (q (q (w 0x6444f6455f90a6 0x13ac3ed418f831e 0x321c22185428323 0x622221c773092a) (w 0x175c27187911ada 0xe342b889f30072 0x198c1a380c10aa2 0x214c6808d0f0abe)) (q (w 0x13c0d44567892a 0x328c1048d08809f 0x29d423b85250d5a 0x2eac77a80510806) (w 0x8260ab883f109a 0x11dc06f85251495 0x214c02982a914ea 0x1c34104884b0022))) (q (q (w 0x3bd40288115000e 0x55c41f884d1756 0x28b478a80a8800f 0x2a600888531a02) (w 0x212402582c1030d 0xc841698035018a 0x16940ab80f5022a 0x214430780a91096)) (q (w 0x1c08c40a982ae 0x41ff81571a56 0x2a408c400781ea 0x55c30380f5000e) (w 0x2a6819883c800f 0xd5c1b9903d1299 0x198c2a88db081bf 0x61e2e085c31092))))) (q (q (q (q (w 0x8263ed84791635 0x29e21b9c51f18fd 0x210c24984cf1baa 0x167640180348b07) (w 0xfb42e2c4bf1565 0x365423c80c50682 0x1726246865f0872 0xbac4de851f1fa9)) (q (w 0x346c88b883d0636 0x55c2e4803501c6 0x123421c8d9508f2 0x20f43fe85830cbe) (w 0x26f427f883a8b93 0x1f6c0ab831b05d6 0x211441e84791a36 0x19c42f844ff806a))) (q (q (w 0x175e07680f71076 0x40d412c89a31075 0x1b4436c88510c02 0x22fc18d82eb0dae) (w 0x20f4008884d08f2 0x13cc3b4839f0cd6 0x197c695884d107e 0x13b4562883d02ae)) (q (w 0xd41d984ff0322 0xaaa0c8c5c9108a 0xb4c3ed85ef89ae 0x135c5594601907a) (w 0x64230fc2d30c1f 0x3a0423a41918c02 0x113469580d70196 0x55c53c86610bae)))) (q (q (q (w 0x212c1d9883d109a 0x210c267842d0022 0x19b62e488450322 0x314357ce2d1089) (w 0x1b361698ab28d87 0x64442186c30cd9 0x146c87d41918b92 0x297c3fe84e50a9e)) (q (w 0x2152272c83d02ae 0x3140c884e50412 0x82457d88428413 0x1abc27f88428413) (w 0x11e43ed85ef018a 0x11ac2f6820889cb 0x14642a7420989ca 0x14742a744e59b0a))) (q (q (w 0x2f44e644ff895a 0x367c56a8791189e 0x197c33787fd12da 0x209c1a4855309fe) (w 0x442c1893507a6 0x215205ec2090322 0x97c01a44ff900e 0x1476261852e84bf)) (q (w 0x289a2c1c6d91b09 0x17b633585c98db2 0x19ac36c902f09c9 0x211442884ff107a) (w 0x13cc82444e58fb6 0x40ac00384c489ff 0x33c426883f0a66 0x175c57f8115018e)))))) (q (q (q (q (q (w 0x139430080350cc2 0x2b0c05487db08f2 0x64410480bd108a 0x8444214007907a) (w 0x19842eb811511ea 0xaac01a4191908e 0xd20c8c7db0322 0x1b7c51342098fca)) (q (w 0xc2c28c42ab8ce2 0x179c5fa861489cb 0x9445ef837c8baf 0xdf63488ad10596) (w 0x18060a480d12009 0xc8466381e31e99 0x45230ac2cf035e 0x9437a466d951a))) (q (q (w 0x46c09c80f301de 0x960a49035022a 0xc6c11582af0395 0x4d4651802515ea) (w 0xd2012c2d90292 0x9e401a413582f2 0x9e613e803482f3 0xd213ec2810069)) (q (w 0x9fc01a427b84f6 0x9de13b803484ff 0xd2072c26701c9 0x38401a42818daa) (w 0x38e071803481c3 0xd2157c6610069 0x199401a46618cce 0x5fe0bf80348ccb)))) (q (q (q (w 0xd212dc25b0069 0x60401a425d84ba 0x6160c280348303 0xb920c4c2670311) (w 0x29ac01a42e584ce 0x17c62f880348ccf 0xd2357cadb0069 0x2a1c01a46c3967a)) (q (w 0x1c3657080348dab 0xd210ec21d0069 0x2d1c01a4745968a 0x1e6e4a480348f23) (w 0xd23f2cc970069 0x32f401a4803937a 0x1be637c80349037 0xd240fc2671aa5))) (q (q (w 0x6e401a4839993a 0x21666f480348373 0xd242dce390069 0x99c074485f9936) (w 0x21867da803481d3 0xd2431cea10069 0x2c7c01a4865982e 0x21a679b803490cf)) (q (w 0x2402101c2030069 0x3d2c01a486d84ce 0x21c64c2803490df 0xd2457cf9d0069) (w 0x99c81148b39c62 0x22fe6b68034916f 0xd2465d0850069 0x69c01a437986f2))))) (q (q (q (q (w 0x235e5088034834f 0x2a5a14bc267052d 0x2d5c01a490184ce 0x1160228034922b) (w 0x182a3e4c7c90069 0x1e9c01a460b84ce 0xade15b80348f4f 0x3dfa1b7c36f0069)) (q (w 0x59401a426784ce 0x236c00888d2806b 0x24662a884ba82cb 0x254a49bc4db0e99) (w 0x1a4435e82a107ca 0x3747be8272927b 0x4ae095811881bb 0x3c2a49fc6350b15))) (q (q (w 0x184c76382a717ea 0x25a44ba81291d1e 0x118a153c691062a 0x10f42708127069e) (w 0x198c7bc8d70824f 0x25261088495068e 0x22843fb82d90bfd 0x1c14093888e9297)) (q (w 0x243c1a4836306d6 0x252c2d2838d0716 0x5b41088f1f092a 0x49e4a48905123e) (w 0x1f4a048c0911891 0x22843fb80911216 0x49c2118ad88123 0x1fdc16c81490122)))) (q (q (q (w 0x196a048c8a1123e 0x20f2093c69d04ba 0x21443ed87b921a6 0x246048876f014a) (w 0x332a1b1c4791565 0x11e40c8469d881a 0x144c2a084bf09d2 0x1a740528523108a)) (q (w 0x126c04886db05fa 0x1c16160827e8323 0x12fc4288a731091 0x142c1f785410d1e) (w 0x19ac24d80110322 0x1b6c17e869d014a 0x1a7424d89b90122 0x263a0c8c6db05fa))) (q (q (w 0x394c1b243ef981e 0x142c2a48d2f0d3a 0x235c32a8d7086cb 0xe0c1c6806110be) (w 0x1e442bb476f86f2 0xab616382ac911f 0x24ce21c848b1265 0x4424a4c0c71fbd)) (q (w 0x1f404986ef01ea 0x4e4253812280fb 0x94c389807d0266 0x9d413787350e62) (w 0x3440a482d915ea 0x240401b832e80fb 0x373421e86810706 0x1dcc643834708b2))))))) (q (q (q (q (q (q (w 0x44628588ba8127 0x1a72099c5c3054d 0x11662478e9f161a 0x129e81886070139) (w 0x24440a281d31131 0x123c21081110a86 0x87c72988810a06 0x5cc1de833c8d03)) (q (w 0x170c6e88cf91e8e 0x82c39a875d1132 0x11a414684071dfe 0x1a045c8890d0b86) (w 0x34e442d80ed049e 0x111c2478097161a 0x282447e89090872 0x140c4128e69121e))) (q (q (w 0x1a0610f8e531102 0x191c231897b0a2d 0x140c41286810c7a 0x145e21c848f1ca6) (w 0x118c059897b0f65 0x420c1b08e9f0c7a 0x123c496840d1616 0xb6444c440d8872)) (q (w 0x232c06287ef1186 0x10e424783410422 0x129a340c21f1102 0x1a04206c40d0a2e) (w 0xe1402e87aa894f 0x31041b384590166 0x25c431e84a71a3a 0x103420b83410422)))) (q (q (q (w 0x22da206c439091e 0x232c2868acf0bf6 0xd0421c89710c7a 0x105e108848f082e) (w 0x4ec6a0834f0029 0x123c8418acf116e 0x7a09dc4170872 0x24b423f801d15d2)) (q (w 0x191c6a088b701ca 0x105c21c848f0c7a 0x1f4c11988a0869f 0x25344244459923e) (w 0x15f455585dd048e 0x21fc30887de88ff 0x2e4423f86e0894f 0x18fc25e813f08b2))) (q (q (w 0x3d5400a80370842 0x150c2a28d431a82 0x4ec1ab88b7027f 0xd3c8418829159e) (w 0x87c5048439091e 0x13b420b840d0afa 0xada22cd02912f6 0x51c088879d1b82)) (q (w 0x1f943db87ab0f62 0x40a422c8839117e 0x87c21c848f12f6 0x140c1a78d3888b3) (w 0x22fc059892d003e 0x11fe20b848f002e 0x1ec43ce897f056d 0x18f433a834f1a82))))) (q (q (q (q (w 0x116410f8439091e 0xd3e23f850d12f6 0x310c22cc9550635 0x4440a390b7056e) (w 0x1f9442d87ab0f6e 0x40a44bd848f1072 0x14344148acf0872 0x39409d813e8223)) (q (w 0x2b3c41483570222 0x40a4286834f2106 0x10e4247847f12f6 0x10342be821f1412) (w 0x36240104111882e 0x11841a4821f0f62 0x118c31e80970cc2 0x123c20b84390222))) (q (q (w 0x34e405d84bc812f 0x420c04b801f0a06 0x444231863d0c7e 0x25e21c848f082e) (w 0x244447e8aa11219 0x1384296801e8177 0x2042088c09709c6 0x4ee22e83851c9e)) (q (w 0x4ec23283490911 0x1a7462785091b1e 0x10e4247816d013a 0x44404b84e309c2) (w 0x4ec4a383a6827f 0x4ee1b08d8f0872 0x4ec4ba82f31011 0x444210850912f6)))) (q (q (q (w 0x20dc09f848f012e 0x123c4bd813b100a 0x4fc2108111012e 0x420c33e85091266) (w 0xbcc22c42b78872 0x20dc3db814703ee 0x2d9c00988050fb2 0x177402080630276)) (q (w 0x10840888097056e 0x123c284892d1266 0x420c33e813f06c2 0xcbc08540418872) (w 0x10400d8fe3002a 0x138c088813f0842 0x106247809709c2 0x3712031c2f31121))) (q (q (w 0x18c04bc7e7056a 0xf0a085c89100c7 0xcc782411183ce 0x170c5cf83e917de) (w 0x21e4020887a8277 0x138c2708bc6827f 0x18f43268278856f 0x293c5d884b6869f)) (q (w 0xfa63a687f68787 0x1ab466383c10b9d 0x30c44c7440d85a6 0x11664a98df2882f) (w 0x3c1a22ec1810ae9 0x96a1c9c3931796 0x2c5c0c6829f198e 0x11962e185df0d22)))))) (q (q (q (q (q (w 0xd3a0d1c1a31cd5 0x84c503434f818a 0x170c0404213841e 0x1ab41fc86b10d2a) (w 0x12262c087e888ff 0x1f6c29784f3046d 0x8de422884708f2 0x139a25bc6330d55)) (q (w 0xb7c30743c5878a 0x14cc0a28066897b 0x3b343da4067908e 0x1fac0b087c68a07) (w 0x5842c0850282c3 0x1bc1fe8421084a 0x12fc1a383890706 0x261c25e87de82c3))) (q (q (w 0x3142bc8d3b0cf6 0x139c21d84af1ae2 0xdc406084b502de 0x584331846b18e6) (w 0x428c3f045038a46 0x209c06283470a13 0x12f606284bc8a2f 0x145a09bc14b026d)) (q (w 0x1fa225ec827097a 0x140c25e8c5b026e 0xb2209bc4bf068e 0xdc406084bd82de) (w 0x4dc0b087eb18e6 0x145e29f81408a07 0xfc41fa83f30c56 0x62405a801f0366)))) (q (q (q (w 0xe40fd80e5116e 0x192c18685711ae2 0x10841a386630c92 0x14b643b84e30ee6) (w 0x8fc01c801f065d 0x14fe82d85510182 0x145c2a481450235 0x2cc062806f0842)) (q (w 0x416c1978ccf016a 0x14fc1b883f519e6 0x21dc3b984e30a5a 0x35c205ac1610a06) (w 0xd1c03c80370c16 0x140c43b80b5006f 0x1a442e082e8816b 0x250c32488fb0ae2))) (q (q (w 0x10e41a386631806 0x12f476741618082 0x22dc0b084ad09ce 0x1043f58827006e) (w 0x58201bc137016a 0x211a059c8270166 0x10c2ba8621037e 0xf1425680b3075a)) (q (w 0x1043f58037071a 0x416c09b80b5104e 0x12d41b84037868e 0x21dc2734043873e) (w 0x99c32a807716de 0x3c48082971ae2 0xde1a38663006e 0x195421e8fe901c9))))) (q (q (q (q (w 0x198c01b845f08c2 0x103c8874037868e 0x10f4363881f0662 0x14e2059c34720b6) (w 0x139a05ac01b081e 0xcc41c188cb0842 0xde482d832f0742 0x418209bc347006e)) (q (w 0x1e6a05ac0b50832 0x4da0b0c8af0caa 0xdc0b08347016a 0xea41fe8066816b) (w 0x418425884bf0ee6 0xeb43248d9d0aa2 0x12b41bc905b02c2 0x10ec1a380371196))) (q (q (w 0x18840de4067816a 0x184036806708ba 0x416c0b083ad20c2 0xd1c01b80b506f2) (w 0x46c0a2814080c3 0xe24037805d00b6 0x12b46b880c500c2 0xeb421d88cb0962)) (q (w 0xde482d8161016a 0x14ca02dc347006e 0x27840c08847151a 0x12fc83083fd00b6) (w 0x1dcc21d83ad1196 0xdc1bc8161016a 0x14ca01bc34720b6 0x16e1fe8ac30152)))) (q (q (q (w 0x428c08f80c51001 0x1f84030c34705a6 0x16c0c0816f0b02 0x14cc0aa87d480cf) (w 0x410424440b59426 0x19c62b8574823f 0xdc1a3805b0702 0x10f421d86c680b7)) (q (w 0x2bbc851889480cf 0x19c02d8137868e 0xdc24a8419081e 0x60462b845c82c3) (w 0xdc1c0834702c2 0x19c02d884682c3 0xdc24a8419081e 0xdc24a813680b7))) (q (q (w 0x16e0b0805a826f 0x22540de822715e9 0x203403b838700da 0xd1c0b1886301c2) (w 0x1ac20b0c037092a 0x58425f845b0e0a 0x170401b805b0cc6 0x278432b834708ba)) (q (w 0x12543f581370302 0x1dc7dc4137806e 0xfc474e824682c3 0x5862fc8161070e) (w 0x2dbc6f180b30301 0x4dc32a843b13c2 0x186455541378cc6 0x17415142478a32)))))))) (q (q (q (q (q (q (q (w 0x211a133c38700be 0x4de01b8495026e 0xfec564808f03bd 0x4202047c5f90a42) (w 0x6142ba429780d6 0x161c4f541858ba6 0x28c461382bf0e66 0xbe426984c31daa)) (q (w 0xa0c0028eb11426 0x1fa2151c0f709ea 0xdc2458a1309ae 0xa8a174c5c1026e) (w 0x4dc17485c10c0e 0x28c43c390028547 0xba627a80f71daa 0xba44718e8519cd))) (q (q (w 0x93c141800501aa 0x26745f3863b0156 0x58c25f869103fe 0x11741278987018a) (w 0x3b4409b80370916 0x198c2b8854b0caa 0xd1c151857502de 0x21146da883c8157)) (q (w 0x4dc01b848b0156 0x382c7e48d648157 0x2af44c48b8b001a 0x20f408a8c1f004e) (w 0x111c1ee80a91096 0x3dc1418005026e 0x1a0a151c34700b6 0x3c542798fc91312)))) (q (q (q (w 0x9c08c90531716 0x2a4425883d022a 0xf741418005088e 0x16c1a382a301ee) (w 0x1f2c2a340a9826e 0x2a4414683dd0b0a 0x18d4317863701ee 0x380c2b885c10b6a)) (q (w 0x2a431b86350a96 0x2a609b83470cc6 0x29ec54885271f91 0x3dc76a828d0c72) (w 0x330430c86d68547 0x174c42a8f35060a 0x3b3c4f085750c9e 0x416c054816f061a))) (q (q (w 0xa8a054c0ab068e 0x30c2e08ec3031a 0x111c05480c11da2 0x4dc02d83470cc6) (w 0xdc24588450156 0xa8e3248c668153 0xba60b78b8b0301 0x17e41c0c5210545)) (q (w 0x193c1238c6107eb 0xc3476789e10aea 0x23b4449830505d2 0x2ac01b848b20b6) (w 0xfee1a380a91e56 0x2a4795905b0609 0x2d2a1fac3f5068e 0x3b3c2ba83f5048e))))) (q (q (q (q (w 0x3cac182864f0c92 0x91e82d83470152 0x5bc13682e90a55 0xba65f38181049e) (w 0x3dc0c08ab108d2 0x261c0628e5d097e 0x2ac123816f0302 0x91e1fd80a9068e)) (q (w 0x3f2429481930169 0x18c453a847306ae 0x3dc09b805b0d52 0x111c06185750b82) (w 0x2a41fd80ab068e 0x2d426b87f8816b 0x2d60558137048e 0xba2059c43b0165))) (q (q (w 0x3a8c5588163097e 0x2ac0b78987018a 0x378c4f081810166 0x198c05a8b6f0152) (w 0x2742054c3fb01ee 0x12b4258899105ca 0x15d2055c3030d36 0x25141c340b599da)) (q (w 0x18b431281b3047a 0x18443941938dc6 0x6ce6d0829a80c3 0xf6c5fe80711ea1) (w 0x14cc08c80270a5e 0x122454683dd079a 0x3b42fc8b4b0766 0x2ac0d98fd30c52)))) (q (q (q (w 0x2f9c0c980610606 0x15d4324865702de 0x198c82d85711da2 0x16c24a848b0c0e) (w 0x3cac22a84bf0152 0x126409b800b068e 0x12bc2734071806e 0x34416987e08327)) (q (w 0x196c126826d04e2 0x5bc0c9856f0cc6 0x125403885d108aa 0x284c0614193806e) (w 0x111c03081930cee 0xdc22a84bf0152 0x1860b780710b82 0x2d2c0b0837b011d))) (q (q (w 0x47a047c64f0156 0x23c546852f0b02 0x21ca047c4bf0916 0x3044f0808f1e8e) (w 0x17042e88061061a 0xd1c82d8f2b00e2 0x2a409b805b006e 0x16043ef4061897e)) (q (w 0x17e42908e9c80e3 0x215432780ab1696 0x174c03884bf1426 0x3b3c4f085750b82) (w 0x2a409b834720b6 0x1254639408f80c2 0xa4c536411f806e 0x154454f867b1a76)))))) (q (q (q (q (q (w 0x541b884af0912 0x4dc22380c3023e 0xe41c3804308aa 0xdc245805b068e) (w 0x1840478189001e 0x290c2b8411f8cc6 0xfc436b82a30d1e 0x19dc055801507e6)) (q (w 0xe1c021811f0606 0x416c0c4800f0072 0x16c24583470cc6 0x1840478037097e) (w 0x2ae3648b6c8087 0x2ac08fcc730c09 0x15c431686490cae 0x2b742e981ef1ce6))) (q (q (w 0xd1c3318043039a 0x23c01b805b092a 0x53c3a8404380c2 0x4dc021807080c3) (w 0x430c22e40438152 0x2a41a3888b1076 0x47a047c043097e 0x170431686250436)) (q (w 0x32ca055c4bf1426 0x30c2ba82770b82 0x2ae37184bf0156 0x2aa08fc5dd10e9) (w 0x1264223808f008a 0xdc22d805b092a 0x1ac2047c3470086 0x314a055c4bf08f2)))) (q (q (q (w 0x30341ed83b909de 0x2f9c0ab85330a5e 0x181c055883d097e 0x6e42458555108a) (w 0x4dc021800b08b6 0x9ea055c0370932 0x13bc4348b230582 0x14bc29984ed09e6)) (q (w 0x144398157060a 0x116c055848b10f6 0xdc09b80a9097e 0x10c0c2905b0cc6) (w 0x21ca021c08f068e 0x13ac27984ef0552 0x122c43d80050fbe 0x23e09b80a9006e))) (q (q (w 0x4dc1a385810a11 0xa5c13340a9818a 0x58619980ab9e9e 0x3a740618a011089) (w 0xe1c1ab8cf307e6 0x174c11f800f0072 0x10ac03380b30306 0x15c45b7864b0ca2)) (q (w 0x2a472e816313c2 0xd1c331905b088e 0x4dc02d80370916 0xcc201cc08f0086) (w 0x22bc325843d0156 0x16c82d8e5d02c6 0x96c1a381850086 0x31aa054c08f0072))))) (q (q (q (q (w 0x210427a89c505ae 0x1bdc3f887ef0fc2 0x4a426184d709a6 0x30c2e086911426) (w 0x2ae32486770ae2 0x2ac13e80ed0cd9 0x198c82d84471e9e 0x122c0228347030a)) (q (w 0x4dc00580a9018a 0xdc24c808f0072 0xc340b089e0806f 0x2a407080e3006e) (w 0x23c01c818504b6 0xde1a3905b00b6 0x214a01cc0e104f1 0x24e4444405b8302))) (q (q (w 0x2a67e088a0811f 0x2ae3fb806f2036 0x8d469e875906dd 0x214c62480790302) (w 0x2a401b891f0cc6 0x1eaa055c0ab1142 0xdc413883901c2 0x1dcc34e876e8167)) (q (w 0x4de1a3905b092a 0x117c06289b1011d 0x16c3d3408f88c2 0x2a407b8ecb08ae) (w 0xc320b0ca0911d6 0x222412d8f6900b6 0x1ac036808f02c2 0x198c82d8017001e)))) (q (q (q (w 0x282447580a9068e 0x397421e88d680b7 0x416c02d885f10b6 0x27d202dc037068e) (w 0xdc1a3845d078e 0x2ac1a3838710a6 0xf3c4fa405b80b6 0xd1c02d885308ba)) (q (w 0xe3202dc0ab006e 0x23e424a87730d3a 0x1ae0558037068e 0x1fdc03585ef00b5) (w 0xd4a035c05b1382 0x20fc11b408f804e 0x211c41e87db02a2 0x432054c52309ae))) (q (q (w 0x1b7436986d10ca6 0x211c28981c50cee 0x2122054c30b0152 0x1a5425f8b330886) (w 0x56c18d81cb1822 0xc84118822b2022 0xa0c3fe884d0292 0x2144359883d05b2)) (q (w 0x1f6c10f80a90a26 0x13e027831a8153 0x85a054c0a91075 0x11e457a86ad0d26) (w 0x1f6c41f884d107a 0x275c44e88508157 0x152425f84790156 0x10540ad85111fca))))))) (q (q (q (q (q (q (w 0x1b7461f40ab87ae 0x13742658fb2821b 0xbac086885513ae 0x129418d8851045e) (w 0x20f423c890b029a 0x1f6c1eb883f109a 0x4182055c0ab0f72 0x159c680855f068e)) (q (w 0x48c81b414d8cfe 0x1c4c1178c351416 0x1ee44a4804f0642 0x213424f907b02b6) (w 0x11e43ed8607107e 0x48e41e8041108a 0x18e4215826f1195 0x13c265876910d6))) (q (q (w 0xd0406286910d5a 0x48c2a783b30422 0x2ac350883f109a 0x10442284790fb6) (w 0x1f6a091c421107a 0x48e091883d0292 0x21540b0c5131175 0x48e05586a10246)) (q (w 0x21242318cf90cc1 0x11846e68067066a 0x19e41e86a10422 0x3140a289390151) (w 0x48c428814d00ce 0x19e02088450156 0x1a8403385130a85 0x33c442540678156)))) (q (q (q (w 0x4a42a0818709da 0x19fc03388550dc2 0x48c42884790d42 0x92c3ed40678156) (w 0xbea033c83d00ce 0x10cc3a9847301ee 0x19a054c9eb035a 0x30d420b4067892a)) (q (w 0xc8426984c303ce 0x275c663815718b2 0x1472055c69105a6 0xf6c741412389e2) (w 0x1ab434985330552 0x1f6c23c814d89ae 0x211c41f883d02ae 0x104423406780ce))) (q (q (w 0x2f60338853017a 0x1d3c34884fb1601 0x52435780d106c6 0x20f441f884d0fb6) (w 0x4442580bd108a 0x214c24b806710a6 0x247441d40bd80ce 0x1a4441e80bd0ce2)) (q (w 0x214c008884b0bbe 0x1b7c6ec40bd80ce 0x2144708806710a6 0x3eea05ec479017a) (w 0x19c42984970cbe 0x1c42340bd817a 0x2f60338853017a 0x13b441e897f10a9))))) (q (q (q (q (w 0x2f4289883b017a 0x19c4298007108e 0x211c28980bc82c7 0x61e0338853000e) (w 0x215467882ab10a1 0x444258163030e 0x1c42380bd09da 0x184a003c06710a6)) (q (w 0xb3c118826d03d6 0x2f61618ffc80cf 0x1f6c23c88f52189 0x1a92003c0071086) (w 0x114a0b1c0d916be 0x107c18d4187962a 0xc7c08f86bc8313 0x64e1798bb6823f))) (q (q (w 0x11341da80d713f5 0xed43a541ad8896 0x29a413f41b388a6 0x71635384528373) (w 0x3dc49384f301f1 0x85e33a837281f3 0xc546d482f51cb5 0x28cc2ef8c4b19e2)) (q (w 0x22cc003421b8d22 0x17a427d83e2845f 0x239c0d4412d825a 0x177c124893a846f) (w 0x91e74889ee847f 0x1a124cab50d59 0x67c003424b90de 0x142c5118006833f)))) (q (q (q (w 0xbe40ff902684cf 0xa4e267887884db 0x21f443c803f10f5 0xaae1b39076852f) (w 0x3172052c0a5000d 0xe7402782ad17ea 0x5642dd81230ed2 0x5fc003404f8d22)) (q (w 0x6fe0df800682ff 0x1a09ac135000d 0x60400341a18342 0x6d60da80068303) (w 0x9ea0cdc19b000d 0x14a172c63f0ca6 0x92446142e98b52 0xbee16f8bde8493))) (q (q (w 0x2ae20ddc1bb000d 0x16642cd8357031a 0xd5c081430381ee 0xbac187828f0207) (w 0x17cc07b83030546 0x3cc73a43038ce6 0xd4e08a811b01de 0xd8e4398aa906ed)) (q (w 0x24741b7c3e518a9 0x21721b9c633151e 0x13418d8601040e 0xb4408d81150642) (w 0x2184003437781a2 0xed61578e0c86f7 0xfa21dcc25b12c1 0x3fc010837b076a)))))) (q (q (q (q (q (w 0xee43f58109020a 0x8ba1bdc1570292 0x55c0ae422f8616 0x96c4c9800682bb) (w 0xee60ab87c6876b 0x199a0cec19d000d 0x20c330809f134e 0x14442868f0f0e9a)) (q (w 0x41400b82b90282 0x22418080191e9e 0x21940f781f8802f 0xe8c042805f053e) (w 0x414007825b002e 0x5e04480191e9e 0x5c0f881fd013d 0x52425580890846))) (q (q (w 0x647a7815d028a 0x19c40ce829e802f 0x41412d80171f82 0x17e76f8006802f) (w 0x21840104017802e 0x20e08480ff0e9a 0x21c401087ff05cd 0x1d343f288610daa)) (q (w 0x9f431e864b0cfa 0x574003825b0106 0x91a041c149002e 0x312c2f587f514ba) (w 0x80c12087ef0846 0xa842ee83e5000e 0x87c3f3869112ea 0x78417587f10fc6)))) (q (q (q (w 0x1c32044c7d91e9e 0x27e3a686610fca 0x20c04f81090111 0x96c0a484ab0ff2) (w 0x5e00b815d06f6 0x57400b80a51f81 0x172c01d87d0802f 0x145428d809c8107)) (q (w 0x27e1db877e8113 0x506247892d0ea9 0x116459287331299 0x5143ce8691186a) (w 0x14346b385430dba 0x1ea42b281eb14c6 0xcd4191878d1012 0x1534210848f0a46))) (q (q (w 0xd541e583b30f26 0x208402087950f66 0xcb423587ab1c92 0x1504285860483df) (w 0x7bc41986df0b5a 0x7541aa839f0796 0x104196846b1c92 0x7563d58421091e)) (q (w 0x5040a28fcb14bd 0x123c33a86dd06ca 0x170414085728283 0x820f7ca1314ee) (w 0x1e7440481ef09b6 0x1e540ea83430282 0x30e419987ab0082 0x1b746e74141865a))))) (q (q (q (q (w 0x1f4140866683ab 0x30d43db802105ce 0xc8c3c6814502b6 0x1ebc0ed81cf1872) (w 0xcb440483410282 0x41ec68c83b080fb 0x42ac08f41ef892a 0x31640f7814500fa)) (q (w 0x108434889d7097e 0x176c40489550f56 0x1f61a0832d039e 0x1eac7f18ee30219) (w 0x14141d8411f865a 0x1eac08f88bb1726 0x47e24a8341065a 0x416c08f807d0f39))) (q (q (w 0x294419407d865a 0x1ebc03e8795007e 0x8203ec32d0282 0x1f440683351746) (w 0x392441040a58f2a 0x506724832c823f 0x1cec3a182e10a39 0x30ec4aa83210472)) (q (w 0x42bc23e41cf82ae 0x13c06f88370cea 0x307c19081cf044e 0x122c404815712aa) (w 0x7ac2e085cb0682 0x1ecc2a687a91846 0x8b43d5811f0282 0xcb419a83230f1a)))) (q (q (q (w 0x10e43c9807d101a 0x29206fc0a50f5e 0x1ebc06f883315f6 0x48c63540df865a) (w 0x48e34884f51862 0x3b407b8eb91009 0x4620a0c16902d6 0x48c41b814119c6)) (q (w 0x89c0f382070b96 0x3a941d28c3705d6 0x1e34404815712aa 0x5a461c83350646) (w 0x20340528793065a 0x48e00380df00fa 0x26343d88db51011 0x37c03e880d0932))) (q (q (w 0x17b441941418cbe 0x1eac41b882f1042 0x294091814102d7 0xb6c4024141865a) (w 0x231c41080070722 0x37c091816b0282 0x1f4406832d014a 0x37e16081b880fb)) (q (w 0x37c6fc41239502 0x416c05240df899e 0x1a7203ec32d00fa 0x4444c40a58842) (w 0x5ae3f287e68283 0x13920e7c6db05f9 0x54c1dc41e78cee 0x7e62d2903883df))))))))) (q (q (q (q (q (q (q (q (w 0x43e20fec661217d 0x19d41a642038c9a 0x91e2478364845b 0x223a13ec5b11511) (w 0x4461e42818cca 0xb6e2f58ce88573 0x74205bc0b9016d 0x16c462940b983b6)) (q (w 0x76e192892483a3 0x215a053c325014d 0x16043d142fd8bce 0xc962d38dda8603) (w 0x31620d2c6030349 0x19fc0c8432d8d22 0x4b61ac812c8323 0x1192049c4950125))) (q (q (w 0x153402a43438b4a 0xa0c7ab8a6480ab 0x724172434d84b6 0x726329863f0daa) (w 0x1a120c241000d 0x5ec00342438486 0x916122800682f7 0x1a11ec23d000d)) (q (w 0x1ec003423b8476 0x1de03b800680f7 0x1a0cbc197000d 0x60c00341998332) (w 0x1e603c80068307 0x1a0dbc1b7000d 0x34c15d4007837a 0x8062d88200837b)))) (q (q (q (w 0xaee18f8a3f0635 0xb9624780a50705 0xd5633281810aed 0xd541b2ce9b0041) (w 0x1e521bdc33300fa 0xdee3d5837b006e 0x2bca1c8c19f0b3d 0x2f54241439f97f2)) (q (w 0x2f6c3ca839f0c7a 0xe7e198832f00fa 0xcbc1988bd5090d 0x2ee47b383d88747) (w 0x4643ce87b101e6 0x13b41d186750cfa 0x1e5420084050d8a 0x1bc03d848b0f6e))) (q (q (w 0x14cc1fe83870706 0xdec3c983230f1a 0xe9c1d682e51cfe 0xe8e03e832f0742) (w 0xe7a1d8c07b185d 0xe241c1806f07fa 0xe8c26787950916 0x39fc1d887b702aa)) (q (w 0xcbc3d5807d05ca 0xb961d383ad0742 0xe0e439819d0f2d 0x1ec21c4ccdb118d) (w 0x1e5c3ce8db502be 0xe2436f86d9101a 0x1eac4638afb0f5e 0xe7e3398c768713))))) (q (q (q (q (w 0x1ecc2d38c3b07dd 0x119c0218793073e 0x13cc27782a902d6 0x3044606852f0a66) (w 0x1eac3c6832302ae 0x1984223832f0666 0x203403e833105fe 0x19ec1c84043918e)) (q (w 0x11ac08f82e48553 0x20bc1978598823f 0x1e7419987ab0be6 0x158c0e2896e85ff) (w 0xa620b1c0d902c6 0x160401041c5833e 0xe44020880c8723 0x1b321b2c3650f2a))) (q (q (w 0x8423080d1097e 0x12543cb807d01ca 0xe7c1c8880c873f 0xe7e3ee872a8723) (w 0x203217fc67305fd 0x1eac3cb8ae51702 0x20321d0c3910f2a 0xd943d7803f153a)) (q (w 0x231a1b2c3910f2a 0x1eaa1b2c3650742 0x35843ce43919702 0x1eac1b282af1a2a) (w 0xe44406879702ae 0xe441c487948723 0xabc6904389918e 0xe243d7866f06ca)))) (q (q (q (w 0x3f2c08d4389918e 0xe46020879505ca 0xe321d0cbf51dd5 0x1f43d58421091e) (w 0xe321c8c39100de 0x109c03e848f00f6 0xe443d581530f6e 0x95410783728723)) (q (w 0x1e5a145c28b051e 0x52c01043738722 0xb92010c373101a 0x2fa21c8c3651922) (w 0x1e4c60783910582 0x1e341918355023e 0x4264235833300fa 0xe241b28373101a))) (q (q (w 0x14cc1b2866107b6 0x203484c80210a5e 0x202a010c79506e6 0xb8629983db05c2) (w 0xe466508a130a01 0x15461d86ef1741 0x55429d80cb0747 0x1ecc03d87b70f2e)) (q (w 0x39240b381690376 0x1e4c08f8ca705ca 0x4264235878d0646 0xe241b9880d0042) (w 0x47e170852e8043 0x1e72010c37b0041 0x1ecc222816785fe 0x20341bd87930b4e)))))) (q (q (q (q (q (w 0x1ebc1c48053007e 0x3ffc3cb41698042 0xcba17fc0210f5e 0xbfc3d882a903fa) (w 0x169c3d9816705ff 0x1e541c483650666 0xccc17f437b82d2 0x59c0b4879506ca)) (q (w 0xe9e0ed899485ff 0x370c3d880170f2d 0x3784014811b075b 0xec601087af06ca) (w 0xefc05383ad1c11 0xe9c00083b10f52 0x1da43a0871d0eae 0x5a41b2878d0646))) (q (q (w 0x1a44041854d0b9a 0xdec17f87b3025a 0xc8e1c480210f5e 0xa8470580f71811) (w 0x13e431d85eb08e6 0x173419184331caa 0x15341b2878d0d22 0x1ebc1bd82ff0f66)) (q (w 0x125471d42ff8042 0x1e5c0fe832f0086 0x1f43d582ff0f3a 0x1ebc1c4867f06ca) (w 0x860b487950042 0x53c83983e10151 0x3ac44208e251462 0x10e34884f51b6a)))) (q (q (q (w 0xbcc48e88e70515 0x843c940a98d22 0x1f4199836506aa 0x45c01482708043) (w 0x67c0da407d81aa 0xa2e0bd81ba83fb 0xdda17fc0790afe 0xc8e06882d11172)) (q (w 0x283c012432f8292 0x1202199c9170fee 0x263a1b2c48706ea 0x134c27b85250bae) (w 0x8f40ef43758d22 0xd2c02443778486 0x136c19940498306 0x2332199c7f7118a))) (q (q (w 0x1614558437b8a1a 0xe9e31a80f71522 0xa7c17586571255 0x67c2d180ed0532) (w 0xbc0bb43ad8cf6 0x9444ce826f0763 0xece38c872d0596 0x45a1dbc17b0369)) (q (w 0xae2028c05100ae 0x684075405785d6 0x60c55d40eb86d6 0xd9c11141a18aa2) (w 0x118c4ea827a8447 0x3114090427b8cc2 0x36c0dd4121933e 0x286c00340db837e))))) (q (q (q (q (w 0x77a1dcc299053e 0x90c0df43cb832e 0x98c0ce8388879b 0x1ab21c4c96112be) (w 0x60442c43cf9b36 0xf6616c87ea87af 0x3ff21f0c19f000d 0xf7c23943e38596)) (q (w 0xee40dd43ef88ea 0x6da1dcc19d00ee 0x25d20dbc29b0432 0x42ca1f8c2f50bd6) (w 0x1af44a689690b7e 0xfce348854d164a 0x23da1fac4f520cd 0x260c2d483fb806e))) (q (q (w 0x17cc075440f91e2 0x66e0cd85f681d7 0x10562e982430c59 0xc9220bc1810ae9) (w 0xc965b2894d0f5a 0x2be6108a21015d 0x5401044198be6 0x144400ac01f0036)) (q (w 0x1384052401b8a0e 0x7e24a85490a8a 0x7d60fa81fb037d 0x21ea0fdd09b1121) (w 0xe7220fc87900a6 0xcfc53144279f9e 0x133c08f433f81ae 0x5dc38d87a08877)))) (q (q (q (w 0x25680280948887 0x32c06b83a30951 0x2fc2222ca631e0e 0x193c10b83050c32) (w 0x147c1aa8417030a 0xa242058a7a830b 0xbc418f8229040a 0x14cc1ed89570e6e)) (q (w 0x352c2978e1f181a 0x8162678be71822 0x47a114c4a31069 0x47e4528779056a) (w 0x1a94528872708a5 0xa3a144c4cf01b2 0x10320c7c10f031e 0x146400a440b8886))) (q (q (w 0x4312206c6dd021a 0xdca20bc7df1552 0xdce00e80130032 0x133c12783f90785) (w 0xfe621887e08787 0x13640f5856303b1 0x3dac06e8273174e 0x76606c82d314ee)) (q (w 0xc8c3f340cd819a 0xf8c13e8f6a83d7 0x1a54205899c8887 0x16ec22180d50396) (w 0x81c1d9873b0472 0x55c30a83a50636 0x5243f343b385a6 0x110e20a82168817))))))) (q (q (q (q (q (q (w 0x22443f38151023d 0x23540f5411f919e 0x417c0e541eb914a 0x7aa225c3e304de) (w 0x33606688910816 0x12413f825f05c9 0x38f40c086650096 0x32c06b83a310fe)) (q (w 0x6cc160807b018a 0x29541ed82e10f7a 0x55c5ed86c50fae 0x4bc002887d0526) (w 0x126303816d00a6 0x4d413b80c50e95 0xf6c025cd230582 0x14bc29984ed05c2))) (q (q (w 0x5b46a584cf0fae 0x7ae00b825b0c0e 0x1fac13fc2d90079 0x33440d804885cb) (w 0x220437381ea8093 0x33433f804911e2 0x1263038053025e 0x30340d984450a01)) (q (w 0x7ae36283db1826 0x21f41498dff02ae 0x1116029812f000a 0xd341e6c1350799) (w 0x46c08a806f01da 0x1acc40d8444869b 0x2202024c049019a 0x12606680491036)))) (q (q (q (w 0x334024881b10e5 0x5a408383648093 0x196412f8355115e 0x379c1a943558cae) (w 0xd4e14180050236 0x111648484310fdd 0x1d6c4c7826b14c5 0x328c2998ba107b6)) (q (w 0x1426487d70a5e 0x133c6088be70506 0x178c888426b82ba 0x11562a68bd70066) (w 0x55c38d84c91741 0x277401982d702ea 0x9ac5f185c30d62 0x12406682e5099e))) (q (q (w 0x298c018839284d7 0x30341ed85010366 0xc629e86c51c3e 0x1402986b302ae) (w 0xe4e2678be70506 0xb8406583a316f1 0x55c3628ca70a76 0x142678be70726)) (q (w 0x2b9c09140cb8506 0x147c0c28355066a 0x207433a81810cca 0x8e40398ba88727) (w 0x1b0439c811b022a 0x44439a87310de6 0x1418d832105da 0xa43d444578506))))) (q (q (q (q (w 0x46c08a8ba90056 0xb1c39a87310d82 0x30ec02a845705ae 0x115e2a68283000a) (w 0x23dc1c988ef02ba 0x9ac06588f311e2 0x37a065c049019a 0x19940c28355066a)) (q (w 0x225206fc6750302 0x32c0c2c89b07f2 0x1260248283000a 0xffc276804b05c1) (w 0x1b9c267853d0d8a 0x19fc12d80170fae 0x22a44728819019a 0x12402981fb11be))) (q (q (w 0x314528404b8c0e 0x239421887e88197 0x12c20f80531152 0x12e024805311be) (w 0x55c26781eb0a79 0x239445488df0096 0x1acc02481fb11c6 0x1a9c34f404980a6)) (q (w 0x2fc30b404b898e 0x6e205fcf070c4e 0x15d42b983350cae 0x2a9420b41b98cca) (w 0x6e2135c81b03d7 0x12c05f81b98b82 0x8d413a82c1058e 0xcd4091404ba196)))) (q (q (q (w 0x1ec814838d097e 0x12a05fc48f0846 0x2fc25587b50992 0x19943f787f106aa) (w 0x9fc14180050302 0x8d422483528097 0x23fc1dd90fd062e 0x2f9c5ee8bad1212)) (q (w 0x12fc81440bf8b66 0x115486586b10f6a 0x1fb42e18c1b1d22 0x9fc02580bf0fde) (w 0x123c285867504d6 0xeaa025c0cd0092 0x43f45f789630076 0x136c2298631085e))) (q (q (w 0x22643f080d31992 0x142c33a804b111a 0x1fd2025c049091e 0x21ca05fc89f04fe) (w 0x10543f6412383d6 0x9fc3f78457042e 0x34c52f848083d7 0x7ac33487e10856)) (q (w 0x51440d812317ce 0x1b746b38247097e 0x123c02580bf0842 0x33433a850b06e6) (w 0x1bdc5aa404b8092 0x170c091c67f07d2 0x9fc1f441eb91c2 0x19fc024804b03f6)))))) (q (q (q (q (q (w 0x3b5c26880248093 0x23c448488b51fb6 0x1acc30385a920b2 0xf6c0d9404b8092) (w 0x2a0c2688cef0a66 0x23dc48981571fb6 0x13b406f426ba0b2 0x21f473281570d8a)) (q (w 0x147c06f8392862f 0x55c267803086a7 0x1acc1a9898311fe 0x640b4403188d6) (w 0x260a0b4c01d0026 0xc42aa85a7088a 0xc60b48005062e 0x46c113806f037d))) (q (q (w 0xb0406283178642 0xd4e0c0824b07ae 0x12c135881b0061 0x37a018c0cd0092) (w 0x37e0b486b3182a 0xd562678a7f1d59 0xc444a80df20a9 0x124066804b04d6)) (q (w 0x12e13f8fda8063 0x37e36e84210885 0x13a4206813d1a3d 0x91c10b82431eda) (w 0x12402586dd1ace 0x123c285867502d2 0x37c82c404b8062 0x124018804b20aa)))) (q (q (q (w 0xcd405a403182d2 0x136c16c804b9502 0x2e440c08fdb016b 0x2382135c049019a) (w 0xa4407c43738b4e 0xe4c1b988e28727 0x6b21b9c9831cca 0x10b414886c507b6)) (q (w 0x21ec26781570a7a 0x8120d6c88310fa 0x3eac46f420582ae 0x15540d6820511e6) (w 0x181c1b980050c0e 0x81600b8352835b 0xb8416c84cd16f1 0x260c3bc8d4b0d8a))) (q (q (w 0x9ac0d68017040a 0x6b60188049019a 0x21ca135c39310e5 0xb8644d888d0862) (w 0xf5c16080c506a9 0x41543f082e10496 0x12406681ad112a 0x1bdc26d804a835b)) (q (w 0x169c470818107d2 0xc40d6803f0f76 0xc6066867f0092 0x2ab42744049823e) (w 0x28c05083c9044a 0x142c33a815b2052 0xbac03d8423091e 0x242c18d82270f86))))) (q (q (q (q (w 0x1f9c15a814915ea 0xc444888d90092 0xc6c17583ce8097 0x23443b585a706ae) (w 0xad425f814501be 0x108436e81d5048e 0x12c024850b091e 0x234c44888150cea)) (q (w 0x13740ed40498062 0xcc0fc86930097 0x2f5c4fe8b330d62 0x170c2a685a911aa) (w 0x8640da40a191a2 0xbc472f40a3852a 0x3dc2de904b0382 0x28206fc1490b52))) (q (q (w 0x37c43c82b506a6 0x33446c87e70292 0x234c45288d51122 0x2860188049119a) (w 0x1b60dd806d01b5 0x39d47788ffb1c99 0x2f0460581190576 0x52470e80c7019e)) (q (w 0x21e407b8abd0fce 0x233445288d51122 0xe2c31186ce835b 0x5fc1ab85dd037e) (w 0x163458b81c900de 0x6340cb81190042 0xa6c076810501fe 0x19fc24e830b12c2)))) (q (q (q (w 0x3142a6825b0cee 0x5c46885a7069a 0x1dda0e0c815040a 0x3140e086dd0566) (w 0x2840d68017069a 0xc444888d30092 0xb040dc4031819a 0x233c2c087e68093)) (q (w 0xf8c16e80808143 0x339a066c8c3130e 0x52c81541ad976a 0x5a60b488148373) (w 0x67c1548657218d 0x325403c81f68383 0x184a0e4c3670376 0x2f94109820702c6))) (q (q (w 0x225c0e4818d140e 0x5bc60a82891f16 0x21cc498898703d2 0x36444f889b0d66) (w 0xd9c0ec88950382 0xa247c541638062 0x58c0ec889503f6 0x1104034833082c7)) (q (w 0xd9c1558b4d0c8a 0x104a034c48f1ca6 0x19fc0b1806903b2 0x21f20b1c03102d2) (w 0x67c16989310dfe 0xc40b185f31ad6 0x1bc406c83c28383 0x181c6b581c1112a)))))))) (q (q (q (q (q (q (w 0x70601881630be6 0x7040ec818b1129 0x70620e80148317 0x106451083050d9d) (w 0x1b742f986730842 0xc40b1818b0393 0x5a4034416382d2 0x76617288948317)) (q (w 0x15dc2e083351251 0x15440c086650ae6 0x100c1c886c483b7 0x76c50f853307fe) (w 0x21cc43e81570526 0x7de0978005110e 0xed460382ff02cd 0x7dc12d819f221a))) (q (q (w 0x11ac0b180310d66 0x5fc0db866683ef 0xed42cd81670c82 0x7ee12d819f221a) (w 0xae41758dc70fbd 0x30b432786c509da 0x7ec439887d02ae 0x5a435981f70be6)) (q (w 0x7de0b180310ce6 0xe6c7788099063d 0x14200839d0ed2 0x26620281570506) (w 0x263c3ad8941067d 0xffc5d087370366 0x14f42648e1f181a 0x3044141800502ae)))) (q (q (q (w 0x2f9c2b584cf17ce 0x7ee2678283000a 0x3784171871b0e91 0x1ac4528869519a6) (w 0x27742e18a730aba 0x76c44b8f8b17c6 0x7ec44d889f0862 0x140b18031099e)) (q (w 0x7660ec81f70506 0x8f47818a2900ad 0x170431482270486 0x13b41ed85011e0e) (w 0x14f42978e1f07fa 0xa0c00286b302ae 0x15e2678be70be6 0x318c15180ed14b1))) (q (q (w 0x35ac616818d0a3e 0xc40fb81d90be6 0x7de5c6841e83b3 0x7da0fdc19f1e35) (w 0xf7407c41f783b6 0x219a07cc8e101ee 0x32e26785c30196 0x3e4065839311d1)) (q (w 0x8bc0fb84cf03b6 0x7640b18031099e 0x2a447768b3a8197 0x76c43e84c709b2) (w 0x10b47cf8551008a 0x22b447988df00a6 0xc433986b30196 0x59a022c1d902c6))))) (q (q (q (q (w 0x66c25c81df04ca 0x60433284b51232 0x19cc3598551006a 0x2c7415c403581d6) (w 0x13b416381c70d1e 0x10ec1ed8cdd18ea 0xa440ab8bdb0d8a 0x21ec216803510fe)) (q (w 0x8bc002841f1106 0x7640b1803102d2 0x32e26780450c0e 0x5a4065839300ad) (w 0x15e01880450c0e 0x15c449822f04d5 0x181c0ec81630062 0x13b41814057808a))) (q (q (w 0x237c117887d1aba 0xc40ec804500ae 0x62c018404582c6 0x8bc0184057808a) (w 0xc449b81da8197 0x23a40f5804502c6 0x15e022803f00ae 0x48a01ac1690069)) (q (w 0x107431285c1007e 0xd435a80150dba 0x15c2f9831304ce 0x1140b1803102d2) (w 0xf8c2e183b0806b 0x1c7c39b8e91133a 0xe9440986150456 0x1bba022c2d302ae)))) (q (q (q (w 0x28202bc7251e92 0xc40c580a1806a 0x19cc2ac87e681d7 0x224401a8031033e) (w 0x3c8c2cb40f9806a 0x2ccc07d8eff0c62 0x68c16985c3080e 0x224407dc24f1ba2)) (q (w 0x398c791863106da 0x3540648ab10416 0x2334751819501ee 0x3e443c824f01d6) (w 0x229446a80310afa 0x2840e4803511b2 0x47a050c1690062 0x28406540eb806a))) (q (q (w 0xc40c580ea8143 0x1cc478a80568197 0x132430e8119004e 0x15e07b815304ea) (w 0x524178906f0231 0x19fc07b83e9012e 0x3ac46c88a511aa 0x32c46680a110f2)) (q (w 0xd601a8891006a 0xc401a81c901d5 0x3e5474e403182d2 0x80a01ac1cd0612) (w 0xa644cc8bf120ea 0x294201ac653006a 0x2f3a04bc4cf030e 0x2bc6f540a189a6)))))) (q (q (q (q (w 0x2be21086dd0be6 0x32e35681ed0d51 0x434368869b0029 0x3ae28586750dba) (w 0x93c67280951aa1 0x2934183409582ae 0x19d46018cb501da 0x8b404e83410916)) (q (w 0xe1207cc0311266 0xf141f387ab00ee 0x10e441c88cb06f2 0x2741a0848b02da) (w 0x55c28f80f8821b 0x21f46c987ea81f3 0x3e633f86e701f2 0x225408fc5810fc1))) (q (q (w 0x1b9c116810d01f2 0x25e4018867f1266 0xb640a640f98062 0x230c1618094821b) (w 0x8204ac1571582 0x4e00e80130032 0xa7200cc07110f9 0x4240098675006a)) (q (w 0xc402080f8803b 0x1f7c1918872806b 0x5440864071800a 0x1f7c0a4807081f3) (w 0x89c03781b480e3 0xc45ff8034821b 0xc1430d86d6806b 0x41940bd869b042e)))) (q (q (q (w 0xd2403c838d01b6 0x367423e810107ce 0x10e433a848b1806 0xd60098031006a) (w 0xd601a8bff0061 0xae4151819b1451 0x3bfa091c0130be6 0xc20a6c1c303a2)) (q (w 0xd628f803512f2 0xe820a8c2d315ad 0x4ba0a9cc35009e 0x58e2db85b3123a) (w 0xa640f082610795 0xcc4fd4167853a 0x5a65d382731c5e 0x2de00a8553016d))) (q (q (w 0x76008830b0039 0xbb4118802f0ee9 0xc8467289f9071e 0xbe12782d31b32) (w 0x180c23d80791349 0x19bc344868d075e 0x6a2044c0890926 0x59e00982eb02ce)) (q (w 0x3d3c0ef82610539 0x278c3bc416d8026 0x1e620bdcc650cde 0x15020c3c1c10dbe) (w 0x1b6c0e7850b014a 0x317 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1491011),(3,11812520072),(5,16644776003),(6,207993875794555023565875363844),(8,2040039),(9,163),(10,14631420108),(11,100609676443681),(12,123157516566581),(13,77379554494590914934702240),(14,9408961005855381840055),(15,1153045214564884640),(16,9798992004),(18,311995045965444053629153812500),(19,2147663877),(23,2292174759634386079224632137130016),(24,17114497145),(26,17114521721),(27,16175112405),(28,9002970472558433034292),(29,8187912261),(30,5704744989),(31,123703179010133),(32,15101255893),(33,314470623812604963561839018039),(34,34156065550753897650855989),(35,139652339056725),(36,69217054195936639607873588),(37,262471399174598936928928899076),(39,38387305919400151960002577),(40,4764893191),(41,66527433515093),(42,544992186538917895),(43,279806489176243370292907794449),(44,32039153918684608376176679),(45,1117018615964434484),(47,12752183431),(48,2576168106353267295535843028475958),(49,954832945628586039),(50,126450683011157),(51,34156213156219589218418733),(52,1148544913673740450),(53,136354811519096),(54,1035937327917334664),(56,819713410660220981),(59,1122439),(60,1122437),(61,1187977),(62,29140413759493),(64,32040223829836485148057604),(65,549505681905721421),(66,62871669612198455084646532),(67,5476443726140886613743508215889926),(68,9408961005855448948919),(69,8892267488468502978696),(71,2292174757820628414903070027300870),(72,9408920465211793768568),(73,8449622216635707572277),(74,262474421747321318592741810196),(75,73752924623181820881182740),(76,2150175605558665681360733757341713),(77,572024229395554366),(78,131956026753228),(79,2150173130585465956271489454456860),(80,62128917159968),(81,57733181580107307937882248),(82,15101280465),(83,32039855012066195602448405),(84,38387527302859678928003094),(85,4685950429613471047733),(86,1270064574820999191),(87,9408924972110761672866),(88,77380661380303427321823394),(89,1031442526463115316),(90,1031414480326107165),(91,40878710347850788912330297575289823379),(92,631424986754742959876469121207),(93,9372026979814159990876),(94,35738087759892),(95,16107044949),(96,127008962683044),(97,139649050722388),(101,8188035117),(102,32040223816329534690721796),(109,1035927980860309638),(110,46733271146501),(111,2454451368531065258156057732505629),(112,117107988783156),(113,117107988668468),(114,81923415244853),(115,6107603004),(116,14228299829),(117,9408924968811555815614),(124,53330743664669),(125,153825244188229536407436443631291168292868),(129,1148550411633352743),(133,116556756058167),(134,91270471360521),(136,468429893160804397),(142,129757741752484),(143,6510084149),(144,534855082268683806469490794558),(145,631423777865821338094926282924),(146,103915392819347),(147,77078097897519442973646900),(148,8523710524),(149,571973097071222792),(150,69825901289551),(151,7181353014),(153,38387564232379374762762306),(154,11611185204),(155,1080989819751538740),(157,2292174759936765225167321989218333),(159,1013409977488539702),(160,16710942784),(161,391851654649405462),(166,277328795266180803131297194037),(167,67076719624269),(168,499765),(169,172883715394664807623100786736947284770848),(174,15032918049),(175,16711852215),(176,1148550411231920341),(177,69826169716801),(178,116556286443604),(179,1000329907432677502560640704575),(180,17614096571487847502508596971625095188),(181,671110017394835484),(182,1107986125325435030),(184,508963389520125997),(186,1315079681447600132),(187,1315106069726666756),(188,1098981675118133300),(189,118205553844317),(190,571990141984759834),(191,11074052148),(192,15369281588),(193,15369281669),(194,1008853050204880951),(195,75264524615085070996873422),(196,35738289020960),(197,77078208559968937636987095),(199,17614360242809067680224902387725508629),(200,9408961005855784575124),(201,4685909879624235933725),(202,459414994439020564),(203,12282355879),(204,11745419399),(206,12282290311),(207,15503646887),(208,127008962683013),(210,594281042293027091163942781041),(211,117110606028852),(212,14905541226988472623148),(213,1035927981531652230),(214,17614360195766137113973371175180795908),(215,59927746158624),(216,1098981675117879348),(217,32039928803547739469381652),(219,74355911599816155940028578),(220,62128917159965),(221,11141415048),(222,477437092348731421),(223,11812503688),(226,127006345191574),(228,1148550411634614434),(229,38085074311363111413989420),(233,571992890495377440),(234,77077913344507014826090704),(235,314470926043897720038213550102),(238,1040401338749927479),(239,102266259734690),(243,140754602909879),(247,123154966519841),(249,21103644621062941758269227314788532230),(250,15906218120),(252,508963389520404559),(253,140203236188338),(254,1040432131049029768),(255,69822679785517),(256,21103969156958340016599167431428489260),(260,1121499673590276148),(262,572013781216280623),(264,123709353992340),(266,6174498869),(267,9445881516149850865826),(269,314470926044068877716922318913),(270,1107986125392363572),(271,123709488275639),(272,252566065176379990021716885508),(273,69823436044575707520843912),(276,53882311630898),(281,62126769479697),(283,122106193803569704305434687),(285,11879702673),(287,4685981958661636341798),(288,11879686289),(289,16174686381),(290,16174686353),(292,604180029024783562522459824181),(293,125906699345972),(300,1548463),(301,12282388532),(302,12550823988),(303,12013690932),(308,31435797993673398306627605),(310,14905541226988338339893),(314,4362444817),(315,103365100077108),(316,1098976176620339252),(317,65289853518019163918909492),(318,33853944789819433645621292),(319,5704785949),(320,1031432077814431796),(322,4501446951832817950759),(325,95118896988293),(329,954863183070994486),(331,7896161326732369723446),(332,104465886920854),(336,8523595838),(339,38387564232380474408632386),(342,1842030526073380910),(343,16712114228),(344,572010483352526901),(345,140204578078772),(346,14227767357),(347,1013431426489106496),(349,32038969482773467121319958),(350,9076770979996205965462),(351,572017632124526614),(356,3557064733),(358,2576140873485644109582157144752157),(365,4685941425715099918383),(370,123151745458241),(372,544997684231725141),(381,572019281861451805),(382,38387564236884622717763642),(384,572015433302655005),(385,9408924972110559502391),(390,135805055565988),(391,47833453936695),(394,549501284328996941),(395,738626077043458068),(396,67074571878445),(398,31435871794158843229233184),(402,171522419773481582771305854493759403147308),(406,69823350931503),(407,477417848747499549),(408,950348591616016516),(409,9150152580091267948609),(411,463924093772226582),(412,382851053470777349),(414,1459212463857246212),(417,609121813219249705929973473345),(423,135800692310037),(424,6510215197),(426,53332018692116),(429,172882219891467661308025227170367893020711),(430,1468220762757849094),(431,1468229558850871302),(433,131953610326070),(434,9076798001593970106518),(439,33854018585813373099032620),(440,1035945575865442438),(442,172882219891470140211303916798662465241132),(443,132503634845858),(445,1013432525932642388),(446,4685981937767962550278),(448,1148548762098589886),(449,752181410978594870),(452,1148518520360829048),(455,35737819324436),(462,15053020595190753755202),(463,2576128482297228309285402485047316),(464,314473646348532921974772826128),(465,20106683061891809215625961190994362372),(466,53330676514864),(467,463925193283657781),(470,1040432127760121943),(473,311994743734025195811309535285),(474,118209782014004),(475,792728653314195589),(476,135252212367495),(479,802221719300356454291347898377),(486,132502762094644),(488,76775645023129110087983270),(489,1121517267924459668),(490,4685932398172464201781),(491,125906363514932),(492,123151745294397),(494,53332421566486),(496,127005875372168),(497,3959857172),(499,968383332164452484),(500,1117016417009041436),(501,53332018692149),(502,1121517267924459716),(503,47834259382294),(504,69825901109295),(505,21103644626026188297274718012517597228),(506,572013784035155975),(507,1008922871206699037),(509,1031447474265260128),(517,116553870221345),(519,8486511197329034125408),(520,932341890627543176),(521,1117016417009041472),(525,7821991497737679044640),(531,2292174755704676234238833057022001),(536,3911146639523953696797),(539,4685950429613403856925),(543,1026938370368700502),(549,20937491126553072411074072443735080980),(552,743156068171702373),(560,990910679573102740),(575,2292174756308474957667905302732804),(578,140202229817479),(595,564555668724943863388108767286),(601,7896161280000776478773),(603,7248248883),(604,140203236540623),(605,1099004218327728261),(608,4685909891720541642772),(610,10323037385189039406528903849940698339921562222596),(612,508942495712141344),(639,1260136399559371186065232433034559273050570781),(647,38387195238944507204919318),(654,53332622925856),(666,1026944425064693846),(667,628937617674501224959341764661),(681,15436906723),(683,262463237744553761984366157830),(685,4021845122763840700453),(688,100061262823477),(692,9076811514592278274198),(694,486445941138726917),(698,129757741613220),(701,123159530152020),(703,140200551833772),(704,6509994013),(705,1148554810352066750),(712,414377898989232148),(713,4685950429614880497685),(714,549493036447866899),(715,32040297616812779986280454),(718,73751042703977494428295220),(720,57181383336013),(727,2150175606465101769137225524953132),(732,17614238573116594006839822205619388460),(733,53331481591825),(734,468430991934283783),(735,468430992672546863),(738,121500061835284),(740,1148554810687889621),(742,572014334059495469),(743,13429734148748914294828),(746,8892402614602286104749),(748,131957301805228),(753,4169432591651031146543),(760,9076897063189559279668),(762,116555481096252),(767,65289853238760249941073980),(774,6174449693),(776,38387859393795352796086301),(778,35737685041184),(782,35738087776288),(783,436884901539848212),(816,16443416628),(818,16443547700),(819,1098981675453677620),(822,6509740052),(835,1153058410315129045),(837,139646432878613),(838,17181909208),(844,633902075796026815506279694510),(849,14905541230839514800181),(855,136905708208180),(858,1148550411433287887),(859,8302007723402040770693),(864,1824004582758588422),(865,103363288014900),(869,2150173131189781296628164591108116),(870,50581897388052),(874,1098976177224319028),(884,450407795855368221),(885,9371959417022582866041),(886,1769950938648330244),(887,1787965337157812228),(888,127004800712758),(889,1751958533056086060),(890,1823994134176776196),(891,14362001469),(892,959351393092788276),(894,3252489),(896,3350793),(897,69825498636355),(899,3318031),(900,572010485097168925),(901,75264524615086170844102863),(902,1098983324385443892),(903,3186967),(904,3350807),(906,3350811),(908,3219749),(909,3252517),(911,3350821),(912,3186983),(916,459410047710519335),(917,32038895686787773938122796),(918,1769972931565568044),(919,14646976032994075500562),(920,1783483730447679532),(921,8523472967),(922,1819512527466643500),(923,1842030525603495980),(927,468430990793498671),(930,124807187562548),(931,262462633392378466706752110620),(933,32039928803546090067722260),(942,3318085),(945,1035897740129378364),(946,3318087),(948,14942340130748496445506),(949,8412710711890688999622),(950,14610298737421724516418),(952,88255274419400942658158596),(956,14227873885),(958,3318109),(959,2150173130585465956269840052797468),(960,1116993323036344440),(964,123159664394325),(965,572002786771132454),(968,124805576818740),(980,468430992873914404),(981,131951194325124),(989,8486515701484524347494),(992,490925348289355796),(996,968374536339898420),(998,4685950432364330491959),(999,73753330465096332945629348),(1003,508960089911697440),(1006,69822545502228),(1017,123616465476733269268643844),(1021,69825498456093),(1025,1121500773101920308),(1027,572010485164728352),(1031,117656267792470),(1033,123314603042287726832926752),(1035,572010485164728385),(1037,140202162446388),(1041,17181909207),(1043,125908511531156),(1045,84023517546402781887266822),(1046,64685353340880398324342839),(1048,16711983319),(1052,118211795263540),(1056,69825498636335),(1063,1108007568621101203),(1070,2150098844208105591415719610859524),(1074,135802303840308),(1075,5460781243502124826676),(1077,69824827506767),(1078,1080925488924762133),(1090,105015642824869),(1107,8892362091552226476165),(1109,17614360195764928077464284904494039061),(1111,125909249073204),(1115,83023128199221),(1117,9408924968812025708757),(1118,468429892288651341),(1119,990910679572701236),(1121,32989040254996),(1139,67076987822125),(1157,62126769283089),(1162,1031441424602669108),(1166,572024230267854903),(1174,123709488226454),(1175,46733271195701),(1176,46733271162933),(1178,1121514519011033236),(1180,47832447057940),(1182,314468810054886610900305330238),(1183,495453140528291878),(1185,9408839395470833500310),(1190,495453140528439366),(1193,262472306053458114634320543810),(1198,468430991934496847),(1200,140200014921878),(1201,62128581353501),(1202,1148515767353344023),(1204,8523726942),(1208,1099002018432434381),(1210,8523726910),(1211,100061799948342),(1213,15101255815),(1215,69825297129527),(1216,1148541614467235975),(1217,8486529217774857560160),(1221,136905774579798),(1223,262470492037476332793191841836),(1226,88255422209552704338296836),(1230,3959857188),(1231,572019281996005438),(1236,1108004270019068039),(1239,69825498669118),(1243,1148554810553540824),(1250,572024229798355023),(1252,69825498357789),(1254,74357940935342691024519315),(1259,8523579452),(1260,571992890495352870),(1265,16712122581),(1266,1121528813736173783),(1268,314470623812604946517932359740),(1276,32989040255012),(1278,508963939275997220),(1282,571992890495336480),(1284,125908847091925),(1285,152464114416257645017047235912217445679108),(1287,136347495604245),(1289,8523710556),(1294,53332622934081),(1295,1080989267109191734),(1299,140754200477909),(1300,1148555905367113890),(1304,572010484829044791),(1305,67077793128493),(1306,572019279445590071),(1308,4095641094161963606038),(1312,140754200477925),(1314,9003042556540749824092),(1315,46733606707253),(1316,262471398990104467996261335084),(1318,9999482902),(1321,508960090381361169),(1322,62128917282833),(1339,50583239663669),(1345,131948912222229),(1350,794657),(1352,47834259308599),(1356,53332622876701),(1357,50583374045237),(1358,53332153114677),(1360,69826572492892),(1362,100061262823445),(1364,100059920703542),(1366,1148553160883396798),(1367,314473646348514927369418973228),(1368,30240126844950),(1369,50581561843732),(1374,56630687752199),(1376,30240126795781),(1379,75566940623001156706558099),(1380,1148553160883421371),(1381,3210111805282712813596),(1382,67076719550524),(1384,67077793030189),(1388,74958714018894319236644896),(1394,53332018733109),(1395,123151745523797),(1402,4362469405),(1404,47834460495901),(1405,16711868629),(1407,5839167517),(1409,46734747344916),(1412,1085486271747956872),(1416,972895730301067411),(1419,495453140528439334),(1420,436896996973273108),(1421,69824693108765),(1431,572019281996062758),(1433,67077793423420),(1434,1013428676568686728),(1435,136905708314840),(1440,8855473099851636269140),(1448,1153054011597529264),(1454,9408852906269715611798),(1456,1107986125593821247),(1457,67077457747997),(1461,14228299911),(1466,8892371098751481217159),(1468,126450682830909),(1469,77380661402821421431185430),(1472,16712081633),(1474,508967237945434150),(1477,35737819324452),(1478,8855464076159304409142),(1479,8855464092651978825812),(1480,1080990369707925609),(1488,1783476034336047136),(1489,53332018757661),(1490,139646433140757),(1491,382843355748802580),(1492,1787965339640979460),(1493,123314603042287727034376258),(1495,1040450275071107208),(1498,4161200147),(1500,572010485097603104),(1501,1085491219550224520),(1504,1823994134915096582),(1505,572019282063188035),(1506,572019281996062790),(1508,69822679752751),(1512,32946955205141837599883270),(1515,544997684097597508),(1516,125351909720131),(1518,876604),(1519,69826572492860),(1522,38085074315869460290191404),(1523,876636),(1525,53881573171255),(1527,6174498845),(1529,1117010915222388856),(1531,1116962534630006849),(1533,81920126541909),(1534,277330608654923736974124138512),(1535,127008492937429),(1537,1108007568553975958),(1538,58830852235300),(1539,1040435979809603750),(1541,292764215503224854),(1542,50581897322528),(1543,57181383303245),(1549,544994935452770340),(1551,3837386691975785865248),(1553,486445941273698372),(1554,468429892825489444),(1557,2150158273189152981948456065581074),(1560,572024229395554336),(1561,57181383041069),(1562,69823350923296),(1563,486445941139210300),(1564,108312969494662),(1565,3837386693622905561120),(1568,127008023158934),(1571,1148552611329007782),(1572,136348636741648),(1573,69826572509246),(1574,73752740119740881854677140),(1578,33854018585804027250196524),(1581,117653515968533),(1586,136347495702621),(1592,1117025213370474616),(1597,136347495620693),(1600,67076719386653),(1606,436895898266763281),(1607,53332622442525),(1616,7248552027),(1627,8214690355266556165292224770646037),(1628,999917878961954951),(1633,1148554810553671896),(1634,1121520016703504567),(1635,67077457584181),(1636,5704925213),(1644,981902380739747991),(1645,17181909205),(1646,6778691661),(1647,55531511849020),(1650,463906499438460975),(1651,17614360195764928077450771906454241284),(1653,292766964148076561),(1656,69826572509278),(1659,572019281996062768),(1663,508962289404616757),(1665,140204444623064),(1670,36573585126071832366555191),(1673,1062976521022120100),(1674,140204444647665),(1684,508966138433806372),(1685,53332421566496),(1687,9445818456959444770976),(1688,15053034108739421585474),(1689,5839020087),(1690,125352446664771),(1691,5704802357),(1697,9187469459386929922181),(1698,14227628085),(1699,69824693149725),(1703,436896996302168093),(1704,53330676203540),(1706,118207633948726),(1708,1085491219751534728),(1709,123153825849411),(1711,1153061708514443439),(1714,5839044627),(1716,382841706145816605),(1721,544997684567384131),(1722,8302034753247350751377),(1725,436896996301971476),(1727,136904567357623),(1728,571992890495352854),(1731,30240126771220),(1732,3691421725),(1733,123709488226487),(1734,69825162911797),(1735,1103503968993730758),(1736,3557179421),(1737,35737819324445),(1738,9002984002601856114836),(1739,572004985794388021),(1740,53330676531253),(1745,16712106199),(1749,1153058410315161816),(1750,633893310309008307954044551222),(1751,572019281995767863),(1754,572010484829003831),(1755,572019281996030039),(1756,35737349390365),(1760,571992890495205405),(1761,47832446959624),(1762,35738289143837),(1763,4362584093),(1766,1031448024491663508),(1778,136905708314849),(1779,382851049645481989),(1783,1148550411634393254),(1784,2576128490155799620174094440783916),(1786,88859885128367218314625030),(1791,53332488618049),(1793,391858251249369095),(1797,6308945939),(1798,140204444647649),(1799,105007723020320),(1800,14832099388),(1801,35738288914461),(1802,1148554810285105367),(1803,9194176532),(1805,1459212463857246217),(1806,35736074240020),(1808,100617059352726),(1809,140754200305877),(1810,69826371133527),(1811,17114800341),(1813,572010484829167671),(1817,311992929976338370547801489474),(1819,9003033546046249164948),(1823,47832447107091),(1824,67075914219597),(1829,508963939276062756),(1833,127008694296791),(1835,572017629976780822),(1837,2576128491667288936085707345477676),(1839,262463238002880242658658484246),(1841,30830043577577798159613956),(1842,8486529194685113376822),(1843,7896165820435117408342),(1847,1117016417612955768),(1850,2435051291319650533380),(1851,876597),(1852,32038674285319895036256262),(1856,262474421489161483201370275844),(1857,53332622712861),(1858,572013781216305199),(1859,999917878961954963),(1862,14227513365),(1863,4686022496006420889679),(1864,7248289851),(1869,5704687645),(1870,77078245444448234050519202),(1873,47832917008437),(1875,7181320242),(1878,53332018872340),(1879,4685981960860726730799),(1883,1031448024021344392),(1885,1148522920622260288),(1890,572013783364026447),(1895,132506520756388),(1898,51682885427238),(1904,594279228904221104729859915912),(1908,35738289086512),(1912,14905446628856175190060),(1913,136347495669845),(1914,1842020080779714564),(1919,7248240693),(1921,53330676531248),(1928,62126769553453),(1930,47832446869511),(1938,123151745458197),(1943,17593662578695),(1949,9371981942711529709673),(1952,55531511709741),(1956,1324114371378864147),(1959,105015642783906),(1961,6241820736),(1966,1008906931979452512),(1968,1842018981268070406),(1970,4686022496006420889647),(1971,262470492295739762522475110406),(1973,59377990410260),(1976,123151745474645),(1977,3837386691973973352455),(1986,15089828501748025819153),(1987,72846303851796762539081878),(1989,1080989263015518272),(1990,495453140528324615),(1992,1153058410179903542),(1995,132506654990502),(1999,8855464099249048592480),(2002,130857387548838),(2011,69826370822199),(2016,136347495440417),(2018,1031443075212312709),(2030,1148550411634614448),(2032,2150185501824687082370019671310342),(2035,604187283170069174885906292932),(2041,508963937866588197),(2044,8523595823),(2045,14905446628856040898589),(2052,9150598491986426708088),(2055,69825095983126),(2061,29139205857288),(2062,436884901539848214),(2070,66800826311576018872311944),(2074,122105677222655503660146720),(2081,436899197472735261),(2082,572019281995980887),(2083,122105677222655503324413981),(2084,18777495598732707710884520402922766365),(2087,1842008535035191302),(2090,1035953266741813312),(2092,1080990362527146048),(2094,262463238002875734110222065670),(2098,132505782591621),(2099,56631157776391),(2100,1080933736537448515),(2101,33249297426088228964261943),(2102,1108005919353659539),(2108,1108003718115508287),(2109,8302021240249244057760),(2113,1108009217821393103),(2118,2576128491667288936085707815362606),(2123,123314344747336098625716290),(2128,136905372737751),(2131,2211045119104011747347490360803356),(2132,572017630178107414),(2139,1144032512986611838),(2149,62126769537041),(2157,62129185718355),(2163,62129320009796),(2175,32039153918684608174850087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720984 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e32e81830975 0x2da0c5c4910315 0x39415e8a090682 0xf4c6a1865f116e) (w 0x4421c83ed091a 0xd0c46840b78cde 0x370443c8109166e 0x428446c818b11ba)) (q (w 0x233c3f384910292 0x39605b866f02ca 0x62c2a0870b030d 0x61e24886db0a16) (w 0x42459b83430fd9 0x42843fa8daf0fbe 0x61c26d87ef0ff2 0x12fc0728ae70922))) (q (q (w 0x396337801102f6 0x1fdc26d804111b5 0x3940bd88f9030f 0x5ee21081d481cb) (w 0x62e25f80b70af5 0x62c0d1c4cf1129 0x68c448418b81ca 0x70626788d8836b)) (q (w 0x23e20e1c4cf11b9 0x61e0c3818b18ca 0x22420c5cef311b5 0x12fc05b87e109b6) (w 0xeda05bc18701ca 0xb7439840e580f2 0x164446d41878596 0x7366c988a0838f)))) (q (q (q (w 0x42460184ed191d 0x222445081570cfa 0xb4405b81c7039a 0x23e43fb80d11142) (w 0x236c74d87f6838f 0x520e7c041039b 0x746247892d0ad2 0x28a20eac01303bd)) (q (w 0x4c19841d98026 0x77e0098e9c83b7 0x3e1a0f5c0131e9d 0x4c05841ed8026) (w 0x7de00982168163 0xf9a049c0130125 0x4c05142038026 0x81600982228147))) (q (q (w 0x6da105c01306ed 0x4c03441b78026 0x72600981c880d3 0x3562009c013015d) (w 0x8403c81bf1872 0x71e0e781c6815f 0x520e7ca77119d 0x2f940d6421389c6)) (q (w 0x1b9441141ad8bc6 0x37945508896842f 0x86633782171146 0x2cd210bc217038d) (w 0x89619a822380f6 0x363446e80d91565 0x86410b804105a6 0x331210cc1c7016e))))) (q (q (q (q (w 0x230c44386890c86 0x10446c82d310da 0x19bc10c889f042e 0x71a10bc1c70926) (w 0x904072421995f6 0xa3421485d9031a 0x15d44a183c701da 0xd2c1c683610caa)) (q (w 0x1e47e2819b0306 0x147c242884f0f56 0x93c2498e150cde 0x16942a681ac8307) (w 0x504011889b112e 0x147c242884f0f56 0x1435984930cde 0x60c16582dd0506))) (q (q (w 0x864448889507d6 0x93c0e382171c2a 0x209c062838e8283 0x34467f87ec8307) (w 0xba0c1c183071e 0x55c57288d311aa 0x60c14180050022 0x5040c18e15039e)) (q (w 0x5060e38217016e 0x17740c6828b03bd 0x153403c894d0b1a 0x225c1ab87ab0b4a) (w 0x18fc6c78cb91d0e 0x21cc34480891062 0x124c33780111132 0x66e068861e8307)))) (q (q (q (w 0x720d6c15f0fbe 0x2b940d688790112 0x29dc0af88ce803b 0x60c70a801d10fa) (w 0x71c10b80b70282 0x23dc0cd87f4803b 0x85c70a801d113e 0x11040ed401d838e)) (q (w 0x50685088ce8113 0x1f820c1cae511a5 0x22520d6c8a31392 0x71c00e81ad1702) (w 0x139c8368020835b 0x24d41e98d950692 0x19bc4d486cd018a 0x197c21c85230926))) (q (q (w 0x2b946c688dc83b7 0x29dc0a041db83b6 0x2dc0d681db15f6 0x340a05bc1c7003a) (w 0x740e380b70926 0x2de1ac8bc4803b 0x24120a0c06b0315 0x5040c5c7f705f6)) (q (w 0x6a20a0c91f1246 0x3641698c4b02d2 0x13ec4b441698ed2 0x39bc6ba41ad8bca) (w 0x248c035818a838f 0x62c54d88da8317 0x247c0a0801d11d6 0xa847fc872a8283)))))) (q (q (q (q (q (w 0x3194358418b89f2 0x236c03589050b86 0x228448f82d315ca 0x150c816900880d7) (w 0x312421181db82b6 0x24424a82330fa6 0x22840a0891f0a26 0x76a035c06b11f2)) (q (w 0x1ac0e641418a26 0x7362ca8ce680d7 0x13ec3b684dd0271 0x1aaa09cc2d309f2) (w 0x76e34889d7214e 0x1bbc1ce807f0271 0x13ec27c80731dea 0x3c407a80d10236))) (q (q (w 0x214046900880ff 0x1fc3e9815b038e 0x12546ac8b090692 0x108474d8e1d11b6) (w 0x13d447c811b00de 0x344462891700d6 0x23ac4508fc10fee 0x7d45a8407f803a)) (q (w 0x1bc36e80b10486 0x23ac49c88892036 0x21603580d1003a 0x1fc491819b11f2) (w 0x13b445087f71f82 0x23606c811a80ff 0x23408a8de71de9 0x13641ce842d01b2)))) (q (q (q (w 0x1fc741408d94ee 0x241203fc7f71142 0x3a6c46d80371fc2 0x2314491831b05ea) (w 0x45407a806b122e 0x1fdc1688fc101a2 0x1ae00e88eb1142 0x1fdc03585130109)) (q (w 0x1fc47c88a11f82 0x1fe03986f480d7 0x37bc6238e370b35 0x21633b85f3033e) (w 0x2c64c786951901 0x222a09cc5fd1f49 0x66e26b8d4f100e 0x1f7a0e3c15f11b9))) (q (q (w 0x1fbc3f887e3005e 0x1f9a017c7e10022 0x1f840178ae502be 0x2a342c0806b0fea) (w 0x21f40af83f6805f 0xbc46f87eb1b12 0x312a017c06b003a 0x21ca0efc5df20d6)) (q (w 0x2be446942179b12 0x1b6c58d88a28433 0x126c0af868d1122 0xbc10b82df00d6) (w 0x316c1c7887a842f 0x3704488422d803a 0x1714049422f9102 0x21fc6d789068463))))) (q (q (q (q (w 0x8f42e18f6a847b 0x3440a4822f0462 0x4432f89b705be 0x85c035802f0936) (w 0x8b61168216845f 0x8c66d78d6911b9 0x8c44458b1b10f1 0x36ac0c8423185be)) (q (w 0x3a4118866b0db6 0x8b424d80110432 0x85c017806b045e 0x24840a48dc08433) (w 0x2362116c65f136e 0x864443822d1ad2 0x1ac10b802f0936 0x234c6a389108433))) (q (q (w 0x33dc1f18058845b 0x23440b88b85178a 0xb7c58d8b4111aa 0x14dc483405981a2) (w 0xa0c008822d00b2 0x1a3436d8d7f02be 0x29da02cc06b0936 0x57c02c88d909b6)) (q (w 0x85c017806b0432 0x1f7c6d787f880b3 0x125c32f815f136e 0x1f8403580110fde) (w 0x36ac074819082e3 0x1fe433586db0936 0x443f787f51b5e 0x131c0b440e98fc2)))) (q (q (q (w 0x1fe453b80b709b2 0x2cdc34687ed0db6 0x3a43ef86710936 0x743f481710fce) (w 0x1f8c03580110fde 0x1fd401787e10fe2 0xf74740402f80b2 0x93c07b8a3100fa)) (q (w 0x8202cc4f51c16 0x16ba05bc07900ee 0x41ec00a40e989a6 0x5c625988de82d3) (w 0x820c1c18311e1 0xe24082838901fe 0x85e00e88928323 0x1ac158815f10f5))) (q (q (w 0x86600e88cd042e 0x192c338824910f5 0x237c36f84970d0e 0xbc32f86910432) (w 0x233410b806b05a6 0x262c2e44219803a 0x2334017821911da 0x5c210cc06b003a)) (q (w 0x1ac01782171702 0x5c610c8447003a 0x224210bc4f50a1d 0x289a10cc06b19b6) (w 0x3dc10b422d8cd6 0x2264451815f10e6 0x86436c88951122 0x5c4017806b0022))))))) (q (q (q (q (q (q (w 0x1b7c71188908433 0x866035802f0432 0x36421681a30899 0x1ac5c0821902e2) (w 0x5c46cb81a3805e 0x23ec80e87f88433 0x8b40b8822f81ee 0x5c2118c06b0346)) (q (w 0x8c44678e8d1632 0x1f7a10cc2190346 0x55c0b884f5191e 0x8b444542318346) (w 0x86443e88790462 0x6c00f421980d6 0x25c43458939028a 0x1a1c661864b1b2e))) (q (q (w 0xbc0b8865f092e 0x45200dc1a300d6 0x6c0b880f71d1a 0x68c00d840b0432) (w 0x17146d6401b8432 0x1f7c068842112e2 0x192c32f81a305a6 0xbc03584970d0e)) (q (w 0x6e10c801b10f2 0xe1a00fc1570835 0x1e400a8371068a 0x6448328583001e) (w 0x3e00881e70616 0x126c467801f11ba 0x19c434686850cbe 0xbc0b8801d0036)))) (q (q (q (w 0x158200dc1a300d6 0x7e0d1801b148e 0x22b44798ec50119 0x10b422380110306) (w 0x29dc263806b15ca 0x2e040b8801b0346 0x23ea0c8c06b005e 0xbc00e800f801e)) (q (w 0x7c0d1801b15ca 0xbc5c0819100d6 0x104434c419180d6 0x109403d82450116) (w 0x2e040a2801103de 0x644035802f0d66 0x2e04007408b8346 0x6c572801f0116))) (q (q (w 0x68c035802f003a 0x21f40cd87de801f 0x3c36f86d903a6 0x68c0358171005e) (w 0x55c6cb887c8037 0x3c36f81a30036 0x6e0358171005e 0x68c00d822f1115)) (q (w 0x1ac00786df0db2 0x60a00dc171005e 0x11da00ec01102be 0x354406a80c91d02) (w 0x13d440384d30a3a 0x1ac0af801a803f 0x98c01180208117 0xee40b3829d0dea))))) (q (q (q (q (w 0x7c07680f101ea 0xbac04588d5114a 0x5c43388ae51b32 0x3c36f801b003a) (w 0x7e03581a3005e 0x73c263812d0119 0x22b4479815f119e 0x1b7c0d1801d003e)) (q (w 0x6c017806b001e 0x1b7c0d1815d02e2 0x76035802f001e 0x7447d8ae5038d) (w 0x3c36c86df0036 0x3e017806b0346 0x6e2f284f70d75 0x76497808104e5))) (q (q (w 0x7e2c490ff0b15 0x7a011c1970535 0x112c774822b0c12 0x1cfc395402f8c6e) (w 0x1ae1f18c4b0fba 0x2064408d1310fd 0x22e3f786e91131 0x344c3f686e9112d)) (q (w 0x2ccc35585c10116 0x9bc139863302de 0x12dc137408b82a2 0x1ed486587e0811b) (w 0x1c4439415182a2 0x244401a88e280e3 0x21ec01a888a82bf 0x5c6615855a82cf)))) (q (q (q (w 0x1cac4ba836f0541 0x23ca0c1c7dd07c6 0x21f20c8c5b31c4a 0x66e73b80050156) (w 0x7b447781a11eb9 0x6a40cf81e111ce 0x2ac65b88f1119e 0x275c1e08e7707aa)) (q (w 0x66c3488cc705a6 0xd4449419b9b2e 0xd447d41a19146 0x93c45541a391be) (w 0x130c0b8814c839f 0x9444ce8eff042a 0x239401a891a829b 0x22a401a88c882e3))) (q (q (w 0xb743e0808c83a7 0x4014882a83cf 0x9cc137817704a6 0x3f403e41ed81a2) (w 0x454026811a81fb 0x86631b826883df 0x11f41c58441016d 0x123c72980a50a1a)) (q (w 0x1fa2052c3670cf2 0x2382116c7f9006a 0x3f2117c907006a 0x29444a40038006) (w 0x23a401a892081fb 0x8f602088d88463 0x34dc05b82051149 0x2c45483671622)))))) (q (q (q (q (q (w 0x3c33f8005116a 0x81621887f88017 0x90625c85fd0701 0x1416782c3039d) (w 0x91e1278ce50506 0x27e40f182ed039d 0x25412383210636 0x3394141800502ae)) (q (w 0x17a41ae4095849e 0x1cd43b2801f1bea 0x1fa00fc72d0e46 0x45408d81ef01e2) (w 0x3c620788ce80ff 0x78e45480411149 0x26bc17e83751425 0xe7a0f7c9750542))) (q (q (w 0x1c0c005424787c6 0x2e08f8e770156 0x9260078581045a 0x2372130c5810fdd) (w 0x11450542638062 0x34cc56082ed0192 0x39dc6cc82d3032a 0x1fd2132c1570c2a)) (q (w 0x1f8c00c8045010a 0x85425f82610ff2 0x72c29183e3018a 0x55c30a8d99040e) (w 0x39dc16983a504ca 0x92454e8263023e 0x2e00785810016 0x39dc2c087e30155)))) (q (q (q (w 0x170c60f814c8033 0x47411785a70a9a 0x324269816f0b82 0xf8c10a899d1dfe) (w 0x72c007826303a6 0x185404a82070032 0x2b946cc8e77074a 0x2c08f82d302ae)) (q (w 0x61c26189d68033 0x35482786ef073a 0xa840a78059048e 0x210427a80ab1c16) (w 0xfd438189c50322 0x425a02cc5230d22 0x2574298408589a6 0x3dcc08c40ab89e6))) (q (q (w 0x413c3f98ef50c6a 0x134c26180851d02 0x2ae05580c901aa 0x11405585a70765) (w 0x3c73b809502ae 0xca4195863a808b 0xf8c10a8695008a 0x25410381cb04a2)) (q (w 0x366473b83a50c2a 0x16408f82d302ae 0x7b2005c00b0032 0x1e7c3d2870f0e3e) (w 0x3f444940198b9e 0xd72022c00b1132 0x1d94143858f0e66 0x334136800100fa))))) (q (q (q (q (w 0x5da02cc24f041a 0x9c438c87110006 0xd7431b87610ece 0x91c39980510b7e) (w 0x312c0f3805900d6 0x2f0c2ef82a70b86 0x3c0d0800f0b52 0x22b410f8d448007)) (q (w 0x169c1f94051800a 0x4a426584dd0032 0x79c16f8d8713ae 0x224200cc00f07c6) (w 0x25644a80598082 0x224c02880190fc1 0xe00781a10006 0xc06c80951125))) (q (q (w 0x23f2001c00b008a 0x66040811d038a 0x6446981c5052d 0x5dc014811701da) (w 0x8043b682eb0e36 0x662e0816f0d22 0x22d46a28d131a69 0x17044358019001e)) (q (w 0x2f7c31c816f09ba 0x364416489d70252 0x6540c5846b05be 0x3c01f81e707c6) (w 0x98a00cc8950fc2 0x6444a803f0116 0x3e146984019801e 0xb7c3df89d70252)))) (q (q (q (w 0x150c0a287e102b6 0x104c7cb8495056e 0x108444c888d0de2 0x3fe427684fb112a) (w 0x654235867f0306 0xa600c889f001e 0x225444c81c91145 0x6600c889f0052)) (q (w 0x64014c0d10fc1 0x73200cc00b0006 0x3a140ff82f700fa 0x34cc75180f7074e) (w 0x1dc2022c691049e 0x16fc237863700fa 0x1c6c827873700d6 0x170c3b6839d06fa))) (q (q (w 0x41a415383151f1a 0x41142ef8cf115a2 0x1a4430385a91896 0x146022800f025a) (w 0x1fac1f984dd0c19 0x233c078803711de 0x3dc4456857d001e 0xf8c0c58051113e)) (q (w 0x225a035c04503ce 0xdc82a888d07e6 0x308a040c89f0afa 0x415444b803b0b96) (w 0xfc44880370102 0x79c1f1818b00d6 0x114348857d001e 0x1160148051113e)))))))) (q (q (q (q (q (q (q (w 0x25941f78e3308e5 0x93431c84cb09ba 0x241c028cd910c1a 0x17042e1811d1a6a) (w 0xb7c164808d02de 0xba413187e1001e 0x23ea035c045001e 0x228a028c8ad00a2)) (q (w 0x2acc25f805102c2 0x3c57f82df04c6 0x11403587e1113e 0x2c00180190052) (w 0x29444940039136 0xd0400a40199132 0x11c407a835e8053 0xe5c27c8433201e))) (q (q (w 0x36406e801c808b 0x1d943be804509be 0x1a8c56886e90b8e 0xcb44eb8bdf0252) (w 0x14673b82d30d22 0x4e4211815b02d1 0x1fe43f78151033e 0x22a035c211092a)) (q (w 0x98c3ef806b018a 0x22a035c00f007e 0xfc131806b01a2 0xcbc3f5406b801e) (w 0x144035808b915a 0x41a410d40519cee 0x3c2d486071cee 0x1fb403d8eb680d7)))) (q (q (q (w 0x125406285ff02a2 0x79c017826e811b 0x39dc1698f6b017a 0x232017c00f0b52) (w 0xbc06887eb01a2 0x16a4174806b04c6 0x146169800f00a2 0x398c56886311c05)) (q (w 0x34cc1278e7701f6 0x178404f406b85e2 0x73c0338ff30452 0x32403585a9074e) (w 0xbc4558807d08fe 0x3dc523838f05da 0x2e2c6c98d331d46 0x39dc1698051049e))) (q (q (w 0x32dc11b4051801e 0x37343f187ed07aa 0xf0425f86911cee 0x31416989d70252) (w 0x19e007803f0fce 0x1d9c3c1804509bd 0x19c05e81e70e6e 0xf041968e77007e)) (q (w 0x3c16989d70252 0x19e06c819a808b 0x396c31c886b155d 0xbbc03381e704de) (w 0x39dc45688f707aa 0x4a41e0832d0d22 0x7f2033c2d313ae 0x22d40b7811b00de))))) (q (q (q (q (w 0xb240a48071044e 0x1140688af5065e 0x14473b8d9700ce 0x23247ee88c0808b) (w 0x1fbc0e487f480cf 0x19c45a406b8ff2 0x1ac57a832f044e 0x39dc022808b1cee)) (q (w 0x116005800300a2 0x15342d382190451 0xcd43f187ed03b6 0xb4c24a8dcd08c2) (w 0x31425f800f1cee 0xb4c4eb812d0fce 0x19e068800f007e 0xe6427c906710b9))) (q (q (w 0x3a040048df480d7 0x1c8c2d3806b131e 0x9f431b825302e6 0x79c13782730e5a) (w 0x365c1f88e77017a 0x275c09483c1025a 0x1faa004c00f05a6 0x14400480d100ce)) (q (w 0x5427088ba8013 0xdc3fc86b50a26 0x31406882110fea 0x19e007803f04c6) (w 0x1ae3fc81610fe9 0xc9c1ca85a70649 0x12fc035832f0dd2 0x19c05e86cd03ce)))) (q (q (q (w 0x3c73b803f04c6 0x14402280090116 0x26001800b1cee 0x3443f3804118b5) (w 0x3443f5800901b2 0x1043f440458016 0x158c196801c80a3 0x4bc7b58ba704e6)) (q (w 0xb4c49880dd03ce 0x14602887e6803b 0x13841094067803a 0x230c097832e80d7) (w 0x740f1806705a6 0x7600180450012 0x2c00e88f30115 0x1ad4035401d8006))) (q (q (w 0x1f12033c0371176 0x16ac1198c37044a 0x104169800f0b86 0x198c7f3406b892a) (w 0x8bc2a88093068e 0x104474800300d6 0x3c00e800b0346 0x230c017406b8012)) (q (w 0x19c474806b02be 0x11400182d30a26 0x2c0d1804111da 0xe004801d001e) (w 0xc0188e9b11b9 0x74116801d001e 0x82001c00f0012 0x2dc6ac8b750692)))))) (q (q (q (q (q (w 0x3e43ef4009892a 0x6ec44280068017 0x131c49e400f8532 0x3e4116401d89b2) (w 0x122c18689a8805f 0x60421c83470166 0x3b409040458006 0x1ae2ef82f32152)) (q (w 0x6041a3830d036d 0x1c6001824b04b6 0x6041a3830d13c5 0x1d142b9407d8006) (w 0x4da045c2c10b82 0x114474408d8006 0x23941534093806e 0x177c08e80450b82))) (q (q (w 0xc0c08283000a 0x1160228e66812b 0x24c0c08555012a 0x16a402240958006) (w 0x24c0c08555012a 0xbc0d040458006 0xa0c00280450346 0xe612f8038808b)) (q (w 0xc6404d81531e05 0xa0c00282f302ae 0x85c02140938d22 0xfec07b8283000a) (w 0xc345bd40438322 0xdc49086e7068e 0x13b439485850c76 0x38fc7058d6507de)))) (q (q (q (w 0x3c540068257086a 0x354408c80271596 0x14223815701f2 0x10c07b81810506) (w 0x227a021c003008a 0x10e1fd8043006e 0x204c3b482ad2069 0x95c21a8ea707de)) (q (w 0x4640138f15001a 0x3e46a884c90142 0xf74141800502ae 0x23a04ac00301ee) (w 0x2a343f0866d018e 0x30482c88990b7a 0x60414180051136 0x111c04a860701ee))) (q (q (w 0x3c54262408f8006 0x33c08c8be7018e 0x52c26b81b91af6 0xc07b8283000a) (w 0x10c0478044812b 0x1fac06f8894811f 0xa0c00280c111e2 0x23c00188f30302)) (q (w 0x23a2021c0450086 0x9d473a4045847a 0x232047c6f50e6a 0x10e0218037806e) (w 0x16a01cc0030071 0x370a021c0030086 0x284a02dc0f70256 0x26e2e3808d89ba))))) (q (q (q (q (w 0x21ca038c19d00e1 0x21f400287df01f2 0x6bc13e40438086 0xdc021409f89ba) (w 0x2bd4086811a806f 0x82021c003002e 0x2454332803900e2 0xdc001818104b6)) (q (w 0x200c010403780fa 0x96c185896101fe 0x6345b040718006 0x1260248a1280fb) (w 0x2b32050c00313ae 0x18c46e40498092 0x24a055c0370062 0x2ce303809382c6))) (q (q (w 0x246c05ec4310459 0xc405580b30183 0xdc14940ab806e 0x13dc55281b28167) (w 0x59c059852f0a66 0x1405588791106 0x2372055c157006e 0x70a064c0311b6a)) (q (w 0xc40648d0d1c56 0x222c2c984c08193 0xc406488791106 0x2ae01b80ab0193) (w 0x237446a84370fcd 0x8e2066c0370062 0x3d843608bab0e7a 0x14cc27b81b30132)))) (q (q (q (w 0x79407984cf0a5e 0x2ee415d831b1792 0x55c1798163140a 0x33401880c10133) (w 0x2a943a540c1806e 0x220c059852f09ee 0x21e444381670fae 0x1406480ab0182)) (q (w 0x284a055c157006e 0x6043bc89d70116 0xdc01888dd0cca 0x2ce267808b8006) (w 0x2cc00186910091 0x126001808b0302 0x9dc3a280c5012d 0x25e00186650302))) (q (q (w 0x22c024891b0409 0x12601b8031000a 0x1a4456682c1012d 0x12405588728117) (w 0x19943a28a448093 0xb641aa40978006 0x228401b88db0157 0xdc46d8a0f0fee)) (q (w 0xac5d140498092 0x46c07780f31cea 0x15da015c1571c3a 0x199432b865906ca) (w 0x196a059c0030302 0xc33288af0112 0x20c441688dc8113 0xc01b86651a2a))))))) (q (q (q (q (q (q (w 0x11a060c0371122 0x199468a88310116 0x25a045c0030182 0x201c43d40c18582) (w 0x199468a88311116 0xc01b82930092 0x124045887302ae 0x1a4406089d68117)) (q (w 0x1e443e782808193 0x10b422680c504ee 0x19940c0883111d2 0x133c001803711b2) (w 0x25a066c03711b2 0x33204bc0030302 0xb9a045c0490116 0x9742b9837f03ea))) (q (q (w 0x9e413b87910502 0x33600181810cca 0x2dac3e1807b01b5 0x2cdc3bc80cd14aa) (w 0x23346da88dd0cd6 0x22c4188011006e 0x33e00180490302 0x3ab2064c4cf0191)) (q (w 0x1b942168a41069e 0xc0c0852311da 0x2dac70b80da81a3 0x19ac59b80cd018a) (w 0x60406780c901a2 0x55c3038011006e 0xc024808b1062 0x2a9455483548193)))) (q (q (q (w 0x32601b80c910f2 0x224a067c0371121 0x36a068c8311b6e 0x34c5b5811300de) (w 0x2a343f080cd01ee 0x11c3358b371126 0x20c40c08011006e 0xc02480c9019e)) (q (w 0x25c1608762819b 0x133c066869101a2 0x22c06480cf0022 0x12606488730092) (w 0x9e2045c00302f1 0xc13b40978006 0x33600180e08193 0x97a067c00301c5))) (q (q (w 0xc0ba40d18006 0x36600182ae81ab 0x199206ec0030cc1 0xc12d40e18006) (w 0x3be001825c81c7 0x17c2078c0030ccd 0xc10440fb8006 0x3fe00186c281fb)) (q (w 0x1c32086c0030da9 0xc10e41138006 0x47600182b2822f 0x3208fc0030e5d) (w 0xc0d8400d8006 0x4ae001881a8243 0x20e209bc0030df1 0xc43241398006))))) (q (q (q (q (w 0x52e0018866828b 0x22fa0a6c0030e8d 0xc0d341518006 0x586001899482a7) (w 0x16720b4c0030f91 0xc0b541738006 0x4ee001813a82d7 0x602093c003024d)) (q (w 0xc0bf41758006 0x5e001801682ef 0x92a09ac0030269 0xc1eb41798006) (w 0x60600183cc82ff 0x1aba0c1c00304f5 0xc1da41878006 0x5143e7830c8007))) (q (q (w 0xb5c1b741958c92 0x27a41508975058e 0x30606086ac8337 0x233c0ba87eb09b6) (w 0xc447d8691006e 0x23e20d3c0370092 0x69e02481a71062 0x1240d7cf71119d)) (q (w 0x1240d388df006e 0x2dc4538020834f 0x128435f41b192f6 0x7405041b78d2e) (w 0xdc03189750b66 0x761798049000a 0x720dccbf711b5 0x6c20e1c17508d6)))) (q (q (q (w 0x2d411641b1891e 0x5d4235803704c6 0x74409e80ea816b 0x19d436e8ecf1a5e) (w 0x70c05a89230a16 0x2d60ba81a713ca 0x42c01f81750039 0x69c01b80310dd6)) (q (w 0x2bfc1f440eb816a 0x2e0446d88eb027b 0x69c05a80eb006e 0x136c3248a44816b) (w 0x3840d887e1109e 0xdc448848f02ea 0x11ac0d086910a1a 0x25d42d9893c81d7))) (q (q (w 0x69c05a80ea8343 0x69c4f280b51142 0xdc5c0841281d7 0x2d60d380b501d6) (w 0x3ae44c80110825 0x1bd439d80730471 0x3cc5e487350e5a 0xc7c08d82d5058a)) (q (w 0x2a0c0a48dc51c3a 0x244c0028bb50fea 0xbcc01b80b511b2 0x70e2488b368363) (w 0x6c444f41cd8cde 0x19ac0e141b1816a 0x6c41188921123e 0x69e05a81a708d6)))))) (q (q (q (q (q (w 0x23640d8caff0fe9 0x2d40d388e9006e 0x69e4bb80a0816b 0x2d401b887902ea) (w 0xc45c088888387 0x221c43e81c31116 0x2d60248037016a 0x2820e1c78b089d)) (q (w 0x12401b88cf15ce 0x24fc66441cf82ea 0x22447a980a083a3 0x11ac0ba801d006e) (w 0x1bb47b083388143 0x254c27e87850f1e 0x18c434b858907be 0x2ed44cf80f30c5e))) (q (q (w 0x74e2ef8e570d7a 0x5f438a80ad1b01 0x263c1ce8255058e 0x42e01b810a815b) (w 0x42c01f801d1125 0x760ba80a1039e 0x126c085c195166d 0x5d401b80e111b6)) (q (w 0x5d4070810a82fb 0x23ac01b813c81c3 0x73c00e817d0142 0x38200ec0b50c0e) (w 0x181c00e80a18936 0x236a00ec1cf016a 0x68c47c40e184c6 0x5f613f822c8217)))) (q (q (q (w 0x136c58186310181 0xdc0188ba5045a 0x222060c175003a 0x2d7405986510caa) (w 0x142c33a848f1302 0xd2c1118ad88113 0x1fdc7e082d917e6 0x248c04480b5091e)) (q (w 0x38406088a1003a 0x74024810b006e 0x23ac01888ec8113 0x7401b80890167) (w 0xc401f88fa8113 0x30409e88f88183 0x384024808908d6 0x1e22044c037003a))) (q (q (w 0x23ec3358b370926 0x2240248037119e 0x181c04480a1003a 0x69c43c401d816a) (w 0x59c0ba8037003a 0x21f40e6888908d6 0x282044c01d0092 0x222443e80b50c0e)) (q (w 0x12401b8089052e 0x5d418b401d803a 0x5fc06281790582 0x1f82024c01d002e) (w 0xb0401b8891007a 0x76024801d02f2 0x163201bc0311141 0x1a024c3270656))))) (q (q (q (q (w 0x1cc08d4089816e 0x2ea439c905d0472 0x397c39886f301e6 0x2f240b181e5058a) (w 0x1ce1798a050636 0x24c005c0050015 0x2863fd87f68127 0x37c44ba85dd0c49)) (q (w 0x284c1fe85c10b96 0x135c38483510196 0x1b8c3488c310fc2 0x7435988971136) (w 0x24c439889f151a 0xf6418d4093800a 0x225405ac15d05e6 0x82049c09310fa))) (q (q (w 0x3ec060c0cd019e 0x42433e80dd0006 0x32407c816a8197 0xbac18d81350582) (w 0xc08b829d02da 0x38c08480cb114a 0x25a07dc67d002e 0x45e06e80cf02ee)) (q (w 0x1fa207dc0fb0125 0x3ec09ec8a901f2 0x233c06588de81f7 0x224a07dc09301f6) (w 0x24c07d88910196 0x3c4474881ee8127 0x1ac5bc40fb8b86 0x122c6208b910636)))) (q (q (q (w 0x55c00e82f30c0e 0x4e4010406b8016 0x1ae03581070202 0x24a080cdaf0f99) (w 0x21e2035c0a100d6 0x24c03588d50202 0x21ec472810080d7 0x21f2035c09300d6)) (q (w 0x1f82035c06b016a 0x226c44b80a18c22 0x1403588a1003a 0x2d6065806b8126) (w 0x6340cf823f11a5 0x42414e829f05d6 0x19f405a88db171e 0x1ac07180930c0e))) (q (q (w 0xbd407440b5803a 0x2a845198c350036 0x5c2d5869101f6 0x22a447588e111be) (w 0xa0c09780b51126 0x6e00e809300d6 0x21fc0b181bd0fbd 0x1ae00e80050132)) (q (w 0x140ae80730fd5 0x24e00d806b10fa 0x1bd42cb833b0385 0x1fac7929047058a) (w 0x74179831b11de 0x13240eb818901e6 0x2ed4002815d05e6 0xbcc0e9887d05e6))))))))) (q (q (q (q (q (q (q (q (w 0x181c035887d1f3e 0x1400d81630126 0x32344c7406b803a 0xac16a8157058a) (w 0x13dc0c9831f1792 0x26bc3fb8a0f1532 0x245c47c82f302ae 0x1400d806b1112)) (q (w 0xac0c288728057 0x6ca015c01b000a 0x314297853309ee 0x4d416080c90ef2) (w 0xa7417581eb0636 0x19f407184470212 0x5c00d8283025e 0xb1400f406b8056))) (q (q (w 0xc6c61d81890a9a 0x67c175898311e2 0x3b40268169053a 0x1fac79281150236) (w 0xa0c097867d01c6 0x1ac00e88ef002e 0x74200fc01b0056 0x14cc45e803d059a)) (q (w 0x7ac44c905503c2 0x5a414e818d0de2 0x134454c84f11aaa 0x223444a8a8d0fc2) (w 0xa0c00d801f112e 0x74015867d01c6 0x19f40719078803f 0x1fdc50780aa8057)))) (q (q (q (w 0x7c45088f9007b 0x4f446f401b8036 0x32200dc01b1126 0x7e01080cf02ee) (w 0x7a026c0cd0305 0x3646d1401f82a6 0x24e407801b00d7 0x24c00d806b11bd)) (q (w 0x746da88968037 0x2660cb8e208127 0x14c402784c317f9 0x356c0c88c31102e) (w 0x6c27a8157029e 0xc043f0404f8d22 0x6c055c89b09ea 0x3a0c3fb404f809e))) (q (q (w 0x36d405540b59142 0x226c05040ab8036 0xa0c0028db50143 0x6c27a8093016a) (w 0x32840304093809e 0x1862d58e8f17be 0x13d444b8e830fd9 0x34d403040cd803a)) (q (w 0x742e1869109ea 0x13d404980cd016a 0x1a030c04f0036 0x36dc7c840938476) (w 0x18406c801b0156 0x1acc02786070dca 0x50c51c80a8809f 0x18607b82f32152))))) (q (q (q (q (w 0x6c027889511de 0x4b447840a9803a 0x132c175898f038a 0x275c18d832d09ba) (w 0x45c7ae87eb05b2 0x1a4447388f3115a 0x5c61a80e311de 0x7400d804f112a)) (q (w 0x2a602780a910fa 0x23cc45686110fd5 0x7402788ef0152 0x312c23682848157) (w 0x1a440ef82bf162e 0x23c42d285df0a9a 0x23bc05588f90022 0x6c02780f70152))) (q (q (w 0x1f462540b5803a 0x23c42d285df162e 0x38c05488ef0022 0x23e405a887d0ce2) (w 0x6bc00e804f0156 0x1ca00dc04f0036 0x7445887ed0292 0x1b2a027c01d112e)) (q (w 0xa3c08786391c82 0x2f24107831f13b2 0xf94179801b0a46 0x1ce348891d12fe) (w 0x12043f6842b1991 0x21fc33e85350212 0x6c02088d1091e 0x13e027801d11c2)))) (q (q (q (w 0x83c2c3825518a9 0xc641478d8109f6 0x3dc4bf830f123a 0x13e027869105e6) (w 0xb644eb809f0251 0x13c43f8017186a 0x1fb416c832d003a 0x13e00e8897003a)) (q (w 0xe8a03ecb810035 0x153406b8beb031e 0x66c365842f036e 0x371c0398cdd015a) (w 0xa841f2801b0a46 0xa0c00289750b66 0x13c5da86910632 0x104031409f85e6))) (q (q (w 0x27e00d809f0153 0xe5c07382c718a9 0x337403983190342 0x6c29189750b66) (w 0xa0c00282f3009e 0x27c2d380a90d22 0x2ba039c04f0036 0xc7438af5044e)) (q (w 0x10409f837b0fce 0x5b2001c01b091e 0x213c04c80b70302 0x1f7c33e850d0212) (w 0x6c247800304fe 0x16400d400380e6 0x10bc44d83f280b3 0x173426d8cc917de)))))) (q (q (q (q (q (w 0x6c00c854d0fc2 0x1402c80738b42 0x16602780030506 0x1642d380190035) (w 0x21ca02cc003009e 0x16400188910196 0x13c446807280b3 0x6202cc00300b2)) (q (w 0x6c00180590b4e 0x1bdc6e24003809e 0xc44982f30fd2 0x54402f80208033) (w 0x125408b82eb097e 0xb64466831b13ae 0x38c00d87e904fe 0x224c00c887b002e))) (q (q (w 0x89c1f040038006 0x5c08c831f00de 0xa6c175829f01da 0x66071867b033e) (w 0x6c00180bf0089 0x6c02081b88007 0x6c85080031142 0x1fdc7e08dc0808b)) (q (w 0x23aa039c88900b3 0x116022800300fa 0x23a4001806b123d 0x13c0308003808a) (w 0x2f0407a8f2e808b 0xbbc0d483a100fe 0x1f7c6e3814915ea 0xc34888e7000a)))) (q (q (q (w 0x1860228883009e 0xa342e6906b0b2d 0xbdc31c86350d72 0xc3c548847705f2) (w 0x1f600180f7009e 0x3c5403e83571775 0x16e3f0805b00de 0x245548e1102a1)) (q (w 0x11414b8e65092a 0xc235801b0a46 0x5bc1df406f803a 0x4174078875d0236) (w 0x169c00b82c11ff6 0x2f0403f823880fb 0x44439687350e76 0xc18d832105de))) (q (q (w 0xfc03e807f809e 0x30ec02a854d0036 0x13c00185a7002e 0x382c08f863a80fb) (w 0x26672d87310866 0x27e3f887e3131e 0x2f7403f8e790091 0x4b402a809f05b2)) (q (w 0x1142a6808307e2 0xc61a869111ce 0x5440104049809e 0x12fc175805f092a) (w 0x242445a89d713d2 0x6408b804916f2 0x6c03080e3002e 0x54402f80ae8093))))) (q (q (q (q (w 0xc8425f82eb044e 0x2de424a89d70636 0x169c03780170032 0x126027801b0092) (w 0x20c1f8809907e5 0x30d43dd854d0b4e 0x229414b80170032 0x114473804911aa)) (q (w 0xfc23585230d22 0x12602780030036 0x226c001805b0035 0x5441c1808880ab) (w 0xa945f7820b097e 0x16e43980e3022e 0x125402d818b0101 0x173444d80030036))) (q (q (w 0x1a44027854d0106 0x16e02480550fc2 0xa7c08981050181 0x2264378867b180e) (w 0x15443980e300b6 0x13202ac0dd0092 0x125400480d1087a 0x12400d805520aa)) (q (w 0x124448801d0d22 0x26001801b007e 0xb643fb404980b2 0x67403b800e809b) (w 0x4340928136801f 0x37400f80c10042 0x383c02f401f822e 0x45c0268781003e)))) (q (q (q (w 0x12444480e3002e 0x228400481b90012 0x172c04640098012 0x6c5c080088093) (w 0x1e04007801e8013 0xeb2007c0e3022e 0x124486832d1cb6 0x239c3fa807d05b2)) (q (w 0x1144438017186a 0x1a4402789131182 0x247c01f88d901ba 0x227c00480030036) (w 0x126c0c340038012 0x221c024c671003f 0x2400d8003008a 0x23f2001c009113e))) (q (q (w 0x29405d40099b5e 0xc6451a82c71492 0x25d42d985e70bca 0x6c359804100c6) (w 0xbcc34880050c0e 0x11600e80031b5e 0x14001812f094d 0x1160398045003a)) (q (w 0x67c1b383d1180d 0x6c3598b911b16 0x7407180030c0e 0x234413f87ec809f) (w 0x14202ac01d0196 0x2a847478eaf1492 0x28cc02a85c30c22 0x6c0278c3517b2))))))) (q (q (q (q (q (q (w 0xa0c09780170006 0x13e00e80450d22 0x5c015804d0635 0xae0358045009e) (w 0xc2e186f70251 0xae00e802b11c2 0x116379871701a9 0x190c35b90830139)) (q (w 0x2c440d2812101fe 0x6c2478e5306ce 0x19f407180030c0e 0x225c44d8132809b) (w 0x7400185a90bbe 0x6a027c0050056 0x13c47e8051814a 0x18443f74055803a))) (q (q (w 0x1402880031212 0x2282027c04f00aa 0x13c028c02b00d6 0x740158896809f) (w 0xb0402687ee80ab 0x184400185c30252 0x16ac6b982a70bbe 0x4bc00180550b86)) (q (w 0x136028804f0506 0xae026802b1125 0x7ca026c0330089 0x159402286370002) (w 0x179c72d803b184a 0xa8416382d70b66 0x16ac509812912ea 0x36bc348802b0b86)))) (q (q (q (w 0x23f201dc2f30006 0x36bc015803b03ba 0xee00e82f30006 0xec50f8aa90251) (w 0x740018607000a 0x275c26584268077 0x6b416c8af50136 0x22c447f87ed186a)) (q (w 0xec00b802b0006 0xb4043404f803a 0x102419e8e1b0002 0x1c1c15083110c2e) (w 0x1cd4846875f0ef6 0x392c6028c25055a 0xb1c00d803f0a46 0x170c3488f6505ae))) (q (q (w 0x600185ab0056 0x235408d856d0089 0x3c406480dd018a 0xb5c7b2800102de) (w 0x4a474782c1058e 0x170c2d58a131ae6 0x6c01f8003009e 0xec00b86910056)) (q (w 0xb600e88970003 0xb42e18d730141 0x22000c0010006 0xc482887f0022) (w 0xa004c01d0002 0x4039402d9b5e 0x1fbc5bc8dc48077 0x312a016c2f3005a))))) (q (q (q (q (w 0x2cbc67b8bc506b6 0x4401688831102 0x2401580030076 0x2400088a08013) (w 0xee5b183e8805b 0x225c2e184510289 0xb44f180090006 0x2f7c001403f803a)) (q (w 0x13c160803e809f 0x226400e8009112e 0xb601680110012 0x2d8c0a681e91a51) (w 0x13c2ef82db1f6e 0x224407585c30b4a 0x11ac00d88971136 0x7400186910056))) (q (q (w 0x26004802d10e6 0x3e0048001001d 0x1a44235803b0035 0x236c48280030b86) (w 0x740158001001e 0x19c400f801a8003 0x1fb2000c0090002 0x19a001c01d01f2)) (q (w 0xc47780098a26 0x400e89070062 0x240c06f87ec8007 0x241443f822f0006) (w 0x400e800511fe 0x3e05e810a8007 0x6e0008005005d 0x4ec1de80330679)))) (q (q (q (w 0x8c42e190e71a52 0x3bc4289875d00ce 0x2bd46e2831d0222 0x23b411686f70292) (w 0x5c42a684470082 0x38200fc0010b4e 0x59c001801f02fa 0x6e000801b0346)) (q (w 0x118c62680d11399 0x121406e80c10042 0x10424581390872 0x449188eb0cea) (w 0x401e80e0803f 0x90c0d580e48057 0x213c0fb8d5f0406 0x10840bd876b06d2))) (q (q (w 0x123c28586750dba 0xccc48f402d803a 0x384015810b005a 0x248c2be8553003e) (w 0x74000801b11d6 0x263c1568cea8037 0x16e200fc4c3010a 0x16ec00f852f181a)) (q (w 0x153430e8c3b183e 0x2e8200fc1590b4e 0x1d438086fd010a 0x95c21a8ea7003e) (w 0x30ec08c8027001a 0x15340ab8c1f1aa2 0x169c55e80f700a6 0x1a4c607877e803f)))))) (q (q (q (q (q (w 0xb5c5198ff30d62 0xb62e18e91008a 0x1fd200fc0f9003d 0xbe00087f90012) (w 0xc7430e81110aad 0x52457a8e1d17ba 0xee2d3854d05b2 0x7e42f180330059)) (q (w 0x15342e18bd71a52 0x1fc401785a700a6 0x2af400f803b0fd6 0x2c00fc00501ee) (w 0x144c0338a1e8017 0xc7408881cb1d22 0x2aa40a48af51b8e 0x222c005887d0fbe))) (q (q (w 0x14c070801f1106 0x6c001854d0b4e 0x3a0a005c01d0002 0x108c0a0401f89e6) (w 0x30403b890b0fa6 0x144c033891f0122 0xb647a080b0805b 0x135c16c8cdf09ae)) (q (w 0x7c6958e1305e2 0x23e424a802c803f 0x143fb8fc1003e 0x222449189170006) (w 0xe000801b0016 0xc016cc7b01c1 0xe000801b0016 0x2e010811d158d)))) (q (q (q (w 0x19dc07183090045 0x2e060800a8037 0x3043fc819d0085 0x38c0618097018a) (w 0x8e00080dd088e 0x2e33b80dd0015 0xa6c0768a4d0225 0x19dc005819d053e)) (q (w 0x154c06e81170046 0xc00b80e30afa 0x14c0be4023803a 0x8c07080311e76) (w 0x8e00e80010afa 0x15fc09a80a301e1 0x67414f829b00ba 0x38c06e81170016))) (q (q (w 0x4ac059400b8cee 0x154c00189230016 0x7400080230afa 0x248c005802c805f) (w 0x15f42a980030046 0xe00e8001005e 0x23b448d80a5001d 0x3e00189110002)) (q (w 0x244409c90b71881 0x8e00088ed0006 0x4011800f01c1 0x3e000888b000a) (w 0x23a011c0010ff1 0x302c01380c71e2a 0x52470e861d0232 0x407b891b0046))))) (q (q (q (q (w 0x4002888b001e 0x3e4000822c801f 0x27f40268c368047 0x170c16c8c330456) (w 0x16ac0a48af50c3a 0x68c11681c90462 0xd443d80050046 0xc0af8171001e)) (q (w 0x8e00e8001045e 0x13b476a810308ed 0x1ca2016c0f70606 0x10d46b28e3f07de) (w 0x9c5658f15001a 0x3dc0ab8d510232 0x88c83d8028801b 0x1ec2118baf02b6))) (q (q (w 0x12543f880570f6a 0xb400687f50fd6 0xc422380050fde 0x18e41108a90801b) (w 0x31c78a8e63051a 0x387408c8c0b004e 0x1407b800d0292 0xd8c1128c36801b)) (q (w 0x12540098a1f171a 0x3e418d887d05d6 0x22043ef8aa90292 0x14001800d10fe) (w 0x7400780310046 0x3e034810a801b 0x248c28f8bff0055 0x248c475800f0002)))) (q (q (q (w 0x4001800d121e 0x5410585d4801f 0x904564812318e2 0x14bc17584ed155a) (w 0x19cc3fb84d71c26 0x243c2f981570a46 0x400689230006 0x14c41ff90488027)) (q (w 0x13fc26a81572086 0x560ab904309aa 0x410c6ff84032091 0x5450e84f302ae) (w 0x4c48f89170fee 0x340028889001e 0xc0e4890e8027 0x3400988f91246))) (q (q (w 0x8d46dc40158002 0x1dc1c584230fa6 0x1fdc7e080c106d6 0x243c4918091092a) (w 0x247c00988f90006 0x4e000800d002a 0xc0098c7b02c9 0xc2006c00d001e)) (q (w 0x42a989110016 0x340018019003a 0x8402e80a2801f 0x38c06e80390116) (w 0x248c0fd890e8027 0xc00680e3001e 0x66404940038002 0x4d40bb81d50042)))))))) (q (q (q (q (q (w 0x752006c0ef01a2 0x6ec0df819903e2 0x3bc00680c901b6 0x2fec06c801102e6) (w 0x57400f400d80f6 0x145c088fb0ff2 0x23b4483888b1236 0x400188dd15f6)) (q (w 0x964770400f803a 0x1b40df86e503e2 0x278c05b868d028a 0x36401c80110932) (w 0x2374061800f0006 0xc713800f8002 0x55c00f87e6802b 0x383403588cf119a))) (q (q (w 0x5443c88d511a2 0xc06c800f000a 0x1ac023400f803a 0x4001800f002b) (w 0x1ac0d888e88033 0x36400c8d15001e 0xcdc7b3401f8006 0x1fa406980248043)) (q (w 0x2af401040238002 0x34ac22687ef01ee 0x2f9c011842d15fe 0x4400f87d700d6) (w 0x133c0ab80050006 0x343de401f801e 0x221c0358a5310f6 0x4400f887f1102)))) (q (q (q (w 0x6468a800f099e 0x3600e800301b2 0x1ac00c8e0d0f11 0xc006800f01b2) (w 0x340e38002801b 0x2c46c400f8002 0x154c06c800f1a2a 0x7400680030022)) (q (w 0x400180150033 0x49c1d48cd8802b 0x7c40ea81d90172 0x1e429781bf09da) (w 0x258403880fd02ee 0x6c68a81c100d6 0x36400c8447002a 0x5c07180110aa6))) (q (q (w 0x74001800d0ce2 0x170c15a85f4802b 0x154c007800b11a2 0x54001800d0022) (w 0x1ac21f4017803a 0x5400b84470ef2 0x1fb200cc01d0006 0x5ca00dc01d15fe)) (q (w 0x19407180d917f6 0x5400880190036 0x5600b8003001a 0x3c0058e0d119d) (w 0xc008855301b2 0x3e00e8015001a 0x23ec00180490019 0xb92006c001002a))))) (q (q (q (q (w 0x3400780d91c1a 0x228c001c0150006 0x1c6c0b0400d8002 0x24e4013876d014e) (w 0x3dc0aa85bb066e 0x38fc5e8400f8a9a 0x6343368c1b0f52 0x9140df800702de)) (q (w 0x16f400787bf00f6 0xb444c905507ba 0x21cc44b889b01ee 0x7400680050006) (w 0x227c00680351126 0x1e00188a10006 0x224c43980950fc1 0x3401a80070006))) (q (q (w 0x3e00188a0800f 0x2444a4007800e 0x34003889f0006 0x2600080e10006) (w 0x12a008c9630275 0x306c01980110996 0x15340fc90e70bc6 0x4c42ff40118b86)) (q (w 0x3d2200ac0c50296 0x1d473a86fb0e42 0x370c0a38f150ada 0x1f8400880151272) (w 0x226c7c585c3092a 0x22544498873112e 0x1c00280e10006 0x3401a80090c0e)))) (q (q (q (w 0x160078001003a 0xa7c75d81350025 0x19dc001819f180e 0x2a003c0e3022e) (w 0x38400280070aa6 0x16000801d001a 0xda003d0db1605 0xc0068005088e)) (q (w 0x1f840698006800b 0x19ac4f18891036a 0x3644518d15113e 0x740018005112e) (w 0xc4518e0d0002 0x800501b2 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h12 h20 h28 h44 h58 h59 h62 h64 h76 h78 h79 h92 h96 h100 h116 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720984 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3984,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),Z2020,Z2855⟩,⟨⟨(R Z270 u5 5),Z4058,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1340 u92 92),Z2219,Z3090⟩,⟨⟨(R u79 Z551 79),Z4143,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u79 Z1591 79),(R Z2408 u15 15),Z3359⟩,⟨Z924,(R u100 Z1862 100),Z2604,Z3747⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R u100 Z2054 100),Z2901⟩,⟨⟨Z404,(R Z4076 u96 96),Z404,Z404⟩,(R Z1392 u92 92),(R u37 Z2278 37),(R Z3155 u126 126)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4164,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3498⟩,⟨Z972,(R u101 Z1890 101),(R Z2645 u116 116),Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4021 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),Z4095,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,Z2330,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z772 79),(R u100 Z1749 100),Z2482,Z3559⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),Z2753,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),Z2165,(R u121 Z2976 121)⟩,⟨⟨Z495,Z4125,Z495,Z495⟩,(R u62 Z1520 62),Z2356,(R (R Z3312 u96 96) u126 126)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),Z2557,Z3644⟩,⟨Z1076,(R u37 Z1970 37),Z2812,(R (R Z3946 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3988 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1133 21),(R Z2033 u36 36),Z2863⟩,⟨⟨(R u79 Z331 79),Z4062,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2250,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R u79 Z557 79),Z4148,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1597,Z2413,Z3417⟩,⟨Z930,(R (R u100 Z1868 100) u116 116),(R (R Z2615 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4007,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1190,Z2061,(R Z2908 u116 116)⟩,⟨⟨(R u1 Z414 1),Z4083,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1452 21),(R u37 Z2287 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1677 1) 37),Z2444,Z3505⟩,⟨Z985,(R u101 Z1895 101),Z2652,Z3821⟩⟩,⟨⟨⟨Z87,(R Z4026 u20 20),Z87,Z87⟩,(R Z1230 u96 96),Z2135,(R u121 Z2936 121)⟩,⟨⟨(R u12 Z462 12),Z4101,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1506,Z2336,Z3246⟩,⟨(R u12 Z789 12),(R u100 Z1753 100),Z2486,Z3601⟩,⟨(R u21 Z1057 21),(R u101 Z1935 101),(R u62 Z2768 62),Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1296,Z2169,(R Z2998 u126 126)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4129,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R Z2380 u78 78) u126 126),Z3317⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),(R (R Z2565 u58 58) u178 178),Z3661⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),Z2823,(R Z3951 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1143 21),(R u100 Z2044 100),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z353,(R Z4068 u96 96),Z353,Z353⟩,Z1379,Z2255,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4153,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1608,(R u79 Z2417 79),Z3430⟩,⟨Z956,(R u37 Z1874 37),(R (R Z2620 u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1197,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),Z4087,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1462 21),(R u101 Z2311 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z690,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4030 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1242 57),(R (R Z2142 u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z471 12),Z4116,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1512,Z2342,Z3260⟩,⟨Z793,Z1757,(R u121 Z2516 121),Z3611⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),Z2791,Z3914⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4049,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3029 121)⟩,⟨⟨(R u12 Z516 12),Z4134,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1558,Z2385,Z3322⟩,⟨Z901,Z1817,(R Z2588 u116 116),Z3668⟩,⟨(R u85 Z1104 85),(R u101 Z1995 101),Z2830,(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1157 85),(R u100 Z2049 100),Z2887⟩,⟨⟨Z372,(R Z4072 u96 96),Z372,Z372⟩,(R Z1388 u92 92),(R u100 Z2263 100),(R u57 Z3118 57)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4157,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3489⟩,⟨Z968,(R u37 Z1882 37),(R Z2641 u116 116),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4017 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1205 u20 20),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3231⟩,⟨(R Z697 u142 142),Z1730,Z2473,Z3545⟩,⟨(R Z1038 u116 116),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4035 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1256,Z2148,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z475 12),Z4120,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u62 Z1516 62),(R u62 Z2346 62),Z3295⟩,⟨Z797,Z1782,Z2547,Z3633⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R Z2803 u126 126),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4054,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1336 u92 92),Z2201,(R u121 Z3039 121)⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,Z1571,Z2394,Z3328⟩,⟨Z920,(R u100 Z1851 100),Z2592,Z3694⟩,⟨(R u85 Z1108 85),(R u101 Z2000 101),Z2840,(R Z3960 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,Z2025,Z2856⟩,⟨⟨Z289,Z4059,Z289,Z289⟩,Z1341,Z2220,(R Z3099 u116 116)⟩,⟨⟨Z554,Z4144,Z554,Z554⟩,Z1592,Z2409,Z3372⟩,⟨Z925,(R (R u100 Z1865 100) u116 116),Z2606,Z3749⟩⟩,⟨⟨⟨Z35,Z4003,Z35,Z35⟩,(R u85 Z1170 85),(R u100 Z2055 100),Z2905⟩,⟨⟨Z405,(R Z4078 u96 96),Z405,Z405⟩,Z1393,(R u37 Z2281 37),(R u62 Z3166 62)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4166,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1659,Z2435,Z3500⟩,⟨Z980,(R u101 Z1891 101),Z2646,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,Z1501,(R u62 Z2332 62),Z3239⟩,⟨(R u79 Z773 79),(R u100 Z1750 100),Z2483,Z3560⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),(R u62 Z2764 62),Z3907⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1277 121),Z2166,(R u121 Z2980 121)⟩,⟨⟨Z505,Z4126,Z505,Z505⟩,Z1521,Z2366,(R (R Z3313 u96 96) u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),Z2560,Z3645⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),Z2813,(R Z3947 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3989,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1140 21),(R Z2034 u36 36),Z2869⟩,⟨⟨(R u79 Z334 79),Z4064,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2251 100),(R (R Z3103 u92 92) u116 116)⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,(R u79 Z1598 79),Z2414,Z3418⟩,⟨Z934,(R (R u100 Z1869 100) u116 116),(R (R Z2616 u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4008,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,Z2064,(R Z2910 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4084,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1456 21),(R u37 Z2290 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),Z2450,Z3506⟩,⟨Z988,(R u101 Z1896 101),Z2658,Z3823⟩⟩,⟨⟨⟨Z88,(R Z4027 u20 20),Z88,Z88⟩,(R Z1232 u96 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u12 Z463 12),Z4102,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u62 Z1507 62),(R u62 Z2339 62),Z3247⟩,⟨(R u12 Z790 12),(R u100 Z1754 100),Z2488,Z3608⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1936 101),(R u62 Z2770 62),Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4045,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,Z2170,(R u121 Z3026 121)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4130,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1553,(R (R Z2381 u78 78) u126 126),Z3318⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),(R (R Z2566 u58 58) u178 178),Z3663⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),Z2824,(R Z3952 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1144 21),Z2045,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z365,(R Z4069 u96 96),Z365,Z365⟩,Z1381,(R u100 Z2257 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4154,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1609,(R u79 Z2418 79),Z3447⟩,⟨(R Z957 u20 20),(R u37 Z1875 37),Z2636,Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1198,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1470 u157 157),(R u101 Z2313 101),Z3211⟩,⟨(R Z692 u142 142),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨Z1027,Z1905,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4031 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z472 12),Z4117,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u62 Z1513 62),(R u62 Z2343 62),Z3261⟩,⟨(R u12 Z794 12),Z1758,Z2537,Z3612⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),Z2792,Z3915⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4050 u96 96),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨⟨(R u12 Z520 12),Z4135,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1560,Z2387,Z3323⟩,⟨Z903,(R u100 Z1845 100),(R Z2589 u116 116),Z3670⟩,⟨(R u85 Z1105 85),(R u101 Z1996 101),Z2837,(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),(R u100 Z2050 100),Z2893⟩,⟨⟨(R Z374 u136 136),(R Z4073 u96 96),(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1389 u92 92),(R u100 Z2266 100),(R u121 Z3143 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4160,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2425,Z3491⟩,⟨Z969,(R u37 Z1885 37),(R Z2642 u116 116),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4018 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,(R u121 Z2096 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1488 85),(R u101 Z2322 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z751 79),Z1732,Z2475,Z3546⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1265 121),Z2156,(R u121 Z2945 121)⟩,⟨⟨Z478,Z4121,Z478,Z478⟩,Z1517,(R u62 Z2348 62),Z3296⟩,⟨(R u79 Z812 79),Z1785,Z2548,Z3635⟩,⟨(R u85 Z1069 85),(R u37 Z1960 37),(R Z2804 u126 126),(R (R Z3943 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4055,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1337 u92 92),Z2214,(R u121 Z3040 121)⟩,⟨⟨Z532,Z4140,Z532,Z532⟩,(R Z1574 u15 15),Z2399,Z3351⟩,⟨Z921,(R u100 Z1853 100),(R Z2593 u116 116),Z3696⟩,⟨(R u85 Z1109 85),Z2009,Z2841,(R Z3981 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3986,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1130 21),Z2026,Z2858⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4060,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1352,Z2221,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R u79 Z555 79),Z4145,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u79 Z1595 79),Z2411,Z3380⟩,⟨Z927,(R u100 Z1866 100),Z2610,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4004,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1171 85),(R u100 Z2056 100),(R Z2906 u116 116)⟩,⟨⟨Z406,Z4081,Z406,Z406⟩,Z1447,(R u37 Z2284 37),(R u62 Z3168 62)⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),Z2437,Z3501⟩,⟨Z982,(R u101 Z1892 101),Z2648,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1227,Z2112,(R u121 Z2934 121)⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,Z1503,Z2333,Z3241⟩,⟨Z777,(R u100 Z1751 100),Z2484,Z3561⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),Z2766,Z3908⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),Z2167,(R u121 Z2981 121)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4127,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z2378 u78 78) u126 126),(R (R Z3314 u96 96) u126 126)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R (R Z2562 u58 58) u178 178),Z3649⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),Z2814,(R Z3948 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1141 21),(R u100 Z2042 100),Z2875⟩,⟨⟨(R u79 Z335 79),(R Z4065 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2252,(R (R Z3104 u92 92) u116 116)⟩,⟨⟨(R Z562 u76 76),Z4150,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u79 Z1599 79),(R u79 Z2415 79),Z3420⟩,⟨Z936,(R (R u100 Z1870 100) u116 116),(R (R Z2618 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4009,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1192,(R u57 Z2067 57),(R Z2911 u116 116)⟩,⟨⟨(R u1 Z417 1),Z4085,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1458 21),(R u101 Z2304 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z684,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3517⟩,⟨Z1016,(R u101 Z1898 101),(R (R Z2670 u20 20) u36 36),Z3825⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4028 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1235,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,(R u62 Z1510 62),Z2340,Z3258⟩,⟨Z791,Z1755,(R u57 Z2490 57),Z3609⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R u62 Z2771 62),Z3912⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2181,(R u121 Z3027 121)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,Z1554,Z2382,Z3319⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R (R Z2567 u58 58) u178 178),Z3665⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),Z2827,(R Z3953 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1154 u151 151),Z2046,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z369,(R Z4070 u96 96),Z369,Z369⟩,Z1384,(R u100 Z2260 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4155,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1614,Z2420,Z3449⟩,⟨(R Z959 u20 20),(R u37 Z1878 37),Z2639,Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1202,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),(R u101 Z2316 101),Z3225⟩,⟨(R Z694 u142 142),Z1712,Z2464,Z3524⟩,⟨(R Z1036 u92 92),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4033 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),Z2144,(R u121 Z2942 121)⟩,⟨⟨(R u12 Z473 12),Z4118,(R u12 Z473 12),(R u12 Z473 12)⟩,Z1514,Z2344,Z3262⟩,⟨(R u12 Z795 12),Z1763,Z2541,Z3613⟩,⟨(R u85 Z1065 85),Z1957,Z2795,Z3917⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4051,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1331,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨⟨(R u12 Z521 12),Z4136,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1562,Z2388,Z3325⟩,⟨(R Z904 u20 20),(R u100 Z1846 100),(R Z2590 u116 116),Z3689⟩,⟨(R u85 Z1106 85),(R u101 Z1997 101),Z2838,(R Z3957 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),Z2051,Z2894⟩,⟨⟨Z401,(R Z4074 u96 96),Z401,Z401⟩,(R Z1390 u92 92),(R Z2272 u76 76),(R u121 Z3144 121)⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,(R (R Z1630 u64 64) u160 160),(R u79 Z2426 79),Z3495⟩,⟨Z970,(R u37 (R Z1888 u5 5) 37),(R Z2643 u116 116),Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4019 u20 20) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1215,(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1493 85),Z2325,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z756 79),(R Z1734 u36 36),Z2476,Z3550⟩,⟨(R (R Z1040 u92 92) u116 116),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2161,(R u121 Z2974 121)⟩,⟨⟨Z479,Z4123,Z479,Z479⟩,(R u62 Z1518 62),(R u62 Z2349 62),Z3298⟩,⟨Z830,(R Z1787 u36 36),Z2551,Z3639⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),Z2806,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z258,Z4056,Z258,Z258⟩,(R Z1338 u92 92),Z2217,(R u121 Z3041 121)⟩,⟨⟨(R Z538 u15 15),Z4141,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1577 u15 15),(R Z2404 u15 15),Z3353⟩,⟨Z922,(R u100 Z1855 100),Z2594,Z3703⟩,⟨(R u85 Z1110 85),Z2011,Z2849,(R Z3982 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3987 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z2031,Z2859⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4061,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1358,Z2222,(R Z3101 u92 92)⟩,⟨⟨(R u79 Z556 79),Z4147,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u79 Z1596 79),(R u79 Z2412 79),Z3388⟩,⟨Z929,(R (R u100 Z1867 100) u116 116),Z2613,Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4006,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1182,Z2057,(R Z2907 u116 116)⟩,⟨⟨(R u1 Z408 1),Z4082,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1449 21),(R u37 Z2285 37),(R u62 Z3178 62)⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),Z2439,Z3503⟩,⟨Z983,(R u101 Z1894 101),Z2649,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4025 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1229 u96 96),Z2117,(R u121 Z2935 121)⟩,⟨⟨(R u12 Z460 12),Z4098,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u62 Z1504 62),(R u62 Z2335 62),Z3245⟩,⟨(R u12 Z788 12),(R u100 Z1752 100),Z2485,Z3598⟩,⟨(R u21 Z1052 21),(R u101 Z1934 101),(R u62 Z2767 62),Z3909⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2168,(R u121 Z2982 121)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4128,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R Z2379 u78 78) u126 126),(R (R Z3316 u96 96) u126 126)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),(R (R Z2563 u58 58) u178 178),Z3651⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),Z2815,(R Z3950 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1142 21),(R u100 Z2043 100),Z2878⟩,⟨⟨(R u79 Z346 79),(R Z4066 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u100 Z2254 100),Z3105⟩,⟨⟨(R u12 Z566 12),Z4151,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1601 u96 96),Z2416,Z3422⟩,⟨Z954,(R u37 Z1873 37),(R (R Z2619 u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4010,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1196,(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z420 1),Z4086,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1461 21),(R u101 Z2310 101),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z1018,(R u101 Z1901 101),Z2700,Z3854⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4029 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1239 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z470 12),Z4115,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1511,(R u62 Z2341 62),Z3259⟩,⟨Z792,Z1756,Z2511,Z3610⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),Z2776,Z3913⟩⟩,⟨⟨⟨Z141,Z4047,Z141,Z141⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2188,(R u121 Z3028 121)⟩,⟨⟨(R u12 Z515 12),Z4133,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1557,Z2383,Z3321⟩,⟨Z883,Z1811,Z2574,Z3666⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),Z2829,(R Z3954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1156 85),(R u100 Z2048 100),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z370,(R Z4071 u96 96),Z370,Z370⟩,Z1387,Z2261,(R u57 Z3117 57)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4156,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1620,(R u79 Z2421 79),Z3488⟩,⟨Z967,(R u37 Z1879 37),Z2640,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1203 u20 20),Z2086,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3227⟩,⟨(R Z695 u142 142),Z1729,Z2469,Z3525⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),Z2147,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z474 12),Z4119,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u62 Z1515 62),(R u62 Z2345 62),Z3263⟩,⟨(R u12 Z796 12),Z1765,Z2544,Z3632⟩,⟨(R u85 Z1066 85),Z1958,Z2798,(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4052,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1335 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3038 121)⟩,⟨⟨(R u12 Z522 12),Z4137,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1566,Z2390,Z3327⟩,⟨(R Z906 u20 20),(R u100 Z1848 100),(R Z2591 u116 116),Z3690⟩,⟨(R u85 Z1107 85),(R u101 Z1998 101),Z2839,(R Z3958 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),Z2052,Z2900⟩,⟨⟨Z403,(R Z4075 u96 96),Z403,Z403⟩,(R Z1391 u92 92),Z2276,(R u121 Z3150 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4162,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3496⟩,⟨Z971,(R u101 Z1889 101),(R Z2644 u116 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4020 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1496,Z2329,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z762 79),(R Z1735 u36 36),Z2477,Z3557⟩,⟨(R (R Z1041 u92 92) u116 116),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2164,(R u121 Z2975 121)⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,(R u62 Z1519 62),Z2351,Z3307⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),Z2553,Z3641⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),Z2811,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z262,Z4057,Z262,Z262⟩,Z1339,Z2218,Z3052⟩,⟨⟨(R u79 Z550 79),Z4142,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1579 u15 15),(R Z2406 u15 15),Z3355⟩,⟨Z923,(R u100 Z1859 100),Z2600,Z3742⟩,⟨(R u85 Z1111 85),Z2019,Z2850,Z3983⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
