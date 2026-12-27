import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2714383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (lf 1417379) (lf 14430150867) (lf 141303419363537)) (node (node (lf 10268844169) (lf 1597468) (lf 10268844169) (lf 10268844169)) (lf 837768498751226002) (lf 53332555767885) (lf 9372081034554964132026)) (node (node (lf 83417800140907063963435012) (lf 16644472884) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1614019) (lf 141302345490641) (lf 3326217)) (node (node (lf 999887088542466190) (lf 2031851) (lf 999887088542466190) (lf 999887088542466190)) (lf 5167947789) (lf 1958123) (lf 3260741))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 1531274456545656852) (lf 679987)) (node (node (lf 113811198713999) (lf 1597475) (lf 113811198713999) (lf 113811198713999)) (lf 170427658059798) (lf 123709890928845) (lf 9445872510601273245884)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 125907840311429) (lf 8634112179769926238370) (lf 3490073)) (node (lf 10805780625) (lf 7449747535) (lf 139104396091565) (lf 3342673))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 12617996332616565440534) (lf 16980582645)) (node (node (lf 7674566190327676371080) (lf 16107044899) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 69825364451415) (lf 9445881518900173848766)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 118211393151111) (lf 1099008066820014244) (lf 3326247)) (node (lf 55528894275589) (lf 62128917192783) (lf 69826438291503) (lf 3211615))) (node (node (node (lf 13355901063) (lf 116558433779736) (lf 13355901063) (lf 13355901063)) (lf 11216124826914795126800) (lf 14832853203) (lf 17249018103)) (node (node (lf 7748434236364146507923) (lf 1376363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8523341871) (lf 17114587355) (lf 3187075)) (node (node (lf 119859250946194) (lf 139653010145376) (lf 119859250946194) (lf 119859250946194)) (lf 12175328519692063703106) (lf 131407143297191) (lf 3424567)) (node (lf 10847144907794593103878) (lf 16174948557) (lf 1974385) (lf 3424613)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 14430134419) (lf 132507057660081)) (node (node (lf 1155085) (lf 15301640220) (lf 1155085) (lf 1155085)) (lf 169328347856916) (lf 53332555702301) (lf 208915598884956)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1613893) (lf 141302345474209) (lf 3326223)) (node (node (lf 999903581216882830) (lf 17047576702) (lf 999903581216882830) (lf 999903581216882830)) (lf 14832771277) (lf 68727060930661) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 990909030104334484) (lf 2007267)) (node (node (lf 1187857) (lf 14228414548) (lf 1187857) (lf 1187857)) (lf 16711590041) (lf 9298167940976811344076) (lf 1720444884831944766)) (node (node (lf 5838659603) (lf 17046683715) (lf 5838659603) (lf 5838659603)) (lf 56630687948871) (lf 59930430971973) (lf 3326235)) (node (lf 123156108083344) (lf 6375989263) (lf 139104127393965) (lf 3473749))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 1108007568553951430) (lf 16980549861)) (node (node (lf 7674638256168252833928) (lf 16912449571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139100905971885) (lf 12913288357382577635406) (lf 141304359002337)) (node (node (lf 1261025489527685128) (lf 15772336214) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 14027382981) (lf 61029942616103) (lf 3309867)) (node (lf 99517145063557) (lf 53331750395921) (lf 132507192058063) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 126454038577176) (lf 13745036271623) (lf 13745036271623)) (lf 132503030800529) (lf 16846151899) (lf 8523849851)) (node (node (lf 46730922074131) (lf 16912810108) (lf 46730922074131) (lf 46730922074131)) (lf 4228259873) (lf 17114587343) (lf 3260675)) (node (node (lf 10478164982626875818004) (lf 16644866148) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1695939) (lf 1108012517094375590) (lf 3359035)) (node (lf 783718705347707014) (lf 132505178579089) (lf 62129856716849) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 51132995625029) (lf 9445818464107209818288)) (node (node (lf 95117487743109) (lf 16107044892) (lf 95117487743109) (lf 95117487743109)) (lf 12148170901) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 117110136316053) (lf 15033983072) (lf 117110136316053) (lf 117110136316053)) (lf 11953940561512599404548) (lf 1153045214564941984) (lf 3293461)) (node (node (lf 53328528777241) (lf 16913465468) (lf 53328528777241) (lf 53328528777241)) (lf 13758931085) (lf 68727060930605) (lf 3195211))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 1098999269653250196) (lf 2023635)) (node (node (lf 82209907429036952849072140) (lf 15033720928) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16644472984) (lf 1135028616763703500) (lf 141304358985951)) (node (node (lf 118207768879251) (lf 125358553464916) (lf 118207768879251) (lf 118207768879251)) (lf 12027736546106338197510) (lf 13134568226422340206628) (lf 3522845)) (node (lf 417827) (lf 14027448463) (lf 9298226494919463764140) (lf 3408215))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1108007568553853078) (lf 16443547829)) (node (node (lf 10403094675) (lf 12080971828) (lf 10403094675) (lf 10403094675)) (lf 138551150149804) (lf 123710025162959) (lf 141304224751857)) (node (node (lf 10268893321) (lf 139652339056726) (lf 10268893321) (lf 10268893321)) (lf 114362498449544) (lf 13208364209916567371846) (lf 3375413)) (node (lf 6641602578041397330052) (lf 12396716465226540220432) (lf 132507191861423) (lf 3514795))) (node (node (node (lf 9731907719) (lf 16644243480) (lf 9731907719) (lf 9731907719)) (lf 1466419) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 29139004497941) (lf 116560312827956) (lf 29139004497941) (lf 29139004497941)) (lf 175926021586976) (lf 53332690051105) (lf 3416479)) (node (node (lf 12819112091) (lf 15772467302) (lf 12819112091) (lf 12819112091)) (lf 1053962173398220994) (lf 197919140266084) (lf 3408193)) (node (lf 11342766217) (lf 132506252353681) (lf 62129454063665) (lf 3539303)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 1531274456545771588) (lf 1007699)) (node (node (lf 1216014783430647814) (lf 1376291) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 9002857884217955877012) (lf 105181121517887267174711324) (lf 9445872513900345131196)) (node (node (lf 954862087250813074) (lf 15436636262) (lf 954862087250813074) (lf 954862087250813074)) (lf 15369674949) (lf 1859683) (lf 3375385)) (node (lf 2214797329) (lf 8707854109071898083468) (lf 139104396091621) (lf 3342667))) (node (node (node (lf 11074117765) (lf 9663905808) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 1540282755446358086) (lf 1859795)) (node (node (lf 114909770817677) (lf 15436374118) (lf 114909770817677) (lf 114909770817677)) (lf 12819341499) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 14429642899) (lf 131955623329876) (lf 14429642899) (lf 14429642899)) (lf 15503909063) (lf 1099008066820260036) (lf 3326245)) (node (lf 1466531) (lf 16040845519) (lf 62129856897071) (lf 3539287))) (node (node (node (lf 13355786375) (lf 11275534360) (lf 13355786375) (lf 13355786375)) (lf 7583703087) (lf 6241869851) (lf 16712130775)) (node (node (lf 12013723795) (lf 14362673238) (lf 12013723795) (lf 12013723795)) (lf 516143) (lf 15101321423) (lf 1157564759124410608)) (node (node (lf 1270064574820999186) (lf 15772418144) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 13960249480) (lf 13208364209366475784230) (lf 3506485)) (node (lf 1368103) (lf 132506252353743) (lf 9372026984762366017742) (lf 3309923))) (node (node (node (lf 9731907717) (lf 1335324) (lf 9731907717) (lf 9731907717)) (lf 483379) (lf 53332555816989) (lf 16980598971)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 565315) (lf 1585320401457250336) (lf 3383707)) (node (node (lf 12819062935) (lf 139653412798566) (lf 12819062935) (lf 12819062935)) (lf 7315529805) (lf 909419) (lf 3522881)) (node (lf 11879653513) (lf 6107603027) (lf 13577312605488242360368) (lf 3211631))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 1532077) (lf 14698586323) (lf 141303419363505)) (node (node (lf 11342585993) (lf 14227767324) (lf 11342585993) (lf 11342585993)) (lf 1482805) (lf 68725987057749) (lf 2072701)) (node (node (lf 83418980732527781374738436) (lf 138550545711156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1630403) (lf 141302345490593) (lf 3178765)) (node (node (lf 999903581619568790) (lf 16912449643) (lf 999903581619568790) (lf 999903581619568790)) (lf 7315628109) (lf 1925347) (lf 3293509))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 121510330785989) (lf 1666398938913718322)) (node (node (lf 11745222791) (lf 1335363) (lf 11745222791) (lf 11745222791)) (lf 170428463366166) (lf 139103322218709) (lf 2089087)) (node (node (lf 1677910023) (lf 2031811) (lf 1677910023) (lf 1677910023)) (lf 125908377182341) (lf 1876069) (lf 3522841)) (node (lf 15100813465) (lf 6375989319) (lf 132507057627309) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 122609976631447) (lf 16712114405)) (node (node (lf 7674638247921714299016) (lf 16107462768) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845856923) (lf 69825364418639) (lf 9408965512754617893054)) (node (node (lf 10330320810210796666888) (lf 125358687682646) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 127007486173319) (lf 1892455) (lf 3162411)) (node (lf 10773348923200854310916) (lf 53331750412305) (lf 110620845065368920025317422) (lf 3293535))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 16846135515) (lf 17249018101)) (node (node (lf 1220629) (lf 1925288) (lf 1220629) (lf 1220629)) (lf 17114325179) (lf 140202699579599) (lf 3195139)) (node (node (lf 51129505521685) (lf 126459138850916) (lf 51129505521685) (lf 51129505521685)) (lf 1695949) (lf 1108016365720846534) (lf 3473719)) (node (lf 127005338443943) (lf 14027432081) (lf 62129856946257) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 14698569875) (lf 1153054011731837136)) (node (node (lf 24740957921293) (lf 15435874332) (lf 24740957921293) (lf 24740957921293)) (lf 1387137825643986964) (lf 68725987057693) (lf 1711436586065690716)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 55531042086981) (lf 141302345375905) (lf 3457297)) (node (node (lf 1318945) (lf 16644964464) (lf 1318945) (lf 1318945)) (lf 15906513101) (lf 62129722662989) (lf 3293511))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 1098999269653364884) (lf 2007251)) (node (node (lf 26939175837705) (lf 14362001443) (lf 26939175837705) (lf 26939175837705)) (lf 16711491737) (lf 1008927827197329612) (lf 1720444884026638398)) (node (node (lf 5838659591) (lf 17047249022) (lf 5838659591) (lf 5838659591)) (lf 47834057990151) (lf 57731139018789) (lf 3391773)) (node (lf 1335331) (lf 14027448519) (lf 9298240007368016167116) (lf 3490133))) (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 12819226791) (lf 999917328870719638) (lf 16980549845)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 103916332548268) (lf 123710025195735) (lf 141304358969585)) (node (node (lf 1261025489527668744) (lf 131955757547606) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 13356277897) (lf 57731273252903) (lf 3326251)) (node (lf 125906229469349) (lf 62127843418129) (lf 132507192058031) (lf 3440993))) (node (node (node (lf 13745036271621) (lf 10201423896) (lf 13745036271621) (lf 13745036271621)) (lf 1080961229026328744) (lf 14967070875) (lf 8389615707)) (node (node (lf 29139004465171) (lf 17047027838) (lf 29139004465171) (lf 29139004465171)) (lf 175926021586976) (lf 9371954918371161194702) (lf 3293443)) (node (node (lf 10478164982626875817996) (lf 138553766936676) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1794255) (lf 1108016365720617126) (lf 3391803)) (node (lf 1035923583015338118) (lf 16175079633) (lf 62129722695761) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 51132995624981) (lf 1153054011731607728)) (node (node (lf 112709673787525) (lf 2031644) (lf 112709673787525) (lf 112709673787525)) (lf 12685058213) (lf 68725718491165) (lf 141304224522429)) (node (node (lf 117110136283269) (lf 15301640259) (lf 117110136283269) (lf 117110136283269)) (lf 14295867589) (lf 9445746397716005126304) (lf 3326229)) (node (node (lf 2214830097) (lf 17047683198) (lf 2214830097) (lf 2214830097)) (lf 15906611405) (lf 68726792429645) (lf 3244363))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 1761367) (lf 2023603)) (node (node (lf 82209907429036952849072136) (lf 15301640227) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1531963) (lf 1135030266232471756) (lf 141304358953199)) (node (node (lf 10268893319) (lf 126458065109076) (lf 10268893319) (lf 10268893319)) (lf 14430101703) (lf 13134550210374361710628) (lf 3178789)) (node (lf 811043) (lf 14966972615) (lf 1957999) (lf 3424599))) (node (node (node (lf 9597689991) (lf 10200776728) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 9076798001593970114710) (lf 16443416757)) (node (node (lf 12013707411) (lf 1376323) (lf 12013707411) (lf 12013707411)) (lf 1564735) (lf 140202833862871) (lf 141304224751841)) (node (node (lf 10805780629) (lf 125359358771296) (lf 10805780629) (lf 10805780629)) (lf 114362498449544) (lf 13208364209916567371814) (lf 3391797)) (node (lf 8412490009117514285188) (lf 15101206735) (lf 140203773452495) (lf 3539297))) (node (node (node (lf 10268778631) (lf 138548666662936) (lf 10268778631) (lf 10268778631)) (lf 434227) (lf 1810525) (lf 8255135803)) (node (node (lf 46731190542357) (lf 117659824472116) (lf 46731190542357) (lf 46731190542357)) (lf 175926021586976) (lf 1585320401457348688) (lf 3449251)) (node (node (lf 10805764239) (lf 131956831289446) (lf 10805764239) (lf 10805764239)) (lf 1679437) (lf 197919610052710) (lf 3440961)) (node (lf 11879653541) (lf 8855446076609906966672) (lf 13577312605488510992464) (lf 3211625)))) (node (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201997) (lf 1531274456545771540) (lf 1007667)) (node (node (lf 9731956871) (lf 1376419) (lf 9731956871) (lf 9731956871)) (lf 4228276263) (lf 123709890978005) (lf 9445872513900345000124)) (node (node (lf 954862087250813060) (lf 1925187) (lf 954862087250813060) (lf 954862087250813060)) (lf 14295801989) (lf 6913040483) (lf 3408153)) (node (lf 53328528744465) (lf 1695823) (lf 132507057823949) (lf 3178833))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1540282755446358038) (lf 1859763)) (node (node (lf 97317584773257) (lf 1925155) (lf 97317584773257) (lf 97317584773257)) (lf 12685107355) (lf 53332690001999) (lf 9445881521099734106302)) (node (node (lf 14429642887) (lf 16644735060) (lf 14429642887) (lf 14429642887)) (lf 14430036103) (lf 1099008066820260004) (lf 3211559)) (node (lf 1859747) (lf 16040714383) (lf 69826572574799) (lf 3178845))) (node (node (node (lf 11208351879) (lf 98966247473176) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 6376087635) (lf 17114783975)) (node (node (lf 14161207443) (lf 15033761888) (lf 14161207443) (lf 14161207443)) (lf 1040447) (lf 17114603743) (lf 1157564759124345056)) (node (node (lf 1270064576834265106) (lf 131956428636256) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 647245) (lf 131407143526599) (lf 3522869)) (node (lf 3154436103) (lf 123709085573265) (lf 8855513644349823500462) (lf 3342691))) (node (node (node (lf 10268778629) (lf 1376284) (lf 10268778629) (lf 10268778629)) (lf 417811) (lf 68725718605909) (lf 17114816731)) (node (node (lf 29139004465157) (lf 12080472116) (lf 29139004465157) (lf 29139004465157)) (lf 581699) (lf 1585320401323032608) (lf 3178761)) (node (node (lf 12819030159) (lf 16107044971) (lf 12819030159) (lf 12819030159)) (lf 5436448781) (lf 876643) (lf 3547567)) (node (lf 792726454291169416) (lf 5704933395) (lf 13577312604388730732592) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (lf 1925293) (lf 14295916691) (lf 141303419347153)) (node (node (lf 11342651529) (lf 14362001436) (lf 11342651529) (lf 11342651529)) (lf 1387137825643986964) (lf 53332555767837) (lf 1711436586065690716)) (node (node (lf 83418980840616371454885892) (lf 139650057355316) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1728707) (lf 141302345474257) (lf 3293453)) (node (node (lf 999903581619568782) (lf 16913358972) (lf 999903581619568782) (lf 999903581619568782)) (lf 7315496973) (lf 2056427) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 121510330671253) (lf 2023669)) (node (node (lf 13892706439) (lf 1597603) (lf 13892706439) (lf 13892706439)) (lf 12148088985) (lf 139103322218701) (lf 1720444884832075870)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 8412670172895966150788) (lf 59930162520101) (lf 3195163)) (node (lf 15100813457) (lf 7449731143) (lf 139104127590605) (lf 3391829))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (lf 12819243183) (lf 118211661586583) (lf 16712114389)) (node (node (lf 7674638256168252850316) (lf 2031651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 141304359002361)) (node (node (lf 1261025489527685140) (lf 126458199326806) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 127008023044231) (lf 57731273482279) (lf 3195179)) (node (lf 95119098552453) (lf 62127843434513) (lf 110621361574202983892762670) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318390276241) (lf 14832853147) (lf 140754200477940)) (node (node (lf 15944596496403) (lf 16107503728) (lf 15944596496403) (lf 15944596496403)) (lf 17114325167) (lf 14967038159) (lf 3227907)) (node (node (lf 10477894764999764770828) (lf 15772450916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1679555) (lf 1108016365720846502) (lf 3506487)) (node (lf 127004935774343) (lf 132506252353741) (lf 62129856946225) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 8043744303020015894674) (lf 1153054011731837104)) (node (node (lf 42333143965709) (lf 876572) (lf 42333143965709) (lf 42333143965709)) (lf 169328347742228) (lf 68725718556749) (lf 208915598770268)) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (lf 55531042021381) (lf 1153045214564942032) (lf 3178773)) (node (node (lf 18143888220177) (lf 138554572243056) (lf 18143888220177) (lf 18143888220177)) (lf 14832738501) (lf 62129722662957) (lf 3342663))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 1098995421161226388) (lf 2056439)) (node (node (lf 44532435656713) (lf 14362632278) (lf 44532435656713) (lf 44532435656713)) (lf 12080971928) (lf 1135030266232520916) (lf 14093884496544365527102)) (node (node (lf 10256777027746147745798) (lf 117661971955796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 56630687883271) (lf 59930162274341) (lf 3440925)) (node (lf 303139) (lf 14966989007) (lf 8855504637150434525356) (lf 3539285))) (node (node (node (lf 2617434119) (lf 16644177936) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 1108007568553951382) (lf 16980549813)) (node (node (lf 1812127763) (lf 17046683683) (lf 1812127763) (lf 1812127763)) (lf 138551150198964) (lf 140202833862875) (lf 141304358969569)) (node (node (lf 84122774184073) (lf 16644751446) (lf 84122774184073) (lf 84122774184073)) (lf 14027382921) (lf 56631493189671) (lf 3178801)) (node (lf 125905424130181) (lf 62128917192721) (lf 140203907735759) (lf 3473761))) (node (node (node (lf 1188959098322862084) (lf 15771828248) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1080961229026295952) (lf 14698569883) (lf 8389615675)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 21475344432) (lf 1843297) (lf 3326211)) (node (node (lf 10478164982626875768844) (lf 139653278580836) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1925327) (lf 9076870067985174806694) (lf 3350935)) (node (lf 11342766245) (lf 15101206673) (lf 62129722695729) (lf 3424615)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 46734814781461) (lf 1153054011597390000)) (node (node (lf 112159850864772) (lf 16912449564) (lf 112159850864772) (lf 112159850864772)) (lf 12685058197) (lf 105180088500219139439820828) (lf 139104127525053)) (node (node (lf 810731505810817156) (lf 15302418532) (lf 810731505810817156) (lf 810731505810817156)) (lf 15369609413) (lf 1153045214564843680) (lf 3211543)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 14832738445) (lf 68726792429613) (lf 3260747))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 52232641470487) (lf 2056419)) (node (node (lf 82209907429036952849055752) (lf 15302156388) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228341787) (lf 1826911) (lf 141304358887647)) (node (node (lf 14429659287) (lf 14227955796) (lf 14429659287) (lf 14429659287)) (lf 15503843527) (lf 13134568224772871192612) (lf 3227941)) (node (lf 1351843) (lf 16040714439) (lf 69826572574823) (lf 3473751))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 1794139) (lf 17114800375)) (node (node (lf 14161191059) (lf 1597608) (lf 14161191059) (lf 14161191059)) (lf 516155) (lf 15101321431) (lf 141304224686305)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 13289160840) (lf 13208337187768711561254) (lf 3424565)) (node (lf 8412526037914533249156) (lf 16174948559) (lf 140203773452463) (lf 3195235))) (node (node (node (lf 11342520455) (lf 139648178307096) (lf 11342520455) (lf 11342520455)) (lf 3959857203) (lf 53332555817045) (lf 17114833147)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 21475229728) (lf 1585320401457348640) (lf 3514795)) (node (node (lf 12819112087) (lf 16644882534) (lf 12819112087) (lf 12819112087)) (lf 5436448837) (lf 1925227) (lf 3473729)) (node (lf 97318121808009) (lf 1728595) (lf 13577312605488510992432) (lf 3309929)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 1531270608053633044) (lf 811091)) (node (node (lf 11745239183) (lf 12080021539) (lf 11745239183) (lf 11745239183)) (lf 170428463464486) (lf 139103322218715) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 15369543813) (lf 106993846205060452603936802) (lf 3424537)) (node (lf 6509830169) (lf 5436465223) (lf 132507057823917) (lf 3211601))) (node (node (node (lf 11074183301) (lf 11275468816) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 1540278906820018198) (lf 1728691)) (node (node (lf 114910844690577) (lf 1335403) (lf 114910844690577) (lf 114910844690577)) (lf 12819325107) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 963853893275631750) (lf 138552693194836) (lf 963853893275631750) (lf 963853893275631750)) (lf 15503777927) (lf 1062975421309026468) (lf 3227943)) (node (lf 1351717) (lf 8781650092566125265038) (lf 69826572574767) (lf 3277149))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 7583703085) (lf 6376087579) (lf 17114783959)) (node (node (lf 12013756563) (lf 15302197348) (lf 12013756563) (lf 12013756563)) (lf 8523341871) (lf 140202699612375) (lf 1157563659344281824)) (node (node (lf 14698111123) (lf 16644833376) (lf 14698111123) (lf 14698111123)) (lf 745549) (lf 131407143526567) (lf 3359031)) (node (lf 6912598055) (lf 132505178595473) (lf 9372026984762365821102) (lf 3375461))) (node (node (node (lf 11342520453) (lf 12080021532) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 51133398294557) (lf 17114816699)) (node (node (lf 46732801187861) (lf 15772057652) (lf 46732801187861) (lf 46732801187861)) (lf 680003) (lf 141302345490653) (lf 3211529)) (node (node (lf 14966513807) (lf 16108052592) (lf 14966513807) (lf 14966513807)) (lf 6241755205) (lf 1007723) (lf 3178821)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 141303419363565) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 14698602707) (lf 141303419347121)) (node (node (lf 6198790635083801870468) (lf 15033171996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 169328347856932) (lf 68725987057741) (lf 208915598884972)) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (lf 1859779) (lf 123709890896033) (lf 3326221)) (node (node (lf 999903581619536014) (lf 17046683755) (lf 999903581619536014) (lf 999903581619536014)) (lf 14027432133) (lf 1941613) (lf 3211591))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (lf 12684992677) (lf 1098999269653364932) (lf 2056437)) (node (node (lf 927837190414786694) (lf 14227767331) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711590057) (lf 139103053717709) (lf 1720444884832075838)) (node (node (lf 5838675991) (lf 16913031292) (lf 5838675991) (lf 5838675991)) (lf 1630279) (lf 55531981545509) (lf 3293467)) (node (lf 123705863905425) (lf 7449862223) (lf 139104127590573) (lf 3424597))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 122609976533143) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 2031779) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100906021045) (lf 12913288357932669026382) (lf 141304359002353)) (node (node (lf 1261021641035644936) (lf 14362173526) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8486466157489704943750) (lf 61029942616135) (lf 3244331)) (node (lf 125905692598437) (lf 62128917192781) (lf 140203907735783) (lf 3375457))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 14967070931) (lf 2056315)) (node (node (lf 29138736029715) (lf 2031784) (lf 29138736029715) (lf 29138736029715)) (lf 139650796044462) (lf 17114587351) (lf 3252619)) (node (node (lf 85837127537679366701088780) (lf 131956697071716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1794253) (lf 1071983720075411622) (lf 3522871)) (node (lf 127005338427527) (lf 123709085556881) (lf 62129856913457) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 1744981) (lf 1085498367919390896)) (node (node (lf 9887797121270329483268) (lf 1925148) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170917) (lf 51132995575837) (lf 141304224768221)) (node (node (lf 117108257235077) (lf 15033172035) (lf 117108257235077) (lf 117108257235077)) (lf 11953868503918561476612) (lf 1013431976714698912) (lf 3277077)) (node (node (lf 2214830105) (lf 139654083887216) (lf 2214830105) (lf 2214830105)) (lf 15906480325) (lf 68727060930637) (lf 3162443))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 9003002017000365523092) (lf 2023651)) (node (node (lf 44533509398537) (lf 15033172003) (lf 44533509398537) (lf 44533509398537)) (lf 16644473000) (lf 1135030266232520908) (lf 141304358985967)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (lf 12027664488512300269574) (lf 13134568226422340206660) (lf 3490077)) (node (lf 319523) (lf 16040730831) (lf 9298240007368015970476) (lf 3359063))) (node (node (node (lf 4764917767) (lf 138548129792016) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 1108003719927611542) (lf 16443547861)) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (lf 138551150198956) (lf 15101321435) (lf 141304358904033)) (node (node (lf 10805780631) (lf 138552827412566) (lf 10805780631) (lf 10805780631)) (lf 13960265924) (lf 61029808136231) (lf 3211569)) (node (lf 125906229436549) (lf 12396644407632502292496) (lf 140203907735727) (lf 3490145))) (node (node (node (lf 92918464454791) (lf 131951596797976) (lf 92918464454791) (lf 92918464454791)) (lf 1080961228892078224) (lf 16846119067) (lf 8523833435)) (node (node (lf 15944596496389) (lf 13087703092) (lf 15944596496389) (lf 15944596496389)) (lf 21475344416) (lf 53332690051153) (lf 3350935)) (node (node (lf 10805797015) (lf 15435915366) (lf 10805797015) (lf 10805797015)) (lf 1794243) (lf 62129454243941) (lf 3375425)) (node (lf 11879653543) (lf 16174948497) (lf 62129722499121) (lf 3457383)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 51132995510293) (lf 1007715)) (node (node (lf 112161729912964) (lf 17046683676) (lf 112161729912964) (lf 112161729912964)) (lf 12148056213) (lf 105181121531399715726917660) (lf 9445872513900345131228)) (node (node (lf 954846693886673028) (lf 15435874371) (lf 954846693886673028) (lf 954846693886673028)) (lf 13758931077) (lf 1153045214430625952) (lf 3277079)) (node (lf 6509830173) (lf 15906480269) (lf 110016382146554406048989228) (lf 3293515))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 52232641372183) (lf 2056403)) (node (node (lf 114908697059469) (lf 15435874339) (lf 114908697059469) (lf 114908697059469)) (lf 11585104751532957909018) (lf 53332690034775) (lf 141304358887615)) (node (node (lf 118207768879239) (lf 15772319828) (lf 118207768879239) (lf 118207768879239)) (lf 13893165191) (lf 13134568226422339960868) (lf 3309861)) (node (lf 1368227) (lf 13893165199) (lf 62129856897103) (lf 3490135))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 6376104027) (lf 16712130791)) (node (node (lf 10403111059) (lf 14228455508) (lf 10403111059) (lf 10403111059)) (lf 8523341883) (lf 140202833862863) (lf 141303956250849)) (node (node (lf 1269787) (lf 15033262176) (lf 1269787) (lf 1269787)) (lf 13960265864) (lf 13208364209916567142438) (lf 3473717)) (node (lf 8412526040113556504708) (lf 14027448465) (lf 131407143362735) (lf 3228003))) (node (node (node (lf 92918464454789) (lf 286748) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 68725987057755) (lf 16980599003)) (node (node (lf 46730922074117) (lf 125356405981236) (lf 46730922074117) (lf 46730922074117)) (lf 1597507) (lf 12986944728738600452128) (lf 3547567)) (node (node (lf 10403111055) (lf 138553901154406) (lf 10403111055) (lf 10403111055)) (lf 6241787981) (lf 893035) (lf 3506497)) (node (lf 11342749833) (lf 5839167571) (lf 13577312605488510795824) (lf 3309933)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (lf 7315234829) (lf 12544200348022960848916) (lf 811059)) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (lf 170428463464470) (lf 139103053766869) (lf 9335178535360133824700)) (node (node (lf 1677910035) (lf 16107724912) (lf 1677910035) (lf 1677910035)) (lf 125908377247941) (lf 15504023779) (lf 3473689)) (node (lf 6509830161) (lf 6376005711) (lf 139104396091597) (lf 3293521))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 4228243471) (lf 1540282755446259734) (lf 9224480056518695862450)) (node (node (lf 6493974569610265067656) (lf 1925283) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819325083) (lf 69825498701903) (lf 9445881521099197104318)) (node (node (lf 1253401) (lf 139652204838996) (lf 1253401) (lf 1253401)) (lf 127008023109831) (lf 1099004218327990436) (lf 3309863)) (node (lf 55528894341157) (lf 1712209) (lf 69826438291535) (lf 3293533))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 7583703057) (lf 14967087323) (lf 16577781975)) (node (node (lf 14161240211) (lf 15436415078) (lf 14161240211) (lf 14161240211)) (lf 8523341883) (lf 14967070935) (lf 3162371)) (node (node (lf 14698373275) (lf 138553498501216) (lf 14698373275) (lf 14698373275)) (lf 745551) (lf 127008828350631) (lf 3408183)) (node (lf 6912532487) (lf 15101206733) (lf 9372022478413690945710) (lf 3391845))) (node (node (node (lf 92919001391241) (lf 548892) (lf 92919001391241) (lf 92919001391241)) (lf 12550824083) (lf 68725718605853) (lf 16846119099)) (node (node (lf 46732801122309) (lf 131953475846196) (lf 46732801122309) (lf 46732801122309)) (lf 811075) (lf 123710025212065) (lf 3227913)) (node (node (lf 855771900466610318) (lf 2031723) (lf 855771900466610318) (lf 855771900466610318)) (lf 7315497029) (lf 1941739) (lf 3227973)) (node (lf 1433773) (lf 5839151123) (lf 132507192107217) (lf 3375473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x265e19484bb0871 0x2666094812b000d 0x266e38e88150f95 0x10ea4cec6690d51) (w 0x186420c499f87ee 0x186435449a18d0a 0x1cc03d801a9347 0x1f7e40f87de934b)) (q (w 0x1ebc21f49a79002 0x5244d4c7190df2 0x1a84313869c9357 0x9cc07c82888d3b) (w 0x197427184488d43 0x26be41587ae935b 0x1c644d8c82b0eb9 0x9cc0a2829f1367))) (q (q (w 0x20724dbc0f9136b 0x26ee3e489b9903e 0x26fe27a89bd8d0a 0x14f629e86290a81) (w 0x1b7c37087330385 0x94c0534541800e 0x18cc31d8564814f 0x270609381448e67)) (q (w 0x1ae24e1c5b50d4d 0x1c624e2c6310c6e 0x272621d89c7935e 0x272e354861b053d) (w 0x1bcc37a882f0eca 0xdc24e6c7b30f6e 0x10ea4e7c4d9099e 0x18ac21449d18c42)))) (q (q (q (w 0x18dc21544298862 0x1a5a218c64b0d2e 0x275632589d38cea 0x11324ebc3f70835) (w 0x276e09a89d98cba 0x206c4eec82b1051 0x112c318845093bf 0x13444f0c3330897)) (q (w 0x279618d842c93c7 0x3c414449e78226 0x7aa4f5c62113d3 0x1b144e949ed8496) (w 0x240c48289d38c82 0x146c2a849ef9202 0x27ce40f872a93e3 0x20ac3d149f58f92))) (q (q (w 0x205439649f78f5e 0xa140b689f98eaa 0x1be44048622850b 0x27ee40f87709013) (w 0x1a6a4fec8190f21 0x20ac3e349ff8cea 0x13e4501c8291403 0x281e4fb841c940b)) (q (w 0x1992504c6410cc9 0xaa44734a0b8c8a 0x1b143324a0d854a 0x284640a8754941f) (w 0x1ddc37a87cf09f1 0x1fbc40287b49427 0x285e4d88750942b 0x1f2450cc81f0f49))))) (q (q (q (q (w 0x287650087ae9437 0x287e37887c909f5 0x287c3d2472b8e56 0x1be43d78438943f) (w 0x288e50e84389443 0x1f1c37c88290d55 0x289e19c8568944b 0x1ddc514c7d10f9d)) (q (w 0x28b64fd87529457 0x1a22517c339089d 0x20543d34a31904a 0x5b420f872d1467) (w 0x1bd43ac828a8e5b 0x13542264a358f56 0x28e630c86a4946f 0x1a9a51dc313084d))) (q (q (w 0xaac4804a3d8cd2 0x29065068a3f91a2 0xbd2521c6750d31 0xcec2284a459426) (w 0x112a228c65d09ce 0xb6c3544a478676 0x1432525c6691493 0x134c5234a4d8946)) (q (w 0x29460f28064949f 0x1c92529c82b0edd 0x1dbc17947259032 0x295e41486f914ab) (w 0x21ea52cc9b10edd 0x4b252dc8930556 0xc4c21447158e2a 0x297e1f5851694bb)))) (q (q (q (w 0x59a530c2730515 0x19644a841678e56 0x444468472b8caa 0x20ac3ff4a6391ae) (w 0x191c320890294cb 0x29a62cc869c94cf 0x1cba535ca5905e5 0x192c49d472f8dea)) (q (w 0x192c4784a6d8c82 0x269c2fd4a6f8c9a 0x1d243e28796934f 0x2402538c1fd06c2) (w 0x2342539c64d0c82 0x42c00d4a758c8e 0x29e619d801a94ef 0x1d2e0fe86ef0e95))) (q (q (w 0x276a53dc9a30871 0x16d435549db89ce 0xd541c3835694fb 0x2a0640f875294ff) (w 0x248e46389230035 0x1eac541c7d10eb1 0x9cc51a841c950b 0x1f8c40287a8946b)) (q (w 0x2a2619d844e950f 0x20a2545c58910cd 0x295c3554a8d94a6 0x2a3e51682f494af) (w 0x29e2548c7d10f55 0x140c34d4a798606 0x2a5626a844a9527 0x23aa3f4c82b0fd1)))))) (q (q (q (q (q (w 0x19bc3544a978556 0x2a6e33b84709533 0x107254ec4a50a19 0x1d240fe4a9f8c42) (w 0x2a8626d85148e93 0xaac4ae4aa38346 0x29944144aa591b6 0x2a9e232851094cb)) (q (w 0x177a554ca650d4d 0xe3c3054aab876a 0x117c1c68370955b 0x145428b83b3155f) (w 0x2ace2d986aa9563 0x1d7a55ac9a30875 0x2ade3a9829f0de2 0xbba55cc48b02d9))) (q (q (w 0x1d741504abb94b2 0x2af614487510df2 0xa24508ca111041 0x3c42458689157f) (w 0x2b0e40a88209583 0x29da562ca110d11 0x16243464a778226 0x253c4a5848b158f)) (q (w 0xb6c4a886c50d96 0x1bcc3b8882105de 0xa243a987550de2 0x122c3444ac984e6) (w 0x100c1c983709597 0x74401e842d0852 0x14e429f81ed0456 0x3c456489430632)))) (q (q (q (w 0x19944a481b711e6 0x2b260c886570c8a 0xb3c1ac80330531 0xc4c21484a70712) (w 0x100c20283710036 0x118c31f42cf8c7a 0x6c1b8827d159b 0x10b4215831b0626)) (q (w 0x7fc1048a77059e 0x2b24167c2a703d2 0x195c3228949036e 0xe242144a77910a) (w 0xdc44d2831306b2 0x1b6a4d2c403080a 0x118c36185b10c1e 0xd241b8845f093e))) (q (q (w 0x10b421583130632 0x6a4d2c303134a 0xc0c4d2810f0212 0x2b265168288934b) (w 0x2542567c08102a9 0x2362568c94b0d96 0x16245684ad38556 0x2b46344868d0cd2)) (q (w 0x2b5612a818b05e9 0x10aa56bc19509ed 0x24c2557c42d155e 0x277c3434ad98a76) (w 0xa744d8881a95b7 0x2b7633482db0d12 0xbba56fc2db0539 0x2aec14e4ae18ede))))) (q (q (q (q (w 0x219a572c2db15c7 0x2b9e2c385890a76 0xbbc574c9fb1039 0x2bb6508828695d7) (w 0x2bbe31f868f0855 0x18c0db83351349 0x2b2417a49a58ac2 0x2bc612f819f01c6)) (q (w 0x18fa579c3190a7d 0x2bc4437467f8cfe 0xe241f088370852 0x2bc6189835907c6) (w 0x2bd62458ac5050d 0x9cc42c81f115e1 0x1b0c43a4af190b6 0x19140db82ce95ef))) (q (q (w 0x2be63108288859f 0x1bcc3d787550872 0x1a2440d88210df2 0x21d424580e3097a) (w 0x118c33d88730856 0x2bee20186670cee 0x21d436182d315c5 0x127c439819715ba)) (q (w 0x21b4557842b08e6 0x100c322863f04e2 0x117c5728af6955f 0xc6c15e8427032e) (w 0x2abc069801b0502 0x100c57d863f04e2 0xb3c42d8af106e2 0xce419a886310a6)))) (q (q (q (w 0x6dc32b83270606 0x157c2b0806303b2 0x6a557c64510da 0x10ac226803f019e) (w 0x10042318469084e 0xd844fe87f895c7 0x1edc53d47f98b86 0x1d9437986f5105e)) (q (w 0xb6c25e829d0ec2 0x2bc6239842694f7 0x20bc3d9c8150f65 0x18845248af78872) (w 0x29ee25e8a7b0c36 0x1d8257dc6750d71 0x2bf64178761902a 0x1b9257fc6a9053a))) (q (q (w 0x1c3a38b019026 0x2a2e29c8a8a9607 0x14e429f822b0b5d 0xb1c1648210960b) (w 0x1c5808792960f 0x26f42794b0186c2 0x1bc440e8688937b 0x2c2e4dd86889613)) (q (w 0xa1a500ca010eb9 0x204c3c94b0d84e6 0x2c4630b8530961f 0x14e2589c4bd0871) (w 0xb6c1794b158b4a 0x2c662d2853a962f 0x1aa258dc2730539 0xafc1734b1d9406))))))) (q (q (q (q (q (q (w 0x1bb2173c1870302 0x9f407046ed8dde 0x20cc51484f28ddf 0x10641848538963f) (w 0x2c8e3e484f49643 0x1eda545c5871515 0x2c9e3b28b258fa2 0x10641848a8b0d19)) (q (w 0x120c1fb87a31036 0xc9c33183f71442 0xc2c58288669443 0x1b9c3c9836106e6) (w 0xac21e89990dca 0x1e9c20c841b0612 0x208437c86f30f5e 0x21b42af83271036))) (q (q (w 0xfdc42e886b10aa 0x2abc43088730906 0xce443184b70976 0x18fc14782ac9333) (w 0xdc40f6840b0cf6 0x219c02083150036 0x1a3457385891516 0x1b6c2418a211332)) (q (w 0x6dc276830310e6 0xcd4436855f00c6 0x218c43786570cc6 0xa3e55788610672) (w 0x18fa4ccc32714f5 0x266443a4a2188da 0x218c0ec828f0d8a 0x206c344428f8672)))) (q (q (q (w 0x10e43d786f91517 0x21cc25e86690906 0xa3c36586d110ea 0xc9c19c886307ee) (w 0x218a147caaf10c2 0xb6c58d4ae78672 0x2cae16d8afe9653 0x106a596c6770c7d)) (q (w 0x2662597c48501fa 0x19a43444b3183b2 0x2cd64dd84fa9667 0x2b9e43a8b3115cd) (w 0x2cc631384e70d71 0xfdc4318b378cca 0x2cee32b86649673 0x1d9458d4b3d851e))) (q (q (w 0xb4c21c87b70dea 0x2cfc5988862967f 0x218459c81d9064e 0x12d4323885b155e) (w 0x2cf431386b90d76 0x15841478ae70cae 0x13d451582ee851f 0x288e51184f4955f)) (q (w 0x1bd4573c7650545 0xfdc09384390f6e 0xb4c25a832711e6 0x195c332864709ce) (w 0x286c27a4b3183b2 0x1f240ce84f49673 0x2cf624187a50de2 0x1d7437c87510d41))))) (q (q (q (q (w 0x2cf420d8621053a 0x3e416984b50906 0x10e2598c1d91662 0x189c3324b3d87ee) (w 0x2cc45a0c6bb167f 0x2cc614785610cae 0xbba5a1caeb0d11 0x2d1e1448b45945a)) (q (w 0x23dc07c8273033a 0x1be43ae8b1a9693 0x23ca5a6c81b1697 0x2d365a68b4f8672) (w 0x161c2c4853b1691 0x2d262418b4d0d0a 0x18341d585a306e1 0x1ae25a6c3030c26))) (q (q (w 0x158432b8b31167e 0x2c2e58584f49663 0x2d4630982250c15 0x2b625a9ca1d09e9) (w 0x207434385870b12 0x1ae437886270cce 0x67417784e70ee2 0x92c0f481ed1416)) (q (w 0x18c0db8b4105a6 0x2b64505892c95b3 0xbbc5a5876e95b3 0x2d5615388d69697) (w 0x49c58d8b27087d 0x1aec47884b505a6 0x189c32386450d72 0x2b640ec83271676)))) (q (q (q (w 0x2b6632b85610abe 0x2d5e3058b510b61 0x2d3447f819d1695 0x19ec10882a703de) (w 0x6dc0f481d90b0a 0x2d341084b5980c6 0x199432289371272 0x2d6435c84e103de)) (q (w 0xb4c12581e905c6 0x7a25acc063036e 0x2d025adc24303de 0x2b642b0865716b2) (w 0x84256cc28f1662 0x2ba43434b318cfa 0x2b925aec2f516b3 0xa825afc273033a))) (q (q (w 0x9cc21f8b61964e 0x2d9625e8b63824e 0x1a1a5b3c5910d0d 0x2d7c4784b698bca) (w 0x1c8a5afc1d9054e 0x2d7c46b47238dee 0xa3c59d8645127e 0xfdc5a74b5f95b2)) (q (w 0x67458b4b4f8836 0x162430688fe96d7 0x9545b54b6d8b0e 0x1dcc410868516da) (w 0x3cc43e4b6b8cd2 0x1bcc3d38b4f16df 0x1584323890516d6 0xefc27d4b4f8906)))))) (q (q (q (q (q (w 0x1bc430987c916d7 0x1a145a4881d11fe 0x67453d82db1693 0x7bc4828b6d0cd2) (w 0xc9c5a782a703da 0x120c2af856103b2 0xb6c2c38b48969f 0x7bc29d819d14f6)) (q (w 0x23dc334864303da 0x15840ec8327120a 0x2d265a784830abe 0x10845a7ca331041) (w 0x14fc2c383090d0a 0x186420d4b6d8a76 0x20843d58b718d12 0x1d543ac86f30dea))) (q (q (w 0x3e424186a116e7 0x2d261538b4916eb 0x1a5bbc3391109 0x106a372c6e70dca) (w 0x208431086f30f4e 0x1b9e5b986890512 0x23aa379c6430a71 0x2d7c1478ad91692)) (q (w 0x106c4fb8b1296f3 0xce446c4b7b87ee 0xc9c07c8b7916f6 0x2b645af8b490906) (w 0x29ec46c4b79851e 0x2de453a866496fb 0x195c56c8b5f1692 0x3e43734a75851e)))) (q (q (q (w 0xefc2c3860e95b3 0x1f1c40d84fb0d0a 0xdfc3424b498906 0x2d2412a82f296bf) (w 0xefc3074b498ede 0x1d9e37b876696f3 0x29825bfc1e30421 0x1bdc3ad4a6181f2)) (q (w 0x2c0e58181fc9703 0x186c5b9cb730511 0x2b6656c80f91707 0x1d1c0fe4b8591a2) (w 0x2e1e5a7841a8e8f 0xd825c4c6170a5d 0x2ba434647938f26 0x2e2e30c868895d3))) (q (q (w 0x1bc43d2881d0832 0x200e4028802971b 0x1f3627d85fb0f9a 0x2e3e4b586c512d9) (w 0x2e4636286cb1319 0x2e444ca86d1131d 0x2e4e32186649723 0x2e563a9881f0e35)) (q (w 0x1de42fd86f7100d 0x2e5e07c828a8def 0x29ae16d8a6b15bd 0xa025b7c0f916dd) (w 0x186c5244b9981ba 0x1be43ae882915be 0x2e763b982f29737 0x1aa25cfc5a70a75))))) (q (q (q (q (w 0x286438d4ba18c36 0x1b8436f80069747 0x1bc43d2841a8dbf 0x2e9e0c88894974b) (w 0x2e9c0a280f31129 0x10f43d786f90e32 0xa3c1fb8327024e 0x1d425d3c339129e)) (q (w 0x271c21e4ba9935e 0x2eae1fb81271382 0x13d25d6c48509e9 0x2d8421e4baf8322) (w 0x2ec6093827316c3 0xa845d9c61b0d11 0x1be437a881b0eca 0x49c21e87af0f6e))) (q (q (w 0x2cc23dbc3f70906 0xc9c3db4b318b0a 0x2e8c0a247b783b2 0x6c45cb4bb58836) (w 0x13843614b97835a 0x2dd41474bb78cf6 0x2b7c4d88b489773 0x13b44a886db05b6)) (q (w 0x2ee415388f29693 0xa3c19c8ba70f6e 0x1bc425a8b229773 0x1edc5dc88d89647) (w 0x1ede1478339174e 0x186437983090831 0x1a3434489430b0e 0x2b4640e87a515a2)))) (q (q (q (w 0x2e9e37c87af0879 0x1b8637086fb00d9 0x1dcc38ec8150e39 0x225a5ddc1451773) (w 0x1b140ec832714f6 0x2d4c5894bbd8f6e 0xfdc5da4b53897a 0x2f060798baa977f)) (q (w 0xa3c0ce8327177a 0xbcc2f484fa977b 0x1e9437887710f92 0x2b7c30d841b0d4e) (w 0x25440ce81d905b6 0xce45de894b0d8a 0x3cc24287b70da2 0x20a6414875d051e))) (q (q (w 0x764414862115bd 0xce45de86c512a2 0x1e3a414c75d0f6e 0xf34370c3610dc2) (w 0x9425f84b9078e 0x108427a84fb008a 0x1e8c3e381450296 0x3cc41486f90e32)) (q (w 0x242c147819d090a 0x252c3628951128e 0x1edc3688339177a 0x20a619c8bbd110a) (w 0x2d6a5dec6750d75 0x20a43324b5b836e 0x1ede32b87b70c82 0x1e92414c3f71625)))))))) (q (q (q (q (q (q (q (w 0xb4c15149fb93f6 0x2f1630d86a49787 0x294e17a8a530f5d 0x24b25e3c6411675) (w 0xc9c53d8bc98672 0x2f1c362893f03b2 0x19c0a44a7b8f6e 0x2f36239842a9797)) (q (w 0x51427d8bcf81c6 0xdc25e8c7190f8e 0x127c5e9c281041e 0x2bbc215838d01b2) (w 0x2f4c31f4aef885a 0x109c34784a7093e 0x2bbc067801b007e 0xc0c19f8401089a))) (q (q (w 0x157c03181b70cae 0x271c0a4468f8c82 0x2bbe1df8358938f 0x29da5e9c5e909f1) (w 0xc0c19c83351332 0x29ec2af806303b2 0x1d4c1444999851e 0xce44a84a778de2)) (q (w 0x2f560ec832716c6 0x1be43a889eb112d 0x49c5d882a10eba 0x2f5425a868f12a2) (w 0x29ec0ec832704e6 0x2f1c4cc86c5120a 0xcd4167468f851e 0x266615388ea859f)))) (q (q (q (w 0x18c32b8303059d 0xb3e15388e30abe 0x13d2347ca7b0d1e 0x18841504a7b8f8e) (w 0x14fa5ebc43d17ab 0x188421e4bd98646 0x1d743d78bd697b7 0xbd45dc814897af)) (q (w 0x19a416d8b4297bb 0x1bd637a882497bf 0xb3e3db82cf16a9 0x24c45aac6430a75) (w 0xa1c2c38589037a 0x1d4440d89390d0e 0x2f5c49f86f90d96 0x2ec40938b650c32))) (q (q (w 0x3d40a54be184e6 0x7641938be097c7 0xb3c478828f0abe 0x1a3c3db893d14ea) (w 0x11323dbc7b71792 0x13d408e8a75896a 0x2f865b2894e9793 0x9cc5b28ac11109)) (q (w 0x1a3c19c8be10cd2 0x2d9619381d9051e 0x20745d9cbb30511 0x1f2440ec6f10ea6) (w 0x1dc41774be189f6 0x1d4c36186f105a6 0x67456082890cce 0x2c8c3a94be581e2))))) (q (q (q (q (w 0x3c40ce828917ca 0x13bc3444b238916 0x2f5c37c881b17a2 0x2d8c09383f50c32) (w 0x2ddc32283271762 0xa3c0ce87b703b2 0x10045e482a096ef 0x1bc44a8875d0f92)) (q (w 0x1d443a98bb10df2 0x2c8c56082890c32 0xc9c5bb80f10916 0x1edc2b081d90cae) (w 0xa3c0ce827316ca 0x1c8454182888de3 0x2252541c1450ea7 0x2f5c37c875113d6))) (q (q (w 0xce44a78bb1024e 0xa3c0ec83270de2 0x287427c46f18d1e 0x2c8e25e86f9887e) (w 0xecc358846909d5 0x236425e88ea8d63 0x2dde17186c296cb 0x1b2c47b8ac711fd)) (q (w 0x12f41ac89050632 0x13ec27a8067077e 0x206c38c87c70292 0x21f441581910916) (w 0x23cc481812717ae 0xa3c19381d90de2 0xce450582cf0d1e 0x2eca147c7b70cae)))) (q (q (q (w 0x13ea167c8250eb2 0x2904147468f9456 0x1ede1398b2a8de3 0x1b14475832716f9) (w 0xce432b86650556 0x23a2563c1d9051e 0x2b1e563828f0556 0x2cae0b080df0c7d)) (q (w 0x20ac3d18b2f1129 0x20a43d7c7af16fb 0xc9c3d78b3c9793 0x2df43ae47af87ee) (w 0x9cc0ec82d3053a 0x1b0c25a87ae96fb 0x1ebe4a783f716fa 0xfdc3d78bc91329))) (q (q (w 0x191449e8339129e 0x1bc456386270c82 0x1ebe2b083270cae 0x602563c0fd16e5) (w 0x2d141434b7381a2 0x2f262c4868496fb 0x2d2634182731691 0x1134203840902c1)) (q (w 0x61c0c4818b1692 0x7a4104824d0496 0x18c0db81d90556 0x158432b84b5097a) (w 0x2d263d78669051e 0x1ede33481d90f6d 0x2caa5a4c7af1692 0x11bc5104b2b8d02)))))) (q (q (q (q (q (w 0x6245cc8a219656 0x7a2595c24d0496 0x2f5e1058bd18556 0x11323dbc7b70f5d) (w 0x24dc4a48be58802 0x7a41048b2a97cf 0x18c32b81b70556 0x1ebc341828f0abe)) (q (w 0x1edc25a84bd17ce 0x198c14186571692 0x2cae1398adc8f6f 0x4bc0c282811441) (w 0x7a4104824d0496 0x1a0c0db82ab029e 0xb0431f4a218506 0x195c5104b498586))) (q (q (w 0x1ebc147855f00c6 0x7a2510c7b70cc6 0x18fc14082ab0412 0x1ac42758467025e) (w 0x18c0db84470766 0x119c5eb8a2088cf 0x18c32b81b70f6e 0xa0c14784ed0abe)) (q (w 0x2a5c14744678cc6 0x17bc17a446788ce 0x27f43e046b18d1a 0x27f626487b786c2) (w 0xc243d3841907f2 0x2044108359102a 0xf1c1e688470d62 0x13d427d83bf073e)))) (q (q (q (w 0x1ac64a3890b0906 0x1ac43d3c1971109 0x2b4440f87710f92 0x2dda358c4831296) (w 0x65c41c4a218cfa 0x2edc1b84ad1833e 0x93412580c707c6 0x2dde040820b0486)) (q (w 0x2ddc5ebc1b717a1 0x18c1818657066a 0x2b445bbc28f0ac2 0x2dda568c18b08ce) (w 0x2dde233828f0342 0x1e945f3cb2f1121 0x1e961fb87c9103e 0x2fa636182d31635))) (q (q (w 0x1d9441286890cce 0x1f443d58be697d7 0x1e9427a84b517d6 0x1e961fb848303b2) (w 0x2cbc27d83cd1071 0xfdc24187ab0f9e 0x288c25a8be88f9f 0x1d9441286890cce)) (q (w 0x2ddc3d287cf0fa2 0x158419381d915a2 0x1b2c35883f70906 0xa3c3d784670d46) (w 0x10f2233c6570abe 0x269446b455f964e 0x7a40ff820b0496 0x6dc1558b5b0cc6))))) (q (q (q (q (w 0xa3c27680630cae 0x82e378833908ce 0xb42233c19710f9 0x2f5a166c2cd0406) (w 0x235a168c28f00c6 0x2cac46846b19416 0x1ac424181d90552 0xa3c10582d103c6)) (q (w 0x2d0447587af0cae 0x82c168824b03c6 0x2f42105c5610cae 0x6dc54b8b410496) (w 0x92c5a0428f80c6 0x92e03181b703d2 0xa8a168ca170511 0x1ae2358c2f314b2))) (q (q (w 0x158432b8b3f09b6 0x25045b188f48de3 0x1ae425a86f110ca 0xa9c19381d9167e) (w 0x195c2b0820b0496 0x1bc655f86868497 0x158432b8b370495 0xfdc5d889048497)) (q (w 0x282c332893f0c8e 0xc9c32b833912a2 0xa3c12581d910ea 0x143a125c6570ac2) (w 0x3c444b428f89aa 0x20ac3a882890f4b 0x254409382a10eba 0x1d7613981d90672)))) (q (q (q (w 0x1ebe29f838f0a75 0x1f3e14480fd112d 0x1d744d2ca9710e9 0x1d744cc89048ebb) (w 0x3cc0c78baa8ebb 0x2a5e5a784189333 0x221a55fc07b06b1 0x2c9e1058ad181e2)) (q (w 0xbd2595cbbb05e9 0x2c9c55e4b37831e 0x1d7436681d904e6 0xa9c47a4abd8496) (w 0x82c46d8127157a 0x2af6125875d0d9a 0x2af4593caa510c9 0x92c3ae86cd0416))) (q (q (w 0x2b1e2488ac6957b 0x1d743668abd1281 0x1132125c20b0496 0xce4125475d89ce) (w 0x1d54561868c8497 0x2af624886e68eab 0x1f84145861f0a61 0x20843bd88150eb6)) (q (w 0x2d3c344475b904e 0xe2c3064b4193ae 0x2aa42fa4b778c26 0x154430b86ac9553) (w 0x10f430e85508d5b 0x3cc24889d69777 0x2f5e2da86a497a3 0x20ba5f3c4910835))))))) (q (q (q (q (q (q (w 0x147c2b44be9902a 0x2b0c3f04beb8cae 0x2fb626884489587 0x2fbe20384cb0891) (w 0x106a5f8c409089d 0x1af24fbc99f13ee 0x2e1c3444bf389b6 0x2e1e07986690922)) (q (w 0x17725fac4b10a19 0x18742aa4bf7876a 0x2fee30b855097f3 0x12945fec3df0a2d) (w 0x107c5a7868a97ff 0x1f82600c30b0b26 0x2a1c29747e1902a 0x2fa65f487ec950f))) (q (q (w 0x273e47788fd139d 0x1a1a3f7c8050fdd 0x16cc35c4c038b12 0x301e542841e980b) (w 0x10f23f1c8050fc5 0x166434c4bf997f2 0x302e02c85689813 0x1a9a606c1110859)) (q (w 0x18d435d4c0f905a 0x304e32d85689823 0x25a60ac3eb0c25 0x1bb40034c17872e) (w 0x306632d85648ddb 0x112a60dc4cb0895 0x197c2b44c1d89a6 0xe601c80c8983f)))) (q (q (q (w 0x1852610c4910d11 0x2a343554c2387d6 0x309e28d8552984b 0x2762614c33d06ad) (w 0x1dec3bc4c2b89a6 0x30b604f83bc8ef3 0x2e1a617c3eb06ad 0x2408b4b8787ee)) (q (w 0x2fa435541178022 0x1fb640a87ec9863 0x14e2619c4a30855 0x144261ac59b062a) (w 0x3f45f34c37896a 0x30ee28f85629873 0xbc24fbc3f713ed 0x1a32178c58915d2))) (q (q (w 0x267237ac7ab0dea 0x173c59847ab95b6 0x1af256dc6c10d7a 0x186c333829f05a6) (w 0xd84587877e987b 0x16242c78b0f8622 0x84417186bc987f 0x18b43604c419662)) (q (w 0xeec05346bf8d7e 0xa060dc8280814f 0x177a340c5850d01 0x16042ec45df8b02) (w 0xd1e18183468bb3 0x14822edc5810bb5 0xc142064521860e 0xc961808324881b))))) (q (q (q (q (w 0x7aa0f4c1b703d1 0x16042ee41eb836e 0x16ae2bf85aa8bbb 0x16ba2d6c57f0b59) (w 0x15fc2d845af8afe 0x74e0da81d28b63 0x7520e8c1b503a1 0x6d40eb41d5836a)) (q (w 0x1b060db89ec83af 0x282a4f6c5811555 0xb045cc4aab8cb2 0x2e662c08bf68583) (w 0x7822cbc5770b2d 0xbe418841e1835e 0xcbe17d832e8623 0xc3a198c2fb0661))) (q (q (w 0x15e42e2430f85f2 0x170e2bc85c28b8b 0x70a28ec57b0a39 0x4ec22841c3835a) (w 0x2bce3278af288a3 0x2f625cfc649173d 0x194c6064bd98c9e 0x2ac61808ab097ef)) (q (w 0x2af25a6c2051699 0x12346004abd81fa 0x2b8e1b78ae29803 0x1502606c577187d) (w 0x1bac0034541835a 0x1b8e37180068dd7 0x7f2003c6e9000d 0x1d140fe46e98e86)))) (q (q (q (w 0x1d0e3b482b683fb 0xd8215bc76b056d 0x1e441b047458f1e 0x1dae3ca83608ed3) (w 0xd823c7c79706c1 0x1f5c28e43618f32 0x1e563ed851c8f23 0x14723cbc7d50a39)) (q (w 0x202c311451d8fb2 0x1f5640686228f33 0x188a3ebc8110c45 0x20ac3a14623901e) (w 0xade40f82b68e87 0x1c2a3ccc81f0f31 0x20543ea470b900a 0x1c863e887208fab))) (q (q (w 0x1ba2398c77b0e61 0x205c3a246e9902e 0x1b8e40c86e28e8b 0x1da20fec81903f9) (w 0x20643cb47699032 0x1bfe40986fe8ef7 0x1cf239ac8130e69 0x204c3bf473d9026)) (q (w 0x1e2640987888eff 0x1e023c8c8130f21 0x1fec00347818ff6 0x1dae3fd876a800f) (w 0x1c42382c7c50e09 0x1f1439347118f8a 0x1e0e3e287828e4f 0x1e7a3c5c7c50f15)))))) (q (q (q (q (q (w 0x1f143df47978f8a 0x1efe3e287c28f3f 0x1e3a375c7c50dd5 0x1db4384478f8f8a) (w 0x1ce63b687388e13 0x1d02394c76d0e51 0x1db438047418eda 0x1c4e3b687128e03)) (q (w 0x6a383c76d0e0d 0xc1400d436986d2 0xc06180801a860b 0x6a3b6c8a10035) (w 0xc0c00d42f785ee 0xc1e183801a8607 0x6a1b2c3650035 0x235400d436f86de))) (q (q (w 0x1f1648a801a8f87 0x6a3e8c9090035 0x24ac00d47d9924e 0x1fee48f801a8fb7) (w 0x6a402c90d0035 0x217c00d480b9232 0x203e488801a901b 0x6a408c8ef0035)) (q (w 0x220400d48139086 0x6600c83708037 0xdc240ac8a506e1 0x541b8400f801e) (w 0xdc645f8814802b 0xb02290c1bb0a41 0x6ac3b642c18372 0xbde45182f68357)))) (q (q (q (w 0x1e52183c1bb060d 0x6cc28e476d8366 0x1dee0d9877a8a3b 0x1f0a3c8c1b30f21) (w 0x22d43e247959136 0x1f1645487d08f87 0x1f6a3e8c8cb0fb1 0x230c3fd47d9919e)) (q (w 0x1fee45688048fb7 0x2032402c8b91015 0x22c4407480b90ae 0x203e44f8810901b) (w 0x6a408c83b1025 0x18b4571401b90f2 0x205617c8c0c9027 0x10a4202831b0609))) (q (q (w 0x205e32584a30856 0x206613b82751605 0xfac40fc31906b1 0x5400c89229057) (w 0x1dc241dc981001e 0x3f424882f5103a 0x217e3b3829e9087 0x8bc34d4881906a)) (q (w 0x18dc452c5ad1143 0x192c2158429071e 0x1e52218c4a30862 0x23e245fc109021e) (w 0x1a5a46ac8ff0b6a 0xf6428648a5914a 0x109c1c788a491df 0x128c32589d50cea))))) (q (q (q (q (w 0x2436184852e9213 0x14c2488c9cd133d 0x245630b87570fc6 0xc3a48cca8f050d) (w 0xfe4580491f8efa 0x2e8c21043fb87f6 0x286454f8288924f 0x2e0c373492b9502)) (q (w 0x2b8e33a86bc8dcf 0x2a62580c11f0dc9 0xf1c1b04a998972 0x162c2f94b038782) (w 0x2a6450184f49707 0xa7a606c4750972 0x310e08f8c3f84f6 0x11d4622c4b909e9))) (q (q (w 0x312632e8ae2988f 0x28644ee89a30835 0x312e27a87c90f8e 0xa7a626c4dd1075) (w 0x1c3874c4f8c42 0x311623c8c448e1f 0xbda628c4e70891 0xd42629c10b0226)) (q (w 0xe4c34d4c55866e 0x316619989ac98af 0x29e262dc4a71475 0x10ac22480d10226) (w 0x20ec24f84dd08e2 0x231c3268c5918b6 0x317632e86750802 0x317e27284df1075)))) (q (q (q (w 0x3943754c61889a 0x146c2da855098c7 0x319e29685fa98cb 0x1f62634c11d0899) (w 0x31ae4c4800f002a 0x13ea636c0790191 0x14c44594c6f878e 0x2c02638c1ad0366)) (q (w 0xce44454b018246 0x6c463482a098e7 0x291a634c401035e 0x27744e54a478276) (w 0x1f4c3e387671397 0x24942c4852e98eb 0x31de17c82ff1226 0x260a63cc48309f5))) (q (q (w 0x31ee2bb857d0d0e 0x1a1263ec6691805 0x17bc27d4c7f8afa 0x2a2609d8a889903) (w 0x1a22641c4e50895 0x194c4f34c858cda 0x4e409d892293cf 0x8dc11c86a6990f)) (q (w 0xbf417c84189913 0xf443a2879a9917 0x197c19c84488f37 0xc3c3768784991b) (w 0x2bea3c2c2f90056 0x15dc63f4c8f8d8e 0x416387810498ff 0x309a387c04f0aa9))))))))) (q (q (q (q (q (q (q (q (w 0xfea613c239046a 0x322c20d84210616 0xe8c1d385509923 0x1c3e026870e9927) (w 0x307a64ac4e71329 0x171c3094c1f8672 0x326628d852e992f 0x1ef407480e50931)) (q (w 0x12663c9876b0dca 0x14ba64dc4010855 0x105c3c24c9d8c3e 0x327e1c1852e8f0b) (w 0x171c650c3390ac5 0x32962c386969947 0xc025c4cb890d0d 0x543e14ca78082))) (q (q (w 0x1a32654c00f0032 0x171c36e4cab8432 0x28ba656c6bd0d86 0x1c840a24caf8802) (w 0x329e0da8ca69963 0x32ce19384b50895 0x23c1e887070f41 0x19c4353470786f6)) (q (w 0x32de5f28906996b 0x32e6216838d095d 0x193416485a11485 0x32ee36389fe8b43) (w 0x641814cbd8c9a 0x1e3c3fb8596997f 0x1fde3fe85c28b2f 0x1682660c5c70ac9)))) (q (q (q (w 0x543fd4cc38d8e 0x33164a48019001e 0x1b0a663c48b1125 0xc4c1a84cc98c6a) (w 0x137402a883b07c2 0x197462c8449089e 0x1062665c33b0802 0x1dcc1774ccd87f2)) (q (w 0x2ee40a54ccf8e3a 0x321c62f844a9773 0x272e4d889ca99a3 0x14ba669c6771075) (w 0xdd43428ac39586 0x10046464cd58b26 0x3240b980c2991b 0x335e19c835682e7))) (q (q (w 0x33661ea83e11075 0x2cca66dc36b095d 0xe7c27a4aeb95d6 0x2bec1288c4099bb) (w 0x2c2a2d0c5a11892 0x546534cdf8cd2 0x1ae431a856499c3 0x158a671c6cb0b8e)) (q (w 0x171c10586b90c6a 0x1fc2671c6cb19c6 0xb9456d4ce58ece 0x2d0e2458b4299cf) (w 0xa8a5accb5905dd 0x1e4a4d9c1491366 0x312a25cc4bf0972 0x31aa674c48501e6))))) (q (q (q (q (w 0x24fa635c9890032 0x1b2c5554ceb89ce 0x33be41a86aa99db 0x24a2515ca2b09e9) (w 0x1c840a14cf189ce 0x33d63628a4299e7 0x13ea67bc48309e9 0x122c27a4cf98792)) (q (w 0x114c31c856899f7 0xccc19d8cbe99fb 0x6400a87da997f 0x26c414f4cff92fa) (w 0x15aa681c76f1a03 0x341619c8c8d0d6a 0x17e2683c10b0605 0x10044f34d099606))) (q (q (w 0x343618b83589a17 0x19ac3424d0f87c6 0x344e1848aee9a23 0x34562c88ae905e9) (w 0x345e19984e50891 0xd5268cc07106ad 0x13ea68dca7f064a 0x2cb41b84d1d8fa6)) (q (w 0x2cb618383030372 0x7a24e5c2db1395 0x347e2b48563049e 0x343a5cec71d1739) (w 0xfbc1ab4d0f80f2 0x286c2104d2180e2 0xd5c53f83f29a47 0x349e2c185209a4b)))) (q (q (q (w 0x34a61ab8035069d 0x2952695c325069d 0xa8a52ac2db1396 0x42c2164d2d9362) (w 0x34c650d841a9a5f 0x9442ed4d3389ea 0x31266248afb1a6b 0x13d269bcc5719e9)) (q (w 0x1541a84d399452 0xc5c1f183509a77 0x118c3404d3d80f2 0x34fe20483048d03) (w 0x280e27a8a030d49 0x27526a0c5cd16ad 0x1aea6a1c59f094e 0x19926a2c5cf05ca))) (q (q (w 0x17726a3c6550d96 0x3cc5f34d49875e 0x14a629484189a97 0x1b0a613cc2705e5) (w 0x324c27c4d4d89ce 0xcbe028832e9927 0x28642c9830b1341 0x337427d49a19372)) (q (w 0x353e03381fa99bb 0x354616c81dd0539 0x2c046a9c1df0541 0x35563a487470dd6) (w 0xe861d0839d0aa1 0xbc0624c939926 0x96c17a4d57818e 0x356e26e84489ab3)))))) (q (q (q (q (q (w 0x1082651c65d1945 0x15926aec30d01ee 0x1a8c2b18d5f8496 0x3c1814d618caa) (w 0x10b4250849b019e 0x12b26b1c061084e 0x74a259c4b306ce 0xbc04b41d38632)) (q (w 0x2eb2017c0c5018e 0x124443d4bad832e 0x359e1e985149acb 0x1e644164d6989b2) (w 0x35b64dc8c029ad7 0xe5404b4d6f905a 0x3040638223006e 0xe561d98346806f))) (q (q (w 0x2aa26b8c6450859 0x2a4a554c5890cd2 0x1b5434b4a9389fe 0x35d62cc86969ae7) (w 0x35de3da88030be5 0x1a9a6bcc4730a21 0x5826bdcb251066 0x4d451b4d7d8576)) (q (w 0x302e02b8c0a9aff 0x10ea6c0c0fd10f5 0x13da6c1c7c7135e 0x122c4744d859376) (w 0x10ea6c4c87b1b0f 0x2b0c3464d8b8c32 0x360c27a4ac38b12 0x19a4584882c9b07)))) (q (q (q (w 0x3636245899d1613 0x1e526c7c9af133d 0xf342fd4d9180b2 0x365603983049b27) (w 0x1f3612f83cd0f99 0x360a6cbc4b5148d 0x366e5858d998c32 0xc420e9c31b03a5)) (q (w 0x1a323bec6df0efa 0x82c2b24b35966a 0x147c29d420b8ac6 0x367e28f86f29b3b) (w 0x10a26d0c401089d 0x42c3ca41d383a6 0x31c41e4da38226 0x2c7658e84f49b4b))) (q (q (w 0x369e32b851f0415 0x36a621f8a150aa1 0x12aa50aca150aa9 0xce41a74dab86c6) (w 0x299653285f29b5b 0x2b8a6d7c401084d 0xc642134db18caa 0x26bc3f48bba9b67)) (q (w 0x363e6c787189777 0x10726dac4a30d39 0x15bc2984db7950e 0xff46c14db98a36) (w 0x36f623b84b71b77 0xbd24ddc9bb0d19 0xfac28a4dbf9956 0x115c22d841a9b83))))) (q (q (q (q (w 0x370e093843c88b7 0x18fa6e2c0f310fd 0xaac4694dc78a3e 0x372e13982889b93) (w 0x1d626e6c2db1251 0x63c5414cb19962 0x9cc42e887f01e2 0x11b4235844d023a)) (q (w 0x10aa6e7cdc90cb2 0x19146e8c427007e 0x375615388d29ba7 0x373e6e78dd791da) (w 0x2f7a493c9270289 0x64427d4dd9831e 0x377639181449bb7 0x5126efc4831915))) (q (q (w 0x6740a24de181e2 0x14443668dcc9bc7 0xfb40cc88409b9b 0x1dba6f2c18b0a1e) (w 0x2e9e12f82f3174e 0x1b5c1f6891d1082 0xbec6e685110a1e 0x11946f2812705fa)) (q (w 0x37145d54dcd88d6 0xbec2858a0b120e 0x371623584651bca 0x24a448e82db174d) (w 0x371428686cd0dae 0x379409382fd05f6 0x2e9e6e6846b08ca 0x37345d381a51081)))) (q (q (q (w 0x3cc2428420974f 0x10ac06882f69b8b 0x119423686451ba6 0x12f416d89cc9b9b) (w 0x49c36289291bcb 0x379e17d82fd1b86 0x37344838dc510fd 0x243c6e187b11432)) (q (w 0xbe417e82fb174e 0xaa44764ba79216 0x37ae6e4885c9bd3 0x1a9a5d3cdcf174e) (w 0x37be1768ded96d2 0x20243b8882d1036 0xbfc17e82730f32 0x2d4a6f8c2db0cd2))) (q (q (w 0x24a443f8485032e 0x37d60d185109be7 0x21fc2488a971665 0x370a54bc2f905fa) (w 0x21726fbc2fd05f6 0x243c3698df71bea 0x37d26fcc2fb1052 0x12f45d64df58da6)) (q (w 0x63c07989c0975b 0x2eb44878df510ba 0x1ee44d787230f8e 0x1194235887f1bf2) (w 0x241a54bca97124a 0x107254bca971b9a 0x21fc17c82fd01e6 0x322e2488c8a9b9b))))))) (q (q (q (q (q (q (w 0x2e9c32a8a971251 0xa2254bcdcf1216 0x173c35f4ba7950a 0x1afc12981869b9f) (w 0x37e61f5850c9beb 0x143a6fdc19710fd 0x20245704dfd87da 0x1b3c494866905b6)) (q (w 0xbf4287850d0316 0x21fa570c27305fe 0x2a5c4904c8b9916 0x37fe19a8562952f) (w 0x1ae2700c65b0ba6 0x276a701c65b0b8e 0x20245454e058802 0x2a2e17f82fd04e6))) (q (q (w 0x1afa703c65f1941 0x382e2e68e0989ae 0x383600c800f05ed 0x1b3c5514e0f87b2) (w 0x301e60382889c23 0x10620e4c1c911a5 0xc642164e139432 0x385e07e82889c2b)) (q (w 0x28ba70cc22b03a1 0xf947074a2f8cbe 0x386e26d86be9c1f 0x1afa70ec33906a9) (w 0x34aa70fc5cd09d2 0x1cd40e14d2b9a52 0x217e42f87b89c43 0x14f2711c51f15e5)))) (q (q (q (w 0x17c42a84e258632 0x3a713c91709f2 0xaec6208d3709d2 0x228c0b082030412) (w 0x1b1432a86411236 0x38ae17b8e298cea 0x49c58984bd1399 0x3402716c2fd05f6)) (q (w 0x378c476871904e6 0xc8c6b880e318a6 0x112408e833f0a42 0x3c5a484e5089a) (w 0x10046e884a702c2 0x246c716890b0cb2 0x24a416d82f70c82 0x35f434d4b499c56))) (q (q (w 0x1b4c2518dd30c6e 0x37aa680c2f70c82 0x2d26680890f1692 0x3f420f89fb05dd) (w 0x375c680c2f905fa 0x65c49482db1c57 0x38b643f8e29090a 0x1a82717c77905dd)) (q (w 0x10743d68e319702 0x38ce17c82fd01f2 0xbcc27c85e90d55 0x2c943bc87c71066) (w 0x20a425e87b9135e 0x38de33a8d449c6b 0x2d244838e2d05ed 0x38aa716ca971242))))) (q (q (q (q (w 0x14541ed88410326 0x38ae23984d905b6 0x3cc5d589e31215 0x62c0d1816f10ba) (w 0x1a6c252800f1c56 0x58471482c31252 0x243c3698d7d10fe 0xbec5a489071c5a)) (q (w 0x24843208a971236 0xf6c28a4b4985ee 0x38a65c087e69afb 0x38ae22683b3089d) (w 0x38aa716c6590899 0x6406b80df0cb2 0x28bc6934e399236 0x37431f869f0b4a))) (q (q (w 0x35c06f86590c82 0xb6c6808de881bb 0x21fc67a81971252 0x129c1c9890f120e) (w 0x190406e8473094a 0x13d450d8dc49a03 0x243c483887f033a 0xbe423984a5094e)) (q (w 0x340442e80dd14ea 0x35c06f86591c72 0x65c5a9892881bb 0xe4c487887f19ea) (w 0xbf417d8473094a 0x37cc4874a1b8c82 0x10ac36986c5120e 0x190417e82fb0d36)))) (q (q (q (w 0x6845674a1b9436 0x1b1427486bc94eb 0xb4c16d89290caa 0x283e32a8a0e959f) (w 0xbf417d8b531252 0x2d4e2398dfb0c82 0x64c42084d91af9 0x27e40b44cf58316)) (q (w 0x9cc07e89f98512 0x2f0442e82a911da 0x128c43f890719ea 0x11cc5a9890f0da6) (w 0x38d25a9c15705f6 0x243c48e89291bf6 0x1b4c36886c5120e 0xbec5a9869b0856))) (q (q (w 0x2b3c32080d101be 0x2d4e1398dd6959f 0x242c50d8acf0031 0x37c068891b01ba) (w 0x20243a8828881bb 0x2b3e36986649437 0x38bc41a4cf58c82 0x12d46bec6a91a03)) (q (w 0x37a616d890b1c5a 0x37a425e8af70d51 0xb6c67a890f1bf6 0x35c06f82fd05f6) (w 0x129c64d4af79252 0x199c33a8af69bd3 0x36c206ec0dd0c5a 0x11cc20f4af78d8a)))))) (q (q (q (q (q (w 0xbf407e8c069b63 0x19046f44c0785f2 0x1dc450c8dc49bd3 0x243c16d82ef1be7) (w 0x21fc0c78a3719e2 0x37a4483865905f2 0x113422783b30032 0x35c06f80d11236)) (q (w 0x266443f4de98cb2 0x1754713499985f6 0x2ef448e84b50b66 0x24a432a8e3715ee) (w 0xbbc17a82d305b6 0x1fbc17f82fb1bce 0x379e4d787c70f6a 0x23b26fdc6411865))) (q (q (w 0x378c0788de7160e 0x246c45187790e46 0xbf46e1818f024e 0x243c6e187b905f6) (w 0xbf417d887f1bf6 0x37a44858999120e 0x372442e80df01a2 0x248454b8b4901ba)) (q (w 0x9cc07889f881bb 0x27e61c6842c9333 0x19142008cb91935 0x27e64fc842a9693) (w 0x10a65cccb90855 0x37c182831b0392 0x19c32288a31972 0x22409387230292)))) (q (q (q (w 0x370c3dc873102d6 0x2d2448582fb05fa 0x55c4cc88ed18a6 0x243c0c889250916) (w 0x7ea0e4cdeb10fe 0x7640de899984aa 0x9cc5d8828705ea 0x5240338b810ef2)) (q (w 0xbf46e187b90e46 0x2d26476812705f6 0x3744908a970391 0x248432c8d168393) (w 0x2d4e5a988089763 0x379e3348ddf0f46 0x34a26f4c2ff05fa 0x389e0bc86c3075e))) (q (q (w 0x24a271acd0305dd 0x110c2228de91c4e 0x241c48780dd124a 0x18dc49086590392) (w 0x228c5d88409060a 0x111627189e08887 0x110c2228de71251 0x243c49082ff05fa)) (q (w 0x37449281c9120e 0x19a45a944439216 0x1e8c49282ff05fa 0x278606f89d8888b) (w 0xefc63b83210731 0x13ec2c385eb0112 0x24740cb868d02d6 0x80c1048c410d96))))) (q (q (q (q (w 0x228c43f84ad02c2 0x1cc424181571236 0x1f243d487e30f5a 0x377c54888251432) (w 0x80e4838925121e 0x278417b800f0cb2 0x80c00743219236 0x24a419080d705ee)) (q (w 0x242c32c891b088a 0x241c492890f1bbe 0x80c2228cf08407 0x2494483890f1bbe) (w 0xce453f42039216 0x2a5c22182028643 0x80e06e81c91242 0x26bc1cccdf71bd5))) (q (q (w 0x2494221cddf0f46 0x12b62d98550888b 0x72448384450405 0x72606e8921121e) (w 0x1af2101c91b1c1d 0x62161c2c3057e 0x14441c481611ad2 0x246c16181a31546)) (q (w 0x292a222c4db0d9a 0x242c21c8b251066 0xbf417d84b509aa 0x11cc1018ae093c3) (w 0x80e6f88a8b123a 0x2a8e33482a911da 0x2a8a101c6690405 0x11144f0c92913c2)))) (q (q (q (w 0x19544f04445924a 0x292a222c925088a 0x24a44f0c6691ad6 0xbfc17e84b509b6) (w 0x2a5c2224aa384e6 0x11160e480dd1242 0x375a570c1270881 0xbec5704b539546)) (q (w 0x13544854ae185fa 0x188c5928ae11763 0x19a417f82fd04e6 0x9cc3114d6b896a) (w 0x188e33482ff05fa 0x23b26f3cdd51241 0x2a5c5a98de70406 0x72406e89251242))) (q (q (w 0x134c0bc86bc81bb 0x281c6fb41799856 0x241c07c81791216 0x1994313862b0c8a) (w 0x111442e82f905fa 0x37449486cd0caa 0x301206ec9210392 0x1fa440485510cce)) (q (w 0x5e617f82fd05f6 0x24846ea80dd11d9 0x7260d2851481bb 0x80e22480610899) (w 0x21721a0c3410895 0x196433244459c66 0x11161558444940f 0x111454bc2a711d9)))))))) (q (q (q (q (q (q (q (w 0x1964200820296a7 0x241c5a988d2980b 0x27846784b53980a 0x12d417f82fd04e6) (w 0x33c65a988d3152e 0x16d416d8c310aa1 0x1b44362891d1252 0xbfc17d86651863)) (q (w 0xd526f3c6410cb2 0x241c19d831900ea 0xab42b784451226 0x196433286d1123a) (w 0x12d46f388ed0c82 0xbec6184de7827e 0x37546f34c3185fe 0x2d4c67889251bd6))) (q (q (w 0xeb400a4b5381ba 0x234c03a835714fe 0x33c61a2891b08d6 0x379e32c86390405) (w 0x379c2b481e511a5 0x101c00a4cf199e2 0x29fc227844b075a 0x15c02f865906ae)) (q (w 0x37a609d84529bcf 0x383e32c86d70cc9 0x33c2713c5990a75 0x3745a98917068a) (w 0x17c2274b538cb2 0xb0c008816099e3 0x1442161c6570d9a 0x11bc23286bd02e2)))) (q (q (q (w 0x37436686570586 0xa9c5a440dd89b6 0x372442e819d11a6 0x243c5a9890b0587) (w 0x162437a40dd81ba 0x241c4898ddf0906 0x190449286450c86 0x27340938dea88df)) (q (w 0xbec58984bd05b6 0x35241ab4b4985fa 0x24746f88dd69c67 0x1b4c36b8e37924a) (w 0x38e64948b49121e 0x19143218c0b1a35 0x2419e86650c52 0x2a446454e3b8cae))) (q (q (w 0x23b448389250c46 0x199432386450c82 0x242c06e89291c72 0x14ea06ec65716a6) (w 0x18c433242938526 0x1ae469a86bc8c47 0x24a271cc6551917 0x1b3436986d71c6e)) (q (w 0x1d945928df69c6f 0xaac42e8127053e 0x23b413982db11a6 0x38f65a9890b1baa) (w 0x38e271fcd691c71 0x5c46b4851507d6 0x136c332862717e6 0x38dc71e89290caa))))) (q (q (q (q (w 0x241a06ec0dd121e 0x5c66a386450886 0x24a2221c3190a71 0x190433286551692) (w 0x38f625e8a4a9693 0x372720c0e30511 0x3765a9890b0586 0x316a5a9c64f1c29)) (q (w 0x38562008c5b8c96 0x390e23684650855 0x2482722c4e5148d 0xcf41aa40dd81ba) (w 0x35d63248d749c8f 0xcf428f81e51825 0x392613987989827 0x291a725c18f05dd))) (q (q (w 0x11ac5534e4d89aa 0x2a9e6e6890688d7 0x14326e6c3190851 0x547064e4f89a6) (w 0x9143084e0d9236 0xd0609b83409ca3 0x11c2729c2310b5d 0x10145a94e55893a)) (q (w 0x396628f853e9caf 0x302272dc4cb1535 0x2e9c20e4c098c92 0x133433d8470974f) (w 0x397e2678e0c9cbb 0x19a45454e6189b2 0x11cc603887e9cc7 0xaa447682731ccb)))) (q (q (q (w 0x145a733c4a1120e 0x37c448e4e698346 0x1b4c36b8929124a 0x23b47348e6b8d9a) (w 0x217a733ce670552 0x2ec41398ae1024e 0x217426d892905b6 0x399c252850d096a)) (q (w 0x2a9a5d8c9211cd6 0x1ec43328a190c8a 0x1954269890b15c2 0x39ac25a8d6b1252) (w 0x241a553c9251242 0x35ae2508ae19cca 0x2ec46b58aa70a19 0x399c42e82731cd6))) (q (q (w 0x2a9e4908dd71242 0x9cc5d8c2db053d 0x23b46ebc1271ad7 0x234c15582a710ba) (w 0x195432c89291216 0x24a455181789ccf 0x399c17d856f18ca 0x5e613989b10fd2)) (q (w 0x174c7068e651cb9 0x19a44044aa39ac2 0x5e448b8aa31252 0x241c492891304e6) (w 0x1914320864311da 0x1994314862b0c8e 0xbfc17e89b11cce 0x5e6553892101ba)))))) (q (q (q (q (q (w 0x9cc5518df11251 0x19044768907124a 0x18a431586470c8a 0x248406e86570cca) (w 0x31dc2b789129547 0x399a63bc6410c86 0xbf433487d70ece 0xe6272ec27305fe)) (q (w 0x242c7338765164a 0x31dc1ccc6650cb2 0x1f745538aa3122e 0x7220bcc92102f2) (w 0x398c49441c989b6 0x128c6a389251547 0x241a63bc4730c8a 0x248443f8c77180e))) (q (q (w 0x3754476827308e6 0x5e448e8e610a1a 0x16ba0bcc921154e 0x38dc0bc4aa7845e) (w 0x2b8423841799242 0x1994313862b0c8a 0x37415388ed04e6 0x2b864698921099e)) (q (w 0x24845708e6b152d 0xf4c7064a9791a6 0x249254bc179152e 0x383472e8471093a) (w 0x37415383d311da 0x18c431688d302f2 0x248454b86551252 0x2a5c1d68e5e952f)))) (q (q (q (w 0x5e60bc83df02f2 0x2a5e0bc8b75121d 0x2b8632089251bd6 0x5e4487846f0731) (w 0x5e4161890e8733 0x38c2398be08587 0x100418c8b53084e 0x21740ce8a97120e)) (q (w 0x5e448788d30556 0xe6433182c31216 0xe4c26e8e0c88df 0xa5c629853d0406) (w 0xc6462c8b53084e 0x287c6ef4be18802 0x6745f089070906 0x287e32c82a910ba))) (q (q (w 0x243c50f846f11d9 0xb0c48586db0cc6 0xe642f081790d06 0x2cd4245887e88df) (w 0x372442e819d0b12 0x5e4487846f1226 0x18fc06c8cb688df 0x148417b881309ba)) (q (w 0xc6418d833b1c1a 0xd641ab8c590626 0xab448380830802 0x246c451813f152e) (w 0xf3442083bf0cb2 0xb0c48586db0cc6 0x5e4341890f08de 0x375447683990bc2))))) (q (q (q (q (w 0x20c46942f79bd6 0x210417b833906ae 0x243c23783bf079a 0xbde161890b02f2) (w 0x17a4237c76719dd 0x31d452a829f09f2 0x323451784b5023a 0x9cc22289070802)) (q (w 0x6746ea88ed055a 0xb6c0bc890f027e 0x242c1cc86c51252 0x148617b89250586) (w 0x15a2409c409145d 0xce432c8d1f1bce 0x14862908dea9083 0x30c463a85f109f1))) (q (q (w 0x113c25a811d14ae 0x6742da82db0892 0x5e448782ab10ba 0x23b422289070802) (w 0x245c4698659054e 0xe6436289290a42 0xb0c48582f7124a 0x244c2b78c30943f)) (q (w 0x109c2388319096a 0xccc7068677093e 0x241c70a8401143e 0x234c15388ed088a) (w 0x242c06e8521122e 0xbdc49286410586 0x281435540dd8732 0xbde28f88408587)))) (q (q (q (w 0x249433484831515 0x19946a386d11252 0x37448e8179121e 0x11163658aa28733) (w 0x23b432c8ae10731 0x390464d43999baa 0x11143eb84731702 0x1b4449489250cd2)) (q (w 0x241c3228aab1a8e 0x375447682730732 0x37448e82ff05fa 0xbf425e89e08733) (w 0x9cc0bc890f05fe 0x11140b88928888b 0x37448e8179121e 0x2172222c3991216))) (q (q (w 0x20bc3d98df70552 0x5c449484bd1496 0x5e4487844511da 0xe6448580dd123a) (w 0x5e45a4890e82e3 0x247436883991216 0x3760b8892501ba 0x24820b8c6c70b41)) (q (w 0xc641a740dd81ba 0xe6619983d502f3 0x1832222c1bd0a79 0xcd41ab45218ba2) (w 0x21760cb82ee8b43 0x36ba483c3ad06a1 0x137c22649138632 0x101c2264917880e))))))) (q (q (q (q (q (q (w 0x278631c8538923b 0x18e429f8e190a71 0xfac1ac4a058c56 0x2a2e0848e56943f) (w 0x2a5e29784731949 0xc92551c08506b1 0x2b861a78d29071e 0x35025a4c0f91381)) (q (w 0x2f86367836307b2 0x1f12603c9d10541 0x24dc00a800f0032 0x11341a28d3e9863) (w 0x2942629c65f0896 0x2bfa528c3450136 0x19a45728add09e2 0x9242ee4c7785b6))) (q (q (w 0xed402c8346994b 0x158a65bc34f06b2 0x115c1b04cef8cb6 0x197c65743838706) (w 0x171c32d856a995f 0xb7c1708a709a7f 0x350602081d085c3 0x18d429d86f3044e)) (q (w 0x1b442cc8a690d2e 0x30b61eb8c2c9b93 0x375607680ff0dd9 0x202a5c6c4831719) (w 0x21b400780150032 0x101408586ee9bbf 0x2dce0678b728ddf 0x379e24e84071cb5)))) (q (q (q (w 0x2fca15fc2bf02c1 0x37ae31b86310d92 0x37de1e983df0029 0x26c409389d1053d) (w 0xae41084e0d935e 0x8be34d8697045e 0x33fa71bc0f11121 0xa0267fc97d001e)) (q (w 0xa22148c0d30522 0x193c48948199032 0x19742038d5a9227 0xafe15f81809ab7) (w 0x7ea565c6691595 0x390603b81c504ca 0x1d1a51dc4a11475 0x8743464e5b9c42))) (q (q (w 0x94c1dd85da9cbb 0x2a0472e82869cbf 0xe741984e5d9372 0xb6c25e8ab49cc3) (w 0x399615388989cc7 0x399e0d681b1050d 0x22625a2c89d168a 0x34e43ac4e698556)) (q (w 0x1aa269cce670906 0x2c2a735c7d5105e 0x33c0d54e6d8916 0x333e66781449cdf) (w 0x31a738c66b1011 0x10ea739c3f1034e 0x147c6514a399472 0x5400c81aa9947))))) (q (q (q (q (w 0x49c15041ab801e 0x39de2008b529ceb 0x294273cc63915e5 0x147c6504a5180de) (w 0xb6c57e86a69943 0x137c27281aa9cf7 0x122c27d41ab9176 0x275e24189d69177)) (q (w 0x31c2732ce651189 0x2272638c8b30b12 0x2a040d68e65050e 0x6bc73a4e7d8362) (w 0x39d673e875f0362 0x39d442a8e691189 0x39f61c583589ceb 0x358273fc38b0a71))) (q (q (w 0x206c6014e818b8e 0x233446086691012 0x6cc0d886cd0dae 0x31be2408c6e9d07) (w 0xc2419383bf069d 0x39a673488549d0b 0x2e5e732889d172e 0x145a743c08502a9)) (q (w 0x19bc3cc4e89875a 0x3a361848d9e9d17 0x2d12747ca850835 0x34e44574b459cca) (w 0xb4c35e84b509a6 0x39d44558659168a 0x227432288a70c4e 0x34e632088c91cca)))) (q (q (q (w 0x30ac35e811d1785 0x22ac32c81af09a6 0x3a4631586271cea 0x34e40ce89db10a9) (w 0x1d444d88e91115e 0x22ac732889d1cce 0x34e6365862b1cea 0x2b566118ad50a2d)) (q (w 0x399c3a889b11651 0x3a4e732889d035e 0x2d1269ccd39119a 0x233416d8855033a) (w 0x383c6a382ab115e 0x39d44558d391132 0xc402a8e6e968b 0x39d44558355089e))) (q (q (w 0x26c42738c689a73 0x2b9414688cd0ea2 0x2d4c0718877031e 0x22740d681b1035e) (w 0x22ac20086591cca 0x34e46b841b19cea 0x39d445584010cb2 0x21dc18981aa90ef)) (q (w 0x15bc45b8339191a 0x2d1446081b11166 0x31c20d5ce751156 0x399c3ab87e30362) (w 0x3a4c46686c51192 0x2304732889d1556 0x6ac73a88ab168a 0x120c37341ab9cd2)))))) (q (q (q (q (q (w 0x1b1436688c9115e 0x215459480f9119a 0x22740d786650556 0x39d445586591cca) (w 0x3a420d7c1ab114e 0x19a445788cd1d06 0x14d434384830822 0x22cc46485890d1a)) (q (w 0x6b40d786430c82 0x229c5a288c10366 0x1f8c3a889b10356 0x22645c088270eae) (w 0x6ac5cb88a6835b 0x4c440941ab835a 0x18541d785de835b 0x10044f241af8c1a))) (q (q (w 0x167c1f286148363 0x6ae0d588c48367 0x1046200864b1865 0x1472409cbe917ad) (w 0xbfc3c8451d85fe 0x1db617f876c8f23 0x394a17fc2ff0ef5 0x191464d4397872e)) (q (w 0x21562008e2c8ef7 0x82a43bc65b19c5 0x193c6d9420b8cae 0x227632c8a369133) (w 0xe0a453c13b14a1 0x15bc63243838aee 0x22be24689a09157 0x2f82459c6751a6d)))) (q (q (q (w 0x1b24484436d86da 0x23060cb8b42916f 0x3122462c37719a9 0x197c68248c98cba) (w 0x24263218dc8919b 0x34524d0c36319b5 0x196c6564a3784ba 0x2d0e0c88ce894a3)) (q (w 0x9b613681ff04dd 0x46608c800b0235 0x46e2b3862f0ad5 0x5c2137c6c51165) (w 0xfc68d41718cba 0x20c426456786aa 0x1d4491456b91ce 0x33c5f848b391ce))) (q (q (w 0x11d42408360968b 0x6ac0778c62972f 0x2fc600c8ce097c3 0x1df2619c1c10515) (w 0x1b2457d477d8356 0x106c542828c9893 0x1a72631c69708e6 0x26bc603469d871e)) (q (w 0x38a42994c079362 0x363c0a24c658516 0x1a245a78be698d3 0x2cd25a7c61b0c42) (w 0x25946544c718b12 0x32b6090843a9953 0x131e3b487c1098d 0x10623e0c1131a0d))))) (q (q (q (q (w 0x1bb43be836108f6 0x9ec1504cd58356 0x2d7c20c4cdb8252 0x2d7e4dc8a19091a) (w 0x402670c23d0b89 0x4060d586df0e1a 0x1ace35986af0c7d 0x31da671cb111805)) (q (w 0x3a242884c7784e6 0x34163628afa99d3 0x120c2798a1d133d 0x4a40958100943b) (w 0x8f42fc4101824e 0x6646ac4d07846a 0x9cc68182ec9a2b 0x1340964d0385b6))) (q (q (w 0x112a096c29f053a 0x314a69bc05500b2 0x5c00584d50272 0xdfc2c68a709a73) (w 0xdfe0d585330a62 0x163632f833917dd 0x29c26acc78d0661 0x363e0d584c10986)) (q (w 0x36ce413877905d9 0x372645285a70d2d 0x10be3148639085d 0x38a627c837709e9) (w 0x1964504c6d11411 0x1b7e0d586de9c5b 0x1b8a003c1ab000d 0x6ac1fd46e38356)))) (q (q (q (w 0x1bb60d586ec87f7 0x1baa372c1ab0dc9 0x6ac3a446eb8356 0x1d2e0d5874a8e93) (w 0x1ba23a3c1ab0e8d 0x6ac0fe46e98356 0x32460d58c9083fb 0x1e12538c1ab14e1)) (q (w 0x6ac24c47858356 0x4160d581048933 0x3552580c1ab1601 0x6ac1704d558356) (w 0x20660d5881885c3 0x396a6eac1ab1ba9 0xc6c1aa41ab8356 0x1bac39f81e09ca7))) (q (q (w 0x399607c8b469cb7 0x399e11582210c1d 0x1bee03686df0df5 0x1aaa682c6551a09) (w 0x195c4bc4e698986 0x49c6344e6f8caa 0x2032741c0f31ceb 0x256400c800f002a)) (q (w 0x167c1f0860a9d13 0x3a4e37683609d23 0xc2c065804f073a 0x10e44cf84f30056) (w 0x1ecc514841b0832 0x20b441788331432 0x33ea027c4bd07ee 0x166430a4cfb832e)))))))))) (q (q (q (q (q (w 0xe3434e4e9587d6 0x3a5e1c483508d3b 0xc4c4fc8dd10062 0x3a6e07888829d33) (w 0x6dc5bf4e9d81f2 0x37c236816096ff 0x1d143dd849482c3 0xa240148540892b)) (q (w 0x8241654541850e 0xd142b447bb83fe 0x1e4a1a2c65f03ca 0x2eca74fc4bb096e) (w 0x26e4540849101fa 0xc6c08784289767 0x9cc093829e9d43 0x15fc32784429d47))) (q (q (w 0xc9c08d44438b06 0x1e4c3c483309d4b 0x3aa611e81e09d4f 0x2aa2755c6691385) (w 0x16445384aa98b6a 0x262432a86ba9d5b 0x3ac6078888e9d5f 0xa22221c443126d)) (q (w 0x49c21f4bc5978a 0x35663768d589d67 0x370a75ac1bd0a75 0x3a2275bc2a10c42) (w 0x350429c4eb98416 0x15fc1028d418a76 0x4a421d42058b06 0x3af602f81e89d77)))) (q (q (q (w 0xfe01f80d10605 0x12f40ce812714a9 0x12f46f2843e94ab 0x313e6278dc29d7f) (w 0x2622447c18f111d 0x161416982db1a9a 0x19744c44d4d8b02 0xbb26a6cd4d05b6)) (q (w 0x9cc7324ec1945a 0x2aa62b78aa89d87 0x2fe238ac6e30e29 0xbca5fcc32d0256) (w 0x11ec3424ec5833a 0x18c6784ec78cd6 0x3b2626a844899e3 0x2d52765c5b914e1))) (q (q (w 0x19922bfc5830afe 0xaac4714b558caa 0x2aee55d8ea29d9b 0x161416982db1d5d) (w 0x2aac4a44eaf8b02 0x3abc7328abb126e 0x23f413982ab10da 0xaac436888f054e)) (q (w 0x2204355488f91c6 0x49c16d8de513a2 0x25c42da8eaf897a 0x25f42c185810416) (w 0x21b436289890da2 0x223c36989591d9a 0x238e15388e29d9f 0x9c416d8eb1168d))))) (q (q (w 0x18fc766886d033a 0x161476789490802 0x262432086610b06 0x256447188fd0d8a) (w 0x23f2758c88f0da6 0x262416d88e31d86 0x3ac449b819d0d8a 0x1b4c4ac8ecd10da)) (q (w 0x32c2a04eb1911e 0x77c1398289053e 0x19a45948b671806 0x26e441a8b810ece) (w 0x3aae16d8eab105a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,80273342496796),(23,62871669684270893737582734),(27,66800826099900788803485832),(28,62870636617056572025143429),(31,7342691439533838475398),(39,63639366426696328461942222926344003650),(83,131401304367238),(110,67),(128,26296571781038489540403204),(130,207993875794555023565875363844),(139,116558434312327),(140,116560313385109),(141,130857387475110),(150,93702007797182399720390674),(176,14161494171),(179,240188175866838092727716053004),(184,631425893486019173394882666658),(185,7674638251220450508936),(188,125908377272518),(213,32040223829836485148057604),(214,127008022667411),(215,77380624486822979638263982),(216,1098996520873787525),(217,9445872508951267483824),(225,1315106069726666756),(228,1153061707440586897),(232,810742502202318980),(233,8117526753722108256404),(234,1026919682362613892),(235,1026919682631049348),(240,1324114368627269638),(244,95668787273862),(245,126455515504774),(254,1769972931565568044),(257,1108007568553951367),(258,1099007517064069288),(261,1121527164602957921),(279,5192923331761572821935160869372066),(293,1121523314164293758),(310,131953274978448),(311,9408979025203169960124),(320,102266662445202),(322,227796987340456418969676578828),(327,1013430876867526816),(328,12483715221),(329,9003074083391570157749),(347,15385134030717125541914),(351,67103426629303556386209934),(352,12081062043),(353,38387453493361538668937248),(358,16912982196),(359,1927609366165757972),(360,170977615298580),(368,314468809833471633322033012780),(371,9371945884229978734734),(376,37783101282031964128673824),(379,9187532518029124100264),(383,216060880781411),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246212),(392,1459221259950268420),(400,127008023093384),(402,1026937276964839556),(407,1468220762757849127),(408,1468229558850871302),(416,999917328669024391),(418,1040455773166313607),(419,1035945575865442438),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(447,3969686470582679748221268326546125840978395172),(449,15053034108739421585474),(458,1035950524204638342),(459,138554573168781),(460,1085493418707820751),(464,13208337187768711651407),(509,262468981064678267941168398340),(518,981902380739747986),(520,1139534415213011092),(532,120960574849172),(535,1022438075987951764),(536,77380587588826834210037908),(545,15772459092),(546,129757741613093),(549,122060220711062),(552,17114521735),(557,1531276106215890964),(563,98962556485665),(565,1153045214363123867),(567,1400689310483333182),(586,2150173130585465956269840052797468),(588,168797668150216573936684183442075429158916),(598,13208945174268498165830),(601,138553499295956),(604,119688342092277903713206338),(611,311992929976338370547801489474),(654,222108194734179),(656,9445818463005751771311),(660,102762716530385040918093906),(670,129757741613220),(672,762601289780493551067883257862),(687,1400667318371532822),(691,1026937276561793160),(693,16644120592),(703,136904970117284),(710,127008694296791),(715,2271899778577775274351287710793772),(720,127007553347720),(725,1135039063399366860),(726,1080994217999302828),(727,1135039063399170220),(728,1135037413527748780),(737,13503521126143398363182),(738,13503584176538181550126),(748,1144046262788341966),(749,1080995317645164718),(750,1144046262788145326),(751,1144045712428351662),(785,140754200461523),(831,74357940935341590908985522),(832,1144052860663341242),(839,1445708812874547232),(846,1153060606586691772),(848,169330495365145),(854,7748766872050519959116362566647870),(856,279249567726436374),(857,77682892848727232232439986),(863,1153061708313116862),(864,126456656355462),(879,1751936540138848260),(880,2150158270771006118218735340797956),(881,1769950938648330244),(882,1787965337157812228),(883,563000536660877332),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,959366236768223379),(888,4612235516959112183828),(889,1121526064957112516),(890,187475122028636),(891,11843318661460032880688),(892,29319919505397767626555414),(893,2435051291319650533380),(895,3252489),(896,3350793),(898,3318029),(899,33852911673054519103692804),(900,3350799),(901,3481873),(903,13208337187768711176199),(904,3318037),(905,3350805),(906,25994340200031293565616132),(910,3449113),(912,3514649),(913,3547417),(914,3219739),(915,3318043),(916,3350811),(917,136905774579798),(918,227806659927749071908561387532),(919,3514653),(920,3547421),(921,130857387319462),(922,3252517),(924,3350821),(926,3252519),(928,3350823),(929,15237560078127449128986),(930,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(937,154484940881940),(938,169882935984220),(941,115154169283443240294711316),(942,1148553159339819158),(944,3449143),(947,3547447),(948,14499618272979467206722),(949,14794766178158820032578),(950,224307217989731),(956,3547457),(957,1121517267924459668),(958,30225949706249592599789572),(959,3252549),(960,3285317),(961,3318085),(962,3431436709216217350150),(964,3252551),(965,3318087),(967,14942340130748496445506),(968,218259904036963),(969,14610298737421724516418),(970,92368775725188),(971,3318097),(972,1878068121400131634),(973,277330608654923736974124138512),(975,3318109),(978,1143983578141630485),(979,117654254436385),(981,4686036011753105244222),(983,1099004218328064164),(985,3449175),(987,12950091770787864870978),(989,12685050031),(991,3318111),(992,7859209291242790887558),(993,1026900988382969956),(994,954843394345042004),(998,34156139369260889183354897),(999,11364338332985373138994),(1000,1134987379439861884),(1002,1896082519909613618),(1003,1945622115810689074),(1004,1143994578694602878),(1005,1080944183911415920),(1007,3416421),(1008,3449189),(1009,3481957),(1012,3383655),(1014,3449191),(1015,3481959),(1019,15053047628335000698926),(1020,2271904730338006202848682145497134),(1021,963850593599782998),(1025,3481969),(1026,1035908187637710950),(1028,1860053722890649650),(1029,684627416702812184),(1030,1008886589873487968),(1031,810728206269186100),(1032,657604719426961424),(1033,13245334269153927553118),(1034,37783101318059662709923844),(1035,9335065928322052685958),(1036,6247244621162274576897000062631940),(1038,1878069770264682516),(1039,125908377272456),(1044,12618144956902162473030),(1045,1085493419378909320),(1053,136354073264332),(1056,9187532518028922773672),(1057,4612068853535994019869),(1066,1121518367436087446),(1070,175928370511901),(1071,188570405322774),(1083,9408961006405741690977),(1088,210560637878294),(1095,17181909227),(1100,125908847075538),(1102,1121520016703504534),(1104,77380587633871627382128813),(1106,633901773896676373164203933900),(1107,1040449722765156487),(1109,13208440776058035019846),(1111,1878069770868924493),(1113,136349240860804),(1115,77078356133923176916361426),(1117,12987070831176628568093),(1119,959359089875525766),(1120,563017030140674077),(1122,37783433336941040001228877),(1124,633902378470248625024578281678),(1126,9482774998799712166054),(1130,8855473082259450224692),(1137,16712032437),(1143,9445818456959444811983),(1155,1004416529646256264),(1156,76473745654667421699965096),(1158,13134969048988400787554),(1160,4685896380921659506710),(1161,125908847091925),(1162,11400641839687277518884),(1163,135254628819094),(1164,238718271262851104),(1166,1108007568822427798),(1167,1747442840008957956),(1169,136349240836228),(1171,27808430103891370167156756),(1173,1878047778421514260),(1227,12618036870511105556559),(1228,761199607497687089),(1229,2892057),(1230,1720444885033271358),(1231,1540282755446382614),(1232,138553499295951),(1233,1720444882952806462),(1234,139654687866904),(1235,13171484234767120597040),(1236,1265563178176659478),(1237,28412966809682178847457288),(1238,1148536116574019782),(1239,3383639),(1240,3383607),(1241,2287567419519688425480),(1242,2287634973514098982932),(1243,3136225744846726570006),(1244,3416445),(1245,194072191795292),(1246,37783433354953239219109968),(1247,37783433354953239219109920),(1248,1261055726567235604),(1249,14093884496544566927422),(1250,1153061708313116883),(1251,1544752266052026376),(1252,1265563178176757782),(1253,227057674731542),(1254,1544804497485185046),(1255,1013432525396541492),(1256,1540282755446104086),(1257,1148557009912430812),(1258,9445881522748330311893),(1259,12544348973408069525524),(1260,1148539965200285846),(1261,140202162667673),(1262,3383679),(1263,3137917),(1264,1099008066820137156),(1265,123709488226454),(1266,1098995421160833157),(1267,117112082702469),(1268,1387137825643929625),(1269,1387154318519672857),(1270,1144045712428294318),(1271,8707854093673433104436),(1272,13208364209916567396422),(1273,3416349),(1274,2892061),(1275,3468402264857574031380),(1276,1098995421161300116),(1277,2793793),(1278,311992929939422362203222278210),(1279,9445881522748867182780),(1280,2892087),(1281,38387896273767753061204000),(1282,8449559153044570308740),(1283,140754200461527),(1284,139104933036273),(1285,140754200477909),(1286,1482905),(1287,140204713124084),(1288,3121461),(1289,1445708813008764960),(1290,12654934865557425012774),(1291,2548021),(1292,3416405),(1293,4501446951832146821140),(1294,37782510954693660796125206),(1295,132506252247176),(1296,1148553160883421371),(1297,29319919527919614859722784),(1298,1589840494832894014),(1299,1108012517094514854),(1300,3514721),(1301,1445708813008863264),(1302,2629941),(1303,127008023134358),(1304,235303877951580),(1305,3449173),(1306,3136315825087020564500),(1307,563012082002665504),(1308,115465033918161135642271766),(1309,1099002018432434381),(1310,1720444885033402430),(1311,12080848948),(1312,1253428),(1313,9445881522748867313852),(1314,436900846270545952),(1315,14899929223),(1316,210015244730462),(1317,210015244755038),(1318,9445872500154973200592),(1319,1148541614467235975),(1320,631425591586668718407550746814),(1321,23018733600),(1322,572010484828864537),(1323,4685968442362444513312),(1324,2629943),(1325,1253404),(1326,120960574922900),(1327,1153054010859290784),(1328,1387155418031357977),(1329,756688860037677108),(1330,14130714927699797540944),(1331,136905640345652),(1332,9445872508951536042172),(1333,571984643688284192),(1334,16980549716),(1335,139104663273524),(1336,262470492037476332793191841836),(1337,16980549684),(1338,84122707067025),(1339,229251731570708),(1340,968383332164452484),(1341,1855536379099578400),(1342,14093884491596093440062),(1343,13758939272),(1344,3416373),(1345,1955580069388444942356),(1346,2793781),(1347,12581165904211053658180),(1348,135254360342663),(1349,125908376821907),(1350,3137857),(1351,20737032224),(1352,3514709),(1353,76473782561664169179316385),(1354,123709488152726),(1355,59155838735760517916455815964602900548),(1356,1720444883154198590),(1357,9335052421375286984858),(1358,9445872500154973159629),(1359,1531270607113969684),(1360,1153061707440586912),(1361,114362364010649),(1362,15033639008),(1363,1135039063399170237),(1364,38388006967746293205024816),(1365,140754200223957),(1366,9445818464105330745541),(1367,436900847075967008),(1368,77379886544987041975279776),(1369,1720506457818644542),(1370,115465033918152339079282710),(1371,169878707650582),(1372,85838345315523856779345932),(1373,391847255998726169),(1374,563017029335293981),(1375,114362363879557),(1376,37783433305389451108917273),(1377,37783101295547713229389892),(1378,169882936098908),(1379,562996686222671901),(1380,176475173437460),(1381,1711437685778554909),(1382,74357940935342691024781490),(1383,1139547611433173217),(1384,1008859096646098965),(1385,136903560208470),(1386,96723511387633340936585424),(1387,106389051217826614903808017),(1388,563000536660877337),(1389,633902378211998707192077582498),(1390,572025878327214118),(1391,170432825540646),(1392,1067478470241157318),(1393,9445881522749001416894),(1394,69822344118304),(1395,235299649404950),(1396,176480005750876),(1397,572025878327312416),(1398,209460522270756),(1399,13154451537),(1400,1098995421161226333),(1401,125909249728676),(1402,37783433305389451108974621),(1403,1148557009912316094),(1404,169330361147412),(1405,9445881522749001547998),(1406,3137847),(1407,4686022485557972975654),(1408,1787965337627713540),(1409,123314603042287727034376258),(1410,623995533130319274531454812356),(1411,9335106447525834768546),(1412,210565000568924),(1413,4612235510914550038560),(1414,20669964324),(1415,262473514794756239832709087236),(1416,13134635782615975370788),(1417,12618144956902162448454),(1418,9335151505515361181892),(1419,175930383663136),(1420,9335151505515361181860),(1421,170428463489062),(1422,38387896215219308503482400),(1423,1724931989905834064),(1424,841872979896949730667626405970),(1425,38386973832971928694161430),(1426,3514711),(1427,15033171992),(1428,170432825565222),(1429,216190375977730068),(1430,42041825443638678169279933591151755396),(1431,12544222866021097578525),(1432,1148555905367113890),(1433,208915733127260),(1434,4612172460519632535584),(1435,175925081907225),(1436,1535780805556273184),(1437,140754200461543),(1438,1540282755446382662),(1439,140754334720246),(1440,4612235508165301149716),(1441,38386973864499874327928857),(1442,1108003719121903763),(1443,279252317310812180),(1444,10330568541177731350553),(1445,34088417542176),(1446,77380144857956366622785709),(1447,4612100396325772959764),(1448,1153054011731607725),(1449,125908377288852),(1450,140754603155700),(1451,633901471333153051283839123660),(1452,563017030878871584),(1453,11879637126),(1454,563017030878756896),(1455,15385147574503101579341),(1456,3210102802481169088534),(1457,3468379737511440990233),(1458,1144031964371361887),(1459,1711436586065731629),(1460,14020088513050474045489),(1461,1585381974309830688),(1462,4949474988139360190908788021829652),(1463,98961750958101),(1464,14021056788618216644628),(1465,999887088206897294),(1466,563003285439946777),(1467,1153054011731583152),(1468,1085498367919128657),(1469,38386973855493776128655380),(1470,279252317310844960),(1471,8634116660276118233255),(1472,3547445),(1473,111225344864159682825683021),(1474,6641584539998488272921),(1475,4686035992510107721753),(1476,114861087508179586827198532),(1477,208915598639187),(1478,1878069770600489028),(1479,9482747975546707083364),(1480,1157562001888608368),(1481,140754200477925),(1482,2531609),(1483,123314344747336099095494722),(1484,1144046262788087982),(1485,227057674731558),(1486,154485544845344),(1487,1139536614974136484),(1488,1720444882952634419),(1489,2793753),(1490,1878051627853299732),(1491,3136315825087020679188),(1492,2810165),(1493,3210116313278843133972),(1494,12987079838376353505309),(1495,12986944728738600034329),(1496,170432825540630),(1497,1878069769794920477),(1498,27808430166941764950343700),(1499,1148553160883396798),(1500,1445673074249859080),(1501,124825649627337670324174870),(1502,9445881522749001547966),(1503,27808503967428858670661652),(1504,3210116313278843166745),(1505,170437120409622),(1506,115463779539564123392483348),(1507,140754468937959),(1508,14020088513050473963612),(1509,1261083214357930006),(1510,1098995421160833117),(1511,1098995421160382485),(1512,12544348967910376710169),(1513,106389641590200916993515552),(1514,170429872652310),(1515,14093884496544566927454),(1516,1031448573777313925),(1517,1540278906014556182),(1518,216190375977730056),(1519,69827377725472),(1520,14942159953224739758086),(1521,10330415389651463372805),(1522,1108007568553975958),(1523,12544348966810663755796),(1524,3137895),(1525,1121523316177813670),(1526,9076811512392852299974),(1527,1108009218089869510),(1528,8634058124478226407589),(1529,9445881521099733999806),(1530,633901470742785174533928779980),(1531,959382182505652377),(1532,108211478896886720403652615),(1533,13208422760010325221446),(1534,1153045214430601376),(1535,1153060607928934560),(1536,37783433323421443952320532),(1537,1711436586065731685),(1538,1121518367436087431),(1539,1860038328989302806),(1540,9445872513900143747260),(1541,1108012517093875847),(1542,4685909893919564873760),(1543,1873567272162672702),(1544,9445881518900173889726),(1545,1148544913941799047),(1546,1153054011731746992),(1547,130303671771268),(1548,1148548762367180966),(1549,1013430327111630998),(1550,1148541614467629206),(1551,127008761372838),(1552,1711436586065502237),(1553,1153054011597529264),(1554,1445725306757038142),(1555,886461786031288140784453672992),(1556,127007552766087),(1557,1148541614467727510),(1558,1071978770998018193),(1559,132506252263560),(1560,981901280825409620),(1561,11363649242107861958661),(1562,1099010815599329485),(1563,1153045214430232671),(1564,12544348966810663952413),(1565,1108016365720871110),(1566,93701196901652660139024406),(1567,170428463235091),(1568,633902378211967181993612247202),(1569,170428463259667),(1570,12987079838376621506589),(1571,12987079838376621940768),(1572,9408979023553500029150),(1573,314466089898014508338383159316),(1574,9408956492909435797708),(1575,103374594950228149008539670),(1576,1148553159339819206),(1577,8523395679379461947524),(1578,936862535100989575),(1579,77380587633871627382005948),(1580,140202162667727),(1581,139102516822221),(1582,9408979024651468054709),(1583,136354408882380),(1584,9150693064279865262230),(1585,42540427933790804630471768255534235668),(1586,257522057164172478927826354196),(1587,911158024905821670478988050469),(1588,28412966877236173258014740),(1589,1144034165945630846),(1590,7674638256168252833925),(1591,12987016787981436035104),(1592,37783101282034714921271328),(1593,118210855485468),(1594,1589840493758890006),(1595,572025878662783014),(1596,12987070831176964505632),(1597,25503432811),(1598,1711437685778686053),(1599,208915598762076),(1600,106389641581193717604556832),(1601,118211393142934),(1602,208915598639163),(1603,136353871487108),(1604,1720444884831576111),(1605,633902378359595187678180262094),(1606,127008492937429),(1607,9408979023553701462238),(1608,6896281739058667973788143892611076),(1609,886471457437845056170932953120),(1610,1135029716073300092),(1611,9445881516150924902576),(1612,13134568226422474448964),(1613,1098999269787607188),(1614,13134568226422339960883),(1615,107598235323386772811522116),(1616,1108016365720871127),(1617,1148550411634647255),(1618,1144046262788145329),(1619,108312969494662),(1620,1026940575633997924),(1621,1711436584051941421),(1622,12617996332616565071891),(1623,127008023158934),(1624,1391629878721429524),(1625,118207567093831),(1626,1720444884026376251),(1627,1076486769141743812),(1628,76171329655755785862004884),(1629,9408979022454189686972),(1630,9408979020803512697013),(1631,70730204196258027511496836),(1632,9408947495606859612326),(1633,1148557009375109293),(1634,981902380337037398),(1635,136347831246941),(1636,9408947493957323702462),(1637,9408956502805040504967),(1638,1531274456948449348),(1639,279240770760917012),(1640,1117010918779699332),(1641,1139548711078707404),(1642,3791296842547965798877896812522907600360095748),(1643,127008023117960),(1644,136355616866513),(1645,170430141087763),(1646,1585320401323024416),(1647,4686035998008270356512),(1648,13503584176538181550119),(1649,940942028867029695485772079140),(1650,2941239),(1651,633902378211998707191070949538),(1652,1153045214430617760),(1653,1004420928631717972),(1654,1148554810352132309),(1655,1148548762367180998),(1656,1108003719927357575),(1657,15827450544176243048456),(1658,139104933036257),(1659,12987070831177568526368),(1660,12986944727638081798161),(1661,1585335794821480477),(1662,74357461301979076122427542),(1663,1080983771162443888),(1664,25703202848),(1665,69822545526806),(1666,1148557009912447198),(1667,13577312602188096593959),(1668,67798091991572551582523688412303081520),(1669,118211795656837),(1670,114362967720069),(1671,13758505093),(1672,1711436585126035547),(1673,9127469125),(1674,175924880547857),(1675,135254360342735),(1676,114362498031751),(1677,1026937276561686660),(1678,1945608371512672288),(1679,9076838540037124849798),(1680,132504439890055),(1681,1589821251701473300),(1682,8855446074960102162568),(1683,15436906723),(1684,13960265861),(1685,1026937277233332422),(1686,227053312196630),(1687,9002970490152766840979),(1688,1589821251701587988),(1689,29319919527918515347783700),(1690,1080995317645164735),(1691,122060220211335),(1692,127008694263955),(1693,936857587298787463),(1694,112713230590085),(1695,1148550411634393254),(1696,73753182891143742128226472),(1697,9445881522748665798861),(1698,9445881521099734130863),(1699,140204444647665),(1700,1144046262788169902),(1701,12544348966810663755801),(1702,15772344383),(1703,792726454291169289),(1704,170431214927919),(1705,1396172512689307655),(1706,421967749342159459622477478531062644752388),(1707,7674638256168252850309),(1708,30830486412040401280090116),(1709,140202431144134),(1710,12544240884268098854917),(1711,75264709141078651300274302),(1712,1148554810150936802),(1713,40546200512424589341321283599322071191),(1714,92367366103125),(1715,1153045214564835488),(1716,140752589545632),(1717,170432825565206),(1718,1878069772278440037),(1719,1724947384947843173),(1720,1121513419298078868),(1721,76473782561672966145056988),(1722,9445872513900143747292),(1723,12654975401803033411664),(1724,1153045214564450397),(1725,1544804499364626494),(1726,572024229194088480),(1727,1108009217821393049),(1728,92364681420821),(1729,29319919527919614859411478),(1730,14056855885013754445856),(1731,1134999471584419869),(1732,138549740183645),(1733,1540298698834763798),(1734,4686035998008270110749),(1735,2576128491667288936085707345477676),(1736,896308694622478468),(1737,111225344855152483302244369),(1738,7785255666367503343748),(1739,14429511775),(1740,37178048044889095121666070),(1741,37782510954696409709019158),(1742,1099008066954502308),(1743,1121526065091354820),(1744,1108003720128938134),(1745,959366237707739270),(1746,62870636630567370705928208),(1747,1121527164602982497),(1748,272378244514564324466885181462),(1749,1008927827197329615),(1750,127008023118020),(1751,1098999269787607236),(1752,12544781312374891642900),(1753,25568985136),(1754,9445872506202488479932),(1755,267426484283635822124312592404),(1756,13134590746619634556964),(1757,29319919527921814218211350),(1758,4612122917624860639254),(1759,14020966716625668907040),(1760,1153054010859307168),(1761,1540278906820018201),(1762,12544222866020157857817),(1763,75566940623003906559590578),(1764,633901773896676373163666931885),(1765,20669964308),(1766,125908847075476),(1767,9445881516150320775343),(1768,1098999269653364869),(1769,1121517267790217349),(1770,15089819494550180372486),(1771,1396185709312122905),(1772,572025878327042073),(1773,12986944727638283100185),(1774,1950076232515371028),(1775,981897982155882520),(1776,10330415389651731947542),(1777,1261061223655587860),(1778,1544804497686716438),(1779,1139534415481462938),(1780,9076798001593970114695),(1781,1148557008301613246),(1782,945901042652929931547968520241),(1783,945901049773382152848982024254),(1784,572025879736639541),(1785,11843246591219194896409),(1786,77380661294717441678770326),(1787,1053966022494265479),(1788,1153054010859307228),(1789,9335174021313602404500),(1790,1013431976714305681),(1791,1108016365720846543),(1792,140203236540623),(1793,9445881521099398504670),(1794,140202162692249),(1795,130857387704535),(1796,9445881514501254799550),(1797,9445881516150522241214),(1798,1860038328989499417),(1799,1121530463808921815),(1800,1148550411231821977),(1801,1878051627853299780),(1802,139102651064525),(1803,1387155418031472669),(1804,1067452079008948356),(1805,1153061708313141438),(1806,127008023019656),(1807,1153061708514320574),(1808,1787984030600568836),(1809,127008962683044),(1810,129757741752484),(1811,9335151512112632447140),(1812,1585320401457225760),(1813,1108003719927685270),(1814,139104932995287),(1815,29058646048),(1816,238049972101145),(1817,9372026984759949639816),(1818,34088216166422),(1819,1080925486777049109),(1820,633902378359608698477062373582),(1821,140754200354951),(1822,1720444885033295959),(1823,5192928283521914457924095165841568),(1824,779215655408902277),(1825,1098998719897100436),(1826,14430101639),(1827,127006747459719),(1828,1878068121400131637),(1829,175926021431321),(1830,15101255815),(1831,9445881507354093740240),(1832,77380144857966262831538351),(1833,117111277027461),(1834,76473782476094126723580058),(1835,125908376780947),(1836,1099005318040944804),(1837,30830043577577798159613956),(1838,15385147558008279416877),(1839,131957436235919),(1840,1468229559052197894),(1841,14094852773212156780566),(1842,3136225744847934586905),(1843,1085498366040055973),(1844,14093884489945752133694),(1845,38387896219722907459764274),(1846,4612235510914549547037),(1847,136905774579814),(1848,15237573608719688286258),(1849,72846082459332233862955144),(1850,3468379745756368805908),(1851,125908511531156),(1852,125908377297060),(1853,170982581944430),(1854,130305886814344),(1855,9003042556543770403012),(1856,1148554810352263394),(1857,3468379745756368838681),(1858,5436399685),(1859,761196308224721044),(1860,1008926177124515936),(1861,15385156568508619440178),(1862,1121526065091354693),(1863,1391662868097286164),(1864,1153060609002946765),(1865,262470492037476332790507159556),(1866,9445872508951536083120),(1867,995408230879887496),(1868,9002970490153370960005),(1869,954809304047886357),(1870,116551789518869),(1871,119687567288493311217205314),(1872,120960574496901),(1873,1396163717401845785),(1874,130857387212871),(1875,262474119257666047147430658054),(1876,1324119320187691014),(1877,4686036006804967145525),(1878,20771479616327491572077834781940203566),(1879,572017632325853209),(1880,16980582635),(1881,1540282755446259737),(1882,1099008066820259877),(1883,103374594950228147397926934),(1884,616566079173800146065191190732),(1885,1540282755446358035),(1886,95668787273879),(1887,572010484829044758),(1888,20737146928),(1890,1441205211233648665),(1891,1711436585126027349),(1892,1108009217821393094),(1893,18777597050402363529304283675741339692),(1894,16712032409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714383,get4 s2714383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16042b281d91651 0x153c57f4ec38b06 0x12f46f28ebf13a2 0x3b3e09382db1d5e) (w 0x14bc0ef80e70f09 0x1c8c3ef82a11bc6 0x1ee43d884870ece 0x146c0ce843b1b06)) (q (w 0x10aa3c2c12704e6 0x26fc31f84730522 0x83c2c2861907ea 0x1b0c25a87850b06) (w 0x16042c28abb05a6 0x24dc2c4856f033a 0x35446aa478596ea 0x7040df80e71362))) (q (q (w 0x2df45a3866d0ede 0x25246a68b5905de 0x238c47e82730f0a 0x261448d85750b12) (w 0x25c433186611d62 0x25f42c185811ac2 0x1b344ac819d0d96 0x15d6766886d111e)) (q (w 0x238c47e8b750885 0x1b344ac857512ca 0x3b344368eb1130a 0x19a47674443911e) (w 0x82c4b88ecd10da 0x160422189890b06 0x2f7a2baceb1130a 0x18fc1078291179a)))) (q (q (q (w 0x24dc2ba89490802 0x161447188fd16ea 0x6744c286630cc2 0x26242c18ecd10da) (w 0x83e44784431d62 0x25c22bac27316f9 0x1d9c76185859d56 0x238c47e8c03104e)) (q (w 0x262433486611236 0x25f475889850886 0x223c10789590dae 0x7b42b285848f0b) (w 0x15fc47188fd040a 0x1b5c4be878512ca 0x110c4c4820f12b2 0x3ac44c286610cc6))) (q (q (w 0x246c2c18581111e 0x19a46b786a6840b 0x35b43f5420f8b6a 0x28ac17a44438cd2) (w 0x27344e888808aff 0xb6c09385819496 0x16166d98c028b07 0x3552330c2d31d45)) (q (w 0x12f4759478581ce 0x1304261879290db 0x223e3258c9a9103 0x1d2a471c2d71969) (w 0x11dc58148fd847a 0x1bb248dc4f509f2 0x1a1a49bc121024a 0x19a45eb49498cda))))) (q (q (q (q (w 0x1b437f874692b3 0x25960ce82ee8dff 0x3ada4b8c48b175d 0x25f60938049008e) (w 0x17ca4c2cd1500d9 0x1d224c4cb030b1e 0x270a16bc2dd05ae 0x27362da89bf97f6)) (q (w 0x35fa515c3f716bd 0x18ac2264b5f8c56 0x2de65bc84f8975f 0x1b925fdc48719f1) (w 0xb543a34c9b8256 0x2fe60ef8bf899f3 0x353611d82410aa5 0x1e09680070e2d))) (q (q (w 0x4b670b8621165d 0x4b238bc05d0301 0x7ea096cb811432 0x3fc3724d6d83ae) (w 0x81610289809adf 0x10f24c0c6c915c5 0x35fe49b86ed065a 0x10626d9c2d71cd1)) (q (w 0x1b264fc30b193e 0xfb41a9406d8332 0x1dac3de84969d63 0x3ace73084388ed7) (w 0x21ea75bc5950d0d 0xb6c3534ec381e6 0x3b461be877c9d9b 0x2c3a769c0250ef9)))) (q (q (q (w 0x10f40a383a3004a 0x10741be899f08b6 0xd8276ac3f70836 0x130426186691456) (w 0x3b660df828c9daf 0xd3a036c04900d9 0x12144294edb87d6 0x15f42bd88089dbb)) (q (w 0xe741d285f29dbf 0x3b863378360873b 0xe9635586a9074a 0x192771c5bd0d55) (w 0x1e0418840658136 0x1e061be84970f7a 0x1ef6246847b0f25 0x2022772c5990a79))) (q (q (w 0x17ca339c7470ce6 0x3b4420e4ee78a9e 0x8fc04c4ed18836 0x8fe31a85388133) (w 0x74261fc129187d 0x58c1774ee98b4e 0x3bb628f85389dd7 0x2ac2108c2050421)) (q (w 0x8145824ab1840a 0x2d5e1028b56960b 0x3102583c205160d 0x8140074c41840a) (w 0x561028014801f 0x5c200cc2050031 0x8146b14171840a 0x32fe1028cbe9ac7)))))) (q (q (q (q (q (w 0x2102117c205045d 0x81417b4841840a 0x37de1028df685ef 0x2dfa5f8c20517e1) (w 0x9e44044205840a 0x3c4074b7f8cda 0x3bc61d184c69ddf 0x131a779c2d90e91)) (q (w 0x643e842e185c2 0xf7c1e98c6a9deb 0x6400a88049def 0x3f44294ef9801e) (w 0x3bf65b7885b1df7 0x3bbe00c80151ddd 0x3bfe0e3859d0a75 0x3bea780ce5d0a81))) (q (q (w 0x643ca4efb81f2 0x20c1aa4f03801e 0x373e1728dce9e0b 0xb941084f07960e) (w 0x29415f81869e13 0x12421e40a58266 0x3c2e1938352857f 0x21ca786c61b050d)) (q (w 0x5477a4f0f8d12 0x8541764ef5801e 0x782788c2870a82 0xa7c15082d90a9a) (w 0x2141aa4f13886e 0x3c5e78686889e2b 0x14ca78cc1991071 0xfb428a4f1b8a36)))) (q (q (q (w 0x37d61728df49e3b 0x3c7e43780f911fd 0x32f63638f071979 0x115c241848d098d) (w 0x3c86248887c9e0f 0x522791c48510f9 0x99c1084f2580d2 0x3ca60fd8f2784c6)) (q (w 0x225a795c25d0385 0xed435c4f2d890a 0x27c2797c3470766 0x9245834f318b66) (w 0xf8474886990c2a 0x1842748c64d0b3e 0xb1c5838f270b9e 0x167c34b86990712))) (q (q (w 0x20fa308c64d0cea 0x5400d464d87de 0x21e234cc00f0032 0x6fc1434f338922) (w 0x338416c8b1a9e6b 0x5478145c58b8a 0x3a4a781cbff19c3 0x8ec0f04f37861a)) (q (w 0x8ee66d8c3f03c3 0x327a79cc5bd0d4d 0x3cee3ef8a190a36 0x144a10ec21d050d) (w 0xbb2289c6d507b2 0x16f42fa4c899912 0x3cfe1ce8d589e7b 0x3aa658d8ea90d55))))) (q (q (q (q (w 0x1df27a0c51b1d15 0xa2c1be802d0a4e 0x3cc4384527883a 0xe5c0214f439126) (w 0xc740e68f458a7a 0x3d261be876a9e8f 0xfdc5d684851a61 0x27fe36289fe975b)) (q (w 0x2e7a698c21314e1 0x4cc4914b9f838e 0x172c2b24f4b825e 0xf6c1f3883a9e9b) (w 0x2e8e5d189c09e9f 0x370a7a8c3f7083a 0xe8c1cf83a71aee 0x28546e14d77898e))) (q (q (w 0x2f9c0c78ba2942b 0x224c1fb8f4310e2 0x2f9e26c883a9747 0x144a7a9c30b0ed5) (w 0x63c5da451389b2 0x21c44498f431eab 0x3d66270883a9eaf 0x3d6e25e8de5133d)) (q (w 0x3d5c7aec4851125 0x3d8612f884c9ebf 0x3b527b1c18f199d 0x1d9450c8721164a) (w 0x1b546ba4f658ebe 0xbc612f82f09ecf 0xd3a220c9af0881 0xc2419387d316d6)))) (q (q (q (w 0x2fe43764b6b8e46 0x201a7b4c99706c2 0x1f544104f6b8ef2 0x327664e829e9edb) (w 0x3dbe14f82d317e5 0xa7a7b8c0511ab1 0x1b46e14f738ebe 0x1c845928145028e)) (q (w 0x63c7a8406d824e 0x19c0a34f7581e6 0x2e765ce89c09eef 0x3de614f861b0d4d) (w 0x77c3724f7b93ba 0x1b43b28c429efb 0x25f40a44f7f8dda 0x3e0e19486f89f03))) (q (q (w 0x2ed27c2c4bb0782 0x63c4434f878906 0x16e40ee85529f13 0x3ab62c78eac8b73) (w 0x10627c5c5951b1d 0x3dac1794a87950e 0x20fc0cc825f0bf6 0x21f27c6c3bf07da)) (q (w 0x6644e34f8f9eea 0x20c193883f1b86 0xc241ac834f00ce 0xfdc2c48f8d1f1e) (w 0x2a5c20c49c7824e 0x1c5e0308716952f 0x2b9a7c7cf751125 0x2f040368f7f00a2))))))) (q (q (q (q (q (q (w 0xd843b58701031e 0xfdc185830d082e 0x2e8c7c7806d824e 0x244426084c301ba) (w 0x2904438812705b6 0x51a380c2a712d2 0x1c047ab4ae792fa 0x2904438812707ee)) (q (w 0x3bc47414701854e 0x63c23e848f1782 0xfdc38088931eae 0x2904438812701ba) (w 0x20943424701854e 0x10645438a910c2e 0x1c02543c5930616 0x21c409383f71ebe))) (q (q (w 0x1072380c2a71482 0x2e8a778c147004a 0x3d8c4494ba3854e 0x3d8e7a18871024e) (w 0x3a962d98ea512e9 0x249c22b848f1aed 0x262c18485871d06 0x389c29f853b031e)) (q (w 0x1af431788931e86 0x264c33a86c909b6 0x25747b182d305b6 0x1944438812707ee) (w 0x249a6bbc9910396 0x3d0c6f18bab16d6 0x2e8c6bb819d1eba 0xa9c43881270e02)))) (q (q (q (w 0x3c84380ca4101ba 0x145436b88fe96d7 0x66441f83ed138e 0x3bf24e3c9010316) (w 0x271a5d1c7011482 0x2e8c5da89f7096a 0x216c09383f716d6 0x1c0447b88f51482)) (q (w 0x1d9c2c38c9c938f 0x38343dc89ef0fba 0x27be093899f1222 0x18b41f583df1149) (w 0x27bc25a86650a1a 0x23dc520885b082e 0x271c48186d314ce 0x11cc380890111ea))) (q (q (w 0x146c0368db693df 0x161c48884c30982 0x195c34b890511f2 0x27bc332862d0caa) (w 0x49c06e83f708e6 0x299c47b8a4110b6 0x23d44e389030da6 0x21f24e3c7011202)) (q (w 0x3bf45da89ef831e 0x216c09383f7138e 0x2fca4e3c7011482 0x195459fc6cd167e) (w 0x271c16982db120a 0x271e38088f51202 0x2dae32a86cd0cc9 0x23fc2c38f8d0a19))))) (q (q (q (q (w 0x24447b38697096a 0x2dac33289050c5a 0x1b4c2398643024e 0x216c4e38f211206) (w 0x1c0448088f51482 0x195433a8bf2938f 0x271c16982db120a 0x23d479089030da6)) (q (w 0x3d524e3c7011202 0x49c1fb887d16de 0x271c3808a4110b6 0x2e8e3808f23138f) (w 0x2ed264ecce71881 0xfdc5d18ce79dfa 0x216c09389c7033a 0x1ab2380c7011482))) (q (q (w 0x1ed459287ef1066 0xca426185bf0872 0x11f4261806c8b7f 0x224c0c78e831eea) (w 0x3d5c16d887101ba 0x1b6438812707ee 0x11f62cd83150a79 0x1ab626684d71075)) (q (w 0x3d324e3c4e91eb1 0x3bba5d1c211040a 0x28d26bbc49d094a 0xb746444db78382) (w 0xa3476c81c11032 0x1dc441687ad1702 0x224a16ec41d1256 0x1b3c4c98669157a)))) (q (q (q (w 0x124437a4c898e02 0xe747834e839872 0x26bc401843d133e 0x3c8614487510eae) (w 0x1c041fb8e831125 0x3cfa741c98b0b12 0x146c02880ed01fe 0x200c1508289087a)) (q (w 0x1d9c5c089af1012 0x300c413881b1046 0x3c8e139858907ee 0x10f44cf839d05c1) (w 0x2004170c29f1e6a 0x1f7c3b38b81135e 0x14bc24687e70fba 0x9cc2c483f71586))) (q (q (w 0x14be791866b0c2e 0x2e044d7880305c1 0x209c40d88230ece 0x131a170c27307ee) (w 0x200c21e899f073a 0x1d443ab8f3f935e 0xb8434684170512 0x3c8c335852f0616)) (q (w 0xb86139858907ee 0xfdc40d8f3f1045 0x1a1c30d8f208a5f 0x123407c83f70a5e) (w 0x14be3808ad908f6 0x26444b48c891d05 0x3a0e12c8f3c9913 0x363c538832b0871)))))) (q (q (q (q (q (w 0xa2413a8e831032 0x3aac0958e5a8657 0x285c7514f2195be 0x21bc50bc2db0d42) (w 0x3c847914f3d931e 0x37407680ff04e6 0x200c74188270ece 0x1c043348c031046)) (q (w 0x7041954e838b12 0x30043ad8ed908f6 0x26bc4018e830dce 0x209c40d88231702) (w 0x1c041fb86691806 0xb82195c58901ba 0x3cf41958875024e 0x13b438082ab01ba))) (q (q (w 0x10e2170c6d70d9a 0xeac1a34c01864e 0x46a741c35506b2 0xca46d44f218b66) (w 0x285c4394da98986 0x1c0417089950556 0x2222170cc890d9a 0x25b43348701157a)) (q (w 0x3d947514abd8d9a 0x25aa791c2db024e 0xb8664482e1157a 0x25ae08e8ab70511) (w 0x2ade0c38e5f0d85 0x2af60e6831d0a79 0x3c02644c9d10511 0xb640d54f3f9502)))) (q (q (q (w 0x397414f8287190a 0x1ec43b38b811372 0x3c427aac2730f72 0x3c02788c7791702) (w 0x3c063dc87b11702 0xa2428e8bf91ba9 0x28ac3f78b250f1e 0x13045408ed70f32)) (q (w 0x1d7c3b187650986 0x19a416d829f1222 0x3b5228ec27307ee 0x1d644d787211522) (w 0x3b5e35087638ea2 0x224a7acc6391609 0x26441398f63958e 0x1c6c0a34f658e02))) (q (q (w 0x3dd601680231256 0x3dfe1398ac7112d 0x14727bacf751d25 0x1f5a7c6c0dd0a46) (w 0x4ac7888dd50eda 0x3b413982db1d56 0x1db633480dd07ee 0x209c41a87711bdd)) (q (w 0x4a41448f111502 0x19a413982db0256 0xaac79e8f8d0eda 0x1db606e87010a46) (w 0x37be07c81271dad 0xb84380876d1efd 0x1db67b286d70d9a 0xaac43980f91e45))))) (q (q (q (q (w 0x1b343b68925132a 0xb8429187011eca 0x1db607e889285c3 0x3b5e312862f0a7d) (w 0x1a324ccc1d91331 0x26e45c682870a5a 0x3c8e13984831502 0x13cc3d0819f07a1)) (q (w 0x265c25b8dd509ea 0x3b41fb8f6917f2 0xe8c7b847a181fe 0xfdc21e899f0542) (w 0x2cf473084f297f3 0x1bd420c4e619d3e 0x2fe237ac37506f2 0x14943434f7184e6))) (q (q (w 0x2a044dc8799050e 0x1f360cf87cc8a4b 0x3c1a7bfc2ab1ec9 0x370c16d8f078746) (w 0x26c44d78ea3133e 0x2b6409386a10ea2 0xb841fb890f10ca 0x2eb27bfcf7f0e02)) (q (w 0x2a1470b4bad81fa 0x3e361398b2f150b 0x3b645384f8f912a 0x3e4616a82d91502) (w 0xd84150858f1dcd 0x37543af88011606 0x9cc241832d1e7e 0x1a32773c70101da)))) (q (q (q (w 0x1d7c4dc8b8d102a 0x1b9c07f80ed1ee2 0x267c25b84bb0906 0x1347888834902b) (w 0x31dc7ad82db1c7a 0x120c37380ed04e6 0x3e4e0ec82a0971b 0x10f44cf84b71dcd)) (q (w 0x1b9c07f83f71eaa 0x28c2773c7010906 0x33545818a910cd6 0xf04773812b1baa) (w 0x3fc07683f7078e 0x28c638084830dce 0x287650e84bb1dcd 0x17ec41382e91e21))) (q (q (w 0x13cc74f858f0d1a 0x1b943e4880109f6 0x9cc50e812b1e7e 0x120c37380ff01da) (w 0x214a50eca310e02 0x2dd41558a319f1a 0x3d9438083f71efe 0xb847c7895e99ab)) (q (w 0xb8666a83f70e02 0x335624887551c2d 0x3756246847b14e1 0x3b9e0cd83cd09f5) (w 0x2cbc24281911671 0xa7c292875e965f 0x9cc33483f70a3a 0x2a1461c451d85b6)))))))) (q (q (q (q (q (q (q (w 0x20ea542c2730a4b 0x277c71e4b3987b2 0x1e1c7304c399666 0x3dc409586e30dca) (w 0x1ec43e487eb0f42 0xfdc7918a870ebe 0x120c37380ff01da 0x3dc67c688929cc3)) (q (w 0x1b9c07f8f551029 0x3acc2794f7f8906 0x3e3e1f285169d67 0x20ea7cac3e10c29) (w 0x2a144294f97899a 0x14727ccc70107ee 0x11cc52f451d824e 0xb843808f9915b2))) (q (q (w 0x106a7cdcf650556 0x2a446e1899f1e0e 0x3c1e3a88759135e 0x3e627cecae11845) (w 0x1a827cccf650556 0x3e865a48f9f972a 0x3e827d1c1271769 0x1c047cd8f990316)) (q (w 0xc240338f0a9f37 0x10740a38dc307e2 0x28643908b25109e 0x26dc3af87650332) (w 0x265409382db1d46 0xaac43980f907ee 0x2e92785c7011eca 0x385a7d0c75f08e6)))) (q (q (q (w 0x225438d8fa59502 0x49c6e0818b028a 0x21cc07c84db04e6 0x1c047cd8f0b0556) (w 0x21ca785cf6505c2 0x3d947cc8f9b8556 0x26c43308bf29f33 0x1a845b587510c4e)) (q (w 0x4fc79e86618caa 0x1624093852e9e7b 0x3d941708f3d0656 0x37bc38080dd09da) (w 0x3c1a195c70101ba 0x38fa297c12707ee 0x3c2c1954e3f89b6 0x3c74427432b9f32))) (q (q (w 0x24440c58199096a 0x213e09382db136e 0xcac42786611329 0x3d9417087011f32) (w 0x3da4738881a8657 0x1fac07680ff0d1a 0x2a1c37385890f62 0x9cc7308f230a36)) (q (w 0xaac43288690906 0x1c0406e8f6507ee 0x1e3474f8eb28cc3 0x205409586ed0dca) (w 0x1ec43e480ed01fe 0x39847918a870dce 0x150c15588650906 0x3747b283f70cc2))))) (q (q (q (q (w 0xaac43246618e02 0x30f47b68f0e902b 0x3cfc39d875f1e26 0x267c19684b50dc6) (w 0x9cc1fb8f55087a 0x213e37380ff01da 0xfbc134859d0c29 0x12d46fa88371882)) (q (w 0x13ec279818b033e 0x1f243f587a10dea 0x4740958f011e7e 0x287432a8f1f109e) (w 0x215c433886910ea 0x2e3437380ed0556 0xfdc40a848304e6 0x3747b282e10506))) (q (q (w 0x3a7a170c6610e02 0x200475984b71312 0x1b9479f878d0f92 0x3dfc0958f010dda) (w 0x147c74085b310de 0xaac43388751b4e 0x2e3437380ed01fe 0x150c40a848304e6)) (q (w 0x3d941fb866105c2 0x1a82170c70101ba 0xb8407c851d0a5e 0xb8606e832b0e02) (w 0xc2c1d184b71f21 0x2eac73a89b70e36 0x24940938b491ea2 0x3e640ce870101f2)))) (q (q (q (w 0x37bc19582e112be 0x1c0417089251f32 0xcae563885285c3 0x3a4a28ec2ab10e9) (w 0x29f2297c32d0652 0xc9c790459d97d2 0x1bd639d8ea88cc3 0xdfa3c6cfa50ebd)) (q (w 0x19c42dc8749037e 0x1f7c3cc87ef0f1e 0x1ec43da848108ea 0xfdc4cf89f71b52) (w 0x16d428d8273097a 0x30cc3378f6886ff 0x3cec3cc87b30fda 0x20d4416882f1702))) (q (q (w 0x9cc25e83f714fa 0xdfe1bf81290a36 0xa2c768802d0839 0xbca240ca811432) (w 0x29da3d0c19f04be 0x27c063484f84e6 0x20c44018d06924b 0xb6c5948ea91cb6)) (q (w 0x106a4c4c6e30e76 0x286470b841d1ea6 0xc2c79b4a1d9502 0x1345c6cba7150f) (w 0x1d7c594829f187e 0x9cc49083f7143a 0x2fa626084c305b6 0x107420d802d0f01)))))) (q (q (q (q (q (w 0x2a0450c8e170516 0x9cc1fb829f0ebe 0x341e1398ba68f03 0xfb4426825f05d9) (w 0x1dc4683830906b2 0x1e0409581290902 0xfdc260876d17d2 0x9cc49082e10d06)) (q (w 0x257416d80850e02 0x1b8c53e86f49a0f 0x1e8c0e0876713ba 0xb6c20e8a350f5a) (w 0x248457789888deb 0xd84745882c9b53 0x37be28d85bf14fa 0x159c59283271679))) (q (q (w 0x1bb46f78da90eca 0x1bd4184830b061a 0x24841fb840f0a46 0x4a4095870104e6) (w 0x3a9237ac2db1222 0x2cf453e86ab03b2 0x1d7c3d8882d1652 0x1db474386f50902)) (q (w 0x244408e812b0252 0x262c16d81a31a0e 0x257436486d51326 0x9cc49082e107ee) (w 0x1bd643880850e02 0x1bd2683c30d1b6d 0x1bd61fb87011ee2 0x1e8242fc85f133d)))) (q (q (q (w 0x19ca509c19f1426 0x3cd4759851b03ba 0x2e044d787c9053a 0x1eb43d18a190ece) (w 0xf34509467384e6 0x1aac2a78ea89427 0x1cec4d789dd1052 0x7043b386e31652)) (q (w 0x107451a87ad0f46 0x4a409582db07ee 0x19cc20d473b9eb6 0xc2c18686e08ce7) (w 0x5140a38199174e 0x1b8607c8a1d0e36 0x9dc543861b05b9 0x1b840908b8c85bb))) (q (q (w 0xb8434183f705ba 0x51a370c70101f2 0x49438d87b1057e 0x63c16b8cce857f) (w 0x106c185876b0f1e 0x2a0450c8ed9083a 0xfdc3708125057e 0x1bd407c89210d06)) (q (w 0x264c26084c30e02 0x1b86170895d0d92 0xa3413b848f1ee9 0x4fc4908e171eae) (w 0xfdc3b1889301f2 0x1c0437a80f91242 0x1b244c984c10986 0x49c37082e112ba))))) (q (q (q (q (w 0x3cac59542778dea 0xd840c78739051a 0x107420d837d1e92 0x49415f87631432) (w 0x130437082770002 0x1b544c9898b0986 0x1a0c1fb895d0d92 0x1bd417080f91242)) (q (w 0x4fc7af40018e02 0x437a83f7024e 0x9de427871a8003 0x123e07c82bf828a) (w 0x125c2dd879f1b65 0xf3c63344979e92 0xb5c1748797051a 0x125c1af866f0d52))) (q (q (w 0x20cc76c841d0616 0x6645c08a191006 0x1ec43da8b25031e 0x267c4fb8c690f72) (w 0x3e4170868307ee 0xb745c644978e02 0x1b8612e82f485bb 0x125a39ccb810511)) (q (w 0xb5c7354497824e 0x1bac20d8ed90a4e 0x2f12293c41d061a 0x20cc20e8f490b76) (w 0x1ec4592818f1432 0x267c4fb8c690ec6 0x1a0c09380f907ee 0x1b544c584970e02)))) (q (q (q (w 0xb844ae86c91326 0x1d8e49086f50002 0x3ac23b5c66f1491 0x52c0cc884d0ad6) (w 0x48409283271da6 0x107476a84390612 0x20bc3918a190f66 0xd743b58835105a)) (q (w 0x264c4c584970ec6 0xfdc4ae86c90daa 0x1bd407c892105c2 0x224a24bc0010e02) (w 0x1bd40008497165e 0x3dca000c70107ee 0x130c26082db143a 0x20ea24bc27307ee))) (q (q (w 0x20ea37ac49d094a 0x2ffc2888d69093a 0xcb45b047638346 0x2ffc4ae476b83be) (w 0x35a4267883a8f2f 0x20a612f8d928f3f 0x16ec7348afd1311 0x1c0423a8b971606)) (q (w 0x3bca23ac6ed05b6 0xb945de498985aa 0x1e0251ac65b0baa 0x334a3c0c4c105b6) (w 0x144e2898f6707ca 0x1d8e4ae876310e1 0x19247b386351c4d 0x185433c8f26950f))))))) (q (q (q (q (q (q (w 0x231c2cc85131ece 0x1d8c3cb879e8a27 0x1d8e4ae88710346 0x385a000c2e10002) (w 0x224c07e879f9d1e 0x169c5214b2f88e6 0x1c041fb8f708b4f 0x8fc34b40018002)) (q (w 0x8fe32485a5062a 0x1ee25c6c3a31e91 0x49c5d3c99f1c62 0x385c5ca8b48978b) (w 0x224c5a4c273031e 0x31a67cf8de298cf 0x63808c670001 0x334e24281911769))) (q (q (w 0x1e026d4c61b1385 0x1b4c40a4497892e 0x125a3c0c00105c2 0x1e0407c8db3824e) (w 0x258448786830e02 0x417086d30d8a 0x1e045e288148f03 0xb8400086d30e02)) (q (w 0x1c047c688968f03 0x1b143c084bd07ee 0x240ac00105c2 0x36de429890f8556) (w 0x14743808781175a 0x1e0600082e10d8a 0x20b25d2cba50ebd 0xfdc53e837f0902)))) (q (q (q (w 0x2aca1bfc2db04e6 0x219c2408da7105a 0x2f143c04ab381ba 0x214a3c0c701102a) (w 0x3e46db48158556 0x214a6dbc70101fa 0x12d428684730f3e 0xc923cfc3eb07ee)) (q (w 0x7dc0fc8e270366 0xfac6178d29069e 0x12047a08a1c8367 0x6cc1938b3d0f62) (w 0x1e7c42f812b0252 0x18bc32b88690b7e 0x21bc332827305b6 0x1c041fb840f10ca))) (q (q (w 0x36dc3c086410d06 0x243c170800101ba 0x243c6d98bc4921f 0x3746db86830e02) (w 0xaac434490f85c2 0x2f145d688149b67 0x19cc1b04815897a 0x1b941858787172e)) (q (w 0x341c39d86e30dda 0x4ac16d84bd07ee 0x243a339cf5b0252 0x20560008701102a) (w 0x199432b89cd10d1 0x12043f5882d0556 0x4ac094843705ba 0x130c2608497024e))))) (q (q (q (q (w 0x4320868307ee 0x20546db878105c2 0x37416d870104e6 0x243e59d8db2886f) (w 0x1204293866f1439 0x20d44168b811432 0x4a44878a7d0b7e 0x10dc5e2885f0256)) (q (w 0x4320868307ee 0x20546db878105c2 0x37416d870104e6 0x2dec02783a4886f) (w 0x11d4376830b06be 0x2acc683873b0ce6 0x4a41bf8db30556 0x12f47ad8bc50256))) (q (q (w 0x9cc16d80dd086e 0x1c041fb8db7102a 0x2d5428e404f8002 0x1e0400082e10c82) (w 0x2d2444b435f809e 0x49c07c8c6886ff 0x116c5c68dc2886f 0x2864592841d0836)) (q (w 0xb4c751875f0eca 0x10dc1bf865515c6 0x3e45e28b49096a 0xfdc02780dd06be) (w 0x417086830e02 0x389c461404f8f02 0x13c45d242e1836a 0x1af416989b71d46)))) (q (q (q (w 0x19d432a8ba7096a 0x8ba1afc0f907ee 0xb4c1288ea31f42 0x11d625a86b90d7a) (w 0xb9a278c12b0ed5 0xeee2eb83b90776 0x19d435d83b915c5 0x1dae24e8ce08a4f)) (q (w 0x31023c0c7671785 0x2b8c1728b070b4e 0x205674684188b4f 0x11ae267846b1ca9) (w 0x1072487c5c90235 0x3ba429f49cd8a56 0x14fa50ec6490a72 0x15a25bdc31d039e))) (q (q (w 0x19247134b8d80be 0x2e9e2ea8564974b 0x31a618e81cd1cb1 0x302423986351641) (w 0x2c86324859914d2 0x243a6dbc3350235 0x8145d3490f866a 0x2c525d3c65b0422)) (q (w 0xe945894b15862a 0x37be5708614874b 0x37d62e385c918d5 0xe92713c2e30421) (w 0x1bb43a889af13ba 0x9cc1fb8d070516 0x12f416d89110252 0x341e2e48dfe874b)))))) (q (q (q (q (q (w 0x2e822e8c5d10c15 0x2b941778ba1951a 0x89c29d4dff85b6 0x18b43178c091a82) (w 0x89e36885990c92 0x14ea718c00903a1 0x198272acd410442 0x2eb443d4e6183b2)) (q (w 0x21ea734c8eb175b 0x2344735c3f71f1a 0x35a45ff876a9ce3 0x1b4415681a314be) (w 0x1dac73888da8ed7 0xb8c784476b91ce 0x2ef62ed8bbc9ce3 0x2d2442c81a31c7d))) (q (q (w 0x38fe3208b3b0cea 0x19bc4d88c3f05b9 0x385c50d85bf0ea2 0x23ac13982db09e2) (w 0x146c2b7887b1c7e 0x39ac46d8b3b11be 0x234c470864107ee 0x1dac6c088dd11ca)) (q (w 0x304123826a85bb 0x29d441e42478192 0x39a446d426b823a 0xb7616e86d30d8a) (w 0x16941c6844518c5 0x1384670423f847e 0x190450788ea888b 0x16d46d388688b7f)))) (q (q (q (w 0x213c4164c638b66 0x2cec46f82db14fa 0x38fe25e864111ca 0x68c6b4846b19c1) (w 0xab43168631047e 0xfdc71f88db0cca 0x16fc16e86410ed6 0xb7657e8a7c847f)) (q (w 0x236a11fcd81047d 0x16fc11f86d3175a 0x11ae0ce8e74847f 0x35dc2888bff139d) (w 0x8fc46845bf9ad2 0x1dae2708ef8847f 0x2ef25d6c38b1149 0xae41654bbd8a4e))) (q (q (w 0x2eb65d686968573 0x3b2a6bbc2731c2d 0x319c3b14d818b6e 0x144271fc95d0d92) (w 0x67c5224e699f2e 0x2e865d08b46948b 0x1032735c23f11cd 0xa2206fc0df08da)) (q (w 0x103613982db1d82 0x3282137c64104dd 0x190c59d446d8cbe 0x69e0d38dfc9943) (w 0x3702170c1bb05c1 0x19445bd4e758dae 0x3a2e36a8e9496f7 0x5c217ec2fd07f5))))) (q (q (q (q (w 0xbe43be417189ce 0x1df632f8cfc87f7 0x184267ec2fb1ab1 0x1f47a346118d8e) (w 0x2d3e2488b4e9ab3 0x3a9a587c2f9161d 0x440524e8d85f6 0xeee2e983ba814b)) (q (w 0x14ba2bbc5771d59 0x15e46c042fb85f6 0x16002823a8a5f 0x2fe20d9c6d50365) (w 0x1924170423b81ba 0x2961b580a485c3 0x2cea5fcc4731769 0x8ba6c0c6410da6))) (q (q (w 0x12d45718a3517f2 0x21640ce846b024e 0xaa433a86c511b6 0xfdc475889b1b02) (w 0x28d611f86570c82 0x1c6457189b11785 0x49c2358de3096a 0x3a3e3208b6a9787)) (q (w 0x327c61f830d1ed1 0x1fa416988dd152e 0x28643ef89b1135e 0x1c6c38c8ae30b4e) (w 0x12dc5d5854d0a96 0x6745e18de3096a 0x238433a83f708d6 0x2fe22d3c1271136)))) (q (q (q (w 0x3a3c46d4a97831e 0x190446f88590b4e 0x23ac362865501ba 0x8fc154823f146a) (w 0x16641498c088b4f 0x2fe60c58c36946b 0x34aa61bc1a31ad1 0x2f047488a35064e)) (q (w 0x21ec316862f031e 0x3d6c46d83eb0cca 0x190420786d1024e 0x26c47bd4a359136) (w 0x63c4e08719193f 0x360446f887b0b6a 0xb6c0938f5b11b6 0x216251aca3511ca))) (q (q (w 0x8fc51a8e958552 0x23ec3b4423f8b4e 0x15cc29587f314c2 0x13a2d3c30b01ba) (w 0x334c7a885a7111a 0x12dc25d854307ee 0x1c6c540819d08d6 0x23da2d3c1271bc6)) (q (w 0xd7e093896d06be 0x23ec5e180511d19 0x12ec0ce8bab120a 0x31bc21b846b096e) (w 0x1c8c3e9835f0b4e 0x150c11f819d1bc6 0x221a1afc1270cae 0x2412235c8f51692))))))))) (q (q (q (q (q (q (q (q (w 0x7645e1837f86fe 0x2eac28f83270ad2 0x195c235819d06be 0x241421b896086bf) (w 0xd7e1af846b8d8a 0x169e42d8a3110c9 0x8fc15583f706be 0x2f0c2a5870086bf)) (q (w 0x241447d88f90caa 0x28c60ce8bab086e 0x2f1432a867508e9 0x28c447a89611162) (w 0x169c235864107ee 0x8fc1fb82ab06be 0x19045b5837e86bf 0xdfc5aa887486ff))) (q (q (w 0x1904155835f0da6 0x15ec3eb435f847e 0x3a8c24b87670afa 0xb6c1fb8273178a) (w 0xdfe0938f5b01ba 0x2eac38c854b1a59 0x23e42df818b1382 0x23ec3698d810e02)) (q (w 0x49c7ad837f11ea 0xe921bfc2db0d06 0x19cc39d852b06b6 0x3d6c09584bd01ba) (w 0x2c4c2a58868874b 0x1d7c3d88ab31636 0x21ac02783a5109e 0x12f413982db07ee)))) (q (q (q (w 0xaac7ad81290256 0x12044e6828a874b 0x1ee43d88b811432 0x1d7c2b7848088d7) (w 0x152c0d98b1b10de 0x4a42358b3d064e 0x13c06e840f10be 0xfdc13984f110d6)) (q (w 0x62c78e883688eb 0x21bc2068b4704be 0x18bc23a84b50f3e 0x1b4c6c08db30cca) (w 0xb6c32082ab10ca 0xd7c1bf83a504e6 0xaac42d43a5847e 0xd7c1bf83a508eb))) (q (q (w 0x8fe11f82a7047e 0x36c21afcb6b11d5 0x35a4781437f8612 0x319c43843a58346) (w 0x264a2d3c23f1202 0x133c5f345bf9c7e 0x24047b8895c8ce7 0x159a39dc3f7047e)) (q (w 0x4a4743846b1802 0x2fa442f811d0256 0x24842078683010a 0x13b44bf8e6b0002) (w 0x9cc39d85a70346 0xb6c29183f71202 0x8fc48085bf047e 0x144a235c73b09da))))) (q (q (q (q (w 0x9640fe45138daa 0x286c206867104ba 0x150c2b887f305fe 0x264c4c5827312fe) (w 0xb6c24b891085ff 0x69c7b0840c892f 0x12044168a7d096a 0x417f897509e2)) (q (w 0x262c24b812905b6 0x2cbc23589690a26 0x169c0d183f704e6 0x1cec27689931cd6) (w 0x1a0c4bf89211202 0x1cec2768e3f047e 0x239a17fc23f1202 0x63c449446b847e))) (q (q (w 0x1b224bc8710903 0x49c7ad897f0d06 0x1b611f899310e2 0x92450c8b071641) (w 0x16644e0860b0e36 0x1b541f58e8b092e 0x257417f88c707ee 0x21c44c981271eb6)) (q (w 0x1b611f806d12d2 0x2e7438c85e7193d 0x120409382db1382 0x1b44c5846b0002) (w 0x8fc4c9897f10e2 0xbfc152846a8003 0xf4c00740018002 0x33942aa406d87be)))) (q (q (q (w 0x12067ae89f688d7 0x231c3b18a971979 0x21c2289c8930d8e 0x144a2b3c127141a) (w 0x18441fb89c70902 0x262c4738567118e 0x15c611f82ff0002 0xfdc28982a51ebd)) (q (w 0x44c588e70ace 0x15c425a823f05fe 0x144e62b8a42854b 0x15c627485d31859) (w 0x131a2d3c18f0289 0x3d447ab845b06fa 0x4fc490897f07ee 0x28640c78bc10746))) (q (q (w 0x16fe44985a70e36 0x159e11f856705fd 0x12062b3823f0901 0x1e84059804b0131) (w 0x1c24033856b04be 0x2e5c385877706aa 0x1c84193830909de 0x2eac7a88bb50e3e)) (q (w 0xfdc438819d1bc6 0x283425d892112fe 0x1204152856705fe 0x169c3b1404b847e) (w 0xfdc21d87b90e46 0x257436488930ace 0xa9611f80010096 0x159c35185bf0ec5)))))) (q (q (q (q (q (w 0x4025895d0d92 0x1d2a000c2a5047e 0x39a2025c2d505b2 0x135c6b3423f99d2) (w 0x1e5c11f86f5054b 0xbba11fc95d0d92 0x67442942ff9742 0x187c5b04481832e)) (q (w 0xd522b3c127142a 0x3cc43c45bf863a 0x1c7e76188588c23 0x1cee73582a90002) (w 0x67c1e6868f0f41 0x91422f86be8d1f 0x1664748860d0956 0x302458385cf1aea))) (q (q (w 0x239a122c6c70cea 0xcd42b844ab8e76 0x26bc38e8f808ae3 0x1dbc3b9860d9362) (w 0x1d8e77e80008e77 0xb6c2e0846f1aa1 0x1e5e3688b3a88df 0x283a3cfca0109f5)) (q (w 0xaac3b147f38c82 0x12ae25582a70956 0x12ac000876d1201 0x45068f428ec7) (w 0x1d2a000c7630956 0x182a255c25d04b2 0x30241f58b070b9e 0x166433a86c7048a)))) (q (q (q (w 0x12742678510848b 0x9cc70b887a8ec7 0x3c9c5a68ba68edb 0x233c2e38c18909f) (w 0xc1a42fc1b70376 0x244600a8019001e 0x5124e6c11d1ad5 0x32c414549c99392)) (q (w 0xffc09089c88517 0x26a64d481449393 0x282a4fbcd81125d 0xc4c6ef4a018da6) (w 0x19dc4524a0d866a 0x1a4401e81d2941f 0x19943798a1d0456 0x33820e9c31915e6))) (q (q (w 0x51250ac49f094e 0x1c143a4499b9336 0x28d601e84289463 0x2752521c32317b2) (w 0x228632586751142 0x61a4eac2d305dd 0x12467e4a97813e 0x127c253883a9567)) (q (w 0x2a044d78c889643 0x2cbe0a2871b0e32 0x353a59ec1ff1ad9 0x2d3617a814b04aa) (w 0x2f625aac25d05ad 0x220a5cbc51f039a 0x2d5417a4b9d8946 0x942994b5585de))))) (q (q (q (q (w 0x316c31b8d729743 0x1bc0324ba78b3e 0x2eae1f6835880df 0x398451c4bc18632) (w 0x221a436c86d180e 0x49c51ccde30b4e 0xa3410a82f49787 0xd641898672978b)) (q (w 0x24ec42683ed0a1e 0x45e18d81173a 0x62c0a380670b4e 0x1d4c09381450332) (w 0x2774436414784e6 0x21b625e8127135e 0x1c6443687f31209 0x195c50088f51bc6))) (q (q (w 0x49c0a3890111e2 0xdcc53841478002 0x17163fe85c49787 0x125f3c25d0819) (w 0x1cf63a386eb0e7a 0x195c0008a0110c1 0x30cc5d48b129403 0x8f408d8e5b064e)) (q (w 0x2ca461f812b03b2 0x9cc06e85431ad6 0x2cea5f4c5b305b6 0xac400088610c96) (w 0x4a43754c01828e 0x2c946198e630256 0x2fa43af87651502 0x318c5f3874910ce)))) (q (q (q (w 0x268c35586710b7a 0x9cc43580dd1492 0x20d22dec2db097a 0x219413985bd0e72) (w 0x216c60086d110de 0x16f60a382b11402 0x192c39cc6c51675 0x21d400088611403)) (q (w 0x51e0a382b10b7a 0x16f62518dcd0861 0x2f9e0a380f11125 0xdc400a80190601) (w 0x51a18fc323063e 0x2f9c480432395a2 0x30060938e6297d3 0x10c253dc4bd14f5))) (q (q (w 0xc0a60cc6d31942 0xc4c202840306e2 0x10ac19a833d0636 0xc12616c35706b2) (w 0x10142b48c0b036e 0x10a401a834b0c72 0x30b632b8c2d0856 0x38c5f48c190645)) (q (w 0x6745e94323828e 0x295625e8eaf14aa 0x35ac6f28afd1569 0xc8c5e9c4bd05b6) (w 0x19043cb4323824e 0xc8e5f4832318af 0xc8c00089f717d1 0x3062191c12717a6))))))) (q (q (q (q (q (q (w 0x29524fbc6410f2e 0x27dc47a886d0f8e 0x2956071800111e2 0x190452a879711fd) (w 0xc8e191814717d2 0x1e5e0a380f1112e 0x10ec21e84bb1565 0x2ace2748d0494ab)) (q (w 0x220c5f38a010f2d 0x1e5e0a380f10002 0x280624f84a71ddd 0x29bc5f487391209) (w 0xc8e00083230f2e 0x29be01d80350181 0x40a5f3c3fd0875 0x1b7e06e86df0e1a))) (q (q (w 0x13e462283c10f1d 0x214c0cb8b551c52 0x2fa61ff8eba8e1b 0x2c4a60cc32310e1) (w 0x268c35581d90cc2 0x26c44d789dd15be 0x1c32330c2db097a 0x9cc330876f0f8e)) (q (w 0x21ac42d80dd10de 0x30644fb8865097a 0x51c071800110c2 0x306462b832310ea) (w 0x21843258c190e72 0x20f20a3c3230002 0xebc00a432384be 0x128c52f4661870e)))) (q (q (q (w 0x1ce60d1870d8daa 0x2d4a3fbc74b0fed 0x192c2cc831913c2 0x27de07d8c329347) (w 0x127c589c403084d 0x4243ed4c198c96 0x6440788a82988b 0x319e139812718c7)) (q (w 0x6ec1b884030c7d 0x17345594c898372 0x327e17182809567 0x32c633a82e5045d) (w 0x318a604c6351811 0x18742354c6384e6 0x22e2235cb610542 0x11aa30ec1bb1d02))) (q (q (w 0x109a235c5670c42 0x13a46e745678c6e 0x334e09382be96c3 0x339624f84a71d11) (w 0x2e7c79385210421 0x14862cc86350cf2 0x1432235c12708d5 0x33c08a467987a6)) (q (w 0x34161ef850c99fb 0xa4a168c2d11d45 0x35d453489090c6a 0x12d459742938b32) (w 0x192c3118dfa9213 0x2cbe1b8830494d3 0x26c44d78327189d 0x5240ec87190236))))) (q (q (q (q (w 0x389a4d9c1271366 0x11125b0ce1f16c2 0x13a43b5444589d2 0x313e24484fa8ed7) (w 0x10ac0aa84051b29 0x27c0174d2d9d42 0xde04f8036805f 0x10a4099812f0601)) (q (w 0x21ea696cea11a5a 0x3bc24c4d4f832e 0x359e0c889c08933 0xd625f4cbe90dbd) (w 0x159c34d4d698102 0xcdc1aa45678c96 0xbbc12e89889adb 0xf1c6274db185ea))) (q (q (w 0x16dc19489f0989f 0x1bb41ff843c9c4f 0x9042e14937926e 0x11e458142418d4a) (w 0x31122e1c4f909ea 0x1e3c6d846a5821e 0x2a8e18c8aa2988b 0x168264dc1291935)) (q (w 0x18e458a45a187ae 0x398e6278c449c7f 0x24926f0c1271bc1 0x1e2c39f492587ae) (w 0xd4e18c83528e7f 0x1e2e5f181c11741 0x14de01180250a6d 0x3e4a5d0c14710d1)))) (q (q (q (w 0x39a63a381fb1936 0x26bc603854b087d 0x38fe71f8c5a980f 0xd541d58347002a) (w 0x192c0428aa31832 0x3c1824e6b8632 0x6d40dd8af29d0f 0x128c3258ba69d17)) (q (w 0x3a460878a04974f 0x32c63648cb11bd5 0x37ae1ac8059069d 0x1d1c3758c9b1aa5) (w 0x3a752c2d51312 0x32b2753c3d507c2 0x2f846d84cad87fe 0x2eea754c18f0b4e))) (q (q (w 0xcb45dd4ead85f6 0x7dc1ac4bbb824a 0x3ace7c08ea89d63 0x1b7a75dc29703f5) (w 0x65c5be4ec18196 0x984374874c9d87 0x3b2e0938ebe8e9b 0x362a768c7771889)) (q (w 0x12f40938ecf1bca 0x3b3e16d88ea9b17 0x3cd22d6c69d0b59 0x1a76139825b151e) (w 0xb7e33882df0d51 0x3b4e72d81c1050d 0x2c6c61f829f0256 0x3b5613987671702)))))) (q (q (q (q (q (w 0x30ea76cc4d30891 0x18ac2244ee98b92 0x2be657c841a9de7 0x399a77cc0f90289) (w 0x7fc1b183e10bbe 0x1ef423f86de9e03 0x1b7e06e86e50f26 0x2e044ee88271bd9)) (q (w 0x9cc144840d0ea2 0x147c75a47bd8cd2 0x58c2c388dd16fa 0x19a459986871806) (w 0x3ce40268e5a9bdb 0x1d9c4ee8d6b1652 0x3ec6f688271036 0x3aac46f87bd01d6))) (q (q (w 0x1b5c47588e50cd2 0x23a443d88db0d9a 0x9cc33182ab01ba 0x2dac46d4ded9482) (w 0x126c2874eb59d9e 0x3a442134f03899e 0x3ad46f64e918852 0x23a6f6c6630556)) (q (w 0x6fc5764385870a 0x1b244644aed96ce 0x2eb45bd89229d6b 0x2eb2783c3eb1c9a) (w 0x127433b83eb1132 0x372478382ca9e13 0x2474312862f0d36 0x379c0b7815d02be)))) (q (q (q (w 0xfac288867706ce 0x3c226e4c49d0a1a 0x379e49d8a6d0806 0x379c0008dc91299) (w 0x17da6e4c49d0a1a 0xb6c1798de79ed6 0x2514783c5b504be 0x1964395894b108e)) (q (w 0x2cec1f58bad1726 0x190434b8587077e 0x24fa785c677093a 0x211449989391e0e) (w 0x2eb45c986311e12 0x459d83eb1c72 0x190434b85871e16 0x62c33b836b1b92))) (q (q (w 0x14440d2850d077e 0x1e346b54bad893a 0x28c4047478d84e6 0x6e40dd863e9463) (w 0x23c400088f29b93 0x25340008a6c9e0f 0x3c2e19984489e13 0x350629d82291a81)) (q (w 0x3c2a787c00111b1 0x34a41824f0b89a2 0xc0465f8eda9e27 0x5400c800f19fe) (w 0x3c3e78788d69e3b 0x3c8666280011861 0x14fc76b86390891 0x19746244f238c92))))) (q (q (q (q (w 0x3cde2658bac9e57 0x3b62779c6251de5 0x16ec3554ed98cba 0x942104f3b897e) (w 0x1f4c39180f70296 0x150279ec7c91432 0x5122a0c5910b12 0x11aa010c1490042)) (q (w 0x1bb2235c1df065a 0x26c438e8c430042 0x3a4a79fc76f0ee6 0x840a48bfb008e) (w 0x28a462182a30976 0x1ddc4d88e0d0e3a 0x36f4177876f0ee6 0x134c4c04e93824e))) (q (q (w 0x11464849818cba 0x32466ae81450296 0x73429f803503f5 0x30ee32b8c3a806b) (w 0x11227a0c47706c1 0x1e527a3c303060a 0x19a42c24f498556 0xf1c5c1458585b6)) (q (w 0x1a2433585769707 0xb427a8c48b190a 0x12445df42d184e6 0x6dc0dd8568977f) (w 0x22b432f83391ea7 0x138c26e8eee9eab 0x3d6e36b8b3a9eaf 0x190c29f8e190de5)))) (q (q (q (w 0x32c0148e5a9c33 0x3d2446340cb809a 0x3d7600b800d0026 0x3d7e32a86c51779) (w 0x1e5242bcf5d10ad 0x3d76009800d002e 0x19d4200864b1b91 0x13163db84c49ec3)) (q (w 0x32223dbc4d31e55 0x11cc3464c898cf6 0x3cae184852d0852 0x3400b83331659) (w 0x13941b84b2d8026 0x3d8632e8f609ecb 0x19240dd81b51631 0x2cb420383709633))) (q (q (w 0x2cb658c86490666 0x1a7b3c3331905 0x3da613980ed01fe 0x3d926b7c0ed1add) (w 0x28445654f6589be 0x2ff62508bfc9ed7 0x16bc0dd81b50f5d 0xa9c3ca47af8a76)) (q (w 0x4c00680171edb 0x6d410087ae9ee3 0x348c27947af8376 0xdac1b38c889a47) (w 0x1ebe32187ae9913 0xcbe2a9832f0aa1 0x34422a9cf551171 0x5c4914d1188ee)))))))) (q (q (q (q (q (q (q (w 0x3dc47bac013001a 0xa3448a86869ef7 0x203c07a81c10eb6 0x1a0c3d787c31ef6) (w 0x4c00680170bc2 0x14dc0a5475b9eea 0x1d5c3ac87e30e42 0x14de07a81c1051a)) (q (w 0x1dc438d8b4d1135 0x14fc45483091256 0x6d429b88b515e6 0x67407a81bb036e) (w 0x3dd43ad88cb0c82 0x450387fa8a6f 0x227a3adcaf31152 0x14de7ba85371ee2))) (q (q (w 0x24560dd81b50a75 0x232c3d785890f85 0x4c00680170bc2 0x146c2a9492b9eea) (w 0x1c846f1878b024e 0x30cc3ab87590fc6 0x1f0c07a819d04e6 0x203c4958641122a)) (q (w 0x5c29b85871ef6 0x14de7ba8013001a 0x1d6a2a9c1471ea9 0x6d4009800d002e) (w 0x7ea3adc6410376 0x9543918b011796 0xb6416a88270e8e 0x2d643438aed16ba)))) (q (q (q (w 0x22f445181b7036a 0x20c408491584e6 0x5c12a825f03f6 0x6dc0da8013001a) (w 0x11c2a78ed2940f 0xa8421e81490bea 0x26bc540871d1006 0x1dc43b987751362)) (q (w 0x2cac17a80e70ede 0x49c55d82d9140e 0x19546e48401115a 0x199c30c8669119e) (w 0x2dd43e28645122a 0x226c153880f04e6 0x24ac46585371146 0x17847ba87af0f86))) (q (q (w 0x5c009800d033a 0xa7c52c8ec48a9f 0xb6c7af88ce8beb 0x226a48ac20705a6) (w 0x3d84467492b940e 0x170c74f84b90ff6 0x9cc3728105189e 0x1f142fa8f3f1886)) (q (w 0x378c0a480470c22 0x26c438e8a290546 0x3b143b787730eee 0x228c009800d002e) (w 0x17d6495819d117a 0x184609f8f7b0aa5 0x228c54c85b51a11 0x3d9c71c48bd917a))))) (q (q (q (q (w 0x233c362867509ce 0x200c37687fb117a 0x47c093812313ba 0x17d43b78775023a) (w 0x3dd445189151d8a 0x201449585e10a6e 0x3400b854f0c22 0x10f229bc8570026)) (q (w 0x49c19383f514a6 0x3d542b486db0d66 0x195c10585531676 0x3a2c3e1856f1172) (w 0x6ec0db81b90c8a 0x215c0ce813f09da 0x178429b82a71256 0x5c00680131eea))) (q (q (w 0x2cb47b2844a8373 0x26dc45a811d1632 0x196440289150ade 0x2dd43fd8f551196) (w 0x203c0dc88a9086e 0x4c0068017054e 0x3dd442b819d0a6e 0x3400b87950bc2)) (q (w 0x2ea46e141b98026 0x2b640ba8d78886f 0x22a435e844d101e 0x282c313862b0c8e) (w 0x1b345b584d31196 0x15942b48b990fe6 0x81c0dd81b70bc2 0x215c009800d002e)))) (q (q (q (w 0x14de0dc88b10cae 0x3d4a2a7c3890a21 0x81c2f086cd1732 0x154e32b81b91162) (w 0x203c4548b4910f1 0x215c7ae82a71416 0x154c29b88ad0cae 0x1594009800d002e)) (q (w 0x6de0dd81b70cae 0x6dc40288a31d55 0x14de009800d002e 0x2e044138f330d19) (w 0x282c3e245538d42 0x195442b85890aa6 0x22c429b88cf0d9a 0x5c009800d0372))) (q (q (w 0x5c4658f71101e 0x22d229bc013001a 0x14de2f085370f5e 0x128c6da85ad0acd) (w 0x154c14a82ca8aa7 0x8042f0875b0862 0x22c429b86d3041a 0x63c73241b98372)) (q (w 0x178448a82730036 0x6e445481b710ae 0x34009880f0a6e 0x3400b8f6d002e) (w 0x126c28841b78026 0x340db89228373 0x1a320dbc013002e 0x66417a4201882e)))))) (q (q (q (q (q (w 0x126c1b8441784be 0xfb414744318942 0x14de32c8448851f 0x154e0ec856d1009) (w 0xda41b7818f0d31 0x2a522b3c1b706ca 0x159c6ef856d826a 0xd941b4830306de)) (q (w 0x65c34c4567836e 0xda41b785671d12 0x2aaa2b3c1b706ca 0x9cc71a45ad8d8a) (w 0xc0c32e8c508beb 0x154a308c1b7060a 0x295c5cd8a7d0b66 0x27740db8303060e))) (q (q (w 0x154e16d82f30ede 0x19640db84b51e8d 0x97c78288108d33 0x19643ca86990aa6) (w 0x159c0db83030602 0x154e49186110fb2 0x159e07480f70dd5 0x1846181830106a9)) (q (w 0x15a42b1824f0bb9 0x1d6e3c4832e8d33 0x194c21347af8f26 0x21e63218b048f87) (w 0x3c32451c1210df5 0x248a458cb67037e 0x20c1f948b58c8a 0x45245cc34f06aa)))) (q (q (q (w 0xc0c180842d1e2a 0x22d43ca8283060a 0x6645dc48b5836e 0x202c40880f9082e) (w 0xd5403380850106 0xc043ca88b50f8a 0x13a45ac1b70606 0xa9c40748bd8ade)) (q (w 0x347a45ac923116a 0x22d43ca49158cae 0x24ae1558146916b 0x29626c81a30149) (w 0x80a4dbc4d10405 0x213c6774a078996 0x171c31a867b0cfa 0x10f2427c6cf1c06))) (q (q (w 0x1b245d64a538c32 0xd3c73f8b04952b 0xb5c77187489533 0x2c662bb868695db) (w 0x309a596c10f0859 0x22d25a6c51b1a9a 0x645ccccff001e 0x13345cdc3df1bee)) (q (w 0x1b342888ce90a2e 0xfdc21b86a09753 0x2ee619a8d2a886f 0x2f2e54089b91e2d) (w 0xf6e1ed83e718d5 0x309e32586230855 0x30ce4c982a71209 0x3ba2674c48709f5))))) (q (q (q (q (w 0x8ac0d74cff867e 0x31120d7c1ff0442 0x13d462784b70976 0x1c8439187770fa6) (w 0x30ce61988ea8443 0x109c6e8831903a9 0x28d60208a349a13 0x34246a6c3191409)) (q (w 0x75651a81d50c8a 0x49c5868b950291 0x34266a68b52972b 0x264a6a6c25b1311) (w 0xa2a6bcc8eb0556 0x15bc4c7428b81c6 0x75c28d8c65035e 0x225c0788b5312da))) (q (q (w 0x6f421683090082 0xa2c13986310506 0x1cac7378273024e 0x21d432281bd0cae) (w 0x225a0d7c6450cca 0x21d40d7828b831e 0x25845e081d6835f 0x100c0ae84709783)) (q (w 0x14041ed86670fb2 0x324601809b0a0a 0x71c114896d017e 0x105c42881a51782) (w 0x2a045c08771104e 0x6f40fb81f3161a 0x1b5c4c788750506 0x6bc4b086d3132a)))) (q (q (q (w 0x7ce30d8c02838f 0x1f8c5c08823050e 0xf6e2c48db90fce 0x16245e0c8270d19) (w 0x2c344b684731702 0x26540e381cd146a 0x258436b86d3131e 0x35c20e3c1af037a)) (q (w 0x1dfc1874a358802 0x162c2f784f91d3e 0x15bc6dc8db58a66 0x25440a389790a36) (w 0x74020803d146a 0xa0c0de8929130e 0x1d5c3f188750516 0x178436d87591452))) (q (q (w 0x35e40d781c709da 0x24fc4c98c3311d6 0x36e43c58db49c07 0x51c4bc851b0ade) (w 0x21d41418929130e 0x28a439087570fc6 0x2bc427d478b8eb2 0x36e429985ef0612)) (q (w 0x1d5c3f1851b0ade 0x170a299c7591452 0x1d2c44b8855096a 0x229c3ec82d50272) (w 0x24a44c3853312f2 0x9643ac8a290c8a 0x245a299c40104ba 0x14cc4a848a78272))))))) (q (q (q (q (w 0x105c4288e030f16 0xa2c0de82f505de 0x1b6c540877110ea 0x6bc0e384ed0bc2) (w 0x264c61988eb1af2 0x1bea0d7c96d127e 0x25f40738ea50d3a 0x49c5ca81450042)) (q (w 0x26c4494898704e6 0x39c72d4533935e 0x514150802112fa 0x14cc1398127172a) (w 0x26bc4d8892912a2 0x4e409d87d88a67 0x1e2e2008a2f0d3b 0x1004020803d1ae1))) (q (q (w 0x12d44f68b788083 0x7fc1158855089e 0x1040eb869d0f16 0x6f429984010cb2) (w 0x9544c7896d0506 0x6bc4b282f5046e 0x2a043908a290ee2 0x21d414587510eb2)) (q (w 0x30cc4758d79038e 0xa320d7c93f1326 0x21d40d781bd0f4a 0x26120d7cc331af2) (w 0x396c3718ea50dfa 0x52401080e712fa 0x1dc40e3c2a1028a 0x2a044d889af0e42)))) (q (w 0xb6458687510eb2 0x47434e89511576 0x9cc43a8929130e 0x9cc09381c68a67) (w 0x1c843a889af1362 0xbbc17a82370eb2 0x261c5868a810ee2 0xe3c8751252))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,1396277519539953683),(3,6287759922768338561930628631150596),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(16,1261025489527685125),(23,62871780490838325389951121),(26,73752924623188422783451269),(27,66800826311576018872311944),(28,62870636617056572025143429),(31,7342691439533838475398),(32,1121514519010779269),(37,224857241935916),(39,761166618121920597),(50,7305658333200229924999),(54,123709689569413),(55,7305671852795540676743),(76,1216014784571498502),(82,123708950913159),(83,131401304367238),(101,30830043577577799434821653),(110,67),(111,117661972979867),(128,26296571781038489540403204),(130,207993875794555023565875363844),(139,116558434312327),(140,116560313385109),(141,130857387475110),(150,15976758422209103831069),(163,1139537711398584407),(176,14161494171),(179,240188175866838092727716053004),(184,9408979020803177095330),(185,7674638251220450508936),(188,125908377272518),(211,1013431976714248337),(213,32040223829836485148057604),(214,127008022667411),(215,1144039660751667284),(216,1098996520873787525),(217,626471413245747492231690371241),(219,1335409),(220,9445746397715938058400),(225,1315106069726666756),(227,76772397923228745659088928),(228,1153061707440586897),(232,810742502202318980),(233,5132066198221377685491792622289064),(234,9187469457735447543973),(235,1026919682631049348),(240,1324114369768120326),(244,95668787273862),(245,126455515504774),(249,1711436585461653555),(254,1769972931565568044),(256,14020088505352013258773),(257,1108007568553951367),(258,1040433780048076967),(261,1121527164602957921),(263,4686036006804967432254),(264,102266259734690),(270,1387168612171005997),(272,5699636905115111187588276499513373),(275,76473745681695617137934504),(279,633901773896676362166604251298),(285,6937351638104046737235724407554052),(287,1148557009844699232),(288,7748786679091591283086777245089855),(290,77078356138427325426868386),(291,594274089346039146732810502280),(293,1121523314164293758),(309,756688859970068496),(310,131953274978448),(311,1148557009912176828),(315,18858024980),(320,102266662445202),(322,227796987340456418969676578828),(325,139646432714777),(327,1013430876867133585),(328,12483715221),(329,633901773859782885566607753384),(338,1153061707440578720),(347,15385134030717125541914),(348,105016045502636),(351,238708374114582548),(352,12081062043),(353,38387453493361538668937248),(358,16912982196),(359,1927609366165757972),(360,391847255998668820),(363,1819524075560099884),(366,11474446833129337110590),(367,210015244501051),(368,139103590178928),(371,9371945884229978734734),(376,37783101282031964128542737),(379,1121523316177952936),(381,262474421489161483201370275844),(382,32039670540121858879045636),(383,4685896367175616430100),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246212),(392,1459221259950268420),(399,1031444175731146949),(400,127008023093384),(401,92368641335345),(402,1026937276964839556),(405,5608373195093926363160),(407,886463599641382996314285588558),(408,1468229558850871302),(416,999917328669024391),(418,1040455773166313607),(419,1035945575865442438),(425,1031441426616467592),(431,1121530462734712958),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(447,12544781373947744239636),(449,15053034108739421585474),(450,9887945740058032709636),(458,1035950524204638342),(459,138554573168781),(460,1085493418707820751),(462,13577312604388730724423),(464,13208337187768711651407),(466,9445872500154704396441),(477,1076487318427402390),(493,4612194981816908029988),(509,3689691126247949647876),(518,69822545526804),(520,1139534415213011092),(523,175929443950609),(532,120960574849172),(535,1022438075987951764),(536,1013431426489106595),(539,391859901523468313),(544,15237433991083321770006),(545,1616862093603905637),(546,140202699489448),(549,122060220711062),(552,17114521735),(557,1531276106215890964),(563,98962556485665),(565,468430991934038023),(566,130857387729111),(567,572013783833526319),(570,1121495274603577368),(574,132506520756388),(576,10201341985),(583,382835107532316694),(586,2150173130585465956269840052797468),(587,16644243489),(588,168797668150216573936684183444274720972806),(597,1842034377115516977),(598,13208945174268498165830),(601,138553499295956),(604,119688342092277903713206338),(610,262472306053458114634320543810),(611,311992929976338370547801489474),(632,463918595878305799),(649,77380661434362020106969276),(654,1144051205892194328),(656,633901773933556344464017268898),(658,4612068869479248314397),(659,9445881522749001294014),(660,102762716530385040918093906),(663,279808000370424893023302664236),(665,628919484709629790241281048608),(667,1121518367436062918),(670,129757741613220),(672,6247291677090711927232536865030150),(679,9445746397715266904224),(681,968354193227153521),(687,1400667318371532822),(691,14942245541958624911366),(693,16644120592),(694,123709488152729),(696,140203236384913),(698,34088417525792),(699,309519165997544756919495245870),(703,436900847075852320),(704,4686035996358532907030),(705,572025878461734937),(706,572025879736918064),(710,127008694296791),(715,2271899778577775274351287710793772),(718,13245334264205454065726),(720,127007485730952),(723,1261023840260243476),(725,1135039063399366860),(726,1148557009912258773),(727,1135039063399170220),(728,1135037413527748780),(732,13208377720715449483311),(734,9445872508401511735444),(735,125907370049669),(737,8276094662233603991441753449431069),(738,123321871149532458531799093),(744,9445818463005819134127),(748,1144046262788341966),(749,1080995317645164718),(750,1144046262788145326),(751,1144045712428351662),(762,34088417493014),(774,127254679916875366172639239),(776,729663413110751364),(782,1148554810351706214),(785,140754200461523),(806,1085482421241413648),(816,1076480171736342663),(825,136354543165644),(828,1153045214564942031),(831,74357940935341590908985522),(832,1144052860663341242),(839,508960090381336593),(844,76775866424604137023455430),(846,1144032512986611838),(848,169330495365145),(850,8855396506223854534768),(854,1148554259522642124),(856,279249567726436374),(857,77682892848727232232439986),(863,1153061708313116862),(864,126456656355462),(879,20771337599837721755763337266649415684),(880,175929444114464),(881,1769950938648330244),(882,1787965337157812228),(883,563000536660877332),(884,1751958533056086060),(885,1823994134176776196),(886,1842008532686258180),(887,959366236768223379),(888,4612235516959112183828),(889,1121526064957112516),(890,1139547060267884750),(891,11843318661460032880688),(892,29319919505397767626555414),(893,2435051291319650533380),(895,262460819450183652363227676676),(896,6235476935654773530676),(898,3318029),(899,33852911673054519103692804),(900,3350799),(901,3481873),(902,1139543211977121952),(903,13208337187768711176199),(904,3318037),(905,3350805),(906,25994340200031293565616132),(907,999908529421893767),(910,3449113),(911,92369177976853),(912,3514649),(913,3547417),(914,3219739),(915,3318043),(916,3350811),(917,136905774579798),(918,227806659927749071908561387532),(919,3514653),(920,3547421),(921,130857387319462),(922,3252517),(924,1139543211977121945),(925,11843201526082977316871),(926,551308944146944960352404977147522742009860),(927,2679079),(928,3350823),(929,15237560078127449128986),(930,14352044320389790793794),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(937,154484940881940),(938,169882935984220),(941,983032594112199574789814927438),(942,1148553159339819158),(944,3449143),(945,1153060607929049248),(947,3547447),(948,14499618272979467206722),(949,1148544363783618662),(950,169336065663029),(956,3547457),(957,1121517267924459668),(958,8523395679381877997718),(959,3252549),(960,238057085517846),(961,3318085),(962,3456759802610970293228242346074146392454111236),(964,3252551),(966,572003885477240854),(967,14942340130748496445506),(968,218259904036963),(969,14610298737421724516418),(970,92368775725188),(971,76473081297118850762317849),(972,1878068121400131634),(973,277330608654923736974124138512),(975,1400672816600842272),(976,1441214009675595793),(978,1143983578141630485),(979,117654254436385),(981,4686036011753105244222),(983,487302628465918862921509111511357606953026),(985,3449175),(987,1148557009174143191),(989,12685050031),(990,4686036006802215575572),(991,3318111),(992,7859209291242790887558),(993,990909030104334517),(994,954843394345042004),(998,4169450606599229636625),(999,11364338332985373138994),(1000,1134987379439861884),(1002,1896082519909613618),(1003,1945622115810689074),(1004,1143994578694602878),(1005,1080944183911415920),(1007,3416421),(1008,3449189),(1009,3481957),(1012,3383655),(1014,3449191),(1015,3481959),(1017,17114833145),(1019,277332120402588641210264829996),(1020,2271904730338006202848682145497134),(1021,963850593599782998),(1025,3481969),(1026,1035908187637710950),(1028,1860053722890649650),(1029,684627416702812184),(1030,1008886589873487968),(1031,810728206269186100),(1032,657604719426961424),(1033,13245334269153927553118),(1034,841874491054233257802616971346),(1035,9335065928322052685958),(1036,6247244621162274576897000062631940),(1038,1878069770264682516),(1039,125908377272456),(1044,13577312604388730871825),(1045,1085493419378909320),(1053,136354073264332),(1056,1121523315976626344),(1057,4612068853535994019869),(1063,77077913371531361771659426),(1066,1121518367436087446),(1067,1335320),(1070,175928370511901),(1071,132506654630014),(1078,15238051006223510855705),(1083,9408961006405741690977),(1084,76171514195260165181767876),(1088,119688342092276803664707650),(1095,1139531666433941652),(1100,125908847075538),(1102,1121520016703504534),(1104,9445881522747256512685),(1105,215421515034120604487434420228),(1106,633901773896676373164203933900),(1107,135254628819091),(1109,13208440776058035019846),(1111,1878069770868924493),(1112,114859316620751259287593005),(1113,136349240860804),(1114,80273342496881),(1115,77078356133923176916361426),(1116,72543814246076459075010729),(1117,12987070831176628568093),(1118,51081285320316933118812245),(1119,959359089875525766),(1120,563017030140674077),(1122,37783433336941040001228877),(1124,633902378470248625024578281678),(1126,9482774998799712166054),(1130,8855473082259450224692),(1137,210015244632123),(1143,9445818456959444811983),(1150,15089936610131060293671),(1155,1004416529646256264),(1156,67400824415692776066433044),(1158,13134969048988400787554),(1159,132506654990502),(1160,124809201172684),(1161,125908847091925),(1162,9187519004479382159494),(1163,135254628819094),(1164,238718271262851104),(1165,8276094665860639745236720700375072),(1166,1108007568822427798),(1167,1747442840008957956),(1169,136349240836228),(1170,932341890627543176),(1171,27808430103891370167156756),(1173,9335174024609922359383),(1179,1012738318503066872746860396548),(1188,208915598770235),(1196,14093884498193834369118),(1202,175928370511897),(1205,680077632150585364),(1208,12987070831177568067609),(1214,12618969110132251762695),(1216,1148557008301646014),(1220,222108462866476),(1227,12618036870511105556559),(1228,761198506106298407),(1229,1589788262325731348),(1230,1720444885033271358),(1231,1540282755446382614),(1232,138553499295951),(1233,1139543212245557396),(1234,139654687866904),(1235,13171484234767120597040),(1236,28412966809682178847457300),(1237,28412966809682178847457288),(1238,1148536116574019782),(1239,3383639),(1240,3383607),(1241,71939609054679744297246728),(1242,2287634973514098982932),(1243,9076811512392852299911),(1244,3416445),(1245,194072191795292),(1246,37783433354953239219109968),(1247,7748766872050630666602952947974206),(1248,1261055726567235604),(1249,14093884496544566927422),(1250,1153061708313116883),(1251,140204377366732),(1252,3468379716618840866835),(1253,227057674731542),(1254,170434436784181),(1255,1013432525396541492),(1256,1540282755446104086),(1257,1148557009912430812),(1258,21476401184),(1259,12544348973408069525524),(1260,1148539965200285846),(1261,140202162667673),(1262,3383679),(1263,3137917),(1264,1099008066820137156),(1265,123709488226454),(1266,1098995421160833157),(1267,117112082702469),(1268,1387137825643929625),(1269,1387154318519672857),(1270,1144045712428294318),(1271,98959536431129),(1272,13208364209916567396422),(1273,3416349),(1274,2892061),(1275,11363649242107862032389),(1276,1098995421161300116),(1277,2793793),(1278,311992929939422362203222278210),(1279,9408979025203170083004),(1280,9335047913926496256052),(1281,38387896273767753061204000),(1282,8449559153044570308740),(1283,9076811514592211124359),(1284,139104933036273),(1285,140754200477909),(1286,69823509822537107462357016),(1287,633901773675297423283573186764),(1288,3121461),(1289,508960090515554321),(1290,1139532216055480488),(1291,572004987136548889),(1292,3416405),(1293,4501446951832146821140),(1294,76473007717332334281031812),(1295,132506252247176),(1296,1148553160883421371),(1297,29319919527919614859722784),(1298,1589840494832894014),(1299,1108012517094514854),(1300,3514721),(1301,15385147574503235821645),(1302,2629941),(1303,127008023134358),(1304,262466260059102798556430442500),(1305,3449173),(1306,1121514519011033236),(1307,563012082002665504),(1308,1261131042643951636),(1309,1099002018432434381),(1310,1720444885033402430),(1311,12080848948),(1312,1253428),(1313,1031448574247477381),(1314,436900846270545937),(1315,14899929223),(1316,210015244730462),(1317,210015244755038),(1318,9445872500154973200592),(1319,1148541614467235975),(1320,631425591586668718407550746814),(1321,1540298698364862486),(1322,6936836653536546730996887590084612),(1323,4685968442362444513312),(1324,2629943),(1325,1253404),(1326,120960574922900),(1327,1153054010859290784),(1328,1387155418031357977),(1329,756688860037677108),(1330,14130714927699797540944),(1331,136905640345652),(1332,9445872513349314060436),(1333,571984643688284192),(1334,16980549716),(1335,7674732831760427630725),(1336,262470492037476332793191841836),(1337,16980549684),(1338,84122707067025),(1339,229251731570708),(1340,968383332164452484),(1341,15200689127221835259936),(1342,14093884491596093440062),(1343,13758939272),(1344,3416373),(1345,1955580069388444942356),(1346,562996688168853533),(1347,9335137994716412084388),(1348,135254360342663),(1349,125908376821907),(1350,3137857),(1351,20737032224),(1352,3514709),(1353,76473782561664169179316385),(1354,1148557008301703387),(1355,8191286718314249896081),(1356,76171329727819428086202564),(1357,9335052421375286984858),(1358,9445872500154973159629),(1359,1531270607113969684),(1360,1153061707440586912),(1361,1031441426616230041),(1362,15033639008),(1363,1135039063399170237),(1364,38388006967746293205024816),(1365,140754200223957),(1366,9445818464105330745541),(1367,436900847075967008),(1368,9445746390018014355616),(1369,1148557009912471759),(1370,115465033918152339079282710),(1371,5172633493308612027649046307143830),(1372,85838345315523856779345932),(1373,391847255998726169),(1374,129757741392005),(1375,114362363879557),(1376,37783433305389451108917273),(1377,37783101295547713229389892),(1378,169882936098908),(1379,562996686222671901),(1380,176475173437460),(1381,1711437685778554909),(1382,74357940935342691024781490),(1383,1139547611433173217),(1384,1008859096646098965),(1385,136903560208470),(1386,96723511387633340936585424),(1387,106389051217826614903808017),(1388,563000536660877337),(1389,633902378211998707192077582498),(1390,572025878327214118),(1391,170432825540646),(1392,1067478470241157318),(1393,9445881522749001416894),(1394,69822344118304),(1395,846844688952788749982342742023),(1396,176480005750876),(1397,572025878327312416),(1398,1000371008844342418965220769836),(1399,13154451537),(1401,125909249728676),(1402,37783433305389451108974621),(1403,1148557009912316094),(1404,12545173129390964776980),(1405,9445881522749001547998),(1406,3137847),(1407,4686022485557972975654),(1408,1787965337627713540),(1409,123314603042287727034376258),(1410,76171329727819428086251716),(1411,1139514621721690274),(1412,210565000568924),(1413,4612235510914550038560),(1414,20669964324),(1415,32040223973969267557703684),(1416,13134635782615975370788),(1417,1098999270056042692),(1418,1139544861513105613),(1419,175930383663136),(1420,7707625171273862973942380303433774),(1421,170428463489062),(1422,38387896215219308503482400),(1423,1724931989905834064),(1424,1139547059999383758),(1425,38386973832971928694161430),(1426,3514711),(1427,15033171992),(1428,170432825565222),(1429,216190375977730068),(1430,9002970490152766611589),(1431,65894242622850078675615876),(1432,1148555905367113890),(1433,208915733127260),(1434,4612172460519632535584),(1435,175925081907225),(1436,9150670551779823460556),(1437,140754200461543),(1438,564555066070058200467288162436),(1439,1148554810687758526),(1440,4612235508165301149716),(1441,38386973864499874327928857),(1442,1108003719121903763),(1443,279252317310812180),(1444,391859900382421017),(1445,34088417542176),(1446,108210667240147478122979360),(1447,562996686088282132),(1448,1153054011731607725),(1449,125908377288852),(1450,14906410433264648798240),(1451,77380550699847784177729740),(1452,563017030878871584),(1453,11879637126),(1454,563017030878756896),(1455,1108020213608800409),(1456,9445881516149313994914),(1457,3468379737511440990233),(1458,1144031964371361887),(1459,1711436586065731629),(1460,14020088513050474045489),(1461,140204444647649),(1462,4949474988139360190908788021829652),(1463,98961750958101),(1464,14021056788618216644628),(1465,999887088206897294),(1466,563003285439946777),(1467,1153054011731583152),(1469,125909249466501),(1470,279252317310844960),(1471,1860055372158091323),(1472,3547445),(1473,111225344864159682825822285),(1474,6641584539998488272921),(1475,4686035992510107721753),(1476,114861087508179586827198532),(1477,208915598639187),(1478,9076838540037124710535),(1479,9482747975546707083364),(1480,1157562001888608368),(1481,140754200477925),(1482,3209972179399069605896),(1483,1040457422299537541),(1484,8855419053362740609158),(1485,1080987620258488526),(1486,1139534415614607388),(1487,1139536614974136489),(1488,9334863232799689334808),(1489,609139345632452554493869236386),(1490,1139543212245663908),(1491,1139543211977121997),(1492,9408961005855583207584),(1493,123708212650120),(1494,1153060607929073883),(1495,1108020213407473814),(1496,170432825540630),(1497,1878069769794920477),(1498,27808430166941764950343700),(1499,1148553160883396798),(1500,8523422699331046203596),(1501,124825649627337670323806215),(1502,633902378470275652120437309614),(1503,309511307094012310572627050516),(1504,237502901092444),(1505,507587455961990950708201242668),(1506,11807303344999421444116),(1507,140754468937959),(1508,14020088513050473963612),(1509,1878069770264682532),(1510,1098995421160833117),(1511,1098995421160382485),(1512,12544348967910376710169),(1513,572010484828905494),(1514,170429872652310),(1515,14093884496544566927454),(1516,1031448573777313925),(1517,1540278906014556182),(1518,216190375977730056),(1519,69827377725472),(1520,14942159953224739758086),(1521,10330415389651463372805),(1522,1108007568553975958),(1523,1540282755714834454),(1524,6936816843473492692218193844944900),(1525,1121523316177813670),(1526,9076811512392852299974),(1527,1108009218089869510),(1528,981897982156251301),(1529,9445881521099733999806),(1530,633901470742785174533928779980),(1531,959382182505652377),(1532,1153045214429700129),(1533,12987070831176427241489),(1534,1153045213960839328),(1535,1153060607928934560),(1536,14094852773212156780569),(1537,1711436586065731685),(1538,1121518367436087431),(1539,15237483539476121313302),(1540,9445872508951536099516),(1541,1108012517093875847),(1542,4685909893919564873760),(1543,1873567272162672702),(1544,9445881518900173889726),(1545,1148544913941799047),(1546,1153054011731746992),(1547,130303671771268),(1548,139102919499972),(1549,1013430327111630998),(1550,1148541614467629206),(1551,127008761372838),(1552,1711436586065502237),(1553,1153054011597529264),(1554,1445725306757038142),(1555,9445872513348978516116),(1556,127007552766087),(1557,1148541614467727510),(1558,75264635322571110884180116),(1559,132506252263560),(1560,981901280825409620),(1561,17046683700),(1562,1099010815599329485),(1563,140752589545625),(1564,572025878663102551),(1565,1121527164602982598),(1566,93701196901652660139024406),(1567,170430141284371),(1568,77380661402821424854696098),(1569,170428463259667),(1570,792315781208162599688567537696),(1571,12987079838376621940768),(1572,9408979023553500029150),(1573,314466089898014508338383159316),(1574,9408956492909435797708),(1575,12987016787980898795549),(1576,1148553159339819206),(1577,8523395679379461947524),(1578,936862535100989575),(1579,139104932995303),(1580,140202162667727),(1581,139102516822221),(1582,9408979024651468054709),(1583,136354408882380),(1584,9150693064279865262230),(1585,436878302859436054),(1586,257522057164172478927826354196),(1587,436896996167753753),(1588,1099005318040723589),(1589,1144034165945630846),(1590,7674638256168252833925),(1591,12987016787981436035104),(1592,37783101282034714921271328),(1593,118210855485468),(1594,1589840493758890006),(1595,572025878662783014),(1596,12987070831176964505632),(1597,25503432811),(1598,1711437685778686053),(1599,208915598762076),(1600,106389641581193717604556832),(1601,118211393142934),(1602,208915598639163),(1603,136353871487108),(1604,9408947497255321641123),(1605,633902378359595187678180262094),(1606,127008492937429),(1607,9408979023553701462238),(1608,56497869158021764166160151371535556628),(1609,886471457437845056170932953120),(1610,1135029716073300092),(1611,9445881516150924902576),(1612,13134568226422474448964),(1613,1787976885251268612),(1614,77380661402831873436385442),(1615,1148522920420991122),(1616,140754200355045),(1617,1148550411634647255),(1618,1144046262788145329),(1619,108312969494662),(1620,1026940575633997924),(1621,1711436584051941421),(1622,1540282755445891091),(1623,127008023158934),(1624,77078356151935925822840994),(1625,118207567093831),(1626,1720444884026376251),(1627,1076486769141743812),(1628,76171329655755785862004884),(1629,9408979022454189686972),(1630,77078356138423477673042082),(1631,8043748802220791185540),(1632,9408947495606859612326),(1633,1148557009375109293),(1634,981902380337037398),(1635,136347831246941),(1636,9408947493957323702462),(1637,9408956502805040504967),(1638,1531274456948449348),(1639,279240770760917012),(1640,1117010918779699332),(1641,391842306787057684),(1642,4612172453919945277469),(1643,127008023117960),(1644,136355616866513),(1645,170430141087763),(1646,1585320401323024416),(1647,4686035998008270356512),(1648,119860593524904),(1649,940942028867029695485772079140),(1650,9335061429123894853728),(1651,445704356718466015485331972118),(1652,12987070831176628936736),(1653,1004420928631717972),(1654,1148554810352132309),(1655,1148548762367180998),(1656,1108003719927357575),(1657,15827450544176243048456),(1658,139104933036257),(1659,12987070831177568526368),(1660,1783483730783223852),(1661,1585335794821480477),(1662,810731505945059460),(1663,9076883578784258384079),(1664,25703202848),(1665,69822545526806),(1666,1153045214564942029),(1667,1108018014988288207),(1668,8449568151446926557316),(1669,118211795656837),(1670,114362967720069),(1671,13758505093),(1672,1711436585126076507),(1673,9127469125),(1674,175924880547857),(1675,135254360342735),(1676,114362498031751),(1677,1026937276561686660),(1678,1945608371512672288),(1679,9076838540037124849798),(1680,132504439890055),(1681,29319919527918515213860884),(1682,8855446074960102162568),(1683,15436906723),(1684,13960265861),(1685,1026937277233332422),(1686,73752592523240603670225044),(1687,9002970490152766840979),(1688,428359293447726618612752400430),(1689,29319919527918515347783700),(1690,1080995317645164735),(1691,122060220211335),(1692,127008694263955),(1693,936857587298787463),(1694,112713230590085),(1695,1148550411634393254),(1696,73753182891143742128193677),(1697,9445881522748665798861),(1698,9445881521099734130863),(1699,140204444647665),(1700,1144046262788169902),(1701,12544348966810663755801),(1702,1819512527802212369),(1703,11275083809),(1704,170431214927919),(1705,1396172512689307655),(1706,421967749342159459622477478531062644752388),(1707,7674638256168252850309),(1708,9298240002965606924421),(1709,140202431144134),(1710,12544240884268098854917),(1711,75264709141078651300274302),(1712,1148554810150936802),(1713,4949465080691734459407733284421783),(1714,92367366103125),(1715,10330613578271906013204),(1716,114362363879569),(1717,170432825565206),(1718,113812607926407),(1719,14647097636781151133702),(1720,1121513419298078868),(1721,76473782561672966145056988),(1722,9445872513900143747292),(1723,169330495365149),(1724,17046904958),(1725,1544804499364626494),(1726,572024229194088480),(1727,8296352310013454361379438493581316),(1728,139104932913377),(1729,29319919527919614859411478),(1730,14056855885013754445856),(1731,1134999471584419869),(1732,138549740183645),(1733,572013784035155993),(1734,4686035998008270110749),(1735,2576128491667288936085707345477676),(1736,896308694622478468),(1737,111225344855152483302244369),(1738,7785255666367503343748),(1739,14429511775),(1740,37178048044889095121666070),(1741,37782510954696409709019158),(1742,1099008066954502308),(1743,1121526065091354820),(1744,1108003720128938134),(1745,959366237707739270),(1746,62870636630567370705928208),(1747,1121527164602982497),(1748,14093884491596093177907),(1749,1008927827197329615),(1750,127008023118020),(1751,1098999269787607236),(1752,1819630178902294560),(1753,1121522762394681368),(1755,130857387548838),(1757,29319919527921814218211350),(1758,4612122917624860639254),(1759,14020966716625668907040),(1760,1153054010859307168),(1761,1540278906820018201),(1762,12544222866020157857817),(1763,75566940623003906559590578),(1764,1126035163149123747),(1765,20669964308),(1766,125908847075476),(1767,1153061708514443439),(1768,1098999269653364869),(1769,1121517267790217349),(1770,2535563671855448907461402672087084),(1771,1396185709312122905),(1772,572025878327042073),(1773,12986944727638283100185),(1774,1950076232515371028),(1775,981897982155882520),(1776,10330568523584135995417),(1777,1261061223655587860),(1778,1544804497686716438),(1779,11843318662559812943920),(1780,9076798001593970114695),(1781,13960249479),(1782,1157563659410677856),(1783,77380144812917072418357424),(1784,572025879736639541),(1785,11843246591219194896409),(1786,8892407130847169839230),(1787,123709689569415),(1788,1153054010859307228),(1789,9335174021313602404500),(1790,1013431976714305681),(1791,69825296908320),(1792,140203236540623),(1794,140202162692249),(1795,130857387704535),(1796,9445881514501254799550),(1797,9445881516150522241214),(1798,1860038328989499417),(1799,1121530463808921815),(1800,1148550411231821977),(1801,1878051627853299780),(1802,139102651064525),(1803,1387155418031472669),(1804,75264081897717705106325636),(1805,1153061708313141438),(1806,127008023019656),(1807,1153061708514320574),(1808,1787984030600568836),(1809,127008962683044),(1810,129757741752484),(1811,108203030288100962368938063),(1812,1585320401457225760),(1813,1108003719927685270),(1814,139104932995287),(1815,29058646048),(1816,810742502202318983),(1817,9372026984759949639816),(1818,34088216166422),(1819,1080925486777049109),(1820,633902378359608698477062373582),(1821,140754200354951),(1822,1720444885033295959),(1823,1139544861512999117),(1824,779215655408902277),(1825,1098998719897100436),(1826,14430101639),(1827,127006747459719),(1828,1878068121400131637),(1829,175926021431321),(1830,15101255815),(1831,9445881507354093740240),(1832,77380144857966262831538351),(1833,117111277027461),(1834,73753182891143742128267432),(1835,125908376780947),(1836,1099005318040944804),(1837,30830043577577798159613956),(1838,15385147558008279416877),(1839,131957436235919),(1840,127001042673703),(1841,58492522465415955934092620724577763357),(1842,3136225744847934586905),(1843,1085498366040055973),(1844,28318556918921846706171016535249225577545542762500),(1845,76473044624341178401497241),(1846,4612235510914549547037),(1847,136905774579814),(1848,140200551743650),(1849,72846082459332233862955144),(1850,1121528813467713696),(1851,125908511531156),(1852,125908377297060),(1853,170982581944430),(1854,130305886814344),(1856,1148554810352263394),(1857,1035945575193837702),(1858,5436399685),(1859,65894242622850079749456006),(1860,1008926177124515936),(1861,15369674915),(1862,32040297760945562395926534),(1863,140204713124065),(1864,604183958291965278588077670553),(1865,2535563673064448460006930388295697),(1866,136901345738776),(1867,995408230879887496),(1868,9002970490153370960005),(1869,954809304047886357),(1870,116551789518869),(1871,119687567288493311217205314),(1872,120960574496901),(1873,1396163717401845785),(1874,421967749342211455522458737093282501902340),(1875,132505782591621),(1876,6491064353746599759727484534439942),(1877,4686036006804967145525),(1878,562164749188525324883156363724867061825540),(1879,572017632325853209),(1880,114362364010661),(1881,3813863041891659549596842109608065092389380118),(1882,631425893449107672498691563726),(1883,1711436586065633325),(1884,616566079173800146065191190732),(1885,6678514081137148731528),(1886,95668787273879),(1887,572010484829044758),(1888,25388475337674377253666820),(1889,3578947602616963858461),(1890,1441205211233648665),(1891,1711436585126027349),(1892,1108009217821393094),(1893,572010484829044761),(1894,210015244730478),(1895,17047027775),(1896,1059710829693804739066778370080),(1898,1072086905356173643451552145454),(1899,135805055565988),(1900,1148541614467727558),(1901,132506252263620),(1902,684600475916083224),(1903,227056332455986),(1904,123315119627687931564097602),(1906,1139543212245418148),(1907,12987016787981905371153),(1908,9076883578784258318534),(1909,1441203012210237461),(1910,1099008066954502340),(1911,981897982156111924),(1912,841883854657747412419073966085),(1913,134705074331846),(1914,1135026966690889852),(1915,1144038015041675390),(1916,10330559516384881221654),(1917,83568588398613),(1918,98966247743509),(1919,9003096601389706879145),(1920,9372031483412244439205),(1921,1013430326977495200),(1923,1139528367697461300),(1924,139104865919190),(1925,1108009217821393103),(1927,139102583947432),(1928,1072086299601879153838980743174),(1929,7785462856690447827078),(1932,79167052021785),(1933,13134550211474074664996),(1934,68010121102126211715580016),(1935,8855247886883912065045),(1936,9335034403677772824780),(1937,76473007699328382340202660),(1938,10330320810210796642311),(1939,1085469776657326242),(1940,72844643581776435227148424),(1941,114855811842966642972205093),(1942,1143983581094977621),(1943,633902378359595182179548192902),(1944,13208945174268498190406),(1946,1387164214124494893),(1947,1153060607929049303),(1948,14093884496544566591535),(1949,14093884491595690663998),(1950,13023815693936053395461),(1951,1012731970867714597359175516166),(1952,1010196854899879905402200621122),(1953,136349643087893),(1954,623994323798500117755466940549),(1955,74357129229031411410845828),(1956,1121480429653770372),(1957,136349710737540),(1958,9076883578784056729766),(1959,1117016417277452433),(1960,7707625168553632337382072375427101),(1961,135255433986211),(1963,9408843898519966613556),(1964,76171329727819427079618756),(1965,1121530463808970977),(1967,77078356174462170967818414),(1969,1116961432769306674),(1972,6287759928510883833111845737242630),(1973,1391682112235249693),(1975,767600205018356619458382282774),(1977,228702579736598),(1979,1261083213888143380),(1980,14094708658024953135126),(1982,14647178701573504253956),(1984,846844688952788753830834782215),(1985,255044968012293734397450125334),(1986,34155954870289456265691158),(1987,309514329408786528776199782420),(1988,123151745032217),(1989,172884213794315999365151217887529065201710),(1991,9445818456959310471328),(1994,1153054011597365424),(1997,1135044006637436952),(1998,633898146307475206246034358448),(2001,27808503967456346931142676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c213838906b1 0x7dc27284df18d6 0x71c4a8840110aa 0xa2c32281bd0a66) (w 0x6bc0e68d7910ea 0x264c49f8c3311d6 0x71e483844a835f 0x113c22f83b3063d)) (q (w 0xa2e32f840118a6 0x197c2b183b90891 0xed41dc844a8a67 0x1e2e5c68d1e8dfb) (w 0x241e32f833f17d9 0x3e3a4c2c6531a5d 0x3c41464af18942 0x2616202898496f3))) (q (q (w 0x10b25c6c3a31d19 0x16443464bed8806 0x49479282609867 0x1d240fe86eb0e9e) (w 0x34be17a82ef046e 0x24726bcc19305e9 0x1b5c2864db58996 0x190c72c4db987b2)) (q (w 0x396619c8eda9c07 0xd62596c31b1659 0x18e429f4e7f8c0a 0x10aa769c31916a6) (w 0x3b6e32984050216 0x4b63e9812d0f91 0x30ea771c38107f5 0x357e28f8e6f1abe)))) (q (q (q (w 0x3c1601e80d30605 0x9cc0c780f1168d 0x292c1d386a69e1b 0x3ac02689dd0dbe) (w 0x38d4249876f0052 0x2f7c1778b7d168e 0x3c34334827315ca 0x1b3c64b46df85b6)) (q (w 0x3c562d18f94992f 0x20fa78bc4bd19bd 0x7c40434f258106 0x18e4479844f00be) (w 0x82c0a386570236 0x1fcc48285b311aa 0x3d5609c8a2e9e67 0x51c40788f3080a))) (q (q (w 0x15bc46888f900ea 0x200c4808f330bf2 0xf3405485e10eea 0x23dc16d87a104be) (w 0x2414694835702f2 0x49c59145f98fe6 0x101462d8cbf11e6 0x1641a5880f1832)) (q (w 0x1fcc482885b113e 0x51c4794b23864e 0x1f45914f338672 0x234447b831906b2) (w 0x17e479988f90ade 0x17e61e6885b0336 0x316c1c589e111ed 0xd2447c83f30ade))))) (q (q (q (q (w 0x192c2f08f330756 0x12f46cc8a029647 0xeb442a88f3024e 0x316c06784731172) (w 0x203c2028e57084e 0xd5446a807d00ea 0x23dc3f98319120a 0x23e42b7890111a2)) (q (w 0x280e32584ed0bc2 0x385464683ad07e5 0x2c8c501814711e6 0x66c05484ed0bc2) (w 0x17e4480419b90b6 0xccc007419b8336 0x112460c85f9997e 0x240447b86590632))) (q (q (w 0x385464688f90ade 0xd62501c89f0802 0x2a8c18c819b1e4a 0x23e42b788d111ee) (w 0x20fa551c3350756 0x39ac0bc819b07ae 0x23e42b788d111ee 0x29040a3419b9546)) (q (w 0x306471f8eee87af 0x66c2b788f70632 0x280c47983d711f2 0x36c789419b8c96) (w 0x1bf429983af00be 0x369c28f8beb0d32 0x2ee206dc3390cb2 0x158c34c8363075e)))) (q (q (q (w 0x13e42f88ec487af 0x4744e58c750ede 0x18e42248a2f096a 0x216c0ce82db07ae) (w 0x227c19c80db1482 0x241448086590bc2 0xb0c2f88a569407 0x10c04481669547)) (q (w 0x46477e8157090a 0xefc2fc8a9b10fa 0x7341ac85a50d22 0x154c18e807d157a) (w 0x112422682030272 0x10e4788f07113e 0xc740e685f91e45 0x101c2048305162a))) (q (q (w 0x12d40218a470c72 0x216c0ce82db1546 0x15bc4688a4111ee 0x23d450188f911aa) (w 0x19943f986d3120a 0x3c1c4808a730cb2 0x39020b3c5e1113e 0xfcc2d781ff03d6)) (q (w 0x242f084ed0336 0x66c6b188f48337 0x23e42b788f7157a 0x21542248c8d1a2e) (w 0xe2432c8645113e 0x374c18d807d06b2 0x117c2fc419b8802 0xd641c4819b06aa)))))) (q (q (q (q (q (w 0x227c6e9831b00fa 0xe24777419b8802 0x23da501c45f075a 0x23e41c9856f1c4a) (w 0xd6419c85f903ee 0x109c22f8a03069e 0x2a8e3228401113e 0x24142d982db14ad)) (q (w 0x233408d825f0332 0x2aac04181f1107e 0x233619c82ab10b6 0x46c6528b3d1a91) (w 0x356c067855300be 0xeb45018eef0856 0x32bc19c88cd06ae 0xc4c47b856f11f2))) (q (q (w 0x178425a8aa30632 0x23da466c6450802 0x33c47c8e770ade 0x301442a8f47191a) (w 0x234252bc659113e 0x292a466ca57119a 0x16cc70d4a579612 0x2c8e5748d789547)) (q (w 0x2d6459ec61b1c69 0x2c4e3228b129773 0x2342221c4431155 0x1fcc4814c758556) (w 0x1bf40ba8514997f 0x12e43378bd68dfb 0x1e1e3c387890ed2 0x22ac3c4ce2f0fe1)))) (q (q (q (w 0x1e2616d87889ac7 0x17e426f84070085 0x23dc2a88519162a 0x3c1c44f83271ac6) (w 0x154a021c40f02ce 0xd4227806f0812 0xa7c12a883f023a 0x1de43b382f30f42)) (q (w 0x14640ec86a7106a 0x15442ab861f0c2e 0x241416d865914ce 0x2bf456f4035997e) (w 0x187c30b854d0d4e 0x324c3d7406f85b6 0x1d6c3a3454d98de 0xbcc65a8f3b04ba))) (q (q (w 0x1f4c3e3877913ba 0xb6c60685b90a9a 0x1bc01a88f68aaf 0x1e2402185570a36) (w 0x23ec47688f911aa 0x38b447f81670002 0x32fc48282db0cca 0x196453388d10556)) (q (w 0xd6481840f1e0e 0x3bbc2a98d3d107d 0x12d426f81391426 0x11242278a891a2e) (w 0xce406d83d70c72 0x241444f82db006a 0x38b447f8659197e 0xd6481840f1e0e))))) (q (q (q (q (w 0x674021cc7510b5 0x2b3c47a4035806a 0x103c7838659006a 0x113a01aca671206) (w 0x38545f284df0bf2 0x374c407406f8802 0x2a2468b81391402 0x100432c889f00de)) (q (w 0x1be01a88f11206 0x22644e78df91149 0x282c316863118b6 0x299c48186d30946) (w 0x216a01ac03511e2 0x32fc48282ab1b16 0x1bc479892b11f2 0xd447a88d11206))) (q (q (w 0x4ec09c8f46806b 0x2408a406f98a6 0x59e09a82ac81b7 0x155e1ec83e51ddd) (w 0x16e628885170996 0x1d6e59d86291d01 0x189c19983391915 0x1b342698b6b1de6)) (q (w 0x3c2c77747898cb2 0x196432284011476 0xf5c31c8ec88f43 0xce432c85e10a46) (w 0x38ca3d7c58d0f42 0x2fac23681e303e2 0xce42f087af11ee 0x32623d7ca41055a)))) (q (q (q (w 0x273e2c4892b8ade 0xc9c19c88ab11f1 0x1954608820a9403 0x2b3e3228b3a9427) (w 0x339a56fc3c113f9 0x216c47988f107ee 0xcbe3c3832e9823 0x34c22684690c7d)) (q (w 0x36431f4469819e 0x10ac21684630516 0x197c327840108d2 0x197c67f428b8a3e) (w 0x166e2cd8eec8f0f 0x3bba629c99b09f5 0x4d448e4c9387a6 0x26b64e289ac996b))) (q (q (w 0x2d024e2c3891925 0x271424d88f11dfa 0xd43348a4108e6 0x377441349c59202) (w 0x3bf408e818f0d12 0x126c48e88f110fa 0x19a4520885b08e6 0x23cc6498659006a)) (q (w 0x24041c48a03138a 0x2d065298688938b 0x23fc47b82f1107d 0x11cc73a8b9307da) (w 0x1af416980350a0e 0x2714482865508c6 0x21f40c785051406 0x23d44808a4110b6))))))) (q (q (q (q (q (q (w 0xbc647a83891926 0x141e1d783ab1359 0x1a144f886210a51 0x26e43f48c3d053e) (w 0x1f243e387671432 0x23dc0cf84fb0fa6 0xfbc4788643107e 0x23e471c8aab0cca)) (q (w 0xbc423983bf0672 0x1af4169836b006a 0x47423186b90b66 0x240432a8a03123a) (w 0x1a12294cd5b064e 0x1ec43b389b9187a 0x195401a843d0f72 0x2cec32284b2935b))) (q (q (w 0x13b448080350d06 0x95c3a549c585e2 0xd841798c851b7e 0x95e3bc89b9115e) (w 0x288c3e987c90976 0x22be0cf83f709f6 0x191441f88f711e2 0x38e46a383ef0c86)) (q (w 0x23ec4768327138a 0xd41788473077e 0x1af4169845506d6 0x280c23189010caa) (w 0x19324e2c52911e6 0x23ec4768e39115e 0xbc401a8473077e 0x1af4169845506d6)))) (q (q (q (w 0x280c23189010caa 0x347c09384748c9b 0x11d671d86650c52 0x1d6c47f8589135a) (w 0x280c32a84730c9a 0xfdc4808035138a 0x1d7a326c52911e6 0x22e415183091c26)) (q (w 0x18a42b481d903d2 0x1d6c59d8e3b08ea 0xbc4276838908e6 0xfdc16989010caa) (w 0x1f4c12b87c888eb 0xfbc41f819f09f6 0x11d447c8e390652 0xefc47d88ed0c9a))) (q (q (w 0x11541b582f108e6 0x1af435c825105a6 0x23cc50184630caa 0x240401a89c50a52) (w 0x95c50588f084af 0x2e4a12bc9010caa 0x95c47b44758caa 0x3a4a12bc90108ea)) (q (w 0x11cc5ef4529833a 0xd412b89050c9b 0x22be178819d1202 0xd245cc4731665) (w 0x26b63e389dd1c7a 0x23cc4e2c6591969 0x119c42d84fb135a 0xefc12b8905115e))))) (q (q (q (q (w 0x24041788a0308e6 0xe2417884ed095e 0x95e48080350d06 0x119e32c84010891) (w 0x38f2457c99714e1 0x26b623984bd163e 0x11cc5a98c7111ed 0x21f40cb88ff08c2)) (q (w 0x241436586830966 0xefc01a8eef135a 0x13b41c482571202 0x8846b34b1f85e2) (w 0x2c7c0718c7510b6 0x1b2c47f887d032e 0x23ec47689ad120a 0xd41788473077e))) (q (q (w 0x21e2110c2571202 0x95e5a983190c72 0xd434189a10441 0x88617884ed1202) (w 0xdac1d584670951 0x271442d44a98712 0x28d42594879833a 0x1f4c3918de301c6)) (q (w 0xd2423983bf09f6 0x216c2308449023a 0x196443c891d138a 0x88447984a91dde) (w 0xd434182f109da 0x8861c48a031202 0x16d43f489dd137d 0x11861e68ad685e3)))) (q (q (q (w 0x203a254c70f1aa5 0xac587470f8272 0xc642fc834e90f3 0x4e445a49ad9c2a) (w 0x280e2fc844a937f 0xce428f824f0ad1 0x17662ec85dd0cbe 0x72256bc07306a1)) (q (w 0x134c75a41c987da 0x1ee03d8d94961f 0x153258fc4e71209 0x1974647454d988e) (w 0x112c523870e98e3 0x31c2647c4b518eb 0x1aa2638c5cd09c6 0x8b404b42418482))) (q (q (w 0xd1628f8344845b 0x1aa628a82210a21 0x23fa471c8e314e1 0x1a0c55586db0f5e) (w 0x2332649c6a3006a 0xa7c30f85510336 0x20d441787670fda 0xc9c08e82db1d9a)) (q (w 0x100429b885511a2 0x235401a88ff0cd2 0x1e820cdcc9311f2 0x1a8c36d819b0996) (w 0x66e55580350d06 0xc0a29bc22106b1 0x119c6028855019e 0x67466f80348f43)))))) (q (q (q (q (q (w 0x28fc42d887d0916 0x2aac36b88f5006a 0x3742466c4b50336 0x227c46687a10c9a) (w 0x23d40ce80350802 0x28fc42d8aab0dae 0xd2326c6450336 0x28fc42d819d17be)) (q (w 0x23d4326842b08e6 0x1914555819b0dae 0x4ec387419b8802 0x1c3e11e87488c9b) (w 0x11c206dc01101b5 0x3bba01fc427007e 0x2402466c4cb09a2 0x189c238419b8336))) (q (q (w 0x324e33d8c8a947f 0x350a65ac645084d 0x94457d4cbf8d8e 0x94633a86bd045e) (w 0x10046e987a10ef5 0x192c363825099bf 0x33fe3f48f3099cf 0x2e2269ec6691cd9)) (q (w 0x2e7a5c4c7df1372 0x3e6c4744b9f8a3e 0x15a41a58e029a87 0x195c28f81f103ee) (w 0x1ae433e8f269aa7 0x1894660467d8c26 0x3c44424cc18c52 0x65c7364d6390c6)))) (q (q (q (w 0xc3e012830e9b2b 0x366607882db05a1 0x107420d837d07f5 0xfee2058acc86fb) (w 0xc0220ec40b0cfd 0x1f6a33fc53f17b2 0x19fc0e787db916a 0x6dc46141cf8ca2)) (q (w 0x218400088628cff 0x2b1c07e8b4e97b3 0x377618f8538958f 0x2642292c3f70a49) (w 0x384e49d89011ec6 0x25326eec64f1bb9 0x10b270dc93b0002 0x3382719c40301b6))) (q (q (w 0x248a71dc49b0942 0x2afc0e84e3f8212 0xc4c1f083589c83 0x8dc1bc8a709caf) (w 0x321417a82ef0d1a 0x1cfc0f043799b7e 0x217c46141e18662 0x62c5504331836e)) (q (w 0x6de0db82e08e7f 0x1b0a170c64f1b8d 0x12b63338617095a 0x86617682190d0d) (w 0x217e24d84a11075 0xfdc093855f0545 0x187630e867e8abf 0x3392461c6411e11))))) (q (q (q (q (w 0x87c1c24aa18946 0xe162a18d5e843f 0x2a523adc6cb0eb5 0x6d47824a95899a) (w 0x271626f89c4836b 0x341258ac6491629 0x195c2b14ce58942 0x281e2038a069a0b)) (q (w 0x29a2147c1a5051d 0x19147694a698da6 0x141e27185069abf 0x14826e3cdf11d55) (w 0x191461641b7836e 0xa4e32182928a43 0x14ca616c62b1961 0x197c0374533867e))) (q (q (w 0x78602881e080df 0x3c723fbc5790fed 0x193c7484cb186e2 0x74e32181d29be3) (w 0xf5a5dfc0f3177d 0x3747b443d78cae 0x39b60cb8e629cd7 0x18421bccc7f06f1)) (q (w 0x21ea609cc1318d2 0x3e44814e81958e 0x3a044684e9190e6 0x106c63f88789d03) (w 0xc542cd48798832 0x241454288968b37 0x3a4e26d884e98ff 0x1592556caad16ad)))) (q (q (q (w 0x196c31a8b310486 0xd8426082408487 0x32c2120cee10ffa 0x39643c3858d062a) (w 0x115c34447878bc2 0x3bcc12844578cd6 0x2aba3fec4d30d92 0x1bac1398e5d1312)) (q (w 0x286420c802b0202 0x360c3e4812b0252 0x120c1fb8cf71a66 0x4063348bc88057) (w 0x289a557c31d0a7d 0x3ba2513c65f0a3e 0xc1400a8b050686 0x10b44c283930806))) (q (q (w 0x3b321a1c51f0852 0x34060c782db1a02 0x49c6e18b8d0875 0x10ec25d81e0971b) (w 0x370a0f0c1271b86 0x10ee2a585491af6 0xd5a0dcc4cf0371 0x7fc2ef454983e2)) (q (w 0x2d5c61183b90b62 0x2cec617817903f2 0x18c43228a3b07d6 0x3c3444a41799416) (w 0x63c44a4d3385b6 0x34d40ba8e749af7 0x1af46158f0b0672 0x189c3158ef30d72)))))))) (q (q (q (q (q (q (q (w 0x265436684d316d6 0x1d62699c6591a66 0x5d435e4cf399e6 0x3aae0ba8c2a9cb3) (w 0x196442a8db50961 0x34ce6998d429d6b 0x2d2444a4ec994ce 0x191449e8a671da7)) (q (w 0x23a47648f9b129e 0x3b267698d4294cf 0x1fbc3b388311ef1 0x240a3f8c2db0fe2) (w 0x20c647482a71a66 0x34ce0cc825f162d 0x49c15385f51205 0x23a4418894f1a86))) (q (q (w 0x20c66a182db1af6 0x1b3432a8a670cc9 0x34aa418c831132a 0x287a481c34f071a) (w 0x1b340e44d7b9562 0x100c24d88988393 0x3a966a88ea49da7 0x284e36585c71425)) (q (w 0x3b8633d84e10d79 0xd2764cec91321 0x23a47648991054e 0x1bb474f85c29d93) (w 0x2172082c1050dca 0x10246154ee985a6 0x32bc4414eed8262 0xd845818ce89dfb)))) (q (q (q (w 0x246e48d84bb096e 0x35e2674c6cf1bf1 0xb5c79c4f0584be 0x27744dc8b671632) (w 0x1e3c5aa876f0ee2 0xb5e23f84930cd2 0x34623a2c745123d 0x67463c491f867a)) (q (w 0x16cc3348ecc9633 0xc9c69f811b120a 0xd43d8882d087a 0x346625e858296cf) (w 0x3b841338f151ddd 0x227c3658e1f15b6 0x26bc7c04d3f8caa 0x1f4c3e387670e46))) (q (q (w 0x26243a585671236 0xb6469f88ff146e 0x346448282d305aa 0xfdc2418bb511a2) (w 0x6745df802b096a 0x23b447d8035024e 0x34fe13c8e348057 0x3c1e5148f3f1235)) (q (w 0x3b14358877703b6 0x76e0ce812704b2 0x18340938f070eed 0x6744b2876f0ee6) (w 0x49c01a88ed11f6 0x1ac6093873a8c1b 0x2f6c14f473b85de 0xd825edc9b1135e))))) (q (q (q (q (w 0x26e42c783a308ae 0x3cfc5ac8e0d17b6 0xbbc30d876f0ee2 0x23b447d873b1c6a) (w 0x216c4f78127006a 0xb6c482473b9482 0x3b1632189ef96d6 0x1c04478864513dd)) (q (w 0x23e476288f70ade 0x24124f7c73b11f6 0x1cec16982db167e 0x1cee46889ef0cae) (w 0x1ac479f849306c1 0x62c43e82ef17be 0x12d426184c10d52 0x241409382db0b06))) (q (q (w 0x23b447d86451a8e 0x1b5c520885b006a 0x3b324f7c73b11fe 0x157c3b38547106a) (w 0x49c1fb843b0546 0x1fd42b9443b85b6 0x19a43af8a2b0f1e 0x2d9c5158e8c8a8f)) (q (w 0x151c15181d900a2 0x49c1fb88ff11da 0x160c26084c305b6 0xd4334843b11f2) (w 0x23f22a3c8fb0e02 0xa7c1208ecd04f2 0x1d9c51588330432 0x1ec4592876f1036)))) (q (q (q (w 0x10f45ed855f0f72 0xb6c261843b0a8e 0x1cec47686690b06 0x23c438083f7006a) (w 0x216c09388fb13de 0x227c74942419482 0x904482873b11fe 0x1b942b38ef08877)) (q (w 0xa6c10c87470e92 0x15143cc827b04f2 0x26e450c81df03ba 0x187c551855883bb) (w 0x9ee15182a105a6 0x77430d86671edd 0x1fbc21d88f904f6 0x1ed43bc87670e46))) (q (q (w 0x23b46e187b90f62 0x1cec47f86d7006a 0x27bc478870107ee 0x290442d812711f6) (w 0x77612089050caa 0x2b8413dc1f91845 0x1b5c5c983eb185e 0xc9c4f7873b11fe)) (q (w 0x90448281dd0caa 0xed45ab41dd91a2 0xa6e31386b88483 0x1a0c1b58a0b0961) (w 0x23342868659006a 0x10ee0ee88f30dae 0x118c5ef8e591209 0x11cc75a843b1dde)))))) (q (q (q (q (q (w 0x2334354850d0316 0x23cc32c80350d06 0x287a21dc6d703ba 0x9ee1c6839304f6) (w 0x1b5c13d84d50a19 0x10ee0ee88f30876 0x23422a2c6431c1d 0x5bc238443b8876)) (q (w 0x36d42038e0f0c4e 0x8842ab88cd0b72 0x196436b843b07ca 0x24120b7c1dd11e6) (w 0x2e4c47b87890b0a 0x20fc12f80350cb2 0x23cc26a86a9034a 0x10ee0b788ff03ba))) (q (q (w 0x11322a3c49117bd 0x233420485578c9a 0x23dc18e83150aa6 0xd5c1ac8a010676) (w 0x34cc41f83ed0106 0x20d441787790fda 0x1ebc46a88d11d9a 0x10ec36689050cd2)) (q (w 0x23cc32c816f11fe 0xd4520885b03ba 0x154c08c8d5882df 0x178466f847101ae) (w 0xd620eec4070556 0x193421dc31d00fa 0x247433d81dd0442 0x3d5c44f833b0bf2)))) (q (q (q (w 0x196432186650db6 0x5bc01a86830bc2 0x2c1418e8c7483bb 0x3d5c0ee84490c72) (w 0x1a0c2f086650db6 0x5bc32c8643006a 0x7dc1c5853c83bb 0x157e18a8a7f069e)) (q (w 0x15ce55e838b0875 0x10243ae81dd0c9a 0x157c19d85730aa6 0x190c33286db03ba) (w 0x19640b780350d06 0x102422641dd8bc2 0x34322b9c64d0aa6 0x2c7c2b9458580fa))) (q (q (w 0xd4193833b0886 0x1b6c33245738cb2 0x112c22784e70c56 0x15cc47c45b98cb2) (w 0x15ce32685b90672 0x5bc01a86830b0a 0x16e60ee88f70bc2 0x5bc01a86830ae5)) (q (w 0x77447b85738bc2 0x15442db8c448c3f 0x1de44dc87e91a22 0x364c40388010ffe) (w 0x23e4193851b0ade 0x187c03e832106aa 0xe1c41f819f04be 0x23ec1b985b907c6))))) (q (q (q (q (w 0x16240b788f511da 0x67e01a81dd11ee 0x11c416086630c7d 0x19ec20386590442) (w 0xd447c8443120a 0x1a1464f84ac8443 0x198c3f488230c7e 0x23c43ee87e30906)) (q (w 0xd64184831b1932 0x3d5c33d8e390442 0x101c2b78443120a 0xce42fc88f91a4e) (w 0x23d444f83270666 0x16242f0865902de 0x67c01a81dd11ee 0x2c62110c07d0016))) (q (q (w 0xaac3f2885b1452 0x5bc47a856f1932 0x1b6a1c3c0350b12 0x18e433284491eae) (w 0x5bc01a86830c52 0x356c00745b78cb2 0x16dc10583d70ba6 0xefc478838711f2)) (q (w 0xd541ab83090636 0x5bc47a807d0442 0x67c0ee88f70bc2 0x67e0ee88f70ae6) (w 0x77642d819d19ed 0x113424184b514ad 0x24140cd864d11e2 0x196401a816f11ea)))) (q (q (q (w 0x88619d880f0812 0x102411084e70aad 0x88632c833b101e 0x3d5c0fc83e11bdd) (w 0x282c3218ef31a36 0xe1e32c86cb1a8e 0x20cc51482ab03b9 0x66c6478a4911e2)) (q (w 0x8841c389050cd2 0x23fc01a816f11ea 0x230443e419b833e 0x23d401a82db0cd2) (w 0x3a9c2c241dd82de 0x7147944221801e 0x1af417186c11ce2 0x18ac62c822109ba))) (q (q (w 0x1b2c3ad8d470c4e 0x2403e81dd120a 0x227c0cf88ff0336 0x39e20cdc8d10cb2) (w 0x2bca0cfccb503aa 0x75631c8a050066 0x38c03385370851 0x23d40ce8de30292)) (q (w 0x66c479812702de 0x886370874a83bb 0x1c8c3bb87d31236 0xb5416c81dd0e42) (w 0x24146a388ff0c1a 0x23b447d86451a32 0x6740cd88f3006a 0xe1e184816f11ea))))))) (q (q (q (q (q (q (w 0x23c424181271821 0x67409f8035070e 0x66c479816f11ea 0x396c5ea8a54870f) (w 0x336a29bc7610f66 0x24ac29b83ff03c2 0x77418c88f70b12 0x52401088f112fa)) (q (w 0x1834093802b05b2 0x23d40ce803511da 0xe1c0cd88f302de 0x1d8438e87b311fe) (w 0xb6411041dd8fc2 0x1f2c48d860d05aa 0x23ec47f81dd0ee6 0x66c479803511da))) (q (q (w 0x7760b788f5033a 0x2f6c0a4832d0df5 0x1e8c01587230a52 0x3a420c80f70f5a) (w 0x23c424183f71f0e 0x351c3ad864511f2 0x23ec0938d19120a 0x5bc47a819d11da)) (q (w 0x7741c3819b11e6 0xe2c720402b806a 0x380c6cf8b050456 0xae0158042806b) (w 0x10e06f82c10c7d 0x376a06fc5a30c1d 0x19d436e416f8916 0x77645c850e8337)))) (q (q (q (w 0x786245837909f5 0x88621f802105f5 0x1ba2015c02b1201 0x65c0f0437985b2) (w 0x8c61188c16870f 0x33121ffc36b1925 0x155e1c585378756 0x15ce5ff87631989)) (q (w 0xd521d1c3a30aa1 0x47c6aa455180c6 0x281c4db80148b0b 0x196c33d86bc8b47) (w 0x16e6242893c8b6f 0xaba306c6d51539 0x33e2157c15500fe 0x1c440818c3f05b2))) (q (q (w 0xa40e187370e6a 0x1936322842a8c3f 0x198e27284df1951 0x379425e89d11c69) (w 0x49c5e946a9833a 0x29c412c85968d83 0xe9c2f285968dc3 0x267435382ed0d0e)) (q (w 0x2e044ee8771104e 0x31322cbc7511502 0x3b2449e46e989c6 0x13741ff4701929e) (w 0x1cde241841a8e23 0x1c0239dc6690f55 0xf470c475d9e1e 0x1d8618c8b5315e6))))) (q (q (q (q (w 0x287a25ccb010971 0xfac558839500b2 0x221400088828ec7 0x360c30c8b1c8f33) (w 0x3dac5bc47ab897a 0x1ed672687da8f5f 0x1f6a3e5c02917d1 0x4dc09886a50362)) (q (w 0x197426e891c8263 0x1a962488ac48363 0x278a3f2c4a114b9 0xcdc1a747ed8272) (w 0x1fbe66e8c90866f 0x34a23fac03106b1 0x2dbc74d47ff8672 0xc041a748078056))) (q (q (w 0x20fe2658df8901f 0x216e241848b1105 0x24ca43ec03106d1 0xd0c6cf489f81f2) (w 0x388c18c8b7b052e 0xd0e28f86430cae 0x6245ccde705e9 0x2dd449c441d883a)) (q (w 0x3cda466c86f131a 0x186c53b48d18da6 0x1a1a46acb5d0ee2 0x1b3446d48ed8c36) (w 0x51c369894091e3 0x23d6418895e91e7 0xaa2dbc4cd0b6d 0x97c45c48f7854e)))) (q (q (q (w 0xd5418d88b491f3 0xce40d6813702a2 0x18e43c548b5995e 0xcfc26889070896) (w 0x188430c86f091f7 0x23b647682888de3 0x1eb45488b81104a 0x1d4e3a9814291fb)) (q (w 0xf5a47fc3bf1b59 0x65469e49018672 0x1f7c4dc8ce2832b 0x18e451749058b12) (w 0x27461f58d7a936f 0x1a1c239858715a9 0x2e043b888271666 0x27be33483eb1502))) (q (q (w 0x46a03bc07703f5 0x1d40f283570c02 0x172419f811a9403 0x2594546899c8b93) (w 0x1c845738b8c940b 0x123423d89b1135e 0x1a8456c87510eb2 0x3b241fb812701f2)) (q (w 0x31fc7644a078002 0xa9c4a883f70002 0xd5c3008d4894bb 0x2454127805714ef) (w 0x3b22127c51f17d6 0x23aa4ebc00113ae 0x115c0f04a5d94ba 0x17845ba8b9083c3)))))) (q (q (q (q (q (w 0x67408e848e88af 0x115c4808639145e 0x2974153802b081e 0x19045ba899488af) (w 0xa9c01584571676 0x34e43ec44578a3a 0x3bdc694835700ea 0xce422b89610b1a)) (q (w 0x29da22bc8eb14ba 0xbdc5138d5303c6 0xce422b83851726 0x1a721c2c65714ba) (w 0x24fc6578e1d0636 0x117c6354457870a 0x2d141dc842b13f2 0x1f40f887d90236))) (q (q (w 0x100419c845700ea 0x24fc32b8645191a 0x6a40c24457870a 0x5fa247c45f0936) (w 0x11c467e84cf0352 0x10140ae848f0c9a 0x31ac1dc818882ff 0x10ac1898cfd01a2)) (q (w 0xd3a247c405084e 0x225a326c3130712 0x263c2c4825f1646 0x123c239864d1bea) (w 0x46c31a80a702fe 0x388c4b686450ad2 0x1d43ec81f1035e 0x66455d82d300fa)))) (q (q (q (w 0x265443a808310a2 0xaac22b8951028e 0xe1449f82a70056 0x1c84167417f8cae) (w 0x32d407184730286 0x6640bf834b1ae2 0x20c3ec8851080a 0x49c033807500fa)) (q (w 0x25440a3899510ea 0xa9c01582ab08ae 0xbd20bfc385127e 0x26c43b882a11332) (w 0x63c4f487511502 0x2544093817f112e 0xac43a827308ae 0xe140d782a70556))) (q (q (w 0x9f4085829882ff 0x10a408982ac870b 0x5fc47544579d42 0x123e15a8a7082ff) (w 0x36ba480c4b717cd 0x246c69749998c8a 0x31ec17a82150e96 0x1c84514876f050e)) (q (w 0x1d944d88a811372 0x3d4073819d0ebe 0x1a1c1c1868894bb 0x26bc63d8a530e96) (w 0x1c6410a84bb1372 0x2e545ee89ab0e36 0x396c02380510292 0xb6416a8a5d0542))))) (q (q (q (q (w 0x67409380dd1576 0x225407a80e704e6 0xa0c3cb80f10a86 0x9dc6f14047827e) (w 0x76a023c127008e 0x37448d874b05b2 0x1ddc6df4051833a 0x76e38d87211372)) (q (w 0x1bea13bc2d51a7d 0x8406e8529187e 0x1d9c391814912fa 0x1443e389af0fa6) (w 0xe0e093819d04ee 0xe0c16c873d1311 0x26bc0a4802112fa 0x1f4c3e387670e46))) (q (q (w 0x67413b80dd00a2 0x11c47b4051824e 0x1cf6155886e8707 0xb8c6ef8f2716ed) (w 0x284c15584e109d2 0x1cf436585c710ee 0x2912171c5430c3a 0x3b5430f461d84be)) (q (w 0x37412e82e904b2 0x163c370461f8ece 0x9743468c850b12 0x2d1c0148c9a8dc3) (w 0x9cc06e8b7d1c6a 0x1c4c00281028e7b 0x17142fb40058e82 0x208c30f80051006)))) (q (q (q (w 0x163c59a868d032e 0xa1c0148767090e 0x40e1398b810512 0xd846d881970009) (w 0x12ec25b81030f1e 0xa43b3877901ba 0x9cc5c08289050e 0x217451b804a8207)) (q (w 0x1de4002848b032e 0xa2414380290ece 0x39a2002c2731702 0xb5412a825d0106) (w 0x37417782f505b2 0x6f43b3877910d6 0x2e0414482870052 0x187441b848104e6))) (q (q (w 0xb8c43585430206 0xd5a025c17f0706 0x11540418359141a 0xefc1e68b03106e) (w 0x3742a180050096 0x21840bf886b05c6 0x13bc21c40058706 0x1624601868d0c32)) (q (w 0xd5c18c832710ce 0xf3441b808306b2 0x22ea025c861077e 0x40e1c188530902) (w 0x46c171c66106ad 0x12c08145c586aa 0x143dc87d3104e 0x1635182a70056))))))))) (q (q (q (q (q (q (q (q (w 0x4a45c085410e75 0x160441a82730256 0xa9c16d8e3d0056 0x140bf84bd01ba) (w 0xbb411a8ed4800b 0xb6c46088528097 0x40e3ad817f0cd2 0x40e0818c571a85)) (q (w 0x2d1c01480eb0e29 0x38d402682359d86 0x374429848115ca 0x16b40bf82db04e6) (w 0xac430814710c6 0x1be273806e828f 0xbd441b825500ed 0x1a3441387791e0a))) (q (q (w 0x10412588670b12 0x139c0378449172e 0x1a8c429848b032e 0x218c2008aab0db6) (w 0x13b443088570cae 0x40c43781471a86 0x350c00282a70556 0xa9c081886f028e)) (q (w 0x16cc76640058556 0x206c0ec89dd0aca 0x1de3348b3315ba 0xbb4775861f050d) (w 0x9cc3bc8b8105de 0x1e442c788808207 0x1f5c63e86871496 0x1dc0818827106a)))) (q (q (q (w 0x3742a183f50c72 0xb6c3de866904e6 0x202421a8d6a8207 0x209c40d85190ece) (w 0x11cc599807714ae 0x19a413981030856 0xac16d87bd01c6 0x27e424d8dde8207)) (q (w 0x218c20089070ef6 0xb6c3de80e30206 0x1b3443788f502fe 0x21947ad8a0b0da6) (w 0x21840158645000a 0x195c15582a710d6 0x4ac01486ea800b 0xa1c1448f351312))) (q (q (w 0x2e0458d82a119b6 0x40e13980dd0ece 0x1ef20a3c0430311 0x134735424b85b6) (w 0x15062418c38886b 0x28cc143852b0831 0x1a3441388211702 0x26bc11d45818b12)) (q (w 0x8ee413881b0ece 0xfdc4298a8511ed 0xaac5ec886310e6 0x35aa2d6c005081e) (w 0x12d408e86ab15fa 0x113e16d8449089e 0x3b74002461f8b66 0x360419588f48e27))))) (q (q (q (q (w 0x9cc002871310ca 0x1e22195c2a70056 0x2b0a389c5ad0eb6 0x10541768ecd0bce) (w 0x219c3bc89dd10de 0x206c4108f5b0faa 0x18a428c851f104e 0x19a416d80771666)) (q (w 0x9cc32b871302fe 0xa9c01580050dce 0x10d46b547138656 0x31dc59988270ece) (w 0x10d414e471585b6 0x1d9c14ec273053e 0xcac3738827086b 0x16b421982a70056))) (q (q (w 0x1d6c437473b800a 0xc246cf88670b12 0x186421a87ad0832 0x1cec34686890b0e) (w 0x1c4c432871502fe 0xa9c015832b0dce 0x10d600285ad0866 0x162430c881510cd)) (q (w 0x209c34686890b0e 0x190c6ce473b8f5a 0x1d062c3858910ce 0x219c2c088ff0be5) (w 0x16cc20c83091c06 0x195c33386190d86 0x200c4108a3309ce 0x6f43a0868d1046)))) (q (q (q (w 0x9cc39d8b81050e 0x10d41698a1310de 0x10cc373871502fe 0x1c4c43280050b5a) (w 0x1e46153802b0656 0x387441b807900dd 0x16b4184852b1052 0xe9c2fb406f90ae)) (q (w 0x26f427d84c905d2 0x1efc0378ccd1606 0x37479a89890e96 0x28cc16a82d910d6) (w 0x28a441188031042 0x6f43a0868d104a 0x9cc39d8b81050e 0x10d41698a1310de))) (q (q (w 0x10cc373871502fe 0x1c4c43280050b5a 0x1e44153802b0656 0x16bc10981aa80df) (w 0x147c701853b071e 0x6f403788670c86 0x21bc39d8b81050e 0xb4c16c82d51426)) (q (w 0x219438a817f086a 0x1a0c37380ff0e26 0x1413985ad0866 0xcac43582a70056) (w 0xce430f811a80df 0x4b427d41ab8cae 0x21ca096c8530902 0x4b2174c06f0fe6)))))) (q (q (q (q (q (w 0xce40418357077e 0x5fc16d868f106e 0xa9c015800505d2 0x21cc6c088650656) (w 0x21ba002c5ad00de 0x1bc43980051c5a 0x236c002c2ab0b5a 0x4b6002885880df)) (q (w 0x1452174c2db02fd 0x174c704432b8a9e 0x68c1958ce0886b 0x1b342db843509b6) (w 0x1417488db05a6 0x154c790432b825a 0x128c00780150032 0x11743a14435894a))) (q (q (w 0x11761d387f70ff2 0x235c03b849114b5 0x3d6c505817f0c52 0x9cc47286d70eb6) (w 0x1bc6c088f50cae 0x2392264c005025a 0x132401586471eb6 0x3282264c00500de)) (q (w 0x23d463e88dd1bda 0xa1c79c80ca8a57 0x2e044ee8d6b1652 0x14ac413881b0ece) (w 0xaa401582730f7a 0x132406e85430cd2 0xcac0378d8111ea 0x21ea065c005025a)))) (q (q (q (w 0x2b3c46b832b99aa 0x9cc65088dd0b12 0x5fc36682a90056 0x360447a84c90196) (w 0x1be096806f000a 0x147c32182a90069 0x32e09a8c82806b 0x2cea264c00511b1)) (q (w 0x2412295c8410c52 0x26e42c48b891e56 0x20430180c88a9f 0x1bc3218da71676) (w 0x91c1128e548aa7 0x147c04082a90192 0x2372040c0050c86 0x154c0404247800a))) (q (q (w 0x20609681a1048e 0xaa46a085fd072d 0x369c28f86431676 0x20446e806f000a) (w 0x2060968683000a 0x6221cbcc0b1851 0x1adc0218301025e 0x17f436d86b50d5e)) (q (w 0x13b4701853b1c46 0x1bc6d3851f10ae 0x195c15486431676 0x138435b81888aa7) (w 0x38f45f8817f02ba 0x1d446cf89dd062a 0x74409782870456 0x154c19a8303037a))))) (q (q (q (q (w 0x9cc1cb8d1f014e 0x195c59d82a90056 0x4b43418857000a 0x1bc6d3851f0c86) (w 0x154c18e8abe8aa7 0x1404088dd025a 0x190c3008b3a8103 0x51a2a9c06f1b4e)) (q (w 0x1ad435786b700b6 0x1b6c5f589150f16 0x2cec15483190692 0x147c6d38553006a) (w 0x195c04082470c86 0x1a0c03784ed000a 0xd600288d9025a 0xb4c16d8a1302fd))) (q (q (w 0x1f34135408180de 0x38c07f80ed0476 0xfdc373868d0b02 0x1bc00285430906) (w 0x162413984c9025a 0x65c52d4147806a 0x1a3431c8bcc8477 0x1dc42d989b91ac2)) (q (w 0x97c1e682f51172 0x3a135c64500de 0x1e54687831b17da 0x15c453a8133025e) (w 0x1411d826b107a 0x2f02099c64500de 0x21ec11dcb810916 0x1b6a135c0e30512)))) (q (q (q (w 0x1bc2768acf0266 0x51c46b826b0d06 0xd403780050b12 0x4b4154802b04e6) (w 0x51e58886868267 0x4ce002813311c9 0x31dc41a87790095 0x5fa025c0dd1c7a)) (q (w 0x150c025826b8eb6 0x204264803500de 0xd6099812d1482 0x14ac31c8c510db5) (w 0x1432b88410672 0xd4341806f09da 0x4ce4db88408097 0x21ea264c0051d29))) (q (q (w 0x204037852b90ba 0x12a2a9c0050096 0x8f422e45718eb6 0x26743538f3506e6) (w 0x27144ee8a8119c2 0x21643b787710b92 0x31dc2a981d911c2 0x9cc2b8817f0cd2)) (q (w 0x3742a184c90056 0x178401a806f000a 0x235a040c04b0102 0x1dc2fe84831bba) (w 0x147c6d38ca1138a 0x31dc0ec88dd0b92 0x195c154802b04e6 0x12c01a806f000a))))))) (q (q (q (q (q (q (w 0x9ac00288590102 0x1fcc6a140358096 0x3c8203bc0350097 0x1b6a040cef503a6) (w 0xed40408b150b36 0x369c17b8ca1049e 0x1432b86430a3e 0x237401a806f09da)) (q (w 0x1403b812d0552 0x1d74201876080ef 0xd403b851f0552 0xbdc1238005025a) (w 0x23a203bc005048e 0x942040c035000a 0xf8c1ac41d38d8a 0x1bac16f8aec848f))) (q (q (w 0x3ac3b7804d13ba 0x2b9471a81c1037e 0x65c76182ff05de 0x1bc06e88e110f6) (w 0x1b140bf82db000a 0xaa40158273159e 0x12f44728077025a 0x5fc504800500de)) (q (w 0x1be32b8acf0d8a 0x236409988b50261 0x14504812d00de 0x1447486570c8a) (w 0x4d40994035806a 0x1415680351e1e 0xaa01ac0810506 0x1401a806f9d2a)))) (q (q (q (w 0x3b3c5a1887a800b 0x12d401ac8db11ae 0x210419c86390892 0x1b4c32b82a7000a) (w 0x1fcc0bf86471676 0x61203bc2a71e1e 0x2c62040c09d05ca 0x1f4c20c8dc31d0a)) (q (w 0x1c643918a19135e 0x4b61fb84830e36 0x1f1c20c8d131631 0x29543d889af1432) (w 0x3a4096814900ce 0xfdc0ce8bb501ee 0x1409385430906 0x236401582a711ae))) (q (q (w 0xac03b8701054e 0x4c61278c3a825b 0x34a20c2c2a711b1 0x2e1c43d406d80da) (w 0x1dc38082a711ae 0x5fc002802b030a 0x4c60988d2a849f 0x93a135c18f177d)) (q (w 0x2cec153812d11e2 0x1ffa096c02b0c8e 0x137c36d880d1d4e 0x93e273813b0272) (w 0x31646ad832119c1 0x272c0a4817f00ce 0x33dc3e987c70e46 0x1447488d7033a))))) (q (q (q (q (w 0x12d4099811d00ee 0xa9c42086390892 0x31203bc6570672 0x94e65285dd04a6) (w 0x3af45ad824d0189 0x15404382530236 0x36b41ab81310722 0x23ec280850300da)) (q (w 0x236c7ad8b6b0b1a 0x4cc31c844900ee 0x4fc09688410672 0x191c59d82a7000a) (w 0x323203bc02b0cae 0x3c0c00a40c589aa 0x14042818edb0fb6 0x4b64f38a3b09fa))) (q (q (w 0x16c1ab850b05cd 0xcf402f805703ce 0x34cc59b883880b7 0x20d43bc88e50646) (w 0x4c633483ed1d9a 0x19a438c89dd1d99 0x50c09388d883cf 0xd5c0c5806703ce)) (q (w 0x46c2d981310a1e 0x126c21580e300b6 0x4b451d833d002a 0x2dac0bf82a7018a) (w 0x1dc7ad8d811062 0x1401586471676 0x3b6c24d801880b7 0x28ec7ad805b0fb6)))) (q (q (q (w 0xac03b89e70c8e 0x26e408088dc80b7 0x2840f44101905a 0x2242050c11b077a) (w 0x19a476681011a02 0x13f405085b30203 0x1f6c0438edb08e6 0x2cec1538005027e)) (q (w 0x19fc6c083431062 0x191c5b5817f1eb6 0x28619a83d306ae 0x402096c5090775) (w 0x252c44282b305ae 0x8cc0938211128e 0xa540c580950286 0x10ac28780e3052e))) (q (q (w 0x175c1dc81e7025a 0x15c136811b0b66 0x19c050891f00aa 0xe6c1e9833506ae) (w 0x28ec4f385ab00b6 0x20c459d800501ba 0x3d6c33f8d810686 0x3143238b6b02fe)) (q (w 0x16e01582a700ee 0xe5c29081130609 0x25620286390cae 0xf7c1e98df71d0d) (w 0x128419a800e8143 0xe5c04a8305122a 0x18e420184050142 0x195c7ad867f00b6)))))) (q (q (q (q (q (w 0x1dc01582a70c8e 0x1ad4053818680b7 0x1b6c0d48d610d6e 0xcd400784a71a1e) (w 0x4fc1828915027a 0x191c59d82a7000a 0x101420084030c72 0x302c1aa40958cfe)) (q (w 0x180475c40c5867a 0x3c597410187c2 0x6a405382e6825b 0x1e6002813f00f2) (w 0x1e43e88d190ff5 0x4fc09e820b0b96 0x221a03cc17f000a 0x1e4053c8f51bb2))) (q (q (w 0x5fc275810106b2 0x25419a8c570d96 0x101421180c5122a 0x1431c84030802) (w 0x195c3238b3b054e 0x3b2c198407988e6 0x1f0404ac80d0ff6 0x406193842d130a)) (q (w 0x25619380950605 0x13ec12a80af1b49 0x26cc3b787c705e6 0xb4c0ba817b17b6) (w 0x195c75f817f0d86 0xa9c46c811d000a 0x1bbc46d8005033a 0x117c23184650ab6)))) (q (q (q (w 0x25413e801907f6 0x40418983490696 0xc9c19a8339067a 0x195c32382a7000a) (w 0x40603c89e708e6 0x4ca098c2a711b5 0x5ee15388d90272 0x23920f3c2db0f55)) (q (w 0x142126c8e11b62 0x238447288e9146e 0x5fc3628543033a 0x14093819d03ce) (w 0x6740f3817f0eb6 0xa9c23986471676 0x29ea129c005024e 0x94c0bd426d90da))) (q (q (w 0x1e043e9417b8262 0xefc1d684fb0d86 0x46c0ec805706ae 0x94e70085d30c6a) (w 0xd5c15183bf0f3d 0x1b0c0ec805705a6 0x1e7c15042b38236 0x1acc1cb8271077e)) (q (w 0x3492138c1d90aba 0x524033806580ca 0x60216bc7d30e46 0x247c1ab81a900a6) (w 0x9c416b84fb077e 0x117c23184650566 0x1d6c09f89f9002a 0x49c136817f04a6))))) (q (q (q (q (w 0x195c59d8473000a 0xe2403883f284e3 0x142038c34f06aa 0x239447488e11866) (w 0xefc27d87c91372 0x1094138805506ae 0x1b143ed825300e2 0x49c136817f0eb6)) (q (w 0x2cec15380050a86 0x1e44f384730c8e 0x16c0bd86570202 0x3872028c02b00ee) (w 0x15422f811b05c6 0x1e540998c8d19e2 0x195c4f382a711b2 0x1c40ce805080e3))) (q (q (w 0x5ec0808079000a 0x236c015807700b6 0x14602d802b054e 0x1c602a805f0b89) (w 0x1203cc31b08ad 0x19842b14101833a 0x10ac21486390806 0x13ec3628d8682f7)) (q (w 0x1c8c43687d302fe 0x94e0028d670e32 0x94c46c84011511 0xefc0bd80e310f6) (w 0x4043238b3b054e 0x1d6c472417b8cae 0x94c75783cd02fe 0x1441e887b11b2)))) (q (q (q (w 0x4cc08d85b3054e 0x148402a805701c6 0xa9c0bd891f06ae 0x4c408086471676) (w 0x15c183891480af 0x15e15380791db6 0x15c19c833d0129 0x16c0288edb00f2)) (q (w 0xac153800500ee 0x304111809680a3 0x545cc4057818e 0x1de053800480b7) (w 0x1e6093819d03cd 0xb0a02dc01900b5 0x138c57d40978b76 0x124c6c740a78ba6))) (q (q (w 0x4b600a812c8183 0x238406e8e6d11c9 0x1c8c3e987210eee 0x12dc23c8dba8263) (w 0x5ee33488c08267 0x79e4a7888505b6 0x1dbc38c8eeb0289 0x6160c2802a8447)) (q (w 0x97412c85e911c5 0x31bc27d8b171e76 0x3740ce82db188e 0x94e41687c90ee2) (w 0x3992138ca2509e9 0x117c02d42b385a6 0x1904137869b0587 0x1fba137c6750d8a)))))))) (q (q (q (q (q (q (w 0x7a216bc191090a 0x175c5f581ed1c62 0x7a60288283076a 0x2d1c08f80f51cb5) (w 0x9cc06e82db1c6a 0x127c253805a85c7 0x221416d8f0c85cf 0x17942f3890c85e7)) (q (w 0x1f7453583550a32 0x272c0ec81f11c0e 0x6ac15684b50b66 0x3bf4646844f023a) (w 0xb6c786889118e6 0x40413986570a86 0x1b140bf82f30802 0xa0c3cb8c57178e))) (q (q (w 0x4060028051027e 0x2f1c78686c505d1 0x14400281011106 0xb6c78688868203) (w 0x1b4c0d5c6c502fe 0x1440028101178e 0x2034145831e8203 0xb9c1a28b971332)) (q (w 0x100428f8533055a 0x2f1c36988f312a6 0x1441418005027e 0x2152145cc570cfe) (w 0x3c3402842e9896a 0x5fc444800505b6 0x331217fcbc70d8a 0x354c0f48c191c3a)))) (q (q (q (w 0x1e5c7118319162a 0x1409f80510506 0x369c1568b9f0a3e 0x1409f828b05fe) (w 0x24b20f4c0510506 0xa0c62b87970bb2 0x1fcc002813f00a2 0x24c46c0892f1b4e)) (q (w 0x2faa145c10103d2 0xa2c19f83af0a92 0x360449782ad1b4e 0x4040f4892d1262) (w 0x4fc02882830f2e 0xb6c7324101800a 0x1fcc0bf819d03d3 0x14080805104e6))) (q (q (w 0x19040d58b3a8203 0x3604080800500a2 0x35246ad805a8203 0x78c1ab8601075e) (w 0x11b4513855f1aa6 0x6ae650833905ee 0x102c02184b308e1 0x195c582805b0632)) (q (w 0x1abc70081ab0202 0x304c28f8d610d6a 0x328415686431aa6 0x1409f80510506) (w 0x39f46cf40438cfe 0xab46a98043062a 0x1441418005027e 0x10e65081010db6))))) (q (q (q (q (w 0x354c6508e7f1b3d 0x4fc0288283055a 0x180461d428b800a 0x9fc20e42f78692) (w 0x25400b8ba304ff 0xa2c17b839706ae 0xab46a98c691dfe 0x6ac021859b1a0e)) (q (w 0x195c321851f1942 0x140288283027e 0x79c0ce826c8087 0x14215847300ee) (w 0x9b63ad817f0202 0x67409384bd1351 0x63c36f428b83ce 0x23d417bc957110e))) (q (q (w 0xce413680e30516 0x4040028051064e 0x9b63ad817f0816 0x15a40f8860106ad) (w 0x4fc156826d1a0a 0x2cec0288283000a 0x2dc0c0426d8cae 0x36416682330172)) (q (w 0x1acc1ab8d250582 0x7b40f881ef040a 0x15a434c8d1f0d6a 0x40402882831a0a) (w 0x102c0088b3b0cae 0x1d544f440b784da 0x250c44280b98b12 0x221a0f6c94f1296)))) (q (q (q (w 0x2e64ad89530172 0x11cc0f6838311ea 0x1acc35a82c108e2 0xab436d8d610d5e) (w 0x1441398283027e 0xce42058101000a 0xc9413685ab016e 0x2c59d80430202)) (q (w 0x2e00c865704fe 0x32d4216829107f5 0x281a05bc40b0cae 0x7be497894112ae) (w 0x11c102cb751259 0x40402880050e02 0x307c0f88e1c84db 0x9b613681ee8523))) (q (q (w 0x4fc2a182ad0522 0xa460288283000a 0x6413f800b016e 0x2b346e9400b8cae) (w 0x150c13640b78806 0x356a13fc051000a 0x34aa17fc27f0672 0x9b218fcd050c02)) (q (w 0xbfc36d831f0672 0x150c1488325001e 0x14459d80430202 0x2f40c1426d800a) (w 0x18042b083f303f6 0x82c03b817e817b 0x117c01e80bd1ac2 0xb0414082bd08e6)))))) (q (w 0xd642018cb5085a 0x1f4007831b016e 0xce419e813d012a 0xab40058b3b0202) (w 0x4fc32b80510506 0x3bc26d000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,16711999512),(3,6287759922768338561930628631150596),(5,616567892562529568008147927187),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(16,1261025489527685125),(21,1474612),(23,62871780490838325389951121),(26,76775054641729462975840281),(27,66800826311576018872311944),(28,62870636617056572025143429),(31,340322912878049595222002457726033773895814),(32,1121514519010779269),(33,136904701681888),(35,1040384846075437081),(37,140204443664408),(39,761166618121920597),(40,16711999540),(43,62871669612198455084646532),(45,131956026753228),(50,594278926303831313549450346631),(54,123709689479301),(55,136900472373272),(56,1040451373978804359),(59,616567892562529568008147927239),(60,572010485164728345),(61,950348592085876873),(64,9408839372927153684625),(74,571996005891846866384056254489),(75,314470925711982435748956061728),(76,1216014784571498502),(80,8302016733900568805522),(82,123708950913159),(83,77380661434359820211380431),(92,4868342873238773051986500800364569),(96,172884213733441533455185046529712706650141),(98,1108012517094359175),(101,118211393142937),(109,98966248267911),(110,67),(111,8892402614602286104749),(128,16980582631),(129,15975357804924149080102),(130,263407994123709836569747424195309331632810708187529220),(139,116558434312327),(140,116560313385109),(141,130857387475110),(150,981900731069595794),(152,84935894021741149860511773),(153,3579078225696647258134),(163,114861087508179586827198500),(176,14161494171),(179,118209580957847),(183,12987070831176628543513),(184,9408979020803177095330),(185,7674638251220450508936),(188,42540448221153679781656253800086290601),(189,572025878662856733),(191,139654688727166),(194,136903559659572),(202,4686035998008269840401),(205,9482775009797043257568),(207,75264081870705454264778920),(211,1013431976714248337),(213,136904701681879),(214,127008022667411),(215,139649050722388),(216,140202431144086),(217,626471413245747492231690371241),(218,896314743211597958),(219,77380587638373577205080233),(220,1153045214363558048),(225,1315106069726666756),(227,7933032305682778603656),(228,140204444491921),(231,594280438199043157025853948038),(232,810742502202318980),(233,631425893781221133864861925538),(234,69218862436280206116585609),(235,1026919682631049348),(237,1265580220942229536),(238,114856254898136418119311485),(240,63145470000283397004522633042554257437),(243,1135024762365157462),(244,4685855829830966444057),(245,126455515504774),(246,5111761500255745268242517825306649),(247,67707742059701984010084377),(249,1711436585461653555),(254,1769972931565568044),(256,14020088505352013258773),(257,1108007568553951367),(258,64685353331873199203721241),(261,1121527164602957921),(263,4686036006804967432254),(264,102266259734690),(268,14020966716627682312237),(270,1387168612171005997),(271,1207024624592855044),(272,3813808562814048273380929668880884341988835346),(273,124522790793945286000713750),(275,76473745681695617137934504),(278,112162870763652),(279,633901773896676362166604251298),(280,15905955972),(282,132043848905071366095416627176370281308166),(285,1391681011582771229),(287,1148557009844699232),(288,633901471333108000992504938695),(289,77078282337941328869294242),(290,77078356138427325426868386),(291,112713096372360),(293,572025879736524820),(294,1819630187425628192),(295,636377351042725873916476317792),(296,633902378470275654318923940002),(297,1030004500249650748743716872217),(299,76171514195260164309352596),(309,4612077878326159679510),(310,616567892562529568008550596812),(311,77078356174462170498187452),(312,38387453493361539474243616),(315,3959685142),(317,9445818456959377580201),(319,1121523315842400468),(322,227796987340456418969676578828),(325,76170222414195669382406164),(327,123709823836305),(329,77380587629366377950445736),(333,9445881518900643741918),(334,93694924242954495826526229),(338,1153061707440578720),(343,74960042364633607356711057),(345,7047039071265789050905),(347,15385134030717125541914),(348,105016045502636),(351,238708374114582548),(353,1080986520948162764),(358,16912982196),(359,1927609366165757972),(360,391847255998668820),(363,58492928527080002236423593118786592788),(366,11474446833129337110590),(367,210015244501051),(368,75566940564456010818404530),(369,314467599542448821707028504582),(371,1139542661952872654),(372,1121514519010656351),(376,124826276857169123924820030),(377,963840145017446425),(379,8264713370900474798105),(381,262474421489161483201370275844),(382,32039670540121858879045636),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246217),(392,1459221259950268420),(400,127008023093384),(401,92368641335345),(402,1026937276964839556),(405,6198669018099163242546),(407,285879038751113741322322270426359037289875089757143106),(408,15503483006),(411,114363102429319),(416,999917328669024391),(419,1035945575865442438),(425,1031441426616467592),(431,1121530462734712958),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(444,1751958533391728684),(446,841829452995864751357164568580),(447,12544781373947744239636),(449,9187518973136522108953),(450,9002970478057132163219),(451,7708187255893969360900892949757981),(458,1035950524204638342),(459,1108012517094457479),(460,1085493418707820751),(462,13577312604388730724423),(464,13208337187768711651407),(465,108202919607636519910367311),(466,9445872500154704396441),(491,628948804444721802568881832134),(493,4612194981816908029988),(509,74357940935342691024519315),(511,77380661402831324217852123),(518,69822545526804),(520,1139534415213011092),(523,175929443950609),(532,120960574849172),(535,1022438075987951764),(536,1013431426489106595),(538,9335065932723857768561),(539,391859901523468313),(541,125908041408645),(544,15237433991083321770006),(545,4686036006804967432262),(546,140202699489448),(549,122060220711062),(551,74356870952116171274305589),(552,17114521735),(557,1531276106215890964),(560,106389641527148872808505361),(563,1121518367436087494),(564,609140252142318315476731732115),(565,468430991934038023),(566,130857387729111),(567,572013783833526319),(570,140754603155685),(574,132506520756388),(576,10201341985),(583,2150158270771006118244576347389979),(586,2150173130585465956269840052797468),(587,16644243489),(588,168797668150216573936684183444274720972806),(596,108210298305266003730644999),(597,1842034377115516977),(598,7261734061884462672133291944763462),(601,138553499295956),(604,2576128492272046993798199070875652),(610,262472306053458114634320543810),(611,311992929976338370547801489474),(632,463918595878305799),(643,1153061706769506511),(649,77380661434362020106969276),(654,1144051205892194328),(658,4612077878327770497053),(659,9445881522749001294014),(660,309517049934625056153189687313),(661,175933135527998),(663,279808000370424893023302664236),(667,8043744301370278731862),(670,129757741613220),(672,572025878663061589),(674,1121528813736173783),(675,572025877857304605),(676,114362498228391),(678,267919558568477607174841064820129082938210620164030496),(679,126038375674401963643830373),(680,107763347816583),(683,8744738593318865789014),(691,14942245541958624911366),(693,16644120592),(694,123709488152729),(697,77380587521265141942583382),(698,34088417525792),(699,309519165997544756919495245870),(703,436900847075852320),(705,572025878461734937),(706,421967749342159459622477478531062644793348),(710,127008694296791),(715,420610109544316316246481772471396631822380),(717,1099010815733571789),(718,13245334264205454065726),(720,127007485730952),(721,9076811512392852275335),(723,1261023840260243476),(727,1135039063399170220),(728,1135037413527748780),(732,9298113844446847803421),(734,9445872508401511735444),(735,125907370049669),(737,8276094662233603991441753449431069),(744,9445818463005819134127),(748,9372026984762030350542),(749,1080995317645164718),(751,1144045712428351662),(762,34088417493014),(764,981902929958592674),(774,9335137992517187403981),(776,729663413110751364),(782,508960090515701777),(785,140754200461523),(806,121510330736838),(817,1026943325017047140),(825,136354543165644),(828,1153045214564942031),(830,5192928282312693481392688195772578),(831,1966243),(832,1144052860663341242),(839,508960090381336593),(846,1144032512986611838),(848,169330495365145),(850,1391681012522197021),(852,4685909891718997811222),(854,1148554259522642124),(856,1445703311289425927),(857,77682892848727232232439986),(863,1153061708313116862),(864,572010484828905497),(879,4686036002953320726557),(880,7707625168553521634406229856501809),(881,1769950938648330244),(882,1787965337157812228),(883,563000536660877332),(884,1148554259388358860),(885,1823994134176776196),(886,1842008532686258180),(888,563009332619681812),(889,1121526064957112516),(890,1139547060267884750),(891,11843318661460032880688),(892,29319919505397767626555414),(893,2435051291319650533380),(894,633897541733871425339575099583),(895,262460819450183652363227676676),(896,138552828133500),(898,3318029),(899,33852911673054519103692804),(900,3350799),(901,3481873),(902,1139543211977121952),(903,14905469169393964777511),(904,77380661402831324217827543),(906,2576175533993429202830646493511701),(907,999908529421893767),(910,3449113),(911,92369177976853),(912,3514649),(913,3547417),(914,3219739),(915,3318043),(916,3350811),(917,136905774579798),(918,227806659927749071908561387532),(919,3514653),(920,3547421),(921,130857387319462),(922,3252517),(923,12544348973407935283220),(924,1139543211977121945),(926,1787976884983078944),(927,1153061707440586785),(930,262470492258846274375257702404),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(937,16020111928430140967780360),(941,140204444623079),(945,633898146381262188588589179040),(947,3547447),(948,14499618272979467206722),(949,1148544363783618662),(950,169336065663029),(956,3547457),(957,1121517267924459668),(958,8523395679381877997718),(959,3252549),(961,3318085),(962,3456759802610970293228242346074146392454111236),(963,1085494519159070935),(964,1148554810285105367),(966,572003885477240854),(967,14942340130748496445506),(969,14610298737421724516418),(970,92368775725188),(971,76473081297118850762317849),(972,139102583947292),(973,277330608654923736974124138512),(976,75263823593770421912248452),(978,1143983578141630485),(979,117654254436385),(983,38388006895661207014055961),(985,3449175),(986,1080987620056645764),(987,1148557009174143191),(989,12685050031),(990,4686036006802215575572),(992,7859209291242790887558),(993,990909030104334517),(994,954843394345042004),(997,6936816843473492732752789715984390),(998,4169450606599229636625),(999,11364338332985373138994),(1000,1134987379439861884),(1004,1143994578694602878),(1005,131951194325124),(1007,3416421),(1008,3449189),(1009,3481957),(1010,123709353992340),(1012,3383655),(1014,123709488226451),(1016,197370860912662),(1017,17114833145),(1018,114362363846789),(1021,963850593599782998),(1022,631425893670446080635820359842),(1025,3481969),(1026,1035908187637710950),(1027,116560312344597),(1029,684627416702812184),(1030,1008886589873487968),(1031,7674737336459633672324),(1032,657604719426961424),(1033,13245334269153927553118),(1035,9335065928322052685958),(1036,6247244621162274576897000062631940),(1038,1878069770264682516),(1039,125908377272456),(1045,1085493419378909320),(1048,138555177050236),(1053,136354073264332),(1055,9445818456959310586071),(1056,1121523315976626344),(1057,4612068853535994019869),(1063,77077913371531361771659426),(1066,1121518367436087446),(1067,1335320),(1069,116556621946973),(1070,175928370511901),(1071,1117016417478811854),(1084,63145226128563981892316692146670911564),(1086,7637681711578803675270),(1095,1139531666433941652),(1100,125908847075538),(1102,1121520016703504534),(1103,8486457093106046279701),(1104,9445881522747256512685),(1105,215421515034120604487434420228),(1106,633901773896676373164203933900),(1107,135254628819091),(1109,13208440776058035019846),(1111,3813571725788089097428966604677465285943738412),(1112,114859316620751259287593005),(1113,136349240860804),(1115,77078356133923176916361426),(1116,4169459615996366422048),(1118,51081285320316933118812245),(1119,959359089875525766),(1120,563017030140674077),(1121,16980549846),(1122,37783433336941040001228877),(1124,633902378470248625024578281678),(1126,76171182027723709994508341),(1128,1139547610023682263),(1130,97020909196510318693711892),(1142,14020912673431214268436),(1143,9445818456959444811983),(1146,138555176222816),(1147,16711491636),(1148,4169459615996366290961),(1150,1535796199658266644),(1152,1540284404982276118),(1153,1026942225304125638),(1154,15385147569556574478372),(1156,67400824415692776066433044),(1159,132506654990502),(1160,124809201172684),(1161,125908847091925),(1163,135254628819094),(1164,238718271262851104),(1165,8276094665860639745236720230613024),(1166,1108007568822427798),(1169,136349240836228),(1170,932341890627543176),(1171,27808430103891370167156756),(1173,13134590746619634556996),(1179,1012738318503066872746860396548),(1188,208915598770235),(1196,14093884498193834369118),(1202,175928370511897),(1205,680077632150585364),(1208,12987070831177568067609),(1216,1148557008301646014),(1218,117111143178387),(1220,222108462866476),(1227,12618036870511105556559),(1228,1121517267924459716),(1229,1589788262325731348),(1230,1720444885033271358),(1231,1540282755446382614),(1232,138553499295951),(1233,1139543212245557396),(1234,139654687866904),(1235,13171484234767120597040),(1236,28412966809682178847457300),(1237,28412966809682178847457288),(1238,76473007681313984837451938),(1239,3383639),(1240,3383607),(1242,2287634973514098982932),(1244,3416445),(1245,194072191795292),(1247,968356942006222961),(1248,1261055726567235604),(1249,14093884496544566927422),(1250,136903896260761),(1251,140204377366732),(1252,3468379716618840866835),(1254,170434436784181),(1255,13134644792563942072388),(1256,9445818456957900816520),(1257,1148557009912430812),(1258,21476401184),(1259,1531277205459083284),(1260,1148539965200285846),(1261,140202162667673),(1262,3383679),(1263,3137917),(1264,1099008066820137156),(1265,123709488226454),(1266,1098995421160833157),(1267,117112082702469),(1268,1387137825643929625),(1269,1387154318519672857),(1270,1144045712428294318),(1271,11401240891563361427581),(1272,13208364209916567396422),(1273,3416349),(1274,2892061),(1275,11363649242107862032389),(1276,1098995421161300116),(1277,2793793),(1278,311992929939422362203222278210),(1279,9408979025203170083004),(1280,9482711948403787767943),(1281,8191336271656999207062),(1282,4686035998008270110745),(1283,3911169158622877229081),(1284,139104933036273),(1285,140754200477909),(1287,633901773675297423283573186764),(1288,3121461),(1290,1139532216055480488),(1291,572004987136548889),(1292,3416405),(1293,4501446951832146821140),(1294,76473007717332334281031812),(1295,132506252247176),(1296,1148553160883421371),(1297,29319919527919614859722784),(1300,3514721),(1301,15385147574503235821645),(1302,2629941),(1303,127008023134358),(1304,262466260059102798556430442500),(1305,3449173),(1306,1121514519011033236),(1307,563012082002665504),(1308,1261131042643951636),(1309,1099002018432434381),(1310,1720444885033402430),(1311,9039904516195934159002),(1312,1253428),(1313,1031448574247477381),(1315,14899929223),(1316,210015244730462),(1317,210015244755038),(1318,9445872500154973200592),(1319,1148541614467235975),(1320,631425591586668718407550746814),(1321,1540298698364862486),(1324,2629943),(1327,1153054010859290784),(1328,1387155418031357977),(1329,756688860037677108),(1330,14130714927699797540944),(1331,1135044011738538108),(1332,1139547610023633044),(1334,16980549716),(1335,7674732831760427630725),(1336,262470492037476332793191841836),(1337,16980549684),(1338,84122707067025),(1340,968383332164452484),(1342,14093884491596093440062),(1343,13758939272),(1344,3416373),(1345,1955580069388444942356),(1347,9335137994716412084388),(1348,135254360342663),(1349,125908376821907),(1350,3137857),(1351,20737032224),(1352,3514709),(1353,76473782561664169179316385),(1354,140204712927451),(1355,8191286718314249896081),(1356,76171329727819428086202564),(1357,9335052421375286984858),(1359,1531270607113969684),(1360,1139532216055480416),(1362,15033639008),(1363,1135039063399170237),(1364,38388006967746293205024816),(1365,140754200223957),(1366,77380550699847784177729733),(1367,1099004218327728261),(1369,1148557009912471759),(1370,115465033918152339079282710),(1371,5172633493308612027649046307143830),(1372,85838345315523856779345932),(1373,391847255998726169),(1376,37783433305389451108917273),(1377,37783101295547713229389892),(1378,169882936098908),(1379,68725181423645),(1380,176475173437460),(1381,1711437685778554909),(1384,1008859096646098965),(1385,136903560208470),(1387,936857587298803847),(1388,563000536660877337),(1389,633902378211998707192077582498),(1390,572025878327214118),(1391,20937633108370245921905885530626293826),(1393,9445881522749001416894),(1394,69822344118304),(1396,176480005750876),(1397,572025878327312416),(1399,13154451537),(1400,9445818456958840709280),(1401,125909249728676),(1402,37783433305389451108974621),(1403,1148557009912316094),(1404,12545173129390964776980),(1407,4686022485557972975654),(1408,1787965337627713540),(1409,123314603042287727034376258),(1411,1139514621721690274),(1412,210565000568924),(1413,4612235510914550038560),(1414,20669964324),(1415,77078356133924276428005582),(1417,1121517268192895172),(1419,175930383663136),(1420,12987070831176964505625),(1424,1139547059999383758),(1425,4612172457767900258321),(1426,3514711),(1427,15033171992),(1429,216190375977730068),(1430,1098995421160874117),(1432,1148555905367113890),(1433,208915733127260),(1434,4612172460519632535584),(1435,175925081907225),(1436,9150670551779823460556),(1437,140754200461543),(1438,67624126119958),(1439,1148554810687758526),(1440,114860570999336725725626390),(1441,38386973864499874327928857),(1442,1108003719121903763),(1443,279252317310812180),(1444,391859900382421017),(1445,34088417542176),(1446,108210667240147478122979360),(1447,562996686088282132),(1448,1153054011731607725),(1449,125908377288852),(1450,14906410433264648798240),(1451,77380550699847784177729740),(1452,563017030878871584),(1454,563017030878756896),(1455,1108020213608800409),(1456,9445881516149313994914),(1457,3468379737511440990233),(1458,1144031964371361887),(1460,14020088513050474045489),(1461,140204444647649),(1462,4949474988139360190908788021829652),(1464,14021056788618216644628),(1465,999887088206897294),(1466,563003285439946777),(1468,1387137824704405529),(1469,125909249466501),(1470,279252317310844960),(1471,1860055372158091323),(1472,3547445),(1473,111225344864159682825822285),(1474,6641584539998488272921),(1476,15385147566807795408964),(1477,208915598639187),(1479,9482747975546707083364),(1480,1157562001888608368),(1481,140754200477925),(1485,1080987620258488526),(1486,1139534415614607388),(1488,9334863232799689334808),(1490,1139543212245663908),(1491,1139543211977121997),(1492,9408961005855583207584),(1493,123708212650120),(1494,1153060607929073883),(1495,1108020213407473814),(1496,170432825540630),(1497,1878069769794920477),(1498,27808430166941764950343700),(1499,1148553160883396798),(1500,563009331210223638),(1501,124825649627337670323806215),(1502,633902378470275652120437309614),(1505,507587455961990950708201242668),(1506,11807303344999421444116),(1508,14020088513050473963612),(1509,1878069770264682532),(1511,1098995421160382485),(1512,12544348967910376710169),(1513,572010484828905494),(1515,14093884496544566927454),(1516,1139528367697231896),(1517,1860034479557951510),(1518,216190375977730056),(1519,69827377725472),(1520,14942159953224739758086),(1521,10330415389651463372805),(1522,1108007568553975958),(1527,1108009218089869510),(1528,981897982156251301),(1529,9445881521099733999806),(1530,633901470742785174533928779980),(1531,959382182505652377),(1532,1153045214429700129),(1533,12987070831176427241489),(1534,1153045213960839328),(1536,14094852773212156780569),(1537,1711436586065731685),(1538,1121518367436087431),(1539,15237483539476121313302),(1540,9445872508951536099516),(1542,4685909893919564873760),(1543,1873567272162672702),(1546,1153054011731746992),(1548,139102919499972),(1549,1013430327111630998),(1550,1148541614467629206),(1551,127008761372838),(1552,1711436586065502237),(1553,1153054011597529264),(1554,1445725306757038142),(1555,9445872513348978516116),(1557,1148541614467727510),(1558,9408979012007419863202),(1559,132506252263560),(1560,981901280825409620),(1562,1099010815599329485),(1563,140752589545625),(1566,93701196901652660139024406),(1567,170430141284371),(1568,77380661402821424854696098),(1569,170428463259667),(1570,792315781208162599688567537696),(1571,12987079838376621940768),(1572,9408979023553500029150),(1573,314466089898014508338383159316),(1575,12987016787980898795549),(1577,29319845686869884097708052),(1578,936862535100989575),(1580,140202162667727),(1581,139102516822221),(1582,9408979024651468054709),(1583,136354408882380),(1584,9150693064279865262230),(1585,436878302859436054),(1586,257522057164172478927826354196),(1587,436896996167753753),(1589,1144034165945630846),(1590,7674638256168252833925),(1591,12987016787981436035104),(1592,1148557009375387855),(1595,572025878662783014),(1596,12987070831176964505632),(1598,1711437685778686053),(1600,106389641581193717604556832),(1602,208915598639163),(1603,136353871487108),(1604,9408947497255321641123),(1605,633902378359595187678180262094),(1606,127008492937429),(1608,56497869158021764166160151371535556628),(1610,1135029716073300092),(1611,9408924972110761820336),(1613,1787976885251268612),(1614,77380661402831873436385442),(1617,1148550411634647255),(1618,1144046262788145329),(1619,108312969494662),(1621,1711436584051941421),(1622,1540282755445891091),(1624,8302016736099391078512),(1625,118207567093831),(1626,1121517267790217412),(1627,1076486769141743812),(1628,76171329655755785862004884),(1629,9408979022454189686972),(1630,77078356138423477673042082),(1631,1148557009375371469),(1632,1148552611329007782),(1633,1148557009375109293),(1634,981902380337037398),(1635,136347831246941),(1636,9408947493957323702462),(1637,9408956502805040504967),(1639,279240770760917012),(1640,1117010918779699332),(1641,391842306787057684),(1642,4612172453919945277469),(1643,127008023117960),(1644,136355616866513),(1647,9187478468785342161058),(1648,119860593524904),(1650,1153045214564884685),(1651,631425893670518139329705582754),(1652,1148550411231936732),(1653,1004420928631717972),(1654,1148554810352132309),(1655,1148548762367180998),(1656,1108003719927357575),(1657,11400231966485950660616),(1658,139104933036257),(1661,1585335794821480477),(1662,810731505945059460),(1663,15238087022376548868166),(1664,572024230267559961),(1665,69822545526806),(1666,1121527164602958022),(1667,1108018014988288207),(1668,8449568151446926557316),(1669,118211795656837),(1670,114362967720069),(1674,175924880547857),(1675,135254360342735),(1676,572025878663061529),(1677,1026937276561686660),(1678,1945608371512672288),(1679,9076838540037124849798),(1680,132504439890055),(1681,29319919527918515213860884),(1683,15436906723),(1684,13960265861),(1685,1026937277233332422),(1686,73752592523240603670225044),(1688,428359293447726618612752400430),(1689,1441221707330428945),(1690,1080995317645164735),(1691,122060220211335),(1692,127008694263955),(1693,936857587298787463),(1695,34088820146198),(1697,138555176222744),(1698,9445881521099734130863),(1699,140204444647665),(1701,12544348966810663755801),(1702,1819512527802212369),(1703,11275083809),(1704,170431214927919),(1706,421967749342159459622477478531062644752388),(1707,7674638256168252850309),(1709,140202431144134),(1710,12544240884268098854917),(1711,1121522215592165524),(1712,1148554810150936802),(1713,963853888912793621),(1714,92367366103125),(1715,10330613578271906013204),(1716,114362363879569),(1717,170432825565206),(1718,113812607926407),(1719,14647097636781151133702),(1720,1121513419298078868),(1721,76473782561672966145056988),(1722,9445872513900143747292),(1723,169330495365149),(1724,175925081907217),(1726,572024229194088480),(1727,8296352310013454361379438493581316),(1729,29319919527919614859411478),(1730,14056855885013754445856),(1732,138549740183645),(1733,572013784035155993),(1734,4686035998008270110749),(1736,896308694622478468),(1738,563017030140936221),(1739,14429511775),(1740,572004984988868633),(1741,37782510954696409709019158),(1744,1108003720128938134),(1745,959366237707739270),(1748,14093884491596093177907),(1749,1008927827197329615),(1750,127008023118020),(1752,1819630178902294560),(1753,1121522762394681368),(1754,1108009218089869462),(1755,130857387548838),(1756,9187564039927511089359),(1758,4612122917624860639254),(1760,1153054010859307168),(1762,12544222866020157857817),(1763,572025879736934453),(1764,1126035163149123747),(1765,20669964308),(1766,125908847075476),(1767,1153061708514443439),(1768,1098999269653364869),(1769,1121517267790217349),(1770,2535563671855448907461402672087084),(1771,1396185709312122905),(1774,8707894651365021622478),(1775,981897982155882520),(1776,10330568523584135995417),(1777,1261061223655587860),(1780,9076798001593970114695),(1781,13960249479),(1782,1157563659410677856),(1784,69219120699704437305049241),(1785,11843246591219194896409),(1787,123709689569415),(1788,1153054010859307228),(1789,9335174021313602404500),(1790,1013431976714305681),(1791,69825296908320),(1792,140203236540623),(1794,140202162692249),(1797,9445881516150522241214),(1798,1860038328989499417),(1799,1121530463808921815),(1800,1148550411231821977),(1801,1135043459767762994),(1802,139102651064525),(1803,1387155418031472669),(1805,139104865665236),(1807,1153061708514320574),(1808,1787984030600568836),(1809,127008962683044),(1810,129757741752484),(1811,108203030288100962368938063),(1812,1585320401457225760),(1813,1108003719927685270),(1814,139104932995287),(1815,29058646048),(1817,73752555629771149290963079),(1818,34088216166422),(1819,1080925486777049109),(1821,1013431426489106600),(1822,1720444885033295959),(1823,9150544411403207360644),(1825,1098998719897100436),(1826,14430101639),(1827,127006747459719),(1828,1878068121400131637),(1829,175926021431321),(1830,15101255815),(1831,9445881507354093740240),(1832,77380144857966262831538351),(1833,117111277027461),(1835,132505447014536),(1838,15385147558008279416877),(1839,131957436235919),(1840,127001042673703),(1841,58492522465415955934092620724577763357),(1843,1085498366040055973),(1846,7140200496266596183360915615793181),(1847,136905774579814),(1848,140200551743650),(1849,72846082459332233862955144),(1850,1121528813467713696),(1851,125908511531156),(1853,170982581944430),(1854,130305886814344),(1856,98967321813077),(1857,1035945575193837702),(1858,5436399685),(1860,1008926177124515936),(1861,15369674915),(1862,32040297760945562395926534),(1863,140204713124065),(1864,9297969744653746610197),(1866,136901345738776),(1867,995408230879887496),(1868,9002970490153370960005),(1870,116551789518869),(1871,119687567288493311217205314),(1872,120960574496901),(1873,1396163717401845785),(1874,51509735027125421816706388805197905924),(1875,132505782591621),(1876,6491064353746599759727484534439942),(1877,9408852905719624097953),(1878,562164749188525324883156363724867061825540),(1880,114362364010661),(1881,3813863041891659549596842109608065092389380118),(1883,1711436586065633325),(1885,6678514081137148731528),(1888,25388475337674377253666820),(1889,3578947602616963858461),(1891,1711436585126027349),(1892,138546787311701),(1894,210015244730478),(1895,17047027775),(1896,1059710829693804739066778370080),(1897,125909182669013),(1899,135805055565988),(1900,1148541614467727558),(1901,120960574726291),(1903,227056332455986),(1904,1153061708849963198),(1905,3689659573012676001796),(1906,1139543212245418148),(1907,12987016787981905371153),(1908,175934679031837),(1910,1148541614467260563),(1913,134705074331846),(1914,1135026966690889852),(1915,1144038015041675390),(1916,10330559516384881221654),(1917,83568588398613),(1920,9372031483412244439205),(1922,175929443983377),(1925,1108009217821393103),(1926,34088417468441),(1927,139102583947432),(1928,1072086299601879153838980743174),(1930,1153054009516753069),(1931,4686035998008136097824),(1932,79167052021785),(1933,13134550211474074664996),(1935,8855247886883912065045),(1936,9335034403677772824780),(1937,76473007699328382340202660),(1942,1143983581094977621),(1943,633902378359595182179548192902),(1946,1387164214124494893),(1947,1153060607929049303),(1949,14093884491595690663998),(1950,13023815693936053395461),(1952,1010196854899879905402200621122),(1953,136349643087893),(1954,623994323798500117755466940549),(1956,1121480429653770372),(1957,136349710737540),(1958,9076883578784056729766),(1959,1117016417277452433),(1960,7707625168553632337382072375427101),(1961,135255433986211),(1962,127008023134355),(1964,76171329727819427079618756),(1965,1121530463808970977),(1967,77078356174462170967818414),(1977,228702579736598),(1979,1261083213888143380),(1982,14647178701573504253956),(1985,255044968012293734397450125334),(1986,34155954870289456265691158),(1988,123151745032217),(1989,172884213794315999365151217887529065201710),(1994,1153054011597365424),(1998,633898146307475206246034358448),(2001,27808503967456346931142676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7940f88e530c21 0x9b403b8f530ad2 0x1409f800b055a 0x2e32b80510506) (w 0x2c6838e010db5 0x2e08086571676 0x1de00483250189 0x347c05bc1f10ad1)) (q (w 0x10c005864500ee 0x137c22440778cae 0x1dc68d800f04fe 0x18ac6828d2b075e) (w 0x195c021800b0c8a 0x1dc19c827e80ef 0x2502005c00b0c8a 0x137c7444077840a))) (q (q (w 0x4f626f8c30817b 0xc243918f7706a9 0x8162798d230fa6 0x81424184df1de9) (w 0xeb405e813d01f2 0x34ac08e84b5077e 0x9fc19c8a2f0892 0x40400280510cae)) (q (w 0x2f600586390086 0x244209ec6571a2d 0xce4224813d09be 0x192102c6390cae) (w 0x1d6c15681e500ea 0xa0c002813f067a 0x280436d406580a2 0x404032833d055a)))) (q (q (q (w 0xa0c002813f1676 0x196005862900a2 0x2e60f683830171 0x18042158473055a) (w 0x17c1ab811b022a 0x2419e806500aa 0x9cc141813f0022 0x18e4080800500a2)) (q (w 0x2f410286291676 0x2e202fc00b0086 0x404002805104e6 0x11c4068830080cb) (w 0x11cc213842b1ba2 0x5fc3ad84e100ca 0xa0c002813f055a 0x34640f340b980a2))) (q (q (w 0x404002805105ee 0x814488805f0172 0x18a40dd8639017a 0x17e021800b0c6a) (w 0xcd448783d50a91 0x256c1c1894a8173 0x1409f82ad0172 0x2c10280510506)) (q (w 0x6a45b940b980be 0xd5c2d083ad0762 0x1b6c2e9811b03e2 0x178419a8b3b055a) (w 0x4fc1b58cb9022a 0x2e44d08dd1000a 0x18e4314805f0202 0x14414180bd0016))))) (q (q (q (q (w 0x2e6023894e80bf 0x2c102805f11ea 0x2e0808051000a 0x32d432683390171) (w 0x40447a800500a2 0x2e202fc00b0626 0x144002805f0802 0x3d5202fc10111ea)) (q (w 0x1d460f83650c72 0x1c0419081f100fa 0x404465800b00be 0x307c0f8832080bf) (w 0x18a4322827f0173 0x4fc02f82ac817b 0x17e0288283000a 0xc4c4cc83891b59))) (q (q (w 0x2f605e800a8353 0x34c14586b302fd 0xc9c20289f901c6 0x7c403e8569012a) (w 0x2f459d8101000a 0x9fc18980c50416 0x25632b800b0172 0x31612f85891171)) (q (w 0x11c423894b033a 0xd641df83e107c6 0x2e413f8313012a 0x14028820b0b66) (w 0x19204ac05f0016 0xa2c032c17f0eb6 0x38c239864d064e 0xc4c0d489f9196a)))) (q (q (q (w 0x2c0218101000a 0xc1a05ec0bd00be 0x28bc03e80750272 0x18e405e827f0642) (w 0x11c4a140bd8016 0x1405e80b9012a 0x11e005804300a2 0x2563348e7b1ad5)) (q (w 0x29c205ec083048d 0xf1454089b91162 0x2d7445c87710cd6 0x256c2c4825f082e) (w 0x37404a817f0eb6 0x140cc805112ae 0x16cc6b0817e81a7 0x9dc16c80d305b6))) (q (q (w 0x2f442481991c6a 0x9cc2a181ef0626 0x17c005837300a2 0x2504093804312a6) (w 0x2c05c8005008e 0x28bc12784488173 0x18e402381010672 0x2e431486571676)) (q (w 0x6645ef806481a7 0x2f465a884908e6 0x18e4069827f0626 0x10c00280470172) (w 0xab2005c05f0016 0x2c02880438506 0x3052005c005027e 0x16cc12a89390dae)))))) (q (q (q (q (q (w 0xb4404a8d0301f2 0x20c416d8005024e 0x27ba023c0510202 0x24b44a586a10dae) (w 0x20c40288005008e 0x252a023c1010016 0x1d6c4bd8939140e 0x142a1804702fe)) (q (w 0x15ec50d404780a2 0x3e450383f70afa 0x2cfc0bf405f84e6 0x19632b82d305b6) (w 0x5fc3348b690129 0x1dbc42282ed0392 0x1d7c4d881991372 0x17c0328ea31576))) (q (q (w 0x1440028543024e 0x2e6080800b1062 0x1940e487bd02fd 0x2a043b88417108e) (w 0x2e449680f90d42 0x20c40028051008e 0x31f2023c1010016 0x95c3af88891372)) (q (w 0x22140718dd70fca 0xb6c7868f5b0f7a 0x20c43228b6b02fe 0x1402881010016) (w 0x5fc16d8f0d1122 0x11c3228f5b16d6 0x11e028800b000a 0x100409e8f5b00b5)))) (q (q (q (w 0x2c2c686450352 0x1d469c830680cb 0x3d6c5b582ad07ae 0x1441418005027e) (w 0x1b40d580651a36 0x11c19c800b0b1a 0x18a405b8840800b 0x1b40328d1b000a)) (q (w 0x11c19c81ab0b1a 0x31e2002c00b0cae 0x209c0a3400b9336 0xa1c3ab8b810fc6) (w 0x1dc44138218808f 0x11ec5408b810b2e 0x19a406e86a1091a 0x2a344b2405185b6))) (q (q (w 0x19633482db1d9a 0x38d411e812305c5 0x6740328c7705b6 0x28446e5406584e6) (w 0x3c405cc687016f 0x34e10e8686817b 0x2fcc40382d305a1 0xac5058d470c4e)) (q (w 0x4063668655054e 0x17c150854b009d 0x10dc3a889b11dbe 0xfdc09382730d42) (w 0x17e75586bc809f 0x107c6da8309196d 0x161c345861902ea 0xbac25882551846))))) (q (q (q (q (w 0x62c239827b05a6 0x39d428686bd0d72 0x1b343418a0b000a 0x351c31383eb0caa) (w 0x2a443b8882709b6 0x1a843ac8a811702 0x4f6153802b01f2 0x30ac40382d312d5)) (q (w 0x2dac313862b0d7a 0x20c409e892d09a6 0x282c13981011d1e 0x1b3432a82a70056) (w 0x134c02f8dc08203 0x3cba02fc62b0c4e 0x240c13d83250012 0xfac33e850d196e))) (q (q (w 0x351c313805f09b6 0x1408088571726 0x17e36686551416 0x136c6a885851879) (w 0x70433687511362 0x11c05c86a1037e 0x252c07c856f0b12 0x251c4a2892d1286)) (q (w 0x219a023c27310c6 0x21a4435886f117a 0x1e2406e8047009e 0xaac505805f1726) (w 0x1954153802b000a 0x2e63f988310d9a 0x211416981990be9 0x218409381c917e6)))) (q (q (q (w 0x11c5b586270172 0x1e2406e87f31062 0xa9c015805f1726 0x1432a82ab1416) (w 0x141c37e40478d9a 0x17e2698b0f0f6e 0x1ae41b183af17e9 0x212a05cc3ff1916)) (q (w 0x2140418869082e 0x25644ef8c7c8203 0x222c7868db2827b 0xac0028dc705b6) (w 0x105a0a3c2a71062 0x21d442889e9145a 0x16a0bfc0850106 0xc4c0d4c3b3099e))) (q (q (w 0x3bda0d5c35906ae 0x24fc0bf81ab099e 0xa9c015827319aa 0x210c49f41ab8b12) (w 0x2144769825f0326 0x6a20ddc3ed1dee 0x6ec1ac8357062a 0xa9c015827302fe)) (q (w 0x51c44b81ab12da 0xa220a3c831008e 0x9cc36f8b3302c6 0x2e044dc88f702c7) (w 0x22445258835105a 0x11c0a3897b131e 0xa220a3c831096a 0x2a044dc8b890402))))))) (q (q (q (q (q (q (w 0x14bc1ce89f082ff 0x2524763848d1baa 0x6a62b785890d1a 0x6a44138b810f9d) (w 0x1d7c3f588011aa2 0x162413980dd02fe 0xf6c0df856f130e 0x15ca0d4c00512f2)) (q (w 0x34cc42381a509b2 0x16d435588350ef2 0x2544431894505b6 0x22920d5c4b51296) (w 0x128c0ddc89918b6 0xb6c16e8dd683cf 0x24cc430893f03db 0x6ac00081e71272))) (q (q (w 0xac31686310cb2 0x1b4c15382ab0cca 0x11c00281470c82 0x13642ef4147896a) (w 0xe5461781f9182a 0x10ac34d80db0f76 0x167c19241ab8946 0x1d46b98d75143e)) (q (w 0x1d8c1a384ff0012 0x18c40d581b30766 0x38b4332862d0c5e 0xa9c15580050c82) (w 0x19a45ae41ab8dae 0x7be26780148367 0x2ab430a824913d9 0x30bc0f78315071e)))) (q (q (q (w 0x1b5c0028075143e 0x11c0a381ab07d6 0xc04267801883df 0x308c2ef838f040e) (w 0xd3c69481f9182a 0x140f78395185e 0x1b5c70783eb008e 0x7e460a41ef828e)) (q (w 0x7c61d983b9185e 0x7be0a386d703de 0x9240ff85b11845 0x34ac5ab89ed0403) (w 0x135465b420587d6 0x27b41248c23071e 0x6ac0f78643040a 0xfac00280470dae))) (q (q (w 0x7e450f420b828e 0x7e61f58613155a 0x177c124820b1f39 0x7c40f7864303f2) (w 0x6ac1f586d7000a 0x177a0f7c047028e 0x1d441581f90402 0x18c41ca83b31476)) (q (w 0x19145058aab02f2 0x11c00281ab03de 0x23da0a3c1470dae 0x146d981799b8e) (w 0x339433c8dde8357 0x1b4c2518bad0556 0x51c27681ab11ea 0x199432c8bd88357))))) (q (q (q (q (w 0x7be32086d30556 0x20c4002817910d1 0x5e615581ab03de 0x6ae0f78aeb1061) (w 0x128c41886df10a5 0xac16d84730356 0xfac153818b0a1a 0x21ac43786d71cea)) (q (w 0x5e60a381790556 0x6ae28d856f1585 0x5e602381790a39 0x23da0f7c49b1625) (w 0x2a3c35041f1809e 0x7bc49f82a70056 0x3bdc428819904be 0x287c1ac898f07da))) (q (q (w 0x2fba0f7c04702f2 0x1a720fccef70692 0x20c40d4896d0876 0xac32c88d11b6a) (w 0x20c2100c98f054e 0x25b428686d30352 0x8046358315071a 0x7e4153802b131e)) (q (w 0x9ec10241a98cb2 0x38b42a282019bf2 0xd5c19981a90dae 0x24fc002865903f2) (w 0x7c60f889508353 0x5e40a3893f0352 0x31aa0d4c1ef008e 0x37e424d84a30482)))) (q (q (q (w 0x7e636b83eb185e 0x1a1c1bb866b0929 0x95459b85fb1586 0x155471381d903f6) (w 0x1de43f488011046 0x1f9c3ee87df0fc6 0x15bc28d85891256 0x23d43698a4c8417)) (q (w 0x13b41ab83270416 0x261c494800512f2 0x82e4c7840f035e 0x24aa10cc6d31759) (w 0x8644188589134e 0xfb477b885104be 0x25e44c7856f077e 0x126c2fc421d800a))) (q (q (w 0x82c4a8823d99be 0x25b40fc821d06ae 0xc240d483130632 0x233c0bc814703de) (w 0x1a7422641a9808e 0x51c0f886590812 0x6a403e80750fb2 0x25420f7c04702f2)) (q (w 0x1d4c08e812710aa 0xac139889701e2 0x6640f7893f054e 0x6a4033808310a2) (w 0x6a60238179028e 0x16244dc81f302fd 0x143c1bf835882ff 0x40442581a507da)))))) (q (q (q (q (q (w 0x24ac74285f28203 0x4042da84430ade 0x1bc447e88210fc2 0x3e42c48c03082e) (w 0x4063b888010cd2 0x22420f7c2db05dd 0x4043b881ef031e 0x1b5c10041ef800a)) (q (w 0x14b454f41f1800a 0x26e414682890d0e 0x3e40f78a811432 0x371c4b341ef8cd2) (w 0x190c0f881ef12c6 0x11320f7c831000a 0x92a0f9c4090272 0x14456241f981f2))) (q (q (w 0x3e40fc897b1b96 0x273422640518cd2 0x1d441fa86591362 0x13c6e58a1b1296) (w 0x144b9851b04e6 0x6a4028866901f2 0x402027c14702f2 0x1440278c031372)) (q (w 0x19a40bc8147000a 0x6f45b6404f8352 0x1434146862f08e6 0xfac4f781f11726) (w 0x19a40f7804f0dae 0x6a40a380471062 0x1e62027c17901f2 0x199432c82db1e1a)))) (q (q (q (w 0x6a402786410da6 0xb42027c8f702f2 0xa9c01582db100e 0x40616d85f480a3) (w 0x7c40f7cdc71271 0x20c400289331726 0x1b5c0f741f199ea 0xac67a883103e2)) (q (w 0x1444968659054e 0x11c002804f1266 0x11e0d48179028e 0x383c51d867f0479) (w 0x13e322840108ce 0xb6c6eb8f0d1109 0x13c0ee88270ece 0x128424d805b07a6))) (q (q (w 0x6a40a381790056 0x2f7a028c2a7008e 0x6a402881dd8316 0x63c78c405188e6) (w 0x2d1a0f8cbdf03df 0x7bc0fcc27305b6 0x1014015842b01c6 0x20c03a87db1db6)) (q (w 0x1014050420180fa 0xc64769889906b2 0x34fc0608bde8417 0x22444b381271d6e) (w 0x26e44e185c11296 0x3b342bc899d0ee2 0xb6c177876f13ba 0x300c4b140c18cd2))))) (q (q (q (q (w 0x1dc44dc80c112e6 0x30616d866905de 0x3040c58dfd03dd 0x80410580dd000a) (w 0x14433f804f0c8a 0x51c02381a902f2 0x37e423981dc809f 0x6a402786d71cea)) (q (w 0x37e402d404f828e 0x128c10c8ce50cf2 0x11c02788f50da6 0x11f2023c14709da) (w 0x13e1f083151d62 0xcba028c3091255 0x27744018f3b1706 0x16d43a887570fd2))) (q (q (w 0x236a060c56f0a36 0x9cc195414786be 0x1b345c988dd0b12 0x38ea0d4c65511b6) (w 0x68c3668ba9054a 0x178446d81a911ae 0xde20d4c283055a 0x2468441dd85aa)) (q (w 0x35c403d82a91d06 0x8065458319000a 0x119446d8ee90311 0x5471d877108be) (w 0xeac030805d1502 0xd641aa82890712 0x1cc1398df110f6 0x38c45f8a630222)))) (q (q (q (w 0x235c44d83190402 0x3c1447241118866 0x8061f683eb107a 0x10aa10ec65d07fd) (w 0x19dc24f864b007e 0x1dbc754887a847b 0x1d944d881df0e42 0x186c30b829f0ab2)) (q (w 0x1fc471788351d9a 0x2384469819d1d9e 0x1b4c46d811d064e 0x237c36888e50b6a) (w 0x23a436288eb000a 0x90409a88588483 0x5c60b8802a8483 0x91e32c8baf0cc9))) (q (q (w 0x283a124c717068d 0x13341ff424f86ce 0x1532136c0050caa 0x1c6439187e90fa6) (w 0x704632427b8b6a 0x127c127427f861a 0xe2419d8ad6849f 0x100465c8427117e)) (q (w 0x359c42c42818626 0x32e2145c0e314c6 0x38ea148c6370cf6 0xa7e28a851709ae) (w 0x38ec67084cd0a21 0xa7e578829f07b2 0x32a152c97110f5 0x4e422540cb8666)))))))) (q (q (q (q (q (q (q (w 0x178c5dd88de854f 0x239c34280050bd6 0x26bc529843f09de 0xaf638d87191372) (w 0xb0646f800511cd 0x294c34342dd88d6 0x1dbc3b889af1372 0x17c40ce812505ea)) (q (w 0x12602488e50bd6 0x52415e832d0581 0x178409282dd0092 0x290c6c84049833a) (w 0x101431c834f06b2 0xaf63278319084e 0x27e474c8b450f29 0x15474b42dd8802))) (q (q (w 0x368418982dd084e 0x100462c865d19c2 0x151c43d42dd9ab6 0xfac4e8890285c7) (w 0x54414f8b9314be 0xab20a8c655029e 0x36e2176cd470c8e 0x68c14f42f789a2)) (q (w 0xbfe1f2860c853f 0xc7e2e78e510d75 0x2162190cd510e8d 0x18ac3238b8513b6) (w 0x3272195c4831a8e 0xcac46b432f89ce 0xcae32c86cb1416 0x23a419581f911d5)))) (q (q (q (w 0x191420089f901c6 0x3b3c575433f9a9e 0xcfc46b84831a9e 0xcfe474832b11d6) (w 0x342c54489850f29 0x235a1a1c4010626 0x23ac32c834305c6 0xaa442c819d0656)) (q (w 0xcae474833f0056 0x1d1c580871f0289 0x26e4642896505b2 0x1f2479e87790e46) (w 0x238446984fb0fa6 0x120c0ce8a37027e 0x23a419588e511ae 0x11400f86fa867f))) (q (q (w 0x5a40a2814b019a 0x11639187311572 0x1eb44138b8b1a95 0x234c43d871f008a) (w 0x67409f88e90906 0xd0e22d89fc819b 0x239419f83cd0199 0x3a02066c8d70656)) (q (w 0xaa647488d70552 0xa02066c0cd10b2 0x334322836709da 0x19ac1398ac08503) (w 0xbd415a825914e2 0xf040ce8a3712ca 0x743d084b509ee 0x9643a48705011e))))) (q (q (q (q (w 0x259420b82f5056a 0x2ae40b4881d0ee2 0x28dc43d872f1452 0xc4c4cc8473059e) (w 0xdcc44d88e111a6 0x191420089f901c6 0x139c767408f833a 0xcec16e433f85de)) (q (w 0x1dbc4ee895911d6 0x368c3d084b5067e 0x674047802b0226 0x10044fc828110b2) (w 0xcac47280cd0c8a 0x1446f88e91136 0x1dcc38e8d66811f 0x12ec4b840cd91b2))) (q (q (w 0x1c8c0ed8a710fa6 0x49c16a828b0266 0x33417782f5046e 0x216443d84810916) (w 0x238446980e314c6 0x882066c40f11b2 0x1f1c39189af195a 0x36f447082a50fa6)) (q (w 0x1446f8373024e 0x2b6a110c8d9033a 0xb4c4c486cb0426 0x1e3c43d8e4b049a) (w 0x12d45b284bb0caa 0x6740938dbd0442 0x236444d88e111a6 0x3a544748373011e)))) (q (q (q (w 0xbec5a042218056 0x238443d848b01ca 0x1446f8dbd06e6 0x23c46c88e9033a) (w 0x67409381450042 0x26bc4dc871d00de 0x8843b787710ee6 0x1b92110c08f11b2)) (q (w 0x4940908e9f003e 0x5140a589711572 0xb3c38d87c90e5e 0x48624580f1103a) (w 0x188413a8237115d 0x2f1423b896505ea 0x20744d787770512 0x1c6c38c87211502))) (q (q (w 0x85c247424d833a 0x5a411b84b70976 0xbbc17a8cfb1572 0xb3c3b887c90e5e) (w 0x13c213ac48b103a 0x288c74f86e504e6 0x1446f88e111a6 0x19ac25b8d948503)) (q (w 0x3ac07d828105f6 0x1446f88e10916 0x38c4fc83f510f6 0x21ea140c64506e6) (w 0x2384469828104ea 0x8846a788d906e6 0xaa4110c08f11d2 0x1a402483d08503)))))) (q (q (q (q (q (w 0x1c8c3e381491632 0x1da43dc89af0f3a 0x12ec74f86e5087a 0x360c07b80e905f6) (w 0x6740938bb51b7a 0x2384469828110b2 0xfdc00288df06e6 0x88446b88e90906)) (q (w 0x2702047c08f11b2 0x275c3d68723033a 0x78467d40e991b2 0x20944cb887b032e) (w 0x2a443bc89af0f92 0x275c3d687a31432 0x237c47488d307ee 0x5b207bc0e3000a))) (q (q (w 0x1f2439784fb06f6 0x65c13a881d059e 0x3dc531887b0916 0x38c47488e111a6) (w 0x38ac26f8ce081ef 0x22fc101813703c3 0x3382110c8d70802 0xb8a13ac9c50196)) (q (w 0xd02140c87b032e 0x23ac0d88ce109c6 0x41c3ca81370502 0x120c373802b021a) (w 0x3dc46c86590442 0x3de071808f11d2 0x6c467084e31405 0xe7c1a141079136)))) (q (q (q (w 0xdd450c87d309ea 0x514005871b0e46 0x1a8c083811d124e 0x10cc0ce88e111a6) (w 0xa04475400b8906 0x38c04788e90016 0x2152083c0f710b2 0x436200865903c2)) (q (w 0x4ec6d181010055 0x4360ce810d023a 0x139c6028da30559 0x23c42c810d11d6) (w 0x41e07b810711ae 0xe1c5fd8045104d 0x20741ae87710f92 0x1160ce848b0242))) (q (q (w 0x5b427d837b0199 0x2384469848b008a 0x3a446b88d9033a 0x1f4c38d89f301c6) (w 0x121c40e410d8e46 0x21ea0f0c71b049a 0x784066835b021a 0x1446f88e111a6)) (q (w 0x38c07488d711b2 0x67407188d91382 0x23a407b8859020e 0xf1c2c78b34819b) (w 0x67413a885881d3 0x387c7708ce081ef 0x216438f800a820f 0x2f7c475400b84ea))))) (q (q (q (q (w 0x235c24180f70016 0x3382005c08f11d2 0x43622f80f789ca 0x1e542fc80d907f5) (w 0x226c42a8c0508ce 0x349c08686450cb2 0x28d43bd8e770636 0x33404780050016)) (q (w 0x36678b88ea8017 0xaa086c4e911d5 0x13b4257422184fa 0x432126c08f08be) (w 0x10ac2018ce11b16 0x290442c800511be 0x11dc585410d8c8a 0x1b8447242758cd6))) (q (q (w 0x1f2447589b91a8e 0x121c7148f170afe 0x9f613a88e111a6 0x1e4c39e84e91d9d) (w 0x2384469827504fa 0x2364322839b096a 0x10ac2018ce11a9e 0x23a4322824d021a)) (q (w 0x2c46c80cd011e 0x11142a088ea821b 0x23c474810d11ae 0x2cd2086c00b11b2) (w 0x387a126c5930792 0x1b2c50542758d96 0x364140c65504fb 0x2364093826b11ae)))) (q (q (q (w 0xa945208858854b 0x26c419042a591ca 0x1dbc30d866d0e7a 0x39c442e88c10426) (w 0x1954365810705a6 0x1446f889b11c2 0x236447282a501b2 0x277c56540d990f6)) (q (w 0x41e4758b6512b2 0x162442c811111b9 0x2ecc40e868d01e2 0x1f2467d41119372) (w 0x353c06c88d90222 0x2c43d808f1b12 0x3ac7be411191d2 0x474150874701f6))) (q (q (w 0x2adc13982d51b96 0x178427686450522 0x21ec0838655146e 0xb4c3af800511be) (w 0x209c5c082ef046e 0x44425d84b70dc2 0x23640d088d311c2 0x3643b882f50646)) (q (w 0x2c0868d891a9e 0x336474808f019a 0x3a7a022c0f10089 0x16242c781c30e6a) (w 0x20745e5868d01f6 0x11442c80cd1372 0x44425d8ac711ae 0x236447088d3146e))))))) (q (q (q (q (q (q (w 0x36246a780d910f6 0x116474808f0016 0x26e43e98c810d19 0x2cac0a2871b0e46) (w 0x313c0248104819b 0x3bc47088d309f6 0x1794756404981ca 0xbd4346858f0bda)) (q (w 0x1f243e387791372 0x3bc07280490fa6 0x49c1358dbd019a 0x3640228a4110b2) (w 0x23646c48d4f10f6 0x23a4470808f0016 0x235a022c00511be 0x87c01387e5124e))) (q (q (w 0x1a3415a87490e0a 0x27cc4dc816902da 0x1c6c0ed823704be 0x238466781451656) (w 0x1c7c3f288d68093 0x21ec46d81270092 0x186c5a3404990b2 0x1baa047c8c1032e)) (q (w 0x5b4091811f003e 0x1cc46d881450296 0x3360c787790e46 0x3663d6882716e1) (w 0x124406c873102d9 0x43614c802a820f 0xaa088c2830229 0xa54015410b8216)))) (q (q (q (w 0x44e089802a822b 0xaa0e1c2970055 0x194c01541db8c8e 0x9ae328802a846f) (w 0xaa148c2830595 0x72c0154295858e 0xa5e14182b08397 0x75a0e8c28303a1)) (q (w 0xa0c16641d78506 0xa86164802a8533 0xaa152cbf70055 0x317401542a9960e) (w 0xac6661802a855b 0xaa163c9e70055 0x1f0401542c99a16 0x46614181188597))) (q (q (w 0xaa166c2830f75 0xa0c78f42dd997a 0xcae1418a1c8643 0xaa113c283044d) (w 0xa0c3cb433f96f6 0x916122802a8683 0x2e8215cc2830571 0xa0c67e43438506)) (q (w 0x59e1418166868b 0xaa1a5cedb0055 0x2614015435b8f86 0xdae1418e1286bb) (w 0xaa1bbc2831d21 0xa0c71941cf839e 0x36e14180da86f3 0x7520cfc283033d))))) (q (q (q (q (w 0xa0c15741d58506 0xdee1c2802a855f 0xaa141c2831a11 0xfa4064402b9d76) (w 0x24ec00289328193 0xe0e1d384c486ff 0x1baa1c2c6691581 0x62c0fc4387823e)) (q (w 0xe7604185a08723 0x196c361819b0d7d 0x57451f842a8337 0x21620aec4050936) (w 0x25121d3c871008e 0x3c3a1d8c37f0002 0xece4188a69008e 0x20c41d9805f1301))) (q (q (w 0x1ff21d9c0050d9a 0x19742e983390dea 0x1b2402f43bb8f6e 0xeec02f43bd9302) (w 0x1b2433f8e1b1302 0xecc4c886c90b7a 0x193c7ac8b5280bf 0x1f9402f86830632)) (q (w 0x15c53783588767 0x25d4028835080af 0x262c02b839d076e 0x3c14426405192d2) (w 0x1de43f088e700a2 0x217c34688271042 0x16243f2850f08e6 0x146449898b12d2)))) (q (q (q (w 0x224c2a787711e09 0x18440ae883a80af 0x25d418d8335067a 0x15c2b7835906ae) (w 0x6943f286ad109a 0x1ab44c5867f00a2 0x17c1d989690fca 0x2a6054856a80a3)) (q (w 0x11cc30d89e90695 0x2a044dc868d0d0e 0x1d44918f050ee2 0x2a442688e700fa) (w 0x2a644989690b12 0x25d467785b31171 0xd24215856f0c52 0x10a4201825f00ae))) (q (q (w 0xfb442f883b109a 0x2a402883bf07a6 0x1f941d38893031e 0x262c1d989690b12) (w 0xc8c591405180be 0x21ec41e88dd0b12 0x19e4239804711ca 0x1f94136805b09ae)) (q (w 0x1dc46bc40578d9a 0x1440e480568153 0x2e6a028c05f0766 0x124472405787a6) (w 0x136c28684730962 0x11c34184ed11b2 0x144366826d00ae 0x72441e404980be)))))) (q (q (q (q (q (w 0x57641387791e0a 0x239446e887b1792 0x2e4286866708e6 0x14341804909a6) (w 0x9b402b80470caa 0x1cfc02f80510d9a 0x126366826d00ae 0x66412f88d5082d)) (q (w 0x15c2c6821c80bf 0x2e626985151b82 0xb2c0e7863916a5 0xd741a7835900b2) (w 0x112431c8e00839f 0xf6a10ec3390cbe 0x121c07442cb837e 0xd2613983848647))) (q (q (w 0xe1622f83891075 0xe762458d851595 0x21342c489bb08c1 0x1ba466c83e31316) (w 0x6441ce89930362 0xe7625a83bf0916 0xe9e2658a1f00ad 0xe744388ea11c7d)) (q (w 0x264444983a712ba 0x10a4213896914da 0x103c22383851226 0xd54199833b0802) (w 0xe762008c58870b 0x36521d3c0e51391 0x26e447643b38c32 0xc418143bb9502)))) (q (q (q (w 0x1014050834f01b6 0x226418c820b1b9a 0x191470740a19da6 0x32c42f0805a8793) (w 0xcec69d8da087a3 0x42442b830287a7 0xd921ebc13f1d42 0x4fc750810910ae)) (q (w 0x2f943fa834487c7 0xf4c1f1835b09aa 0xc4c2008a3b0c4a 0x621e9c7e507be) (w 0x278c2258017007e 0x18b46e883450222 0xfe1e984010c4a 0xf7e3ed83c91245))) (q (q (w 0xcec4f18c1b0029 0x132c01f891c87c7 0xd2c06789e30032 0xf7a01fc3d30022) (w 0xa5a1efce4d0592 0xfc1ef81111ba6 0x5341aa403f8802 0x168c1eb83011b42)) (q (w 0x42475083d30802 0xf8a0a6c13f10ae 0x18942138301026e 0x3a840848857029a) (w 0xfc1e98401027e 0xc6c3bd8922807f 0x10ac31285a30852 0x4de1e98401007e))))) (q (q (q (q (w 0x132c48e80d708e1 0x189c78581370032 0xf4c01f842b0c4a 0x1fb400c403f8802) (w 0x35e01f84a10936 0x10941a88d3710f9 0x10b418d87b4826f 0x17e42688ef3026e)) (q (w 0x100433f805b00ae 0x35c01f84a10936 0x4dc4f28368829b 0x231c1998ef30802) (w 0xfac06b803f1c9a 0x4de268814d0792 0x10c40078303101d 0x5341f58137002a))) (q (q (w 0xfc24d84a101ae 0x127425285f8807f 0x4de0ed8e0e81af 0x197433d84dd0d71) (w 0xf260008ec8829b 0xf4e5408a1915f1 0x34021ebc64113fd 0xf7e16d8e350c36)) (q (w 0x38d40ef82351109 0x144a2890b15ca 0xbcc3d382db04e6 0x24b43228d4712a2) (w 0xf411581d0846b 0x18c476b86f31ae2 0x2dc346422b8c5e 0x109c2398691129e)))) (q (q (q (w 0x14f431c86650b0e 0xc643228af31dae 0xe2429b40b7925a 0x3a0c1ac835506f2) (w 0x236400282ab03ee 0x2dc496831907c7 0x155c37943e981c6 0x7dc31c835906aa)) (q (w 0xfa40cf8b13196a 0x24b418c80e3016e 0x357c1f18428816f 0x6144968319016e) (w 0x6160e5853c816f 0x2daa0cfcea706b1 0x2b4c4a643e38c86 0x120c38a86e687d3))) (q (q (w 0xfd63f18f1a87e7 0x207a205c4e11989 0x10665458e8b00f6 0x207220ec389095d) (w 0xeac09644238916 0x193c29c83550716 0x1ec20186390632 0x106620c8a8b1d16)) (q (w 0x12846fb8c5500b5 0x1cc44c83191da6 0x10645968a8b0fb6 0x54c0c044258c9e) (w 0x17402d845f08ca 0x1f6c5a983ab00c2 0xe243278b2d1516 0x1cc1aa84191132))))))))) (q (q (q (q (q (q (q (q (w 0x193c5968a8b0fb6 0x1cc1ac83190832 0x2cb418c8a8b0fb6 0xc0a030c4190c9e) (w 0xeae1ac834f00e6 0x391c5a981530491 0xe2400a846508be 0x193c59683ab07aa)) (q (w 0x106444c8e8b1516 0x18403983550676 0x21419540738632 0xdbc1838355095e) (w 0xe241f580730606 0x226459680610756 0x3a2c5458419054a 0x3772030c3190c9e))) (q (q (w 0x1ce25789110b32 0x652124c1f715e5 0x2644449884d097a 0x181435c8a0b1326) (w 0x38920cac3ef0bfe 0x25320cac19503ee 0x2de327840f016e 0x351c0c68bdf12c1)) (q (w 0x257c443884910ca 0x193c05b819512ba 0x18bc1f783eb00c2 0x21c1a2844b0492) (w 0x127c2318b530062 0xf54039840308be 0xd3c1c483eb07de 0x11cc030831906aa)))) (q (q (q (w 0x385460c8072816f 0x6020c6c3990632 0x2ec30941958a12 0x7545a940bb8a2a) (w 0x75618c807d0062 0x2f2124c1f503a1 0x264444989930cd2 0x1814555814d10e2)) (q (w 0xd6429e85870bfe 0xc64018803d033e 0x264a05ece7700c2 0x25740cfc8930692) (w 0x1e844ec88711322 0x18474580bd068a 0x2f6200803f1cee 0xa9623e81bd0f5d))) (q (q (w 0x103c15284e7035d 0x63422f84af08fa 0x13c0e842a5807e 0x13e23e8d471e02) (w 0x264444982a512b9 0xd64019804f10e2 0x117c257841d08fa 0xfc19c818d017a)) (q (w 0x2dc03083190c9e 0xd8c2cd8346809f 0x209c2c3868c817b 0x2de40fa8b810c1e) (w 0x7541da8e6703a2 0xc647418347069a 0x21c402780b708e6 0x26440de889300c2))))) (q (q (q (q (w 0x6bc32d82e0831b 0x6445a98f17036a 0x1cc4ae840308c6 0x26440c6833510be) (w 0x2dc05e8473081e 0x224c03088710c9e 0x183a05ec04f129a 0xed47418e670492)) (q (w 0x2c841a08cd9007a 0x2f460c89a30b32 0x18443880b70632 0x264a01ec04f129a) (w 0x95430381b30cfa 0x184c05d80870b0e 0xd14068818f032a 0x26841da8b530606))) (q (q (w 0x18e41a681d5076e 0x3a0c1ca83471322 0x388c7728af30a7a 0x21c4449803d1dae) (w 0x2dc03083191d16 0x8ac505403d809e 0x21e18c80470dae 0x26842cc86d10c15)) (q (w 0xd1c1a683b5010e 0x13c01e80051d06 0x12ba01ec319016e 0x18e403a8c351056) (w 0xde45a989a30506 0x193c01e800901b6 0x44201ec0610632 0x10a431c84051486)))) (q (q (q (w 0xc64327803d084e 0xf5419b403d80c2 0xfac039404f802a 0xda4182834f06b6) (w 0xd74745830306ca 0x37aa039c319007a 0xb1a027c04f07c2 0x1ca043c33f0c72)) (q (w 0xf40438319009e 0x18140e1853c809f 0x182401540738cca 0x16403188e7030a) (w 0xdbc6f5862f00e6 0x2d4c1ae8e8b010e 0xc6401e804f0806 0x62c0c040598c9e))) (q (q (w 0x1c8c68e88da80e7 0xefc42c80730296 0x19c03a805500a6 0x3b4c030805906aa) (w 0x117c2398b5301c6 0x37ac201835b08ca 0x3a2c043804f06de 0x14e18c803d06ba)) (q (w 0x2d4c02981c315e5 0xf601e804f0806 0x13e20284030259 0x13a4029c62f1991) (w 0x1a4c2e882a880ab 0x1ce030849680b3 0x15ac12f812717b9 0x184438803d1316)))))) (q (q (q (q (q (w 0xb0a043c06700e6 0x3b5c1c98be51c56 0x244c01e83191c4a 0x22cc06781f70802) (w 0x253473b803111ce 0x15c0e74031810e 0x1ddc3e98e6c810f 0x44c2a88922816f)) (q (w 0x894086837b0056 0xae1c985af154e 0xdec0898d6d1245 0xac34a8b21021a) (w 0x72c0c28af30c76 0xc401e83190c9e 0x1c8c05b402b91ce 0x3e1409980b78e42))) (q (q (w 0x25fc49081271ace 0x224c711897510e2 0x18403980e30386 0x262c0158913129a) (w 0x72c57940bb807a 0xc6405d842f11ce 0x82c4ae40bb8056 0xc4745802b0176)) (q (w 0x3b4c02b83588057 0xc401e831912ba 0xd446ad841c8177 0x107436e83fe817b) (w 0x197419c8359070a 0x13b4018803d0632 0x3a409040cf8176 0x253406780bc81a3)))) (q (q (q (w 0xf44c5831901a2 0x25fc03088711242 0x13b4015803100e6 0x224c23989910176) (w 0x33e1998354817b 0x18443880bd033d 0x2f64c880bb0056 0x21c449080d11125)) (q (w 0x331c4c8898b12fe 0xac4c8803d00e6 0x2ec05e8913129a 0x27ac21c40bd80c2) (w 0x13e41df8353064e 0x1c8c54089af0fa6 0xc4039871b0e32 0x184438802b0176))) (q (q (w 0x56c15a885c81a3 0x5b42e184590e52 0x1cbc514877102ca 0x7c14687591502) (w 0x2484068814b0046 0x224c07a800312fe 0x1cc01580bb10e2 0xe030803d1316)) (q (w 0x25fc49080b71acd 0xac01e898b01ea 0x12dc25d806110e2 0xe44980bb0006) (w 0x2c841998345038d 0xc4a68e771226 0xc40308319003a 0x2c82001c0bd0056))))) (q (q (q (q (w 0xc418c8913019e 0x38841464031817a 0x228a05bcc4f0f26 0x5140a58417024a) (w 0x1cc490889301e2 0x18443880030056 0xf44c58031129a 0x2da067c7190ede)) (q (w 0x1c8c12e8a810fa6 0x3c42d38b2b0e36 0x33c4d789011126 0x2f41a089751f0a) (w 0x2ec0018031129a 0x21c44bf80730056 0xf44c5892100c2 0xc44a681270a46))) (q (q (w 0x2bda001c06110e2 0xae473819713aa 0x65c0158ecf05dd 0xc665f84448057) (w 0x1d22039c6cf1c15 0x3da05bc6eb05be 0x8f422440bb89be 0x345c54480bb00b6)) (q (w 0x100444d8a0918b6 0x236a05dc8e70cb2 0x239c05d800b007e 0x19a4680887a8177) (w 0x239c00288df0b6a 0x371c52040bd90b2 0x2f4473800511be 0x239c36b8df8817b)))) (q (q (q (w 0x6940f88858819f 0x38ec1ec85150346 0x239436b80cf08e6 0xd7a05ec8e7017a) (w 0x2f605e88e70c8a 0x33c068c0570a19 0x20c436984a30432 0x11205ec8e7017a)) (q (w 0x239c05e88db0fe6 0xf043c78b54819f 0x65c3b787c709f2 0x146c588de81d3) (w 0x3de47380bb11b2 0x29f441a87790055 0x23ac022800511be 0x2f446d80bb16ca))) (q (q (w 0xae47380cf1d9e 0x277407d81bf016d 0x11bc3b781f91d86 0x237442e81290256) (w 0x290411385f504e6 0x3b3c01588e51412 0x23ac5b280f710b2 0x234c4708197019e)) (q (w 0x1446f80bb11b2 0x239c05e88db008a 0x2de32a81d28057 0x236a015c02b10f5) (w 0x23ac6c581ed010e 0x1843f98c1910b2 0x1446f889b0632 0xac25a80bb11b2))))))) (q (q (q (q (q (q (w 0x33d2043c8e70bc2 0x10c08a8a930c5a 0x93c02b851702a6 0x191436984a314d2) (w 0x21c47385e10056 0x20d43bc852a817b 0x1446f82db14fa 0x236c473802b096a)) (q (w 0x162c3e640cf817a 0x1bb437d847306c2 0xa2c0a48021184e 0x11ac1d381330262) (w 0x21ec24081271f0a 0x234c4708a4110b2 0x12d405d88d9081e 0x23742b785e10056))) (q (q (w 0x236c00288df010e 0x33c47586c5017a 0x129c222408791ce 0xae47af40bd8056) (w 0x2f41eb88a1059a 0x33c47586c5010e 0x21e47385e1000a 0x237c6c5803111d5)) (q (w 0x2ec46c88e7000a 0xc604388e50056 0x18c434d81151bf5 0x128c50480430c5a) (w 0x1b44322803111b6 0x2164473808711ca 0xeb41dc860a8063 0xac2cc8293142a)))) (q (q (q (w 0x239c04388e50da2 0x326c16f8746817b 0x1dbc01481bf13ba 0x217476185f5168e) (w 0x37ea067c273032e 0x33c46d870d02a6 0x21ec520827308de 0x18c44758ecf0062)) (q (w 0x2f446e8a091a8e 0x234c470808711ca 0x237c05d88d90c8a 0xac25a88e7000a) (w 0xa1c0b187ca8063 0x2e044dc87b31b96 0x20d4416882f03be 0x3b3c334899d15fe))) (q (q (w 0x236420788e111d6 0x237c01584b50176 0xc447488e7000a 0x6a4472408784e6) (w 0x4fc5208087053e 0xc402288db11d2 0x160c475408791ce 0x2ec46c802b096a)) (q (w 0xc4474808710b2 0x11446d802b09b6 0x3c42043c8e70062 0x20d40ef8767187e) (w 0x3b3c1398a4b15fe 0x140415e40bb9482 0x11446d808709fa 0x2f601588e70062))))) (q (q (q (q (w 0x23ac36b813d11c9 0x11446d80870d9a 0xc4474802b096a 0xae473800511be) (w 0xae01580bd11b9 0x20b44dc8d651665 0xc601588d712b2 0x16d43518ecf0d55)) (q (w 0x235c3b68a40810f 0x2f65c088590056 0x311c63780e910f5 0x235c46988e1033a) (w 0x1b4c5c940cf8056 0x3de47380e98cb2 0x235c1e488e911b2 0x236a018c0310056))) (q (q (w 0x28a405e8031019e 0x21c41a883313ba 0x21e36882928063 0x236c2a280bb11b1) (w 0x21c47480450cd2 0x2394351852311a6 0x2ee42c88e70062 0x2e2a2800b11b5)) (q (w 0x23a4005858311b1 0xc447288e7010e 0x169467040318176 0x3c3c4e984e309ba) (w 0x239c3218045016e 0xc4475802b1136 0x236c1f188e68177 0xc601888eb0176)))) (q (q (q (w 0x1e1c02b83971a3d 0xce432f851f0b1a 0xc601882c08177 0x2a05ec0f90539) (w 0x1b546fc400b810e 0x11341208448810f 0x7bc17140cf8cb2 0x59c5208859051e)) (q (w 0x113406786830db6 0x12d401588d70c72 0x2e4c00586a30062 0x26fa08ac8e70cb2) (w 0x11341018167067e 0x2c4728031096a 0x48608a88e70cb2 0x16fc54c80331e45))) (q (q (w 0x39f2092c31d0c86 0x49429f85f90066 0x365c182831d0de6 0x4540908409080e) (w 0x226c47386430016 0x51a005c031096a 0x12d444d80b7008a 0x239c32188eb0062)) (q (w 0xf8c46d400b8016 0x2c78788e7008a 0x80428740338056 0x28cc5e888590346) (w 0x1a2441388210ef2 0x23ac334887b0922 0x239c02288db0066 0x2c46c8f0f0792)))))) (q (q (q (q (q (w 0xac46b8031096a 0xc606680d88017 0x2172019c0fd03f1 0x3666f980cd85b6) (w 0x3714067830913c1 0x94c1388a19096a 0x199447286910b6a 0x1432c8e2d11be)) (q (w 0x11cc4708ecf11ce 0x1a0c43d819d0d46 0x12cc3248f0f11ae 0x33e01584ed0016) (w 0x290208ac5410791 0x65c01588d70066 0xce067885910f6 0x239c02286c508e9))) (q (q (w 0x2f5a019c03311d6 0x237c00584731612 0x190c0a38669000a 0x235c1e4803311ce) (w 0x28ac43c40cf8056 0xf241fb8a191372 0x20b476789c28243 0x2c23985230242)) (q (w 0x237c1e4866916d6 0x33c26184c1000a 0x235c4738643028e 0x33e01988db0056) (w 0x209c07681df1e21 0x27bc5998dcb15ba 0x62c17140ed84e6 0x21642c184b51cea)))) (q (q (q (w 0x1b5c76780ed1482 0x2dac0a380cf11ca 0x239c002864311be 0xac46b88d30792) (w 0x236c00584730a46 0x383c47340cf8066 0x33c46c803311b6 0x16d45848ecc81db)) (q (w 0x11cc33480ed11ca 0x236405d88df0016 0x9ac01988db019e 0x2c07b88e88017) (w 0xcc46d80cf11b2 0x23ac5b588e68017 0x9ac01988db0016 0x37b45c9400b8086))) (q (q (w 0x33c46c865901d2 0x239c005803311b6 0xce71680448017 0x2c46e856f0581) (w 0x2bc17a404391ca 0x63c7d140ad815a 0xf2424883f701e6 0xf245638a40815f)) (q (w 0x216443d802b11ae 0x21ec01588d7015e 0x29045c08d768177 0x23a42c4868d104e) (w 0xac46b800b11ba 0x23441d240cf90f6 0x3a605d88d90da6 0x3a44748491019d))))) (q (q (q (q (w 0x239443d802b11ae 0x112c08e83de819f 0x16d40c7850d01ae 0x1b4c468805709aa) (w 0x226c47582e311d2 0x1446f802b11ae 0x63c05d88d911ca 0x33e43d80cf10b2)) (q (w 0x12442c4815d0d19 0x235c06783bd11d2 0x21ec00588dd0056 0x239400280bb11b2) (w 0x23246d580b6819f 0x1436287110c82 0x236444d84e70cb2 0x236c01580450176))) (q (q (w 0x35dc01a806e808b 0x23ac4698ecf0182 0x237c46d802b11ae 0x237443d80bb000a) (w 0x324201ac8e10016 0x1c7c129827b1432 0x2ec46988e110b2 0x10c00588dd0a36)) (q (w 0x65c01588d7090a 0x12fc00288df10f6 0x23ac46d88e5006a 0x35dc52080cf008a) (w 0x1144758ecf0182 0x2c46e88d311c2 0x2ec472800511be 0x236c43d802b11ae)))) (q (q (q (w 0x1a9470b400b819e 0x2a4420f86210c32 0x5446154035859e 0x383c31586d705da) (w 0x2ec46c803311b6 0x27bc6bb40438016 0x4dc36b804311d6 0xcc71688db11d2)) (q (w 0x21ec01588d70016 0x15b2005c0bb11b2 0x2a54068402b8672 0x10d2019c4d30d92) (w 0x2c4734043893a 0x3a7477d88608017 0x8c433b869e808b 0x2fc1f38f4f045a))) (q (q (w 0xb3434d406f818e 0x22aa05dc675177a 0x197419740c19026 0x33e1fa87a8818f) (w 0x21bc4ad819d05e9 0x3a65e7868881a3 0x3b6269884f0015 0x225207bcac710a5)) (q (w 0x2542090c85b0b72 0xdaa092c93f0002 0xce476c412d84e6 0x1fe03f800a8263) (w 0x2a09bc0470015 0x8d44a0413d91ee 0x51e09e840f026e 0x1dc455980cd12a1)))))))) (q (q (q (q (q (w 0x52609b89411502 0x2e94379831517e1 0x1b4431a8677036e 0x7c77141518b32) (w 0x2a440a5816d1b8a 0x1c6c091811f0e5e 0x1a841e98c630eb2 0x2504079819d11ee)) (q (w 0x148c49683e910c6 0x5446ba8473110a 0x51c00581370da2 0xc2c18684b882a3) (w 0x3646258153999e 0x576079819d05b6 0x2ac045898905d5 0x5b46ae86eb0df6))) (q (q (w 0x47c3978a910296 0x1d643b8871b0246 0x23dc35083d318c6 0x251c239888501e6) (w 0x218c005819d1216 0x250c09b894107d2 0x22e0a3892d02a2 0x1a842cf81490815)) (q (w 0x254447b89d3016e 0x242c4a3848502ba 0x24b40058641115a 0x25041f48863028e) (w 0x22c0a88943026e 0xa44137408b910a 0x149c57b81ff0412 0x1b1432a80051ebe)))) (q (q (q (w 0x2504139819d0566 0x282c02388f7125a 0x2c04583e910c6 0x1a9a045c6c50caa) (w 0x3e4541414794ca 0xfa417988628293 0x22e0458951027a 0x5460ce827303d1)) (q (w 0x2a5a01ac0fd0069 0x794005415d8342 0x5960e5800a82c7 0x2a0b3c09b1245) (w 0xc4b4418183c6 0x636155800a830b 0x2a0cac2730a49 0x19a4610417982f2))) (q (q (w 0x26e40748dca833f 0x122c34640e99502 0x385411e85f88353 0x3b020d7c33b0802) (w 0x3e2443241b38052 0x19d428941b58902 0x1374271805a836f 0x72e3678e4e838f)) (q (w 0xc020e7c1fb0015 0x4dc46341d19d16 0x2dd409e41378602 0x177c4e981d38fa2) (w 0x4dc40682070c16 0xc0400288570fb6 0x75436881d283ab 0x4dc406830110ae))))) (q (q (w 0xd8c3ed83e10f8a 0x248c192838f071a 0x67407181f883a7 0x23dc3ec86810856) (w 0x203410687db1a8e 0x10043228dc9026e 0x2c34183010cb2 0xc043fd88c703a6)) (w 0x75471688ca83ab 0x1fec18088c70fb6 0xeac30110ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,16644874453),(2,2040039),(3,6287759922768338561930628631150596),(5,168),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(16,1261025489527685125),(21,127008694263961),(23,62871780490838325389951121),(24,2535581006945266102475023456608276),(25,9408979020254092689623),(26,4612100396326914007069),(27,66800826311576018872311944),(28,62870636617056572025143429),(30,16175112405),(31,15101255893),(32,1121514519010779269),(33,1139534415615606897),(34,116558433525781),(35,16711950505),(36,77078208559970587239448724),(37,140204443664408),(39,117112150016204),(40,9408920465211793801364),(41,1148548762098712766),(42,1148548762098589886),(43,131956496613585),(44,5132046388157585925557391514157108),(45,131956026753228),(47,37783101313535718560268305),(48,15369674905),(50,4686036000757250433049),(54,123709689479301),(55,344406966341324140223095178680866914238596),(56,1040451373978804359),(57,1148550411231813822),(59,67707742059714627722715161),(60,572010485164728345),(61,950348592085876873),(63,10268844169),(64,9408839372927153684625),(67,1139543211977195740),(69,139104932773974),(71,4612122901679660310548),(74,572025879535198230),(75,314470925711982435748956061728),(76,1216014784571498502),(80,69219305198679716432904245),(82,123708950913159),(83,77380661434359820211380431),(84,228701640040465),(86,175927296401417),(87,47834460299289),(91,77078356174464369454448802),(92,1153061707440644256),(93,42540468506038256928280749610683056181),(94,11437368682001281228821),(96,38387896287281850947977286),(98,37783101322569309785161745),(99,9445881516149850865826),(100,72845344589573133771571336),(101,14430101657),(102,175930384064541),(103,12581147889262788116516),(104,11806997194240185729072),(105,114859316620756203868667949),(107,9335065932723656384674),(108,4685909890619888869401),(109,83572884037685),(110,67),(111,8892402614602286104749),(116,126039519665315239464747061),(118,9408924972110761877666),(123,684615868541739032),(128,69822545395734),(129,15975357804924149080102),(130,263407994123709836569747424195309331632810708187529220),(131,4612068841989846761484),(133,117107988783156),(134,9002857882567748780084),(136,684629066775560245),(137,117107988668468),(138,69825498636373),(139,116558434312327),(140,116558434312245),(141,130857387475110),(144,138552692973661),(146,1144053407936053374),(150,138555109834805),(152,1148544913673740498),(153,3579078225696647258134),(155,1013418227852689540),(158,2039860),(163,314473646385444452012183388222),(164,3136185210800812793878),(166,1153061708313092311),(168,572010484694687769),(169,1416241616613740123146443372425425979894341652),(174,8191286718313780134033),(176,14161494171),(177,15503515783),(178,15369281588),(179,1116972981668667524),(183,12987070831176628543513),(184,9408979020803176939572),(185,7674638251220450508936),(188,16711950360),(189,572025878662856733),(191,126035128889807458127224885),(192,15503581351),(194,16644743268),(198,2039961),(202,562997787881807901),(205,631424382291869186307911303358),(207,1711437685778456605),(211,1013431976714248337),(212,1711436585126076445),(213,4612194981816908349508),(214,127008022667411),(215,9335052418626105172130),(216,140202431144086),(217,25388807397082652425232390),(218,15033630753),(219,9445881522748867059900),(220,1153045214363558048),(221,633901773896676373163667005650),(225,11074183220),(227,1148549861341847756),(228,140204444491921),(229,9408924968811891450064),(231,96768164659336),(232,8449568160791298883716),(233,8412670169044252409988),(234,8412602587011490021462),(235,1026915284114505781),(237,16712114228),(238,213862125658156),(240,46691668915620048241965111133295812628),(243,633901773896676373164002549970),(245,126455515504774),(249,135254830145683),(252,69822545395732),(254,1769972931565568044),(258,5192925808246003604028584816705740),(263,4686036006804967432254),(264,102266259734690),(270,1148544913472413903),(271,1207024624592855044),(272,12013690932),(273,124522790793945286000713750),(279,633901773896676362166604251298),(283,16443416628),(285,1391681011582771229),(287,1148557009844699232),(289,77078282337941328869294242),(290,77078356138427325426712628),(291,1153058408704434326),(293,572025879736524820),(294,37782658542159797596454929),(296,633902378470275654318923940002),(299,76171514195260164309352596),(309,16443547700),(310,9445881520549575532763),(314,1148554810352066750),(315,3959685142),(318,1148554810687889621),(319,257522057164249040121491521541),(320,140204444623061),(322,227796987340456418969676578828),(327,123709823836305),(330,139100906020916),(331,16644243509),(332,16912982069),(333,9445881518900643741918),(336,139100905906228),(339,122060220711059),(340,1139514621251829812),(342,9408979024651468054580),(343,74959304463343812181368885),(344,1148557009375043636),(347,15385134030717125541914),(348,105016045436981),(351,238708374114582548),(356,118211795263540),(357,4612194981816908029997),(359,1927609366165757972),(360,391847255998668820),(363,58492928527080002236423593118786592788),(366,77078356138423477672886324),(371,1139542661952872654),(372,1121514519010656351),(376,124826276857169123924820030),(379,9187564039927376830671),(381,262474421489161483201370275844),(382,32039670540121858879045636),(383,1139543211977195725),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459212463857246217),(392,1459221259950268420),(399,633902378359595188228338614447),(400,8855121764102300934165),(401,563012082338471968),(402,1026937276964839556),(408,15503483006),(415,125909249073204),(417,9334737104521325355032),(418,684630166488514613),(419,1035945575865442438),(421,120960574447668),(429,990909030104334388),(432,15053020595190753755202),(434,923326993851793540),(436,932334193106534532),(437,1135043459766722610),(438,9408974517204422500559),(439,986377388634980484),(440,119860593524899),(443,9297843628468399939605),(446,841829452995864751357164568580),(447,14227914836),(449,274854728797776962301364633666),(451,14942159951025582161924),(456,88519209295892),(459,1108012517094457479),(462,140202162692303),(464,13208337187768711651407),(465,108202919607636519910367311),(472,1139537163924963430),(473,563003286044172317),(477,1878069771338424340),(478,9408979020254428274903),(484,8322211925),(488,1013429777355882700),(489,1878051627853062164),(491,1148557009912299708),(493,4612194981816908029988),(495,4685968408275369271318),(497,140204444524769),(500,14362550358),(505,38388006895679352244445208),(509,74357940935342691024519315),(518,69822545526804),(520,1139534415213011092),(523,175929443950609),(526,1135030266232520913),(529,15385147560757058314260),(530,1080989819751538841),(532,120960574849172),(539,391859901523468313),(544,15237433991083321770006),(545,4686036006804967432262),(549,122060220711062),(551,74356870952116171274305589),(552,17114521735),(563,1121518367436087494),(564,609140252142318315476731732115),(565,468430991934038023),(566,130857387729111),(574,132506520756388),(576,10201341985),(587,16644243489),(588,168797668150216573936684183444274720972806),(596,108210298305266003730644999),(597,1842034377115516977),(598,7261734061884462672133291944763462),(604,2576128492272046993798199070875652),(610,262472306053458114634320543810),(611,311992929976338370547801489474),(660,309517049934625056153189687313),(670,129757741613220),(674,1121528813736173783),(675,572025877857304605),(691,14942245541958624911366),(693,16644120592),(698,34088417525792),(699,309519165997544756919495245870),(705,572025878461734937),(710,127008694296791),(718,13245334264205454065726),(723,1261023840260243476),(727,1135039063399170220),(748,9372026984762030350542),(749,1080995317645164718),(751,1144045712428351662),(762,34088417493014),(764,981902929958592674),(782,508960090515701777),(785,140754200461523),(817,1026943325017047140),(825,136354543165644),(831,1966243),(839,508960090381336593),(848,169330495365145),(852,4685909891718997811222),(856,1445703311289425927),(863,1153061708313116862),(864,572010484828905497),(879,4686036002953320726557),(881,1769950938648330244),(884,1148554259388358860),(885,1823994134176776196),(889,1121526064957112516),(890,1139547060267884750),(891,11843318661460032880688),(892,29319919505397767626555414),(893,2435051291319650533380),(895,262460819450183652363227676676),(896,138552828133500),(899,33852911673054519103692804),(900,3350799),(901,3481873),(903,14905469169393964777511),(910,3449113),(912,3514649),(913,3547417),(914,3219739),(915,3318043),(917,136905774579798),(918,227806659927749071908561387532),(919,3514653),(920,3547421),(921,130857387319462),(923,12544348973407935283220),(924,1139543211977121945),(930,262470492258846274375257702404),(931,1783483730447679532),(932,1819512527466643500),(933,1842030525603495980),(934,33853833920188962826453008),(947,3547447),(949,1148544363783618662),(956,3547457),(957,1121517267924459668),(958,8523395679381877997718),(959,3252549),(961,3318085),(962,3456759802610970293228242346074146392454111236),(964,1148554810285105367),(966,572003885477240854),(967,14942340130748496445506),(969,14610298737421724516418),(972,139102583947292),(973,277330608654923736974124138512),(976,75263823593770421912248452),(978,1143983578141630485),(990,4686036006802215575572),(994,954843394345042004),(1000,1134987379439861884),(1004,1143994578694602878),(1005,131951194325124),(1007,3416421),(1008,3449189),(1012,3383655),(1016,197370860912662),(1017,17114833145),(1021,963850593599782998),(1022,631425893670446080635820359842),(1026,1035908187637710950),(1029,684627416702812184),(1030,1008886589873487968),(1032,657604719426961424),(1035,9335065928322052685958),(1036,6247244621162274576897000062631940),(1038,1878069770264682516),(1048,138555177050236),(1053,136354073264332),(1055,9445818456959310586071),(1057,4612068853535994019869),(1066,1121518367436087446),(1067,1335320),(1070,175928370511901),(1071,1117016417478811854),(1095,1139531666433941652),(1102,1121520016703504534),(1103,8486457093106046279701),(1104,9445881522747256512685),(1107,135254628819091),(1109,13208440776058035019846),(1115,77078356133923176916361426),(1120,563017030140674077),(1121,16980549846),(1122,37783433336941040001228877),(1126,76171182027723709994508341),(1143,9445818456959444811983),(1146,138555176222816),(1148,4169459615996366290961),(1152,1540284404982276118),(1153,1026942225304125638),(1154,15385147569556574478372),(1156,67400824415692776066433044),(1161,125908847091925),(1163,135254628819094),(1164,238718271262851104),(1165,8276094665860639745236720230613024),(1166,1108007568822427798),(1169,136349240836228),(1170,932341890627543176),(1179,1012738318503066872746860396548),(1202,175928370511897),(1216,1148557008301646014),(1220,222108462866476),(1228,1121517267924459716),(1231,1540282755446382614),(1234,139654687866904),(1236,28412966809682178847457300),(1237,28412966809682178847457288),(1238,76473007681313984837451938),(1239,3383639),(1240,3383607),(1242,2287634973514098982932),(1244,3416445),(1249,14093884496544566927422),(1251,140204377366732),(1254,170434436784181),(1255,13134644792563942072388),(1256,9445818456957900816520),(1257,1148557009912430812),(1260,1148539965200285846),(1262,3383679),(1265,123709488226454),(1268,1387137825643929625),(1271,11401240891563361427581),(1274,2892061),(1275,11363649242107862032389),(1276,1098995421161300116),(1277,2793793),(1282,4686035998008270110745),(1283,3911169158622877229081),(1284,139104933036273),(1285,140754200477909),(1288,3121461),(1291,572004987136548889),(1292,3416405),(1295,132506252247176),(1296,1148553160883421371),(1297,29319919527919614859722784),(1300,3514721),(1303,127008023134358),(1304,262466260059102798556430442500),(1306,1121514519011033236),(1307,563012082002665504),(1308,1261131042643951636),(1309,1099002018432434381),(1310,1720444885033402430),(1312,1253428),(1315,14899929223),(1316,210015244730462),(1317,210015244755038),(1319,1148541614467235975),(1320,631425591586668718407550746814),(1324,2629943),(1327,1153054010859290784),(1328,1387155418031357977),(1331,1135044011738538108),(1334,16980549716),(1336,262470492037476332793191841836),(1337,16980549684),(1338,84122707067025),(1340,968383332164452484),(1342,14093884491596093440062),(1343,13758939272),(1344,3416373),(1347,9335137994716412084388),(1348,135254360342663),(1352,3514709),(1357,9335052421375286984858),(1360,1139532216055480416),(1362,15033639008),(1364,38388006967746293205024816),(1365,140754200223957),(1367,1099004218327728261),(1369,1148557009912471759),(1370,115465033918152339079282710),(1372,85838345315523856779345932),(1378,169882936098908),(1380,176475173437460),(1384,1008859096646098965),(1388,563000536660877337),(1389,633902378211998707192077582498),(1390,572025878327214118),(1391,20937633108370245921905885530626293826),(1393,9445881522749001416894),(1394,69822344118304),(1396,176480005750876),(1399,13154451537),(1400,9445818456958840709280),(1402,37783433305389451108974621),(1403,1148557009912316094),(1409,123314603042287727034376258),(1412,210565000568924),(1414,20669964324),(1419,175930383663136),(1424,1139547059999383758),(1425,4612172457767900258321),(1426,3514711),(1427,15033171992),(1429,216190375977730068),(1430,1098995421160874117),(1432,1148555905367113890),(1433,208915733127260),(1434,4612172460519632535584),(1435,175925081907225),(1436,9150670551779823460556),(1438,67624126119958),(1441,38386973864499874327928857),(1443,279252317310812180),(1444,391859900382421017),(1445,34088417542176),(1446,108210667240147478122979360),(1447,562996686088282132),(1448,1153054011731607725),(1449,125908377288852),(1451,77380550699847784177729740),(1452,563017030878871584),(1455,1108020213608800409),(1456,9445881516149313994914),(1457,3468379737511440990233),(1461,140204444647649),(1462,4949474988139360190908788021829652),(1466,563003285439946777),(1470,279252317310844960),(1471,1860055372158091323),(1472,3547445),(1476,15385147566807795408964),(1477,208915598639187),(1479,9482747975546707083364),(1480,1157562001888608368),(1481,140754200477925),(1486,1139534415614607388),(1490,1139543212245663908),(1491,1139543211977121997),(1493,123708212650120),(1496,170432825540630),(1497,1878069769794920477),(1499,1148553160883396798),(1500,563009331210223638),(1505,507587455961990950708201242668),(1506,11807303344999421444116),(1513,572010484828905494),(1516,1139528367697231896),(1517,1860034479557951510),(1518,216190375977730056),(1519,69827377725472),(1520,14942159953224739758086),(1521,10330415389651463372805),(1522,1108007568553975958),(1532,1153045214429700129),(1534,1153045213960839328),(1536,14094852773212156780569),(1539,15237483539476121313302),(1540,9445872508951536099516),(1542,4685909893919564873760),(1543,1873567272162672702),(1548,139102919499972),(1550,1148541614467629206),(1552,1711436586065502237),(1554,1445725306757038142),(1557,1148541614467727510),(1558,9408979012007419863202),(1563,140752589545625),(1567,170430141284371),(1568,77380661402821424854696098),(1569,170428463259667),(1570,792315781208162599688567537696),(1572,9408979023553500029150),(1573,314466089898014508338383159316),(1575,12987016787980898795549),(1577,29319845686869884097708052),(1581,139102516822221),(1583,136354408882380),(1584,9150693064279865262230),(1585,436878302859436054),(1587,436896996167753753),(1590,7674638256168252833925),(1591,12987016787981436035104),(1592,1148557009375387855),(1602,208915598639163),(1603,136353871487108),(1604,9408947497255321641123),(1606,127008492937429),(1610,1135029716073300092),(1611,9408924972110761820336),(1613,1787976885251268612),(1617,1148550411634647255),(1618,1144046262788145329),(1619,108312969494662),(1621,1711436584051941421),(1625,118207567093831),(1627,1076486769141743812),(1628,76171329655755785862004884),(1629,9408979022454189686972),(1631,1148557009375371469),(1632,1148552611329007782),(1635,136347831246941),(1637,9408956502805040504967),(1640,1117010918779699332),(1641,391842306787057684),(1643,127008023117960),(1644,136355616866513),(1647,9187478468785342161058),(1651,631425893670518139329705582754),(1652,1148550411231936732),(1653,1004420928631717972),(1654,1148554810352132309),(1656,1108003719927357575),(1657,11400231966485950660616),(1658,139104933036257),(1661,1585335794821480477),(1663,15238087022376548868166),(1664,572024230267559961),(1665,69822545526806),(1670,114362967720069),(1674,175924880547857),(1675,135254360342735),(1676,572025878663061529),(1680,132504439890055),(1683,15436906723),(1684,13960265861),(1686,73752592523240603670225044),(1688,428359293447726618612752400430),(1689,1441221707330428945),(1690,1080995317645164735),(1692,127008694263955),(1697,138555176222744),(1698,9445881521099734130863),(1699,140204444647665),(1702,1819512527802212369),(1704,170431214927919),(1706,421967749342159459622477478531062644752388),(1707,7674638256168252850309),(1709,140202431144134),(1710,12544240884268098854917),(1711,1121522215592165524),(1713,963853888912793621),(1715,10330613578271906013204),(1716,114362363879569),(1717,170432825565206),(1719,14647097636781151133702),(1720,1121513419298078868),(1723,169330495365149),(1726,572024229194088480),(1727,8296352310013454361379438493581316),(1733,572013784035155993),(1734,4686035998008270110749),(1740,572004984988868633),(1741,37782510954696409709019158),(1744,1108003720128938134),(1748,14093884491596093177907),(1752,1819630178902294560),(1754,1108009218089869462),(1755,130857387548838),(1756,9187564039927511089359),(1758,4612122917624860639254),(1760,1153054010859307168),(1762,12544222866020157857817),(1763,572025879736934453),(1765,20669964308),(1767,1153061708514443439),(1768,1098999269653364869),(1769,1121517267790217349),(1771,1396185709312122905),(1774,8707894651365021622478),(1776,10330568523584135995417),(1777,1261061223655587860),(1780,9076798001593970114695),(1788,1153054010859307228),(1789,9335174021313602404500),(1791,69825296908320),(1792,140203236540623),(1794,140202162692249),(1798,1860038328989499417),(1799,1121530463808921815),(1800,1148550411231821977),(1802,139102651064525),(1805,139104865665236),(1807,1153061708514320574),(1812,1585320401457225760),(1813,1108003719927685270),(1814,139104932995287),(1818,34088216166422),(1819,1080925486777049109),(1822,1720444885033295959),(1825,1098998719897100436),(1826,14430101639),(1828,1878068121400131637),(1829,175926021431321),(1835,132505447014536),(1838,15385147558008279416877),(1839,131957436235919),(1840,127001042673703),(1841,58492522465415955934092620724577763357),(1847,136905774579814),(1848,140200551743650),(1849,72846082459332233862955144),(1850,1121528813467713696),(1851,125908511531156),(1857,1035945575193837702),(1861,15369674915),(1862,32040297760945562395926534),(1870,116551789518869),(1871,119687567288493311217205314),(1872,120960574496901),(1874,51509735027125421816706388805197905924),(1875,132505782591621),(1881,3813863041891659549596842109608065092389380118),(1889,3578947602616963858461),(1894,210015244730478),(1896,1059710829693804739066778370080),(1897,125909182669013),(1903,227056332455986),(1904,1153061708849963198),(1907,12987016787981905371153),(1910,1148541614467260563),(1916,10330559516384881221654),(1917,83568588398613),(1922,175929443983377),(1925,1108009217821393103),(1926,34088417468441),(1930,1153054009516753069),(1936,9335034403677772824780),(1942,1143983581094977621),(1946,1387164214124494893),(1947,1153060607929049303),(1950,13023815693936053395461),(1952,1010196854899879905402200621122),(1953,136349643087893),(1954,623994323798500117755466940549),(1956,1121480429653770372),(1957,136349710737540),(1958,9076883578784056729766),(1960,7707625168553632337382072375427101),(1977,228702579736598),(1985,255044968012293734397450125334),(1986,34155954870289456265691158),(1989,172884213794315999365151217887529065201710),(1994,1153054011597365424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2714383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233a0f1c8570601 0x231c3ed81d30502 0x362c40641d38602 0x20140f181d5026e) (w 0x74c18088c7000a 0x4f20e8c1d103a7 0x190c42b8b6d01f2 0x1f1424186690602)) (q (w 0x2e943e88137101a 0x1f6c1838ca703a6 0x2e4a09bc1d11246 0x233c46386550d96) (w 0x74c18087db026e 0x1f6c7168922826f 0xdc20e9c7d103a3 0x195465f8c891566))) (q (q (w 0x362c023880c83ab 0x1440281d50fb2 0x446388c31152 0x215c00581d30ff6) (w 0x20ea000c7d10fb6 0xd941b78369031a 0x19543ec40478002 0x11cc55080791412)) (q (w 0xc1409b87db06b6 0x1f4441d80471016 0x41b4836f06ca 0x74c0888d7083a7) (w 0xda418281371076 0x11c000836506de 0x248c3688aaa808f 0x11c3fd87d10fb6)))) (q (q (q (w 0xdbc0e88f20808f 0x41b483650fa2 0xfac02b4047808e 0x600b800080af) (w 0x9b20e8c64114cd 0x196c05341d38d9a 0x756271821c814f 0x91205bc641016d)) (q (w 0xf412b41e3807a 0x7a60028a5083cb 0x26b206ac0d508d1 0x19743fe41ed9d16) (w 0x7c617c874483df 0x9fa0fac2db0d51 0x140cd40ff81fe 0x7ee1e6861c8337))) (q (q (w 0x1620f3c64b03cd 0x99400540598d2a 0x80e133800a8403 0x2a0e2c1c50015) (w 0x98c005420784d2 0x20e041800a8413 0x2a042c0850015 0x734005407580ea)) (q (w 0x1f603e800a839b 0xb5a005c1f70015 0x3d2449141f781e6 0xcc418185628417) (w 0x1f6418387db0b8e 0x202c5ba8046841b 0x169c00d42198416 0x1d6444e8721023a))))) (q (q (q (q (w 0x2034707862b0d42 0x82c40580f90432 0x28d200dc9230fb6 0x6c3e281370222) (w 0x866491801b8416 0x19146b886d70c45 0x4dc3ed81111246 0xa043ec41378416)) (q (w 0x82c40587db1a32 0x1fec0238137101a 0x1f6209bc9230432 0x66416d88110392) (w 0x1fec07c8cd305a2 0x1f145ba880d0432 0x11c105880b026e 0x11e491813d1246))) (q (q (w 0x4de048820118d9 0xc2064c2070191 0x21c44bf88931e86 0xb942ea819a8393) (w 0xc543178c608337 0x1132100c53d0a76 0x321c1008c5f0c4a 0x80629e8315063a)) (q (w 0x7c14286210e59 0x112a10cc023004a 0x824108421d826a 0x162418842258406) (w 0x209c3c1868d0b1e 0x28dc5a38b811312 0x552113c2731b96 0x2b246d84155810a)))) (q (q (q (w 0x73418e8f448457 0x8c60428356845b 0x224c49084910391 0x4040c58dc08393) (w 0x292c25a8247023a 0x1b5c70781db03a2 0xe5c694804683a3 0x11b428f85d9075e)) (q (w 0x215211ac3390cbe 0x58c08d423d89ce 0x4bc070411b867a 0x32e45968e43041a) (w 0x33042b287330c72 0x171c08d865b0d46 0x4be67881ea81c3 0x277453e8cb305e1))) (q (q (w 0x90608e8bb0841b 0xc9c25a859d1155 0x91632c8da110aa 0x91e0ec81bd039d) (w 0x8a40eb424984aa 0x17403181cf0186 0x241f78d21040e 0xaa41c4831e80bb)) (q (w 0x19d42cf81b70d2e 0x4c000406394e6 0x7140e74001801a 0x6de7538d0c8187) (w 0x176a0c0c1811e99 0x12741e841d783fe 0x134447741ff894a 0x182c10485de8453)))))) (q (q (q (q (q (w 0x2d7c12842099f2a 0x432e80a703fe 0x3072053c4d30d06 0x401980d702ea) (w 0x605c89810d06 0x247205ccc091749 0x287c18b84b1029e 0x134c118808514f2)) (q (w 0x53e77683eb0cba 0x90a127c6250535 0x90e2e38c9716a2 0x6400a800f008d) (w 0x560dc84d9001f 0x1454288849b00ad 0x135c266800e8033 0xd82128cbfd0032))) (q (q (w 0x18f408642538956 0x95e2cf800e821b 0x5643368279056d 0x9843a7872503fa) (w 0x34009804682b3 0x6c4007400d802e 0x2009c0cb026a 0x31c40ff40018d92)) (q (w 0xfac0a78514802f 0x134c3678df9002e 0x32e0c78882802f 0x1cda0a7c07d0459) (w 0x120c50c89b91716 0x45c08684528363 0x313a086c33b0276 0x1b2405341178322)))) (q (q (q (w 0x75453f805a814f 0x16e19c80851ab6 0x1b420480710609 0x163419c8131183a) (w 0x1c61f2800e80db 0x90c5a88e710d75 0x1b3c2e3865b07d6 0x18c0a6800e8263)) (q (w 0x73a031cc710d8e 0x35bc40c413b82c6 0x1f6c53c8de8829b 0x2c0c746893683ab) (w 0x3a0fec3c1078e 0x1b3c03986bd0cf6 0x378a039c4d30cba 0x3743758567023e))) (q (q (w 0x71c0d78448845b 0x19fc200865d1c2a 0x98624f800e8487 0x7a402981811661) (w 0x3b20c0c00d0b8e 0x43c10540ed801a 0x98e0428e568417 0x14f2132cf2d127d)) (q (w 0x12fc04b4267839a 0x8b45e28988812f 0x9a63bc87231702 0xb6c1778a590179) (w 0x20c41b40bd83f2 0x339c65f86e884db 0x3342137c00d0cba 0x38546e88c5f035e))))) (q (q (q (q (w 0x24ec536800d0802 0x25d42b7818484e3 0x224c2428270830b 0x137412b427188e6) (w 0x3463889d3016e 0x2ec2d482b884af 0x2dc1eb86c5038e 0x190432c800513a6)) (q (w 0x54442940b7801a 0x2dc1328485031a 0x218205dc4731c5a 0x9c405d8279831a) (w 0x9fe74e81f884f7 0x2ec441819704f6 0x11cc71680b704ca 0x95c05b40bb84e2))) (q (q (w 0x3c69380d4816f 0x38ac70a891301ab 0x95e20083450222 0x10043bd8dd3031a) (w 0x1432c86410176 0x12e205dc47304e2 0x7e40808a0501ea 0x2642132c19d05b6)) (q (w 0x1b6a138c0bb198e 0x19645058313038e 0x13b42398cdf1332 0xa43c241c7801a) (w 0x2c346e582d504ba 0x2e044b282f51aa2 0xa613987790ece 0x9cc0a483870455)))) (q (q (q (w 0x9cc0a4812301f2 0x2ec0e381208293 0x33b444b41c784e2 0x2924074882c84bb) (w 0x2ec12e812084f7 0x976138848b038e 0x337c32284b504f5 0x48400686690802)) (q (w 0x9c405d847304ba 0x38c0fc8b9084bb 0x6742f0877b1556 0x9746a184730242) (w 0x2ee05d8271038e 0x95a090c4df001d 0x14200877b1ba6 0x254a0e3c6410cb2))) (q (q (w 0x1b5c41f4257807e 0x1432038c07104bb 0x1b340e984d300ae 0x26c44e6820c83a7) (w 0x371c47a427185b6 0x2aba13dc00512aa 0x372a140c643039a 0x20b45c08e490826)) (q (w 0x63c13f4283906a 0x71c49f888310c2 0x3520e3c8f5016e 0x44471589130626) (w 0x1dec6e98645068a 0x196400284011332 0x44636f893e81ab 0x97400783e50396))))))) (q (q (q (q (q (q (w 0x44212ec93505ee 0x21840c7825d03a6 0x71c49a892f1106 0x7e44b0411181aa) (w 0x6d424888f5016e 0x2de77d8473110e 0x74c2868db900e1 0x23d2038c6cd09a6)) (q (w 0x71e05b865919ea 0x222428d828303a1 0x19a4002888b0a8a 0x11cc0388491112e) (w 0x74c6e3889083a7 0x71c248888b112e 0x11cc08880b700e2 0x1c60c680050176))) (q (q (w 0x99a05bc03f1275 0x8a40074111863a 0x71e36a82ff1e6e 0x2de4c88491016d) (w 0x257426a8893038e 0x74e23980710176 0x21c4078849703f1 0x2da114c0711126)) (q (w 0x74c11489930066 0x224c05d895d08e6 0x4743c6403380e2 0x74e26a81c6816f) (w 0x38c07e84111275 0x143c1f6884c8453 0x13540fc818b0326 0x257444984730452)))) (q (q (q (w 0x2572114c0bb00e2 0x97603880bb09aa 0x64c28783f11099 0x11cc12e86df0316) (w 0x264405d895d12fe 0x97603888930452 0x1354288818b0dbd 0x8a44c8825d0db2)) (q (w 0x224c4bf84730d46 0x8a605d807112ba 0x34d20e5c3eb0395 0x26040f780a7076a) (w 0x72c269865d1892 0x381449d40a7801a 0x264c05389910922 0x257444980330452))) (q (q (w 0xce23980bb00e2 0x114a038c5b5028d 0x372a053c4090272 0x1f406140bb958a) (w 0x1c6c10c8be28187 0x4e607883d30292 0x1f4c79e812304d1 0x1a3c1e68ee718a6)) (q (w 0x2b7a0a3c0f9033a 0x31bc27a84fb07f2 0x1c8c50c87d30836 0x2c8413741ef8e36) (w 0xdd417e421998e2 0x106c21084fb005a 0x2a0450c87d314c2 0x8a607c871b0e46))))) (q (q (q (q (w 0x9760788cf31b95 0x99e4f18db5001d 0xaa2108c00d0421 0x346204269801a) (w 0x9fe0068ada84df 0xc12141c00d102d 0x340b84285801a 0xa2e00685f882e3)) (q (w 0xb72117c00d045d 0x340f1428d801a 0xa460068d2c83c7 0x1e82149c00d1859) (w 0x34738429b801a 0x1ee006807a853b 0x337a14fc00d19cd 0x3406342a5801a))) (q (q (w 0x28600680a0818f 0x16206bc00d01ad 0x3453c4059801a 0xaae0068b608553) (w 0x5a0d7c00d035d 0x341124017801a 0x1b6006806c844b 0x4c2031c00d00c5)) (q (w 0x340ea4131801a 0x35e06b8902801b 0xad401383811461 0x1cbc177816902da) (w 0xb3c12f82590ee2 0x28dc42180351766 0x9e4c8897f1316 0x3320b6c3090355)))) (q (q (q (w 0x264a0eac2710ede 0x6140ea82599c0a 0x6164ba82971316 0x5a472f81570311) (w 0x1cbc09a84e70d86 0x1d6433a82d30cba 0x35dc0138b471326 0x61449d80fd017a)) (q (w 0xa5c019843304e6 0x5a6449895d032e 0x21453f8c5f0439 0x5a60b48339052e) (w 0x135437a81a71099 0x7e44c889e30326 0x262c14b8dc7016e 0x61601f893b01fa))) (q (q (w 0x6144c9800106d5 0x224c0b4803f04e6 0x401589748003 0x7e2000c169052e) (w 0x3ec003402b832e 0xac003c27301d6 0x2b943b781df1362 0x8644c982db019a)) (q (w 0xa5c09f89210866 0x224c0cb82730002 0x25fc36f82588057 0x26420b4c197052e) (w 0xae44981690056 0x1d9c5c080071b95 0x2ccc56e882703be 0x74a003c27305b6)))))) (q (q (q (q (q (w 0x2f449d41698dea 0x224c0cb84330056 0x248a015c9751326 0x4c0f983e11a1a) (w 0x21432e84e708a2 0xac14b80010027 0x1ec66b402b92ba 0x4d448b8a2f19b2)) (q (w 0x401581ad0cbe 0x5a4000402b852e 0x24ec44980b713c6 0xd203dc02b007e) (w 0xcc0428a1f0612 0x24ec44982970002 0x1ec4c8802b007e 0x414b80171326))) (q (q (w 0x13d2000c02b007e 0x5143e4811d05d2 0xc9c2564017903a 0x209c273868908ce) (w 0x2d1c3f58b8105a6 0x21a432c881d1b96 0x22aa015c273000a 0x914193811d0fe2)) (q (w 0x100432c82db089e 0x5047b9407b8b6a 0x2f7c16d80bb01d2 0x24ba05bc2730cd2) (w 0x190c5b580bd95b2 0x506250800e826b 0x35da0b4c6db1555 0x119a0c2c19f1422)))) (q (q (q (w 0xb9c0f6828b075a 0x316c18c89131832 0x3c34445419f8802 0x14434897905b6) (w 0x198c0d741ad8002 0x1ec62d819f089e 0x6be2da86590802 0x6bc022848103f1)) (q (w 0x4e444b40458002 0x261c06e819f127e 0xb9c06a41af833a 0x420086591a2e) (w 0x24fc07f814881ab 0x25b42b7851b01aa 0x21d44c3819d035e 0x413981ad008a))) (q (q (w 0x95a022c0dd0066 0x4e203dc07b033e 0x219406e8887036a 0x258403d892f12ae) (w 0x4002804512aa 0x1944bb40458066 0x24f2032c86912f2 0x1ee6e3887302a2)) (q (w 0x21d44ca8b75127d 0x196002806500f6 0x5a4032827b12c1 0x21a2022c001008a) (w 0xb6c6e387bd113e 0x1ee0418baa80cb 0x105c20f88510612 0x2ec54887710c32))))) (q (q (q (q (w 0x1a8407c87591502 0x23d40328875127e 0x114276803f19ea 0x432c80050066) (w 0x67471b81f8808b 0x114437895b131e 0x19a419080ba80cb 0xfc67a88f51272)) (q (w 0x1144c7806509da 0x11600086590066 0x16ba032c23b13d1 0xb4c1c586c303ae) (w 0x17d429e83590c6a 0x474020807d0502 0x1464a8be50536 0xc6473b86a30cb2))) (q (q (w 0xa6a020c7f3073a 0x13dc29e84b5039a 0xbd434685ef0b0e 0x2e043b887c9104e) (w 0x38c0208dcb103a 0x1060ce8e770632 0x1d4420e8cff176d 0x17d4144835905a6)) (q (w 0x474193807d0636 0x2f9415284670fb6 0x1964273845103e6 0x1fcc4bb82730f12) (w 0x22542b780f1000a 0x1a8c0028977171e 0x258a041c7f31556 0x15dc2f284f70746)))) (q (q (q (w 0x1a342f68b030b12 0xb6441382f50e96 0x15f430b866b0cda 0x2e043b887c90fd6) (w 0x372c40e80bb168e 0x67451b80dd04e6 0x22240b6888a8177 0x2ec07180f1146a)) (q (w 0x140ce80410106 0xbd42f6868c8083 0x20745c08771104e 0x219a015c02b1b96) (w 0x38c73b8a3502da 0x120443488730056 0xae3f980050082 0x3c415f811d0479))) (q (q (w 0xac44381b510ca 0x7437d402b8f12 0x52c3ed8123023e 0x7bc22881f31df2) (w 0x24f41bb8147192a 0x37435184331306 0x4444984041833a 0x1a343ed85870b12)) (q (w 0x33ac413845103e6 0x2dd449989350052 0x1964002819d0082 0xac06e87f30d46) (w 0x10405e895e8083 0x10601587f30f12 0xd5415484e703e5 0xc4429e801d0016)))))))) (q (q (q (q (q (q (q (w 0x1d2420f87830612 0x161c2c785910c32 0x35443468c850d12 0x2e043af8a91104e) (w 0x9cc6e5881d059e 0x202a041c52310d6 0x53c273845103e6 0x21cc32c808301c6)) (q (w 0x21a401588610fe6 0x1d1a041c0050082 0x372c0a6841516fe 0x206c6a884a91702) (w 0x1a343af87eb104e 0x6ac165817f01fe 0x219c2b7851b0b12 0x21a443988610106))) (q (q (w 0x1fcc002804110d6 0xcc01580dd04e6 0x87a015c001008a 0x97400e87030156) (w 0x32ac08e87db03ba 0x209c5f281f31572 0x139c228872f01a2 0x19416787711702)) (q (w 0x3c4047842313d2 0x23340ce889104e6 0x21bc4bd895b131a 0x1143c487f30056) (w 0xae00086590066 0xaa020c4090509 0x23d2015c001031a 0x38b47078961016e)))) (q (q (q (w 0x24ba022c4010c8a 0x3c40fc408383a2 0x6747168995112a 0x207438d80168177) (w 0x11a00bc0bb033a 0x27e418d84af114e 0x5c0718a350ef6 0x13b471686591512)) (q (w 0x6da00bc6450802 0x52c00d828b00ce 0x8a452381f30896 0x48c25a84bf122e) (w 0xb6c4da8c4b023a 0x24f44ca898306ee 0x2ee716819d0cb2 0x6745ba8bdf127d))) (q (q (w 0x20a00bc0170176 0x822041c93f1612 0x18ac10283931e16 0x151436b84d50a1a) (w 0x196400283eb1c1e 0x2b6404140bb9c5a 0x38b400b88f5008a 0x5e000802b0066)) (q (w 0x35ac58681df0365 0x9cc0038dcb15ba 0x21a406e8433081e 0x209c5c08767000a) (w 0x38b443986690d12 0x1c1f98860800f 0x38b443988750866 0x219401f80ba800f))))) (q (q (q (q (w 0xac0198017000e 0x80c06140078002 0x35140f9812f0036 0x1406384e708a2) (w 0x18ac31386cb0cb2 0xac00080071a8e 0x302000c001031a 0x1e33483290986)) (q (w 0x9ba00bc02d03e1 0x12ec0cd8a710426 0x6e32d84ed096a 0x217a015c1e10289) (w 0xce0d2850f006e 0xca01bc6f705e9 0x131c4cf403389b6 0x10dc3a88329135e))) (q (q (w 0x67401540458d42 0x39c06981588057 0xb4411c8a811372 0xb6c68180950ebe) (w 0x19a413981271bae 0x386c25180868107 0x256243824c810f 0x386c0438ba70ce5)) (q (w 0x2b63bc80ac810f 0x61c084810f02cd 0xb6c2ba40bb94ea 0x1bac38786aa817b) (w 0x3ac026867113ba 0x35f43b781c1037e 0x3b0c0fc8dff0bea 0xb6c1398197019a)))) (q (q (q (w 0xc4b48893009b 0x25fc49089911c36 0x44a68993097a 0xa1c09581b28183) (w 0x4545c08bd31b96 0x30471e8d8d106a 0xa5c09f827305b6 0x44a68993097a)) (q (w 0x346084820a8183 0xaec54d40d38136 0x18c470f82111076 0x32ec14f822f1142) (w 0x32fc33a840f14da 0x262206ac6c71b9e 0x326c54085f51e6a 0x311474f878f0ee2))) (q (q (w 0x12ec25b8273032e 0x24e04980c881f3 0xefc11985871669 0x24609b8091038a) (w 0x20ec04e815f0421 0x6840ae81870306 0xbe1ee802e813b 0x22427d89f502d5)) (q (w 0x5dc6ab80bf077e 0xe40e7408982ae 0x18cc13f86c30c02 0x20410881eb058a) (w 0x20ec33d81e90112 0x24414e809d005e 0x68427680090126 0x81c4c8848b00fe)))))) (q (q (q (q (q (w 0xe63638ae2805f 0x65c24583b31445 0xbbc6a682f48103 0x28a462780f88113) (w 0xbd448c87770382 0x3ec115409184e6 0x12dc13980f90f1e 0x91c58640938976)) (q (w 0x313c3e98b810206 0x248404882550126 0x214000894d12fe 0x38c1154091852e) (w 0x11e41e082910f1e 0x13d462784f908e6 0x924586409384e6 0x1de45c0810305ea))) (q (q (w 0x44a6897f0fa6 0x264204ec297010a 0x27467d80931186 0x2440fd884d0342) (w 0x414b897f1242 0x224c4c5800312d2 0xf545a882aa8123 0x1b1c06a8b210b9a)) (q (w 0x262433688c08127 0x17d204ec78f14e2 0x39744fb89891936 0x1e3c04487711502) (w 0x122c139824d1d3e 0xaba044c4bb096e 0x68402e8f4b01a2 0x2484044884d005e)))) (q (q (q (w 0x25a4000894d12fe 0x24c4c880850006 0x24414b8263138e 0x3ac0ad402f8182) (w 0x2e04398828902d6 0x23439381a9104e 0x9cc04e89890b26 0x2a202ec2d90916)) (q (w 0x174044ce5d04b6 0x3d2a02ec48b04e6 0x2ec0b98d690076 0x21340d0820707de) (w 0x1d246a889748077 0x19b437589b101c2 0x7640df81c101c6 0x2304094812b0ede))) (q (q (w 0x21745a58b7d011e 0x13b44bf89210bea 0x25a41398001129a 0x24c4c888930006) (w 0x24414b8263138e 0x326c22040a98182 0x8c40e0881b064e 0xff466c8af50d12)) (q (w 0x253449084550cd6 0x25a414b82730002 0x3a9205dc48b0006 0x20744ba89f701d6) (w 0x1f240f487671702 0x20ec27b867b0fa6 0x2ec02e839b0786 0x13b44bf89210e8e))))) (q (q (q (q (w 0x9cc000894d0182 0x244131800312d2 0xb4c4c8848b052e 0x9cc04482d505b2) (w 0xb4c01d89910916 0x24c14c802f0152 0x3040428263138e 0xbe4498091052e)) (q (w 0x224a01dc31b06b1 0x4b2017c02f032e 0xbe000802f1c36 0x6e461b8bfd1075) (w 0x26c037405d8346 0x103412a825f109a 0xa4475080e301a2 0x17436c8a6d0946))) (q (q (w 0xa5c0d1898b081e 0x1764c9802f12ba 0x17449d81850791 0xa5c4a68993010a) (w 0x1dc202ec8930002 0x55478280e30776 0x3a840d38f4b109a 0x10944b485890346)) (q (w 0x262c14b802f12ba 0x55401d8f4a80df 0x217c28280a501a2 0x21426d825100de) (w 0x224c0d1823f1322 0xa5c017805d12ba 0x64c03d884c8077 0x124401a80270612)))) (q (q (q (w 0x264401d893b01fa 0x224c0d1805d047e 0x9e017895d052e 0xaba01dc5d31b6d) (w 0x81c03f8e7301a6 0x6e459c405d8346 0x68c3678e1115e2 0x27c42f850e80df)) (q (w 0x1fc739805d02fa 0x64c42683f1040e 0x264403789930dbe 0x9c4bf81a30e72) (w 0x224c14b802f12ba 0x224c248803480bb 0x1b544c8805d1276 0xc2411881a313a2))) (q (q (w 0x9c04283eb06b2 0x9e017895d052e 0x18e474180db16a5 0xc6429e86f30016) (w 0x24b42c385891286 0x141398b7500ca 0x22c4a783e910c6 0x44a580270002)) (q (w 0x1ddc3e98e628017 0x3746f087210e46 0x12f44c789a5130e 0x6ea017c4b70976) (w 0x1904505862d0c62 0x1840268962806b 0x25bc1d8834312f2 0x9c00280dd0002))))))) (q (q (q (q (q (q (w 0xb6c61280cc80bb 0x17401389a50b6a 0x319c013802f1a86 0x357c4b3405d8016) (w 0x7e402681bd01c6 0x25ec4c78939017a 0x3741e4802f00ba 0xbe0cb80270016)) (q (w 0xbc0138c670095 0x9b41ac402f8016 0x6a2025c3bf079a 0x13dc41384bb1ea2) (w 0x372c3e482d91702 0x1762458423011e 0xd9c1c986391bb9 0x7945a9842906c6))) (q (q (w 0xc64025805d01c6 0x3a9442e404b8d06 0x89c3bc876701d6 0xf6c0d4802d104e) (w 0x12c43385890356 0x28dc435886904e6 0x3742458005031a 0x12e0ca802704f2)) (q (w 0x12c02ec18d10dd 0x2c0178c67004e 0x1864343400b832e 0xb6448d85771afe) (w 0x39c3dc87d3104e 0x17d46de827701ea 0x1fcc44a802b0052 0x49c6c58f85112e)))) (q (q (q (w 0x14445888d10fe 0x63442940299122 0x9c014802f804e 0xa60058001110a) (w 0x2c014819d005d 0x25040788cd28017 0x221c0da8001164e 0x218a005c00b154a)) (q (w 0x3664092402987d2 0x18b431881e717b2 0x22c0c68cf516d6 0x9c36986410002) (w 0x9c00584ed11ea 0x12e0ca8932805f 0xfa46b1824b12a1 0x1b7c4bc40618002))) (q (q (w 0x49c0a1406592de 0xd6416780670e42 0x28418c805708e6 0x25b2033c13f1da6) (w 0x1bfc12e406f9b8e 0x49c16a84a9130e 0x2d340c782731b8e 0x1dc43af87eb05de)) (q (w 0xb2c02f83bb0382 0x146c2b7858907b6 0x63c032806700de 0x2dac030817901e2) (w 0x9c00580050c8a 0x4d4024405f805e 0x24b403081190922 0x13b400083e910c6))))) (q (q (q (q (w 0x17c017800b004e 0x371c5a4893e80c3 0x1b345c9804880cb 0x12c08c80650caa) (w 0x1840bc8005027e 0xbc005802700be 0x1b7c0c7805c8097 0x25ec3228b6b131e)) (q (w 0x24e45a4805c80bf 0x4025894b00be 0xbe013802f0016 0xf245ce86d30069) (w 0x13b447a8799110a 0xbc00580270002 0x2dac6e38896806b 0x9c002888b0c8a))) (q (q (w 0x63408c80488097 0x225c32a86cd1726 0x1444588911b8e 0x2c01a80270096) (w 0x253a005c02f1122 0x1d4023402f8116 0x664041403580fa 0x49c2c181010982)) (q (w 0x1d4476f80448093 0x9cc350812701ba 0x2b6423d848d07ee 0x9942438bde808b) (w 0xbc4a3890b033a 0x292a025c001004e 0x1dc441682ef17f2 0xb6c05b80e908e6)))) (q (q (q (w 0x250436b8a0b0c62 0x2c32286690096 0x44968027005e 0x2544395827c8097) (w 0x4496800b0096 0x241a3404b804e 0x3c5465b8903064a 0x9bc127850d0406)) (q (w 0x189c1b684db1a8a 0x25443958d4707c6 0x1b5c1f586a113de 0x22c005800500ee) (w 0x103c0008027005e 0x49c4da404b8096 0x17e32a8a0a80bb 0x20d46008ad11471))) (q (q (w 0x1d943b38721164a 0x18602581271bae 0x17d4169876b0071 0x25e4737819d197e) (w 0x44aa89770762 0x49c0058027000a 0x2f0c00740658096 0x173410989830cf6)) (q (w 0x1afc13f8af70d7a 0xb6425a84b70976 0x1744d482d305aa 0x9c06e800b033a) (w 0x225a033c04b024e 0x1be093896118c6 0x17e013805f0096 0x2f1425a8e2914e1)))))) (q (q (q (q (q (w 0x1ddc3e980391202 0xb5416c8a81135e 0x1c84391832905a6 0x19c02e871b0e32) (w 0x49c06e800b1bc6 0x9c32a819d0096 0x24d4497893f1d3a 0x184032805f127a)) (q (w 0x12ec698827e8073 0x2b437d4065896a 0x26ac37c81df0f72 0xbec0328b63087e) (w 0x9d4770800f06e6 0x3d407382d305b2 0x19542fa82771b7a 0x24bc49f819d0056))) (q (q (w 0xe402f8933126a 0x18409380dd0016 0xae01380050096 0x375c33480e90ebd) (w 0x37e40c589088073 0x18c46fd80e314be 0x2c0258a0b0946 0x17202fc0271062)) (q (w 0x12d473a818b1d3a 0x1d9c5928835156a 0x24fc6eb82db0eca 0x2c418805f0fe6) (w 0x12c093802b004e 0x62c00a801880bb 0xe451d87a519a6 0x19145058d470c62)))) (q (q (q (w 0x56013800b0096 0x12c0938e9d057d 0x32c015805d002a 0x56015805d002a) (w 0x6600a8a170095 0x1d4476f8045140d 0x2dd41fb82730d42 0x6402580150792)) (q (w 0x6636088f4802b 0xae02581270201 0x6740c789570091 0x1b442f080190056) (w 0x12c00580150dae 0x1b5c365806f004e 0x12c0058027002a 0x6600e8046802b))) (q (q (w 0xa401384bd1349 0x219a00ec001002a 0x214a015c18d007a 0x6344358875009a) (w 0xac00a802701ba 0x74013800b002a 0x7600a802704f2 0x6346a3864510c1)) (q (w 0x540058027003a 0x297c0718390803b 0x9c36b84a31bf6 0x3a4607402b8016) (w 0x23d45ab86690b66 0xb6c3188a3b0056 0x21d4505803d07d6 0x2c9c32286d7031a))))) (q (q (q (q (w 0x74013800b002a 0x9c00586451a8e 0x2e00a802704f2 0xa400580f70791) (w 0x9a000c0150002 0x71a000c001031a 0x129c130400b8946 0xd5c2048034802b)) (q (w 0x163402b84d50892 0x15200ec3390cbe 0x482013ce010ba6 0x121c7a0402b89ca) (w 0x11669c82348073 0x33a41b6849b0281 0xa9c023403d807a 0xc6c14584e51c8a))) (q (q (w 0x223c216849f002a 0x12670a864b0802 0x2a1a025c0010279 0x3b42026c00102ca) (w 0x359c62987210912 0xa02ac19d024e 0x290443840038096 0x452040578002)) (q (w 0x17e0ce8bde80bb 0x16645d286390401 0x25340b2805f1322 0x1214000898b00f2) (w 0x355202fc0031276 0xb5410b811f003e 0x5140a5897505b2 0x1c6c651885d166e)))) (q (q (q (w 0x2d3c4a687710ebe 0x264405781b1020e 0x25fc001893b03c6 0x17c4c980010322) (w 0x3d0c44980dd1316 0xc49d8057027e 0x37144fd8c4480bf 0x1bec79e802518de)) (q (w 0x169c0a5811f0246 0x3112012c485033a 0x1c8c3bb87d318de 0x960ce80250e42) (w 0x1a3c01283c1012d 0x30344498f43090a 0x24ec09f819d05b6 0x1132012c97f0006))) (q (q (w 0x10431f40618c7a 0x106000826b067e 0x184020863913b1 0x139c32e89910cea) (w 0xc49d83c9129a 0x1f418e8aee80cb 0x19e08e8c8718a6 0x58414e80a30311)) (q (w 0x341508269052a 0x1940088009021a 0x253432e84e700ce 0x59413583c91322) (w 0x224c242813f1e86 0xc400080031276 0x264c4498f43090a 0x4fc06e8025033a))))))))) (q (q (q (q (q (q (q (w 0x25fc001893b00ae 0x36025805f0bc2 0x42a008c3c9005d 0x408940258002) (w 0x17e00081c28063 0x76a032c0010441 0x411b40678002 0x1de00082ac80df)) (q (w 0x5c203cc0010561 0x4164407d8002 0x20e000828c80ff 0xd2a042c001067d) (w 0x408240898002 0x16600080588117 0x18a047c00102c9 0x12c43840018002))) (q (q (w 0x12c4ae406380ba 0x162049c00d0123 0x13405c81ff07b2 0x15144c8808f0daa) (w 0x125c2a3404d8126 0x25e49d80599126 0x1514031813f0006 0x1ca026c04d0126)) (q (w 0x11f46e0826702ea 0x264c269865d0d9e 0x23c0498545009a 0x1ce0578892809b) (w 0xc025893b129a 0x262a026c063009a 0x136026809b8096 0xb6c4d882410419)))) (q (q (q (w 0x6944928042813f 0x15ac4268255051e 0x4fc24b8d33162e 0xf141d480b28087) (w 0x2341e580b48143 0xdf2046c0a1098a 0x213412f808d00d6 0x48c4f181ff051e)) (q (w 0x18643378bb1023a 0x310c4e18a7d0c36 0x26c44ee8a190e16 0x125c3b787710eea) (w 0xb6c02188931e86 0x25fc09f84331322 0x23609f805880d7 0x148c49d897500d6))) (q (q (w 0x13400680dd0006 0x11403180930096 0x24c351804d0bc2 0x1ae47a8990808b) (w 0x24e001804b1275 0x4638080111c35 0x114008808d00c5 0x4602580930006)) (q (w 0x18431b86390081 0x134c32e8a4f1856 0x186c4dc8c208083 0x1167258e350ee2) (w 0xefc2c385b311f1 0xd6429e8053109a 0xd418e808500f6 0x11416981f3190e))))) (q (q (q (q (w 0x24ec0478893092e 0xef403584d30cba 0x4fc02685e10006 0x10408e806d001a) (w 0x344ae80111326 0x15a006c94d00ae 0x24ec006801180e6 0x4ea001c04b0006)) (q (w 0x10ac023803500be 0x11a006c06f0112 0x94015807f148e 0x2642015c0491c2a) (w 0xb6c015889302f6 0xae4ae894d1276 0x960128031008d 0x2d405880690131))) (q (q (w 0x6740a980d88063 0x7da01ac2db1686 0x1ddc50c871d1452 0xd2020c7710ee6) (w 0x15c09f88931e86 0xac4bf896912ba 0xae025800301ba 0x7d201ac00312d1)) (q (w 0x12c0158057024e 0x124c7c5402b8122 0xfac06b8df8808b 0x2e001800b0daa) (w 0x25a2024c0671c1d 0x2a026c0030096 0x124438400b89aa 0xac014805d10de)))) (q (q (q (w 0x14e01282828053 0xac276800b00d5 0x176025894c8017 0xfc04b400b8016) (w 0x2c014813f0056 0xe0a005c02b0092 0x34046be849308fe 0x13b424b82db17be)) (q (w 0x25fc334813f0056 0x172014c8931242 0x35f2005c09b0016 0x9dc5ef8b59008a) (w 0x25fc0058893092e 0x13433482db1242 0xa8c7308a3c808b 0x1264d889dd17b6))) (q (q (w 0x1243b78e4b1125 0x1704680404992ea 0x49c09f8893008a 0x49c02486690016) (w 0x10cc043899105b6 0x12c02b802b0016 0x18a005c04b1316 0xac276806b0086)) (q (w 0x36a404f40438016 0x2c021876f13ba 0x744ba404385b6 0x10e0158043003b) (w 0xac021856f0039 0x7600189690016 0x12c00e802900c5 0x74017894c803b)))))) (q (q (q (q (q (w 0xbe00e894c8053 0xbc002820f1289 0x744a1800b0052 0x3200ec00305b6) (w 0x29fc1d7804f194a 0x1a8c19e811b06ae 0x1d4004800b0bc2 0x25d42da83de8013)) (q (w 0x14c44984970012 0x2c00e804b024e 0x18c09f802b0946 0x1e7401686e28013) (w 0xf3c61f89cf0a62 0x97c46287670fbe 0x2aa40388835105a 0xac27682db1d9a))) (q (q (w 0x16d400385890cd2 0x2c221832d0a36 0x125c5ac4007803a 0x1ac2c4866905b6) (w 0x2c01584ed0012 0x36031813f009a 0xa6445818f1771 0x49c014856f000d)) (q (w 0x1ac2c4801d05b6 0x14005802b09da 0x3740048063001a 0x1640354005809a) (w 0xac2768e1b1276 0x4fc002801d0866 0x2f6a002c04b00c6 0x138404140079d1a)))) (q (q (q (w 0x1e41558015001e 0x2642004ccbf0d8e 0x144c9894d00ee 0x357401180ce8017) (w 0x52c091822d061a 0x12146d881ef0b4e 0x25fc06e889301e6 0x25740ce893b0ade)) (q (w 0x1f44c58543077a 0x264401a80630016 0x36002894d1326 0x257400680411125) (w 0xd42a1807d077a 0x26444c9897f00c6 0x14005893b129a 0x386c00489928017))) (q (q (w 0x152006c0050866 0x36c46228be1078e 0x3940454015833a 0x28a42d38021189e) (w 0x543b987770e3a 0x3e1423588930266 0xf244bf80dd033a 0x344c5856f024e)) (q (w 0xd400580631322 0x128c14988b6802b 0x264c006801512ba 0x264400584331c36) (w 0xfea005c0050006 0x11c2158cb900ca 0x1004228806f004a 0x1974341803f00fe))))) (q (q (q (q (w 0x360028993129a 0x2ac00f839f0e0d 0x52c0b784f5042e 0x72438d87c9166e) (w 0x25fc0d881070082 0x124409f8f43092e 0x30a00ac93b1126 0x373c154820303d6)) (q (w 0x240c19d81f3018e 0x197436783eb0396 0x262a00ec00309a6 0x544ae801d0392) (w 0x150c693800d1276 0x15c09f80350016 0xc002894d1326 0x12ec1948080801b))) (q (q (w 0xe8423f8016803b 0x1fa44828b890796 0x1dbc3b880371646 0x15bc28d841704be) (w 0xfb401940178b12 0x9403a8017109a 0x136c01e898b00a2 0x12ec1e18f82802f)) (q (w 0x2f741878b88803f 0x345412d877f0ee2 0x25453887930b2a 0x14d2010c2d9033a) (w 0xc3c27780310436 0x2f7460387df0e16 0x1dfc3b787710eea 0x1c242ca8d1504b6)))) (q (q (q (w 0x121c01c8a710f26 0x7c29482d90a36 0x3452011c127033a 0x934538859515d2) (w 0xb6400f80210046 0x7e0ce81270a52 0x2cd2010cb3d1181 0x122c04e879b0b2a)) (q (w 0x14d410a874c8047 0x20843bc87e105ea 0x2cd43468375104e 0x8e24580230b26) (w 0x8c1918a370139 0x9dc00f802105b2 0x146c245801d1b7a 0x5c4ae401d824e))) (q (q (w 0x103c4498497003a 0x2c341803501ba 0x15c09f899312fe 0x24ea005c005001a) (w 0x3402b800b00e6 0x253400989928017 0x25d2006c00510e2 0x264c4a6800b00b6)) (q (w 0x36002800d10e2 0x332c6ad80251971 0x196c2e380010672 0x14200806f1326) (w 0x25d44c9894d01da 0x264400a80050016 0x3b42e3895d0002 0x2c4ba865b12d2))))))) (q (q (q (q (w 0x14006894d1326 0x1b44ae40018006 0x8b40b180188027 0x169c08e81230efa) (w 0x36c40f784e7014e 0x25747a184850082 0xce4121806d06fe 0x196c4b4897f01ba)) (q (w 0x25344c9800b12ea 0x125c44980011316 0xc002800d027e 0x323400a40019322) (w 0xc4b4899309ce 0x340008013000a 0x2c4ba8993129a 0x89406f4001800a))) (q (q (w 0x28840c08cd9001e 0xb4c25a8bb7004e 0x224c24580211b36 0x67409384ed0cb6) (w 0x15c2e380091322 0x264c00589750002 0xb6400d4009800a 0x122c01083231b36)) (q (w 0x25fc4c886dd04ee 0x4cc4c584ed1326 0x3834111400d800a 0x26bc759400f824e) (w 0x1f1c3bc87670e46 0x1262009c1270fa6 0x311459580158d62 0x4c27c83c104a6)))) (q (q (q (w 0x49c099800f05aa 0x152007c489033a 0x13bc25d8c45002a 0x49c0998489001e) (w 0x4c27a400f833a 0x4c27d4015833a 0x1ac40034017833a 0x5c1e38c450ede)) (q (w 0x12ec0ce81270266 0x3bc0fe4007802a 0x1dbc3588b2b135e 0x45c27d8c4504a6) (w 0x12ec00382d50026 0x34341800f002a 0x25d44bf88930266 0x262c0ce81270016))) (q (q (w 0x37400080570012 0x1c039837e800f 0x1e005800100ae 0x264c005813112e9) (w 0x26002800712ba 0x22dc42680c51321 0x16cc02783bf07da 0x46c01d8a7f06ae)) (q (w 0x940b1833d00ea 0x264c4b48051092e 0x1c4ae800b12ea 0x244c58057027e) (w 0xdfa001c0050006 0x400580030022 0x96 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h20 h27 h28 h30 h32 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R u121 Z2093 121),Z2893⟩,⟨⟨(R u100 Z185 100),(R Z3948 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1282 u91 91),Z2340,Z3155⟩,⟨⟨Z480,(R Z4047 u60 60),Z480,Z480⟩,(R u101 (R u65 Z1692 65) 101),Z2469,Z3359⟩,⟨⟨(R u79 Z772 79),(R Z4157 u60 60),(R u79 Z772 79),(R u79 Z772 79)⟩,(R u37 Z1912 37),(R u101 (R u85 Z2742 85) 101),Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),(R (R Z2143 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z336,Z3990,Z336,Z336⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2366,Z3210⟩,⟨⟨Z516,(R Z4097 u60 60),Z516,Z516⟩,Z1757,Z2537,Z3437⟩,⟨(R u79 Z808 79),(R u37 Z1961 37),Z2794,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1144 21),(R Z2196 u59 59),(R u121 Z2973 121)⟩,⟨⟨Z401,Z4009,Z401,Z401⟩,(R u85 Z1490 85),Z2394,Z3262⟩,⟨⟨Z566,Z4124,Z566,Z566⟩,Z1809,(R Z2593 u116 116),Z3506⟩,⟨Z903,Z2019,Z2824,Z3752⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u20 20),(R u101 Z2307 101),(R u92 Z3085 92)⟩,⟨⟨Z455,(R Z4028 u20 20),Z455,Z455⟩,(R u27 Z1571 27),(R u79 Z2424 79),Z3318⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4140,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R u37 (R Z1888 u5 5) 37),Z2639,Z3575⟩,⟨(R Z959 u20 20),(R u100 Z2049 100),Z2859,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u121 Z2106 121),Z2901⟩,⟨⟨Z247,(R Z3953 u78 78),Z247,Z247⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2344,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z489,Z4082,Z489,Z489⟩,Z1712,Z2477,Z3390⟩,⟨⟨(R u79 Z776 79),Z4161,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u101 Z1933 101),Z2764,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R Z2165 u108 108),(R u121 Z2932 121)⟩,⟨⟨Z353,Z3996,Z353,Z353⟩,(R u92 Z1436 92),Z2376,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4101,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1782,Z2553,Z3449⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 Z1973 37),Z2799,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),(R Z2217 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z405,Z4013,Z405,Z405⟩,Z1544,(R Z2408 u15 15),Z3293⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4128,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u100 Z1845 100),Z2601,Z3524⟩,⟨Z923,Z2026,Z2838,Z3759⟩⟩,⟨⟨⟨Z146,Z3933,Z146,Z146⟩,Z1227,(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨⟨Z463,(R Z4032 u20 20),Z463,Z463⟩,(R u32 Z1614 32),(R u79 Z2428 79),Z3323⟩,⟨⟨(R Z694 u30 30),(R Z4145 u60 60),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u101 Z1894 101),(R Z2644 u116 116),Z3589⟩,⟨(R Z983 u91 91),Z2053,Z2869,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2122,Z2909⟩,⟨⟨Z285,(R Z3957 u78 78),Z285,Z285⟩,(R u92 Z1317 92),Z2348,Z3198⟩,⟨⟨Z501,Z4086,Z501,Z501⟩,(R Z1735 u36 36),(R Z2484 u108 108),Z3418⟩,⟨⟨Z790,(R Z4165 u60 60),Z790,Z790⟩,(R u101 Z1938 101),Z2768,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R Z2169 u108 108),(R u121 Z2937 121)⟩,⟨⟨Z377,Z4000,Z377,Z377⟩,(R (R u92 (R Z1443 u91 91) 92) u96 96),(R Z2380 u78 78),Z3240⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,(R Z1788 u36 36),(R Z2563 u58 58),Z3458⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1988 101),Z2804,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R Z2221 u108 108),(R u121 Z2981 121)⟩,⟨⟨(R u65 Z437 65),(R Z4017 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1552 u78 78) u96 96),Z2413,Z3301⟩,⟨⟨(R u92 Z599 92),Z4132,(R u92 Z599 92),(R u92 Z599 92)⟩,(R (R u100 Z1866 100) u108 108),(R Z2615 u59 59),Z3563⟩,⟨Z930,(R Z2034 u36 36),Z2842,Z3763⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3937 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1235,Z2325,(R u57 Z3118 57)⟩,⟨⟨Z471,Z4039,Z471,Z471⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2439,Z3331⟩,⟨⟨(R u79 Z753 79),Z4149,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2671 u20 20) u36 36) u60 60),Z3615⟩,⟨(R u92 Z1023 92),Z2057,Z2878,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),(R (R Z2138 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z3981 u20 20),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1339,Z2354,Z3206⟩,⟨⟨(R Z508 u78 78),Z4090,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u100 Z1752 100),Z2488,Z3432⟩,⟨(R u32 Z794 32),Z1957,Z2790,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3896 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z394,Z4004,Z394,Z394⟩,(R u85 Z1475 85),Z2385,Z3258⟩,⟨⟨(R u79 Z551 79),Z4120,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u100 Z1799 100),(R Z2588 u116 116),Z3496⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1998 101),Z2813,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3922 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1191 32),(R u37 Z2285 37),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z446 65),(R Z4024 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R u27 Z1558 27) 32),(R u79 Z2417 79),(R Z3312 u96 96)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4136,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2620 u59 59),Z3569⟩,⟨Z936,Z2045,Z2853,Z3773⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3942 u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2333,(R u121 Z3138 121)⟩,⟨⟨Z475,Z4043,Z475,Z475⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2460 u44 44) u64 64),Z3341⟩,⟨⟨(R u79 Z762 79),Z4153,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u37 Z1908 37),(R u37 (R u21 Z2716 21) 37),Z3619⟩,⟨(R u92 Z1032 92),(R u57 Z2070 57),(R Z2884 u64 64),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R u121 Z2096 121),Z2894⟩,⟨⟨(R u100 Z186 100),(R Z3950 u78 78),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1288,Z2341,Z3158⟩,⟨⟨Z481,Z4048,Z481,Z481⟩,(R u101 (R u65 Z1698 65) 101),Z2471,Z3372⟩,⟨⟨(R u79 Z773 79),Z4158,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u37 Z1913 37),(R u101 (R u85 Z2745 85) 101),Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),Z2148,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z343 79),Z3991,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2367,Z3211⟩,⟨⟨(R u27 Z520 27),(R Z4098 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1758,Z2541,Z3439⟩,⟨(R u79 Z810 79),(R u37 Z1969 37),Z2795,Z3707⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,(R u85 Z1156 85),Z2209,(R u121 Z2974 121)⟩,⟨⟨Z402,Z4010,Z402,Z402⟩,(R u85 Z1493 85),Z2399,Z3263⟩,⟨⟨(R Z586 u28 28),Z4125,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1810,Z2594,Z3517⟩,⟨(R Z906 u20 20),Z2020,Z2829,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u101 Z2310 101),(R u92 Z3091 92)⟩,⟨⟨Z459,(R Z4029 u20 20),Z459,Z459⟩,(R u79 Z1595 79),Z2425,Z3319⟩,⟨⟨Z684,Z4141,Z684,Z684⟩,(R u101 Z1889 101),(R Z2641 u116 116),Z3577⟩,⟨Z969,(R u100 Z2050 100),Z2862,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u121 Z2109 121),(R Z2906 u116 116)⟩,⟨⟨Z261,(R Z3954 u78 78),Z261,Z261⟩,(R (R Z1312 u28 28) u58 58),Z2345,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z495,Z4083,Z495,Z495⟩,Z1729,Z2481,Z3395⟩,⟨⟨Z777,(R Z4162 u60 60),Z777,Z777⟩,(R u101 Z1934 101),Z2765,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R Z2166 u108 108),(R u121 Z2933 121)⟩,⟨⟨Z365,Z3997,Z365,Z365⟩,(R u92 Z1440 92),(R Z2377 u78 78),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4102,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1783,Z2557,Z3452⟩,⟨Z830,(R u101 Z1985 101),Z2800,Z3713⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3911,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1166 85),(R Z2218 u108 108),(R u121 Z2978 121)⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1547 u78 78) u96 96),Z2409,Z3295⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4129,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u100 Z1848 100),Z2604,Z3525⟩,⟨Z924,Z2027,Z2839,Z3760⟩⟩,⟨⟨⟨Z152,Z3934,Z152,Z152⟩,(R Z1230 u96 96),(R u101 Z2317 101),(R u57 Z3111 57)⟩,⟨⟨Z465,(R Z4033 u20 20),Z465,Z465⟩,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2429,Z3325⟩,⟨⟨(R Z695 u30 30),Z4146,(R Z695 u30 30),(R Z695 u30 30)⟩,(R u101 Z1895 101),(R Z2645 u116 116),Z3591⟩,⟨(R Z988 u91 91),(R u100 Z2054 100),Z2871,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2124,(R Z2910 u116 116)⟩,⟨⟨Z286,(R (R Z3958 u60 60) u78 78),Z286,Z286⟩,(R u92 Z1325 92),Z2349,Z3200⟩,⟨⟨Z505,Z4087,Z505,Z505⟩,(R u100 Z1749 100),Z2485,Z3420⟩,⟨⟨(R u32 Z791 32),(R Z4166 u60 60),(R u32 Z791 32),(R u32 Z791 32)⟩,(R u101 Z1939 101),Z2770,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2170,(R u121 Z2938 121)⟩,⟨⟨Z378,Z4001,Z378,Z378⟩,Z1447,(R Z2381 u78 78),Z3242⟩,⟨⟨(R u79 Z543 79),Z4117,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u100 Z1796 100),(R Z2565 u58 58),Z3488⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),Z2806,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3918 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),Z2222,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z440 65),(R Z4020 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1553,Z2414,Z3302⟩,⟨⟨(R u92 Z603 92),Z4133,(R u92 Z603 92),(R u92 Z603 92)⟩,(R (R u100 Z1867 100) u116 116),(R Z2616 u59 59),Z3564⟩,⟨Z932,(R u100 Z2042 100),Z2849,Z3764⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3938,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u57 (R u27 Z1239 27) 57),Z2329,(R u57 Z3124 57)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2456 u44 44) u64 64),Z3333⟩,⟨⟨(R u79 Z755 79),Z4150,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1905,(R (R (R Z2672 u20 20) u36 36) u60 60),Z3616⟩,⟨(R u92 Z1026 92),Z2061,(R Z2880 u64 64),Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1082 21),(R (R Z2140 u44 44) u58 58),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z331 79),(R Z3982 u20 20),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u27 Z1352 27),Z2356,Z3207⟩,⟨⟨(R Z511 u78 78),Z4092,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u100 Z1753 100),(R u57 Z2490 57),Z3433⟩,⟨Z795,Z1958,Z2791,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z396,Z4006,Z396,Z396⟩,(R u85 Z1481 85),Z2387,Z3259⟩,⟨⟨(R u79 Z556 79),(R Z4121 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u100 Z1800 100),(R Z2589 u116 116),Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2000 101),Z2814,Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),(R u37 Z2287 37),(R u121 Z3036 121)⟩,⟨⟨(R u65 Z447 65),(R Z4025 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 (R u27 Z1560 27) 32),(R u79 Z2418 79),(R Z3314 u96 96)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4137,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u37 Z1873 37),Z2632,Z3570⟩,⟨(R u27 Z953 27),Z2046,Z2855,Z3774⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z3943 u20 20) u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u57 (R u27 Z1251 27) 57),Z2335,(R u121 Z3143 121)⟩,⟨⟨Z476,Z4044,Z476,Z476⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2461 u44 44) u64 64),Z3351⟩,⟨⟨(R u79 Z767 79),Z4154,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u37 Z1909 37),(R u37 (R u21 Z2719 21) 37),Z3620⟩,⟨(R Z1038 u116 116),(R u57 Z2074 57),(R Z2885 u64 64),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),(R u121 Z2100 121),Z2899⟩,⟨⟨(R u100 Z187 100),(R Z3951 u78 78),(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1309 u28 28) u30 30),Z2342,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z484,Z4049,Z484,Z484⟩,(R u101 (R u65 Z1703 65) 101),Z2475,Z3378⟩,⟨⟨(R u79 Z774 79),Z4159,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u37 Z1915 37),(R u101 (R u85 Z2746 85) 101),Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),Z2161,(R u121 Z2930 121)⟩,⟨⟨(R u79 Z344 79),Z3992,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1434 92),Z2369,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,Z1763,Z2548,Z3443⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),Z2796,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3907,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1157 85),Z2211,(R u121 Z2975 121)⟩,⟨⟨Z403,(R Z4011 u60 60),Z403,Z403⟩,Z1496,(R Z2404 u15 15),Z3291⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4126,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1811,Z2598,Z3519⟩,⟨Z921,Z2021,Z2832,Z3756⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,Z1220,(R u101 Z2311 101),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z460,(R Z4030 u20 20),Z460,Z460⟩,(R u79 Z1599 79),(R u79 Z2426 79),Z3321⟩,⟨⟨(R Z692 u30 30),Z4143,(R Z692 u30 30),(R Z692 u30 30)⟩,(R u101 Z1890 101),(R Z2642 u116 116),Z3578⟩,⟨Z972,Z2051,Z2863,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),Z2112,(R Z2907 u116 116)⟩,⟨⟨Z262,(R Z3955 u78 78),Z262,Z262⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2346,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,Z1732,(R Z2482 u108 108),Z3412⟩,⟨⟨Z788,Z4163,Z788,Z788⟩,(R u101 Z1936 101),Z2766,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R Z2167 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z371,Z3998,Z371,Z371⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R Z2378 u78 78),(R Z3237 u59 59)⟩,⟨⟨(R Z534 u15 15),Z4114,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1785,Z2560,Z3454⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z2802,Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3915 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R Z2219 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R u1 Z417 1),Z4015,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1549 u78 78) u96 96),Z2411,Z3296⟩,⟨⟨Z593,(R Z4130 u60 60),Z593,Z593⟩,(R u100 Z1851 100),Z2610,Z3545⟩,⟨Z925,Z2031,Z2840,Z3761⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3935,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1233 u96 96),(R u101 Z2320 101),(R u57 Z3112 57)⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2435,Z3327⟩,⟨⟨(R Z697 u30 30),Z4147,(R Z697 u30 30),(R Z697 u30 30)⟩,(R u101 Z1896 101),Z2646,Z3613⟩,⟨(R u92 Z1017 92),(R u100 Z2055 100),Z2872,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z2126,(R Z2911 u116 116)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z3959 u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u92 Z1326 92),Z2351,Z3204⟩,⟨⟨(R Z506 u78 78),Z4088,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u100 Z1750 100),(R Z2486 u108 108),Z3424⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,(R u101 Z1940 101),Z2771,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2183,(R u121 Z2939 121)⟩,⟨⟨Z379,Z4002,Z379,Z379⟩,(R u21 Z1461 21),Z2382,Z3245⟩,⟨⟨(R u79 Z545 79),Z4118,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u100 Z1797 100),(R Z2566 u58 58),Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),Z2811,Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z2276,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z441 65),(R Z4021 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 (R u27 Z1554 27) 32),(R u79 Z2415 79),Z3304⟩,⟨⟨(R Z613 u108 108),Z4134,(R Z613 u108 108),(R Z613 u108 108)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2618 u59 59),Z3566⟩,⟨Z933,(R u100 Z2043 100),Z2850,Z3767⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3939,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u57 Z1242 57),Z2330,(R u121 Z3132 121)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z2458 u44 44) u64 64),Z3337⟩,⟨⟨(R u79 Z756 79),(R Z4151 u60 60),(R u79 Z756 79),(R u79 Z756 79)⟩,(R u37 Z1906 37),Z2700,Z3617⟩,⟨Z1027,Z2064,(R Z2881 u64 64),Z3799⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,(R u21 Z1083 21),(R (R Z2141 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z334 79),Z3983,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2358,Z3208⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,(R u100 Z1754 100),Z2511,Z3434⟩,⟨(R u32 Z796 32),(R u37 Z1959 37),Z2792,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3900 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z399,Z4007,Z399,Z399⟩,(R u85 Z1484 85),Z2388,Z3260⟩,⟨⟨(R Z562 u91 91),Z4122,(R Z562 u91 91),(R Z562 u91 91)⟩,(R u100 Z1801 100),(R Z2590 u116 116),Z3501⟩,⟨Z883,Z2009,Z2815,Z3746⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1197 32),(R u37 Z2291 37),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z449 65),(R Z4026 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1562 32),Z2420,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z657 79),(R Z4138 u60 60),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u37 Z1875 37),Z2633,Z3572⟩,⟨(R u27 Z954 27),Z2047,Z2856,Z3775⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3944 u78 78),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1271 121),Z2336,(R u121 Z3144 121)⟩,⟨⟨Z478,Z4045,Z478,Z478⟩,(R u37 (R u1 Z1677 1) 37),Z2464,Z3352⟩,⟨⟨(R u79 Z768 79),Z4155,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u37 Z1910 37),(R u37 (R u21 Z2720 21) 37),Z3632⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),Z2887,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u121 Z2102 121),Z2900⟩,⟨⟨Z188,(R Z3952 u78 78),Z188,Z188⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2343,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,(R u101 (R u65 Z1704 65) 101),Z2476,Z3380⟩,⟨⟨(R u79 Z775 79),Z4160,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u101 Z1932 101),Z2753,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1107 85),(R Z2164 u108 108),(R u121 Z2931 121)⟩,⟨⟨(R Z349 u69 69),Z3995,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1435 92),Z2372,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4100,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1765,Z2551,Z3447⟩,⟨Z821,(R u37 Z1972 37),Z2797,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),Z2214,(R u121 Z2976 121)⟩,⟨⟨Z404,(R Z4012 u60 60),Z404,Z404⟩,Z1533,(R Z2406 u15 15),Z3292⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4127,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1817,Z2600,Z3521⟩,⟨Z922,Z2025,Z2837,Z3758⟩⟩,⟨⟨⟨Z141,Z3932,Z141,Z141⟩,Z1221,(R u101 Z2313 101),Z3105⟩,⟨⟨Z462,(R (R Z4031 u20 20) u60 60),Z462,Z462⟩,(R (R Z1601 u91 91) u96 96),(R u79 Z2427 79),Z3322⟩,⟨⟨Z693,Z4144,Z693,Z693⟩,(R u101 Z1891 101),(R Z2643 u116 116),Z3579⟩,⟨Z981,Z2052,Z2866,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),Z2117,(R Z2908 u116 116)⟩,⟨⟨(R Z270 u5 5),(R Z3956 u78 78),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1316 92),Z2347,Z3187⟩,⟨⟨Z500,Z4085,Z500,Z500⟩,(R Z1734 u36 36),(R Z2483 u108 108),Z3417⟩,⟨⟨(R u32 Z789 32),Z4164,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u101 Z1937 101),Z2767,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z2168,(R u121 Z2936 121)⟩,⟨⟨Z372,Z3999,Z372,Z372⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R Z2379 u78 78),Z3239⟩,⟨⟨(R u79 Z539 79),Z4115,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1787 u36 36),(R Z2562 u58 58),Z3456⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z2803,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3916,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R Z2220 u108 108),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1550 u78 78) u96 96),(R u79 Z2412 79),Z3298⟩,⟨⟨(R u92 Z597 92),Z4131,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2613,Z3546⟩,⟨Z929,(R Z2033 u36 36),Z2841,Z3762⟩⟩,⟨⟨⟨Z173,Z3936,Z173,Z173⟩,(R Z1234 u96 96),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨⟨Z470,Z4037,Z470,Z470⟩,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2437,Z3328⟩,⟨⟨(R u79 Z751 79),Z4148,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u101 Z1898 101),Z2648,Z3614⟩,⟨(R u92 Z1020 92),(R u100 Z2056 100),Z2875,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1079 21),Z2135,(R u57 Z2923 57)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3960 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u92 Z1328 92),Z2353,Z3205⟩,⟨⟨(R Z507 u78 78),Z4089,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u100 Z1751 100),(R Z2487 u108 108),Z3427⟩,⟨(R u32 Z793 32),(R u101 Z1941 101),Z2776,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2188,(R u121 Z2940 121)⟩,⟨⟨Z383,Z4003,Z383,Z383⟩,(R Z1470 u30 30),Z2383,Z3246⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,(R u100 Z1798 100),(R Z2567 u58 58),Z3495⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1997 101),Z2812,Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1190 32),(R u37 Z2278 37),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z443 65),(R Z4023 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1557 32),Z2416,Z3307⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2619 u59 59),Z3568⟩,⟨Z934,(R u100 Z2044 100),Z2851,Z3769⟩⟩,⟨⟨⟨Z179,(R Z3941 u78 78),Z179,Z179⟩,(R u57 Z1245 57),Z2332,(R u121 Z3137 121)⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,Z1659,(R Z2459 u64 64),Z3339⟩,⟨⟨(R u79 Z761 79),Z4152,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u37 Z1907 37),(R u37 (R u21 Z2710 21) 37),Z3618⟩,⟨(R u92 Z1029 92),(R u57 Z2067 57),(R Z2883 u64 64),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1086 21),(R Z2142 u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2361,Z3209⟩,⟨⟨(R u27 Z515 27),Z4096,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1755,(R u121 Z2516 121),Z3436⟩,⟨(R u32 Z797 32),(R u37 Z1960 37),Z2793,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),(R u121 Z2945 121)⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,(R u85 Z1487 85),Z2390,Z3261⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1808,(R Z2591 u116 116),Z3505⟩,⟨Z901,Z2011,Z2823,Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1202 32),(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z450 65),(R Z4027 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u27 Z1566 27),(R u79 Z2421 79),Z3317⟩,⟨⟨(R u79 Z660 79),Z4139,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u37 Z1879 37),Z2636,Z3574⟩,⟨(R u27 Z956 27),(R u100 Z2048 100),Z2858,Z3776⟩⟩,⟨⟨⟨Z184,(R Z3947 u78 78),Z184,Z184⟩,(R u121 Z1280 121),Z2339,(R u121 Z3150 121)⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,(R u37 (R u1 Z1678 1) 37),Z2465,Z3353⟩,⟨⟨(R u79 Z771 79),(R Z4156 u60 60),(R u79 Z771 79),(R u79 Z771 79)⟩,(R u37 Z1911 37),(R u101 (R u85 Z2736 85) 101),Z3635⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z2888,Z3826⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
