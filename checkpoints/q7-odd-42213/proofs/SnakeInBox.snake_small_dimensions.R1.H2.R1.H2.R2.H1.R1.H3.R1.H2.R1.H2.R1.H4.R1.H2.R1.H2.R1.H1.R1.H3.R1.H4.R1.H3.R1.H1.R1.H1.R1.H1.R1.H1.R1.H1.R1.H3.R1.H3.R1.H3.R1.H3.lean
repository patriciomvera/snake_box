import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 1532077) (lf 1761367) (lf 3162411)) (node (lf 6198790635083801870468) (lf 101167217803412) (lf 52232909938719) (lf 3490145)) (node (lf 1237015) (lf 69823216607263) (lf 15906676941) (lf 10201423896)) (node (lf 10551960982613777399822) (lf 6241787981) (lf 1153060608667254972) (lf 17046986878))) (node (node (node (lf 4630683653) (lf 15301697636) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 14967070875) (lf 3506487)) (node (lf 7674566190327676371080) (lf 101716973658265) (lf 53332690051153) (lf 3309935)) (node (lf 84022336846697872777953286) (lf 1630403) (lf 17248936173) (lf 125354795368476)) (node (lf 29139809902597) (lf 1695823) (lf 17249050849) (lf 12080144436))) (node (node (node (lf 4764917767) (lf 16913465468) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 68725718491165) (lf 3211591)) (node (lf 46731190509587) (lf 8389107771) (lf 1153045214430625952) (lf 3506557)) (node (lf 101715094462601) (lf 56630687948871) (lf 2040039) (lf 15301640222)) (node (lf 30239724216359) (lf 53331750412305) (lf 3383707) (lf 125356540198966))) (node (node (lf 22541666164741) (lf 3959857203) (lf 121510330736797) (lf 3490133)) (node (lf 117108257235091) (lf 139100905971869) (lf 130857387475110) (lf 138548129792016)) (node (lf 102814874558611) (lf 13960265864) (lf 8255135803) (lf 14227767331)) (node (lf 3288670247) (lf 5704933395) (lf 3490073) (lf 876611)))) (node (node (node (node (lf 1204357) (lf 15772336214) (lf 1204357) (lf 1204357)) (lf 1532067) (lf 1540282755446259734) (lf 3326251)) (node (lf 25840603766799) (lf 1396149973036711974) (lf 69825364418591) (lf 3391845)) (node (lf 30238650343447) (lf 4228358193) (lf 9298226494919463764140) (lf 139648178307096)) (node (lf 123705863938193) (lf 7315497029) (lf 1720444884831944766) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 139653278580836) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 68725987057755) (lf 3375425)) (node (lf 1543675923) (lf 833265998702641304) (lf 1585320401457348688) (lf 3391859)) (node (lf 100615582834823) (lf 11953868503918561476612) (lf 140753462198480) (lf 138548935098396)) (node (lf 88253503491431971867082756) (lf 5436465167) (lf 3187075) (lf 123157382692916))) (node (node (lf 13355786375) (lf 3288719401) (lf 139103322218715) (lf 3195211)) (node (lf 29138736029701) (lf 8389107765) (lf 59930162274341) (lf 3408255)) (node (lf 720660063086346376) (lf 15503843527) (lf 2089175) (lf 2031646)) (node (lf 56628540137479) (lf 1712335) (lf 3326223) (lf 16644489270))) (node (node (lf 9731907719) (lf 92484965266054652776169490) (lf 9298167940976811278492) (lf 3424599)) (node (lf 86321931657349) (lf 1564735) (lf 893035) (lf 10200834072)) (node (lf 51129237069845) (lf 745539) (lf 1711436586065690684) (lf 15033172003)) (node (lf 101716168319113) (lf 1744981) (lf 3277083) (lf 16912449603)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1794139) (lf 3375413)) (node (lf 96216999387271) (lf 105015642742935) (lf 123710025195735) (lf 3539301)) (node (lf 47832447000599) (lf 21475344432) (lf 69826438094895) (lf 92369446043676)) (node (lf 303139) (lf 14832771277) (lf 141304359002361) (lf 125355600674856))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 53332555767885) (lf 3506497)) (node (lf 82814444134824463330082835) (lf 4094124083) (lf 123710025212065) (lf 3449251)) (node (lf 963870385950048390) (lf 13758931077) (lf 140753461969072) (lf 11274616862)) (node (lf 125906229469349) (lf 14027448519) (lf 3260675) (lf 16644472884))) (node (node (lf 13356032135) (lf 3288670225) (lf 139103053766813) (lf 3342667)) (node (lf 46731190509573) (lf 68723570810925) (lf 15839568036) (lf 85771570872336)) (node (lf 828750302635262088) (lf 15503777927) (lf 1761463) (lf 11275624488)) (node (lf 100616656707719) (lf 15101206733) (lf 3490067) (lf 14228676692))) (node (node (lf 9731907717) (lf 1387137825643986964) (lf 69825498701915) (lf 3391835)) (node (lf 117108257235077) (lf 4228309039) (lf 1941739) (lf 100065759117336)) (node (lf 10478164998020038557708) (lf 1794253) (lf 141304224653533) (lf 15435874339)) (node (lf 828755251310133384) (lf 1531270608053633044) (lf 3359007) (lf 117661971955796)))) (node (node (node (node (lf 873787397950718084) (lf 16644833376) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 6376087579) (lf 3522869)) (node (lf 44533509398537) (lf 136901614297269) (lf 140202833862863) (lf 3178861)) (node (lf 30238650327047) (lf 581699) (lf 17114718415) (lf 13087506460)) (node (lf 1351843) (lf 15906611405) (lf 141304358969569) (lf 16644374568))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 53332555702301) (lf 3227973)) (node (lf 1220629) (lf 104466222637210) (lf 1153045214564942032) (lf 3391869)) (node (lf 1261021641035644936) (lf 125908377247941) (lf 811091) (lf 1597470)) (node (lf 8412490009117514285188) (lf 16040845519) (lf 3416479) (lf 13087719478))) (node (node (lf 22541129293831) (lf 11879686313) (lf 139103322218701) (lf 3375445)) (node (lf 83418980732527781374738436) (lf 139100906021045) (lf 6912794663) (lf 116557896908816)) (node (lf 10404224882845128286226) (lf 13960265924) (lf 8389615707) (lf 12215148598)) (node (lf 8486322024707295297670) (lf 1712273) (lf 3277079) (lf 15033983072))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 53332690001951) (lf 3318163)) (node (lf 117110136348821) (lf 8523341871) (lf 68726792429613) (lf 117657945423896)) (node (lf 8117414157133615939732) (lf 1794243) (lf 140754468831452) (lf 2031779)) (node (lf 876591) (lf 14765695172) (lf 3309861) (lf 15772319828))))) (node (node (node (node (node (lf 548883) (lf 125358687682646) (lf 548883) (lf 548883)) (lf 1925293) (lf 1540282755446358086) (lf 3244331)) (node (lf 86321394720901) (lf 103366241058964) (lf 69825364451359) (lf 3514795)) (node (lf 17044108140563) (lf 139650796044470) (lf 15906676909) (lf 15771828248)) (node (lf 10551960982613777367054) (lf 7315529805) (lf 2089087) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 15772450916) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 122060556427418) (lf 3522871)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 1585320401457348688) (lf 3342703)) (node (lf 84023517438318590189256710) (lf 1613893) (lf 17248919761) (lf 126454307012636)) (node (lf 55528894308389) (lf 5436465223) (lf 17249018081) (lf 13087703092))) (node (node (node (lf 4765048839) (lf 17047683198) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 46732801122323) (lf 68723570860085) (lf 6913040483) (lf 3539325)) (node (lf 101715631349909) (lf 56630687883271) (lf 2040023) (lf 15435874334)) (node (lf 30239321546759) (lf 53331750395921) (lf 3178761) (lf 126456051843126))) (node (node (lf 22541666230281) (lf 3557187603) (lf 139103053717661) (lf 3539285)) (node (lf 99516339626131) (lf 139100905906333) (lf 6913040425) (lf 139647641436176)) (node (lf 102265051635858) (lf 13960249480) (lf 2072701) (lf 14228414548)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 3522841) (lf 1925187)))) (node (node (node (node (lf 1335429) (lf 16644751446) (lf 1335429) (lf 1335429)) (lf 1925307) (lf 12617996332616565440534) (lf 3178801)) (node (lf 43432789811215) (lf 1396149973036711958) (lf 69825364353055) (lf 3424613)) (node (lf 47830836387863) (lf 175926021685296) (lf 1957999) (lf 10469228572)) (node (lf 123705863905425) (lf 5167947789) (lf 1720444884026638398) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 15435915366) (lf 11074183301) (lf 11074183301)) (lf 3288719375) (lf 53332555816989) (lf 3408193)) (node (lf 1812111379) (lf 1116994424628740264) (lf 193520556818512) (lf 3506547)) (node (lf 118207768879239) (lf 11953940561512599404548) (lf 140753462198448) (lf 139648446742556)) (node (lf 88255274378863047984037892) (lf 6375989319) (lf 3195139) (lf 125356405981236))) (node (node (lf 13355835527) (lf 3288719377) (lf 123709890977949) (lf 3244363)) (node (lf 46730922074117) (lf 4094009373) (lf 13134568224772871192612) (lf 3441023)) (node (lf 828750302635278484) (lf 13893165191) (lf 2089143) (lf 16912449566)) (node (lf 88859811084653856798556166) (lf 15101206735) (lf 3457297) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 1482805) (lf 9298154428528259072156) (lf 3490135)) (node (lf 99516339658901) (lf 4228341815) (lf 909419) (lf 10939990040)) (node (lf 51131384569883) (lf 12175328519692063703106) (lf 1711436586065559612) (lf 15033720928)) (node (lf 101716705222793) (lf 51132995510293) (lf 3293467) (lf 16913031292)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 6376104027) (lf 3391797)) (node (lf 113809185431687) (lf 855785096552431766) (lf 140202833862875) (lf 3539303)) (node (lf 30238650327059) (lf 21475328048) (lf 13503516619794991923246) (lf 98966515908636)) (node (lf 319523) (lf 14832738501) (lf 17249067261) (lf 126455112319016))) (node (node (node (lf 1006706695) (lf 139653412798566) (lf 1006706695) (lf 1006706695)) (lf 4228243471) (lf 68725987057749) (lf 3522881)) (node (lf 10134659219) (lf 4228341811) (lf 123710025113761) (lf 3187075)) (node (lf 1253401) (lf 15369674949) (lf 140753327751344) (lf 12080021534)) (node (lf 125906229502117) (lf 14966989007) (lf 3293443) (lf 138550545711156))) (node (node (lf 7305658333200028598407) (lf 11215841098488869093392) (lf 123709890928845) (lf 3178833)) (node (lf 46732801187861) (lf 68723570810909) (lf 15369535652) (lf 9663922192)) (node (lf 1269787) (lf 118211393151111) (lf 17249018041) (lf 12080021539)) (node (lf 127005875314855) (lf 123709085556881) (lf 3178773) (lf 14362001475))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 53332690034719) (lf 3178845)) (node (lf 117110136316053) (lf 4228309023) (lf 1958123) (lf 10201096216)) (node (lf 103914654638229) (lf 1695939) (lf 141304224653501) (lf 15436374118)) (node (lf 828759099802173576) (lf 12544200348022960848916) (lf 3490079) (lf 123159530176596)))) (node (node (node (node (lf 1409359877) (lf 138553498501216) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 10035389090457605750796) (lf 101717107875993) (lf 1144037465621479630) (lf 3309933)) (node (lf 47830836371463) (lf 680003) (lf 17114718383) (lf 116558702215196)) (node (lf 1368227) (lf 14832738445) (lf 17249067233) (lf 138549740404776))) (node (node (node (lf 1543626759) (lf 16913358972) (lf 1543626759) (lf 1543626759)) (lf 12819243183) (lf 68725987057693) (lf 3260741)) (node (lf 29138736029715) (lf 1548349) (lf 1013431976714698912) (lf 3416479)) (node (lf 153933305790472) (lf 125908377182341) (lf 679987) (lf 14227767326)) (node (lf 8412526037914533249156) (lf 14966972559) (lf 3449251) (lf 116560447045686))) (node (node (lf 22541666164743) (lf 11879653521) (lf 123709890863261) (lf 3391829)) (node (lf 83418980840616371454885892) (lf 139100906021021) (lf 61029808365639) (lf 117657408552976)) (node (lf 10404369013426501156891) (lf 114362498449544) (lf 8389615675) (lf 548899)) (node (lf 1384489) (lf 15101206673) (lf 3375385) (lf 15302418532))) (node (node (lf 10268844169) (lf 103915996881045) (lf 69825498701903) (lf 3375457)) (node (lf 117110136283269) (lf 8523341855) (lf 68726792233005) (lf 123155503644696)) (node (lf 8117414155484147122316) (lf 1053962173398220994) (lf 140754468831420) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 14765695124) (lf 3211559) (lf 16644735060))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 1540282755446358038) (lf 3260715)) (node (lf 918828892453707908) (lf 846777897163456660) (lf 69825364418639) (lf 3539297)) (node (lf 30238247673875) (lf 139650796044462) (lf 16980484301) (lf 16644243480)) (node (lf 88521223381137) (lf 5436448781) (lf 1720444884832075870) (lf 100066832859176))) (node (node (node (lf 10000343173) (lf 16644866148) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 1810525) (lf 3277117)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 1585320401457348688) (lf 3482023)) (node (lf 100615582834835) (lf 55531042086981) (lf 17248919729) (lf 15771861020)) (node (lf 55528894341157) (lf 6376005711) (lf 1157564759124410592) (lf 116560312827956))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 105181121517887267174711324) (lf 3342663)) (node (lf 29139004497941) (lf 4094074925) (lf 1876069) (lf 3359103)) (node (lf 101715094446217) (lf 12027736546106338197510) (lf 2039991) (lf 876574)) (node (lf 56628540153895) (lf 1513254010252525584) (lf 3211529) (lf 12214689846))) (node (node (lf 9739988966106397196292) (lf 3959873587) (lf 139103053652125) (lf 3359063)) (node (lf 117108525670547) (lf 851282596235411612) (lf 24160026664) (lf 85772107743256)) (node (lf 119859250954395) (lf 647245) (lf 68726792364093) (lf 14362001443)) (node (lf 101716705222821) (lf 5839151123) (lf 3162395) (lf 2031683)))) (node (node (node (node (lf 1597573) (lf 138552827412566) (lf 1597573) (lf 1597573)) (lf 1053944579064430754) (lf 14967038103) (lf 3326257)) (node (lf 9961593105863934074886) (lf 1396146124410372118) (lf 105784551419033653416149022) (lf 3457381)) (node (lf 30238247673863) (lf 175926021685296) (lf 69826438291535) (lf 10469269532)) (node (lf 88521156264080) (lf 7315628109) (lf 14093884496544365527102) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 15772467302) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 68725718605909) (lf 3440961)) (node (lf 5570207763) (lf 1116994424628641944) (lf 193520556802128) (lf 3539315)) (node (lf 118209782161559) (lf 14295867589) (lf 130857723101360) (lf 286750)) (node (lf 99517413531813) (lf 7449731143) (lf 3227907) (lf 126455917625396))) (node (node (lf 11208417415) (lf 3288703017) (lf 139103053766869) (lf 3260747)) (node (lf 46732801155093) (lf 8389107757) (lf 130307497435301) (lf 3506559)) (node (lf 828746454143238280) (lf 15503909063) (lf 1892567) (lf 17046683678)) (node (lf 100617059377319) (lf 15101206733) (lf 3522833) (lf 139650191573046))) (node (node (lf 10268778631) (lf 1387141674136125476) (lf 1826911) (lf 3539287)) (node (lf 117108525703317) (lf 4228341791) (lf 876643) (lf 92369177608216)) (node (lf 51131384569877) (lf 1695949) (lf 14020088513050138345532) (lf 15301640227)) (node (lf 828759099802173604) (lf 1531274456545771588) (lf 3326235) (lf 17046683715)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 6241869851) (lf 3424565)) (node (lf 113261375774854) (lf 101717107974313) (lf 123710025162959) (lf 3309929)) (node (lf 47830836371475) (lf 1597507) (lf 13503584176538449985582) (lf 100066027552796)) (node (lf 417827) (lf 15906480325) (lf 141304359002337) (lf 11275165736))) (node (node (node (lf 1543577607) (lf 2031723) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 53332555767837) (lf 3547567)) (node (lf 10403094675) (lf 12819341499) (lf 141302345490593) (lf 3219847)) (node (lf 1261021641035644936) (lf 14295801989) (lf 1007699) (lf 12214255646)) (node (lf 125906229436549) (lf 14966972615) (lf 3326211) (lf 139650057355316))) (node (node (lf 1122313) (lf 11879702697) (lf 139103322218709) (lf 3211601)) (node (lf 46732801122309) (lf 95509714816837451367415836) (lf 129757741613220) (lf 100065222246416)) (node (lf 32437673631771) (lf 8486466157489704943750) (lf 17181909176) (lf 12080930868)) (node (lf 6715398561535624495238) (lf 1843409) (lf 3277077) (lf 14362894422))) (node (node (lf 10268778629) (lf 103916265447589) (lf 53332690001999) (lf 3277149)) (node (lf 99516339626117) (lf 8523341879) (lf 1941613) (lf 13087473688)) (node (lf 103914654638221) (lf 1794255) (lf 141304224522429) (lf 1925283)) (node (lf 828759099802157192) (lf 1531274456545656852) (lf 3522847) (lf 125358553464916)))) (node (node (node (node (lf 4630585349) (lf 139653010145376) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 14967087323) (lf 3408183)) (node (lf 10035389090457605734408) (lf 136901614297257) (lf 1144036915530088654) (lf 3211631)) (node (lf 47832447049751) (lf 811075) (lf 16040714415) (lf 117658213859356)) (node (lf 1351717) (lf 15906480269) (lf 17249050873) (lf 139649252048936))) (node (node (node (lf 2617368583) (lf 17046683755) (lf 2617368583) (lf 2617368583)) (lf 11879702671) (lf 68725718556749) (lf 3293509)) (node (lf 46730922074131) (lf 4094124085) (lf 1153045214564941984) (lf 3441021)) (node (lf 153933305774088) (lf 8412670172895966150788) (lf 1666398938913718322) (lf 14362001438)) (node (lf 8412526040113556504708) (lf 16040714383) (lf 3514795) (lf 117659958689846))) (node (node (lf 13745036271621) (lf 797232803100295312) (lf 139103322218653) (lf 3424597)) (node (lf 86321931657363) (lf 103915996946589) (lf 61029808136231) (lf 123154966773776)) (node (lf 10404369013426366930962) (lf 114362498449544) (lf 8523833435) (lf 1335363)) (node (lf 26940786663461) (lf 5839167571) (lf 3408153) (lf 15435874371))) (node (node (lf 11342585993) (lf 103366442524836) (lf 69825498701855) (lf 3408225)) (node (lf 6641530511650192507012) (lf 69823216705567) (lf 13429720636300764741676) (lf 125354526933016)) (node (lf 8117414157133615890572) (lf 1679437) (lf 140754468700348) (lf 16912769148)) (node (lf 1433773) (lf 14295793812) (lf 3408169) (lf 138552693194836))))) (node (node (node (node (node (lf 1106053) (lf 14362173526) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 1540278906820018198) (lf 3309867)) (node (lf 17043571204103) (lf 1499191) (lf 52232641437727) (lf 3375461)) (node (lf 47830433718291) (lf 139650796011694) (lf 16980484269) (lf 138548666662936)) (node (lf 123705863938201) (lf 6241755205) (lf 1720444884832075838) (lf 11274838056))) (node (node (node (lf 11074084997) (lf 138553766936676) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 53332555817045) (lf 3350935)) (node (lf 7674638256168252833928) (lf 136901614182553) (lf 193520556818524) (lf 3359091)) (node (lf 118207768879251) (lf 55531042021381) (lf 17248690353) (lf 16644276252)) (node (lf 55528894275589) (lf 7449747535) (lf 3162371) (lf 117659824472116))) (node (node (lf 11208302727) (lf 1450033) (lf 123709890978005) (lf 3162443)) (node (lf 46731190542357) (lf 4094074909) (lf 6778560549) (lf 3383707)) (node (lf 6789122479188201341064) (lf 14430101703) (lf 2089191) (lf 1925150)) (node (lf 56628540203047) (lf 15101206735) (lf 3293455) (lf 15772074038))) (node (node (lf 9740061023700435124228) (lf 3691405331) (lf 8265136760400524181660) (lf 3408215)) (node (lf 117110136283283) (lf 1135011022429847708) (lf 1925227) (lf 10200793112)) (node (lf 1286173) (lf 745551) (lf 1711436586065690716) (lf 14362632278)) (node (lf 97318121808009) (lf 102157552558725185994768402) (lf 3244315) (lf 2031811)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 122060220711062) (lf 3227955)) (node (lf 9961593105864873598982) (lf 1396149973036613654) (lf 105785658228184424664121374) (lf 3506533)) (node (lf 47830433718279) (lf 21475344444) (lf 69826438291503) (lf 10940022812)) (node (lf 123156108116112) (lf 14027432133) (lf 1153061708313116862) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 16644882534) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 68725718605853) (lf 3473729)) (node (lf 1812127763) (lf 4228358203) (lf 141302345490653) (lf 3252619)) (node (lf 819738705199775878) (lf 15369609413) (lf 1153052362329948336) (lf 1335326)) (node (lf 99517145063557) (lf 7449862223) (lf 3252619) (lf 15772057652))) (node (node (lf 13355901063) (lf 3288702993) (lf 121510733455517) (lf 3293515)) (node (lf 29139004465157) (lf 8389107741) (lf 15839568068) (lf 3539327)) (node (lf 828750302635278472) (lf 14430036103) (lf 1892535) (lf 11274616867)) (node (lf 96218610196615) (lf 1712333) (lf 3391763) (lf 14227767363))) (node (node (lf 11342520455) (lf 1387141674136125460) (lf 53332690034775) (lf 3359067)) (node (lf 99516071190661) (lf 8523341883) (lf 1007723) (lf 98966247473176)) (node (lf 10478164980977407000588) (lf 1679555) (lf 1711436585126035516) (lf 15302156388)) (node (lf 792726454291169416) (lf 1531274456545771540) (lf 3391773) (lf 17047249022)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 6376087635) (lf 3506485)) (node (lf 44531361898505) (lf 101717107974297) (lf 140202833862871) (lf 3342697)) (node (lf 47832446984211) (lf 565315) (lf 16040911055) (lf 10469531676)) (node (lf 811043) (lf 13758931085) (lf 17249067257) (lf 15771959336))) (node (node (node (lf 2617319431) (lf 2031851) (lf 2617319431) (lf 2617319431)) (lf 7449468943) (lf 68725987057741) (lf 3178821)) (node (lf 84672462880915) (lf 12685107355) (lf 141302345474209) (lf 3375485)) (node (lf 153933305790484) (lf 15369543813) (lf 1007667) (lf 548894)) (node (lf 6641602578041397330052) (lf 16040714439) (lf 3350935) (lf 12214362166))) (node (node (lf 13745036271623) (lf 11879702673) (lf 123709890928797) (lf 3277139)) (node (lf 83417800140907063963435012) (lf 103916399665309) (lf 1892455) (lf 9664225296)) (node (lf 50029859676187) (lf 14027382921) (lf 8523849851) (lf 12214255651)) (node (lf 8486322024707362447522) (lf 15101206673) (lf 3211543) (lf 15033172035))) (node (node (lf 11342520453) (lf 103916265447573) (lf 69825498701911) (lf 3211615)) (node (lf 117108525670533) (lf 4228243487) (lf 68726792429645) (lf 116558433779736)) (node (lf 121508719763613) (lf 1925327) (lf 139104127525053) (lf 2031651)) (node (lf 385069) (lf 121510330671253) (lf 3178789) (lf 126458065109076)))) (node (node (node (node (lf 2483200005) (lf 126459138850916) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 14832853147) (lf 3424567)) (node (lf 97317584773257) (lf 136901614297241) (lf 1843297) (lf 3285391)) (node (lf 47832446984199) (lf 1614019) (lf 9372022478413690945710) (lf 123155772080156)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 141304224751841) (lf 100067638165556))) (node (node (node (lf 2617434119) (lf 17047576702) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 68725718556701) (lf 3342661)) (node (lf 29139004465171) (lf 4094124061) (lf 1153045214564843680) (lf 3473789)) (node (lf 101715631349911) (lf 1630279) (lf 2089209) (lf 15033171998)) (node (lf 1368103) (lf 1712209) (lf 3547567) (lf 123157516910646))) (node (node (lf 22541129293829) (lf 3691421747) (lf 139103053717709) (lf 3473749)) (node (lf 99516071190675) (lf 139100905971885) (lf 13208364209366475784230) (lf 16644177936)) (node (lf 10404369013426501148690) (lf 13289160840) (lf 8523833403) (lf 1597603)) (node (lf 26940786663433) (lf 6107603027) (lf 3424537) (lf 15436636262))) (node (node (lf 11342651529) (lf 103366442524820) (lf 69825364451415) (lf 3440993)) (node (lf 7822230220957683957892) (lf 69823216672799) (lf 16980484325) (lf 126454038577176)) (node (lf 10551960982613777399830) (lf 5436448837) (lf 139104060407996) (lf 17046683683)) (node (lf 1417379) (lf 120960574849172) (lf 3424553) (lf 139652204838996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x100a423c2f3061d 0x19fa424c34108ea 0xa12425c5df0d62 0x1622426c0f5035e) (w 0x214617f884f8aae 0xfb2429c3dd0809 0x162242ac5670a6a 0x1aec34448578a6a)) (q (w 0x170433284088d13 0x9ba42cc13b0bb6 0x199242dc25f019a 0x1b1c30d485d8d8e) (w 0xa2c430c5db10bf 0x218e066825f026e 0x1ae2432c47d10a1 0x21a633e88678d76))) (q (q (w 0x10dc435c4a70ace 0xe4c0bd486d89ee 0x44409b4397872e 0x21404980a290df) (w 0x21742ed409386f6 0xa2a439c40510e3 0x188443ac5890a6e 0x19ac2dd85bd0d96)) (q (w 0x14ec20248778cd2 0x47412f828a90f3 0x21f61ee83ee90f7 0x1adc43fc6c70d89) (w 0x12242b585891103 0x21dc20248838aae 0x22161ee811d0912 0x221e24a8347081d)))) (q (q (q (w 0x3ec444c33507f9 0x1ff427f87f49117 0x17be35d85ee911b 0x1552447c0f307f5) (w 0xa9c2aa4891854a 0x199436386589127 0x225e35d862a912b 0x19ea44cc6b50c91)) (q (w 0x2276362889b8d8e 0x22541f8489f8956 0x1a9c29e48a18806 0xa943cc46a78b82) (w 0x16642aa48a38542 0x229e3588614914b 0x14a454c2a30aa9 0x217c3084053869e))) (q (q (w 0x22b635d865a9157 0x13fc26748af8cfa 0x226e44d86649163 0x18c4340c6830d01) (w 0x22d644b86129167 0x1a0425448b78616 0x22ee33e84a89173 0xfe245ec6b10cb9)) (q (w 0xa9c3d848bf865a 0x103a460c8a30f06 0xbd42c448c3869e 0x231e3638628918b) (w 0x482464c5950af9 0x217c31441218bae 0x233618882891197 0xc2c31688a704e5))))) (q (q (q (q (w 0x106420a84a4919f 0x1c4c079871a882b 0x175e2eb81228833 0x1302468c32d07fd) (w 0x97c13848d387aa 0x235e2a1880e91ab 0x3cc3c148d98a7e 0x3cc3fd48db8f16)) (q (w 0x13fc2c048dd8f62 0x1ed407987fe91bf 0x181c33c864e91c3 0x9fa471c1fb06d6) (w 0xd3c00c48e581ce 0x7ec2db860891cf 0x23a642b83f28c13 0x15f2475c8570805))) (q (q (w 0x3b43d248ed85c2 0xfea20cc41901d6 0xe3c1b048ef88c6 0x1aec309438f86be) (w 0x1de43f3801891e3 0xa6c15387c88fcf 0x23d6282858091e7 0x1a0c30b48f788ca)) (q (w 0x9c447dc66111f3 0x23fe12f83f111fb 0x3e4480c2e104fd 0x241646386c49207) (w 0x1a0c33049078622 0x239e19088e69213 0x242e0cc819b03e1 0x522486c4911185)))) (q (q (q (w 0x15742c4490f830e 0x244e27f85289223 0xfc248ac4590971 0x181c0fd49178a76) (w 0x246622e88ec8c0f 0x14a248dc3b70a3d 0xe4c1bd491d872a 0x12fc26083b5083a)) (q (w 0x248642b8404923f 0x1ce639787390031 0x248e39e812b024e 0xa32492c8cb061d) (w 0x1af2493c5c10c36 0xb4c2b5826f114e 0x2342453c0c50876 0x1ec0a4492988c2))) (q (q (w 0x24b612383129257 0x15ac144885f0d6d 0x1e92497c55705ea 0x1bc23d2c6f7054a) (w 0x1e7a498c6ef0532 0x24c6498829f054a 0xc3a499c2f50511 0x249414449358c52)) (q (w 0x1ae249cc2f5126f 0x24ee1878897912e 0x19b249ec0e902a1 0x24fe311840b0b7e) (w 0xd8a4a0c33309a5 0x25161968943879e 0x1a724a3c53b04dd 0x2526289836b1132)))))) (q (q (q (q (q (w 0x16f4365866b11d5 0xa2430f86210b76 0x19a2475c2f508ee 0x252e36586698d62) (w 0x14ec462894d8806 0x23ae23b88eb0a6e 0x187a4a7c2fb0621 0xa2430fc6cb0d62)) (q (w 0x47437349518b12 0x255635785ac92a7 0x8324abc0050c06 0x1ac42ff495985be) (w 0x256616c89588bff 0xdac00289550c95 0x256e434856a92ab 0x192a4aec25f04d9))) (q (q (w 0x11dc201495f8d5e 0x233617a88cc92c3 0xa224b1c2f50621 0xb8c106496584be) (w 0x22742c4496785b6 0xbec23e84ab12d3 0x16d62db85b492d7 0x19aa2dbc85d0d6d)) (q (w 0x25b6310866b8d06 0x10cc4b7c67b094d 0x1704332840292e3 0x9fa4b8c3dd12e2) (w 0x17044b7497381c6 0x25d6201896f8cca 0x25424bbc2f512c9 0x34c1f7497985ea)))) (q (q (q (w 0x21a4256497b886a 0x25f635b856a90d3 0x25fe25388b3061d 0x216a4c0c621051d) (w 0xb2413749838592 0x261e49d856a930b 0x9bc45ac8b5061d 0x256e4ad84a69313)) (q (w 0x1424298821b0a51 0x225c2b4498b8a52 0x263e1648313131b 0x264612f82c91271) (w 0x178a4c9c96d0519 0x31c38945e38b7e 0x265e45e86bc932b 0x13d4191856707ea))) (q (q (w 0xfba4ccc4d109a6 0x1af4330856b0a6a 0x185430b85bb0b7a 0x16bc2d680048b7b) (w 0x16ec32e83ee8b5b 0x15ac13786bd0a76 0x16ee16485af8b7a 0x185623b896f12c1)) (q (w 0x4ea32ec47712e1 0x3342dd466180c6 0x25c61c485668b77 0x2352311c5bf0c45) (w 0x16fc30c48d5819a 0x18664ab81fa8b7f 0x9ba4abc4f50acd 0x266e29b85bd8b7a))))) (q (q (q (q (w 0x16ee2dd82c9019a 0x180c0fd499d8866 0x267e4cb83ee8c07 0x832325c64b06d5) (w 0x15ba16ec2dd05ae 0x14d42b549a1912e 0x196c35c83ed1347 0x167442249a58b72)) (q (w 0x1aec2ee49a78b2e 0x87413f49a98c26 0x26b645589329357 0x23124cac0cd1329) (w 0x186c36289330a6e 0x1706255867b0b82 0xc420bec08302f9 0x212c256461b8c5a))) (q (q (w 0x26be084828e8d8b 0x24cc4d8c5370b11 0x26d6430813a9367 0x22b42ee49b7851e) (w 0x16a42d380049373 0x16a617f89ae8b4f 0x196e2dc865b07dd 0x101a4ddc85d0c21)) (q (w 0xf74088886f10e2 0x26fe21a84a6937b 0x4da4e0c993080d 0x15aa4e1c3ef1372) (w 0x43409d49c5859e 0x177e35885de938f 0x272e09b89c98c5a 0x2e409b49cd8622)))) (q (q (q (w 0x2746179828e939f 0x274e08881090e79 0x1cd24eac3dd12c1 0x231c33249d78216) (w 0x231e02a813a8ccb 0x2e44ecc42507f5 0x277617d873493b7 0x4ea4efc53b080d)) (q (w 0x278618989c99392 0x278e2ab82f5130d 0x15aa4f2c2c90ad1 0x184c35c826f0a6e) (w 0x18ac18745b98b72 0x179635985e48c27 0x1ae62f088f904dd 0x226c25548f9826e))) (q (q (w 0x11dc3ce49e78812 0xbfc44249e98f1a 0x27b6179874c93d7 0x16f616980d30b79) (w 0xb2445ac8b504d9 0x25be4b7840893df 0x256a4f8c2fb0b11 0xbcc49b49f385a6)) (q (w 0x226433b493784be 0x1fc0a8489986d6 0xc4a4fbc2a713eb 0x25b420349f984a2) (w 0x27f608e873a93f7 0x23124ffc21d05cd 0x280e23b8a018aae 0xa3a502c8ab04dd))))))) (q (q (q (q (q (q (w 0x4da503c3111196 0x115c395486190c2 0x282e06389bc9413 0x1cfa4e5c9cb0625) (w 0x10fc2de4a0d85e6 0x27c624489f08b7b 0x26d608489b5135d 0x31c38a4a0f85ea)) (q (w 0x86e10d857a9423 0x238a509c43f07dd 0xc120aac15502ae 0xfba182c1fd0402) (w 0x15aa44ac853112a 0x267e2ab843f133e 0x2856286850f11c5 0xa0250bc047029d))) (q (q (w 0x28660778151004e 0x130250dc48910a1 0x287e22c8a1d879a 0x12fa345c6b10d15) (w 0x24f2358c3cb092a 0x12243a5493d80ea 0xfca510c80d108a 0x1a943464a2391f6)) (q (w 0x28962d185548d1b 0xa0413f82b513fd 0x27fe4a58852856b 0x286a513c4ff0af5) (w 0x27fe08e848913fe 0x161a50dc0f307f9 0xf542984a298d92 0x28b61ce80849457)))) (q (q (q (w 0x103a2dac5b50009 0xbec4414a2f8922 0x28c621f856a9107 0x162a519c20505cd) (w 0x26ac1404a35920a 0x2400381309357 0x1b34335840a8013 0xb3c21f88828263)) (q (w 0x28e625b8150946f 0x1012319c6350c65 0x252e24489f11296 0x155c2b54a3b8aae) (w 0xff419981b8947b 0xf541b04a3f8502 0x290e22a83fa9483 0x2252522c0d31425))) (q (q (w 0x18d42fa489587ba 0x291e2ab85868beb 0x27c21a8c3511481 0xb3c38a4a498aae) (w 0xb3c3914a4b8f96 0x257c31c4a4d9062 0x241a4afc32b06d6 0x1f2a527ca4905f6)) (q (w 0x213a528c74b023a 0x66c0eb4a538912 0x147e279851e83af 0xcf21aac32106a9) (w 0x66c0ea433d863e 0x66e0cd81d883ab 0x6e20ecc4f10a11 0x6640db41b98332))))) (q (q (q (q (w 0x6ee0cc81ba836f 0x246a0dec1990379 0x13a427e450989e6 0x72e0c981ca89fb) (w 0xf9a134c19504d1 0xc5c19543e78636 0xd1618c83448657 0x14520d4c1910351)) (q (w 0xc5c194451589d6 0x144e27585128653 0x27420d5c1910355 0xb7c10d491b823a) (w 0x247e18f891e8437 0x28524f9c43b13e5 0x4c0494a1589d6 0x16ce2d980048127))) (q (q (w 0x122d5c5ab0009 0x173c05840058b62 0x2c62e880b08b63 0x7ea2e7c60103f5) (w 0x183c13441fb8c0a 0x1746323836a84d3 0xdaa300c64906d5 0x193c1b546058c9a)) (q (w 0xdae328836a8c1f 0x106a1f3c65707cd 0x19c420d46478cde 0x1926354853c8837) (w 0x14f2326c6ad0a79 0x1b1c2f8453d8d56 0x191e36386468be3 0x106a2d8c6bb0b61)))) (q (q (q (w 0x1aec324441b8d76 0x172e35285ca8c93 0x17ca2f0c6830bc1 0x1a0c05845f38d06) (w 0x173631a85cc8163 0x17422e7c6b30b9d 0x1ad42d545d18d66 0x180635a86008b57)) (q (w 0x190a31ac6af0c71 0x1abc13446398d5e 0x18ee34f863a84d3 0x7ea002c69f0009) (w 0x1a7c30241fb8d3e 0x171e33c85c68c0b 0x18f22f5c6790bd5 0x19e42d9463d8cf2))) (q (q (w 0x183e33c860e8b67 0x17b22e4c6270b91 0x189c30645ed8c4e 0xdce1b980188c1b) (w 0x6218fc31f0031 0xc8400c4315862a 0xdbe1b780188643 0x621bcc3790031)) (q (w 0x1f6c00c46278f12 0x193e3e880188c87 0x62328c7eb0031 0x1f5400c46578fde) (w 0x19c63dc80188cdf 0x6233cc7df0031 0x1f6400c46838dea 0x1a963d180188d3f)))))) (q (q (q (q (q (w 0xdea00cc7190031 0x1d7c1bd4017802e 0x36006837a8d53 0x1aa2009c01306f5) (w 0x1d7418a437b8eea 0x189e3a88626862b 0x193a321c76f0c85 0x1df4328464f8ec6)) (q (w 0x195e3c086568ca3 0x19c2337c7670cdd 0x1dcc33c46718eb2 0x1a0e37586828cf3) (w 0x1a9234fc76b0d3d 0x1c3c00c46a58eaa 0x24e00380928033 0xbcc43d88cb0615))) (q (q (w 0xd4603683508d53 0x98e13182610c31 0x686139826f0342 0x1aae1ea833306c5) (w 0xa044d580270371 0x4c00b87e68d5b 0xd8a357c837001a 0x1f9a359c3d5066e)) (q (w 0xa2a35ac129024a 0xa2a35dc2f3023a 0x1bd636786c78c46 0x4a387c1b10501) (w 0x15f238cc4930932 0xbfc43d42238446 0xbec17987cc8ea3 0x1d7e12f86ba8eb3)))) (q (q (q (w 0x1c4e16482cf0e25 0x1aa23b1c3cb0971 0x281443d46a9858e 0x214a3b5c2f304be) (w 0x142c2c3477590ee 0x1e8e2af88c48f13 0x25523dcc02b04f9 0x9ba1efc3e107be)) (q (w 0xf8647888ad122e 0x16b22d7c99b0b5d 0x11c448847d1820a 0x11ce23984a68fab) (w 0x1f6625184250af9 0x1f543edc89d094d 0xa2a3efc42708e2 0x1fbe08287eb84ce))) (q (q (w 0x109c488c471094d 0x11ce2138472922f 0x40e05e8103026d 0x22b443f885707dd) (w 0x215e253867d0cf6 0x217c1f7853b0515 0x4dc2ee85db115a 0xbcc3a4499b8212)) (q (w 0x295e17d874894ab 0x189252cc47d0e91 0x17520fdc2d503f6 0x10ac48842d5800a) (w 0x175607c83fa8857 0xc42312c45f117d 0x296e319891194ae 0x195a52ec5370511))))) (q (q (q (q (w 0x297e41f800d0026 0x20e0418071014d 0x1f4217ec2fd0b11 0x42414547d1821a) (w 0x1b3c2fa817e94c3 0x21d643f887494c7 0x2996342867b0c46 0x20e2533c4330959)) (q (w 0x20e627484ef0ad2 0x15aa534c4ef0acd 0x8b42c34a6b8ab6 0xc5c1f64a6d8452) (w 0x29745364a6f8636 0x194a52ec229044e 0x18fa329c3c50ba2 0xc5c01083290b6a))) (q (q (w 0xacc13486028c7f 0xace306836a84d3 0x18361148227051d 0x15ba534c4e914d1) (w 0xb045354a718422 0x36e16a80da94d7 0xb5603080cb0279 0xfbc1fa832507bd)) (q (w 0x13ac2c24a7394de 0x157c2c44a7589de 0xf641ae4a7785de 0x12ac1d3858494f3) (w 0xbbc1874a7b88f6 0x29fe1d484aa94fb 0xc3a540c02f063d 0x271a176c2c105da)))) (q (q (q (w 0x4c32149c780b6 0x29c2541c00d002e 0x178409b4a718426 0x2a060cc8a80950b) (w 0x15ea17bc2f70621 0x15f2543c2df0a0e 0x5c1904a898b26 0xdfc1c188549517)) (q (w 0x183c34d84fc951b 0x1a8e3518512951f 0x181a53ec2c114f9 0x2a1a548c249049a) (w 0x4c3374a878b26 0x2a4e4048017001a 0x2a56314887f0b11 0x213a54bc5510f91))) (q (q (w 0x18cc43f89110612 0x129c4ad86850cf6 0x210a488c55714b2 0x15344174a998a92) (w 0x209454ec4e31537 0x26ac51f4a9f9016 0xc3a51fc88b01ce 0x2a541874aa18c66)) (q (w 0x29de53b88e29547 0x2a962ef862d061d 0xc420b7c38502dd 0x11443574a35946a) (w 0x217c43a4aa788ca 0x2aa6188862910eb 0x16342e386a10a25 0x7140e08537011a)))))))) (q (q (q (q (q (q (q (w 0x60c2d4828b007a 0x176c2f8885f10fe 0xf617f81090276 0x1aba046c34d06c1) (w 0x21921a6c3c9079e 0x28f2289c5a90c3e 0x77c2d446a19276 0x77e31986230622)) (q (w 0x256a3edc7db109d 0xb3c4c3493b8aae 0x263418749878876 0x2aae30f87ee931b) (w 0x2ab623d84710c95 0x17c433f8a7f0305 0x42409d85db0bbe 0x177c128861a8cff))) (q (q (w 0x42433f813b007a 0x20fc00b8a5e807b 0x271621d89c48cff 0x26ce42f887f1365) (w 0x26d252fc6cf0b15 0x22cc25349b585e6 0x7860f083109167 0x29fe2ce82e111ed)) (q (w 0x12b2557c433094d 0x10ec2534ab18786 0x2ad621987ca9567 0x6607c80fb0031) (w 0x2a2e1a3834f1515 0x2ade2ab82f5130d 0x2144367863303c1 0x78617f847d0a26)))) (q (q (q (w 0x144e314885f0515 0x261c55cc30f0a6e 0xbcc0848abb859e 0x129c0ef8684957b) (w 0xf617f847d007a 0xc4a0efc0e70641 0x1a41b04897912e 0xcf41af4abf869e)) (q (w 0x39c00c438f871e 0x21d617a88748033 0xd8230dc5df0c35 0xd62560c06907b2) (w 0xd62561c3610052 0xbd45544ac5867a 0x2b1e0e28a069553 0xfba564c0e707f9))) (q (q (w 0x2b2e25388af915e 0x196a3dcc7b904fd 0x150c54f465b818e 0x129c44e8584959b) (w 0x2b3e1df84a8913b 0x9fa568c5191315 0x1ef2569c0f905ba 0x2a7c5668ad58a8a)) (q (w 0x11f417d8a3495af 0x2b6e271880495b3 0x1cf256ec53f153d 0x203c5668ad703c2) (w 0x786566880d15ba 0x15542be827707f5 0x10d4476871c95bb 0x16742128add0fe2))))) (q (q (q (q (w 0x203c01e873c95bb 0x2a7c0f08add0a7e 0xbda01ecacd15ae 0x29bc3e741e18496) (w 0x424179828a85ef 0x2a7e4da874894df 0x13f4195863d0d35 0x13dc19288548c7b)) (q (w 0x60a566c867115a 0xa2256bc10905e6 0xa3256ec2f1038e 0x16cc3e88adf8392) (w 0xc4a570c6070c06 0x2742571c2cd049e 0x32c1fa49d18212 0xccc0dc4ae5864e))) (q (q (w 0x2ba61e184a895cf 0x9fa575c2f5061d 0xf1c25f4aed81d6 0x2bc632486c895df) (w 0xc0e1818205060d 0x15e2183c3b506a9 0x13fc2bc4af38b42 0x1406280853295eb)) (q (w 0x101257bc5350809 0x27ca44dc4a71136 0x11e444d49f38aae 0x52c022815095f3) (w 0x2b9e19a8ae695f7 0x18de2d386370655 0x6e2434c8690add 0x2bfe1408afd9356)))) (q (q (q (w 0x19ec29a885d0809 0x129a4b5c4ab12d6 0xccc1fc496992d2 0x2c0e1ea85329603) (w 0x10a423783e31135 0xb345388312960b 0x2c261ea84be960f 0x2c2e209841707dd)) (q (w 0x572586c111080d 0x9ba587c6070bd6 0xb41fd4b1184be 0x10fc4f14b1387f2) (w 0x2c5e2d184b8962b 0x10d41fa4b1987aa 0xbd443b4b1b818e 0x12240984b1d88ee))) (q (q (w 0xc6c18c811d1492 0xc6458641318e6e 0x11dc4df4b1f8636 0x2c8608e8af8937f) (w 0xffa591c3d50971 0xc3a07bc0f7066a 0x1a9c4be4b258592 0xc7418d825f0592)) (q (w 0x146424c858e92fb 0x5c0068314964f 0x288e511826e862b 0xff2594c2cf1479) (w 0x34c1374b2b8666 0x2cbe11081b6965b 0x15fa598c07f0299 0x2b0c5624b3388c6)))))) (q (q (q (q (q (w 0x2c0c1ea8505158b 0x1b1e363866c966b 0x4444b0847710ed 0x246259bc31b0632) (w 0x29942534b398b3e 0x9fa59dc2f30212 0x18441374b3d854a 0x97c5304b3f8d4e)) (q (w 0xc6c0698a2294c3 0x22b458d4a23862e 0x282c38b4b1b8c56 0xfec1c983fc9683) (w 0x2d1629f87ec9687 0xb245a3c513061d 0x2d2e12f82f31693 0x21ea5a6c2510621))) (q (q (w 0x1f4c179811d127e 0xc6c18c84970e6e 0x2bc45004b4f88da 0x2d3c3f68af18aae) (w 0x97c18e831b08da 0x2d4e17a858696a3 0xc6c18c81110815 0x2d5e17f8a6096ab)) (q (w 0x103a5acc5430fa5 0x4ac461435386a6 0x2d6e17989249187 0x5fc5aec5f30c41) (w 0x2d7e0848a6f05e6 0x5fa5b0c4ff09a1 0xbd41454b6385e6 0x9dc5214b6584be)))) (q (q (q (w 0x2d9e22a85550afa 0x15542bd827509a1 0x2d043794b6989fe 0xc642aa82a51672) (w 0x2d045b387ce9683 0x2d9e19984ce9683 0x1e1c5b5c1c511d5 0xbd459b86f3054e)) (q (w 0xc642aa853f0fda 0x2db607688ee966f 0x2d760bf8b5d0515 0x12ea098c1310fd1) (w 0xcbc1ad4b6f879a 0xccc1ff4b71879a 0x49c06f80b696e7 0x221c486801296eb))) (q (q (w 0x1f8c0098314921b 0xd4e0958352862b 0x1d43594b77892a 0xd3c5b8890c8d67) (w 0x5e2486c06d0256 0x125418a41798576 0x155c4be4b718922 0x1c5c1698a2292fb)) (q (w 0x109422c845b0fd2 0x47449f875096f3 0x150c03683548ea3 0xe4c2a0836306b2) (w 0x127249fc36d162e 0xdc41b68b178a86 0x2dee49f82a5114a 0x2dec3d08b4f162d))))) (q (q (q (q (w 0x24fe1b8836d127e 0x97c5aa81110d8d 0x2d3c3f682f516b2 0x11b43db87e50de6) (w 0x168c49f84590972 0x1f3a58bc7b70fca 0x12e25a7c45316f2 0x2c5c3f48b4f16a2)) (q (w 0x1edc3f2825f0b46 0x109422982f6962f 0x22a4031878685ef 0x216438b81890dae) (w 0x1b5e08883191416 0x1f3c09b80b911a1 0x22b417b84c10dae 0x44433686670bc6))) (q (q (w 0x2d6449f86f316aa 0x8bc58742f788da 0x2b5c0bf82cf059a 0x42442382ed13a2) (w 0x18cc31185f50e6e 0x1fa417a8a010d9e 0xbdc2cc859f0fda 0xc3f0875b08da)) (q (w 0xe49f86f306d2 0x2d62117c5a30fc9 0xfcc32c885d163e 0x116c3e78717018e) (w 0x8bc25c842508a6 0x1bcc58b87a10006 0x1edc18b831b127e 0x4445b240038fca)))) (q (q (q (w 0x1fb43a88736845f 0xc6c18c849305db 0x126417642f788da 0xc6c18c82f7062a) (w 0xbb65b887d308da 0x188c14782f51689 0x7140888b550cda 0xa8c15287870de6)) (q (w 0x2dc43e982ed0f42 0x2d0409842ed88da 0x14fc2a187ed0fa6 0x1fa44be87ec8263) (w 0xbde21284550a7e 0x1f3c06689bd16b1 0x1f9418c86f305ee 0x1f3a18ac7b70f42))) (q (q (w 0x1c5c17b82c71446 0x10943f28315030e 0x4c43db87a104be 0x1f7417684b9097e) (w 0x1edc3f280030a82 0x1f942d187e50aaa 0xb242b7400387aa 0xbb6164826c8263)) (q (w 0x162a17bc62314bd 0x11dc5784315913e 0xc3eb831d0636 0x1f4c5a287b704be) (w 0x1fc356431d8a86 0x3cc0a68b2b06d3 0x102c3798101054a 0x1f3c3658669163e))))))) (q (q (q (q (q (q (w 0x1fb423b865d1402 0xc6418e87a10a7e 0x1f4c00187d70636 0x1f7218ec7b70a86) (w 0x1f5c3db8b370a82 0x16742a187d30006 0xfea001c31d0fd2 0xb84513431d81da)) (q (w 0x16661e4853087e7 0xd62001c0030fc9 0xd1c1e486ad8666 0x1bce0ce84d48daf) (w 0x52238bc51d0a55 0x11e4253473780da 0x134c59784ce8ea3 0x1ede1ea83628eb7))) (q (q (w 0x53a3e7c0e11655 0x164c2bc47d780da 0x151400147dd89fe 0xf5403f83628fc3) (w 0x1f863f087e48fd3 0x53244fc0f30501 0xc3a014c029005a 0xda40a6416d82da)) (q (w 0x24fe14a827e86d3 0xcf2038c07106b5 0x25f61ac8ac3072a 0x166c1b683cb15a1) (w 0x297e43c828c9447 0x4c00680170c9d 0x3bc3274ad18ff2 0x2a430c4af181be)))) (q (q (q (w 0xa2456e828d05d6 0x2c3e0d8827c8c33 0xd8c1db804906a9 0xfdc19e4b1786b2) (w 0x104c1b54b1f805a 0x155c4354b2f871a 0xbc0db486b8866 0x1344267821d166f)) (q (w 0x2d1614e85549683 0x2d3e21985571139 0x2d4606180d50b69 0x2da5aac4331349) (w 0x21e41454b5981ce 0x2dc642e885f0222 0x15a400f85b5165d 0x2de6136856b04de))) (q (q (w 0x22fa131c26304dd 0x85c2b748bf88a6 0x219c47882d104da 0x2df61d1834496f7) (w 0x2dfe17a84771241 0x1d3c2a084e30ee1 0x11e43964b818546 0x654176472d90a6)) (q (w 0x19ac42942ed8322 0x21ec08e8b838c42 0x2e1e2a28756970b 0x2e2621d82cf12b5) (w 0x4da5c5c33f0811 0x15143bb4aa5954a 0xf6c0c580a4971b 0x2e46031813c971f))))) (q (q (q (q (w 0x1dda5c9c59f0aa9 0x289c3b64b958b3e 0x1ddc5ca85551702 0x2e045b0876c972f) (w 0x1ddc2aa8b9704ea 0x1cb43b44b95972a 0x2e343ab8111172a 0x1cb459587608e5b)) (q (w 0x178433581370172 0x64c088828d0c42 0x1db415286e9032a 0x2e343ab85551702) (w 0x2e062a187648e5b 0x76c156472d8e5a 0x1cb63968776855b 0x1dda1f3c60507cd))) (q (q (w 0x1922396c72d0b3a 0x65e0cb819507ba 0x1db44a082791655 0x1d842a0877109c6) (w 0x1cb43bd8557032e 0xa3430e82a30e9e 0x1d9415286e90222 0x2e343ab8a250a86)) (q (w 0x1dfa0cbc1950326 0x25e20cbc1970a7e 0x14fc3bf855708ee 0x2e343ab81950326) (w 0x65c3b485430eca 0x21f20cbc72d0ef6 0x65c3bb46e98866 0x1d4c47882ec832f)))) (q (q (q (w 0x14642cc42ed832e 0x1d5c4bb877e8a33 0x18743bb85450a7e 0x65c3a9819305da) (w 0x51e03f814685db 0xc8c19f83bf06b1 0xfb447584770fb2 0x15f422e84250ed2)) (q (w 0x9b406982bb0e1a 0x23c4456868104e2 0x1dfc4bb861d0c42 0x6440ca81930a7e) (w 0xf740cb87530eee 0x1ddc5c382ed0ef6 0xbb43bd87770b3a 0x1cb622e857c8b33))) (q (q (w 0xb1c2be84630e19 0x1874478826d0576 0x14fc3ab877f1266 0x6440ca81930a8a) (w 0x16643b081970ea6 0x1dec2ce82ed0ef6 0x16fc349419185da 0x656231857c8327)) (q (w 0xc3a0cbc3b30981 0xe0422242ed85f6 0x6460c88776888b 0x29ec1d1853512c1) (w 0x1a4e47d83ee8b33 0x2e02386c92d1605 0x1b0c2b541918322 0xf44299474f8aae)))))) (q (q (q (q (q (w 0xf6c25f47538a0a 0xf5c04147578316 0x6443bb47618312 0x1d961c98b1e8323) (w 0xfca3b4c0f315e1 0x13a459743f38b26 0x1dc6152889e8edb 0x2b323bbc015147d)) (q (w 0xddc511477b887a 0x1dfe23b896a86ef 0x2a323ecc5a11669 0xb41c7487d887a) (w 0x1f436f492d86be 0x1bc3f3496b8f32 0x10c41b549798f32 0x118c4764a23884e))) (q (q (w 0x2a360d38270947f 0x23b231bc1910c6d 0x217452f4acd88a2 0xf5c2604a5f90be) (w 0x4dc438885295e3 0x15ac4cb8a1290e3 0x2a0a4cbc5370a76 0xa845764a139046)) (q (w 0x4ec054863e9507 0x101231fc191027a 0x1c07f4b1f820e 0xd044aa40ff801e) (w 0x6444298403020e 0x180433b848e92ab 0x77e07d81de891f 0x18dc1b5842d07d9)))) (q (q (q (w 0xfb233bc1910b6a 0x219c456843d12e2 0x169c2e980d692e3 0x37c0a540d78322) (w 0x2bf444f4b2f824e 0x11e44074afd81e6 0x11dc3a64b3588fa 0x1c9a59acb350e7a)) (q (w 0x65c25e4b818876 0x45c08f80d6832f 0x144c18640d78222 0x48a289c2f504be) (w 0x48e1458289007e 0x2e1e0228049081d 0x2e3617f811d051d 0x1012038c33500e1))) (q (q (w 0xd125cac10b0902 0x42c09d46458c8a 0x12ac1c084a6972f 0x5560c881549733) (w 0x68250ac1911429 0x6442d341a18322 0x160c880048b4f 0xf7a2d5c1910b55)) (q (w 0x6442da43df8322 0x16b60c885ac8b6b 0x181a2d9c1910b65 0x64430446078322) (w 0x180e0c886028c13 0x29ca2e7c1910b9d 0x64453b4a738322 0x238e0c888e294ef))))) (q (q (q (q (w 0x2a42134c19104d1 0x6440fd4a918322 0x36e0c880da83f7 0x2b823e8c1910fa1) (w 0x64430c4ae18322 0x98e0c882628c33 0x2d425bcc19116f1 0x16743fe41918322)) (q (w 0x2e6e2ce8b4496a3 0x2e7606e80e90fcd 0xbec23e89b11311 0x2e865cc836a973f) (w 0x2e8e22286050ce9 0x5fc0c0803b0b69 0x5a60678169017e 0x5740bf803b0301))) (q (q (w 0x5a422280c30322 0xdac2e885ed0ce6 0x129c2558b99074e 0x1a0431485f109d6) (w 0x16cc303403b8c62 0x194c12788e282d3 0xc3c3f0803a888b 0x1f542c4855f173e)) (q (w 0x11f417d858b109e 0x174606689888077 0xec339caa10d9d 0x864296403b85f6) (w 0x169c2e14b9f8442 0x16cc2fc4ba580ce 0x14fc3e645f98356 0x11bc2138aca974f)))) (q (q (q (w 0x14fc2a088329753 0x2eb608888709757 0x5c00680130d3d 0xf3c2944baf902e) (w 0x16d41b54bb18a0a 0x2a402083a31767 0x214c2518021064a 0x1a041f783ed0806)) (q (w 0x1b2c36688ad0cd2 0x2ed623b83dd0d92 0xc3c18982eb1521 0x2ee627f8532976f) (w 0x9b4137801f0bf1 0x4862d581208bf3 0xb925ddc10b10e1 0x192a172c1fd040a))) (q (q (w 0xa2a5dec47508de 0x2cb25dfc2f316b6 0x3c41ff4b2d858e 0x4441454bc1866a) (w 0x18e41a24bc384be 0x2cc0a843458c96 0x7144b24639829e 0x26be0e289ae978b)) (q (w 0x161c42784831429 0x2f2619183f4978f 0x27d257ec88b15f9 0x16d43224bcb81e6) (w 0x20ec59987248c8b 0xa3429d8b0c8e4b 0x134459b84ce9667 0x2f3608b8404966f))))))))) (q (q (q (q (q (q (q (q (w 0x20da50bc04d142d 0x8406b4bcf8a82 0x2d41904bd187da 0x444554402d805a) (w 0x2c7420440b588ee 0xb243924aa988ee 0x1c9627882bb058e 0x6a25e9c04f06a9)) (q (w 0x14fc41b41a9803e 0xaf4162860897ab 0x2f662d1881697af 0x15542a18809016a) (w 0x2b825eec24717b7 0x71c42f88f1151a 0x18ac15e82c5020a 0x174443188cd0c52))) (q (q (w 0x91c3f184e70622 0x33412f8bcf105a 0xa8c26887af1046 0x17462788bdd03ca) (w 0x1c9428981090e8d 0x208e3e382470f5e 0x1fe441182a317b5 0x15143e382f50ba2)) (q (w 0x20dc5ea883f048e 0x15d40bb82e68ba3 0x223c0f3815104fe 0x82c101877101e6) (w 0x2de2105c2a70aaa 0x139c2ab8a01090a 0x20ea273c25f0fc6 0x23c443384e70b3a)))) (q (q (q (w 0x18ac08b811f10fe 0x1c9418685130c52 0x1f1c17a820b0f5e 0x91c2a185451012) (w 0x1552105c2a70aaa 0x144e15384e78b3a 0x1434392c1910ed9 0x9bc2b48a3d0392)) (q (w 0x219c4b28587118a 0x18ac42f887f11e2 0xbd412f830d0c52 0xb9a3b6c2c90aae) (w 0x1f8e13e828101d6 0x167441d89ff0e8d 0x15143e385431012 0xa9c2aa820b0ff2))) (q (q (w 0x20fc41b85d10e06 0x15143e3420b97aa 0x1c0c03d83608ba3 0x202447580b5067e) (w 0x168c2938543102e 0x1702411c2470aaa 0xefc1ed881708ee 0x150c2a988090a52)) (q (w 0x2b022a9c4f109e6 0x154c41145c1869e 0x1e5c5e7882d038a 0x1744103820304ba) (w 0xf6429442038416 0x80e1018836840f 0x20fa105c5ab0bad 0x1d1a101c20317aa))))) (q (q (q (q (w 0x24945e145538076 0x13cc101852a8baf 0x3cc13f474789e2 0x21e437a858a8f2f) (w 0x11dc08882f5163a 0x208e2ce8746902f 0xfec36684251171 0x151407987c71402)) (q (w 0x208c29683bf1076 0x11dc27884f30406 0x14fc41f85431012 0x21fc50085d09173) (w 0x1fe421984a30cf6 0x14b41df883b1172 0x13c427982031046 0x20fc2a1880908ee))) (q (q (w 0xb242a942038a7e 0x14fc41f88231076 0x1d1c5ec82030f5e 0x21e426e89508407) (w 0x205c23b8b1d1552 0x2f64278c11105ea 0x150c41687c71012 0x20fc2ab85410a8a)) (q (w 0x208c41d87470a7e 0x2852101c2030e06 0xf741f644f38852 0x174606683e08aa7) (w 0xfe41fe80ed08d1 0x1d1e45983128e07 0x21dc37ac8790de9 0xbd408887af9402)))) (q (q (q (w 0x2f14455826c8f8f 0x68c13647f984be 0x41608281369013 0x1a62411c2650511) (w 0xf5c25d46998b9e 0x41c08785b4905b 0xe401b8b329077 0xbbc30340398222)) (q (w 0xf744b8483f85f2 0x47443c86ba9167 0x10dc55848b988f2 0x233608f85ac918b) (w 0x77618681dd12c9 0x48e09180050bb1 0x17660f083c111c5 0x20da475c0d50b59))) (q (q (w 0xb3c51842038406 0x24662d08918906f 0x181630286750885 0x4ea492cb7d0805) (w 0x15a202dc10f00b6 0xc941f649ff89f2 0x2aa641d8a229463 0x4e41d5801d12bd)) (q (w 0xe1c4298b0b080e 0x2ac61ee83ef07e2 0x9ca585c0cd0e65 0x27fa599c2c5034a) (w 0x168446949ff859a 0x2df61ea835896f3 0x19425e7ca910615 0xa5c4804bd580da)))))) (q (q (q (q (q (w 0x13b43534bd981d6 0x157c17e4bdb89de 0xeb42ae836a85fb 0x16221d6c58b0b12) (w 0xcaa2aec55f055e 0xe1c22186750c76 0x110e0c388d28657 0x18ee21e842d0c95)) (q (w 0x19d6408845d0e41 0x1a9a26ac4ff09a9 0x18da2b0c6030ac2 0xe1e1f783f1070e) (w 0x110a047c233011d 0x20fc187423388ba 0x2c608b80b08c6f 0x1faa353c1290ca1))) (q (q (w 0x80c10647eb822e 0x24e1018092841b 0x259a48fc203123d 0x80c16e49678406) (w 0x262e101898a85bb 0x324acc20312b1 0x80c009400d8406 0x5e10180168027)) (q (w 0x2b4a38cc2030e31 0x80c5454ad38406 0x80e101890c9517 0x24363f080a90241) (w 0x19c25eec2f10c0d 0x19425efc00d002e 0xf1c33f4be1802e 0x4c33c43c7879a)))) (q (q (q (w 0x12e21e6c00d002e 0x2f8e1ea87b70eca 0x189a5f2c1990501 0x1bc25f3c00d002e) (w 0x1b9a5f4c79f019a 0x14dc1364b0b9616 0x340098be097d7 0x17e4107830c97c3)) (q (w 0xb3c3884bed84da 0x1bec06687a897df 0x2fae5f5856a8f53 0x1d325f8c07f1481) (w 0x34c3774bf38d76 0x2fca4cac9950dca 0x6143694bf384be 0x96c0f94bf58e16))) (q (q (w 0x2fe6085813697ef 0x2fee12a82590419 0x8fc4ac4bfd83de 0x2ec42bd853317ff) (w 0x14ba5d8c505079e 0xb644ac8bfb0a36 0x14142bc857b0722 0x284650886f09803)) (q (w 0xd7220dc5590835 0x1a9c3e54c0380de 0xb140d2826c8d4f 0x301e31d83ec980b) (w 0x1b460c3818b0da1 0x2f9a604c20f0625 0x4c5ef4be78026 0x20ec1d1836a97bf))))) (q (q (q (q (w 0x32c25589171732 0x72a41dc31908ee 0x122439841cb8462 0x2f406585b4922f) (w 0x3036536830c9817 0x72e4b281cb0b15 0x303e39380c70e09 0x1d22608c32306b9)) (q (w 0x305640c8c1388f2 0x305e39580c70e11 0x1c2e37380c70e15 0x1a04429883b0805) (w 0x28ea41dc3dd0cd6 0x12243a44a3b8216 0x26fc21a88ae9833 0x256415a48af87ba))) (q (q (w 0x167c39642b584fe 0x2fde03e8bf68e5b 0x1264249845b0d5d 0xfc44dc886e9837) (w 0x2be43a449b987ba 0x307e5908748983b 0x1812610c5a115e1 0x14742974c23864a)) (q (w 0x1c1460789c28a5f 0x11dc58e8852984b 0x10d44768726984f 0x19ac55848ed884a) (w 0x187431088ad0bc2 0x30a608e87489563 0x30a421983dd1839 0xed41b8849c983b)))) (q (q (q (w 0x2fc41ea84b9067a 0xcf2615c5a10fd2 0x30ae3f48c2b08b2 0x16543f48c010679) (w 0x8e44ac8b0e985b 0x6c403f81f103ea 0x2a0e16e8a82961f 0xb7607582dd0509)) (q (w 0x2a12617c61d0515 0x31c4dc4a858222 0xd2c1e48c029373 0x30c617c884e9807) (w 0x16d454286210fdd 0xbd4442873e9867 0x30de1a089e6986b 0x5a61cc111184d))) (q (q (w 0x1cca61dc44b08b6 0x30e43cf4c3d93d6 0x30cc0218980987f 0xdac3028a0b150a) (w 0x444192832707d6 0xe601c81388087 0x181617a88850e91 0x741f849818f92)) (q (w 0x186c09d41398272 0x282e08587488c37 0xa2619c1b116c1 0x9545154c418012) (w 0x12643574c438a36 0x25645134c458926 0x14c2621cc43188f 0x2a0c1a6851b04aa))))))) (q (q (q (q (q (q (w 0x163a541c779159a 0x2fec28d81f30482 0xa8413f82d912b2 0xdac04385b48483) (w 0x55c1d483250ca6 0x5fc0c183ed094a 0xbcc2fa88ad0cf6 0x1d24336866710ba)) (q (w 0x344120846d10a6 0xc1ee80b90182 0x1fc4768779050e 0x21c6098894810f) (w 0x21e393882511da 0x25cc1a6897906c5 0x55e0ed8acd109a 0x3032252c1a711fd))) (q (q (w 0x2ccc0d3826305f2 0x1b2433185bf04e6 0x30361f883e10c56 0x221617a88850e95) (w 0xd7c1b183b106a9 0x27dc0c3872a8763 0x9ba4fbc0b901a6 0x16fc5f64c4990f2)) (q (w 0x1dac3a64c4b8c66 0x313e51d8734989b 0x2cb2628c0d3115d 0x97c4bd88fb91f6) (w 0x314e11c819a92f7 0x2e1262acb210dcd 0x315e23c8b8585e6 0x316621e842d11c5)))) (q (q (q (w 0x291234cc69909f9 0x1d2247dc25f11f6 0x22045014a458ed6 0x24942514c5b947a) (w 0x24961e785328947 0x289262ec4930d5d 0x11b443c4c5f854e 0x23c442e84b904de)) (q (w 0x270c2ee85db084a 0x23c45964c61826e 0x275e08889d698c7 0x2eca431c2f310c5) (w 0x210a632c3430682 0x315c3a446058c0a 0x318e631861c98af 0x162c1d4823714ed))) (q (q (w 0x19ac2fa86cd0306 0x2be442983810cda 0x1f7c23b83dd0efe 0xc8c4504a7785f6) (w 0xd3460848a1867e 0x3046212845107da 0x185419f867d115a 0xaec2bf8425094e)) (q (w 0x1fc1ee87490076 0x314439384ff08ee 0x8c1f84c679032 0x23c44568271070e) (w 0x11e45c186ba870f 0x1aee35d87489707 0x1f225c1c11d1705 0x17942fb4c6998ae))))) (q (q (q (q (w 0xaf40d5842702b6 0x408b85b1058a 0xe1c137827107de 0x25ec12f88f1115a) (w 0x308c1f7400187ba 0x23c44568b2d07e2 0xfbc011832a82b7 0x22b4596827107e2)) (q (w 0xf74145861d11e2 0xc9c252402384be 0xcae36388528357 0x128c26181c70ac1) (w 0x217433e8289180a 0x196445686230b7e 0x72a251c25f0cc6 0x21fc4ea858b09ba))) (q (q (w 0x315c47941cb90ba 0x25dc2fd81ca894b 0x19640d386230b56 0xf741f888ff0cc6) (w 0x309c08b811f05ea 0x128e25183ee8397 0xfc41f783271551 0x2aa425344dd87ba)) (q (w 0x22b42df867d151a 0x137606684dd0cc6 0x30ba2b0c24b1469 0x121423f82f502b6) (w 0x12f20adc25f07ba 0x1aba2d8c45d030e 0x1f222f2c44908b2 0xd0c4e045fb9852)))) (q (q (q (w 0x287c40c46c78392 0x16c62d8872691ff 0x25ee01d82c514ed 0x17c40c049c18e92) (w 0x7842f8c15d0c52 0x16b430385e70112 0xb1415e87df0b66 0x1d2401d82fb0236)) (q (w 0x1c9c3f281850dbe 0x354061884318a2 0x27561758bdc8113 0x8e23f82f50045) (w 0x1c5a044c089028d 0x51e16d896717f6 0x2eea38bc4ff144e 0x10945654a1f8912))) (q (q (w 0x2aa60668bac94ef 0x2eb608888630e91 0x1d32011c15b0045 0x2d143e1415b9706) (w 0x2d843a9833c97bb 0x2b0c1ac81e903d6 0x1cd2611c3d51482 0x224c3784c29943e)) (q (w 0x288c251836a985f 0x16d42d683250c82 0xf740d581cb0b56 0x45c08f82f508ee) (w 0x2ed41d644a3984e 0x259e4b3857c8c83 0x1d32511c2a70dcd 0x2d825dac11110c6)))))) (q (q (q (q (q (w 0x264c2024c578332 0x1b1e08f86c69327 0x1f0a47ec8fd07dd 0x2352635c5410a8a) (w 0x187455888f10346 0x122417f832a91ab 0x97c46a828c8657 0x138246ac0cd0222)) (q (w 0x145c29844e18a2e 0xd3428b852898db 0x1a4c5464c6f8d5e 0x474195469381aa) (w 0x47c0e189928657 0x31c612f832a9327 0x19141b283670c81 0x134a0c8c0d50322))) (q (q (w 0x242a19bc337036a 0x5ac058436780fe 0x34c1f7838704de 0x2c6456825f07ba) (w 0x23520b5cc710e91 0xf545dc4387838a 0x13861a484e08c83 0x16fc1f084c704e5)) (q (w 0x7ca1f0c66d0cce 0xf246364645839a 0x242e1d6896091ab 0x16062c0845118dd) (w 0x145c35784510af9 0x296c331451791ee 0x8e412e807b1822 0x14c42708349048e)))) (q (q (q (w 0x15f4228834d0d5e 0x160447b85070a2e 0xf74628872711ee 0xcfc4be853284bb) (w 0xf844678403048e 0x122417d80d3058e 0xf5411987490e4e 0x1c140d1825d1032)) (q (w 0xf741f485410f62 0x145e2a3884284bb 0x1d2212ec25d0a82 0x42c4e14581943e) (w 0x3342be8749084a 0xf7412e85410f62 0x7042ae860684bb 0x1b344bb826d180a))) (q (q (w 0x19b433586230b7e 0x16cc47e819112c2 0x264c17a81a30d26 0x45c1ee825f08ee) (w 0x15044124191984e 0x1d2212ec25d0d27 0x9cc30b85e117f2 0x1d224c9c1a3019a)) (q (w 0x2ee615d8a5b8076 0x1b7c04a807b171d 0x233c123825111aa 0x1c9c17282fb01a6) (w 0x206411983510e92 0x296c38287b10576 0x68c4c985471086 0x1a4c15d85410f62))))) (q (q (q (q (w 0x8dc2f8425d84ba 0x181c2f48ad9129e 0x46c2d980051522 0x25ec16282bd0fbe) (w 0x314423b82fb0076 0x163a480c301aa 0x184442e887f1215 0xf740d582710b6a)) (q (w 0xbd43ba811704be 0x5ac3e4411b88ee 0x1ec42c988430a9e 0x20ca0b5c25d0b3a) (w 0x14fc41481ab89c6 0x2b2a138c16b04bb 0x138c37e4351819a 0x138c37f45e98dfe))) (q (q (w 0x97c27187c28be3 0x1f0a349c1a311fa 0x138c001882b0322 0xcfc1e4897c8323) (w 0x1f042288b6b1426 0x10940c8881f0e42 0xfa42bd857d0a0a 0x1c8a0c8cc510b3a)) (q (w 0x34c27188130e5a 0x16742be84250d26 0x2cb44558bc48d27 0x19d43bac25f05ea) (w 0x15f4349881f0f82 0x5ac1ee85450322 0x1eb20c8c2710b3a 0x644138c7ab09c6)))) (q (q (q (w 0x1474294419182d6 0x138c01d87428ceb 0xaec01d87410576 0x1f0c63887428d27) (w 0x23c405847ab89c6 0x8cc30e86210e42 0xbd437e86c7178a 0x1f04408838704be)) (q (w 0x1a4c3d5881f1042 0xf742a2800304ba 0x2c60c8859d02d6 0xc3c0c8c9051361) (w 0xe1e17a893904bb 0x2c60b580b104e1 0x2094138c4e3105d 0x289a058c16b0162))) (q (q (w 0x5ae2ce84ff1682 0x2ee451346938162 0x1eae3d8854b1086 0x190459b821909a1) (w 0x1a4c3d584ff1032 0xb8c59b42198162 0x2912171c4ff144e 0xb8c39380d3058e)) (q (w 0x1ec405882190f92 0x11442bf42198d26 0x168453b881885c7 0xf745dc84ff0afe) (w 0x20642c9884308ee 0x20d400287b10b42 0x20642c988430fca 0x1a4c10c87b10b42)))))))) (q (q (q (q (q (q (q (w 0x26ec42440058162 0x3341ee84dd04de 0x1e1463887308163 0x1e0c29f85450f3a) (w 0x2322002c0050f32 0x1dac398421988ba 0xd94263811a89bb 0xd961ee8aca8237)) (q (w 0x1012263c07b0da5 0x21fc53a469392da 0x1eae5b885da8f07 0x5f23d6cc5d0979) (w 0x6444c4417d81d2 0x207e2c087048323 0x8ca3a9c5a10ea5 0x168c58442338b42))) (q (q (w 0x19062d086409043 0x2e5218dc31b07bd 0xa845e543df87c6 0x4863f081209057) (w 0x2c3a464c5931801 0x10fc4cb48cf8542 0xc5e18b895e91fb 0x31921a2c3190689)) (q (w 0x424431490b8632 0x1f6632087d890c7 0xad24afc3e31751 0x1fc5f142b597ca) (w 0xc6618c83ac92db 0x19da1d6c5a11845 0xb844b9431b8636 0x25f61518a248cef)))) (q (q (q (w 0x255218cca750631 0x4444e1495587ba 0x265e27188289327 0x284e191833f06b1) (w 0x2bd2522c9a70aa9 0x15ea53ac9c3084a 0x19041ea852917fe 0x158c4d38a74961f)) (q (w 0x29d64cb83dd0222 0x1d32576c2e115d9 0x1cac21a8b379642 0x15542cf881d15da) (w 0xf7453a8709054a 0x14fc419879d0f9a 0x29d600285410a8a 0x237a576c59f0e7d))) (q (q (w 0xf74170859d14ee 0x237e23b84e30f82 0x237c38a84351595 0x11dc2a087c307ba) (w 0x30a4498855491bf 0x9ac46f87bf0b3e 0xa3c542862091bf 0x44417a8743038a)) (q (w 0x237e46f8541143e 0x15042ce88910bd1 0x1453a854511be 0x17a6002859d16d2) (w 0x224246fc5450f09 0x27ac39849318b3a 0x17a653a85e911be 0x1f3253ac9eb0dcd))))) (q (q (q (q (w 0x2a1629f8a778a8a 0x2d0629f8bb50f69 0x2d045b4c53f0e11 0x2e3e54285e9054e) (w 0x97c5c9815b1039 0x2a145c7853f0f6a 0x14dc1938c0c82b7 0x257c1f080b112aa)) (q (w 0x43c1ee83510862 0x1f02058c47710e2 0x15f415d80b115ea 0x10942ce854117ba) (w 0xc1ee847706a2 0x30a437840b18f8a 0x2c21a8c2a7053a 0x2c650f873f1736))) (q (q (w 0x2e4c0588b9b0f3d 0x167461740b186a2 0x56c2f480b11736 0x13bc276864c8163) (w 0x2aa45e180230c46 0xc17a83dd04be 0x1ccc0888c27050e 0x72a011c563143e)) (q (w 0xa1c00184a30236 0x46e613811f08ee 0x25944b084d90dfd 0x430e86670a82) (w 0x76c1ee87010236 0xcac143800305ea 0x144c613811f04be 0x97c1958a228003)))) (q (q (q (w 0x46c57685548237 0x8c12f832b0002 0x62f4815b0162 0x8c00085130ddd) (w 0x62f4815b0162 0x4011c59d1151 0xa7437840018bd2 0x160442140b1854e)) (q (w 0x207a08dc0010e0a 0x152c421415b8002 0x2eb43e4815b0397 0x56e00087b10e0a) (w 0xfc44b083271215 0x1b2436588ad0cd2 0x153c4178a150b16 0x20d43f2897b022a))) (q (q (w 0xaf4162895f05f6 0xf7456584310076 0x1ec440c88430912 0x45600087c90e92) (w 0xf745f888a10fd1 0x140ad811506a3 0x43a488430912 0x14633815a822b)) (q (w 0x210c6388115104a 0x45600087b10e92 0x140ad848906a1 0x45400087491086) (w 0xf862a587c8822b 0x11e45c281150002 0x43d887491032 0xb1c23685b08947)))))) (q (q (q (q (q (w 0x16541f0876b170a 0x56c3a481150946 0x1c9a08ac0010f62 0x210c08a8bd9115e) (w 0x1f2440c811b0002 0x1b41b0415b8002 0x3bc20187e7067e 0x19641b4885d01be)) (q (w 0xf7444a83ef0202 0x100c50983f08947 0x18a4315885d115a 0xaec36f82510616) (w 0x10945bc857d0316 0x168408a83dd0946 0xd44000879907aa 0xa5c3a4848905f6))) (q (q (w 0x1f2442184c50236 0x46e0ad81150002 0x13fc294823f188d 0xf5408d88250c82) (w 0x168408a80010ef2 0x4302411b82b6 0x23b444a411b8236 0x152c3e4811d0b26)) (q (w 0x56e00081150236 0x22c445684251791 0x246c412861d0fba 0x151c41781c509c6) (w 0x46c2a587c90e92 0x152c2fd43f18002 0x1c141a888188947 0x1e643a48bbb02b6)))) (q (q (q (w 0x9020adc00107e2 0x164c621807f12da 0x309402189b88483 0x1c9c41282410e0a) (w 0x11e440c89191886 0x1d24240848705e6 0x158c251815b08da 0x164c3bc87e507ba)) (q (w 0x45408d854b0f92 0x441a83f10f32 0x10e49385da8003 0x4566168c410fd1) (w 0xcfc18586650815 0xbc36f835b04a2 0x286414082bb0316 0x1e6403a80ef0f72))) (q (q (w 0x8e40ea411b852e 0x17920adc4e111aa 0x1d5c61080a50776 0x94436f807b0316) (w 0x2961ea85a1048e 0x2bba0eac1970f59 0x23fc0ea85e50932 0x9c20eac8190b2a)) (q (w 0x64418742418a8e 0x1fa46208c2a8323 0xa84467811486a3 0x1c0ad800c822b) (w 0x35e06b8c2682b7 0x32c001867f17be 0x35c39543f1818e 0x31c06580030e2a))))) (q (q (q (q (w 0x1bc453a870881af 0x9c017836289c3 0x15ec14185070372 0x2b341f883c9144e) (w 0xb8405c859d14fe 0x9e270826b01ae 0x1efa06bc0630c35 0x1514013881d186a)) (q (w 0x12013c001000a 0x7ea013c0271262 0xc3c124824d0aba 0x18c43668a570622) (w 0x1c1406680c71076 0x1e6441a80010ac6 0xbf45e743f188ee 0x10409085b305f6))) (q (q (w 0x185444d863310fe 0x10d415d86850cf6 0x9fc06880c1137e 0xa1c14b8bd90e4e) (w 0x20d400080b907ba 0x260409984770fca 0x206442183f1000a 0xd72013c0270f32)) (q (w 0x4444a942fd80aa 0xfc629f802686bb 0x9c2270c3dd15f1 0x2b3414181b902b6) (w 0x2e42c98a8711ee 0xb843cc88250002 0xfc4013854b000a 0x1c9c21a8c1e82b7)))) (q (q (q (w 0xf742a587c902b6 0x163a0adc3f1004e 0x8ec1a68271883a 0x157628d852b0a52) (w 0x14ac233823b04e1 0xfcc57a84ff1762 0x164c51389590a36 0x2bd42ae89588477)) (q (w 0x1de42c984ff144e 0xfc4013800502b6 0x56c29f881882b7 0x1a4c5c64027804e) (w 0x28420adc489023a 0x26da138cb390a8a 0x187c14743f1837e 0x305c4f5870a87e7))) (q (q (w 0x9c00082711672 0x9c2cf8891000a 0x9a138c53f000a 0x1e62233c0051232) (w 0x14ae13888250482 0xda40dc81010235 0x46e14b82811356 0x18cc30182cb0615)) (q (w 0x70c0e0866d0b5a 0x4740ad8265080a 0xbec08d87c90656 0xf5405287490912) (w 0x20d401380b907ba 0x303c00287990fca 0x119c39380c101a2 0x9c429588430002))))))) (q (q (q (q (q (q (w 0x46e085894a814b 0x1de4587415b8e92 0x9c4052802709fe 0x1601385a1000a) (w 0xbd428782f715b9 0x2960668c3e804f 0x1ed2090c3430241 0x1052052c0cd014a)) (q (w 0x170c0ae8067012e 0xdc2d685a70bce 0x2e5c48d8ad702fe 0x176c33d86230bea) (w 0x10145b882650cda 0x2d145f482f31706 0x59c0ed83dd0b22 0x32c3d48479132a))) (q (q (w 0x1e84585810b017a 0x19e00080cd000a 0x1bbc5c28b9b17d1 0x1ea45858479000a) (w 0x2e6c05240978002 0x25c00287a900ce 0x30f45a040678002 0x40668b4517d2)) (q (w 0x25e033859f000a 0x14fc3848c711615 0x167c5a28be90dde 0x25c0008067000a) (w 0x1401180050a26 0x206425280048047 0x43d880cd0e0a 0x152c63440678046)))) (q (q (q (w 0x22204bc0231032 0x1c1441a80b90202 0x20644218477019a 0x1f9404b88431382) (w 0x1ec440c8835000a 0x19e03380230002 0x2a9c28c81e50505 0xb844218a890b26)) (q (w 0x1c1460787c91872 0x405c88a3052a 0x8c40c800503b6 0x213419e408980ce) (w 0xfa460782e102ae 0x25e3bc88c90b26 0x1f2404b8a83010d 0x206425185930a96))) (q (q (w 0x8c41a80890e1e 0x405c800500ce 0x2e44808c0e810f 0x191204bc0230002) (w 0x24fc16c895917f6 0x16d41928318814b 0x22b443f811f07da 0x19f433d86151136)) (q (w 0x34406089bf086a 0x1f2417a89010e4e 0x11dc04b807f014a 0x1c3c41280871086) (w 0x405c83dd0112 0x206400287790fca 0x1812033c0670046 0x1c9c0c3849f03aa))))) (q (q (q (q (w 0x14479806701a6 0x8c00080cd0e0a 0x1c9c382818713ea 0x2e43d880d3019a) (w 0x19c01180050002 0xb8410c8604810f 0x228c14a8c0f0f92 0x8c00281db0002)) (q (w 0x2402044c08700ce 0x22404380010172 0x29408a8350812f 0x1004619877900fe) (w 0x19c00280b907d2 0x25c6078089010e 0x14a2000c0010046 0x289c1ea89590a36))) (q (q (w 0x1627f85930476 0x632011c9590af9 0xb1c52d406780fa 0x153c2a087c8810f) (w 0x41c43981368113 0x69c131409787ca 0x2f9a052cb3304e6 0x23ba060c44d08be)) (q (w 0x212c09b410781ca 0x11e408584ab022b 0x5fe111857882af 0x2bda0cac1950dc9) (w 0x1aba0e1c9f10912 0x64210cc44d08be 0x117438d422385f6 0xb2c303423b88aa)))) (q (q (q (w 0xf5c1b14263857e 0xbde437808884e3 0xc661628c0904e5 0x176c42f825f0d75) (w 0x2262a0808905ee 0x1ec217bc2f30bad 0x22638280890a82 0x65615d82c70329)) (q (w 0x259a044c5410111 0x5c18f432b88c6 0xcec19c837b0026 0x31447787268673) (w 0x43fd80890172 0x70c3a440898f62 0xd460888b7e8677 0x78a044c5410111))) (q (q (w 0x187c490419f833e 0xbd45b28b1d082b 0x97c537446788ee 0x12961f184048947) (w 0x174c06c447f88fe 0x2f3206cc7e10b4e 0x224382452b87ca 0x24341f284048abb)) (q (w 0x15042ae457981b2 0x16061638bbe8abb 0x163e2d0845511a5 0x1a8a2c8c2c715d5) (w 0xc40d045958c12 0x169e45b88088343 0xfe22d8c25f1011 0x10c09b45c3889a)))))) (q (q (q (q (q (w 0x10e088825f038a 0x174e09b89a91621 0x4442f3c0c511f1 0x217462445e984be) (w 0x4dc2ee85db11e2 0x10e06280428bf7 0x181642f885d1171 0x2ae13380ab16bd)) (q (w 0x179a30dc0c50bf5 0x28a2f3c25f058e 0x1a612b80690122 0x2eba048c1110ba5) (w 0x2c4212bc44d08be 0x2cc07e45d3818a 0x19365028bc28c8b 0x2fe2332c46d0bf5))) (q (q (w 0x2eda333c2f30f56 0x924188469384c6 0x1a4e34982f10d47 0x47443b86f51241) (w 0x19ec3a846bb85fe 0x1a8a37ac6050ddf 0xce426746a385f2 0x14ac06c433989fe)) (q (w 0x1c2e03d835a8a57 0x21fc42e85990955 0xb2c12683128b33 0xc06180858a8f43) (w 0x23323d4c01f01b1 0xdc2d647ab822e 0x32405d85b48f5b 0x17e610785f88f73)))) (q (q (q (w 0x217452f84d90811 0x1fa60cc89408fbb 0x20261b1804906b1 0x180c2d987ab15bd) (w 0x3240fc2eb13aa 0x1022425c3c9079e 0x2c7a204c10f0686 0x62441643e587ca)) (q (w 0x8241028022905b 0x21c616388b490df 0x119a349c5b30d25 0x173c30548738222) (w 0x15d41fd460b84a6 0x225607982a504fe 0x4442788b1d15ed 0xbd43c244f188ee))) (q (q (w 0x122435d48a18f3a 0x1aa635487c89147 0x20d2457c2c91319 0x2792458c8070a86) (w 0xbec45748819102 0x1e0e3c186b6915f 0xfba45ac2fb0b15 0x10bc06c48b7928e)) (q (w 0x1f842d6864b0c76 0x22e62d1881a81b3 0x206c3fe86ab104d 0x58e10481629193) (w 0x2d92466c4491645 0x233e3e4825f18c6 0x23563a688470f99 0x1d8a0b1c01502c5))))) (q (q (q (q (w 0x2a2c5be4763892a 0x4c00b800d063e 0x2a4c0008ad091db 0x233624888cc91e7) (w 0x12b41c282cf02e1 0x17742f185ef0d0a 0xfd20b8c439026e 0x178c065813d003a)) (q (w 0xe1633e88ad0d0a 0x4da1fac2d30ba5 0x16d400dc13b0036 0x18b442f85df0fde) (w 0x26425545b58c52 0x2dc42ed867b0276 0x1eb409d45d38222 0x178c3f7828f0036))) (q (q (w 0xdac46286850c46 0x180c30485d308ea 0xc4416682c10496 0x174e0888b05061e) (w 0x4ec46280371765 0x1fbc14784750036 0x217c5b885df0d02 0x174c314862d0c62)) (q (w 0x29ca01bc111160a 0x2b9409b813d006a 0x131e2638150806b 0xdaa295c52b0af1) (w 0x92c32945798852 0x1ef400087ba8ba7 0xb3c20c827e8bbf 0xea3d6c26b0576)))) (q (q (q (w 0xb2401d48ff858e 0x193612f864c9203 0xbd412f81a313dd 0x6640ff87e2921b) (w 0x138c32141ff8412 0x1cba321c6270413 0xbd43fc47e385e6 0x151433847f98346)) (q (w 0x4400580151233 0x189c486877c9243 0x542aa83670b3a 0x189a1b3c0110016) (w 0x541b382a709c6 0x1da21b3c0110016 0xa9414081ff0002 0x150c3b381990022))) (q (q (w 0x1e041b3892083ff 0x2c00881ff0d4a 0x1de21b3c53f002a 0x1de41b387730a82) (w 0x2f140e48bec86cf 0x188c2df89770fd6 0x97c2b486c30c66 0x1e0449082f50aae)) (q (w 0xb242a086790a7e 0x134427a84ff0efa 0x1d740cc83670ede 0x7fc35285430ece) (w 0x5400580110ef2 0x12321b3c6eb03ff 0x66426a448d9132 0x189e22d8b6e89ab)))))))))) (q (q (q (q (q (w 0x97c06180d50245 0x1a9606188ea8247 0xa0a375c4531439 0x19c200cc7550032) (w 0x26ec586475589e2 0x1da63f183108ebb 0xaec16482cf0031 0x175200cc1990022)) (q (w 0x111c1bd419988ae 0x97c5a4476f88a6 0x2f406585b28fc7 0x23ae22b83f89133) (w 0x10dc214847511c5 0x101e29a8406921b 0x248654889d50621 0x19ba493c0f107f9))) (q (q (w 0x19ba498c0df01de 0x216a49fc1250252 0x265a3aec3dd0eba 0xaa40ef89479656) (w 0x1e042d185550a8a 0xd241a588330f3a 0x252e22384530cfe 0x16fc4a9c86717d5)) (q (w 0x254a4aac6850cfa 0xbac486495391e2 0xc3c25684ab0452 0x10cc422490d8626) (w 0x225644a889092bf 0x2bfc4b0c02f07f9 0x66a4b3cb2b054a 0x63c5fb8205009a)))) (q (q (q (w 0x2cc425b817705ce 0x151413f888f13ea 0x6b415285411126 0x1ffc470889512ce) (w 0x13dc222404d8f6a 0x11d42b78a6b05e2 0x2c1c1878313121a 0x18cc3ee86810d7e)) (q (w 0x1a44343868f0d1a 0xa3c0e485b48337 0x183c1b589d5061e 0x44442f87dd08ea) (w 0xbc41d28444840b 0xc4c4868a6b094e 0x18a435b867b061e 0x132c27c84f7040a))) (q (q (w 0x289440e8b050336 0x10942ba8323108a 0xfec1fe82bb0222 0x151446c827f0f9a) (w 0x130c3f6883d0aaa 0x20a415185411066 0x219c53882048337 0x272c2ee85db02e2)) (q (w 0x10ec09b82cf160a 0x1f345128111103a 0x15542a289a711b2 0x150441987ed107a) (w 0x66c05c80f90e56 0x1ffc0d882a3033a 0x210c02687090f6a 0x9ec57383fc82e3))))) (q (q (q (q (w 0x1a4c06d419b843a 0x176c05589c70036 0x11e45b886670c52 0x81608487ed107a) (w 0x1d641028b2b0079 0x1e7402687090ffe 0x1ed414c87cd04f2 0x14dc4e242058e9a)) (q (w 0x2eac0e2828d148a 0x17742ed886710be 0x2e407c81370e56 0x210c3da811104fe) (w 0x235c53b879d0ffe 0x5c40cd82050e12 0x1ffc42187b5009a 0x1e744a38baa809b))) (q (q (w 0x13440e8a2504f2 0x1ffc42187b502e2 0x2dcc01781ba809b 0x2c040dd417187fe) (w 0x6ea0b8c1710056 0x252c1ac8ac30666 0x9ac0b88447078e 0x2eac02187cc8337)) (q (w 0x1e74395854511b2 0x1d443a640438e12 0x1b5c03881ba840b 0xf64102880f068e) (w 0x18ac33e89f90dc6 0x211433f82c912a6 0x10c231844f08c2 0x20743ce826b033a)))) (q (q (w 0x5c442184250336 0x26a409d404384d6 0x2582038c11112ba 0x8845b3417181e2) (w 0x5c413581bb036e 0x1d644f740438086 0x5c62a287cd04be 0x1604395419b8e9a)) (w 0x97c46c8b6d023a 0x21142a2874d0f9a 0x66e421819d0336 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,9408979014205906002082),(4,117659959222405),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,117108928127037),(13,153933305790469),(17,9445872497403442348194),(19,4685936917164583174191),(20,887310291930628229),(22,7342691439533838475398),(26,6896712543703828633564471602913300),(27,2535563673064448460006931931799569),(28,6937351691901245574964989965533191),(29,572010483016966175),(30,8412530502476195242009),(33,9371905348535132864565),(38,1144005023517802548),(41,7932847631706153353351),(45,1261055727171215367),(51,761196858181877897),(52,936844939492425863),(56,26296350433634148675690504),(65,7674638256169058181253),(67,1116962533086240797),(68,9335092931777203462169),(70,127008023117960),(71,9961593115210722435078),(72,3210003715043230949396),(73,4422080338314117699579800034803847),(75,423386195406520339),(82,6247244631740855176926266120110086),(85,3468235600881009205267),(88,1121498023382663192),(90,4685909891718528237593),(96,9335047913926496157736),(107,2287612460463764455441),(108,20771337599837721755763337266649415684),(109,207993875794555023565875363844),(123,120960574529669),(127,954862087519248519),(129,1261054626988498963),(130,1261038133911388179),(131,139102516387987),(138,194065480204308),(141,4686022481711024300057),(144,2089303612203383391475212316983300),(145,421964425907086625676175469955228434079750),(152,1711436585126035509),(156,841883854657747412419073966085),(163,633901773380000877872617373853),(170,2150128559605231334346751075393563),(171,3579060207449779937300),(173,9150157084788662091801),(177,10940022939),(180,262463237744553761983627837444),(181,1139547610291798184),(182,1441203012210237461),(183,85837127758382136922685460),(184,76775976591599936033030175),(188,8117288054694580748349),(190,66497856775238581711151237),(191,140754468700333),(200,4685896367176086364180),(201,2941237),(202,77380587467187851822014488),(203,1153045214430617760),(204,123709353795741),(205,9371905346885060116533),(207,89462466222551896017911816),(208,51178016225478991900676069276831260692),(212,10773132750418941878293),(213,1144040757645844521),(219,810742502202318980),(220,1026915284316102788),(222,1026919682631049348),(225,14094852773211485233174),(229,16644497534),(234,1148557009844699232),(235,1035927981531660455),(236,1135037413527748780),(238,792375319181330021054232731685),(239,7859209291242790887558),(240,175925014814737),(253,307041168527758110209454997532),(255,1335449),(257,1031448024155627655),(258,12987651811472619307095),(259,140753462198417),(260,8412372896833289904169),(261,212945635140021792123253735428),(262,102266259734690),(268,1139547059999383758),(269,1153060604975915181),(273,4685896366076104794132),(279,11437553330685045284889),(281,139103321694361),(285,1139534415614607388),(288,140204376367145),(299,9335061429123894853728),(302,572008833883799603),(305,1819512527667970077),(308,262462330902642123870004674578),(312,123708212650120),(342,1116994424628510761),(345,11252991316006586122306),(346,7047484998005965422740),(362,1261054627659587589),(366,55617266207344130883035289),(369,1139540462795194525),(370,103915929854108),(374,175930383761439),(379,3210003715043230998553),(382,114362498449417),(384,14093884489946221633567),(385,17047216310),(386,17047216301),(387,1035950524204638342),(394,4685968444013859700798),(395,32040223973969267557703684),(396,1441321209106374676),(397,462804790350093481308189430282135533568004),(398,120960574529689),(399,887298196832829572),(400,896305396087570564),(404,1459212463857246212),(405,9445872493554681790621),(411,15369412741),(412,1139536614437593294),(413,14094852839734623526934),(414,1026937276964839556),(418,32040297760945562395926534),(422,16644784337),(424,115465033918153988346667033),(425,999917328669024391),(426,1035945575865442438),(430,83568722632727),(434,3579091739247999885332),(435,1335320),(436,8412544059459062907028),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,1148556458747240655),(444,986377388634980484),(445,119860593524899),(450,1589821251701121029),(451,572008833749540902),(455,1026937276561686660),(459,7564052382712138514580),(470,9335065927774713094313),(472,1035945575193837702),(486,1035947774888738918),(495,1540281106178498585),(496,17114791990),(498,1540282755445891091),(499,2150158273189152981948456065581074),(504,6161491774034134876168),(505,1724912745834659862),(506,11363757329598631878681),(515,1540298698364862486),(516,12618036868861837647879),(522,103374632023873477340020758),(524,689132662241525788),(525,126035128804232467466305562),(533,1585336894333083677),(545,1153045214430208153),(546,2150158271677774314969489413120046),(563,4685909891718528278550),(569,1585320401255964703),(575,1540300897656692758),(582,2150173131189928875084353894891550),(583,2555846082366163931527589801771038),(593,1396146124611641369),(594,1540282755714834454),(611,6789122479188066156560),(618,139103590449315),(622,50778094427529468568731668),(624,3579082729299831414806),(627,16980582584),(632,4685936918815998140441),(633,21104030009139818081447655068085469228),(638,1639370194458083372),(640,1153047412648550576),(644,1144045712428294318),(649,139104932405401),(650,1648386740299874350),(651,16644890750),(652,140754602811568),(655,1144045712428351662),(661,56826403581734852208456436321410400260),(663,9445795929614452129967),(670,1927607717301207090),(681,1531274456680013892),(686,1139537711398584407),(688,4685968442362444505105),(700,1010196854899879905402200621122),(711,139103322153120),(712,1441221703438344221),(714,33551602663459632861003820),(716,124834577955048839111696463),(723,30527664611779644701933609),(724,11437553313091718209561),(725,1769950938648330244),(726,1787965337157812228),(727,4612100396326377136148),(728,11363649245956488470569),(729,1823994134176776196),(731,3121495),(732,15385147558008749203476),(733,563000536660877337),(734,562996686222671901),(735,3547445),(736,14429593735),(737,139102919499972),(739,3318031),(740,3350799),(741,3481873),(742,3547409),(743,1751958533056086060),(744,15384967400829514850329),(745,262470492148165809932798926895),(746,120960574726301),(747,3210012724991399206937),(748,435579043897361968613270922093486078681105),(751,1139528367697477686),(752,3514649),(753,3547417),(754,1139547060267884750),(755,247727118509875222),(756,3210003715043230982169),(757,3318043),(758,3350811),(759,3416349),(760,1035911483957256216),(761,3514655),(762,3547423),(764,419244492735331101101125312557280397508614),(765,28412966764657727445843988),(767,3449129),(768,14499618272979467206722),(769,1783483730447679532),(770,1860039978256883743),(771,1819512527466643500),(772,1842030525603495980),(773,32038674262801896899411984),(774,1396146124343336982),(775,14942340130748496445506),(777,27917795388),(778,4685909894469455069254),(780,421967749342159458715783104809592705564676),(781,28412966764657727714304022),(783,3137847),(785,3547447),(786,16980287693),(787,1013431975707672733),(793,3547457),(794,3252549),(795,14906410433264178659372),(796,828750302635253896),(797,119688268305299409180672066),(798,4021840609817492029444),(799,84627906768339931943206918),(800,139103590686896),(801,8412471982622296277095),(802,6641530511650326749316),(803,124826092304153396034289690),(804,1878068121400131634),(805,14610298737421724516418),(806,26296424243129542303227924),(807,954843394345042004),(808,1134987379439861884),(809,32039854998555396720312336),(811,1143994578694602878),(813,15384998935374231478297),(814,4686035998007800537158),(816,1261030437330010129),(818,67400824447229518330118164),(819,3468379729263627280404),(820,3449175),(821,3514711),(823,963850593599782998),(824,819735405523927094),(825,25703202876),(826,1153051260939264175),(827,1139511872942481555),(828,1035908187637710950),(831,1144034165945630846),(832,3514721),(833,684627416702812184),(836,3416421),(837,3449189),(838,3481957),(844,32947139744644019507281964),(847,1008886589873487968),(848,572025878327312444),(849,175930383654953),(850,14647097636781151133702),(851,76167972019532010070442038),(852,74960115822792146969419805),(853,125909182619784),(854,125908377272518),(855,136354073264332),(856,1153045214095073440),(857,125909182128261),(858,1116993323170717828),(860,1265544484197122068),(861,572008835561480223),(866,154487894016080),(867,3800421137435417001991),(872,1013398437112283152),(875,125908511531215),(884,12544348973408069525524),(885,1153045213960839328),(887,1855536378965319711),(889,129757741613093),(890,436899747228737567),(897,76170591758968490332553369),(901,936857587298803857),(902,1441292634086449212),(903,1031425481885687956),(905,98966516506685),(907,77380587539275689678356637),(908,1148541615004549255),(914,2211017883516157902312198535028742),(918,1139547610023428253),(923,720660063086346375),(924,80273342496798),(931,436900847075950640),(935,1945624866401779772),(936,1585320401323089951),(937,139103322087600),(938,3691760066859960817737990987767833),(939,1153045214564393105),(940,139650191056927),(941,1031432078888337540),(942,26297272838395678129823769),(943,1396163716932083743),(944,1013406683718885509),(945,1153045214430683343),(946,125359158239381),(948,175932799639600),(949,3210003715043230998548),(950,314474552710761668426156384304),(951,1013431426489106595),(952,1121513417351659673),(954,38387195184879868917915677),(955,959367887847751827),(957,1878069770868924493),(959,4685909891720205819926),(961,209465488793694),(964,1720506457818873918),(971,959370087072440473),(976,175924880678941),(977,1720444882952609847),(978,9187433413538822389784),(980,25388807397082652290990086),(981,14647106643980540108804),(982,6789217054778697875517),(983,38388006882169101574660118),(987,15101100168),(988,15089733919008555704326),(995,4686035996358532849689),(999,125908376821907),(1000,14647012062339038109700),(1002,1720444883154198590),(1003,828750302635278471),(1004,1139534415011561648),(1005,4686035998008270356542),(1006,15237474527328594223126),(1007,572010485097603134),(1008,67),(1009,562984041973194774),(1011,136349240836228),(1012,15369674915),(1013,1396163717401862163),(1015,1396149973036507155),(1020,38387195256940211869229097),(1028,13960249479),(1035,4685968444013389733913),(1039,3456759802611396243639982158753626492445540356),(1040,136904298971296),(1041,1396149973305188390),(1045,959366237774938265),(1046,1013431976714281105),(1051,1711436586065502237),(1052,208924121587772),(1053,8701468188776658409987367395074069),(1055,1819524075560099884),(1059,175925887426591),(1060,12618036870511105556559),(1061,14631444613),(1062,6936804533563372576901),(1063,1720444885033271358),(1064,14093884498192558907423),(1065,1540282755446382614),(1066,114860497212369227316109380),(1067,38386973864503724162400276),(1068,3468379737509561810952),(1069,11363577188362450542617),(1070,3383639),(1071,3383607),(1072,170975736021012),(1073,382836208453279769),(1074,14093884498192760234015),(1075,3416445),(1076,4612172460519632535612),(1077,4686036004055785652309),(1078,4612235513113774637133),(1079,1153060607593242805),(1080,279252317310844957),(1081,4685909891718528278553),(1082,1860056471401062422),(1083,12655038443398636167190),(1084,1540282755446104086),(1085,11437373172956055117855),(1086,14021056788617746849869),(1087,3383679),(1088,1724947384947802165),(1089,4686035995259021262879),(1090,9297731038477850157111),(1091,123709488226454),(1092,14295400581),(1093,14295670917),(1094,1067469668241670228),(1095,120960574726297),(1096,140754199945369),(1097,140754199847065),(1099,25568968752),(1100,14942245541958624911366),(1101,3579091739247999860758),(1102,4686022494356415168604),(1103,959367887847719065),(1104,1144014372185038888),(1105,69824827285535),(1106,140204444491960),(1107,37783433305389451108917273),(1108,140754199945385),(1109,2548021),(1110,3416405),(1111,4686036011753104908319),(1112,876630),(1113,15385147574503235821645),(1114,1720444884026638367),(1115,102770058275970783923052564),(1116,1157563659410440288),(1117,1873550777609060432),(1118,3449173),(1119,15101239501),(1120,101715093651496),(1121,122060220342407),(1122,1585335794821341201),(1123,153940822007830),(1124,9297771570875368996948),(1125,2629943),(1126,1153060607929049303),(1127,74960116002953724585811990),(1128,120960574922900),(1129,140752589652128),(1130,1441291530950131772),(1131,139654687866966),(1132,16711139414),(1133,6198795141428650868776),(1134,1116976830227316788),(1135,136900472389672),(1137,262470492037476332793191841836),(1138,959370087072440467),(1139,968383332164452484),(1140,7748722306208515335563014614532116),(1141,123709353918621),(1142,8302016736099391078562),(1143,139102516387988),(1144,3416373),(1145,9335034403677772824780),(1146,1153060607593390268),(1147,1153060606586618013),(1148,2213848007114865426452),(1149,4612068869479382556701),(1150,4612068857384486019092),(1151,572010482547023901),(1152,572025878662783007),(1153,1139527816062607517),(1154,3137857),(1155,25703202864),(1156,3514709),(1157,262474421489161483201370275844),(1159,8301741982433502462088),(1160,1116962534965649500),(1161,1153060608801546448),(1162,9445872500154973159629),(1163,756674562762661928),(1164,1121476580557750326),(1165,1396163716931960863),(1166,1153052360450875589),(1167,9445746390018014355616),(1168,122113314174698170788184105),(1169,689133764974657566),(1170,140753327726768),(1171,117111142948997),(1172,117111746961556),(1173,720660063086346385),(1174,1026937276561793160),(1175,38388006873147058443141158),(1176,7896021699202881994838),(1177,1396185707164614694),(1178,27649359932),(1179,270246217769074719),(1180,571990141716283430),(1181,4686035998008270356540),(1182,828750302903738501),(1183,7896030706402270937174),(1184,15369674916),(1185,13758922888),(1186,14295867528),(1188,274854729019115366590001463342),(1190,1724930340168548422),(1191,175930383663135),(1192,38387896201690914952200230),(1193,15385147558008749203492),(1194,13023964316573926596644),(1195,1711498158918287452),(1196,1139514621721690274),(1197,4612235510914550038588),(1198,1387141674270367780),(1199,9372080965826292457557),(1201,175930383720496),(1202,1396149973036736550),(1204,4686022487209388245054),(1205,136348636086288),(1207,3579091739247999762454),(1208,15385147574503101579341),(1209,846777897163399315),(1210,3579091739247999860806),(1212,1116972981131706408),(1214,136904298635433),(1215,436900847075967036),(1216,1116992771669549141),(1217,11363757346091440709657),(1218,1387177408264028180),(1219,563017030140674077),(1220,279256165802983444),(1221,9445868003702574022860),(1222,563017030878871612),(1223,563017030878797872),(1224,572025875844210726),(1225,27808503967456348474646548),(1228,69217054268010726790176788),(1229,27808430076882417189330964),(1230,563003285439946777),(1231,38388006841633956014825492),(1232,1445724207111176252),(1233,1711436584052219964),(1234,15385147558010427047996),(1235,141303955308668),(1237,101167217877140),(1238,1391682107537244198),(1239,93695551328666361425813529),(1240,1720444882952634419),(1241,15237582613717973393446),(1242,247718872306884616),(1246,3210116313280386637844),(1249,3394583760612538630164),(1251,1261038134985170951),(1252,176473294159880),(1254,279249566853939220),(1255,153941627314198),(1256,1396146123605008409),(1257,117651435364375),(1258,1819512527802261548),(1259,100061396803607),(1260,14295400541),(1261,14294949909),(1262,100064081469494),(1263,1540278906014556182),(1264,270242367599198216),(1265,572025878327296055),(1266,1711436586065690677),(1267,3579091736498750930966),(1268,9371909852130196578344),(1269,572004987136565279),(1270,139646432960567),(1271,562984041838952484),(1273,4686035998008270037021),(1274,828755250907390100),(1275,5152348601475401448999324421103637),(1276,175925887311889),(1277,1400667318371532822),(1278,954810955395948567),(1279,1711436586065633325),(1280,1720444885033271351),(1281,14093884498192760496183),(1283,279253416688271382),(1284,9371959420870940672028),(1285,136345280520215),(1286,123151745278007),(1287,4685720713594532995080),(1290,314470321470415540720478142508),(1291,828754151395762311),(1292,828761847977156741),(1293,117111143178393),(1296,1144052858179518559),(1298,16711950520),(1299,140754468774076),(1300,1873567272162672702),(1301,140753462108336),(1302,1067447680156934276),(1303,1013430327111630998),(1304,12544240884268099321933),(1305,1135011021691650204),(1306,572017632124321840),(1307,4686035992510107738141),(1308,77681785940469776760602760),(1309,4686035992509906411545),(1310,1711437685778513980),(1311,1153060607123431581),(1312,15101116552),(1313,139103322153108),(1315,1720444885033402430),(1316,1720444885033213983),(1317,1135007172124975158),(1318,1135033560404377661),(1319,572025877991653407),(1320,1135007169977704471),(1321,14093884498192089202719),(1322,16643514423),(1323,16644038719),(1324,136347965464671),(1326,14094708658021262041135),(1328,11437260579116945760281),(1329,14130629332913430413334),(1330,13023973324872827199510),(1331,1585335794821406800),(1332,208915598762076),(1333,208915598639163),(1334,1720444884831576111),(1335,1396146124410314777),(1337,6896281739058667973788143892611076),(1339,139654687866934),(1340,108864805675144),(1341,14094897809210108289103),(1342,175930384293947),(1344,108312969494662),(1348,140204712886460),(1349,8043748802220791185540),(1350,11363649242107861958661),(1351,269902968788186869195566759980),(1352,1819512527466668073),(1353,981902380337037398),(1354,1445725307562344510),(1355,16644759606),(1356,16644759678),(1357,16644759654),(1358,136353871077417),(1359,1116922946707988488),(1360,29058646076),(1361,572024229194088508),(1362,279256163923705876),(1363,1139547059999326365),(1365,1724912745834553363),(1366,119688342092277903713206338),(1367,1585335794821480533),(1368,6308091860250353609142682482032660),(1369,1585335794821480477),(1370,9297978721614351212598),(1371,572025878662799389),(1372,553976843054014486),(1373,4612122901679794528278),(1374,4612122897829893218329),(1375,118211459817607),(1376,13288743047),(1378,1026937277233332422),(1379,3800308532600855928854),(1380,117111143178387),(1383,1585381974309847132),(1385,7859141737249185743005),(1386,136903559659574),(1387,10551960978765486694414),(1388,572017632325533727),(1389,1035945568818085929),(1390,1396172513025081391),(1392,3456759802610970293228846808983953707041439748),(1393,175930249420817),(1394,12544240884268098854917),(1396,12986944728738600427537),(1397,175930383761463),(1400,1153045214430232721),(1401,139104060448988),(1402,140754468774108),(1405,828750302635262087),(1406,8412674665499403288729),(1408,15369732309),(1409,140753327890608),(1410,563003285842878486),(1411,1711543788650594349),(1412,140752589668512),(1414,12617964804669589348377),(1416,1387141674270367764),(1417,14765695109),(1418,4686035991408918585373),(1419,1076486769141743812),(1420,136904298971356),(1421,11843246591219194896409),(1422,12655038445049581330454),(1424,3579082729299630284831),(1425,140752589668572),(1426,175930249560117),(1427,1153061707440578750),(1428,1711437685778513949),(1429,15369674900),(1430,1387155418031472669),(1431,7932928713543084351635),(1432,828755250437603476),(1434,139652338819167),(1435,76771438561935274629808183),(1437,38386973864503722148880409),(1438,1121499673456222356),(1439,36875853429412795251048468),(1441,14295867540),(1442,140754199961769),(1443,279256165937201174),(1445,562980193548099606),(1446,175926021529617),(1447,4686036005155297280085),(1448,1157562007659970644),(1449,1720444884832075831),(1450,15385147560759206117436),(1451,11437553313092724842521),(1452,959366236768223379),(1453,170978085101599),(1454,28412044404934394966654998),(1456,16980418724),(1457,10551960978765486702614),(1458,1396185707164639254),(1460,136899399237656),(1461,38387195238940657773371433),(1462,139102516387993),(1464,15237433991081979469849),(1466,968373436022988947),(1467,1013428127551135879),(1469,15385147558008279416877),(1472,1116978477884252253),(1474,3468379745757912539167),(1475,122060220211335),(1476,563017030140936221),(1477,1540340480276619286),(1478,11437553330685045162015),(1480,1261030437329993745),(1481,139104932864184),(1484,193520556818509),(1485,139104932520105),(1486,1116979029519540358),(1487,130855843766437),(1488,1010265461440143036158426333250),(1489,20605184100368234344513846969725632540),(1490,19948751844240868136501252),(1491,136901412503606),(1493,16711139430),(1502,119687567288493311217205314),(1503,270246217567690774),(1504,120960574496901),(1506,11437445230550093045801),(1507,519972560685230346670207241320874834755615),(1512,462799306899207946952516221462738133770261),(1513,1035945575865442455),(1514,9297848144166145523836),(1515,1842030525804879918),(1516,1139511323186667673),(1517,227056332455986),(1520,1135026966690889852),(1523,981897982156013608),(1527,756690507694317608),(1529,11438125309280345579573),(1530,725163654659670032),(1532,1261055726500126740),(1534,6862949995027451101320),(1537,113812608196743),(1538,1387164214124494893),(1539,8032676040055618502021884586524738),(1541,15089819494548301324294),(1545,136345952182359),(1546,136354475008087),(1548,136347965448279),(1549,9408956494009484419229),(1550,9150148063845512028215),(1555,4685909891720541560854),(1560,1720444885033271343),(1563,31133418946813199999688726),(1564,4685909891720541560857),(1565,1013431426018943123),(1570,1148554259522642124),(1573,71946493676245762537683182017566621702),(1574,76771438516881684022337556),(1575,55010810828458137355730969),(1577,1035927981732978822),(1578,45942760228085208269119512),(1579,16980418723),(1580,2535563671855448907461402672087084),(1581,38388006895682650913603639),(1583,136904298537113),(1584,348486532483379062164503325016636455567380),(1589,16710942774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217436184070acd 0x15f20ddc6110b7e 0x1d642eb827b8576 0x150c4078b450f9a) (w 0x210c23187090b3a 0x10e3a6819b0086 0x21143a6819d02e1 0x2352021c8430086)) (q (w 0x9cc478862b0a8a 0x1cac062819d058e 0x1340cd87090086 0x9ca021c7ff1086) (w 0xd12026c0c505a6 0x2cd425341718756 0xcd4493419b8d02 0xb9e22783fa8533))) (q (q (w 0x26221a2c0e707f5 0x161a1d5c25f018a 0x21fc06c8a01075e 0x18a400f80bf007e) (w 0x27bc4c48b470882 0x97c49c89e3061e 0xb3c17a83ab0aae 0xbd412f8988878f)) (q (w 0xfea2c0c0b9080f 0x15143e545b588ae 0x138608584e08d0f 0x1a3e1b6837508d1) (w 0x32348c4771275 0xfea349ca8b068e 0xfa4212843b0832 0x187e30f8b8c8d7f)))) (q (q (q (w 0x1a82371c2450129 0x1fb6167875985f6 0x2bc244acab91319 0x94452748d58316) (w 0x2436311891a91c3 0x1e7a377cb710ddd 0x1e9c24485450d76 0x1ccc29f87b50a86)) (q (w 0x1cce00380fc8d77 0x14021b2c43306c9 0x4542564501879e 0xef61de86e2822b) (w 0x238a35dc6bb0f61 0x14ec4b846e39092 0xbd45a9828b142a 0x14842be479f8aae))) (q (q (w 0x11f445a45218afe 0x1ec623e84aa8f4f 0x2b620b80ad07cd 0x243a1f3c43309c1) (w 0x8c4303441781da 0x1cce007873289c3 0xb61fc802d0845 0x1c1a3dac2f51699)) (q (w 0x1662424c79b054e 0x74194459988ee 0xd2c0ef8b2a803b 0x138c3cd41df8d5a) (w 0x12dc45485411062 0x31417a864c8653 0x150c4248845101a 0x2d142aa87cb0a7e))))) (q (q (q (q (w 0x1ecc27182c70f36 0x12dc2a083291062 0x273a194c4570e52 0xb7c14144b78bc6) (w 0x241c2c341b38366 0x19364e4894e85bf 0x22d637b80010df1 0x241e3c580010f19)) (q (w 0x16f62de80d311f9 0x23f63fd80011015 0x15bc114838311c5 0x2c1c5358313061e) (w 0xc341098568921f 0x114c3574213859a 0x27ec1474927888e 0x95a49dc3dd0222))) (q (q (w 0x4b449f425788aa 0x5f60c2817c927f 0x16f238bcc570e2d 0x13ac2ca45bd85a6) (w 0x16561bd88ec89d7 0x2e8a06bc25101ad 0x7e42e943818702 0x174e23c86ee83f3)) (q (w 0x48a0fcc1f90889 0x29a448741238fc2 0x28411e8094888b 0x13d43794095814e) (w 0xc8c1f5813112a6 0x19b2050c2c910ce 0x16b460340a7921a 0x228c3a5423d8646)))) (q (q (q (w 0xc8c17e43eb8f96 0x1bbe48e898a85fb 0x15aa379c1fd1465 0xbb2476c5590826) (w 0xa2a486ca49120a 0x14b2157c2b1055e 0x18a427a887f0f12 0x2d4a158c30f131a)) (q (w 0xfea339c2f50ce6 0x5c4202478981ca 0xbb20b8c111161a 0x1d2a487c2fb152a) (w 0x11b420a491d96ae 0x147a20ac6210cd6 0x2c0c1dc81d903fa 0x290435681eb1316))) (q (q (w 0x1ab645f83d50a82 0x247408882f50829 0x1d2a20ac7070f66 0x22e42aa491d90c6) (w 0x7a44a04947893e 0x2c8c19488271192 0x14fc42284151042 0x203415182a70ffa)) (q (w 0x251c14e87cb0a86 0x24743cd849f1172 0xa8c14e87b30f96 0xca63cd89471092) (w 0x2d8a20ac8851089 0x1b41b980b702a6 0xd8424e81450282 0x234c35983d5083a)))))) (q (q (q (q (q (w 0x20c427188271612 0x102c0c3833f0a82 0x1df459683dd0e52 0x23c45288a2104be) (w 0x188433585f30c3a 0xa943d9880d10f6 0x14fc42282ff0652 0x155414f87cb0e96)) (q (w 0x23240a28b2a8283 0x20c427187fd104e 0xca424f81410a82 0x2d1a0a0c5430aaa) (w 0x168c0a041458576 0x2c042238be08283 0x22fc271882703be 0x1df42a083d51062))) (q (q (w 0x5041438a250552 0x2b120efc32903b6 0xd82205c3590726 0x188419f85e1118e) (w 0x714088828f1276 0x2114418880d05ea 0x14fc2a0854307aa 0x1ff40a087070652)) (q (w 0x3da0a0c68703be 0x189c34941df88ae 0x189e2238b008653 0x776311863303b9) (w 0x176c2f186850b31 0xc5e1bf83168f67 0x2102424c53f1081 0x150442048858a8a)))) (q (q (q (w 0x22143e548b99062 0x91612280a2910b 0x105644288490829 0x2f5240fcadd103d) (w 0x494353407580ea 0xf6412d852c8d4f 0x764347851f031e 0x6b45a1888f13ea)) (q (w 0x1c3c13f87710de6 0xa842a081410a7e 0x2104150c4150ffa 0x1a9e35387ca8de7) (w 0x1ddc50c8afb0ca1 0x4ac09386508e1f 0x211c15d827e9093 0xbcc147885f0c52))) (q (q (w 0x22140e288b8910b 0x1bcc3cd874b0202 0x1a9c0b38849101a 0x1bce15288408d4f) (w 0x111c44746a78d4e 0x114c07988d0910b 0x20ac079870e9173 0x1ddc03a470f8de6)) (q (w 0x1bcc079814d1662 0x227c54083fc80eb 0x3cc3e581250252 0x1bce3878075027e) (w 0x1d450d83351091 0x20ae1288a068eef 0x20c40c281c50dc2 0x2435385410e52))))) (q (q (q (q (w 0x3cc17988410eee 0x1c3c03a81010e96 0x263cd86f3050e 0x3cc13f8177111d) (w 0x21043bb880d0542 0x3cc03a813f0012 0x150c42040098e1e 0x4fe09587d680eb)) (q (w 0x1ff420a80751019 0x211c39e40098012 0xa86076815080eb 0xe76112839d03b1) (w 0x1f1a353c59b1645 0x9945a346e188ee 0x277c14546f38582 0x2c0a387c85f10ba))) (q (q (w 0xedc4c5472983d6 0xe6439487b68e97 0x226430347298726 0x1e7e43f879e8eef) (w 0x1f5e17d847d12d1 0x212636786330f69 0x27fa464c5570fad 0x225e166824d112e)) (q (w 0x154a48ec9050d45 0x212450145538866 0xb3c22284ac9093 0xbc42e749478876) (w 0x8961128a2c8b9f 0x2a4a489c5a11225 0x24524a5c44908b2 0x21e45a349158b42)))) (q (q (q (w 0x2a3a43ccb1d08ee 0x213c2c389e5075e 0x18442df887f0d86 0x16fc0ee895c929f) (w 0x227e14b889e83bb 0x258640684150ff9 0x2ab21f7c43307dd 0x1243db49678fa2)) (q (w 0x1261ea891f060e 0xd92275ca1509d5 0x43ff436588ee 0x5a248fc53f11b2) (w 0xb4416182350082 0x226c06180d512d2 0x18542ab8691169e 0x10cc1ee847706ca))) (q (q (w 0x226c29a89688083 0x7c295423588ee 0xb461c4863c8587 0xd62295c45311a1) (w 0xe640ec434b8696 0x185618f83588733 0x1c1a31ec21704e5 0x941b940098012)) (q (w 0x13ce21b84f291a3 0x129a4b4c9010e79 0x155c4c7495592aa 0x25c629b89e492db) (w 0x206a4bbc90d0e75 0x155c457481b8282 0x1fc44bb87fe915f 0x25ee1ee8a3a92ef))))))) (q (q (q (q (q (q (w 0xaa21e9c3d30981 0xb3430442a984d6 0x25c64b8826e931f 0x1c724cac53f0f39) (w 0x36a4cbc71b0002 0x4dc42985351712 0x1a142f1889b0036 0x129c33d885d07ca)) (q (w 0x1ae635c81349353 0x1cf201ec03d0d75 0xb2448649b78076 0x279427a870c9373) (w 0x23c42df862b0d86 0x1cd2386c2c90aae 0x26fe16489bb921a 0x213a4e0cb890e29))) (q (q (w 0x2032482cb25120a 0x19f410249c592d2 0x44ce8414840b 0x272e1ee8b369393) (w 0x21742f0803902e1 0x185c21e842d10be 0x33442d85bb0c22 0x105416483dd0222)) (q (w 0x97c4c240398002 0x4374841482e3 0x184442f8bf2930b 0x277e37a874c939f) (w 0x12924f2c0e70505 0xbac37944a588de 0x27c608e8bbe93df 0x27d62ab87d70e79)))) (q (q (q (w 0x1ba2091c03f0245 0xb244568c2717a2 0xc5018c5b0d92 0x1ba621983dd050e) (w 0x97c14581230511 0xa2643f88508247 0x7dc12485a709f9 0xebc30789490d36)) (q (w 0x28042c38413071a 0x1b3c51e88390ad2 0xc2ab81dd0d86 0xbd4164825f050e) (w 0x13f659e86ba8827 0x1cea209c5630825 0x118c38e45699146 0x20e617a82348d37))) (q (q (w 0x1cfa428cbef0f35 0xb3c38e49499146 0x281621289e293f7 0xf4a41cc1111071) (w 0x42409d43d38312 0x271c16a81689423 0x178c53e86a30fde 0xa1c00186330c46)) (q (w 0x91c503416985ea 0x1a8e0b6813685ab 0xc6a509c6e10fe1 0xeaa50ec0bd0196) (w 0xaf44c443ab858e 0xbfc53287b0943f 0x1fc23d8c10908fa 0x1c32510c801133a))))) (q (q (q (q (w 0x13b459f4a238b46 0x33401c83dd09de 0x18ac03a403984be 0x1f8a03ac85b11e2) (w 0x1b0c10944ed85ea 0x23c42df894f0c56 0xc42d843d085a 0xbd42ab82c9050e)) (q (w 0x1d6164807489df 0x217c01c84d90519 0xb2442d875d0c22 0x420a811104be) (w 0xa3615186ba8073 0x216c13789f70e11 0x29bc3a644d984be 0x14fc26c88ab04be))) (q (q (w 0xc1c0338a4089b3 0x15f446981730e66 0xcf2033c45507f6 0x2bcc57a87b70a0a) (w 0xd54258800700de 0x19c1d683b50092 0x289462f85410a86 0x1c22024c5a31152)) (q (w 0x25b4033c7cd09b2 0xae412382bb12ee 0x13d42668bfd03de 0x1aec024814118be) (w 0x1edc00885431152 0xc0c0378a4100a2 0x5ce29f85a3168a 0x5cc29981e509a1)))) (q (q (q (w 0x289419e80130842 0x1edc00385a307aa 0x8fc284417380de 0xcbc1ca86ef0a66) (w 0x1bc3db8a4102e6 0x1241ea85a30a82 0x317c03341738a7e 0x22a435d82c9168a)) (q (w 0x14fc02481410b46 0x155c440858480cf 0x11b4164897700ce 0x1240a088a90d76) (w 0x13d42d185430a7e 0x7ac5158b030a16 0x15040b983071482 0x19e2d18543144a))) (q (q (w 0xee452081eb1455 0x168c5128067076a 0x7f40ec8b0280cf 0x262c2848173847e) (w 0x1eda0ecc3d5158a 0xf5429886ef03d6 0x7940b9851e83cb 0xed445f806f0d56)) (q (w 0x19c2a186ad060e 0x14fc2a08a250092 0x150c45a40498b46 0x1a82033c59f1126) (w 0x19e03381410592 0x115c0a083c70dc9 0xbd4212806708aa 0x22a405884b90d76)))))) (q (q (q (q (q (w 0x1c042d18a2507aa 0x1c22033c04918be 0x19e29f806718be 0xe4058c97d0d75) (w 0x1ffc01cc543101e 0x19fa0b9c53f00ce 0x2c8c22384550e96 0xccc2d183d51482)) (q (w 0x1243db8173065a 0xe403341738a7e 0x39c14040398a7e 0x115c3c441e58546) (w 0x1ae408888d683d7 0x7ac39582c7018a 0x10c0f286bb04be 0x1bc32b80390ffe))) (q (q (w 0x19c0b9805500ee 0xe629f8a770a7e 0xf540ec87290971 0x5ce2a085a3144a) (w 0x9cc212819d1331 0xf5438681730972 0x5042ab82c90b46 0x33401c80490a7e)) (q (w 0x274c0a2417380ce 0x97c1d589970e5a 0x15142a185df05ea 0x2c4033803902e6) (w 0x8ec16385d68163 0xbd408884ed1036 0xf545a284b90f76 0x127c4be86bb0b46)))) (q (q (q (w 0x5142a187f0828b 0xe403380490162 0x1a844f189dc8163 0x22a421284570e26) (w 0x151401c85a31646 0x2c8a01cc0490162 0xe440d859f08aa 0xe6024849f0162)) (q (w 0x1372024c2eb0b9d 0x2cac05c88db0592 0x2c63c585450f0a 0x3da0a2c45b07a5) (w 0x188c4b2417388c6 0x8ee44886ba83cb 0xa8e0e381c90eed 0xae653088ab07e9))) (q (q (w 0x2c52181c8ed0889 0xeae2b1871110a2 0x24041378a230f1d 0x97c05c87990592) (w 0xed61648406875b 0x1e7a1e9c1091549 0x17742ed842d10be 0x1bcc09b899b059a)) (q (w 0x214455243d387a6 0x42427686bb01f2 0xfd617f80b90ac6 0xfd437683b511b5) (w 0x1aea1dac78b0172 0xbfc1e941998332 0x1e642a087930212 0xf4e1da80b90f0e))))) (q (q (q (q (w 0x1bb407583ad0d75 0xeae1da83ab07a6 0x1e741d6c53f0f31 0x1aea1d5c3ab076b) (w 0xf4448a40f981f2 0xfd608888de87a7 0x14ec13082290dc5 0xc642148b250626)) (q (w 0x16e442e863104de 0x17742ed85e111e2 0x2c8446f44218592 0x3ae07586ba888b) (w 0x1e32258c2c90b5d 0xeac46f44cd8a86 0x10dc2dc43ab8e62 0x1e6a26cc5dd0842))) (q (q (w 0xec4ca43ab8756 0x108409e44dd8592 0x1564214895a8843 0xf7421984448a13) (w 0x23040588afc888b 0x2c6222878b0d76 0x11e44b783431351 0x2c437683f513b2)) (q (w 0x1e4c3c384450f16 0x2c639884dd0a82 0xfd627b83c310d1 0xeac2a180b10f19) (w 0x6b435d40b18f36 0xa9615286ba835b 0x1aea13ec27d0d75 0x9fc35d42818502)))) (q (q (q (w 0x3ce07986ba84ff 0x1aea141c2830d75 0x213435d4285850a 0x3f613580fc8757) (w 0x1aea07ac0f50d75 0x37c35d40e381c6 0x39e07386ba81bf 0x1aea077c0ef0d75)) (q (w 0x3ec35d427784ee 0x9e613c86ba81f7 0x1aea0d7c1af0d75 0xa5c35d4295852a) (w 0xb5e16b86ba852f 0x1aea16cc2d90d75 0x6d435d41b18362 0xaae13582aa836b))) (q (q (w 0x6f20dbc26b036d 0x9d435d41bd84d6 0xb8617086ba84eb 0x1aea222c88f0d75) (w 0x86c35d44dd9436 0x16be4d586ba8437 0x1aea2e7c9590d75 0x2b4c35d45d79116)) (q (w 0x1a8650c86ba8cff 0x1aea355cb750d75 0x2d6435d436986d2 0x1ae63b886ba8d5b) (w 0x1aea371cb2f0d75 0x9ac07f46f3947e 0xb9613582e481ff 0x1aea389cbd90d75)))))))) (q (q (q (q (q (q (q (w 0xb7435d42b5856a 0x1ca64b986ba85bb 0x1aea396c9030d75 0x9ac0b546778cee) (w 0xcde19b86ba82d7 0x1aea044c26b0111 0x21bc35d4005800a 0x8e01186ba8ee3)) (q (w 0x1d6a3bbc7ad0d75 0x9ac2ae475b84d6 0x191613586448abb 0x1aea3cbc7970d75) (w 0x2b2435d4345868a 0x1eb647286ba8f3f 0x1cca0d9c1b30d75 0x221435d426b84d6))) (q (q (w 0x213644f86ba8e67 0x1aea004c0090d75 0x279435d486f9262 0x221645c86ba9103) (w 0x1fda2eac5d50d75 0x2d2a35dc7fb0a82 0x2604421488b823a 0x53c036886e911f)) (q (w 0xebc246486f8296 0xebe2ab8587109e 0x2012246c557114d 0xa0a448c6bb0002) (w 0x15b62b6819d0576 0x59244fc2d70505 0xb044c74165883e 0x123612f848c914f)))) (q (q (q (w 0x2092454c547105d 0x14d45c442418482 0x2174080833a9157 0x219c4b8433b90fe) (w 0x150c3f348b991e2 0x54016801691af 0x191407e8887081e 0x108a016c8bf1626)) (q (w 0x221c0b1837b0922 0x4a0b1c12f063e 0xdee1a78887145e 0xf5425d85c10319) (w 0xfe40b1837b081a 0x58e45f85511626 0x221c00b84910059 0x22fc00783450166))) (q (q (w 0x4ac1bd400f82c6 0x3841b383f9063e 0xb645f81331782 0xd3c1bd80451481) (w 0x3dc2a187e7117e 0xfec016800f01ca 0x210417f82b8801f 0x1f2439388430e92)) (q (w 0x8dc0aa402d8e0a 0x2b45ae81830b1a 0xbfc2ab84f909ee 0x1a242b684ca815b) (w 0x2b4324416390ce 0x155c5e340ad8aae 0x21840568265046f 0x188431185f30d9e))))) (q (q (q (q (w 0x221c08083a10802 0x13e417f84c3106a 0x120c20d40ad89ee 0x9940e3815511c6) (w 0x2b414585a90a76 0xfa40b184f909ee 0xc8c01683a10006 0x20d4212810107fa)) (q (w 0x115c39381270e0a 0x2cc59588250986 0xbfc22a88410aae 0x152442188870e92) (w 0x111c00b85430f92 0xb600784530aa2 0xb42ee88c71481 0x49c38281010d26))) (q (q (w 0x111c00b8543110e 0xb600a800f08a6 0x1f0c4188a4d13c5 0x1154212802d1066) (w 0x15342a4855108ae 0x2e1c468402d801e 0xd82056c3f706b6 0xf54016812f008a)) (q (w 0x1162a88347110e 0xd1c056888906e5 0x114099835306ce 0xf54016800f092a) (w 0x341908614808b 0xf5402280130ede 0x3c2238453005a 0x112422c8692801f)))) (q (q (q (w 0x1161528a24805b 0x1e2c0b584e30fe9 0x1fec02287fb18be 0x2ce15d8a04815b) (w 0x22da097c0010829 0x65a0aac8f1115a 0x58e1b6837508d6 0x65e35885e50981)) (q (w 0xae6036812b0291 0xc3c5b282af03f5 0xd6e17a86330c46 0xdd612f82c7168d) (w 0x10e40af816f0959 0x11ec13188e30bd6 0x21d430687ef08fa 0x17742ed85ef10be))) (q (q (w 0x2a9409b82cb057e 0x1a1405c87d3100e 0x1c7425b86cf0faa 0xbd405c89cd05ea) (w 0x14ec1f781fa82bf 0x217c145860d055e 0x8442ee85db115a 0x1fc45528137139a)) (q (w 0x59c40380b901f2 0x14fc4db880e82df 0xac11081b683f7 0x98e26984cf07fa) (w 0xb24163869b1019 0xafe59587f0855f 0x109440689fb13c5 0x133c1fc87bd0ae2)))))) (q (q (q (q (q (w 0xccc2aa854511b2 0xb2e3f882bf01f2 0xafc16582791281 0x150456d42bf8fe2) (w 0x7144c842cb8f1a 0xfde425836286f7 0x200a206c4e31005 0x202c09980670596)) (q (w 0x71449b873c80cf 0x20341648541100a 0xa942a287bd02d6 0x19c2d1878d0aaa) (w 0x19e4058c5f1016 0xb2e3f8843313e9 0x105603389f51001 0x105435f84330fe1))) (q (q (w 0x20044b480671002 0x2364405441580ce 0x202a20ac4150837 0x105620a880d0a26) (w 0x7143da89b30c51 0x150440284150f1a 0xa9427344239016 0x1b6c0c2871d11fe)) (q (w 0x11f440582ff0846 0x202c56a80671002 0x10e629f880a8847 0x106e40684230835) (w 0x27ea211c5451015 0x1ed41c386db030a 0x71443286cf0c66 0x203c59a84230f7a)))) (q (q (q (w 0x1504402841b0872 0x1e3403388011016 0x2d5220dc73d082a 0x10cc25882c90142) (w 0x203c0b589c48143 0x201427188030872 0x19c400880b0a82 0x2032211c4150f1a)) (q (w 0x202c21182a509ce 0x21940e283f288d7 0x24fc49187bd05f6 0x21bc350880f0202) (w 0x1504402846b0872 0x10543c680671002 0x202c21182a50836 0xfce075815080cf))) (q (q (w 0x16e220ac0ed1655 0x22ea20dc2d30876 0x21043a4841b08f2 0xc8220dc8190e4e) (w 0x108e1b1835900da 0xc841af807f0eb5 0xccc26e87cf0fd2 0x149c0f944398532)) (q (w 0x13741318893054e 0x1fa43e782990846 0xccc036835f00a2 0x19c05c841a88d7) (w 0xd7c226834f08d6 0x137421c806d0026 0xefc2128b2b082a 0xf241ea8b010722))))) (q (q (q (q (w 0xccc3e782990846 0xce423442998fd2 0x1a440e587c88673 0x1c9c40582d300e2) (w 0x155438288411032 0x2504291819d03d2 0xf5402a8299099e 0x204322840f0666)) (q (w 0x10742268b2b004a 0xf541ec83c90672 0xccc1af83590722 0xce2038c4250532) (w 0x1b5c19986250b86 0x12fc04f8530869f 0x960128b2a8723 0x210a207c1e7036d))) (q (q (w 0x206439387c9091a 0x15442a487051082 0xd3c00782990a86 0x13d4098434f801e) (w 0x79c2df852d0d86 0xedc5cf81b7009a 0xec41aa8357004a 0xd3c03884250666)) (q (w 0x67439382990e0a 0x151c021404d9082 0xd2449388190d22 0xfa442082d3009a) (w 0x202c3938071084a 0x103c296404d869e 0xac1db83b1173e 0x13fc10c8089069a)))) (q (q (q (w 0xccc02685c31656 0x202c14c870500e2 0xae19984d3069e 0x136199803904c5) (w 0x1a3c27f859d0a51 0xd541ab83b7009a 0xd3c01585410762 0x2caa015c33300e2)) (q (w 0xfe414c802b04d6 0xf241a5402b8666 0x15543f3404d8026 0xf64291808103d2) (w 0xd7c1ac8941099e 0x1fa459580e50642 0x1184227804d0532 0x1c6199802b1602))) (q (q (w 0x113c038802507ed 0x96199802b1602 0xae01280f91655 0xd641fc83d50671) (w 0x1fa4190836f06e6 0xac19980250f3e 0x1341e788088057 0xcdc199802b009b)) (q (w 0x1b145c8402b804a 0x206436f87990e0a 0x6c413c85230aaa 0xefc1ec8941099e) (w 0xfe405c84251012 0xac31383791656 0x1fa4012879f066e 0x20c2012c2990666))))))) (q (q (q (q (q (q (w 0x714454402b89e2 0x15d433a85ce80e3 0x39628e852c8113 0x202a0f3c2d30bd1) (w 0x7e418941e99826 0x9ae50585fa84c7 0xcce3c780b10f31 0x181a19bc59b164d)) (q (w 0x1e6219cc5b30f46 0x2c643cc43498a86 0xbcc08e83748697 0x21444868994869f) (w 0xd2c22a84570f36 0xd243c687990e62 0x1e4c27888de8697 0x1e641a4878d0a82))) (q (q (w 0xec62a2879886af 0x21fc06781a50671 0x9c314840710e2 0x1e441878117023e) (w 0x5ac163837504be 0x1e14450859d0476 0x27a41ab86ed0762 0x1e1c3ca83ad0f3a)) (q (w 0x15043c983490f1a 0x1e641a5878f0162 0x15545b682a8819f 0x1c440b5c59d0de6) (w 0xd2c3c780b1019e 0x33e3cc85450f32 0x15043c984f11329 0xce61a4878d0f32)))) (q (q (q (w 0xd2e2be82771485 0x1e3c5c984550552 0x1e642ce87850672 0xee429443398dda) (w 0x13fc57a80c10766 0x3063cc859d019e 0x21fc3d587a30c05 0x2624314801f034a)) (q (w 0xb1c187887106ea 0x8ec12f802704be 0x1e140b583390e22 0x14fc2a2879d1142) (w 0x1e542ce80c10f22 0x1e4c1a4878d0f0e 0x33c23687990a82 0x9b41e382c2803f))) (q (q (w 0x16fc334887b1622 0x1b3c36581c90c46 0x22842ab884f12a2 0x1e341f487950f3a) (w 0x1e4c067846d0692 0x1e6c3cc82c90a82 0x14fc3c2825f003e 0x1e6409985450476)) (q (w 0x11b43e3879c8183 0xd243c68785019e 0x7c3cd80c10dda 0x1e642a287990a7e) (w 0x188c3f58c4a8183 0x28044a886cf0392 0x1e1445082c904be 0x1e3c2d180c0819f))))) (q (q (q (q (w 0x7e3cc801f0162 0x2bd2060c19309bd 0x33c152416b8b3a 0x150c51285450f1a) (w 0x1e6c05885570f1e 0x160c262878702d6 0x237a067c6ed0f32 0x1e6c2a1878d0f8e)) (q (w 0xed4067879902d6 0x1e4c2a08798819f 0x33409140cf819e 0x120c245836a8247) (w 0x9b62d08b228327 0x1e341d689170f39 0x4ba067c0cf0692 0xb1c20342c3946e))) (q (q (w 0xd5e58d8aea8673 0x2c400f8543120d 0x1ba409740b18f32 0xe941648302875b) (w 0x30c0e48c4a8607 0x28f4588892f0d86 0xec6164825f0e1a 0x2304376811b0e61)) (q (w 0x15143c288a10762 0x26542ab8a250b46 0x1e642a087930a7e 0x1e2c3c3812f07ba) (w 0x33c21284c5003e 0x1e32058c0b10f1e 0x254a058c0b10692 0xb240988b550992)))) (q (q (q (w 0x762067c8670866 0x46e2a085a306ee 0x112c0ec84930971 0x2f9a1b8c3d506e2) (w 0x46e058801f0236 0x116c25c853f0939 0xf541b8811b06da 0x168c2a089070162)) (q (w 0xccc1a4801f0f32 0x2c600f8349120e 0x10fc1ee80c71325 0x22943ce411b825e) (w 0xf742de899f054a 0x4199879910a2 0x1c4400f878b025e 0x1e2c08d86ed0162))) (q (q (w 0xd260588711003e 0x1bb41a480d30089 0x419987990236 0x2c4388801f0f16) (w 0x1e64266879911be 0x11622c88f4803f 0x2c635785410799 0x1aba069c58f11f9)) (q (w 0x228c3a443338922 0xdc617b87488693 0x15aa1d8c8630e79 0x2ad43dd43b393b6) (w 0x1ffc000880e876b 0x22b44338854876f 0x14ec32d862a8773 0xb8449c830f132e)))))) (q (q (q (q (q (w 0x289a1e6c2f50576 0xaa42aa43cf8b3a 0xfde2cf81db050e 0x10362a0840d1009) (w 0xfdc1e58089144d 0x103427f816b1296 0xfde2ce80670ece 0xfdc206c039003d)) (q (w 0x151415443f795aa 0x76c2ce840f8aaa 0xf3a20dc067082b 0xafc002880f079a) (w 0x5ac2128767004a 0x200403386f9007a 0x15143de81c507ee 0x5ae2a088050836))) (q (q (w 0x7c2ce828d0aa9 0xabc2be42bf82d6 0xabe15f859d0576 0xabc1fb81fb1001) (w 0x16742be41fb857e 0x2e6c1d887bc855f 0x7ec3f8816b003e 0x132a15fc0670df2)) (q (w 0x197c556868d064a 0x43423d8a730fa2 0x197c34684ca821b 0x57a1e6cae5064e) (w 0x13d41e6810d02de 0xbd442b857b033a 0x9fc48f827d0172 0x201c26182bf051a)))) (q (q (q (w 0x2e6c3de859d0fa6 0x1504402816b003e 0x19c37c81fb0fe2 0xabc21283f71002) (w 0x289c401410d8576 0x4362ce82bb021a 0x57e27f8393099d 0x2364267832306ad)) (q (w 0x1fc403386f91002 0x1c5c2288a9282df 0x2bd40af816f0e3a 0x1ef41fb859d09fe) (w 0x7ec0b5801f1736 0x51c2bd415f821a 0x5ac00f859d0ece 0x17744848034828f))) (q (q (w 0x33442d81550c2e 0x1d94601866e806b 0xa3413f83ab0cee 0xe840a38577006a) (w 0x201c23284511526 0x5ac00f8b9b0f7a 0x19c37c81fb0fe2 0x10940af8803021a)) (q (w 0xc941938966806b 0xbd41ab8857154a 0x14fc40740c7818e 0x1c74063c0c7028f) (w 0x1f4c4038425006a 0x5ac00f8b9b0f7a 0xfdc40080670df2 0x1fc40af8803021a))))) (q (q (q (q (w 0x10d4063403583f6 0x2e6c3de87d3100e 0x7ec3f8816b003e 0xfdc40080670df2) (w 0x31e0af8803021a 0x31c38e83b105c1 0x7ec3f88035055e 0x2e6c3de80670df2)) (q (w 0x60201ac16b003e 0x1b3a063c48b0116 0x298c2c4410d8bea 0x57e01a880a82ab) (w 0x7a0b5c1f5003d 0x37c140416f8362 0x4fc37187e68363 0x7d606f827e827f))) (q (q (w 0x7ee093812b0fcd 0x7a157c553025d 0xecc588406b80d6 0x1f0215fc8f110ce) (w 0x3b42da43258532 0x11343b2804c86af 0x7c60f8801e809b 0x20121d5c2190af9)) (q (w 0xf5448943b18a82 0x1162d080448767 0x1da21e6c3d90e15 0x161c2858531048e) (w 0x217c31186290d9e 0x195c2ab82f5051e 0x168c33c81c50a7e 0x4441ea87790a82)))) (q (q (q (w 0xf3e18f801f0cde 0x1cba1fbc51f0a51 0x235c3378019121a 0x14fc3f34019863e) (w 0xe4207834a8837 0x168422a8779144a 0x106c32b80190efa 0x6618f83670266)) (q (w 0xe42a283cf0ce1 0x193c3bc8367025e 0xc7c46b866f0032 0xd2e2a1866e8033) (w 0x19bc18f85430ef1 0x103e1b3831e879f 0x1de220dc5450ea9 0x19e220ec7810a7e))) (q (q (w 0x6434f85410836 0xc7c20e840f079e 0x235c33740198fce 0x6426a8642863f) (w 0x1dcc2a087e6879f 0x1a7a1e7c651079e 0x14fc32b84f10072 0x15045cd86790ce2)) (q (w 0xf3c46b866f0ef2 0x82201cc65106ce 0x2c4289801f0eb6 0xde41b980190d5e) (w 0x1374328803906de 0x13c432b40b18032 0x14fc32b43cf8ce2 0x95c3388839081f))))))))) (q (q (q (q (q (q (q (q (w 0x641fc8545084a 0x194435780b10d06 0xe41b9837906de 0x235c47940b1863e) (w 0xdbc32883790162 0x1ce201cc03906e6 0x4ba058c67110c6 0xd9409742578cba)) (q (w 0xd96557812e863f 0x121b9c8b3025d 0xf9c0974005804a 0xfe6274869887cf) (w 0x1dda20dc00f0fb1 0x13a4547441d8592 0x10e617a88788847 0x20ea21fc2c91171))) (q (q (w 0x104097445188ee 0xe461ed83908083 0x7a044c5770111 0xf6e2aa82a7854e) (w 0x7a12cc259003d 0xa7400f41ad835a 0x96e12d801e853b 0x7a12ac255003d)) (q (w 0x1f400f407980f2 0x1fe03f801e80fb 0x7a039c073003d 0x6bc00f406f80de) (w 0xa6e14d801e835f 0x7a14ac295003d 0x73c00f41cd839a 0x74e0e9801e839f)))) (q (q (q (w 0x7a03bc077003d 0xa3400f41d183a2 0x7b60f6801e851b 0x7a0f9c1f3003d) (w 0x76c0eb401f83de 0x6e60ed81b883af 0x2020dbc1db036d 0x76c154408183b6)) (q (w 0x76e0ed82aa83df 0x6da154c2c909b1 0x6de26784d30442 0x64190807f06bd) (w 0xa5c3cb41ff83fe 0xaae1538a248443 0xa940dbc1b70411 0x1f9c2a086790032))) (q (q (w 0xb3c62d41ff83fe 0x19bc190c3ad0413 0x10cc2a285430ce2 0x1a7c38186570c9e) (w 0x7fc2aa85a30b2e 0xdbc01c85630032 0x4cc3f3836706f2 0x1a0c4ce803883ff)) (q (w 0xa74058435f83fe 0xd7c34f85a30aaa 0xd7e16489e28163 0x7fc00c80fd07f9) (w 0x18da07ec01911d6 0x15141e7436795c6 0x7fc34185550b2e 0x3f434f85410cf2))))) (q (q (q (q (w 0x103a1b7c8d70cde 0xa7433883798dc2 0x3f434f81ff0d06 0xdbc46b866f0072) (w 0x642a08679036e 0x2c432740fd8fce 0x2c60ff868301fa 0x19e207ec3070721)) (q (w 0x1f9c2a080b1036e 0x3f404040b18032 0xa341b18b1706b2 0x7fc00c8a2507aa) (w 0x662d185410162 0x7fc34183790071 0xe400c869e8073 0xd2c3f389190802))) (q (q (w 0x29b430540198fce 0x20603f81f28073 0x2c614d807f03e1 0x62046c3d50119) (w 0x11f459d40fd83a2 0x96412a820c836f 0xd2e2198130860f 0xcca1b7c07f06c1)) (q (w 0x223c3fd4333892a 0x4a400c43799016 0x620a7c639029e 0x128a03bc07700de) (w 0x21321c8c61110be 0x1e40c743ad835e 0x250a03cc14d0296 0xb3c58a432f865e)))) (q (q (q (w 0xff62ce83da879f 0x103e0b5852509a1 0x119607781af0509 0x7c051821f0379) (w 0x2b0412d804b00a2 0x2072025c00707b2 0x314c0f8421f9292 0x14fc10f446982d6)) (q (w 0x6210fc5450f7e 0x208a092c129024a 0x11ae1268a9113aa 0x20621c6c38d07f1) (w 0x6b40b5421f843e 0x11e0e78047041a 0x6b622c84490b29 0x249429482550a3d))) (q (q (w 0x11660b78b608893 0x96628182590a65 0x80e35982030031 0x62023c04703d9) (w 0x3600b8013001a 0x1bac58484990926 0x5e10f88008027 0x11c0b580730031)) (q (w 0x3ac16e889f04aa 0x11e0b788c10362 0x6216ec1890da5 0x2e00a800b0022) (w 0xa6c008c93d029d 0xca200ac18700fe 0x20b40c483610896 0x53e00583d700fa)))))) (q (q (q (q (q (w 0xfba194c18707e5 0x10cc45688671346 0x1fc460832887e7 0x7c402884688897) (w 0x2dec168834a80a3 0xe261c483f8891b 0x2d542b7802105a1 0x86219886707e6)) (q (w 0xd2c5aa8a6b0711 0xb4616488670866 0xc2d988990209 0xb240ee4105850e) (w 0xd2e226800c83bb 0x7fa1c4c16f003d 0x3cc5a140f181e2 0xfce03f894483ff))) (q (q (w 0x604057c0af02b9 0xc04471415d8306 0x98450f4181942a 0x2be057818284c3) (w 0x9c51a83c10c15 0xc0617a847b062a 0xec18788cb0245 0x89c0f2412385ea)) (q (w 0x14442c58a350d9e 0xc020f2c2f508f6 0x17d40ae4227942a 0x60451a86cf0456) (w 0x101a0aec1f70a1e 0x89c27241238246 0x109c5eb88e30d2e 0x97c3f288350862)))) (q (q (q (w 0x100409182bd058a 0x139452c80268247 0x48c0f2860f0d2a 0x1f242a4825f1086) (w 0x1f9441a8431084e 0xeaa091c5430aa2 0xd341e482e30a46 0x1f2420383610576)) (q (w 0x1e2405c897911ce 0x210c1fd81730aa2 0x1fec212800b0a92 0x210a091c5430246) (w 0x1c9c043c549010e 0x2efa091c5430246 0xec54c41e58212 0x48c42082c90e92))) (q (q (w 0x7de29f87fe8247 0x1b22091c5430245 0x138c4124227857e 0x1fec54d80250457) (w 0x61449543018246 0x188c5e28a96862b 0xaf450a87a70d9e 0x1f9401d82fb058a)) (q (w 0x48c2a487491086 0x2a6c1808431084e 0xc0647f87428247 0x75a091c5430245) (w 0x138c27742398472 0x206400787fa8757 0x18aa1fcc1230a86 0xe7c18583230ba2))))) (q (q (q (q (w 0x65c36f817504a2 0x14141e881450576 0x1d2435782fb11ee 0x168438288cd0ec6) (w 0xb6c1838752828b 0x23343b186af11ee 0x5140bac00b0b42 0x48c40c83f9028b)) (q (w 0x2a6a16dc543084a 0x291c1398217142a 0x18a4315887f11e2 0xbec45782ed04c2) (w 0x1c1406687e50e92 0xfe421e842d0592 0x2a642a182db1082 0xf4419942178a86))) (q (q (w 0x9862d08197097a 0x125c4218557121d 0x9ce164874908da 0x2a8c01f848b0e49) (w 0x101c49c84ed131a 0xbec2a887c904be 0x12f42cd88430aae 0x98442082c904e6)) (q (w 0x61c3f2831d0ff6 0x48c40c82170e92 0x3210bc543084a 0x16841e988cd0ec6) (w 0x16842a683f684e7 0x141413084b3092a 0x233a16dc2730666 0xb6a096c101025a)))) (q (q (q (w 0x9cc199804505ca 0x85c21282db8b06 0x48e09185431032 0xb962a883c70f91) (w 0x1c9c0918841106a 0x150c54c8543042e 0x85e4af87fe8247 0x7ea18ec48b11c5)) (q (w 0x113c006439f80e6 0x6dc3a443c788c2 0x12b21e8c123036f 0x18c434284a70606) (w 0x17742f085e310ce 0x210c1e88a9687a7 0xf4640c87050a92 0x21e39380871031))) (q (q (w 0x173a106c00b0419 0x2c33f43f78016 0x101e005869287f3 0xcaa002c00b0009) (w 0x2c011432b8016 0xb6005802c8047 0x239a044c00b0111 0x2c02344278016)) (q (w 0x2e0058306808f 0x106a183c7590e91 0x16844668753080e 0xb6016840a8837) (w 0x65c20d825b0319 0x102e1e885a107aa 0xd7e091835f152d 0x1f243a4839102e1))))))) (q (q (q (q (q (q (w 0x21041af88430a96 0x3c3fd80cd0816 0x5d21c8c70507a2 0x5d61c883d108ba) (w 0xc1e42082c9060d 0x48c2a4884302ea 0x20bc3ba8a9682eb 0x5d400787fb0a9a)) (q (w 0xf442a488430e4e 0x1fec22e814482eb 0x5d42a48843001e 0x1524421830707a2) (w 0x107c2bf41458246 0x221c2f282da82eb 0x1fec3938145025a 0x2102043c087001e))) (q (q (w 0x20d4421808705ca 0x832043c5490e4e 0x13fc171412d8a36 0xdbc1c7834d05b7) (w 0x1fc06e80e9084e 0xd1c1b740dd96da 0x44c2d640e98792 0xf0c2ec41138232)) (q (w 0x299443a84a90c52 0x2092171c47d05ea 0x242447442db85b6 0xc9c308861710fe) (w 0x44c35282db151a 0x1f9420882e30232 0x11f417a825f106a 0xec15e82c50576)))) (q (q (q (w 0x14b2089c9011082 0x1f9c0b0800b0a42 0x14144618331072e 0xd34357849b06c6) (w 0x48c18a86df0226 0x3745b687fb0f92 0x3a4553803b0576 0x15443a489011082)) (q (w 0x210c0a2807f010e 0x1f542ec40dd9032 0x18a436786df0786 0x21d41ad817d0952) (w 0x37408081fb14ca 0xaf44208603154e 0x240401382bb058a 0x210c17a847d0076))) (q (q (w 0x59c41a87e50246 0x15443a487c904be 0x5140748819010e 0x24f421340278a92) (w 0xf640c2863906c2 0x18a43da86df00f6 0x7140ed893310be 0x514043828704be)) (q (w 0x1f54574818081bb 0x18c4286887f0d02 0x9445a68ad90c52 0x2a5a089c2fb08fa) (w 0x20bc013884301ba 0x117413040278a92 0x3741af884081bb 0x210c0438145030e))))) (q (q (q (q (w 0x9e2a680270a92 0x1fca043c2bb11f1 0x114c00640dd8b76 0x48e18087228233) (w 0x1d3a0a2c5450f75 0x58617a82c903ba 0x1bc20bec07d04e1 0x267441841818a8a)) (q (w 0xb240f241858fee 0x76e12f87fd0e76 0x20c2013c543004d 0x7963e181dd8826) (w 0x1d22130c4e30f81 0xb6e1648271921a 0x4da171c88b0e91 0x9c0f442a98552))) (q (q (w 0xb96163861a83d3 0xd0442e848f10a5 0xb244c1875d0c22 0x2941c64301825e) (w 0x16e421f86310632 0x4f42ee85e111e2 0x1154136413d8592 0x3064405430791fa)) (q (w 0xc1c60a4319804e 0x202c04883e0864f 0x31416380270123 0x1c9c18c88430e0a) (w 0x202c19388408663 0x10dc1fa432788da 0xd1e02b87b906d6 0xc9c16480910e09)))) (q (q (q (w 0x24618c8843004e 0x242193c4570d4d 0xc9c3fd8705019a 0xc6442181e91032) (w 0x98a048c46d0662 0x12ac5cc85990856 0x185c47886810c56 0xbe417780a50c22)) (q (w 0xb92052c2c70322 0x202c39380911416 0x11fa0c8c705004e 0x176c3d9838110ba) (w 0x55c17d8bf9046a 0x15820abc12f0216 0x16cc301883f0a1e 0x1d220f4c05d0b5a))) (q (q (w 0x59c41a87e502ae 0x9c40587050322 0x17ec08887c882af 0x210c54482bb0a96) (w 0x202c048870502ae 0x9c42088fd08c6 0x9ec11141578322 0x189462288430e92)) (q (w 0x55c40c83070b42 0x9c42088fd08c6 0x18f20abc1910122 0x93c315896d11e2) (w 0x16b42d9860306ce 0x202a02ec2c900ba 0x244382802704d6 0x2e820abc1570592)))))) (q (q (q (q (q (w 0x217434287b9094a 0x176c2f187b30686 0x7a2131c13b10b2 0x17d40c141e980ae) (w 0x2e9420480330cda 0x98c16282bd03d2 0x1d2408582fb0076 0x1f942ae882f09c6)) (q (w 0x2ec0648091106a 0x3343fd8025104a 0x9c405884302ae 0xf041a340338e0a) (w 0xb6c420409193ce 0x9c40588430066 0x60e52187fa8067 0x1d240c189b91081))) (q (q (w 0x202c42180331032 0x55c06680b9004e 0xdc43e440338e0a 0x118c54482bb0a96) (w 0x1fec0c880271016 0xcc3828157019a 0x1424048885882af 0x1f242a580328123)) (q (w 0xb24382874905ee 0x9c40581571082 0x55e4a685848067 0x9c42183491015) (w 0x16cc270858a8307 0x2fc01f855f10fe 0x2a8c31481a7034a 0x21c419c838706ea)))) (q (q (q (w 0xbd412f82c70b22 0x2fe07080f0807f 0x21043938b6d0ff5 0x1d2448088ff0082) (w 0x9c40588350fca 0x25d2070c8430066 0x1d22078c43b1156 0x118c54482bb13e2)) (q (w 0xb420c8c80b11fa 0x19f4114824d0346 0xd944bf874712aa 0x68e09782c90866) (w 0x238c4ea855b130d 0x64442041a58c1e 0x1d241a7888b0e4e 0x97c013880b01c2))) (q (q (w 0x22f415741918f92 0xc0c0fc86bd06fe 0x2c9418984ad05d6 0xb24219862b0cfa) (w 0x69e23a846f025e 0x219c4d280cf0919 0x10cc25880d50592 0x98e60e812e8453)) (q (w 0x386070854b0321 0x202c393834f0e91 0x21020c8c0270f92 0x9c40581d51116) (w 0x38440c8033030e 0x9ac0e1884284d7 0x1884311866b0d9e 0x105c08087490ebe))))) (q (q (q (q (w 0x2064019880b0ff6 0x4ba0e1c02701c2 0x64403f81c305c6 0x1f2401980271016) (w 0xa4c18281bc8323 0x9405f81d10162 0x202c42182c30ff6 0x1d2400a8727004e)) (q (w 0x64414d8029029a 0x2064019807f0f6e 0xa60c8854b01c2 0xa44421833706a9) (w 0x1fec0f882c303a6 0x1ad40948335005e 0xdbc39387490052 0xf5403f80150f6e))) (q (q (w 0x9c40581910536 0x5607088190066 0xa662287570dbd 0x23f2058c2d304e1) (w 0x31143ab40bf88aa 0x4a60c5859b0dd6 0x64642088e10e91 0x169a0e1c8e11081)) (q (w 0xb1c12882fb04ba 0x5447e8025104a 0x9c40588430912 0x70c36f87270e92) (w 0x202c42180150e92 0x6420e1c6df004e 0xcc36f81c30466 0x210c0708819002a)))) (q (q (q (w 0x1c9a0c8c0271016 0x34c420880b0162 0x38440c81910316 0x2c642180270066) (w 0x52405c81a11739 0x91c12480830d6a 0x16fc433830d0426 0xbec36786c90c66)) (q (w 0x60c3e482c91492 0x21042ab80b10e92 0xf5c03d818b01a6 0x20d43f288430322) (w 0xcc00a80271016 0x202a041c0e11032 0x9442a580270d52 0x20c3938749002a))) (q (q (w 0x3fc0278736802b 0xe6c1c98095079a 0x1d5c0ea8163188a 0x1ec0c5812911aa) (w 0xcc1ea80150dbe 0x38440c80830b36 0x110c60d8b08802b 0x166c00a804f830e)) (q (w 0xcc07088190106 0x1c1c14c8826802b 0x79c34887cc8067 0x1be2041c43b05a6) (w 0xd4406409580ce 0xf4c5d2813a806b 0xd0c485843707ea 0x302058cb050592)))))))) (q (q (q (q (q (q (q (w 0x1a7460281c90a2a 0x2ef430088e30b5a 0x207a060c4c304be 0x4c460286c30c46) (w 0x97c21b84f70376 0x38619286f081a7 0x207207fc11109d9 0x204a094c7ff1392)) (q (w 0x4842014131830a 0x1940cf4121880a 0x17144fc861908d6 0x16ac315861d0bfa) (w 0x1b1c0e282290b66 0x267416483dd04be 0xc02032c0d50186 0xbdc001861117b6))) (q (q (w 0xa1c12f89830222 0x10b421e83dd0592 0x15143e241498b76 0x7144d6817082c7) (w 0xafc309418384be 0x155c2a287bd05ea 0x1fc400a80350592 0x540138147004e)) (q (w 0xa7403a87bc828f 0x5401a8a21144a 0x1d60a383e9004e 0x616512854503dd) (w 0x51c1f480751442 0x4cc00a8027006a 0x314477871e80eb 0x206a0a3c1370172)))) (q (q (q (w 0xd443f9814701fe 0x188c2f0866b0d9e 0x44400a822f0c42 0x2e4043414780ea) (w 0x1cac23188ef0afa 0x44412f88450bce 0x21e00a853f00ea 0x21c3ff853f0029)) (q (w 0xe840604087828e 0x10941e380d312de 0x20a417883fb0162 0x1cac05c80c90176) (w 0x943f189ef160a 0x20f440e81e70552 0x4442a080031066 0x5429f801500ea))) (q (q (w 0x51c043856303b6 0x73c0de801e810f 0x1dc00c81fd04aa 0x940b981070656) (w 0xb9408780a4803f 0x1f0400f8715018a 0x1d40018477004a 0x1f2c5d387bf0f8a)) (q (w 0x29604380150f76 0x4f402ec09700b9 0xc402580b90daa 0x1e2403b801907f6) (w 0xbe4177802501ee 0x1a444828715084a 0x1d4001847713e6 0x2945d382c90f8a))))) (q (q (q (q (w 0x5404387bf0f76 0x25e15f861c810f 0x296164822f0aae 0xaec05c86651645) (w 0x1d422a857d1486 0x1ffa083c0150282 0x54083853f0ad2 0x41e03a8111010e)) (q (w 0x2e40628a0907f5 0x1d429f80a5189a 0x7da052c2c9002a 0x5403a811109da) (w 0x2960438107014a 0x2c8c23682230e69 0x290c2be80b90576 0x5429f87cd08aa))) (q (q (w 0x3144df881a818b 0x2943dd853f0f9a 0x5403a8087093e 0x522043c0150a8a) (w 0xfa43df813101fe 0x1d4097899d0002 0x3182052c0150a82 0x3341ee83d513ae)) (q (w 0x21c052812f0592 0x21e00a854500ea 0x3163e588731035 0x3142a080ff0f85) (w 0x5403a80870b3a 0x10dc02e8420819b 0xbbc17c82c90d22 0xfea02ec477120a)))) (q (q (q (w 0x12c36a805d0172 0x1e2403b80190062 0x1c54212802501ee 0x1f143df80830d22) (w 0xc2cb80ff0f76 0x168c06282c9014a 0x5403a80870b3a 0x2441e24031819a)) (q (w 0x1804060865513ce 0x3405883a101a6 0xbc449482e71052 0x2e406480bb004a) (w 0x2c144f78b470e56 0x97c08885e70552 0x2074419883d0592 0xc44d387ff0f9a))) (q (q (w 0x165c2a08003014a 0x1d400a80870b46 0x2cd2018c0150a8a 0x139c0f2404b804e) (w 0x98202ec0150a82 0x13c40d187bb004a 0x7bc02e807508ee 0x206a041c0310266)) (q (w 0x94408408789ce 0x20c02e8a2509c6 0x54099803103de 0x1fcc1d580dc8123) (w 0x24451288150f7e 0x7bc02e8083010e 0x1760188133002a 0x20e02e8bab0029)))))) (q (q (q (q (q (w 0x14fc048c0251051 0xc400a805d09c6 0x14fc09440838106 0x20c00a805d00ea) (w 0x4cc00a81ef144a 0xd040ab40318062 0x24202ec4850a1a 0x11bc284407589c6)) (q (w 0x542a280308107 0x9bc3d4895c8063 0x23bc41840a584be 0x1d0c091890101da) (w 0xc400a85410dfe 0x23fc5b687148163 0x2ee00a85450e6a 0x28041648557044d))) (q (q (w 0x31601286fc8183 0xce06283fd0065 0x1c2401f801f0dc9 0x1f841fe859d0e02) (w 0x211200fc031002a 0xa1c00f80c987d6 0xc40198027012a 0xff43e5401f802a)) (q (w 0xc400f81810a8a 0x16fc052401f802a 0x280408b811f0d9e 0x1c24062803f08ce) (w 0xc404a87e10e02 0xdba019c2c9004e 0x1fc0b580510a4e 0xa9c1ed80c10086)))) (q (q (q (w 0x542a082870066 0x1cd2019c04b003e 0x29dc480803f8a8a 0x54025801f0066) (w 0x5144fe8466803f 0x25400a801f0ffe 0x5429f80270062 0xc420a8706803f)) (q (w 0x2c44194033802a 0x1c82025c0150a82 0xaec513857d08c6 0x23c43148591014a) (w 0xd0c08b861d10be 0x2445b584671266 0x9c018809504be 0x542ce801f038a))) (q (q (w 0x32400f804b09c6 0xc40138095050e 0x151405d87cc8097 0x54025801f0066) (w 0x12e00a804b0d0e 0x542a081dd1065 0x2941bd8074814b 0x151407040758ac6)) (q (w 0x1d4058cc6b09c6 0x7c01880150096 0x81a025c0150a7e 0x162c44686d90a16) (w 0x18a436784e30f6a 0x24cc5a8885f0c46 0x1ffc23b82f506f6 0x71412f8027012a))))) (q (q (q (q (w 0x15043fb8031028a 0x7c025853f002a 0x1604521401f802a 0x542d18031032a) (w 0x142c15f8a288097 0x206c4c582c90aae 0xf5417a88bf0096 0x168c1558709004a)) (q (w 0x9c00a8031002e 0x163c0a18a428097 0x5c40d80870066 0xce0258015004e) (w 0x2442ab80971265 0x2940e282c904be 0x16c203ac04b0ac6 0xb2403a87f9139e))) (q (q (w 0x12c0198563014a 0x9c018801f012a 0x602019c0150a7e 0x5c01980b10556) (w 0x540138031003e 0x254423684b88067 0xbd40b08557084a 0xf540fb804b84be)) (q (w 0xaac05681c51036 0xcc3fb86f7028a 0x150400f80170b46 0x7e0138031002a) (w 0x1c043f08041002d 0x9c0188095003e 0x30c36385f88067 0x5c44ae825f0eda)))) (q (q (q (w 0x289414e870d0de2 0xf743f080330b46 0x5416485410dfe 0xc404a801f025e) (w 0x540188b69004e 0x1d60c280148067 0x21e33e87510dcd 0x1d400b84330142)) (q (w 0x7c09786fd0066 0xce0138031012a 0x4bc21980cf010d 0xc404a801f0066) (w 0x1d60138017004e 0x22b431d8a310c95 0x1204243861d0d4a 0x1b9c5c2875f0ed6))) (q (q (w 0xa74378825f0d8e 0xf743f08075144a 0xb2438085410dfe 0x25400f812f002a) (w 0x138c01980270062 0xc42a086ff0066 0x2840d34033802a 0x10444d882914ee)) (q (w 0x1f8403f814d0202 0xcc00a82a707ba 0x4bc21984b10172 0x7c0138031012a) (w 0x20f462d816280eb 0xb24219801500ea 0xc404a801f025e 0x1d600a853f004e))))))) (q (q (w 0x1504419854503c9 0x25400f8001002a 0x482043c0270062 0xec23b8a3d0b6e) (w 0xb241ee801514ee 0x10cc25880d50186 0x9c0188095025e 0xee03a8087003e)) (q (w 0xec0b0883d00c9 0x1d425887e1010e 0xc404a812f0866 0x5429f801f004e) (w 0x9c0188095043e 0x77 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,140204712960052),(4,138546787024920),(5,12483698728),(6,14631420108),(7,15101255893),(8,6789226065828391362696),(9,1153061707440627872),(10,2031669),(11,15034138720),(12,9798992004),(13,153933305790469),(14,1459212463857246217),(15,688181),(16,126035128831256813606764588),(17,1153060607593136180),(18,1876181),(19,1761333),(20,77380661411830275389988880),(21,623991297720490994134877134873),(22,76472970819354333479076048),(24,434201),(25,1245237),(26,136903559970902),(27,2535563673064448460006931931799569),(28,7748194942241065057763209997778960),(29,15033204789),(30,8412152194057900466201),(31,16710549534),(32,38387305919405101037404213),(33,139649050722388),(34,139103322087612),(35,1031410636598706216),(36,1751958533391704108),(37,5192853994421334705589833794134054),(38,9335079443522403868807),(39,9445881519998812528793),(40,69520577260744911948415016),(41,7932847631706153353351),(45,1261055727171215367),(46,4686022490507453284431),(51,14362550358),(52,936844939492425863),(53,84121834545192),(55,9195020328),(56,1148554248112644135),(57,84121834528808),(59,9799016488),(60,67706635002884023475404840),(62,9731907624),(63,10268778536),(64,828759099600740392),(65,563003285842878524),(68,9335047911177784369204),(70,127008694263944),(71,9961593115210722435078),(73,4422080338314117699579800034803847),(74,14362001432),(83,1544782504635187231),(85,3468235600881009205267),(87,47525620721578902731620967330032607246),(88,1121513408827826200),(89,995399430021554231),(90,4685909891718528237593),(95,1139547060267884758),(99,86442881931259165720920081),(103,15385147562959034818613),(107,279245718563242001),(108,20771337599837721755763337266649415684),(109,207993875794555023565875363844),(111,84122639949876),(113,86321663205428),(114,1062963875161702575),(115,117107988783156),(116,118211392774184),(117,86321931657268),(119,84122639835188),(120,4612122919274128392221),(121,117108257234996),(122,86321663090740),(124,117108525670452),(125,117107988668468),(126,824250550828695592),(129,1261054626988498963),(130,122414069795498687861932036),(134,3137823),(137,172881056756109266926182776045955352616977),(138,3579082725447514112020),(140,1013431426824708302),(141,391859900516638745),(146,100615582834820),(150,140203773083820),(151,8322211925),(156,841883854657747412419073966085),(159,74961333744809006574108724),(160,138555177050236),(162,136903425425462),(167,8302034750494611742760),(170,38387896201690913341390870),(173,9150157084788662091801),(174,211029054255711108461383086262315783094457576611635228),(175,16980295766),(176,4686035995256873721897),(178,121508518396059),(180,8782597832933994735695980168290329),(181,828759099466383400),(182,1441203012210237461),(183,125905154768936),(186,1139540462795194523),(188,8117288054694580748349),(190,123708212650024),(191,140754468700333),(193,38388006922683905430855700),(201,123315119551120690450546719),(203,77380587624853981290430624),(204,123709353599028),(205,1932183892480761948),(210,170158797699029966205144363584085859598365),(212,10773132750418941878293),(213,1144040757645844521),(214,1139534415615680718),(215,90718635196456),(216,828752501658509364),(217,1139536611417161780),(218,125905155432500),(219,9150157071045102067737),(220,1026915284114505769),(229,16644497534),(230,100617059360808),(231,96218475716648),(232,100616522227752),(235,1035927981531652137),(236,633902076201855196124281471180),(239,123709353599109),(240,175925014814737),(242,76170812957720502415564841),(244,172881056756101831427634025303195282186249),(245,123709353599123),(246,828759099600830504),(248,828753601908244520),(249,828759099600601128),(250,846777895284269108),(251,136903425769556),(252,262470492148165809932799000625),(253,1117010915356762244),(255,117111746928692),(257,1031448024155627666),(258,15348835052907441913943),(260,38388006895682650913562653),(261,212945635140021792123253735428),(262,12483674284),(265,14020966716627682312237),(267,9372081013107238641757),(268,1139547059999383758),(269,1153060604707446836),(271,15033172055),(272,959370087005102132),(274,130302598029444),(277,136354743509033),(282,4685909894469454905366),(283,63473212974265539158703144723340951583),(284,1035927981732978729),(285,140754199715892),(286,462816753787436183301046310123763551748100),(288,140204377407529),(290,72240992360238507778736264),(298,11879702568),(299,572010484829167686),(300,1153047412648288296),(301,11879456808),(305,1116946039740997687),(308,262462330902642123870004674578),(310,139103322226908),(312,1116962534965567548),(313,1139534415682830551),(314,103916265316404),(315,103916265185332),(316,101715899752500),(317,140754468700221),(318,103366442385460),(319,103366442254388),(320,101166076821556),(321,103365100077108),(322,846777896022474804),(324,15237582630762551107615),(326,136901613223976),(330,101717106917416),(331,101717107744820),(336,7859141725703172726920),(337,17614360242809067532637432951517421589),(338,136901614051380),(341,136904298405928),(342,1116994424628510761),(344,62870636445900543187468348),(345,11252991316006586122306),(346,7047484994156466700340),(348,968361891083747463),(353,572004987136368669),(357,7896161296496068403286),(362,797171222596337686),(363,103916399468596),(364,139100906020916),(366,1013398437380734992),(367,572024230267830320),(368,139100905775156),(371,120410818715796),(374,175930383761439),(382,114362497409033),(394,707149264204234897),(395,32040223973970916959363076),(397,462804790350093481308189430282135533568004),(398,21103644603739337658778825546034151455),(399,572010484829167636),(400,38388006895682650913808439),(404,8301863581822665949236),(407,15369609352),(409,1117016417613045964),(413,1860122995680338007),(414,1026937276964839556),(418,120960574447668),(420,136347965382711),(421,1139532216055480524),(422,16644784337),(425,999917328669024391),(426,1035945575865442438),(427,123709353599129),(430,83568722632727),(434,1585320401457307733),(436,8412544044065698775092),(437,15053020595190753755202),(439,114362498097192),(441,1878068120661958733),(443,1148556458747240655),(444,1144050659156983990),(450,1589821251701121029),(451,572008833749540902),(452,8449401510561984184360),(455,1026937276561686660),(460,1135037413527888044),(462,138554371768461),(463,9150553418602596343848),(470,7859137218253643218984),(471,519972560685190730473846523740230540312606),(472,136903559790678),(473,139104194699489),(474,9298113876332685008950),(475,1144053407936053374),(476,15385147566806989971524),(478,16040190086),(483,121510330744989),(487,572025877857493021),(495,1540281106178498585),(498,1540282755445891091),(499,436896998315253785),(503,12544348973407935283220),(504,6161491774034134876168),(505,117111746928680),(506,37782658542159797596684305),(507,139100905914420),(508,959367887377899572),(515,119861197504711),(516,12618036868861837647879),(518,16711950376),(519,9482657879367454097448),(524,689132662241525788),(525,139103322169520),(526,828746452464992317),(529,32946918338680239438708780),(531,118210855846020),(540,4685909891718863839254),(545,1153045214430208153),(546,120960574496820),(548,633902075611559374769184415784),(549,1013396238089224232),(552,1062190941012775680964485652501),(556,139103589269544),(562,6936804518167793008680),(564,69520023849405603923410984),(569,1585320401255964703),(575,1540300897656692758),(611,6789122479188066156560),(627,16980582584),(629,2576140869556192473976843096408108),(632,4685936918815998140441),(633,2576175538225075449395465035399212),(638,1121499671577133108),(640,140752857964720),(651,16644890750),(652,140754602811568),(655,1144045712428351662),(661,123709353992340),(663,9445795929614452129967),(670,1927607717301207090),(700,1010196854899879905402200621122),(724,11437553313091718209561),(726,1787965337157812228),(727,101166680801332),(734,68725181423645),(739,3318031),(740,3350799),(741,3481873),(742,3547409),(745,29319845718411576177057817),(746,120960574529588),(747,14295277620),(751,1139528367697477686),(752,3514649),(753,3547417),(757,3318043),(758,3350811),(760,1035911483957256216),(767,3449129),(769,1783483730447679532),(770,1860039978256883743),(771,1819512527466643500),(772,1842030525603495980),(773,32038674262801896899411984),(783,14130777965446639697951),(785,3547447),(786,16980287693),(793,3547457),(794,3252549),(797,119688268305299409180672066),(799,84627906768339931943206918),(800,139103590686896),(803,124826092304153396034289690),(804,1878068121400131634),(805,14610298737421724516418),(806,4685689184548448026632),(809,32039854998555396720312336),(816,1261030437330010129),(819,3468379729263627280404),(820,3449175),(821,3514711),(825,572024230267813943),(832,3514721),(835,138555176222774),(836,3416421),(837,3449189),(839,1135030266232430748),(840,4686035998008136097852),(849,96724396164720463477678102),(851,140202833854684),(853,968358592548855860),(854,959351393092788276),(860,1121513416210718772),(861,14227914836),(863,7859002094869243732020),(867,3800421137435417001991),(872,1013398437112283152),(880,4686035998007800291353),(887,9445868003702574022853),(889,1153060607123234868),(890,436899747228737567),(903,15237402456538739040278),(905,1139511321576022068),(908,1148541615004549255),(916,846777895552704564),(918,1139527816062410804),(921,1013430326977044532),(931,436900847075950640),(933,77380550641284494938177735),(937,139103322087600),(944,1013406683718885509),(952,1153060607593242676),(957,1878069770868924493),(959,4685909891720205819926),(961,209465488793694),(976,175924880678941),(978,9187433413538822389784),(982,959370087072161844),(983,38388006882169101574660118),(984,4685909887870237401113),(986,1441221703438245905),(995,4686035996358532849689),(1003,572024229395660831),(1005,4686035998008270356542),(1006,15237474527328594223126),(1007,572010485097603134),(1008,67),(1014,572025878327058461),(1015,1396149973036507155),(1028,13960249479),(1035,4685968444013389733913),(1037,138555176222816),(1040,136904298971296),(1045,2287643985662028464145),(1051,1711436586065502237),(1052,4685909894469454848025),(1055,1819524075560099884),(1059,175925887426591),(1060,38388006895679899986894865),(1062,959367336950964276),(1063,1720444885033271358),(1065,1540282755446382614),(1070,3383639),(1071,3383607),(1075,3416445),(1076,4612172460519632535612),(1077,4686036004055785652309),(1078,4612235513113774637133),(1082,1860056471401062422),(1083,12655038443398636167190),(1086,14021056788617746849869),(1087,3383679),(1088,959370085729984564),(1089,4686035995259021262879),(1090,1013427027905290292),(1091,123709488226454),(1095,1144050657008476245),(1096,1139537163924963430),(1098,4612172441276031361046),(1099,563017030408970281),(1101,3579091739247999860758),(1102,4686022494356415168604),(1103,842263300809064500),(1105,69824827285535),(1106,140204444491960),(1107,1842040974185308206),(1110,3416405),(1112,876630),(1114,1139528367697231896),(1119,15101239501),(1120,101715093651496),(1122,1585335794821341201),(1124,572025878663102495),(1125,2629943),(1126,1153060607929049303),(1129,140752589652128),(1132,16711139414),(1134,1116976830227316788),(1136,4686035992507154948113),(1137,262470492037476332793191841836),(1147,1153060606586618013),(1149,4612068869479382556701),(1150,139104865665236),(1156,3514709),(1157,262474421489161483201370275844),(1158,572025877991751711),(1159,572024229194072095),(1160,1116962534965649500),(1165,1396163716931960863),(1166,210564999929897),(1168,122113314174698170788184105),(1172,117111746961556),(1174,1026937276561793160),(1177,1396185707164614694),(1178,27649359932),(1181,26297272838396777641328665),(1187,7708187255893969360900892949757981),(1188,1008876141962518583),(1195,1711498158918287452),(1200,138552828133500),(1201,175930383720496),(1205,136348636086288),(1212,1116972981131706408),(1213,4686035992510107738137),(1218,1531277205459083284),(1221,9445868003702574022860),(1222,563017030878871612),(1229,27808430076882417189330964),(1232,1445724207111176252),(1239,93695551328666361425813529),(1240,1720444882952634419),(1242,247718872306884616),(1245,6715186868708268539958),(1246,3210116313280386637844),(1248,55011880739633654970171446),(1249,3394583760612538630164),(1251,1261038134985170951),(1253,76771438561935274629832759),(1256,1396146123605008409),(1257,117651435364375),(1258,1819512527802261548),(1260,14295400541),(1261,14294949909),(1263,9371513496329989578807),(1264,270242367599198216),(1265,572025878327296055),(1269,572004987136565279),(1270,139646432960567),(1271,68723436609558),(1277,963856090553565245),(1279,1711436586065633325),(1280,1720444885033271351),(1281,14093884498192760496183),(1283,279253416688271382),(1286,123151745278007),(1287,4685720713594532995080),(1288,1261038134314082312),(1289,529902414568618331010683559961),(1290,314470321470415540720478142508),(1291,828754151395762311),(1294,462804790350093481308189430282136003452934),(1298,16711950520),(1299,140754468774076),(1301,140753462108336),(1308,77681785940469776760602760),(1310,1711437685778513980),(1312,15101116552),(1313,139103322153108),(1315,1720444885033402430),(1317,1135007172124975158),(1318,1135033560404377661),(1321,14093884498192089202719),(1322,16643514423),(1323,16644038719),(1324,136347965464671),(1326,14094708658021262041135),(1330,13023973324872827199510),(1331,1585335794821406800),(1333,208915598639163),(1339,139654687866934),(1340,108864805675144),(1341,14094897809210108289103),(1355,16644759606),(1356,16644759678),(1357,16644759654),(1358,136353871077417),(1359,1116922946707988488),(1360,29058646076),(1361,572024229194088508),(1362,279256163923705876),(1365,1724912745834553363),(1367,1585335794821480533),(1368,6308091860250353609142682482032660),(1369,1585335794821480477),(1371,572025878662799389),(1373,4612122901679794528278),(1374,4612122897829893218329),(1375,118211459817607),(1376,13288743047),(1379,3800308532600855928854),(1383,1585381974309847132),(1386,136903559659574),(1387,10551960978765486694414),(1390,1396172513025081391),(1392,3456759802610970293228846808983953707041439748),(1393,175930249420817),(1409,140753327890608),(1410,563003285842878486),(1411,1711543788650594349),(1417,14765695109),(1418,4686035991408918585373),(1425,140752589668572),(1428,1711437685778513949),(1443,279256165937201174),(1446,175926021529617),(1447,4686036005155297280085),(1448,1157562007659970644),(1449,1720444884832075831),(1453,170978085101599),(1456,16980418724),(1462,139102516387993),(1464,15237433991081979469849),(1467,1013428127551135879),(1472,1116978477884252253),(1474,3468379745757912539167),(1476,563017030140936221),(1477,1540340480276619286),(1478,11437553330685045162015),(1484,193520556818509),(1493,16711139430),(1503,270246217567690774),(1513,1035945575865442455),(1530,725163654659670032),(1541,15089819494548301324294),(1550,9150148063845512028215),(1560,1720444885033271343),(1563,31133418946813199999688726),(1564,4685909891720541560857),(1565,1013431426018943123),(1570,1148554259522642124),(1575,55010810828458137355730969),(1578,45942760228085208269119512),(1580,2535563671855448907461402672087084),(1581,38388006895682650913603639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x7c10f87e10081 0x1060138031012a 0x4bc21980cf0409 0x25400f821f0076) (w 0x10201dc0270062 0xec23b8a3d0f06 0x4bc10f82c90866 0x9c0188095003e)) (q (w 0x79201dc0150a7e 0x15044198555053e 0xc404a801f0002 0xec15585a3004e) (w 0x362020c0150066 0x1b1c06180d5087a 0xaac12f818302c2 0x17401d80150066))) (q (q (w 0x7c097855707ba 0x1960138031012a 0x110c21288830e69 0xb2403285bd0e2a) (w 0xc404a801f025e 0x155414f8041004e 0x54019803b0b46 0x11b45c2874c80cb)) (q (w 0x23ec39581871042 0x7c1ee812f0f9a 0xa7c0138031012a 0xcc01d85a30aaa) (w 0x7140254075802a 0xa7c03a80650f8a 0x4bc020855507aa 0x9c0188095003e)))) (q (q (q (w 0xcc01d82ab0b46 0x5600a853f002a 0x7e1ac880906a9 0xd2a013c45504e5) (w 0x276c253403188be 0x10dc2bc4033826e 0x191c1f281588077 0x217423783e30ab2)) (q (w 0xddc22381188083 0x147a025c0250d4e 0x2fd42634065847e 0x5416c8a2680eb) (w 0x246453803a810f 0x274204bc0e70501 0x5404b40a196b6 0x2963878934812f))) (q (q (w 0x243a056c3830845 0x57445340bb88fa 0x10a401d82c10bda 0xbec3eb80bb086e) (w 0x66205dc55708fa 0x232439a40c1802a 0x5446087048187 0x2b040c78a16818b)) (q (w 0x1fc02881f108d2 0x54023816f0a9a 0x640398468808f 0x1c1424f804680e7) (w 0xa0a023c095018a 0x44c3a440c9802a 0x6d40fd83150dbe 0xaec16082cd0192))))) (q (q (q (q (w 0x943fd8433106a 0x5455b872701d6 0x1f24421843313c6 0x942a6882f0ff6) (w 0x1f5c3a440cd8006 0x11c0668008819f 0x29644d840cd802a 0x18a442f887f1266)) (q (w 0xbd418a86df0f6a 0x545b081b503f6 0x101c0ba80b681a7 0xf641978361084e) (w 0x82a05bc4ff00f6 0x26c402c805f08fa 0x17fc49981e304ce 0x18b4503885f10fe))) (q (q (w 0x1b7c3da82510c52 0x9e413a81fb016e 0x7145b0819d036a 0x210c17a854d105e) (w 0xc06687c9002a 0xd8202cc549008e 0x2444421405f884e 0x943fd84330a92)) (q (w 0x210c07580d2816f 0x15242a6882f038a 0x7d421340cd802a 0x1ec1ec82bb06c2) (w 0x127c23e818f070e 0x7140668749002a 0x15340da882f027e 0x242a48b611086)))) (q (q (q (w 0x1643e48015016e 0x11e382880b008e 0x16609784330641 0x1d1c33e824d0041) (w 0x2de16784331566 0x26141f680d1062d 0x336097843307ba 0x242431986c1128d)) (q (w 0x10cc25680cd0cc6 0x20e09782cf0106 0x19f431987a10041 0x2dc23a80830d0a) (w 0x1f22010c12f059e 0x11c01287fb04c6 0x12b423880ac808f 0x2102041ca7b094e))) (q (q (w 0x943fd843316c2 0x1342056c01502de 0x13aa05bc86712ae 0x2d4c52e80390786) (w 0x19f4364896314ce 0x11ec05b862b0c3a 0xb0416687db0fbe 0x155c0b789e305ea)) (q (w 0x943fd8039802a 0x281a066c0ad106a 0xdac0fc8c0b0392 0xbcc23989ef1336) (w 0x129c53383a50212 0x20d4462874901a3 0x20bc05680250ff6 0x34e06688430a8e)))))) (q (q (q (q (q (w 0xe0c1bf83b90c39 0x6fc3a480d113a2 0x1b7c4b5825b0712 0x20d42a3882f01a6) (w 0x299c0668843015a 0x34600a80250ff6 0x2b7457080bd07dd 0x20bc05b85370a6a)) (q (w 0x22b40b788350a8e 0x943fd886714d6 0x188c4338b07002a 0x1a1433e83850c66) (w 0x943fd80ad01a2 0x210a05bc0cd1086 0x4bc4058549036e 0x1fec05680b7019b))) (q (q (w 0xb842bf40ad804a 0x1094219884109fe 0x2de00a80250ff6 0x1b0c36780830acd) (w 0x278c16681690d0a 0x18c54f40838aae 0x11c3e4884300e2 0x22b4433887c80c7)) (q (w 0x2744239861d0ca6 0x18c3a480d194ce 0x1c453384a7074a 0x20d405b80831086) (w 0x2b426280250ff6 0x18e3e48003008e 0x4145358b071241 0x18cc2f18867138e)))) (q (q (q (w 0x34e342867d070a 0x20d401287fb00c6 0x1f2400180ad016e 0x1fec05b80cd008e) (w 0x18e02387c9004a 0x943fd8435036d 0x46c2a4880a815b 0x2b442180250ff6)) (q (w 0x1f2402380630e4e 0x1bdc5a8823a808f 0x150c04a4063802a 0x11c0128063025e) (w 0x5bc03f840e815b 0x106403a40b7802a 0x7144248ab7171a 0x280c3678623016e))) (q (q (w 0x150c29f80670ffe 0x51437b87a50476 0x33600a80250d76 0x5414680b70475) (w 0x1c2402c86f0816f 0x150c29f8095016e 0x316c4ef40b7808e 0x5407584fd0576)) (q (w 0x20f4010872a81ab 0x8621980d500b2 0x19c01080c314ed 0xc26285430a7e) (w 0x2b406680b70866 0xf7462a4021808e 0x843788543012a 0x2b402380cd0866))))) (q (q (q (q (w 0xd427883b68043 0x1aec3fe8543000a 0xd2002c015004a 0x14056c12f0a86) (w 0x1f2c2a185de800b 0x840238025000a 0x5416b827c800b 0x150c50987fe816f)) (q (w 0xe2066c0250a7e 0xe62198c39100e 0xf744e180b90501 0x150c01c880f0222) (w 0x10cc0b7828d0a7e 0x20a01cc015019a 0x20e2198c391162 0x42417980d701a1))) (q (q (w 0x34c5578a67074a 0x20cc0e2874d0866 0xe40418541107a 0xe629f84c5019a) (w 0xed429f80c30f99 0x1401c80250ac6 0x1601080470006 0x136c17c82690a79)) (q (w 0x2d3c05e8451059a 0xc7c34882570fb6 0x541ee855708ee 0xe609780348043) (w 0x5401287a51449 0x1401287f30ff6 0x20e00a8280808f 0xa12061c01504fd)))) (q (q (q (w 0x5407c40cd802a 0x34e00a80de81a3 0x3ba06ac01501cd 0x5413b40d9802a) (w 0x37e00a80fa81bb 0x1112070c01505c1 0x5446e40e7802a 0x3be00a827c81db)) (q (w 0x16ba07bc0150435 0x541fb40f9802a 0x3fe00a826881f7 0x36a082c0150bad) (w 0x5401e40db802a 0x41e00a83f8807b 0xda2087c0150d55 0x543564113802a))) (q (q (w 0x46600a86b8822f 0x1c4a08fc0150de5 0x5415a4121802a 0x4a600a87288247) (w 0x1dc2098c0150475 0x540114137802a 0x4f600a83448047 0x1eb209fc0150d7d)) (q (w 0x540d94143802a 0x52600a884c828f 0x2202004c0150011 0x544424157802a) (w 0x57600a85d482b3 0x1cca0b0c0150e59 0x540714163802a 0x5c600a829681c7))))))) (q (q (q (q (q (q (w 0x3aa0b9c0150549 0x5407940eb802a 0x3d600a80f481e7 0x2220bac015113d) (w 0x541464089802a 0x5be00a816e8303 0x7d20c1c0151181 0x540d74185802a)) (q (w 0x64600a82948317 0x8820cac0150361 0x542324199802a 0x68600a844a833f) (w 0x6a20d1c0150651 0x5422c41a7802a 0x6be00a83ac8353 0x83200ac01503fd))) (q (q (w 0x21c11f80d3028e 0x168432083b30406 0x4bc03385431032 0x51e0048005008e) (w 0x22d40d8c5430e09 0x51e0048025028e 0x5c0d9c5431031 0x1ac0288a41002f)) (q (w 0x140c1819500e6 0x31a028c16f09ae 0x64c2f5808b015e 0x784453860718b2) (w 0x10b421e82cd0582 0x1bec206870480d7 0x5a028c00500a2 0xa243144017800a)))) (q (q (q (w 0x1b7c25d8b4d08da 0x61c18a8c3b0e92 0xbd4093888701a6 0x2be1e787268117) (w 0xf5410188430116 0x294a045c5430a92 0x5cc51240c78c3e 0xbd406387490327)) (q (w 0x13a0cac095038a 0x1404014404f8b36 0xb3c185824704a2 0x217c314804f0e4e) (w 0x166c3a482f31236 0x7140ca81931086 0x14400b808b012a 0x6c400bc047028e))) (q (q (w 0xbd406386e68053 0x1c140e2853f0e12 0x14400b80290df2 0x150440c4017828e) (w 0xa600b80051026 0x223a027c5431535 0x2540c9882f0a8e 0xa400b8047009e)) (q (w 0x1bfc2a087048053 0x26ba00bc0170052 0xa617a82ed1196 0x1cfa023c0050365) (w 0x1541f8404f936a 0x2c17a816b03da 0x60429f80b7103a 0x1b72028c11102de))))) (q (q (q (q (w 0x198402a832314f2 0xc6c21e804f07da 0x22b42f080cb017a 0x2ac419f83410686) (w 0xa3c49d861d0c42 0x1c7c02881c5141a 0x205400184c50236 0xf7408885411026)) (q (w 0x200401280050fe6 0x1fcc40c80470072 0x11e00b8005004a 0x13e01281a90ff9) (w 0x1462a181a91081 0xc3c11b810d00d5 0x17a035c43d15c6 0x17e07a80e312f2))) (q (q (w 0x32400582bb0561 0x5bc1ea805f02ea 0x84a045c5430aae 0xbd404540b790ce) (w 0x1fec057804700a2 0x2a640288543004a 0x8fc10640518a86 0x21c1d9864101ee)) (q (w 0x21e2a188410b42 0x1b7c55f87610031 0xaec12382510252 0xbd40848029158e) (w 0x4cc2a182ad0e92 0x943fd80af07aa 0x11c2a18051010e 0x122c43a4029802e)))) (q (q (q (w 0x70412685db18b2 0x283c3268a1113de 0x2dc0b440518212 0xebc36786c90c66) (w 0x10f42ab82f500a2 0xa454d4051885a 0xa62a18a990a86 0x190417a8247158d)) (q (w 0x402786bb03ee 0x25840af88fd0222 0xdcc50e4001804a 0xd0c30e8ab1115a) (w 0x13e088893b051e 0x160c012840d06f1 0x14c2043c0470052 0x1b3c523850b05aa))) (q (q (w 0x714088828f0c46 0x1fec35d87f10b46 0x13a045c3d505ea 0x160c1bc404f838a) (w 0x1cf2057c029004a 0x28043678623135e 0x20ac36d40b785ea 0x11b4410818913a6)) (q (w 0x2de0e282f5016e 0x2dc4fd8b150e39 0x1743a2804e816f 0xbd405b83dd13d6) (w 0xb74410404f8aae 0x35c3e3872308da 0x2014088811b13d6 0x22c0578541009e)))))) (q (q (q (q (q (w 0x40018025098a 0xbd400b80470052 0x4e42d6404f810e 0x99410986030546) (w 0x188c3f7828b0a6e 0x1adc2ed86590cda 0x4445b888530c52 0x1760e481c707ba)) (q (w 0x2d1c55882cd0545 0x21e08889ef0516 0x71c1518c591385 0x32c27d890a8117) (w 0xb34552898d014a 0x44424084870116 0x21c29b826707ba 0x4444f782f300ba))) (q (q (w 0x28ac0ba812c80bb 0x281c55882470172 0x444262805d051e 0x1c9c3a482f30b36) (w 0x151c08d8259105e 0x20d440588430b36 0x941ea840d0ff6 0xfb202ec16f0002)) (q (w 0x16b431d8a9f05fa 0x2ac445680cb017a 0xcfc1a083430c3a 0x20bc52a893b051e) (w 0x4441ee80710a8e 0x1fec41a880b1086 0x1740008025098a 0x2f411e407187aa)))) (q (q (q (w 0x2ac41ac88ad0196 0xcfc1a083430c3a 0xf74088893b051e 0x2eac41e81c513da) (w 0x1c446c81f70a7e 0x401284c507aa 0xc014804f00ba 0x1f22000c047002e)) (q (w 0x313a00bc0010a86 0x1f240c986f107ba 0x5c2ef87bd0f96 0x43df80250f76) (w 0x14fc3e44005800a 0x600080050f9a 0x23f2002c81b1081 0x202a00bc9610072))) (q (q (w 0x219c41b40298762 0x26f2023c62b0a6e 0x4bc151808b0682 0x52a027c11107ba) (w 0x3ac0c381a3073e 0x11c5df405d8306 0x4bc167811d108e 0x154400040478e92)) (q (w 0x210c2a5800080e3 0x22e01287fa810f 0x296464843b0175 0x1c401288fd12c1) (w 0xaec07580c2815f 0x5c4161890d0e4e 0x1c404a808b0e0a 0x405781cb0002))))) (q (q (q (q (w 0x2de2a280008117 0x1c4405408b8116 0x9405787fb12f6 0x1d2405b80870116) (w 0x24a000c0010a8a 0x63c0eb823903fa 0x9615c806d00a6 0x80415b81b902ad)) (q (w 0x4073810f02ca 0xd4c1dd802480a7 0xf2402980190256 0xc400a80f3020a) (w 0xc200ac0e7089a 0x5600a80e701d2 0x2407384251221 0x2db42a68014804b))) (q (q (w 0x206404a8705004a 0x176c01940158ff6 0x42423e8a6510ea 0x1fec3e4874905ea) (w 0x6200ac819002a 0x52012c0d501be 0x1e200ac80b0aa2 0x109c49640338306)) (q (w 0x1fc0a680d301b2 0x15c04740538002 0x1ca02bc09d0136 0x49c0fd818b0a9a) (w 0x2a740c180530256 0x4382882507d2 0x43456b4053802a 0xc4404c813a80db)))) (q (q (q (w 0x299431485db0956 0xb7a038c2f510ea 0x162a039c8e30496 0x194c1d383a900da) (w 0xbd408487b100e2 0x10c452c88350e92 0x1f2417a87df0006 0x14c3e48819036e)) (q (w 0x564058551002a 0x6406f818b0199 0x150c00a40538286 0x30c059815c80db) (w 0xb2c01a818101a2 0x1b456a8015006a 0x66c3604079802a 0x1c744fd843b147a))) (q (q (w 0x160c03c806d006a 0x150c4004035802a 0x1be200ac035002a 0x1b40338801007a) (w 0x39a00ac001002a 0x47411a8035884a 0x1c1400a82f50e92 0xf600a812f0ff6)) (q (w 0xd84033c74b0019 0x403f83f3069a 0x822036c0f305ce 0x5403687270876) (w 0x16438287fb0ac6 0x160c01e85630b4a 0xe9c159403d802a 0x12ac1298b9908fe)))))))) (q (q (q (q (q (q (q (w 0x8441168a6510ee 0x205c17a843900e2 0xc23b8835016a 0x5401e8111050e) (w 0x6bc0928032807b 0x1fec07687c90242 0x54004812f0e0a 0x60c0404033807a)) (q (w 0x3f2036c1cd04aa 0x48c15b8293022e 0x494036820d020e 0x3cc0d7819901f2) (w 0x3fc324406d8306 0x2a433e850f09f2 0x2d3c43587db1136 0xf74219831f06ca))) (q (q (w 0x11dc261806d0ff6 0x209438288350aae 0x20ba036c0010f92 0x1f2403680718a9e) (w 0xce01e80150066 0x15fc037852503e5 0x1b607d802300a6 0x14c4037857300a5)) (q (w 0x95412181f30a5a 0x100447e829300da 0x3ec02940798322 0x14e0c881cd03a2) (w 0x8d41df842500f1 0x1d24174810b0efe 0x23f402981910526 0x1da03cc0150802)))) (q (q (q (w 0x1b412a81f3027a 0x19ec253842500db 0x64423b80790676 0x5420088fd00a6) (w 0xcc01e88410f92 0xaec4ec869080a7 0x64400a80d10186 0x10cc010807080f3)) (q (w 0x2e2439380790ff6 0x14c2ab88350f92 0x5423b803d0066 0x240c084e68067) (w 0x139c015403d8066 0x6042a08015007a 0x139c343403d8066 0xf6019803d0302))) (q (q (w 0xf1c1cc83c901c9 0x41c0ae80f904aa 0x1b92029c00101a2 0x2f4a03cc43b027e) (w 0x39c089836f0d1e 0x1b92040c00101e6 0x2b3c04040879652 0x1b344338681010e)) (q (w 0x11dc2008a010d92 0x14c03c8541002a 0xf401981810ac6 0x14e0c0805280f3) (w 0xf400a86e100f1 0x4045c5838e80f3 0x3ac04181130316 0x1bda040c00100fe))))) (q (q (q (q (w 0x16438d408380b2 0x1640c0808080b3 0x2e2436586690106 0x542ab84771402) (w 0x20437080148103 0x1e601e803300f2 0x158c2a280531381 0xcc00a855708ee)) (q (w 0xfa040c079007a 0x51421985570fae 0x1f0c1da8020807f 0x15142b187c50f76) (w 0x1e4040803e8043 0x6e2019c033007a 0xd2400a403d8a0e 0x20608281b880f3))) (q (q (w 0x1f240b8814901f2 0xcc38280ed00f2 0x1e60008015025e 0x18a42ed86a30e4d) (w 0x21d40b0883905ea 0xa1c08882ad1082 0x8aa043c13308ee 0x21c3e480710002)) (q (w 0x1fec019801500f2 0xffa038c015025e 0x6e4348802f084a 0x5c40a480f9083a) (w 0x1c1407683490f92 0xcc00083e9002a 0x18fc265402f80e2 0x16b420180610a72)))) (q (q (q (w 0xf9425583a3033a 0x238c064860300b6 0x178c34486690d02 0x10a415d82c10aca) (w 0x1b3c36486cb0d9a 0xfa442787db1546 0x155c44b847710da 0x129c020867a80b7)) (q (w 0x10623b8a1509e6 0x20d43f28a5700b5 0x20945c4872701a2 0x16e000855708ee) (w 0x16c030c91d1861 0xcc017801508ee 0x10cc067402f80e2 0x1c401785570ff6))) (q (q (w 0x16e2ce8130805f 0x15f2038c0010dfa 0x17c2026c0dd009a 0x242a0807100b6) (w 0x9ea02dc02f0066 0xac21c84250b3a 0xae2a081111072 0x2242bd803d0191)) (q (w 0x4141fd80310792 0x13401240318002 0x1f2c2ce84e70062 0x16c00085450056) (w 0xae0178033002a 0x202018c1730185 0x3cc08c8031043a 0xbd43d7835d0002)))))) (q (q (q (q (q (w 0xcc00a84770162 0x2a8a018c02b005e 0xf62ab87db0122 0x17ac01d80411139) (w 0xf4177883f0c12 0x225c00683a1014a 0x34449482e710da 0x1f043e287c302ce)) (q (w 0x1b842ab80031382 0x1514000847700c2 0xcc01880150a82 0x1eea015c02b005e) (w 0x1aec031854509e2 0x1d2018c4010072 0x1640b988a301d6 0x11dc5c488490106))) (q (q (w 0xac018803f0aae 0xce00a8033005e 0x150400a86e10041 0xbc00a80310066) (w 0x252400a40218056 0x15143df40158042 0x560108819002a 0x16841ea802d1645)) (q (w 0x4da010c001004e 0x840058495035a 0x150c412400b8836 0x1d02010c0011006) (w 0x8600080211146 0x209401085450f81 0x2ddc00c40218002 0x1140cf8185001a)))) (q (q (q (w 0x362d088cd0306 0x6b42bb83cb0a5d 0xcca013c0fb0b42 0x95401382730ea6) (w 0x362a1800d01f6 0x34013c5431539 0x3601080150012 0xb3c3fd803513c5)) (q (w 0x5402e8727079e 0x150c54b402b8a86 0x82006c00d0056 0x2540d8800d004e) (w 0x2e2d0800a801b 0x9b2012c0251485 0x117407088f70666 0x27c04640278b42))) (q (q (w 0x65c271818d105e 0xf54005841b004e 0x127c00285430b42 0x140af80150266) (w 0x340108015093e 0xaec0a9817a8017 0xe74236898d02aa 0x116c2248b2309ea)) (q (w 0x158c2c181d906da 0x541ea800f0aae 0x13dc11b400f8002 0x219c43f80278ace) (w 0xae2ab85dd0bb6 0x2a8c0aa815302f1 0x5423684af096a 0x219c3678026805b))))) (q (q (q (q (w 0x13e4118831c804f 0x19cc5518441085e 0x8da017c98d0142 0x18ac43f886713fe) (w 0x53c36f806b0c52 0x17c417800f005a 0x20d42ab83d50a9a 0x27bc17f81670fca)) (q (w 0x1fec21e87c90212 0xc601080150182 0x20bc046805500a1 0x8424f803109c6) (w 0x3043fd87e5106a 0x2c3a487c9002a 0x2aac0f44031801a 0x62c06440339402))) (q (q (w 0x1ca01ac001067a 0x120c01a837d142a 0x1541b180330916 0x42400a89ef0182) (w 0x9a019c55705fe 0xa8c2d4861d0c46 0x53c36f8033026a 0x20bc007802b005a)) (q (w 0x155c1ea854d00be 0x3043fd87e5106a 0x4244f782ff002a 0x278c16682bb0e92) (w 0xc454e80210f92 0x1544006800b0042 0x1fb44f7802e801f 0xbfc0848557059e)))) (q (q (q (w 0x1d243f288350f92 0x3400785510e4e 0x2e2a180210016 0x202c01484e30819) (w 0x2e01080150016 0x39a006c2cf1219 0x34004400f817e 0xd5c3938749001e)) (q (w 0x9e3828401002a 0x1d2416181a10e4d 0x1fec0058705002a 0x912013c00b004e) (w 0x1c037818d044a 0x944698b030a62 0x8c08f825507aa 0x1e2d080bf11fa))) (q (q (w 0xa63e483490015 0x73c036402b8322 0x23f42d08023004a 0x5424f8005017e) (w 0x34439340058802 0x9c415d82cf0186 0x2c0158005005b 0x1fec1ee815a805f)) (q (w 0xac0028557005e 0x23f2002c00b004e 0x100400a80bf01ce 0xae0b8802c804f) (w 0x1c140b8807b0021 0xb0c36f87270da2 0xac3fd801511c2 0xa43a4800b0e0a))))))) (q (q (q (q (q (q (w 0x2c38280270012 0x2140344005800a 0x8c0bf8b13031a 0x2fc31280250982) (w 0x2102008c3d50b42 0x363938011001a 0x5400680c10029 0x363a481330802)) (q (w 0x343fd897b025d 0x16002800b0e92 0x36002840d0029 0x290c22a80dd0af9) (w 0x1b3c5268aa08023 0x8e17a8b5309c6 0x142c0118a4b1375 0x440a0898b0aae))) (q (q (w 0x28941ea80c1117e 0x168c2a0800b0042 0x400a8005001a 0x50427188908023) (w 0x150400584010042 0x1400a8011001a 0x1bbc0328b02801b 0x7641b6801f072a)) (q (w 0x160c1ea800d0ac6 0x168c2a0800b0802 0x40088015000a 0x2c2a280048017) (w 0x2e033836e800b 0x3cc03f8a3901cd 0xf540b181590016 0x604062400b8002)))) (q (q (q (w 0x60c03f82a0801b 0x5600088248023 0x7e0028a990129 0x96c28c821901cd) (w 0x164c03f8151031e 0x3b4421800f02c2 0x7c20087050306 0x2600283e90012)) (q (w 0x1fec00b80051531 0x2a6440540098012 0x18a40b6400f800a 0x11e42e986050cce) (w 0x1c40c401785e6 0x47c3a48727002e 0x23f442181330b26 0x36a003c0050802))) (q (q (w 0x199c2ed80ab0036 0x44423c80170c0a 0x3c0038840802f 0x2252003c0090f92) (w 0x28a004c4f9059a 0x1bbc29983bd073a 0x63403e817d04b6 0x30a00fc00107aa)) (q (w 0x60c00880e702ee 0x2e0437a401181a2 0x1f2400780070022 0x2c40c40118e92) (w 0x3400385630022 0xd04078400b8e0a 0x307440c400d88ea 0x2c3fd87c9000e))))) (q (q (q (q (w 0x11c3934011801e 0x2c3fd80110342 0x2e38287c9001e 0x6429587190095) (w 0x460ef81eb01a2 0x7c622832d1011 0x166c1ea804b0026 0x142b188430022)) (q (w 0x72405384088027 0x30da00bc01708f2 0x132a00cc4750782 0x1a240d380570716) (w 0x1a1433e81150b9a 0x17dc27b88c50786 0x124471803b0b8e 0xb3418488a713aa))) (q (q (w 0x854265401f85e2 0x172c00e84a100ae 0x18bc4f087dd0d12 0x93c31a86290c56) (w 0x192c2e484f915c6 0x130c21b803b11c6 0x44400c803705e2 0x13e44d08ae2803b)) (q (w 0x7c00e83f511c6 0x130c01b82f10032 0x5c3a440198222 0x158c00180111032) (w 0x1f240058843000e 0x4600283e9001e 0x1d2455e80131031 0x13e443440138266)))) (q (q (q (w 0x10ec16781a50ca6 0x132c107860a802f 0x1af4319868b0626 0x21a42b7837f0d86) (w 0x10ec167801709ee 0x27bc00c8abb05e2 0x444261800d160a 0x440098726801b)) (q (w 0x463e4800b000e 0x6c08183df1215 0x18843bd85e10cd6 0x13c48d893b0c3a) (w 0xbcc08889ef0012 0x1fec41a80030013 0x1c3e4800f0022 0x72c3a4800b002a))) (q (q (w 0x1428b4007800a 0x462003c007105e 0x2e00283e90086 0x1ffc1db82171395) (w 0x20742a180950016 0x1c2400387cd0556 0x14fc003400b800a 0x73c07d400b8016)) (q (w 0x1dc23481f101de 0x21140c080970a82 0x32007c005000e 0x14c40e872b157a) (w 0x20cc41e8003144a 0x158c00587cd0a82 0x203c4148043001e 0x1c0c087ff0a86)))))) (q (q (q (w 0x1c29f8001000a 0x3e00380ad001b 0x150c40783e70e99 0x14003800b001a) (w 0x2042008c0070a7e 0x140008829114a 0x203c004874c8027 0xc2a0883d1066)) (q (w 0x150c005800f001a 0x1c0c080110026 0x2439f4015800a 0x229440988151002) (w 0x15042a18013002a 0x4400680030302 0xe005800f000e 0xc3e688a50f7d))) (q (w 0x1400880070302 0xc2a280068007 0x210c2a081aa8007 0x1400080031052) (w 0x9040028842800f 0x1c29f80010006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h16 h28 h32 h44 h52 h58 h59 h60 h64 h79 h100 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),Z2170,Z3517⟩,⟨Z188,(R (R Z1338 u89 89) u122 122),Z2395,Z3762⟩,⟨Z512,Z1573,(R u120 Z2791 120),Z3934⟩,⟨(R Z748 u16 16),(R u37 Z1907 37),(R Z3210 u122 122),Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4142,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R u101 Z2317 101),Z3578⟩,⟨Z401,Z1434,Z2437,Z3824⟩,⟨Z533,(R u101 (R u65 Z1698 65) 101),(R u120 Z2887 120),Z3953⟩,⟨Z897,Z1958,(R u120 Z3304 120),Z4036⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),Z2349,Z3644⟩,⟨Z466,(R u32 Z1504 32),(R Z2487 u108 108),Z3878⟩,⟨Z599,Z1782,(R u123 (R u121 Z3027 121) 123),(R Z3973 u79 79)⟩,⟨Z941,Z2020,Z3341,Z4057⟩⟩,⟨⟨Z155,(R u57 Z1242 57),Z2373,Z3713⟩,⟨Z489,Z1545,(R (R Z2643 u113 113) u116 116),Z3916⟩,⟨Z650,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z3124 57),Z3995⟩,⟨(R u52 Z996 52),(R u57 Z2074 57),Z3437,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3525⟩,⟨Z308,(R (R Z1363 u28 28) u59 59),Z2401,Z3776⟩,⟨Z518,(R u32 Z1608 32),Z2804,Z3939⟩,⟨Z818,(R u37 Z1911 37),(R (R Z3234 u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4147,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),Z2332,Z3614⟩,⟨(R u1 Z408 1),(R Z1441 u96 96),(R (R Z2459 u16 16) u64 64),Z3835⟩,⟨Z546,(R Z1734 u36 36),(R u120 (R Z2906 u116 116) 120),Z3959⟩,⟨Z904,(R u37 Z1962 37),Z3318,Z4041⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2358,Z3663⟩,⟨Z473,(R u32 Z1513 32),Z2560,Z3882⟩,⟨(R Z613 u108 108),(R u100 Z1797 100),(R u123 (R u121 Z3037 121) 123),(R (R Z3978 u60 60) u79 79)⟩,⟨Z956,(R u120 (R u100 Z2043 100) 120),Z3390,(R Z4062 u60 60)⟩⟩,⟨⟨(R u100 Z174 100),Z1256,Z2379,Z3719⟩,⟨Z496,Z1553,(R u37 (R u21 Z2710 21) 37),Z3920⟩,⟨Z678,(R u37 Z1882 37),(R (R Z3180 u58 58) u64 64),Z3999⟩,⟨Z1029,Z2117,Z3446,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),Z2276,Z3563⟩,⟨Z332,Z1384,Z2409,Z3783⟩,⟨Z522,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2826,Z3943⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),Z3291,Z4026⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R u21 Z1142 21),Z2340,Z3618⟩,⟨Z429,(R u21 Z1452 21),Z2465,Z3861⟩,⟨(R Z564 u79 79),(R u100 Z1751 100),(R u120 (R Z2910 u116 116) 120),(R Z3963 u79 79)⟩,⟨Z924,(R u101 Z1985 101),Z3323,(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1199 32),Z2365,Z3670⟩,⟨Z477,Z1518,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3896⟩,⟨(R Z617 u108 108),(R u100 Z1801 100),(R u123 (R u121 Z3041 121) 123),Z3982⟩,⟨Z970,(R u120 Z2051 120),Z3408,Z4082⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1312 u28 28) u58 58),Z2385,Z3735⟩,⟨Z500,(R u32 Z1558 32),(R u101 (R u85 Z2736 85) 101),Z3924⟩,⟨(R Z697 u16 16),(R u101 Z1891 101),Z3198,Z4003⟩,⟨(R Z1039 u116 116),(R (R Z2141 u44 44) u58 58),Z3460,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4138 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u37 Z2291 37),Z3570⟩,⟨Z372,Z1424,Z2416,Z3810⟩,⟨Z529,(R u37 (R u1 Z1672 1) 37),(R u120 Z2840 120),Z3948⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1939 101),Z3296,(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),Z2344,Z3635⟩,⟨Z459,(R (R Z1496 u89 89) u125 125),(R Z2482 u108 108),Z3874⟩,⟨(R (R Z589 u28 28) u44 44),Z1755,(R u57 Z2926 57),(R Z3968 u79 79)⟩,⟨Z932,(R u101 Z1998 101),Z3331,Z4052⟩⟩,⟨⟨Z147,(R u120 Z1221 120),Z2369,Z3707⟩,⟨Z481,Z1533,(R u52 Z2604 52),Z3907⟩,⟨(R Z639 u5 5),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u57 Z3111 57),Z3986⟩,⟨Z988,(R u120 (R u100 Z2056 100) 120),Z3427,Z4086⟩⟩,⟨⟨Z184,Z1328,Z2389,Z3756⟩,⟨Z504,(R u32 Z1562 32),Z2771,Z3930⟩,⟨Z720,(R u101 Z1898 101),(R (R Z3205 u122 122) u125 125),(R Z4012 u60 60)⟩,⟨(R u21 Z1052 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3495,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4125,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1064 85),(R (R Z2191 u44 44) u59 59),Z3521⟩,⟨Z284,(R (R Z1339 u89 89) u122 122),Z2398,Z3763⟩,⟨Z513,(R (R Z1602 u79 79) u96 96),(R u120 Z2792 120),Z3935⟩,⟨(R Z749 u16 16),(R u37 Z1908 37),Z3211,Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4143,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨Z402,Z1435,(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨Z534,Z1712,(R u120 Z2899 120),Z3954⟩,⟨Z898,(R u37 Z1959 37),(R u120 Z3307 120),Z4037⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u60 60),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),Z2353,Z3645⟩,⟨Z469,Z1507,(R u57 Z2490 57),Z3879⟩,⟨Z603,Z1785,(R u123 (R u121 Z3028 121) 123),(R Z3974 u79 79)⟩,⟨Z944,Z2026,Z3351,Z4058⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2374,Z3715⟩,⟨Z491,Z1546,(R u52 Z2651 52),Z3917⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3158,Z3996⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),Z3439,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4130 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1073 85),(R Z2196 u59 59),Z3545⟩,⟨Z309,(R (R Z1364 u28 28) u59 59),Z2402,Z3778⟩,⟨Z519,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2806,(R Z3940 u79 79)⟩,⟨Z821,(R u37 Z1912 37),(R (R Z3236 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1132 21),Z2333,Z3615⟩,⟨(R u1 Z411 1),(R Z1442 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3840⟩,⟨Z547,(R Z1735 u36 36),(R u120 (R Z2907 u116 116) 120),Z3960⟩,⟨Z906,(R u37 Z1969 37),Z3319,Z4042⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1190 32),Z2359,Z3665⟩,⟨Z474,(R u32 Z1514 32),(R Z2566 u58 58),Z3883⟩,⟨(R Z614 u108 108),(R u100 Z1798 100),(R u123 (R u121 Z3038 121) 123),(R Z3979 u79 79)⟩,⟨Z959,(R u120 Z2045 120),Z3395,Z4063⟩⟩,⟨⟨Z175,Z1288,Z2380,Z3722⟩,⟨Z497,(R u32 Z1554 32),(R u37 (R u21 Z2716 21) 37),Z3921⟩,⟨Z681,(R u37 (R Z1888 u5 5) 37),(R (R Z3181 u58 58) u64 64),Z4000⟩,⟨Z1032,Z2135,Z3447,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z2278 37),Z3564⟩,⟨Z333,(R Z1388 u89 89),Z2411,Z3792⟩,⟨Z524,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2829 u56 56),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u120 Z3292 120),Z4027⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4153,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1143 21),Z2341,Z3619⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2470,Z3866⟩,⟨Z565,(R u100 Z1752 100),(R u120 (R Z2911 u116 116) 120),(R Z3964 u79 79)⟩,⟨Z927,(R u101 Z1986 101),Z3325,Z4048⟩⟩,⟨⟨Z139,(R Z1205 u56 56),Z2366,Z3689⟩,⟨Z478,Z1519,(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z3897 u79 79)⟩,⟨Z618,Z1809,(R u123 Z3085 123),Z3983⟩,⟨Z971,Z2052,Z3412,Z4083⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),Z2386,Z3742⟩,⟨Z501,(R u32 Z1559 32),(R u101 (R u85 Z2742 85) 101),Z3926⟩,⟨Z709,(R u101 Z1894 101),Z3199,Z4004⟩,⟨(R Z1040 u116 116),(R Z2142 u58 58),Z3465,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4139,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),Z2299,Z3572⟩,⟨(R Z377 u16 16),Z1428,(R Z2432 u79 79),Z3816⟩,⟨Z530,(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z3950⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1940 101),(R u120 Z3298 120),Z4032⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1157 85),Z2345,Z3637⟩,⟨Z462,Z1500,(R Z2483 u108 108),Z3875⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1758,(R u57 Z2928 57),(R Z3970 u79 79)⟩,⟨Z933,(R u101 Z1999 101),Z3333,Z4054⟩⟩,⟨⟨Z149,(R u120 Z1227 120),Z2370,Z3708⟩,⟨Z484,Z1536,Z2606,Z3908⟩,⟨(R Z642 u5 5),(R (R u100 Z1866 100) u108 108),(R u57 Z3112 57),Z3989⟩,⟨Z989,(R u120 Z2057 120),Z3432,Z4088⟩⟩,⟨⟨(R u100 Z185 100),Z1331,Z2390,Z3758⟩,⟨Z505,(R u32 Z1563 32),Z2773,Z3931⟩,⟨Z722,(R u101 (R Z1904 u69 69) 101),(R (R Z3206 u122 122) u125 125),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3500,(R Z4121 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R (R Z2193 u44 44) u59 59),Z3522⟩,⟨(R Z298 u69 69),(R Z1340 u122 122),Z2399,Z3764⟩,⟨Z515,(R (R Z1603 u79 79) u96 96),(R u120 Z2793 120),(R Z3937 u60 60)⟩,⟨Z814,(R u37 Z1909 37),(R (R Z3232 u59 59) u64 64),Z4018⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4145 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),Z2329,Z3602⟩,⟨Z404,Z1436,(R (R Z2457 u16 16) u44 44),Z3830⟩,⟨Z541,Z1729,(R u120 Z2900 120),Z3956⟩,⟨Z901,(R u37 Z1960 37),(R Z3313 u96 96),Z4039⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2354,Z3651⟩,⟨Z471,(R u32 Z1511 32),Z2541,Z3880⟩,⟨Z605,(R Z1788 u36 36),(R u123 (R u121 Z3029 121) 123),(R Z3975 u79 79)⟩,⟨Z945,(R (R Z2034 u36 36) u56 56),Z3352,Z4059⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1248 57),Z2375,Z3716⟩,⟨Z492,(R Z1547 u96 96),(R (R (R u52 (R Z2672 u36 36) 52) u56 56) u60 60),Z3918⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1873 37),Z3178,Z3997⟩,⟨Z1026,(R u57 Z2080 57),Z3441,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4131,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u123 Z2215 123),Z3551⟩,⟨(R Z323 u5 5),(R (R Z1365 u28 28) u59 59),Z2404,Z3780⟩,⟨Z520,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2823,Z3941⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1913 37),(R Z3237 u59 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4149,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2335,Z3616⟩,⟨(R u1 Z415 1),(R Z1445 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3841⟩,⟨Z548,(R u100 Z1749 100),(R u120 (R Z2908 u116 116) 120),(R Z3961 u79 79)⟩,⟨Z920,(R u37 Z1970 37),Z3321,Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1193 32),Z2361,Z3666⟩,⟨Z475,(R u32 Z1515 32),Z2586,Z3885⟩,⟨(R Z615 u108 108),(R u100 Z1799 100),(R u123 (R u121 Z3039 121) 123),(R Z3980 u79 79)⟩,⟨Z967,(R u100 Z2048 100),Z3399,Z4064⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z1310 u28 28) u58 58),Z2382,Z3724⟩,⟨Z498,(R u32 Z1556 32),(R u37 (R u21 Z2719 21) 37),Z3922⟩,⟨Z690,(R u101 Z1889 101),(R Z3183 u58 58),Z4001⟩,⟨(R Z1037 u116 116),(R (R Z2138 u44 44) u58 58),Z3449,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1082 21),(R u37 Z2285 37),Z3566⟩,⟨(R (R Z352 u69 69) u79 79),Z1422,Z2413,Z3799⟩,⟨Z525,Z1659,(R Z2830 u56 56),Z3945⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1937 101),Z3293,Z4028⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4156 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),Z2342,Z3620⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2471,Z3868⟩,⟨(R (R Z586 u16 16) u28 28),(R u100 Z1753 100),(R u57 Z2924 57),(R Z3965 u79 79)⟩,⟨Z929,(R u101 Z1995 101),Z3327,Z4049⟩⟩,⟨⟨Z141,(R u120 Z1215 120),Z2367,Z3690⟩,⟨Z479,Z1525,(R (R Z2593 u116 116) u122 122),Z3902⟩,⟨Z621,Z1817,(R (R (R Z3104 u108 108) u116 116) u122 122),Z3984⟩,⟨Z983,(R u120 (R u100 Z2054 100) 120),Z3417,Z4084⟩⟩,⟨⟨(R u100 Z182 100),Z1325,Z2387,Z3746⟩,⟨Z502,(R u32 Z1560 32),Z2753,Z3927⟩,⟨Z711,(R u101 Z1895 101),Z3200,Z4008⟩,⟨(R Z1041 u116 116),(R (R Z2143 u44 44) u58 58),Z3467,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4140,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),(R u101 Z2304 101),Z3574⟩,⟨(R Z379 u16 16),Z1429,(R Z2434 u79 79),Z3820⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),(R u120 Z2842 120),Z3951⟩,⟨Z883,(R u101 Z1941 101),(R u120 Z3301 120),Z4033⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1158 85),Z2346,Z3639⟩,⟨Z463,(R u32 Z1501 32),(R Z2484 u108 108),Z3876⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1763,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3971 u79 79)⟩,⟨Z934,(R u101 Z2000 101),Z3337,Z4055⟩⟩,⟨⟨Z152,(R Z1229 u96 96),Z2371,Z3710⟩,⟨Z486,Z1543,Z2613,Z3909⟩,⟨(R Z643 u5 5),(R (R u100 Z1867 100) u116 116),(R u57 Z3117 57),Z3991⟩,⟨Z990,(R u57 Z2067 57),Z3433,Z4089⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1336 u89 89) u122 122),Z2392,Z3759⟩,⟨Z506,Z1569,(R Z2776 u56 56),Z3932⟩,⟨Z723,Z1905,(R (R Z3207 u122 122) u125 125),Z4014⟩,⟨(R u85 Z1060 85),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3509,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),(R (R Z2194 u44 44) u59 59),Z3524⟩,⟨Z305,Z1341,Z2400,Z3775⟩,⟨Z516,(R (R Z1604 u79 79) u96 96),(R u120 Z2794 120),Z3938⟩,⟨Z816,(R u37 Z1910 37),(R (R Z3233 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),Z2330,Z3613⟩,⟨Z405,Z1440,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3833⟩,⟨Z542,Z1732,(R u120 Z2905 120),(R Z3958 u60 60)⟩,⟨Z903,(R u37 Z1961 37),Z3317,Z4040⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2356,Z3661⟩,⟨Z472,(R u32 Z1512 32),(R u52 Z2557 52),Z3881⟩,⟨Z612,(R u100 Z1796 100),(R u123 (R u121 Z3036 121) 123),(R Z3976 u79 79)⟩,⟨Z954,(R u100 Z2042 100),Z3388,Z4060⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1251 57),Z2377,Z3718⟩,⟨Z495,(R Z1550 u96 96),Z2700,(R Z3919 u79 79)⟩,⟨Z671,(R u37 Z1879 37),(R (R Z3179 u58 58) u64 64),Z3998⟩,⟨Z1027,Z2086,Z3445,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R (R Z2218 u105 105) u108 108),Z3557⟩,⟨(R Z326 u5 5),(R (R Z1366 u28 28) u59 59),Z2406,Z3782⟩,⟨Z521,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2824,Z3942⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1932 101),(R Z3261 u125 125),Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4151 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),Z2339,Z3617⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2464,Z3854⟩,⟨(R Z559 u79 79),(R u100 Z1750 100),(R u120 Z2909 120),(R Z3962 u79 79)⟩,⟨Z923,(R u37 Z1972 37),Z3322,Z4045⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1196 32),Z2362,Z3668⟩,⟨Z476,(R u32 Z1516 32),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3886⟩,⟨(R Z616 u108 108),(R u100 Z1800 100),(R u123 (R u121 Z3040 121) 123),Z3981⟩,⟨Z968,(R u120 (R u100 Z2049 100) 120),Z3403,Z4081⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z1311 u28 28) u58 58),Z2383,Z3733⟩,⟨Z499,(R u32 Z1557 32),(R u37 (R u21 Z2720 21) 37),Z3923⟩,⟨(R Z693 u16 16),(R u101 Z1890 101),(R (R Z3184 u58 58) u64 64),Z4002⟩,⟨(R Z1038 u116 116),(R (R Z2140 u44 44) u58 58),Z3452,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u37 Z2287 37),Z3569⟩,⟨Z360,Z1423,Z2414,Z3800⟩,⟨Z528,(R u37 (R u1 Z1666 1) 37),(R u120 Z2838 120),Z3947⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1938 101),(R u120 Z3295 120),Z4029⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4157 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1145 21),Z2343,Z3632⟩,⟨(R (R Z455 u89 89) u105 105),(R u85 Z1481 85),Z2477,Z3873⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u100 Z1754 100),(R u57 Z2925 57),(R Z3967 u79 79)⟩,⟨Z930,(R u101 Z1996 101),Z3328,Z4051⟩⟩,⟨⟨Z146,(R u120 Z1218 120),Z2368,Z3703⟩,⟨Z480,Z1532,Z2594,Z3904⟩,⟨Z622,(R u100 Z1851 100),(R u57 Z3106 57),Z3985⟩,⟨Z984,(R u100 Z2055 100),Z3424,Z4085⟩⟩,⟨⟨(R u100 Z183 100),Z1326,Z2388,Z3752⟩,⟨Z503,(R u32 Z1561 32),Z2770,Z3929⟩,⟨Z713,(R u101 Z1896 101),Z3204,(R Z4011 u60 60)⟩,⟨(R u21 Z1044 21),Z2161,Z3488,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4141,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u101 Z2311 101),Z3575⟩,⟨Z396,Z1430,Z2435,Z3823⟩,⟨Z532,(R u101 (R u65 Z1692 65) 101),Z2858,Z3952⟩,⟨Z894,Z1957,Z3302,Z4034⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2348,Z3641⟩,⟨Z465,(R u32 Z1503 32),(R Z2486 u108 108),Z3877⟩,⟨Z597,Z1765,(R u123 (R u121 Z3026 121) 123),(R Z3972 u79 79)⟩,⟨Z936,Z2011,Z3339,Z4056⟩⟩,⟨⟨Z153,(R u57 Z1239 57),Z2372,Z3712⟩,⟨Z488,Z1544,(R Z2620 u59 59),(R Z3915 u60 60)⟩,⟨(R Z644 u5 5),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u57 Z3118 57),Z3992⟩,⟨Z995,(R u57 Z2070 57),Z3434,Z4090⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1337 u89 89) u122 122),Z2394,Z3760⟩,⟨Z510,Z1572,(R u120 Z2790 120),Z3933⟩,⟨(R Z747 u16 16),(R u37 Z1906 37),(R (R Z3209 u122 122) u125 125),Z4015⟩,⟨(R u85 Z1061 85),(R (R Z2169 u108 108) u122 122),Z3510,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
