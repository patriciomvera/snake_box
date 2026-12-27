import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 15906250925) (lf 136904298930389) (lf 1859763)) (node (lf 13892722831) (lf 34088551759894) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 2147688470) (lf 1459212463857246212) (lf 1044961022799544484) (lf 3293511)) (node (lf 15369314469) (lf 13893165199) (lf 139104396091565) (lf 131951596797976))) (node (node (lf 13221568645) (lf 12819226791) (lf 14832853203) (lf 17114833147)) (node (lf 5570224147) (lf 16711622825) (lf 140202699612375) (lf 3293449)) (node (lf 6241361947) (lf 127007486173319) (lf 131407143526599) (lf 3293533)) (node (lf 100617059377319) (lf 132506252353741) (lf 69826438291503) (lf 100066832859176))) (node (node (lf 13355835527) (lf 7583703081) (lf 53332555767837) (lf 139105000063196)) (node (lf 1286277) (lf 8389091357) (lf 123710025212121) (lf 3162407)) (node (lf 999887088542466190) (lf 7315529805) (lf 62129454227497) (lf 3211631)) (node (lf 26940786663433) (lf 981902380739747986) (lf 62129856946257) (lf 136351656640566))) (node (node (lf 92919001325701) (lf 1499315) (lf 123709890928845) (lf 1153061709118554334)) (node (lf 118207768879251) (lf 140200551866551) (lf 194620404039779) (lf 3178813)) (node (lf 15100813469) (lf 5436465223) (lf 1941613) (lf 123154966773776)) (node (lf 8560118009301034107016) (lf 51682885550102) (lf 9445818464107210014896) (lf 131955623329876)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 1062946280693858444) (lf 1117015867454570708) (lf 140754200363224)) (node (lf 927837190414786694) (lf 855785096552530086) (lf 12913153249393756520526) (lf 3187075)) (node (lf 10805780631) (lf 125908377182341) (lf 57731273252903) (lf 3244363)) (node (lf 1026915284316102788) (lf 8781650092566125265038) (lf 130307497500845) (lf 92369446043676))) (node (node (lf 1613957) (lf 16040583343) (lf 14698569883) (lf 17114816699)) (node (lf 1728659) (lf 516155) (lf 14967038159) (lf 3211543)) (node (lf 10805813403) (lf 126457663250566) (lf 1071984270166999206) (lf 3318163)) (node (lf 127005875314855) (lf 1080987069898670284) (lf 140203907735783) (lf 123156577386536))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 68725718556749) (lf 69827243532351)) (node (lf 954848893111255172) (lf 8388976669) (lf 123709890961617) (lf 3309863)) (node (lf 999903581216882830) (lf 7315628109) (lf 132506789404901) (lf 3342703)) (node (lf 468396903785332744) (lf 5704925252) (lf 508967238281003056) (lf 1753174))) (node (node (lf 86321394720901) (lf 12282388627) (lf 123709890863261) (lf 1148555359906676926)) (node (lf 100615582834823) (lf 17114325175) (lf 57731139264581) (lf 3326269)) (node (lf 88521223381137) (lf 7449731143) (lf 68727060930637) (lf 136349106503696)) (node (lf 1433773) (lf 118211661586583) (lf 9445818463007429755056) (lf 123159664394326)))) (node (node (node (node (lf 872488965) (lf 138553901154406) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 1794139) (lf 1153058409375531192)) (node (lf 7674566190327676371080) (lf 855784546461073558) (lf 140202833862875) (lf 3252619)) (node (lf 119309428072601) (lf 1630279) (lf 61029808136231) (lf 3178833)) (node (lf 30239321546759) (lf 53331750395921) (lf 1135037413527748780) (lf 117658213859356))) (node (node (lf 2617319431) (lf 26941189333009) (lf 53332555817045) (lf 68727732019293)) (node (lf 14295441555) (lf 4228341787) (lf 1843297) (lf 3326231)) (node (lf 14832345229) (lf 181425459019852) (lf 1908841) (lf 3309923)) (node (lf 127005338427527) (lf 6107603027) (lf 140203907735727) (lf 139649252048936))) (node (node (lf 22541666164741) (lf 132503030833297) (lf 105181121531399715726917660) (lf 69827176415294)) (node (lf 30238247673863) (lf 8523341883) (lf 9445746397716005191888) (lf 3244331)) (node (lf 53328528777241) (lf 14027432077) (lf 132506789404841) (lf 3309947)) (node (lf 101716705222823) (lf 14832836821) (lf 141303419363565) (lf 1966192))) (node (node (lf 112711552966797) (lf 12349489316) (lf 139103053652125) (lf 141304358969585)) (node (lf 14429642899) (lf 516129) (lf 486445941139456068) (lf 3178821)) (node (lf 55528357437477) (lf 7449731087) (lf 68726792429613) (lf 92369177608216)) (node (lf 1417261) (lf 999917878962077846) (lf 811091) (lf 136353804124246)))) (node (node (node (node (lf 4630814725) (lf 139654083887216) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 6376087635) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 15101321431) (lf 3326211)) (node (lf 12550643867) (lf 1468229558850871302) (lf 495453140528185382) (lf 3342673)) (node (lf 56628540137479) (lf 12396716473473078755344) (lf 62129856897071) (lf 131951865233436))) (node (node (lf 4765048839) (lf 26941055115281) (lf 51133398294557) (lf 141304224768237)) (node (lf 1286297) (lf 16845889723) (lf 53332622934096) (lf 3178789)) (node (lf 14966841505) (lf 14631420108) (lf 66528037642343) (lf 3195245)) (node (lf 1035927981531652230) (lf 14430150867) (lf 131407143362735) (lf 123157516910646))) (node (node (lf 84122371432583) (lf 3959873587) (lf 123709890977949) (lf 141304358887615)) (node (lf 47832446984199) (lf 69823216705591) (lf 9445746397715736690848) (lf 3178801)) (node (lf 6509830169) (lf 15906611405) (lf 136904835899561) (lf 100065222246416)) (node (lf 8560118009301034123428) (lf 52232641372183) (lf 141303419347177) (lf 117661971955796))) (node (node (lf 9731956871) (lf 34638307581975) (lf 1826911) (lf 141304224751841)) (node (lf 14429905047) (lf 1613893) (lf 130307766132933) (lf 3342661)) (node (lf 11611218085) (lf 16040730831) (lf 139104396091621) (lf 117657945423896)) (node (lf 368677) (lf 119311441764505) (lf 2056419) (lf 126458870415456))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 11611185293) (lf 123709622493337) (lf 1728691)) (node (lf 11745222791) (lf 101717107957927) (lf 69825498701903) (lf 1157564758855909600)) (node (lf 1677901832) (lf 1459221259950268420) (lf 1062975421309026468) (lf 3342663)) (node (lf 15369347237) (lf 16040845519) (lf 132507057627309) (lf 136349643374616))) (node (node (lf 1155205) (lf 11745419407) (lf 14967070931) (lf 16980599003)) (node (lf 369322658980085779) (lf 16711622809) (lf 14967070935) (lf 3326217)) (node (lf 6241394717) (lf 127008023044231) (lf 127008828350631) (lf 3342685)) (node (lf 96218610196615) (lf 123709085556881) (lf 13503521126143398363182) (lf 1376296))) (node (node (lf 11208417415) (lf 7583703057) (lf 68725987057741) (lf 140754468831452)) (node (lf 14295474309) (lf 368669) (lf 123710025212065) (lf 3211559)) (node (lf 999903581619568790) (lf 5436448781) (lf 66527500738601) (lf 3244399)) (node (lf 26940786647049) (lf 1744981) (lf 62129856716849) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 1532083) (lf 139103322218709) (lf 1153061709118554302)) (node (lf 10268893319) (lf 17114325179) (lf 15504023779) (lf 3195197)) (node (lf 10805780625) (lf 6376005711) (lf 68727060930661) (lf 125353990062096)) (node (lf 385069) (lf 119311441748167) (lf 8892402629997261095088) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1008925627905638552) (lf 140754200363192)) (node (lf 26940249612297) (lf 855785096552530070) (lf 12913288357932669026382) (lf 3195139)) (node (lf 12416393367) (lf 116561924366468) (lf 61029808365639) (lf 3260747)) (node (lf 1368103) (lf 1712209) (lf 139104127393965) (lf 100066027552796))) (node (node (lf 13221798021) (lf 16040452239) (lf 16846119067) (lf 16846119099)) (node (lf 14161240211) (lf 483379) (lf 17114587351) (lf 3227927)) (node (lf 121506840682651) (lf 647245) (lf 1044962122311188646) (lf 3342687)) (node (lf 127004935774343) (lf 1080978823360118928) (lf 132507192058063) (lf 125355600674856))) (node (node (lf 1122313) (lf 132503030849681) (lf 51132995575837) (lf 69826438225983)) (node (lf 1237015) (lf 1423205655862673436) (lf 141302345474265) (lf 3326247)) (node (lf 1318945) (lf 14027432133) (lf 136904835916005) (lf 3252619)) (node (lf 468400752277372936) (lf 6174711876) (lf 508967238012370992) (lf 1835104))) (node (node (lf 95117487743109) (lf 12416606373) (lf 139103322218653) (lf 141304359002361)) (node (lf 118207768879239) (lf 17114325167) (lf 59930162520133) (lf 3211583)) (node (lf 123705863938201) (lf 5302181903) (lf 68727060930605) (lf 138548129792016)) (node (lf 1532077) (lf 999917878962176198) (lf 1007715) (lf 125358687682646)))) (node (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 6376104027) (lf 2056315)) (node (lf 7674638247921714299016) (lf 12416639145) (lf 15101321435) (lf 3260675)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 495453140528414790) (lf 3211601)) (node (lf 56628540153895) (lf 62128917192721) (lf 1957999) (lf 123155772080156))) (node (node (lf 4764803079) (lf 3288719377) (lf 68725987057755) (lf 8389615709)) (node (lf 1286291) (lf 8254906427) (lf 53332690051153) (lf 3277083)) (node (lf 990879889489084556) (lf 1695949) (lf 62129454243941) (lf 3342691)) (node (lf 127005875298439) (lf 5704933395) (lf 132507191861423) (lf 1490998))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 105181121517887267174711324) (lf 69826371108926)) (node (lf 47830433718279) (lf 4228309039) (lf 8302034753247350751392) (lf 3260715)) (node (lf 2214830097) (lf 14832738501) (lf 136904835915945) (lf 83572547584016)) (node (lf 128105521160359) (lf 14564368581) (lf 132507192107217) (lf 2031736))) (node (node (lf 918828892453707908) (lf 1499191) (lf 8265136760400524181660) (lf 141304358969569)) (node (lf 118209782145171) (lf 4228259873) (lf 486445941139456036) (lf 3195205)) (node (lf 55528088969221) (lf 4058707078566841466894) (lf 13429734148748914294828) (lf 100065759117336)) (node (lf 3288703013) (lf 999917328870719638) (lf 811059) (lf 138552827412566)))) (node (node (node (node (lf 9463472261) (lf 138555109113976) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 8255168603) (lf 8523833435)) (node (lf 1204243) (lf 136901614297257) (lf 140202833862863) (lf 3350935)) (node (lf 14698127515) (lf 1468229559387742214) (lf 131407277777095) (lf 3178845)) (node (lf 10846928735012546469894) (lf 132506252353743) (lf 69826572574799) (lf 136349911810076))) (node (node (lf 11208302727) (lf 3288702993) (lf 68725718605853) (lf 1153060609606910172)) (node (lf 14295474329) (lf 1126004372998078618) (lf 53332622934048) (lf 3227941)) (node (lf 12819062927) (lf 1679437) (lf 62129454243881) (lf 3260781)) (node (lf 1384489) (lf 14698586323) (lf 1080995317645164718) (lf 125356540198966))) (node (node (lf 92918464454791) (lf 3691405331) (lf 139103053766869) (lf 140204578824415)) (node (lf 10256632912558071889926) (lf 69823216672815) (lf 9445746396616225063072) (lf 3309873)) (node (lf 6509830161) (lf 15906480269) (lf 136905372803241) (lf 1179664)) (node (lf 8560081976655523119240) (lf 51682885648454) (lf 132507057856721) (lf 123159530176596))) (node (node (lf 96216999387271) (lf 34088551858214) (lf 53332690034775) (lf 141304224686305)) (node (lf 118209782145159) (lf 55531042086981) (lf 130307766132901) (lf 3162439)) (node (lf 95119098552453) (lf 14027448463) (lf 132507057823949) (lf 123155503644696)) (node (lf 7315234853) (lf 136904298930391) (lf 2056403) (lf 131956428636256))))) (node (node (node (node (node (lf 155655) (lf 131956697071716) (lf 155655) (lf 155655)) (lf 15906218149) (lf 136903762026649) (lf 137454121795762)) (node (lf 13892706439) (lf 105015777091751) (lf 69825364451415) (lf 1157563659344281824)) (node (lf 17593863946248) (lf 125908377247941) (lf 1062977070777794724) (lf 3162443)) (node (lf 125905692565637) (lf 14966972559) (lf 139104127590605) (lf 138548666662936))) (node (node (lf 11074117765) (lf 16040452263) (lf 16846151899) (lf 16980598971)) (node (lf 1237139) (lf 136901614182553) (lf 17114587355) (lf 3326221)) (node (lf 6241361933) (lf 126458200178887) (lf 131407143297191) (lf 3162463)) (node (lf 127005338443943) (lf 132505178579089) (lf 13503584177088541343790) (lf 116559507521576))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 53332555702301) (lf 2089087)) (node (lf 1745053) (lf 1024045) (lf 141302345490649) (lf 3227943)) (node (lf 999903581619568782) (lf 6241755205) (lf 66528037642281) (lf 3285391)) (node (lf 216195324652584968) (lf 50583239802948) (lf 62129722499121) (lf 139650191573046))) (node (node (lf 756688309476966532) (lf 1466515) (lf 123709890928797) (lf 1153061709118423230)) (node (lf 12282175639) (lf 12819292335) (lf 15436906723) (lf 3277117)) (node (lf 15100813465) (lf 7449747535) (lf 62129722662989) (lf 126453501706256)) (node (lf 483375) (lf 122610110881991) (lf 9445818464107209818288) (lf 138552693194836)))) (node (node (node (node (lf 9798992004) (lf 131956831289446) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 1117012018962530456) (lf 140754200232120)) (node (lf 1771031555610981269512) (lf 828762948696850582) (lf 12913288357382577635406) (lf 3219847)) (node (lf 14563942553) (lf 125358017388676) (lf 61029808365607) (lf 3293515)) (node (lf 30239724216359) (lf 62128917192783) (lf 1080994217999302828) (lf 1277980))) (node (node (lf 1105927) (lf 1450033) (lf 9224371956933029675162) (lf 1144052860663316666)) (node (lf 10537345171) (lf 1007675) (lf 17114587343) (lf 3277079)) (node (lf 10537361549) (lf 745549) (lf 1071984270166769830) (lf 3162467)) (node (lf 100617059360903) (lf 1728595) (lf 132507192058031) (lf 126455112319016))) (node (node (lf 22541666164743) (lf 97318390276241) (lf 68725718556701) (lf 69827176546398)) (node (lf 30238247673875) (lf 1564735) (lf 123709890961569) (lf 3162411)) (node (lf 18143888220177) (lf 14832771277) (lf 128108608659625) (lf 3187075)) (node (lf 468400752277356552) (lf 14295916741) (lf 508966138500743216) (lf 1867876))) (node (node (lf 95118293082253) (lf 1515699) (lf 139103053717709) (lf 141304359002353)) (node (lf 118209782161559) (lf 1144019321196298414) (lf 55531981545509) (lf 3277119)) (node (lf 123705863938193) (lf 7449862223) (lf 62129722466349) (lf 139647641436176)) (node (lf 1532079) (lf 999917878962176150) (lf 1007699) (lf 126458199326806)))) (node (node (node (node (lf 4630585349) (lf 136355548954736) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 6241869907) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 12416639129) (lf 123710025162959) (lf 3293443)) (node (lf 1270064576834273307) (lf 56630687883271) (lf 495453140528414758) (lf 3260753)) (node (lf 56627600613383) (lf 12396644407632502292496) (lf 69826572574823) (lf 125354795368476))) (node (node (lf 2617434119) (lf 7583703087) (lf 53332555816989) (lf 8389501021)) (node (lf 1745043) (lf 12819325107) (lf 53332690051105) (lf 3293467)) (node (lf 10805797015) (lf 1794253) (lf 66527500755045) (lf 3228009)) (node (lf 819750800968704134) (lf 6107619411) (lf 140203773452495) (lf 116560447045686))) (node (node (lf 9739988966106397196292) (lf 1080961229026328744) (lf 123709890978005) (lf 141304358985967)) (node (lf 47832447000599) (lf 8523341879) (lf 9445746397716005191840) (lf 3309867)) (node (lf 6509830173) (lf 15906480325) (lf 136905372803301) (lf 85771570872336)) (node (lf 128105521160329) (lf 990910679573217476) (lf 141303419363537) (lf 2064508))) (node (node (lf 1215997189231337478) (lf 34638307680295) (lf 9298167940976811344028) (lf 141304358904033)) (node (lf 12282159239) (lf 401441) (lf 468429893160960036) (lf 3227973)) (node (lf 1315075283132653572) (lf 14027448519) (lf 13429788193594314162220) (lf 1245208)) (node (lf 401453) (lf 123709622509781) (lf 679987) (lf 139652339056726)))) (node (node (node (node (lf 1122437) (lf 139654620758136) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 6376087579) (lf 8523833403)) (node (lf 1812127763) (lf 136901614297241) (lf 15101321423) (lf 3178761)) (node (lf 981886983818403986) (lf 127008023109831) (lf 131407277777063) (lf 3244381)) (node (lf 10847144907794660253702) (lf 123709085573265) (lf 69826572574767) (lf 138548935098396))) (node (node (lf 13355786375) (lf 7583703085) (lf 53332555767885) (lf 140754468946156)) (node (lf 1253509) (lf 483357) (lf 53332622835744) (lf 3309861)) (node (lf 14966841487) (lf 5436448837) (lf 66527500754985) (lf 3309933)) (node (lf 26940786663461) (lf 14698602707) (lf 1144046262788145326) (lf 126456051843126))) (node (node (lf 92919001325703) (lf 3959840787) (lf 121510733455517) (lf 140204578824383)) (node (lf 10256777027746147745798) (lf 11732696719070832541742) (lf 1859683) (lf 3227955)) (node (lf 10805813401) (lf 8707854109071898083468) (lf 1080992019110461608) (lf 116557896908816)) (node (lf 8560118005452542083208) (lf 51682885648406) (lf 141303419347121) (lf 125358553464916))) (node (node (lf 113809185431687) (lf 34088551858198) (lf 69825498701915) (lf 141303956250849)) (node (lf 1253401) (lf 46734412128261) (lf 1062977070778040516) (lf 3211591)) (node (lf 125905692598437) (lf 14966972615) (lf 132507057823917) (lf 125354526933016)) (node (lf 892973) (lf 123709622509721) (lf 2056371) (lf 136354475212896))))) (node (node (node (node (node (lf 141838207991812) (lf 136354743648356) (lf 141838207991812) (lf 141838207991812)) (lf 15906218125) (lf 136904298930329) (lf 2039929)) (node (lf 13892968591) (lf 105015777091735) (lf 69825364418639) (lf 3162371)) (node (lf 2147688456) (lf 125907840311429) (lf 1892455) (lf 3195211)) (node (lf 15369281669) (lf 16040714383) (lf 139104127590573) (lf 139648178307096))) (node (node (lf 1351813) (lf 12819226767) (lf 14967070875) (lf 17114816731)) (node (lf 1269907) (lf 1116994424628641944) (lf 140202699579599) (lf 3293455)) (node (lf 414348759850500108) (lf 117661570228358) (lf 1071984270166999238) (lf 3211615)) (node (lf 100616656707719) (lf 132506252353681) (lf 13503584176538181550126) (lf 117659019165736))) (node (node (lf 13356032135) (lf 97318524493969) (lf 68725987057693) (lf 69827243663423)) (node (lf 1745029) (lf 1024029) (lf 141302345490593) (lf 3260711)) (node (lf 999903581619536014) (lf 7315497029) (lf 13282196226605860044840) (lf 3309935)) (node (lf 468400752277372964) (lf 6174711890) (lf 508967238281003088) (lf 1736788))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 139103322218701) (lf 1153061708313116862)) (node (lf 14429659287) (lf 140200551833775) (lf 1876069) (lf 3309885)) (node (lf 15100813457) (lf 6375989319) (lf 62129722662957) (lf 131951059927056)) (node (lf 163831125229612) (lf 119311441649815) (lf 9445818464106941382832) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 1117015867454554264) (lf 136904768684216)) (node (lf 6493974569610265067656) (lf 855785096552431766) (lf 123710025195735) (lf 3227907)) (node (lf 14563877001) (lf 125358554259588) (lf 56631493189671) (lf 3342667)) (node (lf 56628003282983) (lf 62128917192781) (lf 1135039063399170220) (lf 116558702215196))) (node (node (lf 1543577607) (lf 3288719401) (lf 1810525) (lf 2072701)) (node (lf 1253523) (lf 4228341811) (lf 9371954918371161194702) (lf 3293463)) (node (lf 14832345243) (lf 745551) (lf 1071983720075411622) (lf 3228003)) (node (lf 127005875364007) (lf 5839167571) (lf 140203907735759) (lf 131952670539816))) (node (node (lf 13745036271621) (lf 132503030833321) (lf 68725718491165) (lf 69827176546366)) (node (lf 47830433718291) (lf 4228341815) (lf 141302345441489) (lf 3195179)) (node (lf 2214830105) (lf 15906513101) (lf 136905372803303) (lf 3219847)) (node (lf 101716168335525) (lf 121510599237829) (lf 132507192107241) (lf 1884262))) (node (node (lf 112710479126669) (lf 1515685) (lf 139103053717661) (lf 141304359002337)) (node (lf 12282159251) (lf 516145) (lf 59930162274341) (lf 3350935)) (node (lf 1351717) (lf 6375989263) (lf 68726792429645) (lf 85772107743256)) (node (lf 12483674284) (lf 972895731106496662) (lf 1007667) (lf 131955757547606)))) (node (node (node (node (lf 4630618117) (lf 138554572243056) (lf 4630618117) (lf 4630618117)) (lf 7449600047) (lf 8255152219) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 16711622839) (lf 140202833862871) (lf 3318163)) (node (lf 1270064576834265106) (lf 1468220762757849094) (lf 468430992672604198) (lf 3293521)) (node (lf 56628540203047) (lf 12396716465226540220432) (lf 62129856897103) (lf 126454307012636))) (node (node (lf 4764917767) (lf 3288703017) (lf 68725718605909) (lf 68727664902236)) (node (lf 10537345157) (lf 12819325083) (lf 53332555735073) (lf 3326235)) (node (lf 12819112087) (lf 1794255) (lf 57731273498665) (lf 3178861)) (node (lf 1035923583082487942) (lf 5839151123) (lf 140203773452463) (lf 117659958689846))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 139103322218715) (lf 141304358887647)) (node (lf 47832446984211) (lf 8523341871) (lf 9445746397716005126304) (lf 3326251)) (node (lf 2214797329) (lf 13758931085) (lf 132506789388457) (lf 92368640737296)) (node (lf 6789194545579406164104) (lf 1761367) (lf 141303419363505) (lf 2080894))) (node (node (lf 1216014783430647814) (lf 30239992635415) (lf 9298154428528259072156) (lf 141304224751857)) (node (lf 14429642887) (lf 4161142816) (lf 486445941139210276) (lf 3293509)) (node (lf 1315106069726666756) (lf 14966989007) (lf 13429788191944442740780) (lf 116558433779736)) (node (lf 7315267629) (lf 136903762043093) (lf 67076786634802) (lf 125359358771296)))) (node (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 16040468655) (lf 14967087323) (lf 13946306041455445753914)) (node (lf 3422740499) (lf 12416524441) (lf 17114603743) (lf 3227913)) (node (lf 1286173) (lf 118211393151111) (lf 128108608413863) (lf 3277149)) (node (lf 10847144912193109417990) (lf 132505178595473) (lf 69826438291535) (lf 139648446742556))) (node (node (lf 11208351879) (lf 3288670225) (lf 68725987057749) (lf 140754468946140)) (node (lf 1745049) (lf 1024059) (lf 53332488618016) (lf 3326245)) (node (lf 855771900466610318) (lf 6241787981) (lf 66528037642341) (lf 3342701)) (node (lf 22542605918217) (lf 14430134419) (lf 1974385) (lf 131953610063926))) (node (node (lf 92918464454789) (lf 1378133375436873746) (lf 139103053766813) (lf 140203773386943)) (node (lf 10256777044238822162438) (lf 12819325111) (lf 6913040483) (lf 3309875)) (node (lf 10805813393) (lf 1695823) (lf 1117024664621449384) (lf 117657408552976)) (node (lf 8560118009301034123400) (lf 47834259308566) (lf 9445818464107210014928) (lf 126458065109076))) (node (node (lf 11745239183) (lf 30239925518358) (lf 53332690001999) (lf 1157564759124410608)) (node (lf 18143619768329) (lf 55531042021381) (lf 1062977070778040484) (lf 3227975)) (node (lf 11342749829) (lf 16040714439) (lf 139104396091597) (lf 126454038577176)) (node (lf 11879686309) (lf 136903762043033) (lf 1859795) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2086189847f07b5 0x1942411c2610515 0xebc1ee48258c2a 0x20a62f683c4904f) (w 0x17b4328482b8c6e 0x20be25383ea905b 0x20c60268051000d 0x402419c6010a51)) (q (w 0x1654327483581aa 0x20e62fd8660906f 0xf542bc80290619 0x20ee1dd86230c76) (w 0xce241ec5ef04f9 0xf7241fc49d0926 0x188431d48418bea 0x21161d783c69087))) (q (q (w 0x32423c0e707d9 0x212e0578849817a 0x213611082850371 0x210a363c7450d8d) (w 0x594089484f8cd6 0x214e26f851290a3 0x1dd43e984050f8d 0x1f4c20387ca90ab)) (q (w 0x1c1a42cc77510af 0x1d1439d485b8e9e 0x2176310863e8e77 0xbac0f7485f8cde) (w 0x218e335860890c3 0x1f22432c5390b95 0xa2a433c7cb07fa 0x17b4326486985d2)))) (q (q (q (w 0x18f2436c3db10d7 0x984434486f8c42 0x21ce16a865090e3 0x36a43ac5350fed) (w 0x1aa406e48778d52 0x21ee2b0864090f3 0x19ac3eb487d885e 0x1f1a440c7d510ff)) (q (w 0x15e43214883817e 0x1a5e34b86ae910b 0xcc436a87290e19 0x69c14646af83ce) (w 0x222605a800c910f 0xdae1b5837110d9 0x49c1b8c42f0c7d 0x79c34d86d690db))) (q (q (w 0x222e0d3828e8daf 0xbda446c62503dd 0x12ac423488f859a 0x1aae3a586aa908f) (w 0x7ba358c69b0d61 0x15fc321489183fe 0x1f2244ac4711127 0x6a4296489787fe)) (q (w 0x226e0d0828e9133 0x182a170c2e103dd 0x10fc3c2489d8cd6 0x2286150860a913f) (w 0x190a263c4c70c7d 0xebc1e448a38ac2 0x229e24c83f0914b 0xa32454c61b0ca1))))) (q (q (q (q (w 0x188c21648ab8c06 0x22be22f8338915b 0x136236ac6d503cd 0x18fa458c165093e) (w 0x20b41ee48b388d6 0x22de18e87c8916b 0x222245cc4ab0fad 0x2c40064889818e)) (q (w 0x22f612082f69177 0xa5c3b948bf85aa 0xb5417b48c18546 0x231616a827a9187) (w 0x12ba463c3550b1d 0x51c09f837d084e 0x23263158604884f 0x21ca465c0a50019))) (q (q (w 0x233624088c50bde 0x1a3a467c6210cc1 0x1c36888d18e96 0x1404102858e91a7) (w 0x234438448d589fa 0x722468c331000e 0x1a3443b48d78032 0x18b2346c0070d16)) (q (w 0x9a4302828b0572 0x236e077800c91b3 0xf6a46ec74b0e11 0x117c21648df8902) (w 0x98c0f748e18236 0x23962c284fe91c7 0x9ea473c6250c09 0x11c445748e98be6)))) (q (q (q (w 0x50415b82ec88e3 0x1a6c34c48af828e 0x8042ee88c68d33 0x60427f81e10a02) (w 0x17c4278469b8542 0x2cc00648c7878a 0x1812476c0c111d7 0x168c32748ef84ce)) (q (w 0xf1417c84fc91e3 0x23d613381ee91e7 0x181247bc6150c6d 0x102c30448f98c46) (w 0x23f60ac84ba91f7 0x23fe3dd85630f7d 0x17841ba85830671 0xa840da49018bce))) (q (q (w 0x179c10085de9207 0x241e1f28660920b 0xf9633383e50c11 0x240a484c3f70c11) (w 0xf94481c221050a 0x199a1f2c0470c16 0x182c193837d1206 0x147c292804707ca)) (q (w 0x177c482859087cb 0x242e31481ee9207 0x243624080d507c1 0xa5c0c588cd0f65) (w 0x1f1a466c7d70f92 0x233628f88cd1212 0x2332487c4a307d9 0x147c30548cd87ca)))))) (q (q (q (q (q (w 0x158431b48cd919a 0x244e28f88a09223 0x2456348868f000d 0x164248bc26f0c15) (w 0x24662f085e7069e 0x13fa48dc159020d 0x185431b8561122e 0x247608c8142922f)) (q (w 0x247e3e685630fa1 0x6d40f4821b1232 0x11c489860b052e 0x244e28f85250c5e) (w 0x1f4448cc159117d 0x248e3d187b31243 0x10fc30a89130c6d 0x244e1f287d7119a))) (q (q (w 0x10fc48989170fad 0x148c28f83e5119a 0x244e1a5830a919b 0x1d22464c3bd1191) (w 0x23143d949178dae 0x32c08049258bea 0xa5c49283c6924f 0x18da492c43f0316)) (q (w 0x10fc1e34929868e 0x62c13d85f51257 0x24be0d487a2925b 0x9c00680b30f19) (w 0xb1c3d9826104e2 0x23d4145492d925a 0x208c1f3860e91eb 0x24b416682d50f66)))) (q (q (q (w 0x2362496c51f008e 0xac006830b066a 0xc3a46cc4fd09fe 0x984138430f8056) (w 0x24ce0d281ee9263 0x2362492c9251259 0x236630783e707c6 0x79a496c2ff0f99)) (q (w 0x60c49848d391a6 0x24de1aa830a926b 0x13fc28089398042 0x236249dc1810d36) (w 0x18b40f681b5052e 0xefc13283350c0a 0x13fc015800d0616 0x71246cc04709fa))) (q (q (w 0x1f443ad824100a6 0x88c10d80930f46 0x18a433881ef038b 0xd2c1ab860511b2) (w 0xc2c03283bf04ca 0x5bc0c08183001a 0x62c27e84ff0056 0xd3c0e24357808e)) (q (w 0x18a42c781ef06b6 0x18143eb818b0ce2 0x3403283bf04ca 0x11c0b78183030e) (w 0x19c43eb41c58c5e 0x24f6014830a91b3 0x714280893f86aa 0x249431783571276))))) (q (q (q (q (w 0xf0c3ba85230a3e 0x1b440f341c5919a 0xf1c2f6863686af 0x25062f786369277) (w 0x158c49dc43f1275 0x13c24a1c7d10f9a 0x23644a149458bd6 0x1c26384833091b3)) (q (w 0x714466892511b1 0x233630b8636838b 0x1f5431089070c11 0x189447748d98fae) (w 0x86c0e881ef036a 0x10b20e8c5e7120a 0x23be31384a50236 0x2204292851f11b1))) (q (q (w 0x236622083ca9103 0x190a483c02b0615 0x13f4015830b06a6 0x71a492c5850057) (w 0x250e3e885410482 0xce4492857f0f9a 0x62c13586050c46 0x182c0e787a302de)) (q (w 0xd342ef894284d7 0x190c311847108e6 0x9ac01587cd0c7a 0x182c1f181cf0f46) (w 0x147c0c584b10c12 0xc741e185230a4a 0x56425e402b82de 0x24960af809884d7)))) (q (q (q (w 0x1f444a1c8bf0f65 0x220414b89478f46 0x19dc0e78159038a 0x248a0e7c7750056) (w 0x223c145494984c2 0x248c3d182411297 0x252633b81591292 0x2522032c01f00c9)) (q (w 0xac0e7860f07ce 0x147c3ba81c51102 0xae01586770fa2 0x5e413288e703dd) (w 0x6942918047001a 0x183c1f1802b02fe 0x1eca015c51f039e 0x740f041cf9186))) (q (q (w 0x340ac81cf045a 0x6a4023827104ca 0x1a7402b41cf8a3e 0x239e00386870d12) (w 0x73a4a4c4a30671 0x714440802b0542 0xa5c498402b8eea 0x253608c82ba839f)) (q (w 0x253e348868f1061 0x208a491c5bf1245 0x161c27f4951852e 0xac4a8892292a7) (w 0x248e3ba81c51102 0x248a4a3c0f9128d 0x5642df8947111e 0x1dd40e288810482))))))) (q (q (q (q (q (q (w 0x2312491c02b0f46 0xce4311860504ae 0x1ecc10d85e10afe 0x251e33b818b036a) (w 0xce42bf834d0c85 0x251c14186050c46 0x182430583e303a2 0x147c02387d10cee)) (q (w 0x74618e85230a4a 0x2314141c5ef0ca1 0xac49181d087c7 0x1a015c1c51102) (w 0x1f520e8c6890d0e 0x412015c1c50056 0x11041e341c582b2 0x73c01388ea8a47))) (q (q (w 0x1a26205860e8d0f 0x110425d4881852e 0x248e06a83de91d7 0x19a24a3c0cb07c1) (w 0xebc491495585d2 0x25661d7892a92af 0x1a224adc4790975 0xf0c28f84b10542)) (q (w 0x33441846898056 0x1a443478101020e 0xb1415f81e70da2 0x6d43d3820b02b2) (w 0x256402387b70d12 0x1a263ba802b0faa 0x1a1c347c2c70f21 0x1f544ac80470d12)))) (q (q (q (w 0xbe41e246878056 0x1a4606881048d13 0x19ac3eb831111bd 0x1eda368c3af0d0e) (w 0x148c2fa88c51102 0xf0c28f818b0962 0xac368866b0fea 0x23b43c846878d0e)) (q (w 0xac02386d10d0e 0x1b4631086628d0f 0x23ea418c2cd0501 0xf0c015851f0d0e) (w 0xb4448b402b8962 0x193432882170b46 0x22061fb87c88d0f 0x116c19c48fb8f8e))) (q (q (w 0xfb24afc46d12bb 0x170c25e49618772 0xf7c2fa827e92c7 0xc26184850092cb) (w 0x22224b3c5f507bd 0xae01587c7008e 0xfb24b4c6450d01 0x1b404a496b88f2)) (q (w 0x25be0f087a292db 0x1ec24b8c2510129 0x1f5a4b9c7a70902 0xb8c33449758902) (w 0xac023884a92ef 0x25e6202860e8057 0x25c04783510751 0x29e053814092f7))))) (q (q (q (q (w 0x168a4bec5630c6d 0x55425d497f922e 0xa944bc4981888e 0xcc442d87269307) (w 0x25da4c2c48d10b7 0x88c04449778c52 0x261e1c984be8113 0xffc4c4c2a30c1d)) (q (w 0x26362ce864c9317 0x21ca4c7c0e50515 0x264e24089918c2a 0x1f5a4cac4050c11) (w 0xa5c30543e587ca 0x26662b085c8932f 0xf943eb86730f95 0xa744c743e58056))) (q (q (w 0x179c1a785e0931f 0x26761fb860e9337 0x267e1ef85f10a25 0x25a4d0c44d1089) (w 0x165432649a380fe 0x269e22683c6934b 0x182a4d4c4010c19 0x26b62a789ab8cfa)) (q (w 0x26be2a584e30a55 0x73a4d8c49507d5 0x123c1f549b3804e 0xefc1f749b5877a) (w 0x3cc00649b781e6 0x26ee029875a9373 0x14524dec49f0cc9 0x1d3c37949bf89be)))) (q (q (q (w 0x9c24e0c7130de7 0x270e0f582630312 0x271602280470519 0x16f24e3c47709a1) (w 0x168435749c986fe 0x17c428b49cb8b3e 0x273e2718528939b 0x26fa4e8c03b0225)) (q (w 0x17ac28949d38b2a 0x275e30a864c93ab 0x13624ecc49909b1 0x13524edc39b092a) (w 0x14ba4eec48f08b2 0x44a4efc5930622 0x152c30749e1803a 0x27364e683de93c7))) (q (q (w 0x1f3a4f2c3f512c1 0x15e431e49e78a7a 0x224610e889093d3 0x198a4f5c03d0a55) (w 0x180413849ed8bf2 0x27c61a784da93df 0x201234cc699000d 0xa324f9c5450a86)) (q (w 0x1fc0a349f58366 0xb8617382e093ef 0x98441182210519 0x27e631281ef05cf) (w 0x27ee0c582cd051d 0x1d9a4fec5950b91 0x208a3b3c241047e 0x137c28b49ff85c2)))))) (q (q (q (q (q (w 0x280e30986409403 0x281601d803f011d 0x281e00580090191 0x149a504c0430511) (w 0x18543274a0b89c6 0x1f0c163878a941b 0x19942d8890a941f 0x189c19c4a118cce)) (q (w 0x1e5a50ac6611427 0x1e3250bc811058e 0x286e3ea8a19858e 0xc0c19888dd0de9) (w 0x28762b1856911bb 0x21a250fc5450fa1 0x2842510c26101ca 0x288e2d4897710c2))) (q (q (w 0x1992512c5f90a05 0x289e48581ef05c6 0x622514c88d0c7d 0x222012c0250406) (w 0xa545104089807e 0x274e29989d29443 0x1a1b5c48706d5 0x1a2c00346958d2a)) (q (w 0x1e34980068d17 0x79a349c6cd03cd 0x1b4c0f346cd8d9e 0x1b3e36e825e83cf) (w 0xcc212fc6df04bd 0x1c1c19846d38e0a 0x1b7e38583308dbb 0xcc2382c70d0661)))) (q (q (q (w 0x1cbc27043318e1e 0x1c2e39984e08e0f 0x1382386c73109c1 0x1d4430f44e18e5a) (w 0x1b063a686c08c3f 0x1c9237dc74d0df5 0x1d34349470f8e9a 0x1b4e3a686d28d27)) (q (w 0x1b8a270c74d09c1 0x1d3c39c46e38e9e 0x1a2e3a7868a8e4b 0x1b72366c74f0d99) (w 0x1d2c34f46dd8e9e 0x1aee3a586ba8d3f 0x1bd2362c74b0d89 0x1d2c37f46f58e96))) (q (q (w 0x1cb63a587348dff 0x1c1a367c74b0d9d 0x1d1438a47078e96 0x1e3a280068e2b) (w 0x1b7a0f3c74503cd 0x1ca435046df8e8a 0x1a9e39486a68d43 0x1bda35ac7290d69)) (q (w 0x1ca438046f78e52 0x1c5e39487168e03 0x1a52390c7290e41 0x1ca438246958e52) (w 0x1afe37786be8e0b 0x1b2a35bc6ef0d6d 0x1bbc35146cb8dde 0x1ba637786e88d47))))) (q (q (q (q (w 0x20ea352c6ef0d49 0x156434d46ef866a 0x1ca62a187cc8d37 0x177a397c1a90a55) (w 0xa2a398c57b0742 0xd1c357473385c2 0x1cd627984f503ee 0x1ce62a885a90bc1)) (q (w 0x1efa3a2c24305ed 0x1f323a5c7bb0a7e 0x14fc3f0474d8a7e 0x14fc406474f8fba) (w 0x69c00647518a6a 0xa32515c8ab1077 0x193a516c0fb140a 0x17e4309852f0b26))) (q (q (w 0x28c630e8872945f 0x9c2519c4ab119d 0x270c1318a35804e 0x5cc37883009387) (w 0x28de27984f10da6 0x28e627985eb0c6d 0x28ee1d983b111a1 0x1ecc16980cd11a5)) (q (w 0x40416680cb12a2 0x564028804d05ee 0xe3c25f4a3d8482 0x29060268a3a947f) (w 0x190c31f82011119 0x290e1fb860c911b 0x1722522c6210cc9 0x29262b08a478b26)))) (q (q (q (w 0x9c401382050311 0x9e321863f0bfa 0x2452525c18b038d 0x11f44544a4d819a) (w 0xe341c783309153 0x29462fe8640949f 0x26fa529c5fb07dd 0x1ab406f4a558326)) (q (w 0x21f42e640df800e 0x1bac16e46ad897e 0x98c4a6487d8d9a 0x41413c81ca94af) (w 0x128c1de88e094b3 0x14452048e18c46 0x1104520c107078e 0x29763a385a694b7))) (q (q (w 0x188c03ec07d0671 0x4c40598641001a 0x1a4037806d0b1a 0x15da52fc099012e) (w 0xf12530c7050e7a 0x5cc27781911476 0x402531c1cd0396 0x13434c4a65819a)) (q (w 0x299e532810700a2 0x12f421e84830661 0x9f2534ca4f097e 0x29b60668a6b84b6) (w 0x201e2a28541100d 0x12ea537c4310789 0x29ce2188a7188fa 0x13b453ac19f038d)))))))) (q (q (q (q (q (q (q (w 0x26342fb859514ef 0x18fc2b086130b92 0x10bc25983030c86 0x4041e383c9013e) (w 0x1440268a3b122a 0x1c2436581070dea 0x29cc1c7838d14d2 0x29a62558a44931b)) (q (w 0x12fc2e6842f1145 0x29e627685f69147 0x9f253dc4a10671 0xec41e34a7d8bea) (w 0x299c527843114ff 0x2a0e21783c69503 0x17242b08a858c82 0x164c2558668950f))) (q (q (w 0x1440268a3b150e 0x1ab41c7838d020e 0x32544c2cd0c42 0x51c03c8a8b8182) (w 0x3e40af8a8d8166 0xbdc0ac8a88951f 0x10c425d4a8982b2 0x19a437584790dba)) (q (w 0xaa42c9821705ba 0x1edc17b82e9150e 0x1440268a3b1512 0xe341c78a81020e) (w 0x191431081590d5a 0x228a543c8070f8e 0x2a0c446498d931a 0x3e410d8290911b)))) (q (q (q (w 0xb3452f888d0fea 0x1f1417b815f04c2 0x28ec4c6876d0f3e 0x41c0258051009a) (w 0xe341c78a8114b6 0x564451838b0726 0x16fc2588a870d06 0x1b92446c7c7100e)) (q (w 0x51a0f3c2cb03ce 0x10f451f498d80f2 0x297e21a8a70947f 0xc02538c1ff0311) (w 0x2a0627884f302e6 0xb5c36b4a878bd6 0x297c52782c30552 0x11e43284a8985ee))) (q (q (w 0x1e3454487d69523 0x12c434188a3018a 0x223440381590b7e 0x29644a783569147) (w 0xbdc167894f85a6 0x1392544ca650586 0x3e430283f30a42 0x79a290c7b304c2)) (q (w 0x11bc3c64a9383fa 0x17242b08641152b 0xbdc16686690b26 0x2a5e40386210956) (w 0x19a254cc1930a2d 0x2a2417b82cd0a42 0x228c3108a970956 0x22341dc880702b2))))) (q (q (q (q (w 0xd6431f45218f92 0x228e2548948911b 0x252626f85950a25 0x110452d838d097d) (w 0x17bc13d4a97947e 0x2a760c8827e9537 0x263254fc5610b8d 0x1b4047498d81ee)) (q (w 0x171a551c0791543 0x3445264aa586da 0x14861208520949b 0x293a553c43f097d) (w 0x12fc30b82ad0dae 0x10fc51c4aa98c6e 0x96436a4a398ac6 0x13ac0e385f7031a))) (q (q (w 0x1341e2869509de 0x298c1d8841b00a2 0x12ec25f838d149e 0x12f2275c567147e) (w 0x293c19885cb06da 0x17ac30b8a3694c7 0x12fc1c68a40946f 0x13cc26f819e9483)) (q (w 0x159c0b881c71557 0x41c165804d03c6 0x10c453186cb0dd2 0x1ba654b8a3f1482) (w 0x10c433384eb148d 0x299c40f8a630956 0xaa437482d514ca 0x56417b8a3f059a)))) (q (q (q (w 0x85c55444eb9012 0x158c0b885c905ee 0x1eea374c43f1472 0x1d8c25d8479151e) (w 0xe3452d87950726 0xbdc16684bf071e 0x2904532894e9483 0x1ba417b82bf058a)) (q (w 0x13ae275843f02b2 0x1b5c554843314c5 0xafc162838f042e 0x56417b85cd0b92) (w 0x13ac3f287dd0ac6 0x16fc25882410d0a 0xc02275c8070a42 0x253e0e684f700a2))) (q (q (w 0x169c36b82a91049 0x290410b82f69483 0x2a0426f894f02e2 0x1b4c36e86f10e82) (w 0x10cc25b84b314c6 0xe341c78a370c6e 0x28de2b185cd0b92 0x1f32520c4a907e1)) (q (w 0xf0c12087d5146e 0x13ae403852109d6 0x90451b81590dd1 0x201c27587eb0fe6) (w 0x3dc00644eb8a42 0x3ec4dc452181e2 0x83c108864e8dd3 0x83c10886529373)))))) (q (q (q (q (q (w 0x1cdc53f86d2946f 0x12ec1a083630aea 0x1b743894a47897e 0x41401a81c894c7) (w 0x298c1cb4a7f809a 0x2a5e1748a44951f 0x1cdc2ba4aa98cda 0x7dc1a08aad8da6)) (q (w 0x291e0fb8a46955f 0x29cc3d98aa90fad 0xe5c38c8a6314ce 0xbec3e88479047e) (w 0x231c25f84bb06c6 0x13ac0ac87d5148e 0x298e0fb8aac948f 0x83c1068a9b1371))) (q (q (w 0x17cc0de827a9537 0x15d2556c4f109ee 0x19b44674ab183ee 0x1ef43e285a91567) (w 0x70413f4ab58f7e 0x1440834ab7820a 0x334068868b1573 0x2ac454085f3156e)) (q (w 0xe5c38986f30e4a 0x188c18e83389503 0x137426f86050f9e 0xcf413084f107e6) (w 0x2abc1dc80f90676 0x13ac3e38a8f0f66 0x2ade23e836308f2 0x2abc16a833d1559)))) (q (q (q (w 0xd8c2758ab7151e 0x16a42724aaf88fa 0x19b446782610c0a 0x1f5c3d983b90c42) (w 0x291255bc7d10f8e 0x1b3c1ab4abb8cda 0x13ac55b4abd855e 0x2ade11f8aaf08f2)) (q (w 0xd0433282cd1559 0x2a043368621067a 0x2abc55b87d10fae 0x11e452384eb047e) (w 0x56425f84bb06c6 0x2a062f98516948f 0x17da523ca470fa9 0xbec4634aad89be))) (q (q (w 0x1c5c1cb4aaf8ade 0x251431b4ab78daa 0x2ada55fc56f067a 0xafc25f8abf06c6) (w 0x27064e08396956f 0x5640fa822f156d 0x23f452384eb047e 0x2ad655a87c2948f)) (q (w 0x26fa55bc0370a2d 0x13ca560c211041a 0xbec51d4ac389be 0x144a562c3c70796) (w 0x70c0834ac786da 0x2ade01a8ab69593 0x207a565c33d0601 0xb3413d4acd8956))))) (q (q (q (q (w 0x2b462d485e6959f 0xe5a569c4df09e1 0x13da196c32f065a 0x298a56ac3450692) (w 0x5645644ad78692 0xb443a088f095b3 0x2b0c2f586af0dba 0x2b5c56c8ad509e6)) (q (w 0x291c27584130906 0x1cfa478c237045e 0x22a256dcab10dae 0x2b5e56d8ad705a2) (w 0x13cc56185eb0d0d 0x2b6c279468795ae 0x194c32682d10bd6 0x2b6419f868706ca))) (q (q (w 0x291c27588f1097a 0x1a1e11b822f02b2 0x23c6168861d0ca1 0xdca56bc4131309) (w 0xd24278431b8636 0x2b342d4866695bb 0x2b7e40b881f1022 0x2b7a570c4df156d)) (q (w 0x2ad256fc81f05d2 0x2b5a571c7c50956 0x10c436e4ad795aa 0x1c9455884f71596) (w 0x2b541cb87130de6 0x1f42379cad7097a 0x1c963ea87d70cda 0x2b7c56bc85d0fad)))) (q (q (q (w 0x280455a87258e4a 0x2ad6217847906ce 0xd84500872515c5 0x7043798ab5097a) (w 0x56411f842f020e 0x291c2758ad91572 0x29a2343c1590d0e 0x70408346f38cda)) (q (w 0x17cc36a82cf04f6 0x1a5439f8ab109e6 0x2b5411b822f0d32 0x29fc08080cd1572) (w 0x291c27586871592 0xd9432641c182b2 0x1f3a343c483097a 0x18d427b47258366))) (q (q (w 0xafc34986f10602 0x56455c843f0886 0x70456c822f046e 0x1a420e0c7cd148e) (w 0x14434a4691809a 0x28605083c6948f 0x1bac55ac68705b9 0xbdc15486af0d9a)) (q (w 0xfb4062840e9593 0x16a43424ad98bf6 0x2b6456fc6650cd2 0x9841488725036e) (w 0x28043eb87b30f1a 0x2b9623c898506ce 0x6dc56c85a90cd1 0x1e3413082910e4a))))))) (q (q (q (q (q (q (w 0x1f9a392c4ab0f66 0x1f4256cc79f018a 0xd845008ad90e4a 0x14c57284bd151e) (w 0x82c16b82130396 0x12c407e80cb1592 0x40417b82cd0376 0x111c31982c50c5e)) (q (w 0x2aaa564c4430866 0x5c40fe81c714fe 0x1bac37686cd0d8e 0x15d454386868d8f) (w 0xb2c21a84450e0a 0x1b5437086f10e6e 0xaa436382dd0d26 0x1b2c37c46ed85ee))) (q (q (w 0x29fc561894f033e 0x5c40fe81c715aa 0x1440e646ed8dda 0xcb425e4a8782e6) (w 0x123425e4aab8826 0x2aac229832b067e 0x1b9c38787150e42 0xcae16586e10dca)) (q (w 0x1f5c310866d10d9 0x4943e881210faa 0x84c0e580530656 0xbdc15481e305ae) (w 0x9fa090cac90dda 0x253c12d80cd037e 0x1a4c36a86f10d2a 0x110c31a82c5150e)))) (q (q (q (w 0x71c13c8100824b 0x2a2419546ed82e2 0xb5402981250dda 0x4843488a5905a6) (w 0x1b72090c2f70552 0x29fc0cf86c3156a 0x71c56184f30bd6 0x1b1c0f3817103fa)) (q (w 0x110421e843f0552 0x6cc54541258862 0x18fc336880d0f32 0xa443eb87d50c42) (w 0x98404d81010196 0x1b840268ae303a2 0x84c1658107137e 0x4940f1821705ae))) (q (q (w 0xbdc15482cd085e 0x484220843f150e 0xb2a04dc4eb0382 0x1a4400386e50dda) (w 0x10fc220809b14ca 0xbdc1548a870242 0xa4204dc1c109d6 0x56404d41218366)) (q (w 0x49616686508137 0xfc2195c0f90521 0x13456246c788f2 0xcf41a088c68ddb) (w 0x1b1e18886c6918f 0xf1420d84ef0c6d 0xd448a8a3b0e12 0x4140e681cb0142))))) (q (q (q (q (w 0x106e1b18ab90dda 0xaa4109817103cd 0x296c17b81cd0396 0x231c1b1841b0dda) (w 0x106e55c84bf0976 0x194203bc0770119 0x3e4392408d8906 0x26fc56c87d10f66)) (q (w 0x85c16b82d30426 0xb1416686cd0416 0x12c407e82f7057e 0xe5c38981c10376) (w 0x12fc25d8363157e 0x14c16384eb0136 0xcf44e04725820e 0x84c549494f9596))) (q (q (w 0x270615481c709ee 0xcb424682d703cd 0x1b84372870f0e2a 0xd8c4e081710596) (w 0x1a9438c448d8552 0x19e1a18067072e 0x107408b80070d65 0x4040338127013a)) (q (w 0x14c4a7848d0586 0xbdc1548107009a 0x12fc25d8363150e 0x1c9404d81c109d6) (w 0x19e30e864e800f 0x21ba04ec5af119d 0x70420d448d8b02 0x252003c0070136)))) (q (q (q (w 0xe2204dc081073e 0x2041cf85ab063a 0x11bc3b541c18952 0x564003441b8eaa) (w 0x13ae336885c800f 0x20aa003c0070f99 0x15ca30ec33d0682 0x1a352c7050e7a)) (q (w 0x1b52003c7c90e52 0xbda359c22f046e 0x6bc294470f85ae 0x19b424647158b5a) (w 0x1e00387d28e4b 0x18da3b5c2d305ed 0x8bc11b86af0ade 0x1854241847d05ee))) (q (q (w 0xfca4a7c2bf05aa 0x62c0e449c18772 0x29fe47886ae94b7 0x1902544c3b10789) (w 0x1443764a938c4a 0x2aae26f84f48ddb 0x145a55ac7470b45 0x137c29b8a5506d2)) (q (w 0x164c3264abf8326 0xcb44638a8e9593 0xfc2196ca670e32 0x2b8e0658ad98622) (w 0x15842ea847506b9 0x304014833900d6 0xef400686370a4e 0x7bc1f985ff077e)))))) (q (q (q (q (q (w 0xa3416f802b0366 0x3e40e0895105ce 0x1f543eb8615087e 0x267433b86710f8e) (w 0x26ec258854f132e 0x32035c29704c2 0xfb407d80f31366 0x28b223ac3b907ee)) (q (w 0x944064815f00da 0x6dc0f7800b0012 0x2544173828d05be 0x3f4035847501f2) (w 0xa5c13089bb0376 0x10944e1862c80d7 0x19c42a784e50c0a 0x290c1dc899d0cee))) (q (q (w 0x23c036878c884b 0x7bc25d82510882 0xb9c16f8139027a 0x10943e380f912a2) (w 0x98414b806b08f2 0x1ae4dd804b0376 0x3209ec6250c79 0x1144444425818e)) (q (w 0xfdc1f6847587d6 0x253c41245d58772 0x149a316c43f05aa 0x19842fc86271202) (w 0x153c51185a904a2 0x14dc19649018ce2 0xcb41b184ba865b 0x1f5c48087cf097e)))) (q (q (q (w 0x14c2df843f0c5a 0x8a4513432d9376 0x12362468a45119e 0xce2316ca670661) (w 0x10f4376490191c2 0x1bb6241847d0c5a 0xd7c321857f1201 0x110421e878d0c5a)) (q (w 0x18b645484bb085e 0x12343eb82d50dda 0x1f1c19687d50cee 0x1ecc3e680070baa) (w 0x10d42228a8e865b 0x2954135859f0976 0x1e34298854f0f9e 0x14c2df80c51212))) (q (q (w 0x9ae4c887d50cee 0x19dc135862d0f8d 0x1f5c16a89910faa 0x1ecc19684790956) (w 0x1ae3e6800700d6 0xa5c49889b30311 0x7bc2c0863c84d7 0x17560b884f6865b)) (q (w 0x14a2035c06b020d 0x19c42d486610bf2 0x17e4293462d8a9e 0x18b42d4802b0cc2) (w 0x2842316c6710a9e 0x11f438246ed85d6 0x8bc3b549018906 0x120c23e87088ed7))))) (q (q (q (q (w 0x253e2f788c49213 0x286a4e1c3b114dd 0x10fc25d4a23818a 0x299e335886e9487) (w 0x90407c888f12a1 0x1ac00387d10f66 0x2b963358a4494df 0xfac1f680450849)) (q (w 0x1f541628a3c95cf 0xbdc16682cf15ca 0x248445c82410fae 0x90452c49218fa2) (w 0x1f3412082f70a82 0x1c53789210fa2 0xe4425f400780d6 0x248652d828c80d7))) (q (q (w 0x28f6065831107e5 0x29661f985ff0a55 0x1a52dc43f0f85 0x8940da400782b2) (w 0x1902537c52b0a4e 0x8a42dd4ae9840a 0x2bb652288cf15d7 0x32577c88d14cd)) (q (w 0x16bc4814af1877e 0x15fc23688429207 0x92c03f80949087 0x16c4175866295e7) (w 0x1e00387c895eb 0x9ac31e8205039d 0xbda57bc66b0c42 0x9240f74af99582)))) (q (q (q (w 0xd541864afb849e 0x2bfe01c831695fb 0x2c0618186f70e79 0xbec4154b038ae6) (w 0x66413f4b058ade 0x2c1e25083ea8333 0x14a2584c2ff0795 0xf96322852707ca)) (q (w 0x146e28d837f0651 0x2c2e23084550671 0x15ca586c3ff0c19 0x1ca587c6930e6e) (w 0x6e04a80970036 0x275a588c15511d5 0x19e43064b138b2a 0x2c5e339860c962b))) (q (q (w 0x131a58cc5630b91 0x101c58a44c38986 0x2c6e2bc863a898f 0x14124f5c03b13d5) (w 0x14fc3d74b1d8af6 0xdf41944b1f8f56 0x2c861df83ef07da 0xc0a591c5950ca5)) (q (w 0x262592c1d10de2 0xda418c4b2780da 0x2cae2c386409653 0x2cb62be818309fd) (w 0x182a597c56311ed 0xac2944b318a9e 0x138c27f4b338a4e 0x2cde2aa860a966b))))))))) (q (q (q (q (q (q (q (q (w 0x138c27e4b398ce2 0x3d40064b3b8a96 0xee41f74b3d81de 0x9845048950967f) (w 0x152c2718b329413 0x2d0e2cd864c9683 0x11ca1b5c36b06e5 0x118c32143738666)) (q (w 0x2d1e07d8b3e968b 0x13ca5a4c0f50519 0xf1a5a5c4df0a66 0x181220cc4130832) (w 0x5640804b4d89c6 0x2d462408b10969f 0x135a5a9c5b10ccd 0x2d5e33d8b55874e))) (q (q (w 0x211a5acc5a90cc1 0x134a423c3b907f2 0x126c3334b5b8716 0x127c3334b5d8b5e) (w 0x16bc256866696bf 0x2d8e31088b296c3 0x2bd25b2c5850c81 0x19e44594b678c42)) (q (w 0xfb41be83ee96d3 0x2dae1fb83ec86fb 0x18225b6c23f05ed 0xb543274b6f8a9e) (w 0x2dce2a5860896e3 0xfb25bac16709b1 0xfc25bbc3eb008a 0x2dda5bcc0f7063e)))) (q (q (q (w 0xfca5bdc3b907ee 0x19f43044b7d81ee 0x15e427f4b7f87f6 0x2e0e0b084d49703) (w 0xc362bc857f0619 0x2bae3308aeb0cc9 0x4725c2c31f07e5 0xbda215c6250856)) (q (w 0x17ec5bb4b8782a6 0x27c64f886429713 0x163a09ec5790279 0x138c2804b8b840e) (w 0x2e3e0a78100971b 0x2dd2456c48f1159 0xef45bb4b75893e 0x2e4e2a9860e9723))) (q (q (w 0x24f25cac2410b95 0x6044ce850111ca 0x1bc04c499d8542 0x18844f443a5874a) (w 0x2d9e3368b66972f 0x1782246c66d0919 0xca41f545b38b66 0x243e1de890e9733)) (q (w 0xfb25cdc29d0c1d 0x6a40ee4b9d877a 0x2e861748290973f 0x18325d1c67b1109) (w 0x19dc3054ba58cd6 0x2ea623183d4974f 0x4825d5c1a90519 0x153c5d34121859a))))) (q (q (q (q (w 0x2ebe2178640975b 0x67a04ec49b0139 0xe6c4814bb18d8a 0x9fa481c6750666) (w 0xb8c52b4bb39082 0x92c52bc1ef1216 0xc8c5784bb584a2 0x2e6a578c3f107da)) (q (w 0x87c2de4b9b87fe 0x2ee61318270976f 0x9240ef4bbb8302 0xebc1ef4bbd834a) (w 0x2f062008608977f 0x252549ca9303dd 0x29a5e1c201040e 0xef445640a7814a))) (q (q (w 0xadc08e48ad88ae 0x2f1e17086d0978b 0x210606a884104f9 0x502583c3bd160d) (w 0xff41f84bc5978a 0x16242814bc981da 0x8ac1c385ba9797 0x9fc01c83de979b)) (q (w 0xd8418c4bcf81b2 0xb5424088b497a3 0x2f4e382861e916b 0x221a43bc6dd10ed) (w 0x6bc4e7488781f6 0x21ae43583dc939f 0x168c1cb87170e8d 0x12ec19f864d0d0e)))) (q (q (q (w 0x2f562408159097a 0x254a5ebc1870615 0x6ec1534bd98306 0x2f762d486d097b7) (w 0x1ab25efc6a300a9 0xe4e121839302b6 0x199a586c2a31619 0x182a5f0c59308f2)) (q (w 0x2f962ad8be38ce2 0x2f9e33485fb07e5 0x182a58bc3fb162d 0x12043264be98ce6) (w 0xdfc1934beb8c2a 0x16a41f24bed8a52 0x2fc614d860e97df 0xa742634bf38816))) (q (q (w 0x2fde1bb84da97eb 0x23f25fcc33f08a5 0x17b446f4bfb8902 0x25325fec68706c2) (w 0x19c4598494d84ce 0x2fbe2a78bee9663 0x17a25ffc5810c85 0x27c2600c57f0742)) (q (w 0xd6c5c549f188ce 0x282614b8a089717 0x2f725b5c3b916d5 0x14d45004bdd8cda) (w 0x300e29a89be9403 0x2e5a570c53515c1 0x15445de4b978cda 0x25e61518978977b)))))) (q (q (q (q (q (w 0x2522377c45b0ddd 0x14d456149498a66 0x2c162248b04980b 0x2bba590c00b1641) (w 0x55c5b64aef8c42 0x26762ac899c96db 0x2bba52ac53714a9 0x11245574aef8cd6)) (q (w 0x231e19f88c6955f 0x200a30ec4490c39 0x1d92603c53d0a86 0xcc23b1c7630a6a) (w 0x1e8a604c431087a 0x26ec3ba4c0b93ce 0x65402681c8981b 0x304633788ce981f))) (q (q (w 0x182a5aac67516a9 0x9442f44c138536 0x188c22f863e982b 0x30662ad8ba6982f) (w 0x1cf260dc4e50c09 0xd54321473d8e2e 0x307e14b860c983b 0x1832610c3d1004d)) (q (w 0x30962028c238546 0xf7a613c353120d 0x1352614c3b7019e 0xaac13d4c2b881a) (w 0x1452617c2a9185b 0x84410788e991d2 0x30ce06a81029863 0xce261ac6210c09)))) (q (q (q (w 0x30e622b8c3788ce 0x1e143e18a21103d 0x30f606783dc9877 0xf6c067831311a1) (w 0x1c9c2454c3f904e 0x57408e448b8dba 0x9fa620c1470292 0xf12621c0d704b6)) (q (w 0x5da622c4491252 0x1ae40bb41f383e6 0x31263a687d0988f 0x1812192c3250091) (w 0x16dc33446558caa 0x13c40fd85749897 0x13522bac5f109ea 0x11ac3204bf797ee))) (q (q (w 0x313e24b83f2989b 0x31461d0846909ad 0x314e10682150b95 0x2ea25a1c5ed1685) (w 0x11c1f84c5587ea 0x12143264c578086 0x59c0a04c598c36 0x20f641e864e98b7)) (q (w 0xf2262ec7030631 0x121c35742fd85fa 0xe7419c4c5f890a 0x2a5a631c3a318c3) (w 0xcfc25d4c658cde 0x19dc3044c67897a 0x1a54364819c98d3 0x31b636f871e98d7))))) (q (q (q (q (w 0x8ec3574bf997f2 0x20cc146423b951e 0xa340d081ee98df 0x1a72638c5fd0c4a) (w 0x1b140cd469d83a2 0x121c3294c7386ae 0x31de1fd8b1498eb 0x17dc562841717a5)) (q (w 0x9fc2f9851497a7 0x30761a98c1c98f3 0x7e0ef801f03b1 0xb9a63dc9330a59) (w 0x3b44b04c7d852a 0x2bc419483f092c3 0x19341b185c698ff 0xa4c4984c818b36))) (q (q (w 0x6ac191852a9907 0x11fc23d8708990b 0x322610885a2990f 0x14a2645c03d064d) (w 0x1bfc18c4c8d8a92 0xc8c5be4c8f8e12 0x3246076828c96fb 0x2342649c0a50225)) (q (w 0x185441b4c9581b2 0x2b6656c8518992f 0x72a64cc56b0d5d 0xc442964c9b8326) (w 0x317634c8c5c993b 0x14bc1488311128d 0x9fc2fa8922928f 0x328606b83dc993f)))) (q (q (q (w 0x2c02280411881 0x274602189d09883 0x22ba651c14b115d 0x230a652c0450082) (w 0xd8c4684ca782b2 0x35453e89229953 0x31561dc8c549957 0xa02656c8ab07d9)) (q (w 0x7f42794caf87b2 0x85c3574cb183f2 0x64c54088c49967 0xafc16286ae9503) (w 0x21e63458878996b 0x1a7402a4cb784b6 0xc5406c89cc8d3b 0x32e60ac82f6939b))) (q (q (w 0x18da65dc6bb06ad 0x26f265ec617086e 0x52c17b49bd85d2 0x330623c83e2997f) (w 0xb545408caf07c5 0xb543294caf8326 0xb5464b4cc38902 0x331e21989ca998b)) (q (w 0x1aba664c3af0789 0x2bc2665c5670aca 0x33360b280e713c2 0x1932667c0410651) (w 0x722668c4830b3e 0x8dc0e64cd38a22 0x33c0814cd582e2 0x5cc17f84f499af))))))) (q (q (q (q (q (q (w 0x65418a8a0089eb 0x33661688066832b 0xf6a66dc6cf0bed 0x41a5a1c3611686) (w 0x64448a4a47948e 0x9042e64cdd86ae 0x185c209863699bf 0x12f42198a4e8c2f)) (q (w 0x34c34c4ce18976 0xd042bb4ce3819e 0x339e149882299cb 0xc9a674c1f50d5d) (w 0x7dc2e34ceb808a 0xbe44524ced8b96 0x33c606a882699df 0x33c06980150d31))) (q (q (w 0x8d436a4cf3820e 0xcc0188c9e99eb 0xac408a4c9f81aa 0xac636686c2822b) (w 0x171a67bc33f0b99 0xcfe2b48637067e 0x2792158c2b10339 0xb4436a4cf981f2)) (q (w 0x275441b4cfb85ae 0xebc62249d58b2a 0x33fe1b4833099fb 0x1452680c18b0501) (w 0x16544d28d038bd6 0x1ae221806a9a0b 0x1452683c4090225 0xc2a684c213042e)))) (q (q (q (w 0x7f42e64d0b8042 0x343e1b485ca9a1b 0x1a2c37e8bd10632 0x209c1ed80cf01a6) (w 0x34c0814d11875e 0xe40e54d13809a 0x1b7268ac3190066 0x34543b786fd0872)) (q (w 0x345e1d783db1a22 0x1e1c3b7864b170d 0xe5468a8bbf19c6 0x1b7419887110dfa) (w 0xd9468b84190da6 0xd1412085c90b9a 0x1c461d783c70792 0x1bf46718d1507bd))) (q (q (w 0x172a5c3c6dd0662 0x2e1c68bc36d06c6 0x55c3a24d198832 0x34761618cfa9a37) (w 0x1724463856718bd 0xb4416b864b0b96 0xd1468c8d108c97 0x34461d783c70792)) (q (w 0x31642fb859d14ed 0x1b74365809f0c36 0x345437e87030d16 0x2d0c6874a77806e) (w 0x319253bc3db14ee 0x323c1ef4c65893e 0x346600c81cc9a1f 0xf7a68fc66f1489))))) (q (q (q (q (w 0x34866718699062a 0x51c01f8223036d 0x348e0b08ba105d2 0x22ca155c2ab04bd) (w 0x2b741e24d258cf6 0x2e843cf4add85f6 0xda42d24d278f16 0x30140de89bf1402)) (q (w 0x2b0439f87491562 0xcc424288f09a53 0x6f44df859f0daa 0x1cfc6948ab1180a) (w 0x8bc11b8d210d2a 0x105c2fb4ab1832a 0x1a5439182ab08a2 0xc4c5634d299a42))) (q (q (w 0xebc6908331187e 0x1abc2b88c04958f 0x272a2b8c18f037e 0x30fe4df81c702e2) (w 0x18542fb825d0ae2 0xf7c1b3848b09be 0x2b1c0678cd7104e 0x65426f83af086e)) (q (w 0x348624f8d228ae3 0xf6c691c36913ad 0x55c02b4d2b890e 0xd9c5318c049a5b) (w 0x209c1ef81c30832 0xd1455880cf19ae 0xebc1e482ff078e 0x18c412e85f694c7)))) (q (q (q (w 0x70c1b38c050e6a 0x33c66b882707be 0x6545318437158e 0xbfc1e3834509be) (w 0x18c611783af0792 0xebc56384391a51 0x1b7c38f845094c7 0x345c20c814f0dbf)) (q (w 0x298c06788270202 0x106439184508e3f 0xd141ef83db19c6 0x2ac61d783c70792) (w 0x17da563c5a9119d 0x1a541558d298c66 0x40c0e680d309da 0x34be17f83af19ae))) (q (q (w 0x34c6228832f0631 0x2ac2699c2f5020d 0x53c38187231a62 0x40c08380d319c6) (w 0xebc1e383c9068a 0xd1466b8a629563 0x298e1d783c70792 0x26ec1d3816709b5)) (q (w 0x1f5433d8a6319af 0x10bc2df86310ae2 0x103417f83c7068a 0xf0c07e860707ae) (w 0x137c1d783c90f96 0x15c438f4a63832a 0x65453187d10482 0xbfc1e3834509be)))))) (q (q (q (q (q (w 0x335a2b8c3af0792 0x10bc3ea8ab10cf6 0x1c7e3e583af078e 0x127c1ed8d230fad) (w 0x26ec1d384d308f2 0x10bc1d78b871a5e 0x298e21b82ff068a 0x124c24e806f0671)) (q (w 0x12c1d384d30132 0x8b411f8d330eb6 0x26843c6816114c6 0xbfc1e3842f0e3e) (w 0x3f430383d7081a 0xebc1e487cb0786 0x1f441208d108e3f 0xf2417f85710e3e))) (q (q (w 0x137c5ea4571875e 0x78c65882dd0bd6 0xb7665c82a90596 0x321c25e8bd107b5) (w 0x10fc1a282dd0c62 0x41c02983c70882 0x1bac6718703122a 0x33c34a86e70d16)) (q (w 0xbfc0ac810101a6 0x302216ec3af0792 0xb741208d111042 0xf1c0ac810119c6) (w 0x15c41d783c905fe 0x15c624f8b5485bb 0x19a16ec2dd0f45 0x18c667d84871912)))) (q (q (q (w 0x12ec1b084310e11 0xebc25e83db18ce 0x302446384be8dd7 0x2454375847f190e) (w 0x1c7e0ac80d319c6 0x23460c98c4311a1 0xd1417f8c9f191e 0xf1c1e48c330832)) (q (w 0x209c1d7892306ce 0xb7616e87a301aa 0x67a157c2af04bd 0x298e0e481cd041a) (w 0x404558cce31811 0xebc1e384b508fe 0x2f5601c81c8970f 0x96c0a681150145))) (q (q (w 0x1a8c34c805714da 0xbfc64f83310d6e 0x20d46198419068a 0x248c1b383c70792) (w 0x15e06a8827075e 0x2c92051c71b08a1 0x4561a280d3019e 0x190435bc6130c99)) (q (w 0x1efc5cb87c4993f 0x9845d04cd78f76 0x2ae417a81cc9a23 0xf2408a80150032) (w 0x209c1d783c7022b 0x72c0f1819e9a5f 0x34c653181f302ee 0x298a697c2dd1a5d))))) (q (q (q (q (w 0xb7408a4d338d96 0x237208ac3af078e 0xf7c081836700a2 0xf2420c8345022a) (w 0x34bc16e83af078e 0xa040c88c5c822b 0xf7c1b382d5195e 0x7cc0e542dd875e)) (q (w 0xd1459241f38392 0x45608a87a29a5f 0x237269ac0151649 0xf7c0818367002a) (w 0x34e600a81069a6f 0xf241e38b87096a 0x106469b4b87875e 0xf1c1e48345104e))) (q (q (w 0x14441404d3b875e 0x347417b4d3d907a 0x23c469fc6b31a3b 0x275c1b486ae9a83) (w 0x351618986ae9a87 0xcc212fc69504bd 0x1214243861519fa 0x194c20b8cfe9a8f)) (q (w 0x1a5467fccfb0ca2 0x209410b8d429a93 0xcc6964d4393ae 0xf7c08181011a5b) (w 0x168a6a5c6a319c6 0x1c043a386b314ee 0x27c2fb84df0632 0x316443982d70d1a)))) (q (q (q (w 0xf6c01b88f10ca2 0x4541d78417065e 0x168e17f8345104e 0x19343c086131a49) (w 0x35c1b4831314ee 0x1c840e886d30d66 0xd143b784510e36 0x1e143bd83db006e)) (q (w 0x1c140918d4083a3 0x19ec38887808e43 0x10bc64f863f0ac2 0xebc1e482ff078e) (w 0x1934309877b0c8a 0x47c39083690626 0xf1c1a2878503a2 0xf2417f882707b6))) (q (q (w 0x350a0e8c8f1075e 0xf6c47881d1058a 0xebc1e383c9068a 0x1b4c39080a283a3) (w 0x1c4614a88228147 0x67c390c171038d 0x23c43648cff0d66 0xb5438887b294ef)) (q (w 0x28c1b48c75059a 0xebc1ed83450196 0x2ab418c40a3904e 0x1c2434c86ff013e) (w 0x275c30a83690662 0x168c0e880a3006e 0xf6c1e38345022a 0xebc1e482ff104e)))))))) (q (q (q (q (q (q (q (w 0x1e143378b628147 0x7463bd87870ede 0xaaa2d1c85f0fad 0x137c2fb809f0d2a) (w 0x7940f182ca8557 0x15411f81c7033e 0x1b2c35184ed14c6 0x1bf438185f70dc6)) (q (w 0xaac62e8319013e 0xaae1ed81e5806e 0x1acc0e381710595 0x137c0c985f704b2) (w 0x35c34a8c5d0dce 0x10dc1ed80370556 0xebc19784170872 0xaae17f8827022a))) (q (q (w 0x1b462db82eb0da1 0x1dd2371c6751855 0x31943eb46e7822a 0x28844004aad8f66) (w 0xaf45e94b638f72 0x27c18c845109be 0x1b4c34c86ff0e36 0xf1c1a283310e12)) (q (w 0xebc1e482ff006e 0x2f4e33d88188e37 0x1f442d4849f119d 0x171c615c66f0f9e) (w 0x19bc310863b0ac2 0xd8421787d50fae 0xaac38d831306d2 0x209c05183c70792)))) (q (q (q (w 0x1fea67fc3af07b6 0x1ffc5ca8d2589d6 0xd841b48cff1002 0x10bc1ed88270e36) (w 0xf1c1e480a30556 0x28843d940a3875e 0x1c6e05c878c8557 0x16a424f8c511429)) (q (w 0x19d43c687cf02d6 0x1c6a0b5c7d70fa2 0x1b9c0518a159342 0xc6428585f68147) (w 0xcbe197841718b2 0x3504698815300a9 0xcbc46e84510626 0x1bec35f86a30e3a))) (q (q (w 0x1be437b86f50d82 0x2c94181809f0de2 0x1bee1ed8037068a 0xd1437d80d71649) (w 0x209c1d783db006e 0x1c7624883388df7 0x5400c8cd3191d 0x10dc4eb836911ba)) (q (w 0x67c1978d4499a7 0x1b3436183570d9e 0x32bc594865299ff 0x1acc3808cff05aa) (w 0x72410688f1046e 0xc00a8019039a 0xf6c01b83450df6 0xd146698827075e))))) (q (q (q (q (w 0x209c1d783db006e 0x35c5568c3a8df7 0x2ca61a28037164a 0x2d8a669ca210f71) (w 0xd1459280d71652 0xa541464b29806e 0x2d8c66b87c296c7 0x95e20b85f704ae)) (q (w 0x7242878d330e15 0x1b2434b80da8a1f 0x95c43b831314c6 0xdc06583af0a1e) (w 0x73412081c90316 0x1f541208c2a84af 0x95c0c987cb0fae 0x5400c81cd0392))) (q (q (w 0xd144138b290006 0x95e37d83af07b6 0x34a2287c177038d 0xc4c04f86f109c2) (w 0xd1446e8b250606 0xafc35744e1806e 0xafc3664697886e 0xc4c53186c30e17)) (q (w 0x72410682370d2e 0xd1400a8019039a 0xdc1d784e10d2f 0x235c59244e1886e) (w 0x1f2a43bcd350326 0xd841b48b9502d6 0x35c43b8c8f06be 0x95c4d0843709c2)))) (q (q (q (w 0xf1c1e483450df6 0x209c1d783db006e 0x28e08a80a30eea 0x1be436086bf1a61) (w 0x35220b5c3030de2 0xbcc63a42578d32 0x1abc1b08369097a 0x1aba179c8f1045e)) (q (w 0xd5a270c313031e 0xda463a82d71762 0xbcc0e584e1191e 0x722360c8f119aa) (w 0xb6413c86d502e2 0x30241b48c7505b6 0x1b0406b86990d2a 0x209c1d783db006e))) (q (q (w 0x8dc17946c18862 0x30fc65884e085e7 0x29da378c43109be 0xb5c02a86a30d42) (w 0xda425e8c7502b6 0xbcc3788c8f06c2 0xebc1ed803711e2 0x1a8e3608431104e)) (q (w 0xb6413c872106ad 0x12f463a808b05b6 0x2454604836106d2 0x1a8c06b869d0d32) (w 0xebc1ed80370d82 0x22e17f8345104e 0x18fa16dc0b90f3d 0x1b0616d86a38cda)))))) (q (q (q (q (q (w 0x1b02378ca210f7d 0x30ec16d86f10c42 0x794156861e8d83 0x2e5436041e58e0a) (w 0x7960f2836106d2 0x1b54360c2ad0bed 0x7340c6827709da 0x1a7466a82f50396)) (q (w 0x245434a86eb02b6 0xd1421781e501ae 0x209c1d783db006e 0xbfc220843f0862) (w 0x22e08a86e70116 0x2374358800301b5 0x9e463a41e59812 0x323c00c83690392))) (q (q (w 0x35c43b8d35164a 0xd140f24279806e 0x2f7c37c41e58862 0x34620b5c30302d6) (w 0x56c0b586eb802a 0x7944108361097a 0x10c413c803705e6 0x209c1d783db068a)) (q (w 0x9e651082da82d7 0xda45ca8c3b19ae 0x10fc01b81e506c2 0x13ac3ea41e58882) (w 0xda45ca87d70fa2 0x35c43b8c8f06c2 0xdc1a2842f03ca 0x1dd40b5843f0862)))) (q (q (q (w 0xebc1ed81150116 0xf1c1e480a3104e 0x27ec591408b875e 0xda464f40a39a0a) (w 0x7960d9852a82d7 0xbce30981250515 0x10c63c282950f85 0x1ee43c5866f1165)) (q (w 0x9845b146f18c42 0x1c86130828c8df7 0x1e1a410c85f1a49 0x1a8c3c042db85b6) (w 0x8c41ab46a38c42 0x186c1b486de8463 0xc0a43bc6510ca6 0x161c28148d78dee))) (q (q (w 0x12603c804893f7 0x193415783690e09 0x298a157c5ef0506 0xda462e4a778d8a) (w 0x15242d48a0a964b 0x1fdc632880a9653 0x1bd41814b638f76 0x1c143864bb186ae)) (q (w 0x112421b870897bf 0x8c611c82309857 0x8e63e5846b0f19 0x8c4106869d0391) (w 0xd5a118c91506ae 0xf2234ec1c7031a 0x17da61fc3c71a5e 0x2912159c27b0566))))) (q (q (q (q (w 0x18ec3df858705c2 0x1fea62ec6211636 0x201263ac66f0cda 0xce266bc7bb1552) (w 0x19a408d838716ca 0xba40ae8143028e 0x19b43c087bf0f32 0x2d963108cd718ba)) (q (w 0x1efa67fc03f036d 0x3174336878101ca 0x19a25b2ccd716ca 0xce266bc147070e) (w 0xcc5ea4d198102 0xd401781c897ab 0x20625eacbd507be 0x349640b880518ba))) (q (q (w 0x33de36f834919ed 0x34be2c9887b0b91 0x33de68b841319ed 0x3232698c5a90cc5) (w 0x1462646c4e30b52 0x3a40064d338326 0x350e1a2848a9a83 0x1e1c3e2829513f1)) (q (w 0x31746928bff1636 0x31d45e9880098bb 0x32c5b18b9518ba 0xd8c1b683df1876) (w 0x10bc23c8d4306ce 0x8fc0a98d1c96c7 0x144467d806682a7 0x7241ef82370d66)))) (q (q (q (w 0x5406d8a63039a 0x237436480030032 0x121c38286dd0d52 0x22c20c811516c6) (w 0xebc1e383c9068a 0xc0c37b86bc94c7 0xf7c017803503e6 0x446e800106ce)) (q (w 0x10641a28a630d7b 0x22c1d783c70792 0x188412086ac94c7 0x12cc25a82db16ca) (w 0xebc1e3842f0882 0x298c2408c3b08f2 0x1dea16dc08b022a 0x17e427e4a6399a6))) (q (q (w 0x48e09182f696c7 0x13f25b2c6490bed 0x138c2bc8bd38a92 0x208440588131032) (w 0x20841208d169043 0x122c1b3836d1a66 0x29ae06b8a6a9043 0x8dc12086310d65)) (q (w 0x1a6400c8015039a 0x1af438283310e8e 0xb546578a6b090e 0x29aa318c2f91042) (w 0xf7a410c25b16ca 0x540e4831904ee 0x20842fb86990032 0x208624383af0e1a))))))) (q (q (q (q (q (q (w 0x1a6400c80150391 0x10643184b659886 0xf1c1e48345085e 0x199a318c7d5075e) (w 0x145c2c985f3159e 0xb6a62ec1931a66 0xb72318c08b0c62 0x2f4a16ec2d514d6)) (q (w 0x9642fb4bd389c6 0x6ec3178630995f 0xace12c82b28c63 0x17da360c2590d81) (w 0x1acc30f82f704ea 0x1af43868b650d82 0x12d421e8c090e0a 0xb6c1d783c70792))) (q (q (w 0x11ec240847f0c5e 0x9d631881bb0116 0xf2421e8b650661 0x9d40c989cd078e) (w 0xb6c318847f08f6 0x6ec04583af0c5e 0xb6e0fc8a7484eb 0xf7a0fdc1fb02ed)) (q (w 0xd9c647461f8632 0x186630c8cae8c63 0x2d9437f81931041 0x273653188009043) (w 0x2082531c0f5051d 0x351c61587050d7a 0x22c2438485075e 0x208622486150376)))) (q (q (q (w 0x29d63c58a210f3d 0xf7c5b2c3670915 0x36c38586a8995f 0xd5c38385f681b7) (w 0x9de13b82bf0c66 0x18cc2fb88d70e19 0x14640c78bb08d53 0xf7c346809f0d52)) (q (w 0x1af4245836706da 0xf2408a82c5057e 0x11244ac808b0832 0x1aa60dd83af078e) (w 0xf7c117823701b5 0x6400a8697039a 0x11241e486bd0006 0x4540458419078e))) (q (q (w 0x2372001c3af0376 0xf2400186a9090e 0xf1c224808b0832 0x1b52001c1bb075e) (w 0x1af461f40db85a6 0x122c1b383df01ae 0x256420c83c91042 0x6ec04583c70892)) (q (w 0x9da34bc003075e 0x7340e4822f046e 0x34cc34b8019002a 0x122c1b3836d07be) (w 0x256420c83c91042 0xc1d783c70892 0x1f52001c1bb0116 0x2832001c00304ea))))) (q (q (q (q (w 0x26e40e382150426 0x104c24540198c2a 0x1e1c688877284eb 0x1a5e05c8a7484ef) (w 0x9de0e3818b04ee 0x15453b46a98d66 0x9dc117823f06ae 0xafc16286a90d42)) (q (w 0x13b4694405585fe 0x32c04f885300aa 0x9d41b3836d07be 0x22c08a83af000a) (w 0x21144ac81bb155e 0x336c1ab40558006 0x13b411782bf0c66 0xbc5ea8cd50396))) (q (q (w 0xd9c1ef868d006a 0xebc17f80550916 0x25640018aaf022a 0x6ec04588450826) (w 0x32d201ac3af0792 0x272c68740198032 0x17dc327825d013e 0x640b884ed19f6)) (q (w 0x121c3828615075e 0x22c2098003155e 0xebc1e480050376 0x1b3a00cc035108a) (w 0x2f5427685f7057e 0x641e482ff122a 0xd424386150e12 0x22c1d788450826)))) (q (q (q (w 0xb1c0dd8003155e 0xf7c0c986308033 0xebc00280d71886 0x104c0018019155e) (w 0x1a7201ac1bb0116 0xafc16289150462 0xb4c10c405597aa 0x1acc1b7836d031a)) (q (w 0x245434a8c2b06ae 0x36416e8cae8433 0x5c427686190432 0x4541d782ff00aa) (w 0x10fc0018019155e 0xd40dd808b0826 0x661d783c9108a 0x1406b88d10c3d))) (q (q (w 0x345410786d4806b 0xf7c12c828102e2 0x2f3c0c88bd5032a 0x1bfc01a891501b2) (w 0x11fc23d8c870e0a 0x2b7427a88d0806b 0xebc26f8abf032a 0x90469740558006)) (q (w 0x188417487810cd2 0x11e43c387731552 0x211421784410d2e 0x120400c81151876) (w 0xd206bc1bb0116 0xebc1e282ff05f6 0x35c0dd80030116 0xebc17f8034841f)))))) (q (q (q (q (q (w 0x35c00181bb0116 0xebc1e4820f087a 0x6408a8c3a806b 0x2ab44e640d78376) (w 0x35c0dd8035022a 0x1e1c42f878481af 0x643ea420f8ef6 0x1b7c17d83c88433)) (q (w 0x90432581228463 0x59c5ab87810247 0x112c38281530ea6 0x4541d7877b0462) (w 0xd400c800308f2 0x121c4228413085e 0x86406b81bb0116 0x19042c0868284bb))) (q (q (w 0xb7c21581ef0c7e 0x1e40a3814105ca 0x2f43b0800d02c6 0x112c3828153015e) (w 0x1ee405c80e50f26 0x9d6322842f0c0e 0x6ec00181230115 0x1f445ab875a8247)) (q (w 0x1c140a981650246 0x97413a82310896 0x640018479075e 0x2114209842f006a) (w 0x35c0dd808b090e 0x31d456340198432 0xd8c1b68b950ff6 0x2e43c9844b0916)))) (q (q (q (w 0x1fe4400841308f2 0x45401a85a30ef6 0x2114217841300aa 0x6ec04580190432) (w 0xbec64a82dc806b 0x121c242800305fe 0xd416a8a6b0116 0xebc1e480190376)) (q (w 0x122c1b18aa48007 0x141200cc5630c2e 0xd62ab817d0afa 0x2d4a02acaf5144d) (w 0x1434360408b85d6 0x2145e2814681af 0xa4c373411581c6 0x248c3ba4123852a))) (q (q (w 0x86600187a282a7 0x2a2a118c54d1719 0x21a412ec0f501de 0x55c3aa427584c2) (w 0x155c2bc850484ef 0xdbe0b084d685bb 0x1d52215c2eb1895 0x32276c15d02c6)) (q (w 0x2e1c3c2450d801e 0x169c06b827a8c33 0x1b5c2e38259059e 0x190411a823d0ac2) (w 0x2e1c3b986a30d5a 0x10bc1d786190c42 0x302425a84b3087e 0x104c23f87050e8e))))) (q (q (q (q (w 0x1e7206bc845087a 0x28140eb44b38172 0x8b43208179040e 0xbac17182f703de) (w 0x1d5403c8147059a 0x13ac3cc839309da 0x2f400680e300ba 0x2e43c4829f015e)) (q (w 0xc06b84b30c42 0x110421f842f08f2 0x1dba06bc845096a 0x21142208275170e) (w 0x110406b82790246 0x248c3b740d7908a 0x1e419241d78f16 0x27bc2a681d503a6))) (q (q (w 0x60428287590a06 0x345c3dd85610486 0x1b8c3df80190b8e 0x58405980c1001a) (w 0xd7c23c86070f72 0xbe40a9836d06c6 0x2efc06581d70792 0xf5c1e1848b06ce)) (q (w 0x1b9c209842f075e 0xf2200cc8450892 0xd9c36f8153868a 0x1f0c3c281d392ae) (w 0x211420983af0032 0x1e145b289568033 0x64226844b0f86 0x2a7a00cc8450826)))) (w 0x18ec3df836306da 0x112c33784eb0916 0x188420986f10f72 0x756422842f0032)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(3,1026874047126118425),(12,347129888632999377304813240618572369813589),(13,515044718053547161499015979150),(15,8560118009301034123397),(18,125355601207437),(19,9445872501804106186920),(21,1121523314164293729),(26,1085493417432424617),(36,7305658333200229924999),(42,9445881521099398430892),(43,3726634162789846155289),(50,756695457309204614),(51,69826370846779),(53,563003284902903825),(59,5476443726140886613743508215889926),(62,981896878684758151),(68,113260906021007),(69,1153061708514443439),(70,572024229395554366),(77,8892262985418631422092),(78,9445881522748665897167),(80,50583239319571),(81,455617248347862551842549194846),(83,122056529305742),(107,631387505663442294549204623445),(109,1819488887966720044),(111,3173083187703512612868),(138,549711271537550547573542109319),(144,8523220018652223955007),(145,6826119532531776413781),(146,105011884277854),(158,1153060609002873019),(169,51132995616845),(181,76473265944689829527281735),(202,4464575992130506661895),(204,463901001544548359),(224,1085494518219399313),(226,53327991848968),(231,16711606436),(232,5608377720136915976216),(233,168796006655794093266565479626034393612313),(234,347118257279499596787547879967942718955574),(242,8560329705973257527431),(243,558478242718515228),(249,88255422205017766615908356),(253,1315111021287088132),(263,8117252008853117861912),(268,756671264831758421),(280,1040457421158686884),(284,139103052759068),(285,277325772619590373231051546670),(299,2576098780501477326252078119567364),(302,12282208407),(303,2140065534968940511236),(309,1121521663823151272),(314,140200082071709),(315,702640708921819161),(321,69825297104947),(341,17114013750),(343,314465183056003779485669679122),(344,30829748429675369062522886),(345,441397847418920998),(365,5963285945831363328468749383966726),(366,9335137994714465509540),(368,140200551833772),(371,101167352111254),(377,75866884406893704238850142),(382,46734747738117),(388,8560320698775009263749),(390,1139543212782297220),(391,125358554259621),(397,6612337908430164117279736797970438),(405,968378385771675814),(406,9445872513900143394990),(407,6612379995671306050116424070217734),(408,224306412503116),(415,4612235519711716900941),(427,217707194990636),(437,38387453479846891496267846),(439,9445746397716005126301),(440,140754468946013),(441,8265136760400524206236),(446,972895731106570390),(457,9335178463333262827537),(466,72845344589573134576918664),(497,572008833883758630),(498,9408961004756541432034),(524,6376087637),(525,8154420226473410658320),(530,14295384198),(531,628941247698974383220416757902),(533,1148555359436914863),(536,1135008819244875800),(568,139103053660317),(570,8191327264458348839063),(581,4649011904371877331020),(582,140204713058526),(601,138548733771804),(609,1139548159779528865),(611,1139547610023395481),(624,2089311044680134223620899460161575),(629,140204713058524),(630,88520953921552),(634,3837377684775725506565),(646,9798991877),(647,722988418703537072615662600196),(653,131407277514886),(656,14429642884),(657,53332018872349),(696,9408924968811890999441),(698,901257829432703996034072281156),(721,139103322210430),(729,77380144848956864486310063),(746,3984965149812410654761),(779,68726725271643),(782,68725181653069),(790,9408961006405741690977),(792,3763563682484472832006),(810,9482775003198496850098),(835,572024229395554336),(836,108308070047826),(837,216055242866692),(838,1992356458997280194564),(839,117658214178902),(840,247720521641435143),(841,213858904293420),(842,222652312633348),(844,224851335888900),(845,77682782190775290553507976),(847,3252489),(850,33853944789827131569438764),(851,3318031),(853,3252503),(854,626473221911560921773664239648),(855,3320765255823988736044),(856,3350807),(857,222105241526313),(858,3318043),(859,137997233012830),(861,3252517),(863,3350821),(866,3252519),(867,972895727079120967),(869,3350823),(870,216057927548972),(871,1787960941527588882),(872,1153061709319823535),(873,213861052039244),(874,222105241501740),(875,224854020571180),(878,216060075294796),(879,37480242601799905253621788),(884,118209782145156),(885,468412297619251205),(886,9445881516150320652460),(887,9445872508950864920789),(889,1148557009375387838),(890,3252549),(891,3318085),(893,100616455266454),(895,3252551),(896,3318087),(898,222657145061452),(900,217709342736460),(903,69822209974304),(904,104465886814358),(906,8892375605650314944687),(907,3318097),(909,1253404),(910,1148541615004565708),(911,2109620691987370612849340470935556),(912,101167352037526),(914,140204713058477),(916,125352446599209),(918,3252585),(919,8560329705973257527465),(920,77380144857964065217847501),(921,9408668240540568223894),(922,2109620692289712716710386317246500),(924,77380661380311127124476073),(925,3285357),(926,2990417),(930,62126567981073),(933,8855464076159304409142),(934,125352446664809),(935,8855464092651978825812),(936,1080990362527146085),(945,8486529173794392449040),(947,131951059410985),(949,30239724216352),(1027,1117018059497611305),(1041,104465954168982),(1042,69827377741886),(1043,51682885672982),(1044,67626139820100),(1045,563009333223923780),(1046,69825297276990),(1047,9408812373322977894598),(1048,105007051751446),(1049,1071984270166614182),(1050,47832447057945),(1051,572024230469492798),(1052,1153061708313116883),(1053,824251651749724292),(1054,572017629976780822),(1055,15101321420),(1056,423386197889835033),(1057,9445881522748665798861),(1058,6174728277),(1059,140202162692249),(1060,10268852358),(1061,1253510),(1062,1035932930072174726),(1063,1148557009912430812),(1064,8302007711854148894856),(1065,495453140528439366),(1066,119305065365528),(1067,119307280253024),(1068,119305065463832),(1069,192970331111500),(1070,140754603188444),(1071,140204712927452),(1072,140200551858348),(1073,1148557009912398040),(1074,4464621033075656753200),(1075,119307280056406),(1076,1148519072331612310),(1077,572017632124526614),(1078,77380587633755065189351436),(1079,140754603188460),(1080,140200082071702),(1081,69827176415287),(1082,8412724170455587283040),(1083,2576173057811192995662985037332508),(1084,3172948079714691497988),(1085,139104999932013),(1086,4648863265240792809516),(1087,141304224751742),(1088,136903762026582),(1089,1253460),(1090,1153060609002873052),(1091,7932928714643804070023),(1092,1745030),(1093,7010591510957722353799),(1094,1153060609606918349),(1095,12818186272),(1096,105015844151461),(1097,1153060609002799309),(1098,1153060609002676381),(1099,136903761535062),(1100,8781695141206178586793),(1101,7010591510958125162646),(1102,1148557009912398008),(1103,9297843613625530097688),(1104,140754200363177),(1105,14967038156),(1106,5839167556),(1107,1013428677844189334),(1108,69825498669118),(1109,950360688727212182),(1110,1139534415481462938),(1111,76774980719648480066453646),(1112,9445881507353825247385),(1113,1153060609606819997),(1114,572010484828921878),(1115,127007486173270),(1116,14967038078),(1117,117108257112196),(1118,62126568054816),(1119,572019278774345760),(1120,136901613240344),(1121,69822679744544),(1122,69822679760934),(1123,468429892288651341),(1124,1017933926738911410),(1125,10134536324),(1126,68726725247067),(1127,1153061709319880926),(1129,2140029502323630850052),(1130,76171182117838041390874820),(1132,53332018757661),(1133,100615448477828),(1134,3689754181594427990020),(1135,572010484829143110),(1136,139102919516317),(1137,12013912236),(1138,9335097462319832735908),(1139,1475820599486753849348),(1140,4058752127206357917734),(1141,436900846605959197),(1142,1286278),(1143,1148538865957093533),(1144,8523595835),(1145,71335183677961888196108370),(1146,7010591510958058078358),(1147,69827377856604),(1148,1139534965237235890),(1149,136903760986196),(1150,53332622934041),(1151,8855464076159572877366),(1152,1824027674583752780),(1153,77078319244940828349309135),(1154,9445818464106941382829),(1155,116561924366501),(1156,1783495277937418316),(1157,140204578291884),(1158,4685909891719534927897),(1159,120411020517526),(1160,130300517498972),(1161,116562259910788),(1162,218254266122244),(1163,201764276387884),(1164,4685981954810124247065),(1165,6509764616),(1166,8191210155471317213334),(1167,131956697178221),(1168,455617249380983797809682874376),(1169,391858252256043033),(1170,7674638254518985392264),(1171,10133700633),(1172,563017029805252677),(1173,68725986992210),(1174,125350030385157),(1175,127005875298344),(1176,12349530276),(1177,1040433780048076967),(1178,125906430910637),(1179,130306356584580),(1180,130306356584585),(1181,68726725288021),(1182,14228750533),(1183,15906537669),(1184,68726725247027),(1185,819724958753431584),(1186,554002134774620228),(1187,4827785482278566801817606686490711),(1188,572019281996062790),(1189,6789226075723525390368),(1190,1126004372998119581),(1191,69827243204646),(1192,136901949841558),(1193,9335097462319832473764),(1194,1148555359906676919),(1195,391859901523484697),(1196,68725987008597),(1197,122602056810528),(1198,1139532216055480524),(1199,139103053717710),(1200,8191327264458348617881),(1201,4169464113549619372064),(1202,391851654179504150),(1203,47833453846550),(1204,1157563658807279743),(1205,972895731106103391),(1206,62870636653085369849487502),(1207,8560118009300698333224),(1208,72845455256526777146785932),(1209,9371909852130196578344),(1210,139644487065687),(1211,140203706269883),(1212,136904768659609),(1213,594278926303732231058777817224),(1214,563017031214735452),(1215,33854018585804027250196524),(1216,68725987065885),(1217,1121523864859648153),(1218,4649007398023202455628),(1219,508960090381090833),(1220,136904768684185),(1221,136904768675993),(1222,8191322747111268819079),(1223,1121500773102272665),(1224,69827377741879),(1225,572025878663061559),(1226,1153058409375506585),(1227,140754200363191),(1228,1067415241476603952),(1229,9445818464106941358256),(1230,9335174023513498116265),(1231,4058752127208035762198),(1232,68725315903517),(1233,7674638264415596716168),(1234,572024230469492830),(1235,68725181661213),(1236,1153058408905744568),(1237,1121528813937500344),(1238,1121528813870391480),(1239,1121523316177813670),(1240,8302007728900404797638),(1241,16711606405),(1242,1013430327178879174),(1243,972895730301067411),(1244,69827176046639),(1245,79167588868105),(1246,1153061709118447799),(1247,495453140528439334),(1248,999917329072046230),(1249,53332421550148),(1250,896317493198864519),(1251,42540407589477549259031706479166587036),(1252,1144046262788087982),(1253,38387490413869084560539692),(1255,8781695141208258961583),(1256,7969822193993922060423),(1257,572019281996062758),(1258,4685981958661636407358),(1259,69827377872990),(1260,9445746394417134698656),(1261,77380144799408473029337248),(1262,77379554476576516559077533),(1263,1040455769877504071),(1264,7969822190145161576581),(1265,1121523316177961144),(1266,1013431976379195542),(1267,126451958226985),(1268,1153060609606951141),(1269,1044962122310688903),(1270,1153061708313157822),(1271,15235219620),(1272,9445872500154570481824),(1273,1080989263015518249),(1274,8523224525002509566087),(1275,8191210148874247389329),(1276,9335183005970855198870),(1277,9335083949869669654692),(1278,4685981960860727042096),(1279,1148519072331563158),(1280,544992186539229222),(1281,139104060407931),(1282,6494006103054195196039),(1283,116558702772359),(1284,136901949841543),(1285,1071984270167023814),(1286,69827377872958),(1287,138550680191030),(1288,9445881516150320775340),(1289,140204578554060),(1290,84121028845653),(1291,138553901416550),(1292,1278077),(1293,2064540),(1294,37783101318059662709923844),(1295,131949516365865),(1296,17114259609),(1297,2064597),(1298,1130533264211607716),(1299,1153061707238981804),(1300,1153060607593136300),(1301,63777626210742464689619076),(1302,4361173682034490242070852326752391),(1303,9261305965378909757502),(1304,69825297080375),(1305,1153061709319880919),(1306,12349489285),(1307,69825296998447),(1308,37783101295547713162223652),(1309,3136320334185749331972),(1310,999917328869679127),(1311,508960089911697440),(1312,972895730905170070),(1313,563003286044188704),(1314,1153061709319749822),(1315,14942047364883322912774),(1316,1076490610653593648),(1317,752158315597078564),(1318,1787959290313760772),(1319,1837530776884428881),(1320,139104060407987),(1321,1130522268155822230),(1322,495452590638030889),(1323,140199410892957),(1324,70126220933327874010955926),(1325,9297978721614351212598),(1326,14905536726140107472942),(1327,572010485097168925),(1328,37480722248671019093557292),(1329,855785096552431751),(1330,30238717452307),(1331,140204713124076),(1332,1153061709319692478),(1333,47832917008403),(1334,34088551653395),(1335,70126220951332925597876358),(1336,1026918033095172228),(1337,572010485097603104),(1340,4501460462632102674469),(1341,1148540514956067020),(1342,45633893752854),(1343,38386863166017186210103340),(1344,4685941425713019543593),(1345,14831755346),(1346,1139548160516595794),(1347,3837377657284981891077),(1348,50583642480708),(1350,8191210140627708854417),(1351,4132476041012858945552),(1352,122604070322238),(1353,1139540462862188716),(1354,139103053717532),(1355,1153061709319749815),(1356,3837386691973973729321),(1357,69822679752751),(1358,247725470047715335),(1359,1067415241476603984),(1360,53199119357155448965939336),(1361,53199119357155448965890183),(1363,563003285440167968),(1364,1148557009375445175),(1365,468430992873914404),(1366,139103321440310),(1367,563007134804648013),(1368,240188478356786131135161884676),(1369,1148557009375576286),(1370,14905473675745324285998),(1371,468430992672219143),(1372,22542136057861),(1373,1148557009375445182),(1374,2324532975707915386898),(1375,463926292258414633),(1376,468430992873758767),(1377,486445941273698340),(1378,3726656680789526233092),(1380,131400163344478),(1381,1459212464192790532),(1382,1135029716073300092),(1383,105007051849766),(1384,77380661380308928101482672),(1385,486445941273698372),(1386,468429892825489444),(1387,140754468700286),(1388,549710667369743584149977751590),(1389,307042983687456031321362907180),(1391,631425591586668718407550746814),(1392,544992186538844167),(1393,999917878961037335),(1394,1148557009912316094),(1395,8191327264458348839058),(1396,1139548159443574949),(1397,77380661420845722727334094),(1398,77380661434356521609445582),(1399,140204713124045),(1400,8523395679932774531204),(1401,8892267488468502978700),(1403,9408979025202096038056),(1404,3837386693622704234528),(1405,132503634845865),(1406,130307430326404),(1407,1468220762757849127),(1408,1643868844672458756),(1409,33853944789819434383802372),(1410,68726255427661),(1411,1148538315999994054),(1412,55531511914501),(1413,123709890928846),(1414,140754200223897),(1415,33853944789819433645621292),(1416,53332622876701),(1417,572025879736934494),(1418,1139547610023657656),(1419,1148554809278390456),(1420,4612194985665400447024),(1421,9445872513900143747292),(1422,8892375604549394137252),(1423,8855464068462723014696),(1424,1035946675980648595),(1425,572019281996005438),(1426,4095636590559383044100),(1427,62870636653085369849487496),(1428,1148550411634647238),(1429,1139548160047939757),(1430,1085495068914892973),(1431,572025879736918108),(1432,1148554810352263352),(1433,9187550532977523703905),(1434,1062977070912282788),(1435,1153058409979617464),(1436,1148554810352246968),(1437,1121526065091354820),(1438,12282159236),(1439,972895731307823254),(1440,1121527164602982497),(1441,4685981953163004616783),(1442,1153060608667295957),(1443,7969961830873688367239),(1444,828762948696850567),(1445,508966138433806372),(1446,1126026915805282482),(1447,6509764630),(1448,572010484829167645),(1450,77077913344508114605703313),(1451,76473450434700800018350225),(1452,9445881521099398504670),(1453,8302034753247350358097),(1454,9445881516150522241214),(1455,1153061708313141438),(1456,1153061708514320574),(1457,1130533264413204676),(1459,140204713058479),(1460,1139548161390157981),(1461,1121518367436087446),(1462,34087612129297),(1463,1153058409979633880),(1464,69827176546359),(1465,1153058409308528856),(1466,9445881507353825247377),(1467,999917878962176135),(1468,999917878962151559),(1469,1121518367436087431),(1470,1040453574143393927),(1471,1121528813937500375),(1472,9335137996365948010660),(1473,9445746397716005191837),(1474,8191322758109539254407),(1476,1130525566757953671),(1477,138554573168781),(1478,1044962122512498852),(1479,1946361878),(1480,999919528296767623),(1481,1121523315305283753),(1482,508967238012370985),(1483,140204713058533),(1484,69521425955105635693084806),(1485,1121523864993980569),(1486,999919528296767638),(1487,70126220762173494038659208),(1488,1148518522240155798),(1489,1139543212245655772),(1490,1148557009912266936),(1491,1139547611097530552),(1492,9335065929974743187652),(1493,8523224525002509721750),(1494,1139547611097522360),(1495,139105000063069),(1497,423386197419933718),(1498,1148550408010178705),(1499,1144046262788145329),(1500,12550865060),(1501,125906632245417),(1502,8892371076208741654664),(1503,47834460635158),(1504,1153058409375604949),(1505,8744693534779314937998),(1507,9445881522748464226476),(1508,8302034750497363517593),(1509,8449626711987856973988),(1510,131957436235919),(1512,1468229559052197894),(1513,1085497268072390852),(1515,1031440876592210085),(1516,1139538264443338925),(1517,1116994424628510761),(1518,1148557009375518910),(1519,3763586205431351590988),(1520,1153061705090981983),(1521,1148554810352271544),(1522,1148554810351878313),(1523,77077802650529023699435670),(1524,1148554809748234424),(1525,572025879535558743),(1526,70126220951341722831732870),(1527,1148554810352263394),(1528,1121523865061089449),(1529,616564265526762257294548082840),(1530,1139547610023387289),(1531,9445746396616225054880),(1532,307037240588872628475169177628),(1533,572010485164728345),(1534,4685909891720273322016),(1535,1153060609002799277),(1536,77380587593332632860598448),(1537,544996034964398118),(1538,544994935452770340),(1539,1035953266741813289),(1540,1837521980522930254),(1541,126455112474729),(1542,83572547723273),(1543,3837386660635610390535),(1544,1148557009174143198),(1545,1153058409375260841),(1546,77380144848956864553394321),(1547,140754468692125),(1548,1139547611097137321),(1549,1126026365982359730),(1550,140754468577477),(1551,140754200232119),(1552,77380587534777590562095272),(1553,140754200232089),(1554,140754200207513),(1555,121510263562405),(1556,47833453633555),(1557,1783494178157273166),(1558,34088820334630),(1559,3959873574),(1560,3837386668333064380454),(1561,47832447000584),(1562,1148557008368713906),(1563,1139534415615705294),(1564,139103322218702),(1565,1134976383651856408),(1566,423386199231766547),(1567,3689731665791421562884),(1568,67103426665348848495566983),(1569,47832447107091),(1570,563017029335531597),(1571,1747451633954234372),(1572,131956697145449),(1574,1139548160517742749),(1575,9408852905719624155286),(1576,77380144799411770892746909),(1577,508963937866604583),(1578,1139534415213011140),(1579,999917878961823879),(1580,69826371084375),(1581,8302034716959037333646),(1582,633902377325937933076073472041),(1583,38386900045993434027507756),(1584,1013429776953213073),(1585,123709689569425),(1586,140204712927415),(1587,53332622811168),(1588,1139547611097530584),(1589,30829305680793252013326340),(1590,191870819483724),(1591,71939646596753318401589398),(1592,76473819184913245789298838),(1593,17531416839961858464342022),(1595,1139547610023649464),(1596,4058752127205888016406),(1597,71939646596761015184359593),(1598,100617059246230),(1599,67103352950438941372235908),(1600,4686022496006420889679),(1601,12282306724),(1602,8560329705974398263431),(1603,1783478785128718412),(1604,13503521126143398363185),(1605,117661570228361),(1606,1148550411634647206),(1607,3763541157889266212870),(1608,7932928714643804045465),(1609,7969822190145161552008),(1611,572025879736934462),(1612,309519165997544756920166334510),(1613,3837386668332997222408),(1614,1071984270166507591),(1615,9335115471763895337054),(1616,423386199232012307),(1617,76774980719648479395299361),(1618,76774980796214072717869191),(1619,572010482681380889),(1620,28715308994614063085436932),(1621,391851654649405465),(1622,67103352950426848959185046),(1624,57181383442477),(1625,33551012259561783922475052),(1626,562999436679675950),(1627,25993934493259411985842180),(1628,53330475089945),(1629,161082346160172),(1630,68726725238869),(1631,10805035056),(1632,1004372540053184550),(1633,572017632325853239),(1634,572025879736934455),(1635,2576175538225075449395465706487852),(1636,50583374045252),(1637,34156176249234388490338350),(1638,69823768117495883099472025),(1639,126457663250575),(1640,572024229798355023),(1642,468429889603969032),(1643,77078245372382394145046678),(1644,8523726907),(1645,119990389043703778071986194),(1646,143617668984422448746939432964),(1647,508966138500743209),(1648,15053106176229332729888),(1649,1842020078028251140),(1650,13429788191944442781740),(1651,104465886945430),(1652,3320765255823988760622),(1653,117661570228375),(1654,508967238012370989),(1655,13221158997),(1656,423386199433338905),(1657,15089828503397293301783),(1658,1819516375757365292),(1659,307043285734533586578026397724),(1660,1013431976379195575),(1661,222109872152620),(1662,563017029469773901),(1663,1035923583082487951),(1664,91813382119446),(1665,554003234286264358),(1666,4685981958661636603942),(1667,5030592243528567713122289458528392),(1668,468430992672546863),(1669,116561924366473),(1670,508963937866612781),(1673,47831507476487),(1674,98531291680769657035685929),(1675,508963938873499696),(1676,119860458823823),(1677,62126567923729),(1678,1819524071667531805),(1679,1148557008301703358),(1680,631418941572030871145016434838),(1681,572025878461669447),(1683,53803323994527483543601180),(1685,572025877991931983),(1686,79791723712386121001410564),(1688,9445881521099398504638),(1689,4058752127206894788649),(1690,3689691126247949672454),(1691,2028476196176672308781893372026902),(1692,37935298846725),(1693,450407797197316118),(1694,4685936904520669257750),(1695,14905541200598582689821),(1696,824242854582960260),(1699,15053115190025522962517),(1701,15089828510544655753220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c1d781d303a1 0x18ea0e8c62f108a 0x13ac3378781153e 0xd8c1b689570ef6) (w 0x744225848b06ce 0x2114209842f03aa 0x1c6c06b80190c42 0x1fec43d85c68033)) (q (w 0xd8c3ff84eb0c42 0x217c3ea41d186da 0x112c24581d103a7 0x104c2178019089a) (w 0x13da00cc0d7108a 0x60411841d18ac6 0x6a428c87f883ab 0xd9c1b682890316))) (q (q (w 0x1e4c225848b05d2 0x984422841304ea 0xc3d480190246 0xd9c5df41d781ae) (w 0x104c43480cb0916 0x98409188450892 0x1e72118c01901ae 0x32c434427990be)) (q (w 0x9d413c814f0202 0x83e0918261041e 0x83c07e885f1875 0x10bc06b81d70462) (w 0x6600c8273108a 0x34ea06bc0e91115 0x320a02bc05701aa 0xb7c0f741d78302)))) (q (q (q (w 0x643eb420f85ca 0x1dcc13a876e8033 0x338c69c83c88463 0x48c1184275875e) (w 0xd8460442318ee6 0x8c40ac8275097a 0x2114220882707b6 0x1dd2118c019075e)) (q (w 0x64118827599e2 0x18842bf863c8463 0xc96256833884f3 0x8c227bc0b90f11) (w 0x129419246198172 0x1d540318d06864b 0x13ac3cc839309da 0x188427b8619053e))) (q (q (w 0x181c1eb83c30966 0x209c06584b10006 0x2114220843f085e 0x1eca031c0190462) (w 0x8c641380cb10e2 0x8c2259c8ed0edd 0x48c3d942318032 0x6600c82750462)) (q (w 0x1e8a118c22d111d 0x10bc2754275853e 0x28540e987ca89db 0x211421780630032) (w 0x18e63287d48033 0x15442d4824f0bc1 0x6600c87d683a7 0xbda27bc2611755))))) (q (q (q (q (w 0x1cba2f0c2d3046a 0x15a30ccbab0c02 0x69c531461f8006 0xaee15d81ee8c67) (w 0x67436487010631 0x144410a80390c97 0xebc1ef883d0502 0xc00c82d5090e)) (q (w 0x144410a864a8d2f 0xb5432983e306d2 0xebc1ed80370006 0x352a325c019104e) (w 0x34dc00183af05fe 0x33f41d78d47090a 0x226a001c0190c2a 0x2d2234ec63311b6))) (q (q (w 0x12cc1308123034e 0xc1e441238ee6 0x75c4964003875e 0x48c00187b319c6) (w 0x21141a283311342 0xebc1e48487090a 0x75c3be40038032 0x33cc080412385fe)) (q (w 0xc36f8775029e 0x21141a283310902 0xebc1e48487090a 0x187c3ba40038032) (w 0x193a001c2190006 0x5e4107461f8b3a 0x1a8e06b86a19906 0x1aa60d5854d03b9)))) (q (q (q (w 0x1ecc006829f0d45 0x1a8e10c80af017a 0x27543e746bd8006 0x60416e86a90fa2) (w 0x17417c87d5125a 0x1e34226829f001a 0xf241a283310d32 0x2e405780bd108a)) (q (w 0x1a5c53583d901b2 0x121c00186bd05aa 0x86400c83af090a 0x17dc04f82ae8007) (w 0x211421b8c8f0a16 0x18544eb8cfd06d2 0x209c1d783db006e 0x6045c642af8032))) (q (q (w 0x53c17888768d2f 0xd1400a8123020e 0xcbc16184508247 0x97c12b87030e46) (w 0xf6c01b88f10d32 0x48c3d94257875e 0x1a8c1d783db0432 0xabc422834504ae)) (q (w 0x229400c8003104e 0x6406787748033 0x6600186a3104e 0xebc61f871f0d19) (w 0x5448d87748247 0x643ba80cf0246 0xf6c01b86a3114a 0x192c0018827075e)))))) (q (q (q (q (q (w 0x17ac32840038006 0x48e1cd84d68033 0x24740f742198cf6 0x16742e44257841e) (w 0xcbe2a88618855f 0x2c6c2ab857916c5 0x186616f889088a3 0x1c22325c05d0019)) (q (w 0x14aa346c19b0d8a 0x2fa2351c55317da 0xc3e946a98ab2 0x97435089508d7b) (w 0x3a442446a18d7a 0x26cc06446c1814a 0x1af41e180a50d82 0x27e430246c18d42))) (q (q (w 0x3240bc84e50152 0x286c4d981cf03ae 0x13dc14681a71096 0x1af413083c30d82) (w 0x19ac42e46a18d42 0x1b7e64581de8d83 0x27241bf81ef049e 0x154c419872f0452)) (q (w 0xa341338601051e 0x1b9e2a9860a8dc7 0x1a82378c17d12a5 0x120441346a18526) (w 0x1c2e2d685288e0f 0x122e24583671245 0x1c3619c849d0431 0x2c6a38fc05b1545)))) (q (q (q (w 0x155c27f47238cf6 0x161c0f747598af2 0x21c610e81469043 0xc2a43bc95303dd) (w 0x27bc43b435386a6 0x7740f0821b1776 0x174071885090ef 0x25144be40e3801a)) (q (w 0x21ee4d3878c90a3 0x13fa445c2c70f29 0x24ac3e5488f926e 0x38e20380e29137) (w 0xebc3c685230f95 0x2bc05e80e30172 0x2bbc2c68a6681c7 0x38e07186bc91a3))) (q (q (w 0x235e3cb8b510ff1 0x2dc243bc18110ed 0x33143e8491b8b2a 0x1ecc48ec7cf0faa) (w 0x24da4a2c67d126f 0x1a844a288a10ab6 0x55c3ad49378d7a 0x77441a805b128b)) (q (w 0x2cc060800d0356 0x1dd43ea82c70f1a 0x154c07186a10f66 0x26aa49bc6bd126e) (w 0x185c24549578ab6 0x35425883af104e 0x247c1d783c905f6 0x1ecc4ab87750faa))))) (q (q (q (q (w 0x269e5f487d68917 0x1a8449b848b0f99 0x1c1a245c0e30d7a 0x226c3ea493781aa) (w 0x1f5a245c48b075e 0xaba44dc7b3123a 0x34b4491491d9372 0xbfc06a81010206)) (q (w 0x18dc615869f0792 0xebc30a8991090e 0x2d2c3e7469f8376 0x1a7c3eb8be90aa6) (w 0x1dd43ea87d1123e 0x38c35e86a10f66 0x255c3e6848b02de 0x28e43e8469f8d7a))) (q (q (w 0x35438387d717ca 0x1ecc3ba87d50f96 0x122c0b786bd0d42 0x122e3e680e30d3e) (w 0x1e3434fc14f1069 0x15840b78b4a9357 0x2da42fe864304e2 0x19e4258878d0472)) (q (w 0x19e437387cf0d3e 0x27363d98c190fa2 0x1f2c5d287070fad 0x1dd406a89cd0816) (w 0x1a841eb83c30f66 0x1f3424580e30d7a 0x1a6c49c84fe8917 0x156427186970dce)))) (q (q (q (w 0x24fc27f46978302 0x255c44d46e78a02 0x19e41e186970d52 0x156430788a10816) (w 0x1a841eb83c30916 0x7ba071c0e30d7a 0x19ac450448b8416 0x1a8616b88248d2f)) (q (w 0xf82354c24d0e3d 0xc44491471f8626 0x24e62b48c989137 0x24fe00680b30f15) (w 0x255e22c84690671 0x38e07182a10d79 0x1af62e683650b91 0x23524e6c6730c11))) (q (q (w 0x1bb45134a158616 0x28e62da8c108ddb 0x29d61ac841f08e5 0x20cc1bf8afb0dbd) (w 0x6a45d5832f04ce 0xabe11a82ae84cf 0x1c7a197c5930a59 0xb3464b46df890e)) (q (w 0x51c5e686688e3f 0x1a8e0d486a294ef 0x1f3a545c85917e1 0x56c1cb4a9f998a) (w 0xa3c32c88329547 0x261a552c1a91756 0x2714006498782b6 0x2b762a98aa4958f))))))) (q (q (q (q (q (q (w 0x1aba57ac21b0371 0x183a5a5c449086e 0xb941484b538ab2 0x2d8e1cd8c8a85cb) (w 0x1a8a5b2c3a109b5 0x5843b746a381ea 0x2e0e24f8b82970f 0x1d12197c311065d)) (q (w 0xbfc558474582b6 0x2ac61d783c9078e 0x14ba5c6c38d0979 0xb3c06d4bb1864e) (w 0x2eee2c3886e81b7 0xe6c5e2c3a10671 0x2f5633c87ca979f 0x31ca5f2cc130f65))) (q (q (w 0xb4416b8bed847a 0x30ae004830a9813 0x16e41c18387115d 0xf7406580a29877) (w 0x198c1c18a449897 0x2941464c758c42 0x2eec5134c83836e 0x14aa513ca4505d6)) (q (w 0x27cc58f4a458086 0x2c7e50f87a293e7 0x21ba5ddc5b70a51 0x17e44794a7594ea) (w 0x15e444289e9085e 0x14c0a6810691e7 0x32562f589a4829b 0x200e40285391005)))) (q (q (q (w 0x2eea0e9c58103a5 0x7ba499c1ef1266 0x16040f74bbb8b5a 0x92e12589a29933) (w 0x18fa4a6c94d03dd 0x16c45e349a39506 0x2b0e29b8ac2995f 0x1e4a2e7c5cf178d)) (q (w 0x117c3204cd3829e 0x62c197445f8c46 0x173e2c085ce99e3 0x7ba430c2e310c1) (w 0x33ce2fc86250e2a 0x13f427f8c1d120d 0x15e433b89e90bf2 0x152459a49078aaa))) (q (q (w 0x1ade35b863e966b 0x44a683c479152d 0x41a14ec29d01ca 0x1e32687c05302ae) (w 0x18944104d1196a2 0x18841b888449043 0x83c4a643718fae 0xdc24a6c6410b0e)) (q (w 0x1c7426a437190fe 0x21fe01b88de8e3b 0x2982692c4790ca5 0x1340824d298682) (w 0x34be06786949a5b 0x208631f88210c85 0xf0269bc5b512a9 0x2ec2055c0ab0852))))) (q (q (q (q (w 0x20e04380830456 0x35a043c3f912c1 0xa4c27b40d78532 0x276337809c8457) (w 0x15c21fcc67b1801 0x12ac246442982ce 0x13de0fb8ada891b 0x326a2b8c53913f9)) (q (w 0x19b413c49618a7a 0x2b6e14d8adc84f3 0x33322e7c5d90b9d 0x2c08a4add8932) (w 0x2ec62da8c3a822b 0x30c2041c2230105 0x17f41794c01832e 0xb6616c806685e7))) (q (q (w 0x2d0a133c55104cd 0x19e44d44b4386c6 0x30ee0198d349863 0x2b72354c15f0d51) (w 0xcdc08a4add87fa 0x2d260d98b48822b 0x2cc0608261001a 0x22743eb4c9b852e)) (q (w 0x83c052828a999b 0x24c44d981830192 0x15269ac261052e 0xb8c1964055864a) (w 0x289e24f8a26865b 0x34e614b840b0c19 0x2d042178ae904d5 0x194c17985930976)))) (q (q (q (w 0x32c41182cd1262 0x120414b81590202 0x2d445a484b295d3 0x34425a4c261052e) (w 0x2ba45a48d118172 0x1d6c04080a695d3 0x13340a680c90672 0x11ac22b84670472)) (q (w 0x34e44d980270982 0x29e07e82970c1a 0x5bc59e8a4b0519 0x9042a089311366) (w 0x29c33c87fb0fee 0x29e14b8bad04c2 0x29c2a58bd5132d 0x29e57483d70786))) (q (q (w 0x53642c8b150f95 0xa5c1b88ae9014e 0xf041798604814f 0x1394135820508be) (w 0x324498848107ae 0x241e180fd0016 0xb9c130828d036e 0x60c10742f3852e)) (q (w 0x254449882f308bf 0xa5c0ac81010196 0x1306688877485e7 0x11ac01342f385e6) (w 0x7a40058c829497 0xa5c4d9826b0192 0x1f2c33c8a4b04c2 0x3f414b82f30786)))))) (q (q (q (q (q (w 0x2c56107895095d3 0xa5c0608935167a 0xf0c57480fd1a6a 0xa5c05382f3029a) (w 0xd3c63040a786e2 0x209c3ad847909ae 0x305c0b0864316da 0x19e416a878d0472)) (q (w 0x1a7c06a87070f96 0x34443e5414d8f66 0x5343ba82a3098e 0x29e3d18371014e) (w 0xa220a6cd290b95 0x14c407142f3841e 0x190c3128c9886e3 0x2fcc3d944c78c7e))) (q (q (w 0x3f41b883d70786 0x2ba633c8be4904f 0x1412413c371104e 0x2a2c3dc4b498616) (w 0x2f565ea86109517 0x2f961b886970fad 0x209c54584c10fad 0x29c1b8869715d2)) (q (w 0x2a2e5f280a6904f 0x1c1c3e586791141 0x2f52383c37101aa 0x2a2c38384c110b2) (w 0x29c1b882a1104e 0xdc62fe8290814f 0x1722053c0a70fa5 0x27dc12b44c183fa)))) (q (q (q (w 0x23946854707841e 0x138c0c081d510ee 0x1b441968bdc904f 0x21ba196c66d0c42) (w 0x14ec0e346d1911a 0x22360bc893090ef 0x27de0aa81590edd 0x138c2a585b507c9)) (q (w 0x2ba612c83569517 0x22ba5eac39d09ad 0x874333487190e2 0x22be33b8b6e843b) (w 0x1eb25f2c7290f45 0x2fce60387ab0a6a 0x1ea63d4853d0ff1 0x31860538be50005))) (q (q (w 0x237c1f18cf10ca5 0x10bc1e24c838902 0x320a64cc5790c82 0x19b43eb4d0b85aa) (w 0x14c41d788f31a23 0x34a663080a70006 0xf7401b816b191d 0x120446f89c3087a)) (q (w 0xebc1e2842f0a0e 0x15e427184fd05f2 0x29c001853118c2 0xc6058d290f96) (w 0x19ec479416b814e 0x14c41d78c6102d6 0xc58f80a70006 0x74c170416b814e))))) (q (q (q (q (w 0x1ce20e9c66d17ba 0xb8c57d81ef0b02 0x1f5c3368bdd16ce 0x14d440943c582d6) (w 0x14d43e747399016 0x21d643a87f891e7 0x164c14882cd0ca5 0x32c295852d0c02)) (q (w 0x120446f83dd0622 0x99e14c826696cf 0xce2630c2f91931 0x326622b8467013a) (w 0xce20e9c1d30fad 0x9e45e383830846 0x30d4392866d1552 0x9840e984e50e72))) (q (q (w 0x1df429a877e83a7 0x1ce427683c684f3 0x29c00183af078a 0x14c41d78b66878b) (w 0x5ac0d480a70006 0x1eca272c3c50f96 0xc29883af1a16 0xf1427287cb014e)) (q (w 0x30ec1b08ab089cb 0x10f408388df097a 0x229408084bb019e 0x13b624083af02b2) (w 0x2e446b85350f29 0x21d45a884ed04f2 0x13941e280a70006 0xb742fc8c60878b)))) (q (q (q (w 0xebc1e281810eb2 0x74c00142dd82d6 0x268a0e9c16b014e 0xebc5df8311145e) (w 0x8ac06582dd0cf6 0x6a41308289059a 0x74e0e9816b0526 0xe9c11388b30035)) (q (w 0x32c3b1828f18e2 0x41c081814b02ae 0x9241fc81df0096 0xa4c2988a290342) (w 0xf1c217867b17fe 0xc1d781d304f2 0x686053816b05ba 0x8ac0e9c8f30f99))) (q (q (w 0x29c00181a101ca 0x226c3d941a182d6 0x14c40f685ad18f6 0x6840b580031452) (w 0xebc1e3842f17fe 0x1dd416e867b014e 0x686053800303a6 0x2ef463d8b630bcd)) (q (w 0x28a40f682490b5a 0xebc1eb8a8317fe 0xa7c16e867b0a62 0x29c001816b0342) (w 0x686053800303a6 0x1d64113c5f913d1 0xb7433d81a10302 0x1d4440141a182d6)))))))) (q (q (q (q (q (q (q (w 0xb762fc863e853f 0x6840538c490005 0x6860d087d0878b 0x6841fcc5390f9d) (w 0xfe61fc87d08343 0x5ac1e28cef03a9 0x29e05380030342 0xf6a0b5c0cf0201)) (q (w 0x1c043828bd1082a 0x105406983dc8343 0x2f021e2c7050342 0xc40cf44158cf2) (w 0x13966838818833f 0xed441683691965 0x319c1ee83e110d6 0x7ba29cc48111e2))) (q (q (w 0x170464f45e7835e 0x8bc38747398ac2 0x19ec33688008ea3 0x168e23185a28eb3) (w 0x323b1c0a70f8d 0xc1428148038366 0x2b6c37148758b0a 0x2e7a371c1a90536)) (q (w 0x34143820f02f6 0xce20bdc0f501de 0x33d417b489b8642 0xb3446bc2bd0586) (w 0x2e3c065814f0522 0xaf416186d49347 0x2ac602d80489507 0xb3429786010511)))) (q (q (q (w 0x21ac41683110b26 0x32aa56dc3dd07c2 0x35441e8593193a 0x21aa5a8c0d51a02) (w 0x3544868bb319e2 0x20b4641490d8902 0x2b244a34b638902 0x4942fc85fd0c26)) (q (w 0xc1419c41258c26 0x20860d788209593 0xf84435804d1649 0x34c696486b820a) (w 0x22d606a88b4964b 0x1b8e2a986e31825 0x1f325b3c4010f95 0x90468e4b9f8a82))) (q (q (w 0x2f1e231885e977b 0x32825e8c2171331 0x277c1ed4c3b876e 0x904121875693bf) (w 0x20b44ef865298c3 0x24603c809093bf 0x2f1254ec0d91539 0x118c26d8bf70dde)) (q (w 0x1bbe0b2867b0806 0x4925fbc2a51725 0x1e34237863f1042 0xeec30241258902) (w 0x11443118ac89043 0x188c58d44519636 0x2cec2d583cf1592 0x2c6e45785791682))))) (q (q (q (q (w 0x210c392862100a9 0x64c4188ae480ab 0x31c61c185e49063 0x28a263dc49116b1) (w 0x118c2754c83995e 0x2ffc6414c9d8fae 0x16cc0f74c8388c6 0x17e431286f115f6)) (q (w 0x114622885570af2 0x2bf42d9c5fb1751 0x31c57dcb450c7e 0x16ca5d4c46315fb) (w 0x118c5a2863f09f2 0x1f3a20ac401082a 0x28e227cc7d10a76 0x116c27545b38936))) (q (q (w 0x111425f4a398672 0x1dae3b58a829943 0x32be52f87051a7d 0x319c659c4bd17fa) (w 0x1204478878d02aa 0x1543d187d7018a 0x2afc2d24cf18f96 0x300a67ac74114aa)) (q (w 0x1aba0decac3037a 0x341e5fe8d018586 0x2af412f805119a9 0x319c52f8d0684bf) (w 0x2af624088f1097a 0x21aa0b5c16b148d 0x14000819501a6 0x2802002ca8302d6)))) (q (q (q (w 0x41c60283d9037e 0x1432185610202 0x5ae0cf81c6800b 0x6562b885950379) (w 0x20d20cfc0bb0f11 0x3143cc41bd82a2 0x21ae11a8a82837f 0x1e8438280db11ad)) (q (w 0x12fc54b847b071e 0x7c40aa84ad0976 0x257c2c6878906be 0x18fc1ac842f08de) (w 0x235e3d7862110de 0x1abc0d083b510fd 0x7bc0f8853919f6 0x1eb43d08947035e))) (q (q (w 0x269443982cd0b26 0x184c31286510c9a 0x18fc16e82af0bfa 0x319c217873917fa) (w 0x14e647884bb097a 0x5640aa819f0ee1 0x235c3d889730a72 0x67e4f983d70f5e)) (q (w 0x1ad41a1811710d9 0x8bc15e8a830d5e 0x199416682f714d6 0x11e423d84e50f7e) (w 0x12fc3cc81f106be 0x116c2c683390976 0x18fc1ac842f08de 0x67c40c862110de)))))) (q (q (q (q (q (w 0x10d43828a82822f 0x172410b80c50f3e 0x190c31f85610c42 0x12f4633842f071a) (w 0xd0e12082f70976 0x2a0c272c0c50f3d 0x17241c782170e0a 0x18fc2b0862119be)) (q (w 0x2e3a29cc2410c86 0x21bc05f878719c6 0x71c2e481730ac2 0x293c3578213042e) (w 0x11fc23d838f0482 0x1ad610b85c88c9b 0x1934436ca610d5e 0xaa4120862f0586))) (q (q (w 0x19361c7847b08fe 0x1e7c4378a490ccd 0x10bc23784bf0c9a 0x11e423f847b0a72) (w 0x90417b82cd0686 0x45e0cf89f3022e 0xd0e3c080bb0f31 0x14e63cf80bb0f0d)) (q (w 0x1634040838b1785 0xd6420d895f19be 0x1884437863f0ac2 0x5540ad83430a72) (w 0x18bc08b814b02b2 0x6fa08bc19f13e6 0x297c3824343995e 0xb6a29ccc67177a)))) (q (q (q (w 0xdc0d081e70d92 0xb6e1da88df07ba 0xd0c4d2853917f2 0x184c328887305de) (w 0x319c2178bfd0c7e 0x18bc3a884bb097a 0x1204478819f014e 0x19420cfc9f3022e)) (q (w 0x18fc309834385e2 0x67c0aa8a950902 0x312a08bccf1022e 0x1f420cfc9a50bda) (w 0x87c10e464d99e2 0x6f43b8421d84aa 0x1e8410e801b02c6 0x20425f8a970716))) (q (q (w 0x1d5c3c48155095a 0x1614217846f12be 0x21bc31f83930b0e 0x12ea0dec7b10c42) (w 0x158421785c917c2 0x1f5c310886f0c7e 0x21f210fc241059a 0x87c17b46c9842e)) (q (w 0xe2c00d421f8482 0x15842c3821d19be 0x1e7c040886f095a 0x11bc236895f0836) (w 0x5540ad8ad70c5e 0x33c40de821f0296 0x33c458f864d022e 0x2fe42b882da8037))))) (q (q (q (q (w 0x10bc1c687390a72 0x12ec63384bd05aa 0x29c317875105ee 0x12042a288f10482) (w 0x1ecc09287ce837b 0x1adc309859510e6 0x6f40aa84810c7e 0x1e8c0de8155152a)) (q (w 0x1f2c08b864d0036 0xb5c51b8cb88037 0x19b43d88973157a 0x190208bc15507ae) (w 0x32e4092ca8317a2 0x8761c78ca0837b 0x338a10fcc6d08a5 0x338c08042db80a2))) (q (q (w 0x165c18988528837 0x11be5fe84bc88a7 0x319c29cc8f11965 0x344400d464d82aa) (w 0x1f443d1864d0962 0x19045e886ae8d6f 0xb0c15e82f70c42 0x16fc120838d0d06)) (q (w 0x12f421784350d6e 0x181c0aa8c670976 0x1e8c2a184b10036 0x12e40ad8a8e8d6f) (w 0x29c317821f0976 0xce235bc5bf0d6e 0x68452e4739873e 0x85c0f38171180a)))) (q (q (q (w 0x190401b85610b92 0xed415483db07ba 0x10bc25b8bf905ee 0x9042a180a70c5e) (w 0x12de2408d108343 0xcc23abc56519bd 0x2b2c2ba441b8836 0xf8467186f90e7e)) (q (w 0x2ae420d836107b6 0x12f43c3843506c3 0x150c3268c670976 0x16fc336897502aa) (w 0x12c400d80a70c5e 0x1e021f0c0bf0f46 0xd86633854306c2 0xe3417b87050249))) (q (q (w 0x10bc21a83610482 0x18bc63384bb097a 0x4960aa8543014e 0x1e041b0cab90835) (w 0x1dfc69b83388837 0xedc1ef45758ee6 0x15d40268ce30d32 0x1584320845b08da)) (q (w 0x300c2e481731a2a 0x84c10b81c70396 0xcc435786ff0ed6 0x11fc23c8c870e0a) (w 0xaf416182f708f6 0x18840aa82410a86 0x11ec23f81550836 0x1f42092c621024a))))))) (q (q (q (q (q (q (w 0xf843418125043a 0x12c400d860702aa 0x12e2092c0bf0f46 0x1e1a10bc4bb1546) (w 0x12e40ac84170686 0x2fc3ba4343897a 0x137c1e28ab487c3 0x31643a8825f0bee)) (q (w 0x33c27288f11152 0x12ec20b83e101aa 0xf7401b81250a86 0x1adc1a183b507b6) (w 0x16fc258801b0cda 0x22a212fc7a3017e 0x97c0ac878705e2 0x6c33680bf0d6e))) (q (q (w 0x2ff4272425f8962 0x6c3368125097a 0x1dba12fc25f0962 0xf160ac8343818a) (w 0x97e09280bf04be 0x2fc12f83c518cd 0x1204272425f824a 0x12c400d866d04be)) (q (w 0x4940df425f824a 0x68425e441784be 0x2fc20b83c50976 0x188432287a3024a) (w 0x6c303825f0d06 0xf1425e41a18962 0x1d5a20bc1bf071a 0x5643c0841b871e)))) (q (q (q (w 0x150c20b81a118ce 0x97c09280bf0f46 0x1e040ac83608343 0xb2c2b385d486c3) (w 0x1b4c37a86e11596 0xaa423d847f190e 0xbdc25f8343150e 0x2fc1b0821f0482)) (q (w 0x1e8c12f847f0a86 0x29c0d0847b024a 0x49405f83c50c5e 0x68420d81be8343) (w 0x1e8c2a1812504be 0x5542408538824b 0x49609287cc8343 0xbdc16882d71a01))) (q (q (w 0x297c25e8a8f047e 0x11ba0dfc1590902 0x319a0dfc1bf0902 0x17da10fc48102aa) (w 0x10d425d425f813e 0x298435a436188f6 0xb0c15e86d7078b 0x904527838d05ee)) (q (w 0x344220bcc67097a 0x319c20b87d10342 0xaaa0d0c3610c5e 0x1f4410e87050ed6) (w 0x120423f87d70cda 0x12c400d87a30342 0xaae1b0812509ce 0xf1616183c51505))))) (q (q (q (q (w 0x1e32155c2ab0e35 0x45c3b840bb8176 0x12c400d87d10342 0x686155812509ce) (w 0x6c0d084b70fa1 0x21ac0de41a18962 0x8741b087710e0a 0x12f41c684bb085e)) (q (w 0x6f61b0862f082e 0x105e10e870510d5 0x1c1420b83c51971 0xf1610e862f0ee2) (w 0xbdc16182bd10d9 0x6f423f83c50482 0x16fc10e86830c42 0x181c31783610342))) (q (q (w 0x49427384b10036 0x3143c641258556 0x2ea092c1250343 0x1dd205dc12502aa) (w 0x2ec3ba41bd82b2 0x220a05dc12502b2 0x45c3c44125814e 0x12c400d81250ee2)) (q (w 0x1f5c10f81be822f 0x45c4fb87750f1a 0x6c33685bf024a 0x2ec58f80c50962) (w 0x2ee2f08a828037 0x6fe1c681178e0a 0x45a10fcb610671 0x4943ba42ab843a)))) (q (q (q (w 0xf1606a8b4e824b 0x106e3d98417824a 0x106c149888d13fd 0x49400d81010196) (w 0x177441d81de88df 0x190402586830bb2 0x5e44fc81070c7e 0xa4c0638931016a)) (q (w 0x32c20d84b10c0e 0x11bc25d8101085e 0x18ca20dc1250036 0x2d40bc800d041e) (w 0x12de14980c71262 0x106c240846f0f8a 0x4940ac84170036 0xd3c1a584fc8037))) (q (q (w 0x19b402a44178752 0x98c1e686048837 0x1f2a237c6211266 0xa9c01344e58036) (w 0x15d633d8b448a73 0x131c0a7820b0009 0x32743e787cd0f1a 0x31423187a307c2)) (q (w 0x118c5d184e50cf6 0x59c26b400589ca 0x15842b887d68bab 0x1f441208b4510be) (w 0x139423180050f46 0x316466c84e08bb3 0x159c2b289490a2a 0x1f5c26f8595032a)))))) (q (q (q (q (q (w 0x2c7c3d187d10f9a 0x13942ec866f000a 0x2d0c0fe8a60832b 0x31642b88b950682) (w 0x1f443eb85950482 0x19bc0ca84e70f46 0x1458f862f0bb2 0xe52002c7cf09ca)) (q (w 0x1b7467d87131a36 0x172c2b385650e0a 0xeec47741958b92 0x159e07a829089c3) (w 0x171c62985650d19 0x172e1ec883c8acb 0x2c8a2ecc2d50fad 0x1f442ca89490b96))) (q (q (w 0x1bbc5e385d90fae 0xf6428945cb89ca 0x20f432786530bd6 0x2014405859505aa) (w 0x13942e586ef178e 0x1bbc3ba45cb8eea 0x2c432545d989ca 0x59407289e10226)) (q (w 0x177614c84030163 0x13940028bc70f8a 0x22ea319c7750b96 0x39414c80d713c2) (w 0xb3420187b302ca 0x11e45ad856481af 0x5944df8c59062a 0x16544a48b2308a6)))) (q (q (q (w 0x6ec06b85dd0f7e 0x2c206bc4630806 0x100c06b87bb0532 0x332c11e85708163) (w 0x26fc62c831518e6 0xb442ca894908a6 0x2c43ba40d785ae 0x142e585d90c66)) (q (w 0x1bbc13c40b189ca 0x2c627280b1053e 0xb5413ccd3d1955 0x168c272440381aa) (w 0x31c34e8a288acb 0x1ecc10787b30526 0x100c231867b17fe 0x1405884e50aca))) (q (q (w 0x17661db8c3c8b97 0x6c34f80c50f25 0x177425b87b88bbb 0x2c400285a30036) (w 0x6ec06b87d08b47 0x12dc3df40d78806 0x6545608bec896f 0x31644df8067062a)) (q (w 0x12dc2ca84531292 0x100c0dd801b01ae 0x172c14f85a30f9a 0x267a00dc0050162) (w 0x1c8a058c0d3062a 0x35e33d846308a2 0x8f436e856d0ae1 0x6560cd8c730d86))))) (q (q (q (q (w 0x78c11a814d055d 0x66e16b8194829b 0x6520f1cb8f0341 0xf640a68d0511e2) (w 0x5362ca8c590626 0x20dc24382d10335 0x146428985eb192a 0x2c462c81e3029a)) (q (w 0x159420184b70b2a 0x35c27381bb0c5e 0x494002801b09ca 0x6c27280d707f2) (w 0x6e3e78005800a 0x1e32058c2d516a1 0x9cc29c40d7829e 0x19ec05f84630c0e))) (q (q (w 0x226c006412589ca 0xb74311857f0a5e 0x16b40d7863f0c86 0x31c09287b3098e) (w 0x118c00d867b016a 0x2ae4697412589ca 0x53c5c789a3029b 0x1f4400682610366)) (q (w 0x344c4d587b30f1a 0x31c06287750f46 0x2fc00d8125016a 0x6560d98566824b) (w 0x1eca0cdc0f50455 0x78e5c780cb0456 0x78c444819b0f15 0x6c1f080c51356)))) (q (q (q (w 0x22fc3eb4125824a 0x2e8c42f87d10337 0x118c062878d029e 0x78e05f87750f46) (w 0x3417b80cb0241 0x2d4063814f171e 0x1f4412080c50f1a 0x78c3d982611746)) (q (w 0x6c05f87a30eea 0x4862728463024a 0x1f5c0eb80b10f65 0x75405f877508de) (w 0x138c090854d0de2 0x1f4c00dc01b024a 0x91434986d88243 0x1a6034800c824b))) (q (q (w 0x78e17383d1098d 0x2a3a14fc1510209 0x297c25e8c670dbe 0x78c065829f00a6) (w 0x22d43d98297183e 0x16fc02a87d70902 0x3143c681510f46 0x6c3e98c250eea)) (q (w 0x11e45d941e38f96 0x35445a87d71062 0x15744cb87b30326 0x1f4c612877503c6) (w 0x1e8c3e787cb0036 0x1ecc14b819e83c7 0x25e41208775194e 0x1f5c2ae87d10902))))))))) (q (q (q (q (q (q (q (q (w 0x14dc0f1866b0cee 0x1f3c3e587cd0f46 0x2ea20f1c01b0fa6 0x78c090829f8802) (w 0xb7433c87d285bb 0x1eca0f1c01b03c6 0x26544cb8775121a 0x1f2c33b81e30a9e)) (q (w 0x1543eb41e38242 0x156090867703c6 0xce463a82cd1971 0x90442e845b08da) (w 0x1e8c3ba87d70fa2 0x1d520f1c7cb00aa 0x78a16ec15502b6 0x1eca0f1c121184a))) (q (q (w 0x1f441208775194e 0x1832201c7a307b3 0xa5c20144519842 0x1540f18c2508a2) (w 0x22220f1c7cb0242 0xb543d044039412 0xf643eb44518f62 0xf66166840308a2)) (q (w 0x27dc3d188bd0fa1 0x2fc33580c507b2 0x48402a81e30f96 0x78e33c829e80ab) (w 0x16ea02ac12100aa 0xfcc112852506fe 0x199433385fb06e2 0xf660b684d6853f)))) (q (q (q (w 0x1632228c3fb1399 0x2bbc27d82050b9e 0x114e4cb81cf14ce 0x116e1dc83f507d5) (w 0x3492236c3ff1749 0x11be1478cad059a 0x2c6a25bc5ab1415 0x63466e44c78cee)) (q (w 0x158c2a085c889cb 0x14660cb89be89f7 0x14a429380470369 0x15963378aec8a73) (w 0xcdc1d585db18d1 0x188c22b863b066a 0x13540b384d10fa6 0x6c3e3456788ae))) (q (q (w 0x1f222b8c0a70adb 0x159c2b88135173a 0x1f2209ac45709aa 0x159c2b88135115a) (w 0x115e0238290826b 0x17922b3cd030c9d 0x126426b457186fe 0x138c2f3852e8aff)) (q (w 0x172e2ff852e8b47 0x4d22e7c3750671 0x166c3294135891e 0x117427045db8906) (w 0x16d418e852688bb 0x275c19783da89c3 0xb1415f8c5e865f 0x177624b8d1e87b7))))) (q (q (q (q (w 0x404083802f1589 0x188434145e79612 0x149a319c6430c82 0x323231dc4e30a96) (w 0xfb2325cb29008e 0x19362fd86131522 0xf1c01780151475 0x1a3608081070796)) (q (w 0x41401880330a2d 0x8d4547469995c2 0x11e4412469d8466 0x1edc05387b48d3f) (w 0x1b5c39f85768d6b 0x1b4e07287108d6f 0x39414681b31095 0x152c28046df84c2))) (q (q (w 0x29c00d87da8dc3 0x1bc600387a68ddf 0x2dba37fc4a714f5 0xacc36647138cfa) (w 0xc5c51d86fd0567 0x2b0c0fb81c68e47 0x96436641f782e2 0x169455b874104fe)) (q (w 0x2cd2391c0030e46 0x216c24447558af2 0x1dc624b8c108eaf 0x140a3c4c2d51079) (w 0xd9c35747998b0a 0xe041c38be68f43 0xecc1e347b1828e 0x47608e81409017)))) (q (q (q (w 0x144a41dc3750651 0x233242dc51515fe 0x125c4f2486b8866 0x21ce1a684d490db) (w 0x158c43fc53313f9 0x226e2318afa911b 0x1156247845509a9 0x226a45dc0f91741)) (q (w 0x3e4383489b87ea 0x23361fd83ea8e0f 0x229e1fe80e7114d 0x18da46bc4ab07e5) (w 0x98461a48ef8ad2 0x149c11285bc921b 0x125c46649338a56 0x251e3398b82919b))) (q (q (w 0xb04164891d0d5d 0x452160c44f0876 0x2dda164c49d02ca 0x189c410443b891e) (w 0x345c2cd89d69043 0x23dc64082c092e7 0x2be2160c5630c2a 0x207a4bac4df1a12)) (q (w 0x110c25f4979887e 0x12de18e84b6932b 0xdee04c837b011d 0x21da4cfc57b09f9) (w 0x7c59e48778482 0xdfc1c183f09347 0x26ae5228a6e934b 0x2d924d8c31d1361)))))) (q (q (q (q (q (w 0xd8c1cb446188c2 0x18424f2c4bf0976 0x2e72308c67d0aaa 0x19f426849f3891e) (w 0x138c3704a0b8736 0x28a624c8c7e8dc3 0x12fa522c67515a1 0xfba523c43f0c3a)) (q (w 0xc9c5374a4981c2 0xafc1628b4a94bb 0x15041208b190b36 0x299e1ff8bf694bf) (w 0x2bc2535c0f91755 0x31c44d45218a42 0x146c466489b8cf2 0x2cca28dc5fb1712))) (q (q (w 0x96427248cd93da 0x29ee4e4853893db 0x2a465838b910651 0x2e7254ac0f907e5) (w 0x20e44174a9781ce 0x2ad61bc83751547 0x2a5a560c04f020d 0x2adc0cc4a9787fe)) (q (w 0x19042e8863e8333 0x159624b8564958b 0x2ace2d784a71565 0x1c1a25bc549096d) (w 0xc8c1f7470782be 0x9a4079828c9597 0x2dec4658b6a95a3 0x228e18288a29197)))) (q (q (q (w 0x2b5e1dc80f71595 0xbda570c03d0121 0x1e404a4af983ea 0x2bfe3138aea95f7) (w 0x2e12421c66d1085 0x16542b34b0781ee 0x1ca594c2d51637 0x1ce049809702d2)) (q (w 0x1dd20b4c2290b79 0x2d163c68b438172 0xa425a8c0150601 0x6bc4e78b5b8452) (w 0x2d8613786e6939f 0xae405a80a51046 0x98427180a90c0a 0x2dae163878e96cb))) (q (q (w 0x7bc0c180b50dcd 0x2dee5b284e3035e 0x197427f857d02d1 0xa3430281ef04de) (w 0x29405489cf0522 0x14ac1bf8b6504c2 0x2a62718b7b0a52 0x14aa5b2c1870dcd)) (q (w 0x200e5b28ac71006 0x2dee054826109c6 0x33cc562835309f9 0xc844e785bd0af2) (w 0x6cc2958529008a 0x342718bd904c2 0x2fac3e543538152 0xb1452386ae958b))))) (q (q (q (q (w 0xb4416b847d0906 0x1fa40ac8a0d1486 0xa5456287790fb2 0xd4a562cb7b0fae) (w 0x10c21a9c4e316ca 0x1fcc3ff880309da 0x2b141a9881f0fca 0x2a413084e304e6)) (q (w 0x6cc5b2800c8863 0x1f9605484e30a52 0x16dc17080ab0575 0x2f641a98c350c42) (w 0x2ae3f2826109c6 0x163c46a8bd709fd 0x242c30283c1066a 0x2ac054826109c6))) (q (q (w 0x1b9a055c7e50b52 0x134215dc4e30306 0xc2c27e85d10ba6 0xf042118421066a) (w 0x103421882b90c0a 0x272414b82950522 0x6cc29589c5008a 0x164c054826109c6)) (q (w 0x7bc054800d0fca 0x138c5b282bb0156 0x273c675852a8157 0x138c05581af0b72) (w 0xce2055c7e504c2 0x18141dd8ac9133e 0xc9c02282910572 0x2cb40f782610a4a)))) (q (q (q (w 0x16ac05584e30e2a 0xaee184800c8573 0xaec184c1870019 0x14ac1a9c1b30577) (w 0x2ac27180a90572 0x138c1a985288573 0x14021a9c0ab0152 0xb843028183079a)) (q (w 0x273c14889c90cba 0xaec0d9852b008a 0x2ac054826109c6 0x2ae1a982b906a6) (w 0x320f2c32303c9 0xc2428040298052 0x2ac0f280a90052 0x117c281402989c6))) (q (q (w 0xa42a487d08153 0xae61de88f88157 0x61c19c83070f31 0x53c67b8a888577) (w 0xbdc65c8d170eae 0x1e8c3eb82410ca2 0x184c05482f90eea 0x30d419d8585059a)) (q (w 0xce414a82910c0a 0x3456880f3077e 0x138c31782b90576 0x147c2a6853104c2) (w 0xf5c18e83230052 0x2cc50d40a98156 0x340608a1a8157 0x1f1c05483230156))))))) (q (q (q (q (q (q (w 0x2ae00187c88153 0xa42a585310fa6 0x1f4a054c7c70152 0x316a184c0290a96) (w 0x288a1a9c11b0926 0x152c3e980a90036 0xce21e0c7c90052 0xc8c444442386b2)) (q (w 0x5a2054c0a90782 0x14bc14883830cb6 0x222407d81b307e6 0x98427183b90c0a) (w 0xe0e05480290a92 0x7bc2d181af16b5 0x2f2a1e0c0a904c2 0xb840ca44318306))) (q (q (w 0x117e13081ed0b7a 0x14bc22f80f50781 0x1524063800d0366 0xccc05a80a90052) (w 0xc1627183050862 0x117e19c882102d1 0x13f63eb8a0d0fa9 0x13f4281c01b0f91)) (q (w 0xb3422f85b50612 0x164c182854904c2 0x2a427181b30a5e 0x9840ca80290706) (w 0x3a607489f4860b 0xc1605a83050849 0x32184c0fb13e9 0x98405e829501d2)))) (q (q (q (w 0x28345d087d681d3 0x14bc1488593059a 0x2cc060800d0366 0x9843ea82c70f1a) (w 0x3a605780e88707 0xe0e05484e30705 0xc212c0f90f91 0xa429883830f8e)) (q (w 0x9bc4904383860a 0x1f4a22fc26102de 0xe0e014854b0706 0x1f22212c7630849) (w 0x147e3e384fd814e 0x14963d280a70f4d 0x10961c183050849 0xf0419c8c1d0861))) (q (q (w 0x103c31284c5092a 0xefc4db860507e6 0x1094074851f0572 0xa42a580a9060a) (w 0xf0627182610706 0x6cc29781690521 0x147c15c82bb001a 0x15240548305084a)) (q (w 0x138c13083830052 0x60c4fd44318782 0x18f42658640898b 0x132c2c3820e8997) (w 0x17ec130851d0522 0x10c424a83f107e6 0xc141c184250a3e 0x72a28ec0290152))))) (q (q (q (q (w 0x24a295cc0d0ece 0x1e8a2d1c081073a 0x8c00e85a30a56 0x34265858704aa) (w 0x14bc0c581af0366 0xfcc1f885fb0a3a 0x1094074851f092a 0x15242a680a9060a)) (q (w 0x138c1c180290a62 0x11ca011c4310782 0x14bc0d9863f11da 0x1a0c2078a53134a) (w 0xae421883330046 0xc1421280e90a3e 0xa42a4854b0152 0x8e27182610706))) (q (q (w 0x6cc297865f0521 0xae425382bb001a 0x2a418284250a3e 0xf0427182610706) (w 0xaec06441af8046 0x103c2d9866f1166 0x8c31081af07e2 0x3a428f82b90782)) (q (w 0x2a41828383084a 0x138c13080290a96 0xa658f87d28047 0x2a63f180a70fe1) (w 0xc6019803112c9 0x15e45e98c270ea9 0x6be1d383d881d3 0x245a12ac16d16a9)))) (q (q (q (w 0xa72182cc891536 0x1214ec165080e 0x126467c40058a0e 0xf062518a968707) (w 0x10ea1ecc6790829 0xefc5244415877a 0x10c62538ab4884b 0x114a21dc66d1905)) (q (w 0x12b43d844538cd6 0x132e2538aa28947 0xb020fbc53703ed 0x1a7411d42c18a7e) (w 0x147629a86988477 0xf1a155c1550555 0x14e2295c3af086e 0x14e62f185290436))) (q (q (w 0x168e33a862718f5 0xdbe22c849306dd 0x17e4485821b0a51 0x168c5e789048437) (w 0x16e633a85310b52 0x76c0f0884d0cc9 0xce401086270922 0xe6c1d0830b0012)) (q (w 0x15f401a817d0bd2 0x16e460581d3049e 0x218401ac6750a62 0x19d450880030786) (w 0xc1e18035093e 0x31240ea83f8806b 0xc01a86070052 0x1a240ea403599de)))))) (q (q (q (q (q (w 0xfe462486070052 0x2450a41e1889a 0x174e476878c8b73 0x174a312cbdf0bed) (w 0xc05387d503c2 0x60444741e1875e 0x242e9c4e303aa 0xa462483f903c2)) (q (w 0xc29886070786 0x78605387d48053 0x82c17b814b1949 0x164c4bf83050a5a) (w 0x141c16a8b71058a 0x189412c861504e6 0x34ac67e8479090a 0x14c41d78615065e))) (q (q (w 0xa42df85070006 0x139c01a80a70faa 0xc1465182f68c7b 0xb14462847904b2) (w 0x6c416a899116e2 0x18f40c58043007e 0x141c01a80290b7e 0x9cc1d78d2b0c2a)) (q (w 0x1eca0d8c0a70faa 0x1f5c0d8863d8046 0x97c48a41b1806a 0x2efc452892d09d2) (w 0x12143e68c8f0e12 0x185467e832f1a56 0x2f943ea87d70356 0xebc053802d0362)))) (q (q (q (w 0x141c01a80030a62 0x245404f8bbe8363 0x1eca12fc709191e 0x34c06c877504ce) (w 0x3665f283d70196 0x1dd405680b70019 0x3645df80330206 0x24b427485f704be)) (q (w 0x1e343e68507114a 0x33f429583c7089a 0xc3ea8d2b0c2a 0x1432019c3af014e) (w 0xcc01440ad815a 0xa601a87d70362 0x34ac67e88dd1149 0xebc3eb852b0c2a))) (q (q (w 0x401484e7006a 0x323c491863c8067 0x14ac30a8d2b19fa 0x141c01a83af0fae) (w 0x1e3205bc0330052 0x1894226825f015a 0x18546958cfd078e 0x2dc3eb852b0eea)) (q (w 0x141c01a83af0066 0x1f5401484e70362 0x75c3d94029814e 0x74c4f38c0b00ae) (w 0x11345a280030052 0x29c1d787d5078e 0x1fac05387dc8053 0x1c42c1835c8067))))) (q (q (q (q (w 0x1c6075800c806b 0x3f4056c2c71689 0x19e406cc7d5016f 0x6c630a8b708207) (w 0x101c15181030c19 0x97e24b8b768207 0x61c0c089130a71 0x15245e98b3509c6)) (q (w 0xcbe2aa8b7e84cf 0x354491863107b9 0xebc1aec449086e 0x2a7442280a70faa) (w 0x15c06a827f0326 0x11361508b9280af 0x2502274c5091245 0xe464785690892))) (q (q (w 0x1f3c4d687d11246 0xa04243848509d2 0x2fa43eb82d51322 0xebc07182a10a62) (w 0x1f4c06a80a70faa 0xa0201cc0570052 0x189c10f40578326 0x5844de82e918a2)) (q (w 0x126443989d881c7 0x44c01e8a28843f 0x229c1fe816513c2 0x297c59744e981ce) (w 0x29c00d87de8a13 0x14ae20c87568a1b 0x2e6229cc16113e1 0x18962fd83331712)))) (q (q (q (w 0x275a318c3671a45 0x1e72328c36506c6 0x1362002c78f000a 0xd3426c465b8862) (w 0x90c461434d89aa 0x173c4ec44d582ae 0x64c594421f843e 0x3232fc53b0cbb)) (q (w 0x165452a468993a2 0x14e02981ca8d33 0x10b234ec53b13f9 0x109a216c11b08b2) (w 0x20c1148327008a 0x16e2041c9c906fe 0x138c4998a6f0666 0x19c42d488cc864f))) (q (q (w 0x189c2528664884f 0x16e614b860e894b 0x2b1a018c02f0061 0x1c2613080bd015e) (w 0x2ae43b58a650d29 0x176c1554715829e 0x1b64083804f048a 0x2a6c54186930d2a)) (q (w 0x34406688c31152 0x5645a782bd0586 0x90464442ab85aa 0x3445268c6b0e86) (w 0xc8c2e583f28bb7 0x164c2ed800f001a 0x3364046818b08f2 0x2cc1568c2f1462)))))))) (q (q (q (q (q (q (q (w 0xb54536879d03ce 0x172e065881103ea 0x172c155c7150555 0x2a6c3f98b4f01a2) (w 0x172e45a81591186 0xaae5a780d10555 0x188c51788b70671 0x1a0c25f842f0c7e)) (q (w 0xcec64485bf149e 0x1b0c36586dd0e92 0x3364046818b033a 0x172c0f382ad185e) (w 0x22d432286070962 0x2d3c06881f51152 0x56416a88c31536 0x18da2edc5070556))) (q (q (w 0xc1435789390886 0x185450682bf011a 0x2a6c28385db060b 0x230c0fa82d51152) (w 0x2a6c18245db82b2 0xc160fa82d51152 0x90c18f8ab10ec9 0x1d2419d8c890672)) (q (w 0x1b0c365800d0dba 0x62c635819d001e 0xab46178cd9011a 0xc142e581e711c2) (w 0x1fb43cb87ad0166 0x32c0fa88a9116a 0x230c54d8b4f01a2 0xaac0ac82d514da)))) (q (q (q (w 0x14d4569400f8bb6 0x40416d8106860b 0xcc4527899485b7 0x11ee670847f08f6) (w 0x81e103835b0b21 0x2a9a1adc4810d41 0x63c28a45cb82b2 0x8d465c45db8b32)) (q (w 0x188e4b3827c846b 0xf6c2cd8b4b11dd 0x187c3278825057e 0x29ba341c615058a) (w 0x3322350cc8b13d6 0x15f460a46c3887e 0xcc42b98cbc8d97 0x1b44b847158e7e))) (q (q (w 0x1d2631086848e87 0x110c25c83410c6d 0x1d9636b87148eab 0x17c413f8a3d0a2d) (w 0x1a4a28bc5f5075a 0x2b8c14045f185a6 0xb540c9853d1502 0x1e6619b8afe8ed7)) (q (w 0x4521c0c381199d 0x23c1a883a906ee 0x16603c8059012e 0x48a08ac14f0bcd) (w 0x2f743f641238936 0xdde1b3851286a3 0x193a2f3c3451251 0x1e7616a8193129e))))) (q (q (q (q (w 0x1e9627185491659 0x255a22ac3f508a9 0x2b2c00647a7873a 0x1ec612d89ec8f5b) (w 0x24223f2c4a10f31 0x120452147f1949a 0x10b6249842c8fe7 0x200e00d80a70fc1)) (q (w 0x13be27783471605 0x32a2410c4a11739 0xec400a833d01a2 0x40425f81070766) (w 0x110429188d911d6 0xd8c25f452382a2 0x50c1c2813e909b 0x50e1ac8590827f))) (q (q (w 0xd663fa80290fcd 0xe163c880290f1d 0xd041cb873d0ae5 0x10fc223878e872f) (w 0x143628687ec888f 0x3014555834716a1 0x110e2218cc6868f 0xd542c8c26f0dc1)) (q (w 0x3a444243558b1e 0x1a8c371458f898e 0x1b8e1bc83a88d47 0x4d239ec3fb0f95) (w 0xce23fac67907f6 0x10845a64873860e 0xf9c35144218c56 0xa241f3c6010e5e)))) (q (q (q (w 0x6a414d8aa50cb2 0x18ae2a98c1317e2 0xa6c14483e7051d 0xf9e2a98bf10352) (w 0x1cbc300861904e1 0xf9c31582291392 0x6a44d185530536 0x272439786011756)) (q (w 0x154c31583e70452 0x7456342298536 0xa6c1f380ef02f6 0x226463788330aa6) (w 0x154c14d81a90452 0xc74265401d8f66 0xe8c26d417b8b6a 0xf9e00e87a28453))) (q (q (w 0x1b5a265c1030ee9 0x326c3d94619858a 0x29c3c8462b9432 0x31dc52586598f1e) (w 0x1ecc00e863d052e 0x1a8e31587d50cf2 0x29404c8c0d08bd 0x132450380c900ca)) (q (w 0x9ac01281ff099a 0x47c49889b3004e 0x19e44cb8531183e 0x2fd414b8c770a4a) (w 0x1ecc00e863d0d46 0x1f22012c62b0faa 0x1f5401280551136 0x9600e863d0c56)))))) (q (q (q (q (q (w 0x11ea013c6e90f59 0xa5c3d9406585b6 0x180c01583ee814b 0x3b41ff898f051e) (w 0x10940158ad084d7 0x340d988aa85b7 0xac1f84027804e 0xae07683ff195a)) (q (w 0x2784015813904d5 0xffc07682db004e 0x9e3ba87b3014a 0x18f401383d7000d) (w 0x326c50d402787ce 0x2fc3bc402b80aa 0x1e8c01580070273 0x1c36f87788057))) (q (q (w 0x307c3b186808367 0xac0d986df0816 0x25643ea402b8f46 0x9ae0628a188367) (w 0x2bdc0d982db8f8e 0xac3e48af70faa 0x7431e80a5004e 0x1f2a00ec0250f66)) (q (w 0x265a00ec01d004a 0x742a787cb0cfa 0x265c3d940258f66 0xae00e854f004f) (w 0x7942eb801f0019 0x9400e854f1666 0x1ecc14d8ad10056 0x742a78b9a803f)))) (q (q (q (w 0x7a052c7c90f66 0xa6c0d48a6b0c02 0x1c3d1401f8f66 0x1f2400f87750353) (w 0x7e012863d014a 0x7401586770fa9 0x12c4062840a814b 0x1ecc14b860f004a)) (q (w 0x1e3405c801d0a9e 0x9424083d71302 0x19c43eb80a5003e 0x13ea00ec01d0056) (w 0x1874357401f8482 0xae05381b2804b 0x1a6a052c6790c11 0x174c0ea899d0042))) (q (q (w 0x6ce2a584e31142 0xf520eac56310a1 0x2a820f2c3b907ee 0xb4c11a429b8102) (w 0x8d60ac847b0dae 0x1f44162801d057e 0x1a5c3ea82a11662 0x14821f3c7d70aa6)) (q (w 0x260c3e343ef8956 0x1132212c5530eea 0x2fda22fc60710b2 0x2b43ea80a7112e) (w 0x102c226447b884a 0x117c21283c30962 0x6ac52c442588f6 0x1dd222fc32301ee))))) (q (q (q (q (w 0xad4572447b9316 0x1dd215ac4a10572 0x2bf215cc42514ce 0x100433c846316e6) (w 0x138c13784fe884b 0x7a453d44c98a96 0x9cc19384c906aa 0xc9e2a584e3003a)) (q (w 0x14221aac2c7170d 0x15041208b190b3a 0x9f43d882808993 0x142663082f689f7) (w 0x2bc22e9cc3710b9 0x40c3e5407180e2 0x38457845d78eea 0x39c520407180e2))) (q (q (w 0x16dc47186548c3b 0x1a6e07b8a588c57 0x1f342a588630fa9 0x2272351c0ad07fe) (w 0x2b42a587d50546 0x29c02a87dc8dbf 0x20243c7c7eb0e5f 0x2b415c86a30dbe)) (q (w 0x98c21083388d47 0x2f6431f81ef15de 0x2a2c310866b0b6e 0x1e14271854b1682) (w 0x2b42eb86a30efa 0x1a8e65f8bb08843 0x1f34271854b1356 0xb5415c82730482)))) (q (q (q (w 0xdfc21087d7003a 0x52c0b185088dbf 0x10843eb82d51762 0x9cc27189ab0eea) (w 0x1eac2a5837f003a 0x254a284c6df0572 0x1d9c04980730406 0x243518073845a)) (q (w 0x26bc4d58a6f0076 0x1ebc40284e30a96 0xdfc1bc8509102e 0xae413985ab070e) (w 0x1f5c00e82d5015a 0x24e19987750842 0xe1e1ff84050065 0x1fac18ec31d0c39))) (q (q (w 0x2d0440483870e5e 0x175c05682b90126 0x152c4c440938eea 0x24cc0f68c40870f) (w 0xa8c5d685bd02d2 0x9cc2578a5d0faa 0x108405682b90962 0x138c0498775003a)) (q (w 0x175c3e68b410a96 0x5a61ff83868127 0x24e3e680930eea 0x20243c787750782) (w 0x1dd20f6c0ad0572 0xe1e0f6854b1312 0x1cc17b814b0105 0x15e449986e30082))))))) (q (q (q (q (q (w 0x1f54292830b1676 0x1a840048387080a 0xae4258827314ba 0x10843eb82d5015a) (w 0xcd419b8775003a 0x2d042a584e30126 0x1dd40b485d703da 0x2b43ea404183da)) (q (w 0x2084577833880e7 0x1cc45787d08107 0x22fc0aa878c8127 0x2e400e80930bae) (w 0x2e9408580828127 0x24c3eb866b02f6 0x20e15c87a300e6 0x20c3e4876300e5))) (q (q (w 0x24c02a87c88127 0x139c15c80730106 0x1d8c44b80418082 0x2b402084050faa) (w 0x20e3b187d48083 0x8d2020c0410ee9 0x1bc2049c2bf058a 0x11340208a1b00aa)) (q (w 0x3143e5854b0217 0x1f520b4c88915ae 0x26ec08241ed9326 0x1f2c062810a846b) (w 0x1a02085c88915ae 0x2d3427f86390ba2 0x1824136826f0caa 0x1642136c4e30c1e)))) (q (q (q (w 0x42c31d826d079a 0x16420b4c1690c1e 0x1bc215cc9e31592 0x10400e87cb1246) (w 0xeb41918311089a 0x5a419083bb0572 0x9b429442b99112 0xae408584e30a96)) (q (w 0x42e4448169008e 0x1f520b4c3230a59 0x3143c68425058e 0x6c43eb410b8216) (w 0x9b637887e88363 0xae63e583d70351 0xc2e020844d0a96 0xc2c13683c50f95))) (q (q (w 0x152c2268041003a 0x251c3d38b748617 0xb5434143218ce6 0x26ec19087d7066b) (w 0x29c3ea8a191866 0x10408587d10f8e 0x1362190c30b003a 0xe1e0b689dd18c6)) (q (w 0xeae1d58469128d 0xe1c1d5895709a1 0x5ee339817b092e 0x28640bd84c90fad) (w 0x5ee3e887c70f9a 0x17ec4d885390671 0xe1e3fa867916d2 0xe1c3c6814f1185))))) (w 0x904020801d0fae 0x3878fa2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,47152682302493003382161436),(3,1026874047126118425),(7,38387859344250806005465113),(12,69825632911422),(13,139102516093015),(14,16711999542),(15,563012083211083817),(17,15504023735),(18,309512213788597724866498904108),(19,140754200363062),(20,123703179010133),(21,6510272597),(24,47832446869511),(25,1139536064413335652),(26,72845898136035275568423069),(28,8301795989340784353305),(32,16711999512),(36,7305658333200229924999),(41,3837138962656239230993),(42,1139536064345866327),(43,463904850170945558),(44,594278925196855526843680432263),(49,140202833535100),(50,37783101264014815430705177),(51,69826370846779),(52,707145415577936006),(53,563003284902903825),(56,8523395679932774555780),(57,2064408),(59,5476443726140886613743508215889926),(62,981896878684758151),(65,14228095063),(67,999917329071923353),(68,113260906021007),(69,1153061708514443439),(70,572024229395554366),(72,7674566190327542120583),(73,4612194978517433638937),(77,8892262985418631422092),(78,1148557009375469775),(80,50583239319571),(81,455617248347862551842549194846),(82,1139547610493493464),(83,16979255381),(84,1139547059529613432),(85,117655865196629),(86,1024024),(88,8560329651539981819929),(91,1253501),(93,1819516375555899421),(107,10469253145),(108,2064537),(109,222105577119788),(111,3173083187703512612868),(113,77380661380305079206600861),(116,9335137995816192155860),(129,16711950489),(133,136904701575381),(138,3726656680789526421529),(139,34155475169369097972744221),(142,549711270762787296477539614862),(144,139104865656919),(145,77380661380305079072579744),(146,33852062992223840661471248),(154,9445872500154771898583),(156,117662039064600),(158,1153060609002873019),(159,932349587209011350),(161,1135037413527888044),(166,122406949154115207987126278),(169,51132995616845),(180,8781695141207319298183),(181,5963285945831363328468749115490313),(189,41377089719107598168604191858426355753),(202,1040435979809603719),(204,3837386691972967055367),(205,1143976431450398752),(207,455617247499249269109257125975),(208,1744924),(212,1026913080527470617),(215,77380144799411771899355281),(216,139646366236727),(217,9187519006129790812329),(222,10201341985),(223,279803768650400363507358105629),(224,1085494518219399313),(226,53327991848968),(231,16711606436),(232,4612194982366663966756),(233,126459139006569),(234,4612194982366664163396),(235,15369429161),(240,8322211925),(241,1139547610225058005),(242,1121517267924459716),(243,558478242718515228),(246,1134976931596001335),(249,88255422205017766615908356),(251,463926289976598566),(253,1315111021287088132),(259,138554371768461),(263,12819292332),(267,101553901355202208690978892),(268,76473450434700800018735264),(269,77078282337941882249027756),(270,508960089374457885),(271,77379554472072916932026528),(275,1153060609002873059),(276,77379554481080115515359377),(277,127005875314838),(280,12819243040),(282,648540888477409302),(284,139103052759068),(285,33853243727977340482306097),(293,8892267488468502978696),(298,77077913344508114605678737),(299,67102135280663800793243798),(302,12282208407),(303,9408852906269715611783),(307,72846562344937014544728246),(309,1745021),(310,8412724221587105693721),(314,12416393256),(315,702640708921819161),(316,38387195193890916597440534),(321,69825297104947),(333,62568405198181712555810952),(334,1121520014555553928),(335,633902377990552206066352316566),(341,572010482681225241),(343,572019282331631663),(344,30829748429675369062522886),(345,118780577708301172588511270),(346,77078356174454473648431291),(348,1026943874772566041),(349,9335083949871146320005),(352,4686036011203685031965),(356,1013423726082072711),(364,69826370822199),(365,1024084),(366,85771571437601),(368,140200551833772),(370,824256600089084054),(371,101167352111254),(377,828762948696899750),(382,46734747738117),(386,544994935452770372),(388,8523364137141049639047),(389,1121524415823872216),(390,1139543212782297220),(391,125358554259621),(397,6612337908430164117279736797970438),(398,1040450275608486041),(400,75264487757631767976796201),(402,17114587340),(403,5152356036371811867964619928051880),(405,968378385771675814),(406,140204713058535),(407,1121528813736173783),(408,224306412503116),(410,4686036006803893559351),(415,4612235519711716900941),(417,117108189134872),(419,802221719300356454291347898377),(422,9445746397715736666272),(424,77078356138419077612617814),(425,8302021207809422663822),(426,1013398437045968920),(427,217707194990636),(428,9371959417022582866041),(429,572025878663061551),(430,2535553768335208442929491600416774),(432,436899197472735261),(437,38387453479846891496267846),(439,1153045214363517085),(440,1130507972356915350),(441,8265136760400524206236),(443,4058752127208774164559),(445,7637744768020833730696),(446,972895731106570390),(448,15436669071),(449,123709488275639),(450,8301998720048258031644),(451,5152358512251890438722970971725865),(457,9335178463333262827537),(459,33853944789822183766851600),(466,72845344589573134576918664),(480,136903896260761),(482,53332152868889),(492,1139547610292166869),(493,4686035996908288835630),(496,1744920),(497,572008833883758630),(498,9408961004756541432034),(499,75264155427950332706742297),(503,1148544913069760644),(508,131956831363177),(513,136903493402807),(522,1013430327178879111),(523,72544109497576526230200526),(524,6376087637),(525,140204713058517),(529,130306960736462),(531,77078208564476386293039201),(532,1148550411231920273),(533,1148555359436914863),(534,1126023616599310493),(536,9445881502405955821775),(541,9408979020803848446135),(545,314474553005990655443782287404),(547,954848891298914397),(550,136904701575337),(552,1148554809748234455),(553,140204713124023),(554,9445746396066402181280),(555,7342659925882862485639),(557,1013431976379195590),(558,140202431127709),(559,8560329703775375007879),(560,77380144799408472895103136),(566,9408979025201223631001),(567,534855083523314634201018392686),(568,139103053660317),(570,8191327264458348839063),(573,136904768675864),(581,12483657775),(582,140204713058519),(593,9408807865323961450646),(594,140754602909886),(601,83571876528152),(603,1085494519158989007),(608,508967238012108845),(609,1139548159779528865),(610,1139536614974324909),(611,76473745654668521815842913),(613,16711950360),(618,572019278774214673),(624,9408884439714182652111),(626,17531453724441157293981700),(628,1013428127484280985),(629,140204713058524),(630,572010484829167641),(631,4132561602806427197444),(634,3837377684775725506565),(635,37480832969660160073408558),(636,131956831232041),(637,2287643987311497232388),(638,16980295765),(641,139102583955577),(646,1139537163924217958),(647,722988418703537072615662600196),(651,67103315556994605969236006),(652,4058752127208975163439),(653,5172635970095348083144870864814295),(654,36573806527539157284364295),(655,16980295892),(656,1040453574210543748),(657,436895896790343705),(661,3542202751401538994252),(690,77078356133924276428005582),(691,4685968447862754230310),(694,139096341798996),(696,77380144848943670346965168),(698,1139543212715417813),(703,9445746396616157954208),(711,77380587629366378084737121),(721,1148550411634614491),(729,1148557008704381135),(732,136904768684215),(741,563003285440167961),(743,119860794851527),(745,9445881522747592097998),(746,9445746397716005126289),(748,51682885181459),(749,4169432591651031081001),(750,1148557008301646014),(752,62126098341920),(755,68727664648261),(760,1751934893556162604),(776,9187564042126735638712),(779,68726725271643),(780,224858516963374),(783,572024230469156911),(785,391851654649405462),(786,9261301474976778084557),(789,77682892826204836049076396),(790,9408961006405741690977),(792,69827377619015),(793,9335169525961855860956),(798,15504023606),(805,1148550411634647175),(806,9261238420729274294334),(808,69827377635407),(810,9482775003198496850098),(812,1139528367697264668),(813,633902377437149884406499500192),(814,4685981958661636284457),(815,572019281995685929),(835,572024229395554336),(836,65288783413198209519075460),(837,216055242866692),(838,3394583758416938008601),(839,117658214178902),(840,247720521641435143),(841,213858904293420),(842,222652312633348),(843,1148557009912397993),(844,4685981958111746252841),(845,70126220933327874010955911),(846,4685981960860659482665),(847,122604070346814),(850,33853944789827131569438764),(851,3318031),(852,779215654804922503),(853,3252503),(854,626473221911560921773664239648),(855,3320765255823988736044),(856,3350807),(857,222105241526313),(858,1139528367697477686),(859,37480722248663321169739820),(861,3252517),(862,508966138500735024),(863,3350821),(864,140204713124060),(865,563003285574426692),(866,3252519),(867,972895727079120967),(868,4649079440771954163756),(869,77380144830940816776470673),(870,216057927548972),(871,1787960941527588882),(872,1153061709319979213),(873,12752183449),(874,222105241501740),(875,224854020571180),(878,216060075294796),(880,1121523316177797284),(883,1044961022799675556),(884,118209782145156),(885,468412297619251205),(886,1153061708514443436),(887,1139533859148005463),(889,1148557009375387838),(890,3252549),(891,3318085),(893,100616455266454),(895,140202699579596),(896,3318087),(898,222657145061452),(899,8191322743263783526545),(900,109413756493977),(901,8892375605650314879142),(902,76473450434699700372865184),(903,69822209974304),(904,104465886814358),(905,1121528813870391512),(906,1010196855121254340687550840876),(907,3318097),(909,1253404),(910,633902377437140877206640754848),(911,860257356205662311),(912,101167352037526),(913,6328060360930043518645164202552585937837982801384810601562116),(914,140204713058477),(916,125352446599209),(918,3252585),(920,77380144857964065217847501),(921,9408668240540568223894),(922,2109620692289712716710386317246500),(924,1085487370991141009),(925,3285357),(926,136903762042976),(929,72845455256526777952116878),(930,62128917037073),(932,9482775009797043257568),(933,8855464076159304409142),(934,125352446664809),(935,8855464092651978825812),(936,69822142816288),(938,563017030140936269),(939,3542202753600629358668),(940,1157564208629399648),(946,2535578529251540516355800075452460),(949,549710667369640007405794680873),(952,1148557009174143191),(964,69826370789398),(972,9445881515601102094555),(974,572017632728244265),(976,28715308972093318854197292),(978,132506655170733),(980,8486511172590022500448),(1010,9445881515601102069975),(1016,314466089934835922396606816260),(1017,4686035998007800537120),(1018,1139547610023682263),(1025,1139542655241158743),(1027,1117018059497611305),(1029,6174711827),(1040,1148538315999994006),(1041,104465954168982),(1042,69827377741886),(1043,76473118420332918764667049),(1044,67626139820100),(1045,563009333223923780),(1046,69825297276990),(1047,9408812373322977894598),(1048,631425893781112969947026628630),(1050,47832447057945),(1051,572024230469492798),(1052,1153061708313116883),(1053,126457864577158),(1054,572017629976780822),(1055,15101321420),(1056,423386197889835033),(1057,1148557009375371469),(1058,6174728277),(1059,140202162692249),(1060,10268852358),(1061,1253510),(1062,436901396831920160),(1063,1148557009912430812),(1065,495453140528439366),(1066,119305065365528),(1067,119307280253024),(1068,119305065463832),(1069,98531513050719486512644174),(1070,140754603188444),(1071,140204712927452),(1072,17114325164),(1073,1148557009912398040),(1074,4464621033075656753200),(1075,119307280056406),(1076,1148519072331612310),(1077,68726725288027),(1078,1148541614467752086),(1079,140754603188460),(1080,76774980719650129333895310),(1081,1031444175261311109),(1082,9335083949870810767524),(1083,508963385493471268),(1084,3172948079714691497988),(1085,85770296270930),(1086,4648863265240792809516),(1087,4685981960860659916848),(1088,136903762026582),(1089,1253460),(1091,7932928714643804070023),(1092,1745030),(1093,125354795573348),(1094,4686036006804967432240),(1096,105015844151461),(1097,1153060609002799309),(1098,1153060609002676381),(1103,9297843613625530097688),(1104,140754200363177),(1105,1031446924644491461),(1107,123709488152729),(1108,69825498669118),(1110,1139534415481462938),(1111,1139547611097522392),(1112,9445881507353825247385),(1114,572010484828921881),(1115,127007486173270),(1116,14967038078),(1117,1148536114761842854),(1118,62126568054816),(1119,572019278774345760),(1120,136901613240344),(1121,69822679744544),(1122,69822679760934),(1123,468429892288651341),(1124,1017933926738911410),(1125,1121518367436087428),(1127,1153061709319880926),(1128,9408979025202901713068),(1129,2140029502323630850052),(1131,1148536116573946006),(1132,53332018757661),(1133,100615448477828),(1134,3689754181594427990020),(1135,572010484829143110),(1136,139102919516317),(1138,9335097462319832735908),(1139,1475820599486753849348),(1140,4058752127206357917734),(1142,1286278),(1144,8523595835),(1145,126451958227045),(1146,7010591510958058078358),(1147,69827377856604),(1149,136903760986196),(1150,53332622934041),(1151,8855464076159572877366),(1152,1824027674583752780),(1153,77078319244940828349309135),(1154,9445818464106941382829),(1155,1139547611097506004),(1156,1783495277937418316),(1157,140204578291884),(1158,1148557008368713911),(1159,120411020517526),(1160,130300517498972),(1162,218254266122244),(1164,4685981954810124247065),(1165,572024230469492791),(1166,4686022496006420889647),(1167,131956697178221),(1170,7674638254518985392264),(1171,10133700633),(1173,68725986992210),(1175,127005875298344),(1176,12349530276),(1178,125906430910637),(1179,4685909891720541560857),(1180,37783101318059662709833774),(1181,68726725288021),(1182,14228750533),(1183,819728808319303708),(1184,68726725247027),(1185,819724958753431584),(1186,9663946777),(1188,572019281996062790),(1189,6789226075723525390368),(1190,76473782494107423305220253),(1192,136901949841558),(1194,1148555359906676919),(1195,123709890871453),(1197,122602056810528),(1198,1139532216055480524),(1199,139103053717710),(1200,4464575966839121977352),(1201,4169464113549619372064),(1204,1157563658807279743),(1205,972895731106103391),(1206,62870636653085369849487502),(1207,8560118009300698333224),(1209,4686036006805034360880),(1210,468430992873742368),(1211,140203706269883),(1212,9372080965826292457557),(1213,594278926303732231058777817224),(1214,563017031214735452),(1215,33854018585804027250196524),(1216,68725987065885),(1218,4649007398023202455628),(1219,62128917282833),(1221,136904768675993),(1222,8191322747111268819079),(1224,69827377741879),(1225,572025878663061559),(1227,140754200363191),(1228,1067415241476603952),(1229,9445818464106941358256),(1232,68725315903517),(1234,1076479072627450006),(1235,1121523865665077374),(1236,1153058408905744568),(1237,70126220951332925597876375),(1240,8523409190731657134287),(1241,16711606405),(1242,1013430327178879174),(1244,69827176046639),(1245,79167588868105),(1247,495453140528439334),(1248,999917329072046230),(1249,53332421550148),(1251,42540407589477549259031706479166587036),(1252,1144046262788087982),(1253,38387490413869084560539692),(1254,1148554809748234456),(1256,7969822193993922060423),(1257,572019281996062758),(1258,4685981958661636407358),(1259,69827377872990),(1261,77380144799408473029337248),(1263,69823804758733514997424190),(1264,7969822190145161576581),(1266,101553901355201108105232400),(1267,126451958226985),(1268,1153060609606951141),(1271,15235219620),(1273,1013430327178879126),(1274,8523224525002509566087),(1275,85772108308513),(1276,9335183005970855198870),(1279,1148519072331563158),(1280,544992186539229222),(1281,139104060407931),(1282,6494006103054195196039),(1283,116558702772359),(1284,136901949841543),(1285,75264524615086170844102863),(1286,69827377872958),(1287,138550680191030),(1288,9445881516150320775340),(1289,140204578554060),(1291,138553901416550),(1292,1278077),(1293,2064540),(1294,37783101318059662709923844),(1295,131949516365865),(1296,17114259609),(1297,2064597),(1298,1130533264211607716),(1299,1153061709319807201),(1301,63777626210742464689619076),(1302,4361173682034490242070852326752391),(1304,69825297080375),(1305,1153061709319880919),(1306,12349489285),(1307,69825296998447),(1308,9408979020803043082444),(1309,3136320334185749331972),(1311,508960089911697440),(1313,563003286044188704),(1314,77077913376038260135559344),(1315,563003285440143392),(1318,1787959290313760772),(1320,139104060407987),(1321,1130522268155822230),(1322,495452590638030889),(1323,140199410892957),(1325,9297978721614351212598),(1328,37480722248671019093557292),(1329,855785096552431751),(1332,1153061709319692478),(1334,34088551653395),(1336,1026918033095172228),(1337,572010485097603104),(1338,633902378470176563582182523036),(1339,631424986754742959875395158166),(1340,4501460462632102674469),(1342,45633893752854),(1343,38386863166017186210103340),(1344,4685941425713019543593),(1345,27112357917),(1346,1139548160516595794),(1347,3837377657284981891077),(1349,1148554809681158351),(1350,8191210140627708854417),(1351,4132476041012858945552),(1352,77077507502626044578029774),(1353,1139540462862188716),(1354,999917328870719671),(1356,3837386691973973729321),(1357,69822679752751),(1359,1035897741673111607),(1363,563003285440167968),(1364,1148557009375445175),(1366,139103321440310),(1367,563007134804648013),(1369,1148557009375387855),(1371,468430992672219143),(1372,22542136057861),(1373,1148557009375445182),(1374,4685909891717924126749),(1375,463926292258414633),(1376,17593863905285),(1377,486445391383175204),(1379,7342632904285098229892),(1380,1031444175731146949),(1382,1135029716073300092),(1383,105007051849766),(1384,968375087236694163),(1385,486445941273698372),(1386,468429892825489444),(1388,549710667369743584149977751590),(1389,571983915489803958286568579094),(1390,1040455223410622617),(1391,631425591586668718407550746814),(1392,7674741838959682355335),(1394,1148557009912316094),(1395,8191327264458348839058),(1396,1783455692431409196),(1397,77380661420845722727334094),(1398,77380661434356521609445582),(1399,140204713124045),(1400,8523395679932774531204),(1401,8892267488468502978700),(1402,1035927981732978822),(1404,4161118240),(1405,7674638256168252833927),(1408,1643868844672458756),(1410,68726255427661),(1411,999917328870793351),(1412,55531511914501),(1413,123709890928846),(1414,140754200223897),(1415,33853944789819433645621292),(1416,53332622876701),(1417,572025879736934494),(1418,136901479989398),(1419,1148554809278390456),(1421,4685981958661636341798),(1422,8892375604549394137252),(1424,1035946675980648595),(1425,572019281996005438),(1426,391835709717291015),(1427,62870636653085369849487496),(1429,1139548160047939757),(1431,572025879736918108),(1432,1148554810352263352),(1434,1085497268072390820),(1435,1153058409979617464),(1436,1148554810352246968),(1437,1121526065091354820),(1438,12282159236),(1439,972895731307823254),(1440,1121527164602982497),(1441,1286168),(1442,229400),(1443,7969961830873688367239),(1444,71335183677954199131553924),(1445,37782363340203724858834988),(1447,6509764630),(1448,1459212463857246217),(1449,1121522215793655977),(1451,76473450434700800018350225),(1452,9445881521099398504670),(1454,9445881516150522241214),(1455,1153061708313141438),(1456,1044961022799675577),(1457,70126220505421030774784055),(1459,136903762026592),(1461,116558702551124),(1462,34087612129297),(1463,1153058409979633880),(1464,69827176546359),(1467,999917878962176135),(1468,999917878962151559),(1470,1040453574143393927),(1472,9335137996365948010660),(1476,1130525566757953671),(1477,138554573168781),(1478,508960090515693600),(1479,1946361878),(1482,508967238012370985),(1483,140204713058533),(1484,69521425955105635693084806),(1487,125351909728297),(1488,1148518522240155798),(1489,1139543212245655772),(1490,1148557009912266936),(1491,1139547611097530552),(1494,1139547611097522360),(1495,139105000063069),(1498,1148550408010178705),(1499,1144046262788145329),(1500,12550865060),(1501,1085498917339480236),(1504,1153058409375604949),(1506,1085491219885859022),(1508,8302034750497363517593),(1510,131957436235919),(1514,77379554490089513927573649),(1516,1139538264443338925),(1517,1116994424628510761),(1521,1148554810352271544),(1522,125355600846953),(1527,1148554810352263394),(1529,1035953269896061033),(1533,572010485164728345),(1535,1153060609002799277),(1536,468430989786751023),(1537,544996034964398118),(1539,1035953266741813289),(1540,314470924457423677706564067334),(1542,83572547723273),(1543,3837386660635610390535),(1544,1148557009174143198),(1547,140754468692125),(1548,1139547611097137321),(1549,1126026365982359730),(1551,140754200232119),(1553,140754200232089),(1554,140754200207513),(1556,47833453633555),(1557,116561924366471),(1558,34088820334630),(1559,3959873574),(1560,1139547610023633080),(1561,47832447000584),(1564,139103322218702),(1565,51682885427219),(1567,3689731665791421562884),(1569,47832447107091),(1570,563017029335531597),(1571,1747451633954234372),(1572,131956697145449),(1574,1139548160517742749),(1575,9408852905719624155286),(1576,77380144799411770892746909),(1578,1139534415213011140),(1579,999917878961823879),(1582,633902377325937933076073472041),(1583,38386900045993434027507756),(1585,123709689569425),(1586,140204712927415),(1588,1139547611097530584),(1592,77380144848951916751347888),(1594,1153061709319626942),(1595,1139547610023649464),(1596,4058752127205888016406),(1598,100617059246230),(1599,67103352950438941372235908),(1600,4686022496006420889679),(1602,8560329705974398263431),(1604,13503521126143398363185),(1606,1148550411634647206),(1608,7932928714643804045465),(1609,7969822190145161552008),(1611,572025879736934462),(1612,1148557009375469789),(1615,9335115471763895337054),(1619,572010482681380889),(1621,391851654649405465),(1624,57181383442477),(1626,562999436679675950),(1627,25993934493259411985842180),(1628,53330475089945),(1629,161082346160172),(1630,68726725238869),(1632,1004372540053184550),(1633,572017632325853239),(1634,572025879736934455),(1638,1139547610493157502),(1640,572024229798355023),(1641,1008892084880678937),(1643,77078245372382394145046678),(1644,8523726907),(1645,119990389043703778071986194),(1647,508966138500743209),(1650,13429788191944442781740),(1651,104465886945430),(1652,3320765255823988760622),(1654,508967238012370989),(1658,970583076095590595141503926313),(1661,222109872152620),(1663,1035923583082487951),(1668,468430992672546863),(1670,508963937866612781),(1671,2751668241),(1675,508963938873499696),(1676,119860458823823),(1677,62126567923729),(1680,631418941572030871145016434838),(1683,53803323994527483543601180),(1688,9445881521099398504638),(1689,4058752127206894788649),(1696,824242854582960260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd41c385b30ba5 0x1f240bd87d50cf2 0x8a60b6822882f7 0x42c190854b02f5) (w 0xc2e22687a30616 0x1043e583c50f91 0xcd43e34321803a 0x1f543eb87d10f92)) (q (w 0x42c19080a5139a 0x1f2a190c30b003a 0x1e8c020800702f6 0x26ac1f8417b889a) (w 0x844928a1a866b 0x1b840068b8b0402 0x19540c1826509fe 0x138c1f283e90c56))) (q (q (w 0x21cc37042658646 0x2a2c4108af1030e 0x32c1328234870f 0x195c0ac8335070e) (w 0x2a2c1f287cb082e 0x5ec27183270ce6 0x9cc22680410f46 0xf5c304860f003a)) (q (w 0x5ee190830b0216 0x1e8c3e889190f95 0x1f5c11ac01d0082 0x18240bd867910c6) (w 0x1f2a0bdc44d0616 0x9963ea826d1326 0x992136c36d0ead 0x10445787130572)))) (q (q (q (w 0x2dbc33887d7089a 0x2d82132c01d02f6 0x153c307826509c6 0x29f2085c10b02f6) (w 0x2ae4469417b85aa 0xafc3a88a6d0d22 0x1cf4085426585aa 0x1341ae83c68573)) (q (w 0x25f2185c3af1866 0x3f420543218892 0xc9e15c810b0082 0x10418580390f45) (w 0xe63e48507003a 0xe4185c4fd0fa9 0xe63e382b9064e 0xae62da84a7119d))) (q (q (w 0xe60858b670071 0x5a2193c5f51189 0x5a62a9800d0356 0x77c19ac04b020d) (w 0x264c3e4435d8356 0x42c00e83f70faa 0x30643eb87c70072 0x1521c3c2a11662)) (q (w 0x11e442043ab898e 0x1f5c213862d059a 0xfdc3e483ab03da 0x10401c801d0f8e) (w 0x42c3e883870a9e 0xe40d4804083db 0x19dc150858f0353 0xe405387d1175a))))) (q (q (q (q (w 0x20d400e438783da 0xeae01c804102b2 0x2d045f785930361 0x1f5400e81a909c6) (w 0xeac3e88039070e 0x2cc22f800c8363 0x12ec50d84790182 0x1f442a7840b0362)) (q (w 0x12c402080fd02b2 0xf0c1c387d5087e 0x6c601c81ed0216 0x7402080390126) (w 0x154c4b488a08127 0x6c42df80390962 0x195c34d41ed8c5e 0x340b481ab0646))) (q (q (w 0x154c45080c10166 0x1f5c25880fd0816 0x24c440804103da 0x18bc50d80390216) (w 0xe1e0668b4e83db 0x2cec1d5c2f90795 0x24c0f681a90ac2 0x18dc2f6892a83db)) (q (w 0x23ec21f803903da 0x24e01c810b0126 0x7b62a9854b0351 0x7bc57782b50671) (w 0x8d43eb8a8b0b6e 0x6a42718b4117b2 0x6c42df80390962 0x24c3ea80a703da)))) (q (q (q (w 0xbec3f8817a8353 0x5641e583c70976 0x1a5c3eb801d0072 0x29c0f680411612) (w 0x6cc3e680930faa 0x29c3e483c30352 0x25720bdc0930faa 0x154545863f15de)) (q (w 0x12c407e86210816 0xe41f387d707ae 0x104085817b11f6 0x24c3ea87d70cd6) (w 0x1040bd88fb17f6 0x1e8a02ac0390216 0x6c4020801d1232 0xccc5db417b8072))) (q (q (w 0x19040bc835d0b1a 0x32140b485f913de 0x56405988ed0182 0x10407e840b0f1a) (w 0x191421785bf0962 0xe447d84410362 0xa84440882700aa 0x22d4085817b0aa6)) (q (w 0x7601c8041003a 0x1f5400e86c10fad 0x760498055085e 0x199a01cc2b11189) (w 0xfec33986650a36 0xde44e34041892e 0x1e6457586610666 0x24e46e83c880ab)))))) (q (q (q (q (q (w 0x3c61df80f107d9 0x3022085c14f04ed 0x64c43b4169862a 0x6a616785f082f7) (w 0x1e620d8cac907a9 0x7920d9c01d0922 0x233a0f2c95f1592 0x7b6253882f06fe)) (q (w 0x19842f286131221 0x9de2568cd6846b 0x136426d849b1615 0xe6c585871c856b) (w 0x20ea15ac461056a 0x1b44b6808f007a 0x19cc611408f8702 0xd7625586ec862b))) (q (q (w 0x4a60a48129028d 0x2a421ddc4a50671 0x12ea1e6c3370942 0xa9c13843d58866) (w 0xa9e62782e90c06 0x19fc54a85fb0c81 0xa9e20682a705da 0x135a176c2e90949)) (q (w 0x216a088c4d10222 0x20921f2c4df0b2a 0x9b630a864f04da 0x14121f3c6eb1439) (w 0xd2e2bd85e90696 0x185c15489b919d1 0x275c5068c810b92 0x199a1f4c615067e)))) (q (q (q (w 0x1812202c6690e92 0x752205c62904c6 0x32f45a586af05f6 0xee40d841d58ac6) (w 0xee423a41b187ea 0x105e1fa886d092e 0x7ea210c2bf0c31 0x7ee2b1856b1976)) (q (w 0x956248845904a9 0x2a62212c16118a1 0x3152213c27b0be6 0xc362ba80c7061a) (w 0x31541be89f31591 0x1a226c3b907ea 0x125c32d44598046 0x9fc0cc887888bf))) (q (q (w 0x109a0ccc5f50766 0xe143cd44278326 0x11a65608244870b 0x37223ac04d0399) (w 0x2314140803704b6 0x1aac0c9853d084e 0xde16a835712fe 0x1412022c04508ad)) (q (w 0x23da22bc57d0306 0x144446f44918ac2 0x11862308338894b 0xf52253c67516b9) (w 0x7b40f243d588fa 0x7bc0c181ce83cb 0x13020f6c29705ce 0xe9c2ea44ad847a))))) (q (q (q (q (w 0x189c1de842c895f 0x19d43988338885b 0x13062a485a90b46 0xca2263c3630e29) (w 0xfec20ac9b5082a 0x134431285ce8993 0x216a1f5c5fb07d6 0x193c36685eb0dfa)) (q (w 0xcdc264406780ce 0x3cc1f944c9803a 0xcf434644d9877e 0x264c0f0433d8796) (w 0x142633d864289b7 0x1b0228dc9a103c1 0x19ac3f28aed06e6 0x119c4494373803a))) (q (q (w 0x149624e8bd488cf 0x162296cc3910b9 0x16c006405982c6 0x317a29cc7a300be) (w 0x2c4c19f8cd905ae 0x18541628595192e 0x167c243836a867f 0x6b4172436b8ca2)) (q (w 0x75c3d141ad81f6 0xb96217823483af 0x1f4a243ca5b0f69 0xa43db454b803a) (w 0x2c722a7c7b90f6a 0x11ca2a9c33910e6 0x2542199c333066e 0x4a2239ca0911b6)))) (q (q (q (w 0x10bc0504129807e 0x10844dc870e8143 0x56c03583d50662 0x31143b2406b8c2a) (w 0x6060c087a28663 0x15ae3e384410f19 0x7822bac0ed18f9 0x2c9c52b458d8d86)) (q (w 0x1e8a125c24b176a 0x1514001458f96a6 0x16ae29e80028b23 0x2c8202ec05d0f45) (w 0x3861ff801d01c2 0x266a0eec1dd0f45 0x27fa118c6630462 0x239a2d9c0ed052a))) (q (q (w 0x40408380cd01a2 0x16f61b6897e8b6b 0x17bc14185cf96e2 0x174e1a086b68507) (w 0x108a0b5c16b0399 0x98451a41cd883e 0x28843bf441f8526 0x7a403c81b68847)) (q (w 0xba42558707028e 0x175e51087748bab 0x51c673807f19fd 0x42c693849f05d2) (w 0x19140a5826104e6 0x3482085c5d7029e 0x21a2085c10b04c2 0x42e130810b0526))))))) (q (q (q (q (q (q (w 0x1ea400180c50fb5 0x339c2ea87fd0fd2 0x1d841748ba112a2 0x52c130810b0f26) (w 0x175c0a7815902ae 0x175c0a7878d04ba 0x7e364801e8217 0xb1c3b745d5857e)) (q (w 0x175e63280d70faa 0x984174819511d9 0x27dc669877a832b 0x42a2ebc5d70bd3) (w 0x42e51085d7032a 0x1d7c3b480290eb9 0x98401d828c8baf 0x219a2f8c29501ca))) (q (q (w 0x206a302c4b10052 0x220c30280a9058e 0x44c14e80bf070a 0x52c16484e90be2) (w 0x2e442580e5052a 0x55438d429d8f96 0x24214ec29d0593 0x2cc1c2c00d0076)) (q (w 0x208c146820f00da 0x13a613080c1167a 0x3459e807906a5 0xe8c19c80b30182) (w 0x52c2eb84e9073a 0xa743ba81570c0e 0x30340e4439d818a 0x5bc4488203145a)))) (q (q (q (w 0x3449887a317ca 0x24d45638a951456 0x62c10782df0182 0x126405987211046) (w 0x52c130839d01f2 0x5643b041c9853a 0x56c3bd42038ea6 0x2c6c3fd415b82ae)) (q (w 0x28b45f987f904a2 0x20040068309110e 0x24d4036877502b2 0x62c166820f0182) (w 0x3e405987211046 0x80c085814b04c2 0xc2614e81c902b6 0xc35489f50f51))) (q (q (w 0x3043ed80b3001a 0x984411820f018a 0x1dd40ac87e904ba 0x7240ad82030612) (w 0x224450241c9853a 0x2cc036800d039e 0xa3410782df0182 0xc2613087fd12a2)) (q (w 0x1aa45028a71039d 0x304259893500da 0x1e0c4a8828d041e 0x52c130830902b2) (w 0x56c10181c9023e 0x1dd20adc25d053a 0x80e4a281c9853a 0x1aa44b68a7104e1))))) (q (q (q (q (w 0x318c411820f126a 0x23b4004807906a6 0x9840ad825d0406 0x53c3c1415b8296) (w 0x56c06b425d8f36 0x7220adc29d0eea 0x160428440d781ae 0xc7c1c4430988d6)) (q (w 0x23b41c58593010a 0x162c66f85c90672 0x21647082410ac2 0x1f3c29480230abd) (w 0xb3414b8293106e 0xa1630985f9050a 0x318c476806d15c1 0x272414288e10eda))) (q (q (w 0x55c0a585fb152a 0xc2424c81e90392 0xa160ad810b01ae 0x151414280851899) (w 0x12640ad82930f46 0x804153408581ae 0x1e4137803d12da 0x1b426b84d30122)) (q (w 0x2143b48c6311da 0x52c24c80c511c2 0x55c14b8293053a 0x7ac0f4846b0392) (w 0x56c14380d70612 0x21606280a8807b 0x1f1c048c0290f91 0xf4042c0850403)))) (q (q (q (w 0x35c062815b052e 0xf606b83090fa2 0x3d424c81290521 0xf413088ed010a) (w 0x35c0ad8297018a 0x31410080a8807b 0x12640d68256810b 0x98447680f5010a)) (q (w 0x56c14b814b007a 0x3041c2403d81ae 0xa44546883f00de 0x4ca042c3a704c2) (w 0x1d0c04d813b12ae 0xe9c107806d04a2 0x30459e80848137 0x502042c0b30136))) (q (q (w 0x35a04dc145050e 0x216101814b010a 0x23b209dc0c501ad 0x46c249809b00f2) (w 0xe8c2bf840c828b 0x255c0a283390452 0x2cbc3e84145852e 0x1494097809a835b)) (q (w 0x52c0a2849d0102 0x42c33f80d7053a 0x56c14b803d010a 0x7240ab875b0276) (w 0x23dc2e08a0c807b 0xe2c26b842f05e2 0xf43e540858296 0x8aa01ec1c902b2)))))) (q (q (q (q (q (w 0x26e3d1841f0dd2 0x73206bc3d708b2 0x19b4554886f18ea 0x42e39282e109d6) (w 0x119a097c3b915cd 0x1884368413b8cf6 0x1edc00d86b4828b 0x726512864082b7)) (q (w 0x73634383d514fd 0x6ca101c0e711ad 0x12a45bc41b38ce6 0x160f080048453) (w 0x782091c6750245 0x101c18a422b8fe6 0x95e00e8aea84a3 0x176a142ca4303c1))) (q (q (w 0xa5438442878a76 0xa9e00e8ade853b 0x1462184c66f144d 0x7420243158b42) (w 0xc4e189836a86a7 0x14721b5c53307c9 0xa943d1438589be 0xe262ad87a2854b)) (q (w 0x1e8a126c24d0f45 0x5e43d1424f849e 0xe762ac87a282f3 0x1e8a1d1c5570f45) (w 0x15443d143d58a9a 0x94e12987a287cb 0x1e8a124c2490f45 0x1843d14247848e)))) (q (q (q (w 0x17e02f87a280c3 0x1e8a02dc05b0f45 0xa643d1417f82fe 0xa4e14987a28533) (w 0x1e8a0d1c1a30f45 0x6ac3d141a5834a 0x5f60be87a28357 0x1e8a0d3c1a70f45)) (q (w 0x7643d142a18542 0x77e0ef87a283b3 0x6d20edc1db0f45 0x6ec0db41b58376) (w 0x6260dd8188836f 0xda0ddc1bb0ab9 0x604280440584b2 0xffc152860e881b))) (q (q (w 0x107e11081b4854b 0x492233c67d1351 0x85414141259372 0x85613e828104b2) (w 0x9f643588f71309 0xb545b882c50429 0x5f40ed42158c2a 0xa646484283849e)) (q (w 0x12760d3800c8927 0x149c29781b507c9 0x6d65ac85a90bf2 0xbae17585b706a5) (w 0x7ba254c80b0d29 0x2252259c24f0492 0x132419c44d38cda 0xfec33e834d13b6))))) (q (q (q (q (w 0x142603c81b689d3 0x14666498d410225 0xa34166860113bd 0x24bc56d80cb051e) (w 0x149602e800c8a3b 0x24bc24945198a32 0x149e62b81b68927 0x752152c39d0549)) (q (w 0x2b0c28a81710b2e 0x14ec0c984df0ac6 0x792294c2cf05a6 0xb3415341e58772) (w 0x17cc56786688a9b 0x64c6998a990b26 0x11e40c58ad88aa3 0x28e2ca80a308de))) (q (q (w 0x11be59186c713a9 0x155e5638b470019 0x156659f83111291 0x14c414b80f90145) (w 0x8840db40a38b72 0x9a40798ad10516 0x25bc57a81dc8443 0x156e127896e84d3)) (q (w 0x77e49783e503bd 0xf761ef836707b9 0x8dc35980db1859 0x341708a0887bf) (w 0x2e9a2aec17f02f2 0xe245f1455f8712 0xb5c2d08a0c8aff 0x275c68487a08b17)))) (q (q (q (w 0x137c4e5864f10a6 0xdd42b845b78c2a 0x15c663883f286eb 0xca44e0840f07e1) (w 0x7bc0bc896e8653 0x15c201dc1a30076 0x69438541a386ea 0x64c47441a587ca)) (q (w 0xae615c852c8ae3 0x604113c2271701 0x8c133452d8746 0x60428245c18af2) (w 0x97c5cc45d78746 0x241410d425f892e 0x289210dc5a9148a 0x6162c48185060e))) (q (q (w 0x116c333837f04bd 0xc1e24b83b907ea 0x16262538a130cc9 0x164c0658839189d) (w 0x31742b882810622 0x7622edc4970326 0x10c627403b8076 0x16a441c81b50a5e)) (q (w 0x10e24b8b590bf2 0x6d61d085830bc9 0x118203fc07f0a11 0x7661fa89db08aa) (w 0x11562c3817d09fd 0x27fc230c1791261 0x1462284c27501da 0x127228cc275017a)))))))) (q (q (q (q (q (q (q (w 0x42405786fb017a 0x142420480af0a32 0x29da084c6070f66 0xca2204c4ab05d2) (w 0xfc4301837f008a 0x12ac17483ed12aa 0x3e4303840f0c42 0x4243d986070d0a)) (q (w 0x42630386850a3e 0xa4c0d380fb0e41 0x1276149846081f7 0x14261fc80ab0f8d) (w 0x14663da80030f6d 0x12ac17480f9053d 0x42628487b30212 0x3214fc1f51a19))) (q (q (w 0x2e4057824d00b2 0x58c53b8861017a 0xe4c3ad88b901ce 0x1f243e886450c42) (w 0x1f1c06c83f90006 0x23c43040598f96 0x23e25583f114ee 0x29dc0b1c0f711d9)) (q (w 0x14260af84ab0c42 0x21840b1824d011d 0xe4c3ad850902be 0x23e1fc87d10c42) (w 0x172c0b1c3630d19 0x23c3ea843f1486 0x148c0ac878d147e 0xc3e887750f92)))) (q (q (q (w 0x42402c8607081e 0xd9c429405987f2 0x33b41a486b70d5e 0xb4c33485930b8e) (w 0x104c23c82cd059e 0x1f2c02c87c6811f 0x42624687c880b3 0x3f402c80730006)) (q (w 0x158417c85d680e7 0x42605381088693 0x10fc49d83490795 0x1cc0e981090faa) (w 0x51419c407380b2 0x19b455983cd0213 0x103c02c87c9028b 0xd2603980030c0e))) (q (q (w 0x12ec1b1868d0ee9 0x147e21f8a47097e 0xd7443085d10cd1 0x10342eb84570bf2) (w 0xeaa206c3a30956 0x6f428f452f887e 0xd2603983490faa 0x103228fc1d703a5)) (q (w 0x103c0a287d50a5e 0x25020a2c1d30c0e 0x8cc106827b072e 0x1c5436b82d305ee) (w 0x291c16284bf06c6 0x6f421f82bf0976 0x13f43ea851f0f66 0x1cc1a488f3028a))))) (q (q (q (q (w 0x1f2c3e380590b7e 0x159421888b080b3 0x135a039c3fd0cde 0x15943b8846b06f2) (w 0x1f520a2c4970cde 0x1bc03e407380e6 0x318c037cafb012e 0x17ec1c08c4e80fb)) (q (w 0x6f624b8a77028e 0x25c036807b03dd 0x1f9420a84cf15f6 0x1ee02d807d066e) (w 0x5840dec0f70379 0x93403d420d91da 0x83443082e311da 0x2dc039407b82c2))) (q (q (w 0x8e408a87cc80e7 0x217c184835f085e 0x4563ba84b10aca 0x1f2416681bd11d9) (w 0x1d6a0dec1610052 0x286c0de8d1b00f6 0x1f240398775022a 0x1f1c02c80290fa2)) (q (w 0x1ee64c885c80e7 0x2acc2c08c390c85 0xadc45641158cea 0x4542d8833903de) (w 0x17743b88ab30276 0x12343e141158faa 0x19d425383ba8277 0x83624687d4837b)))) (q (q (q (w 0x34643a1423380e6 0x16bc17281228473 0x109421683390736 0xb8e24b867502c2) (w 0x19d41ae824f1436 0x8cc317805900e6 0x16602c80290f92 0x1f1a039c67500f5)) (q (w 0x15f45a4405980b2 0x1ccc51a86e880f7 0x8ce1308293093a 0x1aba172c1790ab5) (w 0x12fc1b183378832 0x1af401285cc8693 0xeac2824025997a 0x49a1cbc56106bf))) (q (q (w 0x55408385b50022 0x77402382688023 0x8241a783a8808f 0x1b6036809906f6) (w 0x138445b85ff0405 0x934036409987ae 0x49e33782b880db 0x1f540eec66d1465)) (q (w 0x13845e242038b52 0x125c5ac85f90436 0x1eca104c5a30cea 0x60437342b98466) (w 0xea61308492869f 0xeae27183d5069d 0x14042b082f91055 0xeee271818109fe)))))) (q (q (q (q (q (w 0xd3e1f284e3069d 0x45a20aca35127d 0x12fc51f83630832 0x15ac3c681551622) (w 0x1f2c3e882b90172 0x17c0368a568927 0x57c1f782eb02fe 0x1d6c291878d1172)) (q (w 0x188402fc3930eea 0x1f2c3e886450a62 0xbac0f7417f8faa 0xce425083bd0816) (w 0x60422a84e111ca 0x191402f440b89c6 0x1f2c62487d10c42 0x181c207817f0816))) (q (q (w 0x1f5402c82b90926 0x2c44426811680bf 0xeea0bfca3f0882 0x247c13e43bb87aa) (w 0x172c5218a47071a 0xf5c05b877502b2 0x1641dd87d1087e 0x17e3e5805f087e)) (q (w 0x2de0d285f90855 0xec030810f18fd 0x12cc0f7817905ca 0x12ac04c8977016e) (w 0x16a41f2827501ce 0x32e4485854c8077 0x178c116824f0492 0xd8c4c28cbd0ac2)))) (q (q (q (w 0x12ec523838b08f2 0x16a432281590b96 0x1dd204cc43f07ca 0x7741eb80990076) (w 0x16402f82030b52 0xba4144403b8f96 0xac3e4405f925e 0x12201dc7cb0076)) (q (w 0xc8c0d5805b01ee 0x2de09387d48133 0x162087c0590076 0x9d456e41ab8756) (w 0x55c2f0802483bb 0x80e15f8243058a 0x80c3ad809911d9 0x1dd448f82c70f1a))) (q (q (w 0x6ac62481dd0fa2 0xec02c810f0572 0x26601d80290f92 0x27633a809d0211) (w 0x8c40a581330d1d 0x81c15b86750052 0x177c25981431a62 0xe844cd89050436)) (q (w 0x1f541a789030672 0x168c33a8209013a 0x16404c85a907ca 0x93414d403b8076) (w 0xee01d87c680b3 0x26606a81570201 0x51c1b8807f0111 0x1fe07c84090946))))) (q (q (q (q (w 0xfc42fd83110aa1 0x2694194408987da 0x17ec30180450cd2 0x1fa04ec3ed07e2) (w 0x8940db407f85d2 0x11602286690522 0x1592084c223036d 0x1722087c66f08be)) (q (w 0x164c39b8b9519ca 0xec2c887c88267 0xf4076894a8287 0x9043d98261052a) (w 0x10640bf41ab8076 0x6ac38d81551622 0x6a4099866883bb 0x90417b82c3059a))) (q (q (w 0x7760ee87ca8267 0x1e3465c82cd0a11 0xe4c12087750eb6 0xec0ee85450c42) (w 0x16ec10583368407 0x17242b086410666 0xaf416686690b26 0x12fc16182f706c6)) (q (w 0x11040aa8b11043a 0x15141208203023e 0x15da101c6210076 0xb2c4ba86e50e76) (w 0x17241a081fd03ce 0xaa4334859310ca 0x9042a282f7059a 0x12ac10187ca840f)))) (q (q (q (w 0x15dc58089c28407 0x17241c681fd14c2 0x2b3433341fd90ca 0x28fc16681fd0b26) (w 0x56465c8ab909ce 0x1e144088685000e 0x181c12082030ffe 0xec2a283d70c8a)) (q (w 0x96c61f41fd83ba 0x14402680ff04fe 0x261207fc19312c2 0x10bc25d82038832) (w 0x164c2e485610c82 0xb343568353071a 0xf5c3228a3f05ee 0xec2a2824103fa))) (q (q (w 0x103c1f742238c42 0x181c11185e90182 0x1f2c25581fd03ba 0xa9c0f8890a8447) (w 0xaa456682eb03ce 0x56465c85e1059a 0x1f0c29186450482 0x1ffc1eb81fd08b2)) (q (w 0xec0ee82230f0a 0x4c0fd802483bb 0x15c40bd89610b32 0x7ee2a282c50482) (w 0x24ec1e585c507cd 0x1eca0fec545087e 0x15a41014223807a 0x2e5466f84b906da))))))) (q (q (q (q (q (q (w 0xec40fe4231887e 0x1914118838d1256 0x77401d854507ae 0x7ee15f81fa83bb) (w 0x9040fd852901fd 0x7760ee87ca81ff 0x36c01286350951 0x178417b82c5057e)) (q (w 0x151455c86910482 0x189c4d8833883f7 0x49c08741fd8bf6 0x125c0448a16821f) (w 0x2262a283fd01ce 0x224118c0bd00e1 0xec0d5810f0172 0x5940ee83fd092e))) (q (q (w 0x27bc373408983ba 0x125c03f87b2821f 0x1eca0d5c03b03ba 0x286a0cac1ab032a) (w 0x7740d58243824e 0x2243ba4195832a 0x64c28b80fe8357 0x125c3ea81fb0f9e)) (q (w 0x51401d8545032a 0x1f3a07fc1ab03ba 0x19bc2ee82cd0bb6 0x6540a2ca1b0a8a) (w 0x3fe07f803b03ba 0x25b205bc1dd016e 0x218413881ff83fe 0x1e462781470c06)))) (q (q (q (w 0x23b407b84970646 0x55c3ad842d18c6 0x3fc0ee80b703f6 0x654139808917b6) (w 0x2de0d586070076 0x90a0cac2631191 0x2de0ee80ff016e 0xb342ee83550f09)) (q (w 0x3fe0a5824105ee 0x6ae0b68c0d020d 0x286a0fdc14b01fe 0x19140fd8145155a) (w 0xec0ee8089016e 0x286c0a581aa828b 0x2dc07f8145024e 0x1f4401d81dd0112))) (q (q (w 0x1fea05bc1430113 0x2dc3f780290056 0x103c04e40898112 0x22604487c6813b) (w 0x422032c15900c9 0x14461940b7807e 0x30a468b831881ff 0x64c0c884e51876)) (q (w 0x36c38082cf0482 0xc434a4109858a 0x36c0848c430396 0x151412080ff058a) (w 0x35416280ff09f6 0x3fe01e82f68063 0x1f52084c3030791 0x2aec044412786a2))))) (q (q (q (q (w 0x51637987d48287 0x57413b82ed0671 0x188433684d301ca 0x1edc3ea87790f22) (w 0x29d427540e5828a 0x1f5408f866d0286 0x3960f0808901ca 0x2240038b970fa9)) (q (w 0x1ffa08fc03b03c2 0x39408f87e9091a 0x3960f082cd0112 0x1dfa08fc1850019) (w 0x1ca20a1c53d0da6 0x50e01d81430046 0x1c5410986bf0a1d 0xb14523836310fa))) (q (q (w 0x2ae45538a4309ce 0x57615f800702b2 0x270c65e801309dd 0x84c4c281c70396) (w 0x291c25d887d06c6 0x1ecc01e84bf058a 0x2242df8645057e 0x3941eb843f0076)) (q (w 0x82c09481b6830b 0x21f425580f91176 0x116416282bf142e 0x14f43d982610286) (w 0xb3432283d7030a 0x4a6072803b0c5e 0xc0ae8a210ef1 0x1ecc04485bf0c8a)))) (q (q (q (w 0x28843be41438076 0x115a0aec4230046 0x82c52b858d05f2 0x301c3f68a1710fa) (w 0x14f429880890c8a 0xac22c41858076 0x14f42a1815d030a 0x1ecc16282bf0286)) (q (w 0xec072862f0252 0x1fe401187f681cb 0x1f2a094c53d0a86 0x3b438840e581ca) (w 0xb340a280888287 0x5760d48c46828b 0x291c25d84c7097d 0xb4c16786d705e2))) (q (q (w 0x6461628185887e 0x2242df80e5028a 0x7dc27a87228353 0x295455f84df1402) (w 0xd2425d41ab8326 0x10fc16982cf05e2 0x6a416281dd955e 0x6420d4c0e5028a)) (q (w 0x5140d481918a86 0x39401d80890b7e 0x1b3467a815c828b 0x4c0fc82d3059e) (w 0x14f44b08193038e 0x16fc32281e1024e 0x39401d82cd0112 0x7740c24127828a)))))) (q (q (q (q (q (w 0x16fc0728127058a 0x16fc09381910112 0x1f2c072803b0112 0xb342ee87d481cb) (w 0x18c3db412781ca 0x18e0728029024e 0x10bc08884291819 0x1afc39f85730c6e)) (q (w 0x5bc009827102ee 0x21f410981c70396 0xec2df8645057e 0xcec30985fd00c6) (w 0x199431383390742 0xb342538675092e 0x285a088c08901ca 0x84c6018127884a))) (q (q (w 0x44431782bf10fa 0x189c2c985a90672 0x191424b86650cce 0x22407284a70cea) (w 0x1a3a088c063059a 0xb3424f81bd084a 0x39404486750052 0x1e52031c0630222)) (q (w 0x9c40c1830f006a 0x10bc26883fd17b6 0x16fc3038b0f0c6e 0x49a01ac3a10676) (w 0x9cc163803514aa 0x184c31383390faa 0x19942c985a90bfa 0x177424b8a110cce)))) (q (q (q (w 0xec04484a70cea 0xb3416782d30f92 0xd6072802900c6 0x22401d820913cd) (w 0x2842031c7c90a62 0x7c43e48675092e 0x3940148063006a 0x107a01ac089059a)) (q (w 0x2d12072cc8d0c96 0xd417b8cb902aa 0x3fc09d41118f96 0xc3e480350112) (w 0x125c33a8588824f 0x2f6c44882708277 0xff42fe8629046a 0x48c4ed8661085e))) (q (q (w 0x10b419c839b0b5e 0xf45078c510276 0x19d430382f70296 0x125c317803b0112) (w 0x49e01a8111024e 0xd409380ff0a9d 0x222093c1110962 0x1e5a08ac111022a)) (q (w 0x199c09d85a918a2 0x7f209dc4970cea 0xce20a2c497069a 0x6d4102804306ea) (w 0x9c4448818903d2 0x5141fe8bdb146a 0x3945ac85fd0c52 0x125c33a85a90b46))))) (q (q (q (q (w 0x454163813b0f9e 0x22433a86070bb6 0x49c17b814b04e6 0x2ac01a803b0222) (w 0x25046228b0e806b 0xd401480628087 0x291c4f240358222 0xafc36a871705ea)) (q (w 0x12ac04e4063887e 0x834044409d81f2 0x8bc11f80628157 0x50c04e40e5846e) (w 0x3943dc82e90c0e 0x2242df803b0156 0x42c3ea409d806a 0x8bc11b80630112))) (q (q (w 0x27428c87e9047e 0x2242df803b0006 0x18e01d89e7006a 0x22204ec3870d29) (w 0x664159410b972e 0x1c2d284f50e82 0x1fac55f8a5509be 0x1fb43ea81930216)) (q (w 0x8bc11b87cb0156 0xd404485bf0c8a 0x2ae001803b00c6 0x2242df80e50069) (w 0x964021410b8076 0x9645a585ef0bea 0x15c4213827b06d2 0x8dc600819305de)))) (q (q (q (w 0x10c58281aa8087 0x2ac08587f91802 0xd404485bf0c8a 0x2042021c03b00c6) (w 0x301c3e580e5172e 0x16fc01d80430a7a 0x1f52021c0350112 0x3940218089065a)) (q (w 0xec01a80890b7e 0x1cc044403b8f96 0x1e32021c7d50076 0x22401a822d05c6) (w 0x10c163803b0086 0xd63e3803b0122 0x23c25f403b908e 0x10740084043897a))) (q (q (w 0xe3408b84350976 0x3143c6821d0086 0x18841c981590c5e 0x1f32008c7d1006a) (w 0x21841a28b2b060a 0x164c2cb8669130a 0x104c31985610b8e 0x181c25e84bf085e)) (q (w 0x1f4431083d70c8a 0xce420881168087 0xd4062837f0f1a 0xf3c26240638fa2) (w 0x18c33488611656 0x1f3426e818110ea 0xe3c2e188530a26 0xfcc1888043071a))))))))) (q (q (q (q (q (q (q (q (w 0x32e408080cb07da 0x1f3c3ba81590022 0xd431083b90fa2 0xec30386850f66) (w 0x463e584ab07f2 0xde4430824d12d9 0x2bac33286610102 0xdfc49389c08087)) (q (w 0x56401a8aed119e 0xd2031c6451172 0x443ba80631446 0x1b2008c7cb0076) (w 0x4201dc86102f2 0x2acc51c40118466 0x1f5401a80639086 0xe8c0ed406d8022))) (q (q (w 0x31401a40898302 0x246163808f8f1a 0x3044511406d80da 0xfd412f845b06fe) (w 0x4601a83b90022 0xee4055cb7d1111 0x4601a801101cb 0x1b603680e50069)) (q (w 0x822072c137060d 0x21b40ec80e507ca 0xd4008806d0cea 0x1e3427381328023) (w 0x1dd4062800702b2 0x18c50f87d1108e 0xf5c3d987d50c42 0x21f2031c011006a)))) (q (q (q (w 0xa1c10382a90586 0x13743e782411972 0x243406b803d0fa2 0x1f543ba86211552) (w 0x19140318273010e 0x24400880350772 0x12ac01a84170f96 0xafc03581248023)) (q (w 0xe9468c809680c7 0x94c1d2873902be 0x21e00887d680db 0x2e32048c119027d) (w 0x57c03640978906 0x35e108897e80db 0x182a072c38918d1 0x83c47a410b873a))) (q (q (w 0x45600e87ce8223 0x29208cc55518d1 0x13245e240a58376 0x10c41f58256824b) (w 0x19cc0d9849709a2 0x740058220824f 0x1fe255807e8017 0x49e1fd801d024d)) (q (w 0x49c2688a0b0249 0x4961fd8673092e 0x58421282190671 0x1a2093c67b0932) (w 0x1a60b6837b00fa 0x48c33a84250671 0x227c3bb407d82c2 0x4ce4bc87e68247))))) (q (q (q (q (w 0x4de24784950361 0x2a5430180b70521 0x2de07c81470702 0x29a4437858710c1) (w 0xf3433581e48277 0x255c0b0845e827f 0x118c09b88ca828b 0x87c4534147818e)) (q (w 0xffc33c815d82ca 0x241c3ea41858992 0xffc33e815c8323 0x117403e41998782) (w 0x19d4071407d88ca 0x6a614c851c81c7 0x15f40dc8c2b0a09 0x5f61d1828302fa))) (q (q (w 0x38a03dc34b00f5 0x20c3e440e3893e 0x6c645a87b28357 0x1f543e38c310f95) (w 0x143440841b583c2 0xfd406185208373 0x1ba422640c38932 0x238409341bd818e)) (q (w 0x204c00887ec824f 0x1edc00887c483b3 0x1fa4008880083b7 0x7961d1822683bb) (w 0x1f0a0f4c6ef0ffd 0x126405b41f182b6 0x4040178106816f 0xbbc4cc8c9e83f7)))) (q (q (q (w 0x4440c41fd8ca6 0xb5c2b342058fde 0x63e29e85a1031e 0x19c32985eb06ed) (w 0x1f22033c2d516e2 0x6c0d542078ada 0x1ecc0de87cc8413 0xd43eb41bd8f8e)) (q (w 0x83604387c88417 0x1e32108c0350fcd 0x30e3e487c70186 0x84e2f3856f15a5) (w 0x1eca03ec49f00f9 0x86c5ac421981c6 0x4d609a815c8437 0x13041cd849b0435))) (q (q (w 0x20b4252415d8cea 0x9b210dc3e30ca6 0x1f5210ec449086e 0x7ba10fc3c3040e) (w 0xe7c3a1820f0122 0x6c3ea40818102 0x88623c876a8123 0x3092113c6771619)) (q (w 0x32c23742338cee 0x8d62ca82d50f12 0x1e32121c0fb1111 0x8343e580c50556) (w 0x8d43e742498036 0x2d409b812e846b 0x1f54124846307ea 0x90c3d9412f87c2)))))) (q (q (q (q (q (w 0x4de3ea8503025e 0xee41e988a316ed 0x92605a80c7001a 0x344af83d10451) (w 0x27e2126c0b5018e 0x724320818304de 0x15e407c8249049a 0x7263ea812f0f66)) (q (w 0x1a741c784ad0d6d 0x90466c8b950ea2 0x7243e88595007a 0x1ecc3e589e70f9e) (w 0x4bc10681bd0c7a 0x1f5400d83c309ce 0x163a097c21f026e 0xfdc07241378542))) (q (q (w 0x4da0dec7d30fa2 0x72609787d307ee 0x1f4a09fc01d027d 0x28c4a1412f825e) (w 0x743eb87d10f9e 0x5641fb8119027e 0x28c0a387ca8147 0x7243ea83e1025e)) (q (w 0x4660d887ca8147 0x28c3e483e103ae 0x4fe3ea812f07b2 0x19dc2aa89970231) (w 0x67c3e8414787b2 0x743d9829709f2 0x743e788b50902 0x4fc0a383d90f96)))) (q (q (q (w 0x4bc05187c907c2 0x2e5c3eb40a38faa 0xa841ce8ccc827f 0x257c2c2884e828f) (w 0xb345728c75064a 0x1e340a8866b117a 0x4fc3eb87d1018a 0xf643e5413f828e)) (q (w 0xa84085413f827e 0xf84051813e8217 0x13fa051c12f0faa 0x32e2097c56113de) (w 0xb54162808d00c6 0x9ac05140638c2a 0x1f45c7878c811b 0xafc2e7899080fb))) (q (q (w 0x1f3a051c6150ea2 0xd04352413f8cbe 0x54649c8cde828f 0x1f3c02bc0d500ad) (w 0x2824006419f803a 0x984174886901de 0xb3423940ef852e 0x2ebc1af41b185ee)) (q (w 0x7262bc8b810bf2 0x48c10fc39711ed 0xd43c381c90faa 0x23413a87830eee) (w 0x2e02124c3a30302 0x9361d1818113de 0x1b9c2ff895b07e5 0x25bc023825305ba))))) (q (q (q (q (w 0xd3c223805d01d6 0x23405c83a30302 0x340308268808f 0x2bc1a7804700c3) (w 0x11e1d18181011a 0x1e1c091812f11ed 0xe8c0c0808d008e 0x1f24124824d0faa)) (q (w 0x48e01a87d2808f 0x5fa023c08d008e 0x4be3e8878d02aa 0x1f1c3d982d51152) (w 0x2e43e9820d011a 0x2092023c775008e 0xda0bfc2d50442 0x1e742c582c519a2))) (q (q (w 0x1f5410682bf0c2a 0x124201bc7cf0b7e 0x164c0518267096a 0x18544c88b71058a) (w 0x83428385bf011a 0x1daa01bc7d5006e 0x28e16a81931982 0x1c0a110c08d0f8d)) (q (w 0x2adc18b80dd0d62 0xa042cf850b04b6 0x64c3ce8a81118a 0x3764f3820d05aa) (w 0x2cd43e78579166a 0x3743e742498af2 0x17042d68a9281bb 0x9240c180dd01d2)))) (q (q (q (w 0x1ecc04680370af2 0x4ba01bc0470fa6 0x22a411080478172 0x8343ba803705aa) (w 0x6aa01bc7d30f66 0x3761eb808d1326 0x1ed40ad84871089 0x3761eb808d01ba)) (q (w 0xd406e802b0fcd 0xde3e98037011a 0x30bc0c583350111 0x7d4291806303ce) (w 0x564461822d1536 0x722031c2210b7e 0x58a044c3a30302 0x4cc2e58a43148e))) (q (q (w 0x8840318089103e 0x18e0ac808d006a 0x2343da8089090d 0x87c04487c281bb) (w 0x18c3da81db01ba 0xe8c0c08037011a 0xd445a87e680c7 0x211449b81328113)) (q (w 0x22601a8089014e 0x2243da84ed0f89 0x1a1c6444089806a 0xf7c15682d90326) (w 0x1d1c0ac88c30d66 0x374046820a81bb 0x5643488ab9013a 0x23404480630b7e))))))) (q (q (q (q (q (q (w 0x28ec049412f806e 0x184c20a8687005a 0x10f42bc864114a2 0x139c21784870882) (w 0xb604687b514e6 0x12ec25f84830679 0x76c55c802d0127 0x18c5ed812f0f6a)) (q (w 0xdc04480fd02b2 0x1654122402d811a 0x1b6c083819d009e 0x242448086c5122a) (w 0x79c51882d9185e 0x24c0fa843f087a 0x29b42918a9b01a2 0x56416a88c30202))) (q (q (w 0x88401a87d7009f 0x90406e4063811a 0x169a044c1591186 0xa7c0fc836502f6) (w 0x90465c80db095a 0x22440c85e10a8a 0x1a4455c809d0e8e 0x564046803500c6)) (q (w 0xb601b802d0f66 0x12ec25f847d028d 0x24441af40378d0e 0x92a031c6150302) (w 0xb14132408982be 0xb43e9409382b2 0x2765cb881a805b 0x344473801511b1)))) (q (q (q (w 0x5645c78107019a 0x2ce426d87d6802b 0x15544c587c90442 0x1dd43d9802d0546) (w 0x2340c840cd8fa2 0x18c3eb40db805a 0x1554150857f087e 0x26ec08340638442)) (q (w 0x1f241c5835d0d96 0x1f5c1e286710b96 0x18c04981590aaa 0xb406680db0442) (w 0x43a031c7d10f66 0xa943ba4093811a 0xb5445e81e10f92 0x336016822100c6))) (q (q (w 0x1dd4151846d0fad 0x1f540f087c9019a 0x24a066c221005a 0xb40c082a1073a) (w 0xb2405680cc8127 0x8a45c48256815b 0x2b43ba40cd8956 0x5640cd40ad8f66)) (q (w 0x1f54335813a81b7 0xb43e3830b01b6 0x18c056808d0126 0x12fc1c68202805b) (w 0x10fc1e28a43147e 0x1f1c0168159117e 0x23405680630126 0x101c308402d8f66))))) (q (q (q (q (w 0x24e13a824c80c7 0x24c3bd867b0a59 0x24e3ea87d1005a 0x19ec056c3fd0269) (w 0x7843e487cb01b7 0x1dd43ea802d0442 0x28c0c2881481bb 0x1fec3c087ef07fa)) (q (w 0x1f54016809301ba 0x2002049c22103c2 0x7843e48b97015a 0x1e1a056c02d0eb2) (w 0xb4056877b00e6 0x1ce04982210faa 0x1e0440c82511029 0x24c03987fb040a))) (q (q (w 0x1ce110802d03c2 0x1744b78bb90965 0x141c13a80af00c2 0x1763ba83a30302) (w 0x1f2a030c67d0215 0x28c1064093805a 0x6643e983fd07ae 0x23141628404815b)) (q (w 0xd643ce85a10b3e 0x3760c980350052 0x215c3e982a30c21 0x2b404680dd005a) (w 0x884039805d0126 0x18e151806280bb 0xb142fa82590661 0x2a04462858b0c62)))) (q (q (q (w 0x1ce29e86150326 0x1763e8805d0ee9 0x3a42c98a030c9d 0x2b604685790b82) (w 0x1f5206ec1950915 0x2eec13340e981b6 0x1dfa085c08d0f4a 0x1f2409e810b01d2)) (q (w 0x1f540f085790cf6 0xafc16285bc81d3 0x285a085c825141a 0x154a087c62f0172) (w 0x12644878521030e 0x12dc2a483fd01ce 0x17404980e9021e 0x24c01487c90442))) (q (q (w 0x18c3e9410f8442 0x1aba031c10f0126 0xafc19c844901ba 0x15ec1b688f7197a) (w 0x99c16289910ac2 0x23416a8a0d0b26 0x37625b87a509c6 0x57401487870ef2)) (q (w 0x1dfc00e85490f06 0x17411080e900c6 0xaec03840638126 0x138c073849913e6) (w 0xff4038c31d07fa 0x1e0404980290fde 0x203400e88150442 0x8c2074c06300ba)))))) (q (q (q (q (q (w 0x3a43ea899108f2 0xa410287ef07fa 0x20343c0801d102a 0x88402e809300c6) (w 0x14ac0a983c680bb 0x1f5433d81e480c7 0xce2074c0930302 0x2cd40f7857b032a)) (q (w 0x138c3d284b7034a 0x1f1c10e821e821f 0x4be16a802d011a 0xf5c0c083a301d2) (w 0xd2c010817c8267 0x1034045824f00f6 0xe8c0c0808d06ba 0x21c40e8675092e))) (q (q (w 0x24c19785070266 0x604087880e8043 0x76427186e680f7 0x3a4010807b025e) (w 0xf5c04681810746 0x1f1a010c093065e 0xf8c46285f500c6 0xb4046879d0b3e)) (q (w 0x18e0c982d507ae 0xb543e780ad0fa9 0x27440e406380c6 0xf5c031820d00f7) (w 0x1cc3e74063865e 0x23427387c701ba 0x1f4c049802100c6 0x1f4c0438093065e)))) (q (q (q (w 0x802010c093065e 0x84031c093011a 0x1cc03087d280e7 0x15c3e440618126) (w 0x743e782d500ba 0x8403980610fa6 0x1860458a5680bb 0x1094030893d08ad)) (q (w 0x146c3c6849f011a 0x1f243eb808d0f8e 0x1743e985550cfa 0x86049802100e6) (w 0x1f4202ec3fb026d 0x180c5be40218042 0x1eca039c27111da 0xc9c1e440218042))) (q (q (w 0xeb44b5882c8117 0x2b61508c76813b 0x2c6c256819700cd 0x376010859505aa) (w 0x122439382fd0d15 0x186c28983670eae 0x2c8c06885eb0bda 0x165441e864f14da)) (q (w 0xfe41eb80dc81a3 0x3763e780210b7e 0x1f4a074c07910e1 0x176049805d01ba) (w 0x17427183d50dcd 0x1f4a02ec08d0302 0x24c06ec7750206 0x17409f80208207))))) (q (q (q (q (w 0x1dd44338070821f 0x1c604983d7005a 0x504438812d0129 0x23b4631807901ee) (w 0x43a04ac49911c2 0x1e32038c7d500e2 0x53c3ea875b012a 0x191426a82f70296)) (q (w 0x8412082d50126 0x30a038c05d00e2 0xf5c01687cf0a56 0xb1c0428cdf0ad2) (w 0x20944b9847905ee 0x16fc30385450cfe 0xb5431780930c8a 0x185402e891b0482))) (q (q (w 0x43a02ec02100e2 0x18c02ec05d0a96 0x7454f40638fa6 0x84110830b00c6) (w 0x8443f1405d80ba 0x1f4c02e820c80c7 0xd4014880080e3 0x18c01680710fa6)) (q (w 0x24a016c08d00ba 0xb41ce82a1134e 0x47c23b407180ba 0x334078886100aa) (w 0x1743eb40558612 0x19cc1fd814480bb 0x740468055024a 0x16fc0d9867307f6)))) (q (q (q (w 0x10424b81250042 0x174016809308a2 0xb430381028083 0x2d7c2c98c7880ab) (w 0x1f2406a8057059a 0x19cc2df84f90326 0x1c400e804100aa 0xb4049805d0042)) (q (w 0x86016801d0f9e 0x3407b80e900dd 0x14e44708c630182 0xb60b384990166) (w 0x75c010c0210f65 0x24c40c181108083 0x12b42e940558aea 0x1d4466c88650d3a))) (q (q (w 0x14ec120803d09ce 0x15e2ca80410042 0x1dd4010829500a9 0x42202ac02101f2) (w 0x12a434a843d0766 0x1340f9405d8dee 0x1acc1ab805d0d76 0x88402084e7046e)) (q (w 0x7e402e8cfa80df 0x1bc0e581c7009a 0xb34168832b0316 0x2ae43a8826109ce) (w 0x14f4010803d0442 0x1934542405d8082 0x1742bc8221013a 0x3f4046840f0fa2)))))))) (q (q (q (q (q (q (w 0x1f54010805501f2 0x8401187cf0f96 0x17604380558fa6 0x15402e807b1029) (w 0x17ec266837c80ab 0x2e8c4f480b71872 0x68a02ec2f7059a 0x27a461c85fb0736)) (q (w 0x8b42bc867b1746 0x3e402e802101f2 0x10401e87d50cf6 0x1543e880210046) (w 0x8c02b87ce80ab 0x17602a87d30042 0x24d42d9406f810e 0x2532038c021052a))) (q (q (w 0x2406480210256 0x89426c8149036e 0x1fc4aa8045179a 0x3e417488bb0956) (w 0x1040118261011a 0x188402a85bf0042 0x206c02e881d00e2 0xdc47b400980de)) (q (w 0x1e4a01bc615087e 0xb1c01b877b0172 0xf411082c509ce 0x29cc3bd40458042) (w 0x9416689390286 0x9042a280ff12e6 0x1d4415f82c5008a 0x104010803d0442)))) (q (q (q (w 0xecc2248108804b 0x303c022c6950952 0x8c27387f90252 0x290a02ac0410042) (w 0x5dc02a8a471202 0x1aec37a80251572 0xafc3a883570daa 0x88401e84e7058a)) (q (w 0x2f22012c0410042 0x98405e8295158e 0x2bc166869f0042 0x943ba80210286) (w 0x1162738044804b 0x303c23a82ef0215 0x5dc37a86d5008a 0x139c55c83570d76))) (q (q (w 0x943a882bf058a 0x104010803d0442 0x84020802313ce 0x151423a804480ab) (w 0x1bd40bb80550482 0x2ae41ab86d50d76 0x9416282bf0ea2 0x84110803d09ce)) (q (w 0x2600480870082 0x1f4a012c2c70f35 0xb7c0f640098012 0x83a022c02112a2) (w 0x3e44a88021126a 0x260108009052e 0x8c40985ab1039 0x23403180410042))))) (q (q (q (q (w 0x2600487c880ab 0x8c3bf85ab0f05 0x9202ec0410042 0x1f2c01480258172) (w 0x840f0803d0456 0x1bc510805480df 0x24010822100ba 0xb1401b812880bb)) (q (w 0x8401e84e70006 0x2411081e10082 0xdc27687fc806f 0xde004822100ba) (w 0x2401b80290fa5 0x48c02a40378442 0xde0468009006e 0x2cdc33e822b0f95))) (q (q (w 0x8401b8297007a 0x1563e880090442 0x2cf428d80c10f3d 0xa5c0048b39008a) (w 0x1541108021006e 0x20644d980ee80bb 0x8401b805500ba 0x14ec19f8056806f)) (q (w 0x1f8c0318041006e 0x84011808d0fbe 0x16443e940238012 0x240118041006e) (w 0x1144d98b3c8013 0x1b2004c0210012 0x1e402d81410236 0x1f1a010c15f01ee)))) (q (q (q (w 0x243e6402387c2 0x293436c8468806f 0xaf408083570d26 0x1064618a9b03ea) (w 0x56400380c50f1a 0x1f1c01187b30012 0x28d400640458f96 0x1c1214055816a)) (q (w 0x1f1c02bc00907c2 0x69c02a4045808a 0x98424e820f051e 0x1143e440558526) (w 0x8f403340458f96 0x3c2f08cb90b2a 0x1c2df82d51892 0xf843d9800902b2))) (q (q (w 0x1f2c3e387d3008a 0x3c02b87ca801f 0x1f7c12083a880af 0x16fc3a78b1b05ee) (w 0x62c0a182cd007a 0x98414a80ed051a 0x2c6c3ef405b8012 0xa34166818b125e)) (q (w 0x1c14980f90516 0x1f6c3a7805b0eee 0x1142df80570fc6 0x116004800f04c2) (w 0x15e0638b3d00a9 0x1f643f48139000e 0x3e004800f008a 0xbdc24188c70475)))))) (q (q (q (q (q (w 0x55415e8b11097e 0x22a41e1878d0ad6 0x3c05c803705aa 0x20a2022c7b30eea) (w 0x35c11d864f05f6 0x12fc16182bd0906 0x554588853505ee 0x22a438d80370882)) (q (w 0x1dd4007804505aa 0x11a022c7cb0f66 0x11416a88a90b7e 0x1f2c3d98775001e) (w 0x1c02787b2808b 0x3c02287cb0012 0xac417f808a808b 0x79a023c2bd0d2a))) (q (q (w 0x1143e9404f83ea 0x193c4e58546808b 0x172c1c889090e5a 0x22a430a82c5057e) (w 0x13a02ec8fd05aa 0x23c45888825146e 0x3e414582cd05ee 0x1dd2027c03d04c2)) (q (w 0x1dba033c0fb1096 0x13e0278b11052a 0x7ac08683bd0239 0x6241f883f3007e) (w 0x2f414e8931001a 0x2414a8721015e 0x13c23c8775007f 0x13e03380f91686)))) (q (q (q (w 0x83a033c0fb11d9 0xa4c07c828b093a 0x3c130804f000e 0xf22007c009008a) (w 0x4041d9809f14f2 0x72c0e3804d122a 0x3e00787ca808b 0x70c177801909e5)) (q (w 0x66478824109ee 0x7f460183990635 0xa440c580450c8e 0x1c1400c82f7059a) (w 0x1d421784390896 0x1a9c38087170952 0x98447886d506ae 0xb1c16187511572))) (q (q (w 0x32c0fd81071a1e 0x1f2200cc03d0202 0xe2423d400f801e 0x1ecc4c887d4809b) (w 0x2abc357404f80ce 0x84476406d862a 0xb14036805d0eb6 0x1f543e7843f057e)) (q (w 0x11e42df8607003a 0x11f424188fb006e 0xa84307804d009e 0x19c3d9800f0712) (w 0x1e32010ca1b0f92 0x10fc0d6404d9302 0x18343ea803711f6 0x191401086810542))))) (q (q (q (w 0x2222010c7cb001e 0x6f43e7855901ee 0xdc1fb8607003a 0x13e010800f0f92) (w 0x25c36e86fd06d5 0xb540ac88a9087a 0x21c418f897a80bb 0x3dc0af80790092)) (q (w 0x14e402e84bb08f2 0x1d140ac87c70eb6 0x14cc2ca85670316 0x2e43ba82d50fa2) (w 0xdc03380b311da 0x1f242af8645009e 0x1ecc00782a10042 0x743e787c900ce))) (q (q (w 0x3ac2374049801e 0xdc16a88490a66 0x3c3e480e107fe 0x1274107814280bb) (w 0x1f443ba805d0f66 0x843e482a10abe 0x3c00e87cf001e 0xb543a2801480bb)) (q (w 0x127407c8b14802b 0x1f1c3c680150f66 0x174150855f0fa2 0x3c01087c9009e) (w 0xac7cb0092 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,5755942663878540451868),(3,1026874047126118425),(4,229),(5,9187446923794593243177),(7,136354475270230),(8,17114521721),(10,123153825841192),(12,23112035331364117025006894912917560129813517410329),(13,139102516093015),(14,2040039),(15,2555893129225812748660907943755817),(17,688152),(18,136349710524536),(19,140754200363062),(20,123703179010133),(21,6510272597),(22,628950012817067012099333562408),(24,37783396483977589761056793),(25,1139536064413335652),(26,17114497145),(27,100),(28,2576118576963230112882884507664390),(29,5172608727856926215956153263783976),(30,1499169),(31,67103315912808118288039977),(32,38387527091156959122137113),(33,42540468498608802787249108673230938152),(34,540388671507006688306054769475784622153732),(35,4516073783094552702994499648581210275231973382),(38,85770296369246),(41,3837138962656239230993),(42,117110270509096),(43,14295687208),(44,62568294459168825069862952),(45,532378296713350545100675883092),(47,9408879910273146044456),(48,9445881516150320627869),(49,136353669955668),(50,4612194978517433524249),(51,118209782194216),(52,557138911773334887366260826248),(53,572025878662987793),(57,8523395679380938457245),(59,5476443726140886613743508215889926),(62,9408924968811420131350),(64,596749667599010394845494821009),(65,14228095063),(66,633893310382394418246206496801),(68,9408924959461814182024),(71,17113751580),(72,117106310848599),(76,47832447000593),(77,127008022913064),(80,121501739311123),(81,65289926931165350583525417),(82,626472924366146538419389136937),(83,16979255381),(84,1139547059529613432),(85,1040453574143418578),(86,1139547610023649320),(88,8560329651539981819929),(93,1819516375555899421),(104,21103786602893413674482235455205466137),(108,2064537),(109,1139543211977138329),(110,15100477464),(111,3173083187703512612868),(113,1148550411231617181),(114,1139547611097399336),(125,118209782013992),(133,4686036006255144189998),(138,2039910),(139,34155475169369097972744221),(140,1008906380612657177),(144,139104865656919),(145,17114792148),(147,9335137992517053243549),(161,118210252169369),(166,122406949154115207987126278),(168,2535581006340729383180014910292009),(180,21103786600412696970192212868498522151),(181,727940178934492593807220351012),(188,11611185192),(191,534855081420124576277575688233),(196,1026915284114505769),(199,572023680042131497),(207,9186870395963489722393),(208,1744924),(211,100616522227752),(212,69822218280196380820168744),(215,77380144799411771899355281),(216,1121496921387958304),(217,1148554810285105371),(218,1121497470607294551),(219,1035923583015108649),(220,1035945570361876582),(221,1080992019110461481),(223,279803768650400363507358105629),(224,1085494518219399313),(226,53327991848968),(230,2576175541549400078886664677982240),(231,16711606436),(232,4612194982366663966756),(233,126459139006569),(234,2535581006341135234067634657280044),(237,819724409534857270),(238,1008875593884500054),(239,72846303856306410151280680),(240,8322211925),(241,1139547610225058005),(243,558478242718515228),(244,1008874494372872279),(248,963870384137904182),(251,463926289976598566),(253,2147688455),(255,62870525936592130573213838),(259,139102583201876),(260,1139528361791397975),(262,8456708182),(263,12819292332),(265,4612235514763444789325),(266,4686036006255144132630),(267,101553901355202208690978892),(268,1148550411231404086),(269,38387195238944507204976695),(273,442401),(275,1139547611097391257),(277,572010484829167648),(280,1040453574210543769),(281,1139547611097374873),(282,69521204589624766529077303),(284,596752993067486653897050923153),(289,118211795673128),(291,97318524297256),(298,9408924968811823866001),(302,1116978479696379937),(309,1745021),(314,12416393256),(316,38387195193890916597440534),(322,436900846740611104),(329,12416639016),(334,13356163225),(336,16711622696),(343,572019282331631663),(346,77380661380305078804193440),(352,4686036011203685031965),(365,1024084),(368,140200551833772),(371,101167352111254),(377,828762948696899750),(389,14362312789),(390,1139543211977138389),(393,572025879065714767),(400,4612235519711112765517),(405,968378385771675814),(415,4686036006805034557527),(417,117108189134872),(419,802221719300356454291347898377),(427,217707194990636),(429,572025878663061551),(432,436899197472735261),(439,1153045214363517085),(441,5172640921855542077620071496843420),(449,123709488275639),(450,4464575992126815543303),(452,136905372803112),(466,72845344589573134576918664),(482,53332152868889),(493,4686035996908288835630),(494,47834259382294),(496,1744920),(498,132506789404712),(500,4686036006805437251688),(513,136903493402807),(523,140202833797333),(525,140204713058517),(528,27448549422),(530,9445818456959444689053),(541,9408979020803848446135),(545,314474553005990655443782287404),(553,140204713124023),(558,140202431127709),(560,101167352094760),(563,1121528813467639992),(566,9408979025201223631001),(568,139103053660317),(590,12282339368),(596,1824008432324231172),(599,9445818456959444811921),(609,1139548159779528865),(613,16711950360),(618,572019278774214673),(621,572010484829167671),(628,9187564039927511048352),(634,3837377684775725506565),(641,139102583955577),(653,5839167517),(654,69822255308792517060386856),(658,689131016531509288),(659,69521425955105633276846121),(661,3542202751401538994252),(668,80274080735272),(683,534855084593230303423527796868),(686,9408960974515474677800),(687,1139547611097137192),(698,118209782341785),(703,1148554810351878184),(709,69827377815599),(731,2576175536109455283082613892792364),(732,136904768684215),(746,311998673001197845295252471849),(748,51682885181459),(752,62126098341920),(755,68727664648261),(779,68726725271643),(783,572024230469156911),(785,391851654649405462),(812,1139528367697264668),(814,4685981958661636284457),(835,572024229395554336),(836,65288783413198209519075460),(839,117658214178902),(841,213858904293420),(842,222652312633348),(844,4685981958111746252841),(851,3318031),(855,3320765255823988736044),(866,3252519),(871,1787960941527588882),(874,222105241501740),(875,224854020571180),(884,118209782145156),(891,3318085),(895,140202699579596),(902,76473450434699700372865184),(907,3318097),(911,860257356205662311),(912,101167352037526),(922,2109620692289712716710386317246500),(924,1085487370991141009),(933,8855464076159304409142),(934,125352446664809),(936,69822142816288),(938,563017030140936269),(1025,1139542655241158743),(1027,1117018059497611305),(1042,69827377741886),(1048,631425893781112969947026628630),(1052,1153061708313116883),(1054,572017629976780822),(1058,6174728277),(1066,119305065365528),(1068,119305065463832),(1070,140754603188444),(1085,85770296270930),(1087,4685981960860659916848),(1089,1253460),(1092,1745030),(1093,125354795573348),(1094,4686036006804967432240),(1098,1153060609002676381),(1116,14967038078),(1120,136901613240344),(1121,69822679744544),(1122,69822679760934),(1128,9408979025202901713068),(1136,139102919516317),(1142,1286278),(1147,69827377856604),(1150,53332622934041),(1151,8855464076159572877366),(1162,218254266122244),(1166,4686022496006420889647),(1167,131956697178221),(1175,127005875298344),(1176,12349530276),(1188,572019281996062790),(1195,123709890871453),(1201,4169464113549619372064),(1209,4686036006805034360880),(1210,468430992873742368),(1219,62128917282833),(1221,136904768675993),(1222,8191322747111268819079),(1224,69827377741879),(1225,572025878663061559),(1227,140754200363191),(1247,495453140528439334),(1256,7969822193993922060423),(1257,572019281996062758),(1259,69827377872990),(1264,7969822190145161576581),(1276,9335183005970855198870),(1283,116558702772359),(1284,136901949841543),(1286,69827377872958),(1291,138553901416550),(1292,1278077),(1293,2064540),(1297,2064597),(1306,12349489285),(1318,1787959290313760772),(1321,1130522268155822230),(1322,495452590638030889),(1329,855785096552431751),(1334,34088551653395),(1345,27112357917),(1347,3837377657284981891077),(1351,4132476041012858945552),(1372,22542136057861),(1374,4685909891717924126749),(1377,486445391383175204),(1384,968375087236694163),(1386,468429892825489444),(1396,1783455692431409196),(1399,140204713124045),(1401,8892267488468502978700),(1404,4161118240),(1410,68726255427661),(1411,999917328870793351),(1414,140754200223897),(1419,1148554809278390456),(1421,4685981958661636341798),(1426,391835709717291015),(1431,572025879736918108),(1438,12282159236),(1445,37782363340203724858834988),(1448,1459212463857246217),(1451,76473450434700800018350225),(1457,70126220505421030774784055),(1461,116558702551124),(1462,34087612129297),(1479,1946361878),(1487,125351909728297),(1490,1148557009912266936),(1498,1148550408010178705),(1504,1153058409375604949),(1508,8302034750497363517593),(1517,1116994424628510761),(1533,572010485164728345),(1535,1153060609002799277),(1547,140754468692125),(1549,1126026365982359730),(1551,140754200232119),(1556,47833453633555),(1560,1139547610023633080),(1564,139103322218702),(1572,131956697145449),(1583,38386900045993434027507756),(1585,123709689569425),(1600,4686022496006420889679),(1611,572025879736934462),(1619,572010482681380889),(1621,391851654649405465),(1624,57181383442477),(1626,562999436679675950),(1627,25993934493259411985842180),(1633,572017632325853239),(1634,572025879736934455),(1645,119990389043703778071986194),(1661,222109872152620),(1671,2751668241),(1677,62126567923729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfdc13080c70aad 0xfb406582808043 0x89c06c40498326 0x543e880070eea) (w 0x6da027c009001e 0x3e439082e7140e 0x13e02787ca80bb 0x243be86990efd)) (q (w 0x5400e80b900db 0x2c6a037c04f001e 0x282439082cd0316 0x14dc06088ed0dd2) (w 0x2e43be877f0ee6 0x3c00e806f1182 0x1c004804f002a 0x262a037c009002a))) (q (q (w 0x7403680718376 0x1c2036c0090b7e 0x13c2df8071803a 0x1d6004800f002a) (w 0x1dcc005802100b9 0x2304037801d00ea 0x3c00a804f00da 0x1f2c0048015000e)) (q (w 0x3e090800b8f92 0x2c24082d50435 0x864c9800a802b 0x1f7c16a83e516c5) (w 0x1f5400a800f0016 0x2052007c00b03c2 0x2c3ea800f1006 0xf5c104400f8042)))) (q (q (q (w 0x2fc3f140158faa 0x2c0f080150f06 0x110c38b8216809f 0x167c658875519f6) (w 0x137c41289d705a2 0xdc30a84810a6a 0x120414287de80bb 0x1ecc240803d0352)) (q (w 0x17602e8775017e 0x1e0c05f822b0fc5 0x13c02e87c1007a 0x298a027c00f0016) (w 0x196202ec293034e 0x25d402e88ed157a 0x127429a8159041e 0xf5c04887d50066))) (q (q (w 0x14740dc40338012 0xf5c0f882930066 0x15405440338902 0x31c59e800b07ae) (w 0x1f0400583d70152 0x13c00780331036 0x10cc547400f8016 0x1a1c5fd84bd00d6)) (q (w 0x2c24081590eaa 0x3e007804f0c2a 0x1f44303885501c9 0xf5c007830b0faa) (w 0x9cc08c40338016 0xce019804f8016 0x156150855f0fa9 0x1efa02ec49d05e5))))) (q (q (q (q (w 0x3c019805500ae 0x1f542af87e08067 0x2c1eb830b0066 0x84007c00f0542) (w 0x1204062804c8043 0x13600780338016 0x12043d9803d0975 0x13400587c7087e)) (q (w 0x1f52007c00f0042 0x2c041800b0242 0xd6c16281cc8043 0x88c24086150eaa) (w 0x84026c00b1326 0x1f4411987748043 0x73a02ac0210faa 0x31c1e88bff0312))) (q (q (w 0x2433b87b3183e 0x15402787d50fa2 0x3e0198021001e 0x136c3d9803d0455) (w 0x3e007800b0f8e 0x56465389631985 0xce007800b0902 0xf82027c0c50f35)) (q (w 0x15c3d940338066 0x31c0d840558066 0x56402a82410f66 0x84007803307c2) (w 0x3c041800a801f 0x1cd2005c7cb009a 0x5cc54385f7076a 0xc62007c6950d9e)))) (q (q (q (w 0x33c1db8c2907ba 0x36c0054021964a 0x1060a780408067 0x2a026c5350425) (w 0x278429240558706 0x59407380af0226 0x2c02bc3fd04ea 0x8c2036c77500d7)) (q (w 0x28c06d880d0932 0x49a037c00b07fa 0x30e45ab407588d6 0x1dd203dc1670382) (w 0x1f243ea806d00de 0x2f4261868880df 0xa7401f872114a6 0x2e40768295015e))) (q (q (w 0x2c1fe80330f7e 0x1f24037806d0eea 0x1ac3e440338faa 0x4c0178cb6807f) (w 0x6340e581c7118a 0x5fc0858215045e 0xdc2a1803305aa 0x11e428385268027)) (q (w 0xa3416688250216 0xa543a881430aea 0xff4130803d01da 0xff400987b30016) (w 0x4e01f80330016 0xcc00980b90d1d 0x37400540138eea 0x1dda009c013005f)))))) (q (q (q (q (q (w 0x112422780338686 0x1e3201fc56f11ee 0x2c02087d500ea 0xc343ea40418026) (w 0x2934574406b8016 0x13d4462828103ee 0xb5426f8193031e 0x8fc461406d8a86)) (q (w 0x126403d406f82ae 0x1f3c03787d50eb6 0x10403587c700da 0x10601b80130016) (w 0x2c2588b050a55 0xdc506882506da 0x10602082db05aa 0x2b444fc892f1835))) (q (q (w 0x28d400683bf01e6 0x98414980fb093a 0xc343da406b8012 0x1f5403587b280db) (w 0xe0c3e3406f8082 0x1b63ea806d00eb 0x1d6c06f80a1095d 0x2ae4687810103f6)) (q (w 0x1b43d9803d0932 0x2c03787d50cf6 0x2daa036c0410026 0x19c3c6406f80ce) (w 0x10403682c70f66 0x16dc21b84a880f7 0x1eca03fcb05070a 0x11203ac00b00ea)))) (q (q (q (w 0xb34195818b05de 0x1b541ab807f0216 0xf415f87511572 0x1ec03a87b304c2) (w 0x10401b8013058a 0x74a036c06d0c2a 0x1b42a187b30136 0x10600480370082)) (q (w 0x19ec2358c170e19 0x10602087c880db 0xbdc025822d03bd 0xa34065803d020a) (w 0xa4c4978289059a 0x1043e8407584c2 0xee424c80aa8083 0x1f5405687d280f7))) (q (q (w 0x59c687875a80ff 0x1fc24c87d309d2 0x1f2400580410026 0x10602087d28027) (w 0x126427481611431 0x1f24009800b0082 0xa444140138fa2 0x10600987750016)) (q (w 0xf94058407f8fa6 0xa0465585110372 0x7c406a82d5107a 0x9e410a408787ae) (w 0x22e00980d505aa 0x4c043808d8f66 0xd1a049c07f0526 0x24c437b810702de))))) (q (q (q (q (w 0xa429a803d1506 0x14d401e89750016 0x1b204ac0370026 0x5843ea867b112a) (w 0x1d40dc8095000a 0x4c00583d7010e 0xed42ec8cda800b 0xc4c3578c5f06ae)) (q (w 0x22c26f804d0b16 0x4c15f8615058a 0x23403a87cf006e 0x1f4c03f8093000a) (w 0xa042888a0c800b 0x4c16a80d50c46 0x13e163804e80db 0x3a03ac0150025))) (q (q (w 0x1341898c5f0bb2 0x185401b854309be 0x3e36a83570026 0x1c0c0108ab91229) (w 0x8659286d706ae 0x2c943a882bf001e 0x22c00982c5007a 0x1d4020808b0f66)) (q (w 0x782002c7d3000a 0x34c0a6400f904a 0x7841628cfb0202 0x132c00540418026) (w 0x12c40da404d800a 0x1f3a03fc2a100eb 0x265c00e87b300da 0x1fc026867d0712)))) (q (q (q (w 0x1b60058013000a 0x4c036819f0009 0x1363d9804d05aa 0x181c00584b110b1) (w 0x3d4579808080ff 0xdbc47681310672 0x58421283a7035e 0x2db423c878d0eb6)) (q (w 0xf4020800f058e 0x19f460f807f00da 0xa5c23387c703c2 0x4c02680050016) (w 0x3e32e80058fa2 0x201c00782310f9d 0x126400283fd00ae 0x1f243ba80090016))) (q (q (w 0x130c4e840138f66 0xa740068bc914a6 0x3b40578721017a 0x1f2414a800b07fa) (w 0x1e52020c7750026 0xb142ce859b03aa 0x312450682c7057e 0x2e4166802500b6)) (q (w 0x142df80bf0286 0x166c65a40258012 0xfa43bb84370b3a 0x14fc01f805511ee) (w 0x943be87830ac6 0x4c02087d50f92 0x285a009c009000a 0x6ec02b4025801e))))))) (q (q (q (q (q (q (w 0x7400285bf1316 0x2400580130f92 0xfd411a40138eea 0x1f3a01fc0050016) (w 0x12c401f87c701a2 0x4c00282d50016 0x10603d800a807f 0x7ec2f08af9008d)) (q (w 0xb43c6814f0176 0xb5400586450eb6 0x1043e3800509aa 0x29b43ea803f0a0e) (w 0x4c01b853f05aa 0x7fa016c7b3000a 0x34631818900f2 0x2cc06088e100e6))) (q (q (w 0x2c3ad878d0932 0x52c0a787cf0012 0x3c3ea8d1b05ee 0x14120880705aa) (w 0x4c07e802d17b6 0x363e987b30012 0x1cac244891f0c2d 0x28342ce859b0842)) (q (w 0x2c25882d5104a 0x2400680050b7e 0x3140ea87b4801f 0x1e2c2ce82bf058a) (w 0x23fc16083e91902 0x142df87bb0e96 0x3400780090c2a 0x1ac3ea400d8fa6)))) (q (q (q (w 0x1143248018801f 0x1ae40bb87d50f8e 0x7e40f3869306ae 0x62c0e581c700a2) (w 0xb3416883830656 0x201c120875105ee 0x1400584b1001e 0x3401e82610026)) (q (w 0x1e52007c7d30012 0x4e00482c700ce 0x32041578b4b00dd 0xb140098563165e) (w 0x14121874d057e 0x240078615001a 0x7540d087c68027 0xb1c15f8751006e))) (q (q (w 0x201c1208973058a 0x3401e80050026 0x363e98009001e 0x16fc3ea80a50159) (w 0x2c1fd801d000a 0x325c002400f8012 0x743e7801385aa 0x663d9800d001e)) (q (w 0x6ec00780671431 0x741fd80190b72 0x142df800b001a 0x5d2006c7c90012) (w 0x32007c6930d72 0x401c4015802a 0x2b54278800f0be6 0xb142ce8c5f0bce))))) (q (q (q (q (w 0x23dc5068825057e 0x185400685630a7e 0xb5400a8005198a 0x542007c0090f9a) (w 0x121417b82bf010a 0x20944b9859d08f2 0x3c2a28241141a 0x19fc006800b05aa)) (q (w 0x5431780050b7e 0x3e3d986450c0e 0xa43ee80c51115 0x2400a800d0016) (w 0x400b80768033 0x17341ca830116a2 0x1c64353882505de 0x108436a83db0df2))) (q (q (w 0xa425881d115aa 0x247416282bf0016 0x3400a85630c2a 0x24c2000c0050a7e) (w 0x23dc640800102de 0xa4c00c85630a7e 0xf400a8615000a 0xa540194001801e)) (q (w 0x1b140b5816f1262 0x1d4419f83570042 0x90416282c7057e 0x9cc01e80010a8a) (w 0x2c0148005001e 0x1f4a000c015001a 0x1f4a007c0010542 0x4005800f1862)))) (q (q (q (w 0x56000802e801f 0x285a00bc0010fa5 0x325a00cc7d50026 0x274c446894902d2) (w 0x7406280190f7a 0x1400787d5002e 0x2f6a007c037001a 0x66004800b03c6)) (q (w 0x3143e0825d1185 0x2c00080191862 0x3f4002800f0482 0x3140124015802a) (w 0x6600e80050a82 0x7400c887f0f79 0x543ea80370ac6 0x13c00780050482))) (q (q (w 0x600080150faa 0xf6a007c0830019 0xb5430a80050c3e 0x1f7c190800d1322) (w 0x7400280370026 0x5c00787b30c2a 0x1d400540018002 0x400b8297001a)) (q (w 0x62c38f82888017 0x9842ca8533137e 0x140008017052e 0x1f3c00487cd0016) (w 0x834000c017003a 0x832005c091000b 0x4005806303c2 0x143e9400b8fa6)))))) (q (q (q (q (q (w 0xc0628062801b 0x400680370a6a 0xe3e9800b1432 0xb82005c0010fad) (w 0x22240d3828908c2 0xd2006c29304c2 0x3e3ba800b017e 0x3545c7808f0015)) (q (w 0x1f4c3d9800f000a 0xd840df84bc800b 0x45a007c44502b2 0xd84222800f08fe) (w 0x3401a400f82b2 0x172006c0011026 0x984001800d125e 0x203a006c0050526))) (q (q (w 0xa4c006881d00be 0x4001800504c2 0x1f2423680d88007 0x1600182a10016) (w 0x220c00280a701b1 0xf4442e40058eea 0xa843ea8ba50cd6 0x7ba006c0030016)) (q (w 0x343e34013848e 0x2c1a006c7c704d6 0x5e437f82710c06 0x234457788ed08e2) (w 0x1884150857f0c7e 0x5600480030cd6 0x15fc00a88b906e5 0xf0c15087d70faa)))) (q (q (q (w 0xc006830b0962 0x15fc3e840158002 0xc00bc2a10016 0xec4c688ec8033) (w 0x22e4059815f0a72 0x10fc25889870eb6 0x2c2bf800d002a 0x400c80030542)) (q (w 0x6442287c88033 0x286400a800d087e 0x1640094015802a 0x255c29c80690c52) (w 0x318c26b80b30086 0x1e343ad8161093e 0x6cc3e4851b0132 0x1f5c3e58b170ce6))) (q (q (w 0x1400682a1003a 0xc00a80170b7e 0x1572002c7b30002 0x1400181cf0166) (w 0xc00584531436 0xf140034003800a 0x14a002c0090006 0x100a006c003047e)) (q (w 0x81c511401385d2 0x1ce200ac00b0022 0x57c5da8089074a 0x1c06a81c4802f) (w 0x5a00cc0090006 0x640258a1b08ba 0x64c006875b0836 0x8c3e685370f66))))) (q (q (q (q (w 0x543e981150f96 0x2400187d10016 0x2c00a87d30026 0x83406a807c8027) (w 0xad200ac0010f66 0x343ad40178cea 0x14dc0c9801702ce 0x543e98401022a)) (q (w 0x2c3e887cd0046 0x2400187b30026 0x1f540718a18802b 0x4c3e880150876) (w 0x2f02009c7c70016 0x2400e86730376 0xc40f440158006 0x4001800503ba))) (q (q (w 0x7c403281da800b 0xc00880050f72 0x3c47e40058002 0x314418878d08f2) (w 0x1f3c00380d50faa 0x3e0048003003a 0x460048b9f0005 0xc004800703b9)) (q (w 0x7c3fb40178002 0xaa41398065058a 0x5c01e824105ee 0x1f5400480010006) (w 0x4c00280170036 0x1eca002c00b0046 0x1f4c3ea800f08a6 0x2c01180130f96)))) (q (q (q (w 0x140a002c26b000a 0x543ea87d3082e 0x4c00085bf0fae 0x175417b400f800a) (w 0xc43d982c5007a 0x1f3400a87d3041a 0x16fc002800f0fae 0x401180130482)) (q (w 0x163e380090006 0x48c005400f8786 0x5c40ea400f801e 0x14542cc85971586) (w 0x442b184df0326 0x4615f80050006 0xc3e580070ee9 0x19c458680078012))) (q (q (w 0x4e005800f07ae 0xc0098071001d 0xb3402440138012 0x5600186671072) (w 0x1e1eb8013000d 0x125c00a859314a9 0xdc08a87b30006 0xfec3398b17052e)) (q (w 0x1e007800b000e 0x1c3e4802b0f95 0x1c3e44013800a 0x1842128238802b) (w 0x5b41d38255093e 0x146c006878d0eb6 0x181c33e87d701ba 0xdc29b81930026)))))))) (q (q (w 0x4002800f002a 0x4418540018006 0x1f440028037000e 0x3c00e87cf0002) (w 0x21ec00982190003 0xebc003830b0016 0x9a002c005002a 0x140dd800b0ce6)) (w 0x4009800f003a 0x90006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h32 h36 h44 h58 h59 h64 h74 h79 h100 h122 h123 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1106 85),Z2261,(R u121 Z2943 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,(R Z3314 u96 96)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),(R Z2591 u122 122),Z3649⟩,⟨(R u90 Z924 90),(R u101 Z1997 101),Z2794,Z3936⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨(R u1 Z421 1),(R u90 Z1435 90),Z2420,Z3357⟩,⟨(R u30 Z681 30),Z1810,Z2632,Z3747⟩,⟨Z967,Z2051,Z2824,Z4018⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1200 32),Z2342,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u90 (R u74 Z502 74) 90),(R u30 Z1510 30),Z2462,Z3498⟩,⟨(R u79 Z772 79),(R u37 Z1908 37),Z2660,Z3820⟩,⟨Z995,(R Z2112 u97 97),Z2862,Z4062⟩⟩,⟨⟨Z181,(R u121 (R u90 Z1265 90) 121),Z2366,(R Z3258 u123 123)⟩,⟨Z542,Z1592,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3598⟩,⟨(R u79 Z807 79),(R u37 Z1959 37),Z2753,Z3909⟩,⟨Z1041,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1128 u94 94),(R Z2270 u100 100),(R (R Z3099 u122 122) u123 123)⟩,⟨(R Z349 u69 69),(R Z1389 u123 123),(R Z2404 u15 15),Z3318⟩,⟨(R u74 Z592 74),Z1758,Z2604,Z3665⟩,⟨(R Z932 u81 81),Z2009,Z2798,Z3943⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R u85 Z1170 85),(R u101 Z2320 101),(R u121 Z3144 121)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u30 (R u21 Z1449 21) 30),(R u79 Z2426 79),Z3424⟩,⟨(R u74 Z698 74),(R (R Z1814 u97 97) u100 100),(R Z2642 u123 123),Z3756⟩,⟨Z971,(R Z2058 u100 100),Z2837,Z4025⟩⟩,⟨⟨Z139,Z1215,Z2346,Z3227⟩,⟨(R u74 Z507 74),(R u30 Z1520 30),Z2472,Z3505⟩,⟨(R u79 Z776 79),(R u37 Z1913 37),Z2674,Z3825⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z284,(R u121 Z1277 121),Z2370,(R Z3263 u123 123)⟩,⟨Z546,(R u79 Z1598 79),Z2544,Z3604⟩,⟨Z814,(R u37 Z1970 37),Z2767,Z3915⟩,⟨(R u85 Z1060 85),Z2211,Z2911,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),Z2276,(R Z3104 u122 122)⟩,⟨Z401,(R Z1393 u123 123),Z2411,Z3322⟩,⟨Z610,Z1765,Z2613,Z3689⟩,⟨Z944,Z2026,(R Z2804 u117 117),Z3951⟩⟩,⟨⟨(R u1 Z91 1),Z1188,Z2330,Z3166⟩,⟨(R u74 Z489 74),(R u21 Z1461 21),Z2435,Z3430⟩,⟨(R u74 Z715 74),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2647,Z3773⟩,⟨Z981,(R u57 Z2070 57),Z2841,Z4033⟩⟩,⟨⟨Z155,Z1224,Z2353,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z520,(R u32 Z1557 32),Z2482,Z3521⟩,⟨Z790,(R u101 Z1935 101),Z2680,Z3871⟩,⟨Z1020,(R u74 Z2156 74),Z2887,(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z293,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2375,Z3295⟩,⟨(R u79 Z551 79),(R u32 (R u30 Z1609 30) 32),(R (R Z2562 u58 58) u178 178),Z3632⟩,⟨Z896,(R u37 Z1974 37),Z2771,Z3922⟩,⟨Z1076,(R Z2221 u123 123),(R u57 Z2926 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4164,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R u37 Z2287 37),(R u57 Z3112 57)⟩,⟨Z405,Z1428,(R u79 Z2415 79),Z3327⟩,⟨(R u79 Z647 79),(R (R Z1788 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3696⟩,⟨Z956,(R Z2037 u36 36),Z2813,Z3957⟩⟩,⟨⟨(R u1 Z104 1),Z1194,Z2336,Z3186⟩,⟨(R u90 (R u74 Z497 74) 90),(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u79 Z760 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2652,Z3811⟩,⟨(R Z988 u81 81),(R u121 Z2093 121),Z2851,Z4056⟩⟩,⟨⟨Z172,(R u57 Z1248 57),Z2359,Z3246⟩,⟨Z532,Z1566,Z2486,Z3545⟩,⟨(R u32 Z796 32),(R u101 Z1939 101),Z2688,Z3902⟩,⟨Z1037,Z2188,Z2896,Z4114⟩⟩,⟨⟨(R u79 Z331 79),Z1358,Z2382,Z3302⟩,⟨(R u79 Z557 79),Z1712,Z2579,Z3641⟩,⟨(R u90 Z920 90),(R u101 Z1987 101),Z2790,Z3930⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2253,(R u121 Z2939 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),Z2262,(R u121 Z2944 121)⟩,⟨(R u79 Z343 79),Z1369,Z2390,(R Z3315 u96 96)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u36 36),(R Z2592 u122 122),Z3651⟩,⟨(R u90 Z927 90),(R u101 Z1998 101),Z2795,Z3937⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u85 Z1167 85),(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨(R (R Z429 u10 10) u137 137),(R u90 Z1436 90),(R u79 Z2421 79),Z3359⟩,⟨(R u30 Z687 30),Z1811,Z2636,Z3749⟩,⟨Z968,Z2052,(R Z2829 u53 53),(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1202 32),Z2343,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u74 Z503 74),(R u32 (R u30 Z1514 30) 32),Z2465,Z3500⟩,⟨(R u79 Z773 79),(R u37 Z1909 37),Z2662,Z3821⟩,⟨Z1001,Z2117,Z2869,Z4063⟩⟩,⟨⟨Z184,(R u121 (R u90 Z1268 90) 121),Z2367,(R Z3259 u123 123)⟩,⟨(R u79 Z543 79),(R u79 Z1595 79),(R u121 Z2516 121),Z3599⟩,⟨(R u79 Z808 79),(R u37 Z1960 37),Z2764,Z3910⟩,⟨(R u21 Z1044 21),Z2198,Z2908,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R Z2271 u100 100),(R (R Z3100 u122 122) u123 123)⟩,⟨Z370,(R Z1390 u123 123),(R Z2406 u15 15),Z3319⟩,⟨(R u74 Z594 74),(R (R Z1760 u97 97) u100 100),Z2606,Z3666⟩,⟨Z936,Z2011,Z2799,Z3945⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1171 85),(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨(R u65 Z450 65),(R u30 (R u21 Z1452 21) 30),(R u79 Z2427 79),Z3425⟩,⟨Z701,(R u37 Z1873 37),(R Z2644 u123 123),Z3757⟩,⟨Z972,(R Z2060 u100 100),Z2838,Z4026⟩⟩,⟨⟨Z141,Z1218,Z2347,Z3231⟩,⟨Z512,(R u30 (R Z1525 u26 26) 30),Z2473,Z3506⟩,⟨Z777,(R u101 Z1932 101),Z2675,Z3854⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z285,(R u90 Z1316 90),Z2371,Z3291⟩,⟨Z547,(R u79 Z1599 79),Z2547,Z3608⟩,⟨Z816,(R u37 Z1971 37),Z2768,Z3916⟩,⟨(R u85 Z1062 85),(R Z2217 u123 123),(R u57 Z2923 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R u37 Z2278 37),Z3105⟩,⟨Z402,(R u90 Z1422 90),(R u79 Z2412 79),Z3323⟩,⟨Z616,Z1782,(R (R Z2615 u59 59) u179 179),Z3690⟩,⟨Z945,Z2031,Z2806,Z3952⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1190 32),Z2332,(R u30 Z3168 30)⟩,⟨(R u90 (R u74 Z491 74) 90),(R u21 Z1462 21),Z2437,Z3446⟩,⟨(R Z721 u94 94),(R u101 Z1889 101),Z2648,Z3774⟩,⟨Z982,(R u57 Z2074 57),Z2842,(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨Z158,Z1227,Z2354,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z521,(R u32 Z1558 32),Z2483,Z3522⟩,⟨(R u32 Z791 32),(R u101 Z1936 101),Z2682,Z3895⟩,⟨Z1024,(R u74 Z2158 74),Z2888,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R Z298 u69 69),Z1341,Z2377,Z3296⟩,⟨Z554,(R u32 Z1614 32),(R (R Z2563 u58 58) u178 178),Z3633⟩,⟨Z899,(R Z1983 u167 167),(R Z2776 u53 53),Z3924⟩,⟨(R u21 Z1077 21),(R Z2222 u123 123),(R u57 Z2927 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4165,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨Z406,Z1429,Z2416,Z3328⟩,⟨(R u79 Z648 79),(R (R Z1789 u33 33) u36 36),Z2626,Z3742⟩,⟨(R Z957 u17 17),Z2045,Z2814,Z3958⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1196 32),Z2339,(R Z3205 u122 122)⟩,⟨(R u74 Z498 74),(R Z1496 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨(R u79 Z764 79),Z1905,Z2654,Z3814⟩,⟨Z989,(R u121 Z2096 121),(R Z2855 u117 117),Z4057⟩⟩,⟨⟨Z173,(R u57 Z1251 57),Z2361,Z3251⟩,⟨(R Z533 u15 15),Z1571,Z2487,Z3550⟩,⟨(R u32 Z797 32),(R u101 Z1941 101),Z2691,(R (R Z3906 u36 36) u100 100)⟩,⟨Z1038,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2897,Z4115⟩⟩,⟨⟨Z332,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3304⟩,⟨Z558,Z1729,Z2580,Z3642⟩,⟨Z921,(R u101 Z1988 101),Z2791,Z3931⟩,⟨(R u21 Z1083 21),Z2255,(R u121 Z2940 121),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4144,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),Z2265,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z344 79),Z1372,Z2394,(R Z3316 u96 96)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1755,(R Z2593 u122 122),Z3661⟩,⟨Z928,(R u101 Z1999 101),Z2796,Z3938⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1168 85),(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨(R u74 (R u65 Z434 65) 74),Z1440,(R u79 Z2424 79),Z3380⟩,⟨(R u30 Z691 30),(R (R Z1812 u97 97) u100 100),Z2639,Z3750⟩,⟨Z969,Z2053,(R Z2830 u53 53),Z4023⟩⟩,⟨⟨(R u65 Z129 65),Z1205,Z2344,Z3211⟩,⟨(R u90 (R u74 Z504 74) 90),(R u32 (R u30 Z1515 30) 32),Z2467,Z3501⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),Z2665,Z3823⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2875,Z4064⟩⟩,⟨⟨(R Z191 u100 100),(R u121 (R u90 Z1271 90) 121),Z2368,(R Z3260 u123 123)⟩,⟨(R u79 Z544 79),(R u79 Z1596 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3602⟩,⟨(R u79 Z810 79),(R u37 Z1961 37),Z2765,Z3911⟩,⟨(R u21 Z1050 21),Z2201,Z2909,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4150,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),(R Z2273 u100 100),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z374 u136 136),(R Z1391 u123 123),(R Z2408 u15 15),Z3320⟩,⟨(R u74 Z604 74),(R (R Z1761 u97 97) u100 100),Z2607,Z3668⟩,⟨Z941,Z2019,(R Z2802 u117 117),(R (R Z3949 u36 36) u100 100)⟩⟩,⟨⟨Z88,Z1182,Z2325,(R Z3155 u117 117)⟩,⟨(R u74 Z486 74),(R u30 (R u21 Z1456 21) 30),(R u79 Z2428 79),Z3427⟩,⟨(R u74 Z702 74),(R u37 Z1875 37),(R Z2645 u123 123),Z3765⟩,⟨Z979,Z2064,Z2839,Z4027⟩⟩,⟨⟨Z149,Z1220,Z2348,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1553,Z2474,Z3517⟩,⟨Z788,(R u101 Z1933 101),Z2677,Z3866⟩,⟨(R (R Z1015 u28 28) u148 148),(R u74 Z2152 74),(R (R Z2885 u64 64) u184 184),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z287,(R u90 (R u74 Z1317 74) 90),Z2372,Z3292⟩,⟨Z548,(R Z1601 u96 96),Z2551,Z3610⟩,⟨Z818,(R u37 Z1972 37),Z2769,Z3917⟩,⟨(R u85 Z1066 85),(R Z2219 u123 123),(R u57 Z2924 57),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨Z403,(R u90 Z1423 90),Z2413,Z3325⟩,⟨(R (R Z642 u5 5) u15 15),Z1785,(R (R Z2616 u59 59) u179 179),Z3692⟩,⟨Z946,(R Z2033 u36 36),Z2811,Z3953⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1191 32),Z2333,(R u30 Z3178 30)⟩,⟨(R u90 (R u74 Z495 74) 90),(R u85 Z1484 85),Z2439,Z3447⟩,⟨(R u79 Z751 79),(R u101 Z1891 101),Z2649,Z3795⟩,⟨(R Z983 u81 81),(R u57 Z2076 57),Z2849,Z4054⟩⟩,⟨⟨(R Z163 u36 36),(R Z1230 u96 96),Z2356,Z3239⟩,⟨Z522,(R u32 Z1560 32),Z2484,Z3524⟩,⟨(R u32 Z793 32),(R u101 Z1937 101),Z2684,Z3896⟩,⟨Z1035,(R Z2164 u122 122),Z2893,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z1352,Z2378,Z3298⟩,⟨(R u79 Z555 79),(R u32 (R u30 Z1620 30) 32),(R (R Z2565 u58 58) u178 178),Z3635⟩,⟨(R (R Z904 u17 17) u26 26),(R u101 Z1985 101),(R Z2777 u53 53),(R (R Z3928 u36 36) u100 100)⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2250,(R u57 Z2928 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4166,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1157 85),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨(R u1 Z417 1),Z1430,(R u79 Z2417 79),Z3351⟩,⟨(R Z669 u69 69),Z1808,Z2627,Z3745⟩,⟨(R Z959 u17 17),Z2046,Z2815,Z3959⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2340,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u90 (R u74 Z499 74) 90),(R u32 (R u30 Z1503 30) 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u79 Z770 79),(R u37 Z1906 37),Z2656,Z3816⟩,⟨Z990,(R u121 Z2102 121),(R Z2856 u117 117),Z4058⟩⟩,⟨⟨Z175,(R u57 Z1254 57),Z2362,Z3252⟩,⟨(R Z534 u15 15),(R Z1579 u15 15),Z2488,Z3557⟩,⟨(R u79 Z804 79),Z1957,(R Z2696 u100 100),Z3907⟩,⟨Z1039,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2900,Z4116⟩⟩,⟨⟨Z333,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,Z3307⟩,⟨Z565,Z1730,(R Z2588 u122 122),Z3644⟩,⟨Z922,(R u101 Z1995 101),Z2792,Z3932⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2256,(R u121 Z2941 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4145,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1112 85),Z2268,Z3052⟩,⟨(R u79 Z346 79),Z1373,Z2399,Z3317⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1757,Z2594,Z3663⟩,⟨(R u90 Z929 90),(R u101 Z2000 101),Z2797,Z3939⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u85 Z1169 85),(R u101 Z2317 101),(R u121 Z3143 121)⟩,⟨(R u74 (R u65 Z437 65) 74),(R Z1445 u96 96),Z2425,Z3388⟩,⟨(R (R Z693 u10 10) u142 142),(R (R Z1813 u97 97) u100 100),(R Z2641 u123 123),Z3752⟩,⟨Z970,Z2057,(R Z2832 u53 53),Z4024⟩⟩,⟨⟨(R u65 Z130 65),Z1214,Z2345,Z3226⟩,⟨(R u90 (R u74 Z505 74) 90),(R u32 (R u30 Z1516 30) 32),Z2471,Z3503⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),(R Z2672 u36 36),Z3824⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z2880 u64 64) u184 184),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),Z2369,(R Z3262 u123 123)⟩,⟨(R u79 Z545 79),Z1597,Z2541,Z3603⟩,⟨(R u79 Z812 79),(R u37 Z1969 37),Z2766,Z3914⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2205,Z2910,Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R u21 Z1131 21),(R Z2275 u100 100),(R (R Z3102 u122 122) u123 123)⟩,⟨Z400,(R Z1392 u123 123),Z2409,Z3321⟩,⟨(R u74 Z606 74),(R (R Z1762 u97 97) u100 100),Z2610,Z3670⟩,⟨Z943,Z2025,(R Z2803 u117 117),Z3950⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1187 32),Z2329,Z3158⟩,⟨(R u90 (R u74 Z488 74) 90),(R u21 Z1458 21),Z2429,Z3428⟩,⟨(R u74 Z704 74),(R u37 Z1879 37),(R Z2646 u123 123),Z3769⟩,⟨Z980,(R u57 Z2067 57),Z2840,Z4030⟩⟩,⟨⟨Z152,Z1221,Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z516,(R u32 Z1554 32),Z2478,Z3519⟩,⟨(R u32 Z789 32),(R u101 Z1934 101),Z2678,Z3868⟩,⟨Z1017,Z2154,Z2886,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z288,(R u90 (R u74 Z1328 74) 90),Z2374,Z3293⟩,⟨(R u79 Z550 79),(R u32 (R u30 Z1608 30) 32),Z2560,Z3613⟩,⟨Z883,(R u37 Z1973 37),Z2770,Z3918⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2220 u123 123),(R u57 Z2925 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4163,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1144 21),(R u37 Z2284 37),(R u57 Z3111 57)⟩,⟨Z404,(R u90 Z1424 90),Z2414,Z3326⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1787 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3694⟩,⟨Z954,(R Z2034 u36 36),Z2812,Z3954⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1193 32),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z496 74),(R u85 Z1487 85),Z2450,Z3449⟩,⟨(R u79 Z756 79),(R u101 Z1895 101),Z2651,Z3810⟩,⟨(R Z985 u81 81),(R u57 Z2080 57),Z2850,Z4055⟩⟩,⟨⟨(R Z164 u36 36),Z1235,Z2358,Z3245⟩,⟨Z528,(R u32 Z1562 32),Z2485,Z3525⟩,⟨(R u32 Z794 32),(R u101 Z1938 101),Z2686,Z3900⟩,⟨Z1036,Z2170,Z2894,(R (R Z4113 u36 36) u100 100)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1355,Z2380,Z3301⟩,⟨(R u79 Z556 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3639⟩,⟨(R (R Z908 u17 17) u26 26),(R u101 Z1986 101),(R Z2778 u53 53),Z3929⟩,⟨(R u21 Z1080 21),Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1159 85),(R u101 Z2304 101),(R Z3129 u53 53)⟩,⟨(R u1 Z420 1),(R u90 Z1434 90),(R u79 Z2418 79),Z3353⟩,⟨Z671,Z1809,Z2630,Z3746⟩,⟨(R Z962 u17 17),Z2047,Z2823,Z3960⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),Z2341,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u90 (R u74 Z501 74) 90),(R u32 (R u30 Z1504 30) 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨(R u79 Z771 79),(R u37 Z1907 37),Z2658,Z3817⟩,⟨Z992,(R u121 Z2106 121),Z2859,Z4061⟩⟩,⟨⟨Z179,(R (R Z1256 u17 17) u26 26),Z2365,Z3257⟩,⟨(R Z538 u15 15),(R u79 Z1591 79),(R u57 Z2490 57),Z3560⟩,⟨(R u79 Z805 79),Z1958,(R Z2699 u100 100),Z3908⟩,⟨Z1040,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906,Z4117⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,(R Z3312 u96 96)⟩,⟨Z570,Z1732,(R Z2589 u122 122),Z3645⟩,⟨(R u90 Z923 90),(R u101 Z1996 101),Z2793,Z3933⟩,⟨(R u85 Z1103 85),Z2259,(R u121 Z2942 121),Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
